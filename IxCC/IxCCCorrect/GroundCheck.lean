import Std.Data.HashSet
import IxCC.Src.Proof.NatMap
import IxCC.Lam.Erase.Proof.Correct
import IxCC.Ground.Pipeline
import IxCCCorrect.GroundRoot
import IxCCCorrect.Tiers

/-!
# The grounding check of the pipeline (`IxCCCorrect.GroundCheck`)

`groundCheck` is the one function a `compile` (or a certificate checker) calls to learn that the
program it compiled means what the kernel says its target means. It is total, reads only what the
checker already holds, and returns the calling convention it has validated:

```lean
groundCheck (k : Src.KernelFront.Kernel)        -- ingress: the kernel's acceptance and its reading
            (src : Src.Program)                 -- the checked source the object refines (`a.src`)
            (checked : Src.Relevance.Checked)   -- its checked annotation (`a.checked`)
            (ann : Src.Relevance.Ann)           -- the certificate's annotation (`c.relevance`)
            (view : Option Obs → Option (Option Obs))  -- the view of root 0 (`a.front.view 0`)
            (target : Ixon.Address)             -- the claimed address
    : Except String Abi
```

`.ok abi`: the claim's `abi` (the parameters, all `Nat`; the result, `Nat` or an enumeration with
its constructors' addresses in the order of the index the executable prints). `.error reason`: the
first refusal, by name (`groundRefusal`), for coverage reports.

**Where it runs.** Production (`IxCC/IxCC/`) may not import the grounding library or the kernel's
model, so this function cannot be called from `IxCC.compile`. It is Denotes-free, but it is
assembled from `IxCC.Grounding`'s checks, which live in the grounding library. The function a
consumer's theorem is about is therefore assembled here, above production: `compile` followed by
`groundCheck` on the artifact `compile` checked (`groundCheckRecheck`, `groundCheckRc`).

**What it decides** (`groundOkB`), on root 0 of the program:

| Part | Decision |
| --- | --- |
| `check`, `noCanon`, `litDefs`, `instCheck`, `headRegime` | the decided hypotheses of the grounding root theorem (`Grounded.canon_sound`, through `IxCC.Grounding.allPK_of_checkWPL`: the Pc family's check with the typed-`let` correspondence, `groundCheckWPL` and `headRegimeSBL`), on `selEnv` of the kernel's environment and the root's closure |
| `root` | the root's facts (`rootCheck`): stored without level parameters at `Nat → … → Nat → res` |
| `target` | root 0's address is the claimed one, and the kernel reader's key for that address (`keyOf`) is the key the grounding check read the root under (links G2 and G3: decided, not proved from `Reading.build`) |
| `result` | at an enumeration result: every constructor the program declares for it without parameter or field is one of its listed ones; each is level-monomorphic, the root's view gives it a tag, and the address at that tag in the claim's list is its own, keyed by the reader as the check read it (link G5) |

The closure `Sl` and the instance set are computed here (`closureOf`, `instWalk`) and are not
trusted: the checks verify them.

`groundCheck_sound`: `.ok abi` gives `GroundOk`, the hypotheses of the composed theorems of
`IxCCCorrect.Compose`.
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Sem (Obs Lang)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Grounding

-- Pure Denotes-free closure, key/arity/type helpers live in production `IxCC.Ground.Pipeline`.

/-- **The result is a canonical form of the root's first-order result type.** -/
def CanonResult (p : Program) (root : CId) (v : Value) : Prop :=
  ∃ res, resTy p root = some res ∧ CanonAt p res v

/-- **SrcEval returns canonical forms** at root 0, on the `Nat` arguments `ns`: whatever it returns
is a literal (a `Nat` result) or a field-less value of a constructor the program declares for the
result enumeration. A fact about SrcEval alone; a progress proof by shapes has it
(`IxCCCorrect.Shape1`: `run_ok`, `ValOk.nat_inv`, `ValOk.enum_inv`). It is **not** a consequence of
`NeverWrong`: the compiler's view also accepts an unboxed one-field structure around a literal and
a `Decidable` constructor at a `Bool` root (`IxCCCorrect.Compose`, link G1). -/
def ReturnsCanon (p : Program) (ns : List Nat) : Prop :=
  ∀ (addr : Ixon.Address) (root : CId) (k : Nat) (v : Value),
    p.roots.head? = some (addr, root) →
    IxCC.Src.run p k root (ns.map Value.lit) = .ok v → CanonResult p root v

-- `View`, `obsOf`, `viewTag`, `viewTag_some`, `enumAddrs`, `ctorOfB`, `ctorsListedB`,
-- `ctorsListed_sound`, `resultOkB`, `resOf` live in production `IxCC.Ground.Pipeline`.

/-- **What the result part establishes** (link G5): the claim's result type is `Nat` at a `Nat`
result; at an enumeration `D` it lists addresses, fewer than `2 ^ 63`, such that every constructor
the program declares for `D` without parameter or field is level-monomorphic, has a tag under the
root's view, and the address at that tag is its own, which the kernel's reader keys as the
grounding check read it. -/
def ResultOk (p : Program) (I : Lam.Erase.Input) (view : View)
    (key : Ixon.Address → Option KKey) (κ : CId → KKey) : FoTy → ResTy → Prop
  | .nat, r => r = ResTy.nat
  | .enum D, r => ∃ addrs : List Ixon.Address, r = ResTy.enum addrs ∧ addrs.length < 2 ^ 63 ∧
      ∀ (c : CId) (s : Bool) (lv i : Nat) (ty : Term),
        p.decl? c = some (.ctor s lv D i 0 0 ty) →
        I.lvls c = 0 ∧ ∃ t, view (obsOf I (.con c [] [] [])) = some (some (.ctor t [])) ∧
          addrs[t]? = some (p.addr c) ∧ key (p.addr c) = some (κ c)

theorem resultOk_sound {p : Program} {I : Lam.Erase.Input} {view : View}
    {key : Ixon.Address → Option KKey} {κ : CId → KKey} :
    ∀ {res : FoTy}, resultOkB p I view key κ res = true →
      ResultOk p I view key κ res (resOf p I view res)
  | .nat, _ => rfl
  | .enum D, h => by
    show ∃ addrs : List Ixon.Address, resOf p I view (FoTy.enum D) = ResTy.enum addrs ∧
      addrs.length < 2 ^ 63 ∧ ∀ (c : CId) (s : Bool) (lv i : Nat) (ty : Term),
        p.decl? c = some (.ctor s lv D i 0 0 ty) →
        I.lvls c = 0 ∧ ∃ t, view (obsOf I (.con c [] [] [])) = some (some (.ctor t [])) ∧
          addrs[t]? = some (p.addr c) ∧ key (p.addr c) = some (κ c)
    have h' : (match enumCtors p D with
      | some cs =>
        decide ((enumAddrs p I view cs).length < 2 ^ 63) && ctorsListedB p D cs &&
          cs.all fun c => decide (I.lvls c = 0) &&
            match viewTag I view c with
            | some t => decide ((enumAddrs p I view cs)[t]? = some (p.addr c)) &&
                decide (key (p.addr c) = some (κ c))
            | none => false
      | none => false) = true := h
    cases hcs : enumCtors p D with
    | none => rw [hcs] at h'; cases h'
    | some cs =>
      rw [hcs] at h'
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
      obtain ⟨⟨hlt, hlisted⟩, hall⟩ := h'
      refine ⟨enumAddrs p I view cs, by simp only [resOf, hcs], hlt, ?_⟩
      intro c s lv i ty hdc
      have hc := hall c (ctorsListed_sound hlisted hdc)
      obtain ⟨hl, ht⟩ := hc
      cases htag : viewTag I view c with
      | none => rw [htag] at ht; cases ht
      | some t =>
        rw [htag] at ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        exact ⟨hl, t, viewTag_some htag, ht.1, ht.2⟩

-- `kWithin`, `kBudget`, `storedTerms`, `budgetB`, `groundOkB`, `groundOkB_sound`,
-- `groundRefusal`, `abiOf`, `groundCheck` live in production `IxCC.Ground.Pipeline`.

/-! ## What the check establishes -/

/-- **What an accepting `groundCheck` establishes** about the kernel's acceptance `acc`, the
checked source `src`, the root's view and the claimed address: root 0 is at the claimed address
and the kernel's reader keys that address as the grounding check read the root (G2, G3); the
claim's parameters are the root's declared count of `Nat`s; the decided hypotheses of the
grounding root theorem hold on the kernel's environment at the root's first-order type
(`Grounded`, link G); and the claim's result type is the one the view reports (`ResultOk`, G5). -/
def GroundOk (acc : Src.KernelFront.Accepted) (src : Program) (I : Lam.Erase.Input) (view : View)
    (target : Ixon.Address) (abi : Abi) : Prop :=
  ∃ (κ : CId → KKey) (lpsOf : CId → List Nat) (ann : Src.Relevance.Ann) (Sl : List CId)
      (Inst : List (CId × Levels)) (root : CId) (res : FoTy),
    src.roots.head? = some (target, root) ∧
    resTy src root = some res ∧
    keyOf acc target = some (κ root) ∧
    abi.params = List.replicate (arityOf src root) ArgTy.nat ∧
    Grounded src acc.env κ lpsOf ann Sl Inst root
      (List.replicate (arityOf src root) FoTy.nat) res ∧
    ResultOk src I view (keyOf acc) κ res abi.result

/-- What `groundCheck` validates is a `Nat` or an enumeration result, never a word (P5: word results
are not grounded yet). -/
theorem GroundOk.result_not_word {acc : Src.KernelFront.Accepted} {src : Program}
    {I : Lam.Erase.Input} {view : View} {target : Ixon.Address} {abi : Abi}
    (h : GroundOk acc src I view target abi) (bits : Nat) (a : Ixon.Address) :
    abi.result ≠ ResTy.word bits a := by
  obtain ⟨κ, lpsOf, ann, Sl, Inst, root, res, -, -, -, -, -, hRes⟩ := h
  intro hw
  cases res with
  | nat =>
    have h1 : abi.result = ResTy.nat := hRes
    rw [h1] at hw
    cases hw
  | enum D =>
    obtain ⟨addrs, h1, -⟩ := hRes
    rw [h1] at hw
    cases hw

/-- What `groundCheck` validates is never a data result (P2: data results are not grounded yet). -/
theorem GroundOk.result_not_data {acc : Src.KernelFront.Accepted} {src : Program}
    {I : Lam.Erase.Input} {view : View} {target : Ixon.Address} {abi : Abi}
    (h : GroundOk acc src I view target abi) (ty : DataTy) : abi.result ≠ ResTy.data ty := by
  obtain ⟨κ, lpsOf, ann, Sl, Inst, root, res, -, -, -, -, -, hRes⟩ := h
  intro hw
  cases res with
  | nat =>
    have h1 : abi.result = ResTy.nat := hRes
    rw [h1] at hw
    cases hw
  | enum D =>
    obtain ⟨addrs, h1, -⟩ := hRes
    rw [h1] at hw
    cases hw

/-- **The check is sound**: an accepting `groundCheck` gives the hypotheses of the composed
theorems. -/
theorem groundCheck_sound {k : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {target : Ixon.Address} {abi : Abi}
    (h : groundCheck k src checked ann view target = .ok abi) :
    GroundOk k.acc src (Lam.Erase.Input.ofProgram src checked) view target abi := by
  unfold groundCheck at h
  unfold GroundOk
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h
    dsimp only at h
    cases hres : resTy src root with
    | none => rw [hres] at h; cases h
    | some res =>
      rw [hres] at h
      dsimp only at h
      split at h
      · split at h
        · rename_i hbud hok
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := groundOkB_sound hok
          simp only [Except.ok.injEq] at h
          subst h
          subst h7
          rw [keyOf_eq]
          exact ⟨keyMap k.rd, lpsMap k.acc.env (keyMap k.rd), ann, closureOf src root,
            (instWalk src [root] instFuel).getD [], root, res, rfl, hres, h8, rfl,
            ⟨h2, h3, h4, h5, h6, rootFacts_of_check h1⟩, resultOk_sound h9⟩
        · cases h
      · cases h

end IxCC.Correct
