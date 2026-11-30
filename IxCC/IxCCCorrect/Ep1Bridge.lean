import IxCCCorrect.VerifySound
import IxCCCorrect.Ep1Bridge.DeepMP
import IxCCCorrect.Ep1Bridge.SubReading
import IxCCGrounding.Lits
import IxCCGrounding.Check
import IxCCCorrect.AdmitsKernel

/-!
# The EP1 bridge, Route D: from a certified binary to a stored theorem (`IxCCCorrect.Ep1Bridge`)

The design is `docs/ep1-bridge.md` (decision D5′: Route D, the chain kept in the kernel's
meaning). A verifier binary prints `#1` and exits 0 on an input; a second environment `E_thm`
stores a theorem `T : ∀ x : A, @Eq Bool (f x) Bool.true → P` about the binary's target `f`. The
conclusion: in every model of `E_thm`'s reading, `P` holds of the input.

The links, each a theorem here or in a module this one imports:

1. **The binary's theorem** (`verifySound_tier1Core`): `verifySound` accepted gives `Tier1OnFile`
   over the binary's reading `r`.
2. **The `Bool` readback** (`agrees_true_of_render`, `tier1_true_of_exit`): an answer of a
   `[Bool.false, Bool.true]` enumeration rendered `#1` makes the target applied to the argument
   terms denote what `Bool.true` denotes, in every model of `r.kenv`.
3. **Restriction** (`IxCCCorrect.Ep1Bridge.SubReading`, gap G5): a model of `E_thm`'s reading
   `rT` restricts to a model of `r.kenv`, and the denotation moves back.
4. **The deep modus ponens** (`IxCCCorrect.Ep1Bridge.DeepMP`, gap G6) at the stored theorem.

`endToEnd_of` composes them for a root of one `Nat` parameter (the demonstrator's shape; EP1's
byte root restates link 1 when the byte ABI and its grounding land, P3/P4), with the argument's
membership in `⟦A⟧` as a premise; `endToEnd_nat_of` discharges it for `A = Nat` from the decided
`Nat` basis; `endToEnd_nat_of_decided` states every premise as an equation a run computes
(`verifySound`, IxCK's acceptance of the theorem environment, `subReadingB`, `natBasisB`,
`verifierRecordsB`, lookups and keys) besides the stored theorem's shape. The binary's reading `r`
enters only through `verifySound` and `subReadingB`; the kernel's acceptance of the theorem
environment gives `HasModel`, a conjunct of the conclusion, for non-vacuity.
-/

set_option autoImplicit false

namespace IxCC.Correct.Ep1Bridge

open IxCC.X86.Exe.Process
open Ix.Kernel Ix.Kernel.SetTheory
open IxCC.Grounding (KEnv KKey KExpr litE)
open IxCC.Correct.Closure (HeldIn)

universe w

/-! ## Link 2: the `Bool` readback (gap G3) -/

/-- **A `Bool` answer rendered `#1` is `Bool.true`'s constant.** With the result listed as the
enumeration `[Bool.false, Bool.true]` (by address), an answer that agrees with the kernel meaning
and renders as `#1` makes the target applied to the argument terms denote, in every model, what
the constant at `Bool.true`'s address denotes. -/
theorem agrees_true_of_render {claim : Claim} {r : EnvReading} {xs : List Nat}
    {answer : Answer} {aF aT : Ixon.Address}
    (hres : claim.abi.result = .enum [aF, aT])
    (hout : claim.abi.render answer = claim.abi.render (.node 1 []))
    (hag : Agrees.{w} claim r xs answer) :
    ∃ target kT, r.keyAt claim.target = some target ∧ r.keyAt aT = some kT ∧
      SameDenotation.{w} r.kenv
        (Ix.Kernel.Expr.mkAppN (.const target []) (argTerms claim.abi.params xs))
        (.const kT []) := by
  obtain ⟨target, out, ht, hans, hsame⟩ := hag
  have hrender : ∀ a : Answer, claim.abi.render a =
      match a with
      | .nat n => X86.Exe.Plain.renderPlain (.enum 2) n
      | .node k _ => X86.Exe.Plain.renderPlain (.enum 2) k := by
    intro a
    cases a <;> simp [Abi.render, Abi.resultKind, hres]
  cases answer with
  | nat n => simp [answerTerm, hres] at hans
  | node t fs =>
    cases fs with
    | cons f fs => simp [answerTerm, hres] at hans
    | nil =>
      have hr : X86.Exe.Plain.renderPlain (.enum 2) t =
          X86.Exe.Plain.renderPlain (.enum 2) 1 := by
        have h := hout
        rw [hrender, hrender] at h
        exact h
      simp only [answerTerm, hres] at hans
      match t, hans, hr with
      | 0, _, hr => exact absurd hr (by decide)
      | 1, hans, _ =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some,
          Option.map_eq_some_iff] at hans
        obtain ⟨kT, hk, rfl⟩ := hans
        exact ⟨target, kT, ht, hk, hsame⟩
      | _ + 2, hans, _ => simp at hans

/-- **`Tier1OnFile`, a run that exits 0 after writing `#1`, and a `Bool` result** give the
arguments and `⟦target args⟧ = ⟦Bool.true⟧` in every model of the reading. -/
theorem tier1_true_of_exit {claim : Claim} {r : EnvReading} {exe : ByteArray}
    {aF aT : Ixon.Address}
    (h1 : Tier1OnFile.{w} claim r exe) (hres : claim.abi.result = .enum [aF, aT])
    {args : List (List Nat)} (hargs : ArgsOk args) {s₀ : X86.ByteEval.State}
    (hload : LoadedFile exe args s₀) {σ : List Sys} (hσ : FileTrace exe s₀ σ)
    (hexit : exitStatus σ = some 0) (hout : stdout σ = claim.abi.render (.node 1 [])) :
    ∃ xs target kT, claim.abi.parse args = some xs ∧
      r.keyAt claim.target = some target ∧ r.keyAt aT = some kT ∧
      SameDenotation.{w} r.kenv
        (Ix.Kernel.Expr.mkAppN (.const target []) (argTerms claim.abi.params xs))
        (.const kT []) := by
  obtain ⟨-, hex⟩ := h1 args hargs s₀ hload σ hσ
  obtain ⟨xs, answer, hparse, hstd, hag⟩ := hex hexit
  obtain ⟨target, kT, ht, hk, hsame⟩ := agrees_true_of_render hres (hstd.symm.trans hout) hag
  exact ⟨xs, target, kT, hparse, ht, hk, hsame⟩

/-- An invocation of a root of one `Nat` parameter denotes one argument. -/
theorem parse_one {abi : Abi} (hp : abi.params = [.nat]) {args : List (List Nat)}
    {xs : List Nat} (h : abi.parse args = some xs) : ∃ x, xs = [x] := by
  unfold Abi.parse Abi.arity at h
  rw [hp] at h
  split at h
  · rename_i hlen
    match args, hlen with
    | [a], _ =>
      cases ha : Abi.parseArg a with
      | none => simp [ha] at h
      | some x =>
        simp [ha] at h
        exact ⟨x, h.symm⟩
  · cases h

/-! ## The composed theorem -/

/-- **EP1 bridge, Route D, for a root of one `Nat` parameter.** The binary `core` with claim
`claim` passed `verifySound` against the reading `r` of the committed environment; `r` is a
sub-reading of `rT` (decided: `subReadingB`); `rT` stores the theorem
`T : ∀ x : A, @Eq.{u} B (f x) t → P` with `f`, `t` the keys `r` gives the claim's target and
`Bool.true`'s address, and the records `VerifierRecords` reads; every literal argument denotes a
member of `⟦A⟧`. Then `rT.kenv` has a model in every set theory, and on every invocation, loader
state and finite trace of `core` that exits 0 after writing `#1`, the invocation denotes one
number `x`, and in every model of `rT.kenv` the stored proposition `P` holds at `x`'s
denotation. -/
theorem endToEnd_of {claim : Claim} {r rT : EnvReading} {core : ByteArray}
    {cfg : Recheck.Config} {Pg : Src.Program} {cert : ZeroOrRcRawCert} {sc : SrcShape.Cert}
    {κ : Src.NatMap KKey} {Sl : List Src.CId} {Inst : List (Src.CId × Src.Levels)}
    {m : QualityMetrics}
    (hverify : verifySound claim r core cfg Pg cert sc κ Sl Inst = some m)
    {aF aT : Ixon.Address} (hres : claim.abi.result = .enum [aF, aT])
    (hparams : claim.abi.params = [.nat])
    (hsub : SubReading r rT) (hmodelT : HasModel.{w} rT.kenv)
    {fK tK bK : KKey} {u : Level}
    (hfK : r.keyAt claim.target = some fK) (htK : r.keyAt aT = some tK)
    (hheldF : HeldIn r.kenv fK) (hheldT : HeldIn r.kenv tK)
    (hrec : VerifierRecords rT.kenv bK tK fK u)
    {cv : ConstantVal .anon} {pf : KExpr} (hT : ConstantInfo.thmInfo cv pf ∈ rT.kenv.consts)
    {A P : KExpr} {m₁ m₂ : BinderMeta}
    (hty : cv.type =
      .forallE A (.forallE (.app (.app (.app (.const eqName [u]) (.const bK []))
        (.app (.const fK []) (.bvar 0))) (.const tK [])) P m₂) m₁)
    (harg : ∀ (V : Type w) [SetTheory V] (N : Model V rT.kenv) (φ : LevelParam → Nat)
      (ρ : BVarIdx → V) (x : Nat), ∃ X TA, Denotes N.cval rT.kenv φ ρ (litE x) X ∧
        Denotes N.cval rT.kenv φ ρ A TA ∧ X ∈ˢ TA) :
    HasModel.{w} rT.kenv ∧
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile core args s₀ → ∀ σ, FileTrace core s₀ σ →
      exitStatus σ = some 0 → stdout σ = claim.abi.render (.node 1 []) →
      ∃ x, claim.abi.parse args = some [x] ∧
        ∀ (V : Type w) [SetTheory V] (N : Model V rT.kenv) (φ : LevelParam → Nat)
          (ρ : BVarIdx → V), ∃ X S z, Denotes N.cval rT.kenv φ ρ (litE x) X ∧
            Denotes N.cval rT.kenv φ (push pt (push X ρ)) P S ∧ z ∈ˢ S := by
  obtain ⟨-, -, htier, -⟩ := verifySound_tier1Core.{w} hverify
  refine ⟨hmodelT, fun args hargs s₀ hload σ hσ hexit hout => ?_⟩
  obtain ⟨xs, target, kT, hparse, ht, hk, hsame⟩ :=
    tier1_true_of_exit htier hres hargs hload hσ hexit hout
  have htarget : target = fK := Option.some.inj (ht.symm.trans hfK)
  have hkT : kT = tK := Option.some.inj (hk.symm.trans htK)
  subst htarget hkT
  obtain ⟨x, rfl⟩ := parse_one hparams hparse
  refine ⟨x, hparse, ?_⟩
  intro V _ N φ ρ
  obtain ⟨M, -, htr⟩ := transfers_of_subReading hsub N
  have hsameM := hsame V M φ ρ
  rw [hparams] at hsameM
  simp only [argTerms, Ix.Kernel.Expr.mkAppN] at hsameM
  obtain ⟨Y, hY₁, hY₂⟩ := hsameM
  have hY₁' := htr φ ρ _ _ (by simpa [Lit.RefsInL, litE] using hheldF) hY₁
  have hY₂' := htr φ ρ _ _ (by simpa [Lit.RefsInL] using hheldT) hY₂
  obtain ⟨X, TA, hX, hA, hXA⟩ := harg V N φ ρ x
  obtain ⟨S, z, hS, hz⟩ :=
    holds_of_stored_true N hrec hT hty φ ρ hX hA hXA ⟨Y, hY₁', hY₂'⟩
  exact ⟨X, S, z, hX, hS, hz⟩

/-- **The literal argument's membership, for `A = Nat`**, from the `Nat` basis of the theorem
environment (a decided fact, `IxCC.Grounding.natBasisB`). -/
theorem natArg_of_basis {kenv : KEnv} (hS : IxCC.Grounding.NatBasis kenv)
    (V : Type w) [SetTheory V] (N : Model V kenv) (φ : LevelParam → Nat) (ρ : BVarIdx → V)
    (x : Nat) : ∃ X TA, Denotes N.cval kenv φ ρ (litE x) X ∧
      Denotes N.cval kenv φ ρ (.const natName []) TA ∧ X ∈ˢ TA := by
  have hF := IxCC.Grounding.natFacts N hS φ
  exact ⟨IxCC.Grounding.litSet N φ x, N.cval natName φ,
    (IxCC.Grounding.lit_den N hF ρ x _).mpr rfl, (hF.natD ρ _).mpr rfl,
    IxCC.Grounding.lit_mem N hF x⟩

/-- **`endToEnd_of` at `A = Nat`**, the argument's membership discharged from the `Nat` basis. -/
theorem endToEnd_nat_of {claim : Claim} {r rT : EnvReading} {core : ByteArray}
    {cfg : Recheck.Config} {Pg : Src.Program} {cert : ZeroOrRcRawCert} {sc : SrcShape.Cert}
    {κ : Src.NatMap KKey} {Sl : List Src.CId} {Inst : List (Src.CId × Src.Levels)}
    {m : QualityMetrics}
    (hverify : verifySound claim r core cfg Pg cert sc κ Sl Inst = some m)
    {aF aT : Ixon.Address} (hres : claim.abi.result = .enum [aF, aT])
    (hparams : claim.abi.params = [.nat])
    (hsub : SubReading r rT) (hmodelT : HasModel.{w} rT.kenv)
    (hnat : IxCC.Grounding.NatBasis rT.kenv)
    {fK tK bK : KKey} {u : Level}
    (hfK : r.keyAt claim.target = some fK) (htK : r.keyAt aT = some tK)
    (hheldF : HeldIn r.kenv fK) (hheldT : HeldIn r.kenv tK)
    (hrec : VerifierRecords rT.kenv bK tK fK u)
    {cv : ConstantVal .anon} {pf : KExpr} (hT : ConstantInfo.thmInfo cv pf ∈ rT.kenv.consts)
    {P : KExpr} {m₁ m₂ : BinderMeta}
    (hty : cv.type =
      .forallE (.const natName []) (.forallE (.app (.app (.app (.const eqName [u])
        (.const bK [])) (.app (.const fK []) (.bvar 0))) (.const tK [])) P m₂) m₁) :
    HasModel.{w} rT.kenv ∧
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile core args s₀ → ∀ σ, FileTrace core s₀ σ →
      exitStatus σ = some 0 → stdout σ = claim.abi.render (.node 1 []) →
      ∃ x, claim.abi.parse args = some [x] ∧
        ∀ (V : Type w) [SetTheory V] (N : Model V rT.kenv) (φ : LevelParam → Nat)
          (ρ : BVarIdx → V), ∃ X S z, Denotes N.cval rT.kenv φ ρ (litE x) X ∧
            Denotes N.cval rT.kenv φ (push pt (push X ρ)) P S ∧ z ∈ˢ S :=
  endToEnd_of hverify hres hparams hsub hmodelT hfK htK hheldF hheldT hrec hT hty
    (fun V _ N φ ρ x => natArg_of_basis hnat V N φ ρ x)

/-- **`endToEnd_nat_of` on decided premises**: every premise is an equation a run computes
(`verifySound`, IxCK's acceptance of the theorem environment, `subReadingB`, `natBasisB`,
`verifierRecordsB`, the readings' lookups and keys) or the stored theorem's shape. This is the
form the demonstrator (`isEven`, `docs/ep1-bridge.md`) discharges by running the checks. -/
theorem endToEnd_nat_of_decided {claim : Claim} {r : EnvReading} {core : ByteArray}
    {cfg : Recheck.Config} {Pg : Src.Program} {cert : ZeroOrRcRawCert} {sc : SrcShape.Cert}
    {κ : Src.NatMap KKey} {Sl : List Src.CId} {Inst : List (Src.CId × Src.Levels)}
    {m : QualityMetrics}
    (hverify : verifySound claim r core cfg Pg cert sc κ Sl Inst = some m)
    {aF aT : Ixon.Address} (hres : claim.abi.result = .enum [aF, aT])
    (hparams : claim.abi.params = [.nat])
    {envT : IxCC.Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {accT : Src.KernelFront.Accepted}
    (hacc : Src.KernelFront.accept envT limits = .ok accT)
    (hsubB : subReadingB r (EnvReading.ofAccepted accT) = true)
    (hnatB : IxCC.Grounding.natBasisB accT.env = true)
    {fK tK bK : KKey} {u : Level}
    (hfK : r.keyAt claim.target = some fK) (htK : r.keyAt aT = some tK)
    (hheldF : (r.kenv.find? fK).isSome = true) (hheldT : (r.kenv.find? tK).isSome = true)
    (hrecB : verifierRecordsB accT.env bK tK fK u = true)
    {specK : KKey} {cv : ConstantVal .anon} {pf : KExpr}
    (hT : accT.env.find? specK = some (.thmInfo cv pf))
    {P : KExpr} {m₁ m₂ : BinderMeta}
    (hty : cv.type =
      .forallE (.const natName []) (.forallE (.app (.app (.app (.const eqName [u])
        (.const bK [])) (.app (.const fK []) (.bvar 0))) (.const tK [])) P m₂) m₁) :
    HasModel.{w} accT.env ∧
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile core args s₀ → ∀ σ, FileTrace core s₀ σ →
      exitStatus σ = some 0 → stdout σ = claim.abi.render (.node 1 []) →
      ∃ x, claim.abi.parse args = some [x] ∧
        ∀ (V : Type w) [SetTheory V] (N : Model V accT.env) (φ : LevelParam → Nat)
          (ρ : BVarIdx → V), ∃ X S z, Denotes N.cval accT.env φ ρ (litE x) X ∧
            Denotes N.cval accT.env φ (push pt (push X ρ)) P S ∧ z ∈ˢ S := by
  have _ := hacc
  exact endToEnd_nat_of (rT := EnvReading.ofAccepted accT) hverify hres hparams
    (subReading_of_B hsubB) (accepted_hasModel accT) (IxCC.Grounding.natBasis_of hnatB) hfK htK
    (Closure.heldIn_of_find hheldF) (Closure.heldIn_of_find hheldT) (verifierRecords_of_B hrecB)
    (List.mem_of_find?_eq_some hT) hty

/-! ## The byte root (`stdinBytes`, lane L6's statement `Tier1Stdin`)

EP1's root takes one `ByteArray`, standard input. `endToEnd_bytes_of` composes the bridge with
`Tier1Stdin` as a **hypothesis**: once lane L6 proves it for the stdin shell (and P4 grounds the
byte root), the composition is immediate. It relies on this shape of L6's statements
(`IxCCCorrect.Tiers`): `Tier1Stdin claim addrs envBytes exe` is
`∃ r, Admits claim envBytes r ∧ ∀ args …, (exit 0 → ∃ answer, args = [] ∧ EndOfInput σ ∧
stdout σ = claim.abi.render answer ∧ AgreesStdin claim addrs r (stdin σ) answer)` (with the prefix
clause), and `AgreesStdin` gives the target key, the argument term `bytesTerm addrs r.keyAt bs`
and `SameDenotation r.kenv (.app (.const target []) arg) out`. -/

/-- **The reading `Admits` names is the one `ReadsClaim` names**: both decode the same bytes and
run the same reader. -/
theorem reading_eq_of_admits {claim : Claim} {envBytes : ByteArray} {r r' : EnvReading}
    (ha : Admits.{w} claim envBytes r') (hr : ReadsClaim claim envBytes r) : r' = r := by
  obtain ⟨env, hd, -, -, he, -, -⟩ := ha
  obtain ⟨env', hd', -, -, he'⟩ := hr
  rw [hd] at hd'
  injection hd' with henv
  subst henv
  rw [he] at he'
  injection he'

/-- **An answer of a `[Bool.false, Bool.true]` enumeration rendered `#1` reads as `Bool.true`'s
constant.** -/
theorem answer_true_of_render {abi : Abi} {key : Ixon.Address → Option KKey} {answer : Answer}
    {out : KExpr} {aF aT : Ixon.Address}
    (hres : abi.result = .enum [aF, aT])
    (hout : abi.render answer = abi.render (.node 1 []))
    (hans : answerTerm abi key answer = some out) :
    ∃ kT, key aT = some kT ∧ out = .const kT [] := by
  have hrender : ∀ a : Answer, abi.render a =
      match a with
      | .nat n => X86.Exe.Plain.renderPlain (.enum 2) n
      | .node k _ => X86.Exe.Plain.renderPlain (.enum 2) k := by
    intro a
    cases a <;> simp [Abi.render, Abi.resultKind, hres]
  cases answer with
  | nat n => simp [answerTerm, hres] at hans
  | node t fs =>
    cases fs with
    | cons f fs => simp [answerTerm, hres] at hans
    | nil =>
      have hr : X86.Exe.Plain.renderPlain (.enum 2) t =
          X86.Exe.Plain.renderPlain (.enum 2) 1 := by
        have h := hout
        rw [hrender, hrender] at h
        exact h
      simp only [answerTerm, hres] at hans
      match t, hans, hr with
      | 0, _, hr => exact absurd hr (by decide)
      | 1, hans, _ =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some,
          Option.map_eq_some_iff] at hans
        obtain ⟨kT, hk, rfl⟩ := hans
        exact ⟨kT, hk, rfl⟩
      | _ + 2, hans, _ => simp at hans

/-- **The constants of the `ByteArray` literal are held by `r`**: the key `r` gives each of the
convention's addresses is a key of `r.kenv` (decided on the reading). -/
def BytesHeld (addrs : BytesAddrs) (r : EnvReading) : Prop :=
  ∀ a ∈ [addrs.byteArrayMk, addrs.arrayMk, addrs.listNil, addrs.listCons, addrs.uint8,
    addrs.uint8OfNat], ∀ k, r.keyAt a = some k → HeldIn r.kenv k

/-- The list part of a `ByteArray` literal mentions only its constructors' keys. -/
theorem refsInL_bytesList {K : KKey → Prop} {nil cons ofNat : KKey} {ty : KExpr}
    (hnil : K nil) (hcons : K cons) (hof : K ofNat) (hty : Lit.RefsInL K ty) :
    ∀ bs : List UInt8, Lit.RefsInL K (bs.foldr
      (fun b acc => Ix.Kernel.Expr.mkAppN (.const cons [.zero])
        [ty, .app (.const ofNat []) (litE b.toNat), acc])
      (.app (.const nil [.zero]) ty))
  | [] => by simpa [Lit.RefsInL] using ⟨hnil, hty⟩
  | b :: bs => by
    simp only [List.foldr, Ix.Kernel.Expr.mkAppN, Lit.RefsInL, litE]
    exact ⟨⟨⟨hcons, hty⟩, hof, trivial⟩, refsInL_bytesList hnil hcons hof hty bs⟩

/-- **The argument term mentions only `r`'s keys.** -/
theorem refsInL_bytesTerm {addrs : BytesAddrs} {r : EnvReading} (hb : BytesHeld addrs r)
    {bs : List UInt8} {arg : KExpr} (h : bytesTerm addrs r.keyAt bs = some arg) :
    Lit.RefsInL (HeldIn r.kenv) arg := by
  simp only [bytesTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨mk, hmk, arrayMk, harr, nil, hnil, cons, hcons, u8, hu8, ofNat, hof, rfl⟩ := h
  have held : ∀ a ∈ [addrs.byteArrayMk, addrs.arrayMk, addrs.listNil, addrs.listCons, addrs.uint8,
      addrs.uint8OfNat], ∀ k, r.keyAt a = some k → HeldIn r.kenv k := hb
  have hK := fun a ha k hk => held a ha k hk
  simp only [Ix.Kernel.Expr.mkAppN, Lit.RefsInL]
  exact ⟨hK _ (by simp) _ hmk, ⟨⟨hK _ (by simp) _ harr, hK _ (by simp) _ hu8⟩,
    refsInL_bytesList (hK _ (by simp) _ hnil) (hK _ (by simp) _ hcons) (hK _ (by simp) _ hof)
      (show Lit.RefsInL _ (.const u8 []) from hK _ (by simp) _ hu8) bs⟩⟩

/-- **EP1 bridge, Route D, for the byte root.** `Tier1Stdin` of the shipped core (lane L6's
statement, a hypothesis here), the reading `r` of the committed environment (`ReadsClaim`), a
`[Bool.false, Bool.true]` result, `r` a sub-reading of `rT`, and `rT` storing
`T : ∀ x : A, @Eq.{u} B (f x) t → P` with `f`, `t` the keys `r` gives the target and
`Bool.true`'s address; every `ByteArray` literal of the convention denotes a member of `⟦A⟧`
(P4's export). Then on every run of the core that exits 0 after writing `#1`, the invocation
passed no arguments, the run read standard input to its end, and in every model of `rT.kenv`
the stored proposition `P` holds at the denotation of the literal of the bytes it read. -/
theorem endToEnd_bytes_of {claim : Claim} {addrs : BytesAddrs} {envBytes core : ByteArray}
    {r rT : EnvReading}
    (h1 : Tier1Stdin.{w} claim addrs envBytes core) (hread : ReadsClaim claim envBytes r)
    {aF aT : Ixon.Address} (hres : claim.abi.result = .enum [aF, aT])
    (hsub : SubReading r rT) (hmodelT : HasModel.{w} rT.kenv)
    {fK tK bK : KKey} {u : Level}
    (hfK : r.keyAt claim.target = some fK) (htK : r.keyAt aT = some tK)
    (hheldF : HeldIn r.kenv fK) (hheldT : HeldIn r.kenv tK) (hbytes : BytesHeld addrs r)
    (hrec : VerifierRecords rT.kenv bK tK fK u)
    {cv : ConstantVal .anon} {pf : KExpr} (hT : ConstantInfo.thmInfo cv pf ∈ rT.kenv.consts)
    {A P : KExpr} {m₁ m₂ : BinderMeta}
    (hty : cv.type =
      .forallE A (.forallE (.app (.app (.app (.const eqName [u]) (.const bK []))
        (.app (.const fK []) (.bvar 0))) (.const tK [])) P m₂) m₁)
    (harg : ∀ (V : Type w) [SetTheory V] (N : Model V rT.kenv) (φ : LevelParam → Nat)
      (ρ : BVarIdx → V) (bs : List UInt8) (arg : KExpr), bytesTerm addrs r.keyAt bs = some arg →
        ∃ X TA, Denotes N.cval rT.kenv φ ρ arg X ∧ Denotes N.cval rT.kenv φ ρ A TA ∧
          X ∈ˢ TA) :
    HasModel.{w} rT.kenv ∧
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile core args s₀ → ∀ σ, FileTrace core s₀ σ →
      exitStatus σ = some 0 → stdout σ = claim.abi.render (.node 1 []) →
      args = [] ∧ EndOfInput σ ∧ ∃ arg, bytesTerm addrs r.keyAt (stdin σ) = some arg ∧
        ∀ (V : Type w) [SetTheory V] (N : Model V rT.kenv) (φ : LevelParam → Nat)
          (ρ : BVarIdx → V), ∃ X S z, Denotes N.cval rT.kenv φ ρ arg X ∧
            Denotes N.cval rT.kenv φ (push pt (push X ρ)) P S ∧ z ∈ˢ S := by
  obtain ⟨r', hadm, hall⟩ := h1
  have hr : r' = r := reading_eq_of_admits hadm hread
  subst hr
  refine ⟨hmodelT, fun args hargs s₀ hload σ hσ hexit hout => ?_⟩
  obtain ⟨-, hex⟩ := hall args hargs s₀ hload σ hσ
  obtain ⟨answer, hnil, hend, hstd, target, arg, out, ht, harg', hans, hsame⟩ := hex hexit
  obtain ⟨kT, hk, rfl⟩ := answer_true_of_render hres (hstd.symm.trans hout) hans
  have htarget : target = fK := Option.some.inj (ht.symm.trans hfK)
  have hkT : kT = tK := Option.some.inj (hk.symm.trans htK)
  subst htarget hkT
  refine ⟨hnil, hend, arg, harg', ?_⟩
  intro V _ N φ ρ
  obtain ⟨M, -, htr⟩ := transfers_of_subReading hsub N
  obtain ⟨Y, hY₁, hY₂⟩ := hsame V M φ ρ
  have hY₁' := htr φ ρ _ _ (by
    simp only [Lit.RefsInL]
    exact ⟨hheldF, refsInL_bytesTerm hbytes harg'⟩) hY₁
  have hY₂' := htr φ ρ _ _ (by simpa [Lit.RefsInL] using hheldT) hY₂
  obtain ⟨X, TA, hX, hA, hXA⟩ := harg V N φ ρ _ _ harg'
  obtain ⟨S, z, hS, hz⟩ :=
    holds_of_stored_true N hrec hT hty φ ρ hX hA hXA ⟨Y, hY₁', hY₂'⟩
  exact ⟨X, S, z, hX, hS, hz⟩

end IxCC.Correct.Ep1Bridge
