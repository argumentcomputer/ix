import IxCC.Recheck.Cert
import IxCC.Anf.Entry
import IxCC.Src.Relevance.Check

/-! # The roots' declared parameter counts, and the inputs the theorems cover

A root is called with exactly its declared number of parameters
(`docs/closures-design.md`, "Proof obligation", the decisions of 2026-11-13
and 2026-11-14). The declared count (`declaredParams`) is the number of
leading binders of the root's declared type as written (`Src.Term.pis`
unfolds no definition), the quantity `CompileClaim.rootParamsAllNat`
compares, read from the source program; no certificate can change it.
`declaredCounts` lists them by root position: the closures step
(`Anf.Pipeline.closures`) makes each root's entry at that count.

`ExactDeclared` is the end-to-end statements' input premise: an input of
exactly its root's declared count. `Covered` is the set of inputs they
hold on: those, and every input when the closures step left the
certificate's program unchanged, which is what every program that compiled
before the step was added gets. Kernel-evaluable (D17): lists.

`fnParam?` finds a root parameter that a caller would have to fill with a
closure (below, "Roots whose caller would pass a closure"). -/

namespace IxCC.Recheck

/-- A source root's declared parameter count. -/
def declaredParams (src : Src.Program) (c : Src.CId) : Option Nat :=
  (src.decl? c).map fun d => d.type.pis.1.length

/-- Inputs of exactly their source root's declared parameter count. -/
def ExactDeclared (src : Src.Program) (i : Nat × List Nat) : Prop :=
  ∀ addr c, src.roots[i.1]? = some (addr, c) → ∀ n, declaredParams src c = some n → i.2.length = n

/-- The source roots' declared counts by position, if every root has a
declaration. -/
def declaredCounts (src : Src.Program) : Option (List Nat) :=
  src.roots.mapM fun r => declaredParams src r.2

/-- **The inputs the end-to-end theorems cover at middle-end work cap `cap`**:
those of exactly the source root's declared count, and every input when the
closures step left the certificate's middle-end program unchanged at budget
`cap`. -/
def CoveredAt (mid : Anf.Pipeline.Cert) (src : Src.Program) (lam : Lam.Program) (anf : Anf.Program)
    (cap : Nat) (i : Nat × List Nat) : Prop :=
  ExactDeclared src i ∨ Anf.Pipeline.run mid lam cap = .ok anf

/-- **The inputs the end-to-end theorems cover**: those of exactly the source
root's declared count, and every input when the closures step left the
certificate's middle-end program unchanged at the default `Anf.maxBackWork`
budget (`CoveredAt ... Anf.maxBackWork`). -/
def Covered (mid : Anf.Pipeline.Cert) (src : Src.Program) (lam : Lam.Program) (anf : Anf.Program)
    (i : Nat × List Nat) : Prop :=
  CoveredAt mid src lam anf Anf.maxBackWork i

/-- `Covered` agrees with `CoveredAt` whenever `cap = Anf.maxBackWork`. -/
theorem Covered.toCoveredAt {mid : Anf.Pipeline.Cert} {src : Src.Program} {lam : Lam.Program}
    {anf : Anf.Program} {cap : Nat} {i : Nat × List Nat}
    (h : Covered mid src lam anf i) (hcap : cap = Anf.maxBackWork) :
    CoveredAt mid src lam anf cap i := by
  subst hcap
  exact h

/-- `CoveredAt` at `cap = Anf.maxBackWork` is `Covered`. -/
theorem CoveredAt.toCovered {mid : Anf.Pipeline.Cert} {src : Src.Program} {lam : Lam.Program}
    {anf : Anf.Program} {cap : Nat} {i : Nat × List Nat}
    (h : CoveredAt mid src lam anf cap i) (hcap : cap = Anf.maxBackWork) :
    Covered mid src lam anf i := by
  subst hcap
  exact h

/-- Any `ExactDeclared` input is covered at every work cap `cap`. -/
theorem CoveredAt.of_exact {mid : Anf.Pipeline.Cert} {src : Src.Program} {lam : Lam.Program}
    {anf : Anf.Program} {cap : Nat} {i : Nat × List Nat} (h : ExactDeclared src i) :
    CoveredAt mid src lam anf cap i :=
  .inl h

theorem declaredCounts_get : ∀ {roots : List (Ixon.Address × Src.CId)} {src : Src.Program}
    {decl : List Nat}, roots.mapM (fun r => declaredParams src r.2) = some decl →
    ∀ {j : Nat} {n : Nat}, decl[j]? = some n → ∃ addr c, roots[j]? = some (addr, c) ∧
      declaredParams src c = some n
  | [], _, decl, h, j, n, hn => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp at hn
  | (addr, c) :: rest, src, decl, h, j, n, hn => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hc : declaredParams src c with
    | none => rw [hc] at h; cases h
    | some m =>
      rw [hc] at h
      simp only [Option.bind_some] at h
      cases hr : rest.mapM (fun r => declaredParams src r.2) with
      | none => rw [hr] at h; cases h
      | some ds =>
        rw [hr] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
          subst hn
          exact ⟨addr, c, rfl, hc⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at hn
          obtain ⟨a', c', h1, h2⟩ := declaredCounts_get hr hn
          exact ⟨a', c', by simpa using h1, h2⟩

/-- An input of the declared count is one of the closures step's
`Anf.Entry.DeclExact`. -/
theorem declaredCounts_exact {src : Src.Program} {decl : List Nat} (h : declaredCounts src = some decl)
    {i : Nat × List Nat} (hi : ExactDeclared src i) : Anf.Entry.DeclExact decl i := by
  intro n hn
  obtain ⟨addr, c, hr, hd⟩ := declaredCounts_get h hn
  exact hi addr c hr n hd

/-! ## Roots whose caller would pass a closure

A closure does not cross a program boundary (decision 1 of 2026-11-10): the
entry wrapper, the executables and every compile claim pass words. A root
with a parameter of function type therefore has no caller that can pass a
meaningful argument; compiled, every input that reaches an application of
the parameter traps (the closures step's dispatcher has no closure of the
program to select). The compiler refuses such a root before it produces an
object (`Recheck.checkFnParams`, `rt.fnparam`).

**Which declared parameters are refused.** The parameters are the binders of
the root's declared type as written (`Src.Term.pis`), the ones
`declaredParams` counts and `CompileClaim.rootParamsAllNat` reads. One is
refused when all of these hold (`fnParamDomain`):

* the relevance checker classifies it as relevant
  (`Src.Relevance.Check.Canonical.classifyDomain`, the classification that
  justifies erasure's tags): not a type or type former (`α : Type`,
  `F : Type → Type`: erased), not a proof (`h : n < 5`, `h : ∀ n, P n`:
  erased), and not unclassifiable;
* its domain, after unfolding safe definitions at its head as that
  classification does (`whnfType`, eight steps), is a Π-type: `Nat → Nat`,
  or a definition such as `NatFn := Nat → Nat`;
* its domain is not `Nat` itself (the claims' own test, `natDomain`).

Not refused: `Nat`, `Bool` and other inductives, structures, even one with a
field of function type (`ops : Ops`; a call through such a field traps at
run time as `applyArg` did), a variable's type (`x : α`), type parameters
and proofs. Every root refused here is refused by the compile claims too
(`CompileClaim.rootParamsAllNat_of_fnParam`): a refused parameter's domain is
not `Nat`. -/

open Src.Relevance.Check.Canonical in
/-- The sort a declaration's earlier binder of domain `d` lives in, as the
relevance checker's telescope records it (`classifyTelescope`). -/
def domSort (p : Src.Program) (d : Src.Term) : Option Ixon.Univ :=
  match (whnfType p 8 d).pis.2 with
  | .sort u => some u
  | _ => none

/-- Domain `dom` is the `Nat` constant of `p` (`CompileClaim.isNatType`). -/
def natDomain (p : Src.Program) (dom : Src.Term) : Bool :=
  some dom == p.known.nat.map (Src.Term.const · [])

open Src.Relevance.Check.Canonical in
/-- A declared parameter (binder `b`, domain `dom`, under the earlier
binders' domains `ctx`) that a caller would have to fill with a closure: not
`Nat`, relevant, and of function type after unfolding at its head. -/
def fnParamDomain (p : Src.Program) (ctx : List (Src.Term × Option Ixon.Univ)) (b : Src.Binder)
    (dom : Src.Term) : Bool :=
  !natDomain p dom && classifyDomain p ctx b dom == some .rel &&
    match whnfType p 8 dom with
    | .pi .. => true
    | _ => false

/-- The position of the first parameter of telescope `bs` (from position
`i`, under `ctx`) that `fnParamDomain` refuses. -/
def fnParamAt (p : Src.Program) :
    List (Src.Binder × Src.Term) → List (Src.Term × Option Ixon.Univ) → Nat → Option Nat
  | [], _, _ => none
  | (b, d) :: rest, ctx, i =>
    if fnParamDomain p ctx b d then some i
    else fnParamAt p rest ((d, domSort p d) :: ctx) (i + 1)

/-- A root constant's first parameter of function type (`fnParamAt` on its
declared type's binders as written), by position. -/
def fnParam? (src : Src.Program) (c : Src.CId) : Option Nat :=
  (src.decl? c).bind fun d => fnParamAt src d.type.pis.1 [] 0

/-- A parameter `fnParamAt` refuses is in the telescope, and its domain is
not `Nat`. -/
theorem fnParamAt_mem {p : Src.Program} :
    ∀ {bs : List (Src.Binder × Src.Term)} {ctx : List (Src.Term × Option Ixon.Univ)} {i j : Nat},
      fnParamAt p bs ctx i = some j → ∃ bd ∈ bs, natDomain p bd.2 = false
  | [], _, _, _, h => by simp [fnParamAt] at h
  | (b, d) :: rest, ctx, i, j, h => by
    simp only [fnParamAt] at h
    split at h
    · next hf =>
      refine ⟨(b, d), by simp, ?_⟩
      cases hn : natDomain p d with
      | false => rfl
      | true => simp [fnParamDomain, hn] at hf
    · obtain ⟨bd, hm, hn⟩ := fnParamAt_mem h
      exact ⟨bd, by simp [hm], hn⟩

/-! ## Fuel-bounded head-δ WHNF declared parameter counts (`S2-6`)

`declaredParams` reads the leading Π-binders of a declaration's type syntactically
without unfolding definitions. When a root's type is written behind a type alias
(`abbrev MyFn := Nat → Nat`), `whnfHeadPi` unfolds head `let`-bindings, head
β-redexes, and safe δ-definitions (`Decl.defn .defn .safe`) for up to `fuel`
steps until a leading `.pi` (or a non-unfoldable head) is exposed.
`declaredParamsWhnf` and `ExactDeclaredWhnf` provide the WHNF-aware counterparts
while leaving `declaredParams` and `ExactDeclared` unchanged. -/

/-- Fuel-bounded head-δ WHNF unfolding toward a leading `Π`-binder.
Unfolds `let`-bindings, head β-redexes, and safe definitions (`Decl.defn .defn .safe`)
for up to `fuel` steps, leaving any term that is already a `.pi` unchanged. -/
def whnfHeadPi (p : Src.Program) : Nat → Src.Term → Src.Term
  | 0, t => t
  | fuel + 1, t =>
    match t with
    | .pi .. => t
    | .letE _ _ _ _ v body =>
      whnfHeadPi p fuel (Src.Relevance.Check.Canonical.substTerm v 0 body)
    | _ =>
      let (head, args) := t.spine
      match head with
      | .lam .. =>
        if args.isEmpty then t
        else whnfHeadPi p fuel (Src.Relevance.Check.Canonical.betaApps head args)
      | .const c us =>
        match p.decl? c with
        | some (.defn .defn .safe _ _ val) =>
          whnfHeadPi p fuel
            (Src.Relevance.Check.Canonical.betaApps
              (Src.Relevance.Check.Canonical.instUnivsTerm us val) args)
        | _ => t
      | _ => t

/-- Zero-fuel `whnfHeadPi` is the identity. -/
@[simp] theorem whnfHeadPi_zero (p : Src.Program) (t : Src.Term) :
    whnfHeadPi p 0 t = t := rfl

/-- `whnfHeadPi` leaves any term already in leading `Π`-form unchanged at every fuel. -/
theorem whnfHeadPi_pi (p : Src.Program) :
    ∀ (fuel : Nat) (b : Src.Binder) (d cod : Src.Term),
      whnfHeadPi p fuel (.pi b d cod) = .pi b d cod
  | 0, _, _, _ => rfl
  | _ + 1, _, _, _ => rfl

/-- A source root's declared parameter count after up to `fuel` steps of head-δ WHNF
unfolding (`whnfHeadPi`). -/
def declaredParamsWhnf (src : Src.Program) (fuel : Nat) (c : Src.CId) : Option Nat :=
  (src.decl? c).map fun d => (whnfHeadPi src fuel d.type).pis.1.length

/-- Inputs of exactly their source root's WHNF-unfolded declared parameter count
(at budget `fuel`). -/
def ExactDeclaredWhnf (src : Src.Program) (fuel : Nat) (i : Nat × List Nat) : Prop :=
  ∀ addr c, src.roots[i.1]? = some (addr, c) →
    ∀ n, declaredParamsWhnf src fuel c = some n → i.2.length = n

/-- The source roots' WHNF-unfolded declared counts by position, if every root has a
declaration. -/
def declaredCountsWhnf (src : Src.Program) (fuel : Nat) : Option (List Nat) :=
  src.roots.mapM fun r => declaredParamsWhnf src fuel r.2

/-- At `fuel = 0`, `declaredParamsWhnf` coincides identically with `declaredParams`. -/
theorem declaredParamsWhnf_zero (src : Src.Program) (c : Src.CId) :
    declaredParamsWhnf src 0 c = declaredParams src c := rfl

/-- `declaredParamsWhnf` has a result if and only if `declaredParams` does (both depend
only on `src.decl? c`). -/
theorem declaredParamsWhnf_isSome (src : Src.Program) (fuel : Nat) (c : Src.CId) :
    (declaredParamsWhnf src fuel c).isSome = (declaredParams src c).isSome := by
  unfold declaredParamsWhnf declaredParams
  cases src.decl? c <;> rfl

/-- When a declaration's type is already a leading `.pi`, `whnfHeadPi` leaves it
unchanged at every fuel, so `declaredParamsWhnf` agrees with `declaredParams`. -/
theorem declaredParamsWhnf_of_pi_type {src : Src.Program} {fuel : Nat} {c : Src.CId}
    {d : Src.Decl} {b : Src.Binder} {dom cod : Src.Term}
    (hd : src.decl? c = some d) (hpi : d.type = .pi b dom cod) :
    declaredParamsWhnf src fuel c = declaredParams src c := by
  unfold declaredParamsWhnf declaredParams
  rw [hd, Option.map_some, Option.map_some, hpi, whnfHeadPi_pi]

/-- When a declaration already has at least one syntactic leading Π-binder
(`declaredParams src c = some (n + 1)`), WHNF unfolding leaves its type unchanged at
every fuel, so `declaredParamsWhnf src fuel c = declaredParams src c`. -/
theorem declaredParamsWhnf_of_pi {src : Src.Program} {fuel : Nat} {c : Src.CId} {n : Nat}
    (h : declaredParams src c = some (n + 1)) :
    declaredParamsWhnf src fuel c = declaredParams src c := by
  unfold declaredParams at h
  cases hd : src.decl? c with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd, Option.map_some, Option.some.injEq] at h
    cases ht : d.type with
    | pi b dom cod => exact declaredParamsWhnf_of_pi_type hd ht
    | _ =>
      rw [ht] at h
      simp [Src.Term.pis] at h

/-- Head-δ WHNF unfolding never decreases a declaration's leading Π-binder count. -/
theorem declaredParamsWhnf_ge {src : Src.Program} {fuel : Nat} {c : Src.CId} {n m : Nat}
    (h : declaredParams src c = some n) (hw : declaredParamsWhnf src fuel c = some m) :
    n ≤ m := by
  cases n with
  | zero => exact Nat.zero_le m
  | succ k =>
    have heq := declaredParamsWhnf_of_pi (fuel := fuel) h
    rw [heq, h, Option.some.injEq] at hw
    omega

/-- At `fuel = 0`, `ExactDeclaredWhnf` is equivalent to `ExactDeclared`. -/
theorem exactDeclaredWhnf_zero_iff (src : Src.Program) (i : Nat × List Nat) :
    ExactDeclaredWhnf src 0 i ↔ ExactDeclared src i := by
  rfl

/-- On roots already in leading Π-form (`declaredParams` positive), `ExactDeclaredWhnf`
implies `ExactDeclared`. -/
theorem exactDeclared_of_whnf_pos {src : Src.Program} {fuel : Nat} {i : Nat × List Nat}
    (hwhnf : ExactDeclaredWhnf src fuel i)
    (hpos : ∀ addr c, src.roots[i.1]? = some (addr, c) →
      ∀ n, declaredParams src c = some n → 0 < n) :
    ExactDeclared src i := by
  intro addr c hr n hd
  cases n with
  | zero => exact absurd (hpos addr c hr 0 hd) (Nat.lt_irrefl 0)
  | succ k =>
    have hw : declaredParamsWhnf src fuel c = some (k + 1) :=
      (declaredParamsWhnf_of_pi hd).trans hd
    exact hwhnf addr c hr (k + 1) hw

/-- On roots already in leading Π-form (`declaredParams` positive), `ExactDeclared`
implies `ExactDeclaredWhnf` at every fuel. -/
theorem exactDeclaredWhnf_of_exact_pos {src : Src.Program} {fuel : Nat} {i : Nat × List Nat}
    (hexact : ExactDeclared src i)
    (hpos : ∀ addr c, src.roots[i.1]? = some (addr, c) →
      ∃ n, declaredParams src c = some (n + 1)) :
    ExactDeclaredWhnf src fuel i := by
  intro addr c hr m hw
  obtain ⟨k, hk⟩ := hpos addr c hr
  have heq : declaredParamsWhnf src fuel c = some (k + 1) :=
    (declaredParamsWhnf_of_pi hk).trans hk
  rw [heq, Option.some.injEq] at hw
  subst hw
  exact hexact addr c hr (k + 1) hk

end IxCC.Recheck
