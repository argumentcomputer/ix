import IxCCAiur.Claim
import IxCC.Shape.Src.Produce
import IxCC.Shape.Src.Hook
import IxCC.Recheck.Proof.StructuredFront

/-! # Source progress from the shape check, and accepted claims without the escape

`Compose` and `Claim` end with "the source evaluator returns that value, **or
is stuck on that input**", and remove the second disjunct under
`Compose.NeverStuck`. This file supplies `NeverStuck` from the production
source-progress shape check (`IxCC.Shape.Src.Check`, `IxCC.Shape.Src.Hook`):

* `checkShape src cert r n`: the decision `SrcShape.certOk` on a shape
  certificate, and the certificate lists an instance of root `r`'s constant
  at no levels that takes `n` `Nat` arguments (of any result shape).
  `neverStuck_of_checkShape` is its soundness for `Compose.NeverStuck`, by
  `SrcShape.neverStuck_checked`: the unviewed statement on the checked source,
  which is the proposition `NeverStuck` asks for (and that the source never
  traps, which is not needed here). No view and no readback type enter: the
  claim's result is read by `Claim.result_nat`, not by the native roots' view.
  The certificate is untrusted (`SrcShape.Produce.produce` proposes one).
* `accepted_nat`, `accepted_enum`: an accepted claim, read at the source,
  **with no disjunct**: SrcEval returns that value.

`checkShape` is a Boolean on the checked source, like `World.checkWorld` on
the prepared Aiur source. Where the kernel evaluates it (`IxCCAiur.Fib`) it is
a theorem; otherwise it is a fact the driver computes natively. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Progress

open Aiur Aiur.Generic
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower IxCC.AiurBackend.Compose IxCC.AiurBackend.Claim
open IxCC.Shape (Shape arrows)

/-! ## The decision -/

/-- The result shape of `σ` after `n` `Nat` arguments, if `σ` takes them. -/
def resultAfter : Nat → Shape → Option Shape
  | 0, σ => some σ
  | n + 1, .fn .nat τ => resultAfter n τ
  | _ + 1, _ => none

theorem resultAfter_sound : ∀ (n : Nat) (σ ρ : Shape), resultAfter n σ = some ρ →
    σ = arrows (List.replicate n .nat) ρ
  | 0, σ, ρ, h => by
    simp only [resultAfter, Option.some.injEq] at h
    subst h
    rfl
  | n + 1, σ, ρ, h => by
    cases σ with
    | «fn» dom τ =>
      cases dom with
      | nat =>
        simp only [resultAfter] at h
        have hτ := resultAfter_sound n τ ρ h
        subst hτ
        rfl
      | _ => simp [resultAfter] at h
    | _ => simp [resultAfter] at h

/-- **The shape decision for root `r` on `n` `Nat` arguments**: the
certificate passes the production shape check on the program
(`SrcShape.certOk`), and it lists an instance of the root's constant at no
levels whose shape takes `n` `Nat` arguments. -/
def checkShape (src : Src.Program) (cert : SrcShape.Cert) (r n : Nat) : Bool :=
  SrcShape.certOk src cert &&
    match src.roots[r]? with
    | some (_, c) => cert.insts.any fun e =>
        decide (e.1 = c) && decide (e.2.1 = ([] : Src.Levels)) && (resultAfter n e.2.2).isSome
    | none => false

/-- **The shape decision is sound for progress**: a root that passes it is
stuck at no clock on any `n` `Nat` arguments. -/
theorem neverStuck_of_checkShape {src : Src.Program} {ch : Src.Relevance.Checked}
    {cert : SrcShape.Cert} {r : Nat} {ns : List Nat}
    (h : checkShape src cert r ns.length = true) : NeverStuck ⟨src, ch⟩ (r, ns) := by
  unfold checkShape at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hcert, hroot⟩ := h
  cases hr : src.roots[r]? with
  | none => rw [hr] at hroot; simp at hroot
  | some ac =>
    obtain ⟨addr, c⟩ := ac
    rw [hr] at hroot
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Option.isSome_iff_exists] at hroot
    obtain ⟨e, hmem, ⟨hc, hls⟩, ρ, hρ⟩ := hroot
    obtain ⟨c', ls, σ⟩ := e
    have hc : c' = c := hc
    have hls : ls = [] := hls
    have hσ : σ = arrows (List.replicate ns.length .nat) ρ := resultAfter_sound _ _ _ hρ
    subst hc hls hσ
    exact fun k => (SrcShape.neverStuck_checked hcert hr ns hmem k).1

/-! ## Accepted claims without the escape -/

/-- **An accepted `Nat` claim, read at the source.** If the checker accepts
the claim that `Prog::main<i>` on the field arguments `as` returns
`Prog::Obj::N(y)`, and root `i` passes the shape decision at that many
arguments, then on the `Nat` arguments `as.map ZMod.val` SrcEval returns, at
some clock, a value whose observation is the `Nat` `y.val`. -/
theorem accepted_nat {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat} (hlow : lowerProgram f.fir = .ok prog)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : World.checkWorld prepared.environment.source prog = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {as : List G} {y : G}
    (acc : Accepted prepared i (as.map Value.field) (.construct objQName "N" [.field y]))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) :=
  accepted_nat_sound hf hlow prepared hw hexp acc hcov
    (neverStuck_of_checkShape (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape))

/-- **An accepted enumeration claim, read at the source**, with no disjunct. -/
theorem accepted_enum {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat} (hlow : lowerProgram f.fir = .ok prog)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : World.checkWorld prepared.environment.source prog = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {as : List G} {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : f.fir.ctors[idx]? = some entry) (hkey : entry.key = .src cid)
    (acc : Accepted prepared i (as.map Value.field)
      (.construct objQName (ctorNameOf idx entry.key) []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.ctor cid []) :=
  accepted_enum_sound hf hlow prepared hw hexp hget hkey acc hcov
    (neverStuck_of_checkShape (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape))

/-! ## Canonical first-order result shapes (`S1-05`) -/

/-- `resultAfter n` recovers `ρ` from `arrows (List.replicate n .nat) ρ`. -/
theorem resultAfter_arrows_nat : ∀ (n : Nat) (ρ : Shape),
    resultAfter n (arrows (List.replicate n .nat) ρ) = some ρ
  | 0, _ => rfl
  | n + 1, ρ => by
    simp only [List.replicate_succ, arrows, resultAfter]
    exact resultAfter_arrows_nat n ρ

/-- **Canonical `Nat` shape decision for root `r` on `n` `Nat` arguments (`S1-05`)**:
the certificate passes `SrcShape.certOk` on `src`, and root `r` passes `SrcShape.natRootOk`
(its constant has instance `Nat → … → Nat → Nat` in `cert.insts` and `Recheck.resultTy src c = some .nat`).
Unlike `checkShape`, this certifies that every terminating `Src.run` returns a canonical `Src.Value.lit`,
excluding unboxed single-field structures that share the same erased `Sem.Obs.nat`. -/
def checkShapeCanonNat (src : Src.Program) (cert : SrcShape.Cert) (r n : Nat) : Bool :=
  SrcShape.certOk src cert && SrcShape.natRootOk src cert r n

theorem certOk_of_checkShapeCanonNat {src : Src.Program} {cert : SrcShape.Cert} {r n : Nat}
    (h : checkShapeCanonNat src cert r n = true) :
    SrcShape.certOk src cert = true := by
  unfold checkShapeCanonNat at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem natRootOk_of_checkShapeCanonNat {src : Src.Program} {cert : SrcShape.Cert} {r n : Nat}
    (h : checkShapeCanonNat src cert r n = true) :
    SrcShape.natRootOk src cert r n = true := by
  unfold checkShapeCanonNat at h
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- `checkShapeCanonNat` implies `checkShape` (canonical `Nat` progress strengthens unviewed progress). -/
theorem checkShape_of_checkShapeCanonNat {src : Src.Program} {cert : SrcShape.Cert} {r n : Nat}
    (h : checkShapeCanonNat src cert r n = true) :
    checkShape src cert r n = true := by
  unfold checkShapeCanonNat at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hcert, hnat⟩ := h
  unfold SrcShape.natRootOk at hnat
  unfold checkShape
  simp only [hcert, Bool.true_and]
  cases hr : src.roots[r]? with
  | none => rw [hr] at hnat; simp at hnat
  | some ac =>
    obtain ⟨addr, c⟩ := ac
    rw [hr] at hnat
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnat
    refine List.any_eq_true.mpr ⟨(c, ([] : Src.Levels), arrows (List.replicate n .nat) .nat),
      hnat.1, ?_⟩
    simp [resultAfter_arrows_nat]

/-- **Progress from `checkShapeCanonNat`**: a root passing `checkShapeCanonNat` is never stuck. -/
theorem neverStuck_of_checkShapeCanonNat {src : Src.Program} {ch : Src.Relevance.Checked}
    {cert : SrcShape.Cert} {r : Nat} {ns : List Nat}
    (h : checkShapeCanonNat src cert r ns.length = true) :
    NeverStuck ⟨src, ch⟩ (r, ns) :=
  neverStuck_of_checkShape (checkShape_of_checkShapeCanonNat h)

/-- **Canonical `Nat` return value from `checkShapeCanonNat`**: any terminating `Src.run` of a
root passing `checkShapeCanonNat` on `Nat` literals returns a literal `Src.Value.lit n`
(never an unboxed single-field wrapper). -/
theorem canonNat_of_checkShapeCanonNat {src : Src.Program} {cert : SrcShape.Cert}
    {r : Nat} {addr : Ixon.Address} {c : Src.CId}
    (hroot : src.roots[r]? = some (addr, c)) {ns : List Nat}
    (h : checkShapeCanonNat src cert r ns.length = true)
    {k : Nat} {v : Src.Value} (hrun : Src.run src k c (ns.map Src.Value.lit) = .ok v) :
    ∃ n : Nat, v = .lit n := by
  have hcert := certOk_of_checkShapeCanonNat h
  have hnat := natRootOk_of_checkShapeCanonNat h
  unfold SrcShape.natRootOk at hnat
  rw [hroot] at hnat
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnat
  rcases SrcShape.run_ok (SrcShape.sigOk_of_cert hcert) ns hnat.1 k with ht | ⟨w, hw, hval⟩
  · rw [hrun] at ht; cases ht
  · rw [hrun] at hw
    cases hw
    exact hval.nat_inv

/-- **An accepted `Nat` claim under `checkShapeCanonNat` returns the literal `Src.Value.lit y.val`
itself**, eliminating unboxed single-field structure spoofing (`S1-05`). -/
theorem accepted_nat_canon {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat} (hlow : lowerProgram f.fir = .ok prog)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : World.checkWorld prepared.environment.source prog = true)
    {i : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hroot : f.src.roots[i]? = some (addr, root))
    (hexp : f.fir.exports[i]? = some g)
    {as : List G} {y : G}
    (acc : Accepted prepared i (as.map Value.field) (.construct objQName "N" [.field y]))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes i as.length = true) :
    ∃ k, Src.run f.src k root ((as.map ZMod.val).map Src.Value.lit) = .ok (.lit y.val) := by
  obtain ⟨k, val, hrun, hobs⟩ :=
    accepted_nat hf hlow prepared hw hexp acc hcov (checkShape_of_checkShapeCanonNat hshape)
  have e : Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k =
      IxCC.Lam.Erase.Proof.srcRun ⟨f.src, f.checked⟩ (i, as.map ZMod.val) k := rfl
  rw [e] at hrun
  unfold IxCC.Lam.Erase.Proof.srcRun at hrun
  simp only [hroot] at hrun
  obtain ⟨v, hsrc, hval⟩ := Sem.Result.bind_eq_ok_iff.mp hrun
  cases hval
  obtain ⟨n, rfl⟩ := canonNat_of_checkShapeCanonNat hroot
    (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape) hsrc
  have hlitObs : Sem.Lang.obs (S := CheckedProgram)
      ((Lam.Erase.Input.ofProgram f.src f.checked, Src.Value.lit n) :
        Sem.Lang.Val CheckedProgram) = some (.nat n) := rfl
  rw [hlitObs] at hobs
  cases hobs
  exact ⟨k, hsrc⟩

/-- **An enumeration root of the certificate for inductive `D` (`S1-05`)**: root `r` resolves to
`(_, c)`, `cert.insts` lists `(c, [], Nat → … → Nat → .enum D)`, `cert.enums` lists `D`
(`SrcShape.lookupEnum cert.enums D` is `some _`), and `c`'s declared return type ends in
`.const D []` with `some D ≠ src.known.nat` (so `Recheck.resultTy src c ≠ some .nat`). -/
def enumRootCanonOk (src : Src.Program) (cert : SrcShape.Cert) (r n : Nat) (D : Src.CId) : Bool :=
  match src.roots[r]? with
  | some (_, c) =>
    decide ((c, ([] : Src.Levels), arrows (List.replicate n .nat) (.enum D)) ∈ cert.insts) &&
      (SrcShape.lookupEnum cert.enums D).isSome &&
      (match src.decl? c with
        | some d =>
          match (Src.Term.pis d.type).2 with
          | .const d' [] => decide (d' = D) && decide (some D ≠ src.known.nat)
          | _ => false
        | none => false)
  | none => false

/-- **Canonical enumeration shape decision for root `r` on `n` `Nat` arguments (`S1-05`)**:
the certificate passes `SrcShape.certOk` on `src` and root `r` passes `enumRootCanonOk` at `D`. -/
def checkShapeCanonEnum (src : Src.Program) (cert : SrcShape.Cert) (r n : Nat)
    (D : Src.CId) : Bool :=
  SrcShape.certOk src cert && enumRootCanonOk src cert r n D

theorem certOk_of_checkShapeCanonEnum {src : Src.Program} {cert : SrcShape.Cert}
    {r n : Nat} {D : Src.CId}
    (h : checkShapeCanonEnum src cert r n D = true) :
    SrcShape.certOk src cert = true := by
  unfold checkShapeCanonEnum at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem enumRootCanonOk_of_checkShapeCanonEnum {src : Src.Program} {cert : SrcShape.Cert}
    {r n : Nat} {D : Src.CId}
    (h : checkShapeCanonEnum src cert r n D = true) :
    enumRootCanonOk src cert r n D = true := by
  unfold checkShapeCanonEnum at h
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- A root passing `enumRootCanonOk` has `Recheck.resultTy src c ≠ some .nat`. -/
theorem resultTy_ne_nat_of_enumRootCanonOk {src : Src.Program} {cert : SrcShape.Cert}
    {r n : Nat} {addr : Ixon.Address} {c D : Src.CId}
    (hroot : src.roots[r]? = some (addr, c))
    (h : enumRootCanonOk src cert r n D = true) :
    Recheck.resultTy src c ≠ some .nat := by
  unfold enumRootCanonOk at h
  rw [hroot] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hdecl := h.2
  cases hd : src.decl? c with
  | none => rw [hd] at hdecl; simp at hdecl
  | some d =>
    rw [hd] at hdecl
    dsimp only at hdecl
    cases hp : (Src.Term.pis d.type).2 with
    | const d' us =>
      cases us with
      | nil =>
        rw [hp] at hdecl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdecl
        obtain ⟨rfl, hne⟩ := hdecl
        unfold Recheck.resultTy
        rw [hd]
        dsimp only
        rw [hp]
        have hbeq : (some d' == src.known.nat) = false := beq_false_of_ne hne
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        split <;> simp
      | cons _ _ => rw [hp] at hdecl; simp at hdecl
    | _ => rw [hp] at hdecl; simp at hdecl

/-- `checkShapeCanonEnum` implies `checkShape`. -/
theorem checkShape_of_checkShapeCanonEnum {src : Src.Program} {cert : SrcShape.Cert}
    {r n : Nat} {D : Src.CId}
    (h : checkShapeCanonEnum src cert r n D = true) :
    checkShape src cert r n = true := by
  unfold checkShapeCanonEnum at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hcert, henum⟩ := h
  unfold enumRootCanonOk at henum
  unfold checkShape
  simp only [hcert, Bool.true_and]
  cases hr : src.roots[r]? with
  | none => rw [hr] at henum; simp at henum
  | some ac =>
    obtain ⟨addr, c⟩ := ac
    rw [hr] at henum
    simp only [Bool.and_eq_true, decide_eq_true_eq] at henum
    refine List.any_eq_true.mpr
      ⟨(c, ([] : Src.Levels), arrows (List.replicate n .nat) (.enum D)), henum.1.1, ?_⟩
    simp [resultAfter_arrows_nat]

/-- **Progress from `checkShapeCanonEnum`**: a root passing `checkShapeCanonEnum` is never stuck. -/
theorem neverStuck_of_checkShapeCanonEnum {src : Src.Program} {ch : Src.Relevance.Checked}
    {cert : SrcShape.Cert} {r : Nat} {ns : List Nat} {D : Src.CId}
    (h : checkShapeCanonEnum src cert r ns.length D = true) :
    NeverStuck ⟨src, ch⟩ (r, ns) :=
  neverStuck_of_checkShape (checkShape_of_checkShapeCanonEnum h)

/-- **Canonical enumeration return value from `checkShapeCanonEnum`**: any terminating `Src.run`
of a root passing `checkShapeCanonEnum` returns a fieldless constructor declared for `D` with no
parameters and no fields. -/
theorem canonEnum_of_checkShapeCanonEnum {src : Src.Program} {cert : SrcShape.Cert}
    {r : Nat} {addr : Ixon.Address} {root D : Src.CId}
    (hroot : src.roots[r]? = some (addr, root)) {ns : List Nat}
    (h : checkShapeCanonEnum src cert r ns.length D = true)
    {k : Nat} {v : Src.Value} (hrun : Src.run src k root (ns.map Src.Value.lit) = .ok v) :
    ∃ (c : Src.CId) (ls : Src.Levels) (s : Bool) (lv i : Nat) (ty : Src.Term),
      v = .con c ls [] [] ∧ src.decl? c = some (.ctor s lv D i 0 0 ty) := by
  have hcert := certOk_of_checkShapeCanonEnum h
  have henum := enumRootCanonOk_of_checkShapeCanonEnum h
  unfold enumRootCanonOk at henum
  rw [hroot] at henum
  simp only [Bool.and_eq_true, decide_eq_true_eq] at henum
  have hsig := SrcShape.sigOk_of_cert hcert
  rcases SrcShape.run_ok hsig ns henum.1.1 k with ht | ⟨w, hw, hval⟩
  · rw [hrun] at ht; cases ht
  · rw [hrun] at hw
    cases hw
    obtain ⟨c, ls, cs, rfl, hI, hcm⟩ := hval.enum_inv
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨s, lv, ty, hd, -, -⟩ := hsig.enums D cs hI i c hi
    exact ⟨c, ls, s, lv, i, ty, rfl, hd⟩

/-! ## Structured-argument progress (`S2-5`) -/

/-- The result shape of `σ` after argument shapes `argTys`, if `σ` takes them. -/
def resultAfterShapes : List Shape → Shape → Option Shape
  | [], σ => some σ
  | a :: argTys, .fn dom τ => if dom = a then resultAfterShapes argTys τ else none
  | _ :: _, _ => none

theorem resultAfterShapes_sound : ∀ (argTys : List Shape) (σ ρ : Shape),
    resultAfterShapes argTys σ = some ρ → σ = arrows argTys ρ
  | [], σ, ρ, h => by
    simp only [resultAfterShapes, Option.some.injEq] at h
    subst h
    rfl
  | a :: argTys, σ, ρ, h => by
    cases σ with
    | «fn» dom τ =>
      simp only [resultAfterShapes] at h
      split at h
      · rename_i hdom
        subst hdom
        have hτ := resultAfterShapes_sound argTys τ ρ h
        subst hτ
        rfl
      · cases h
    | _ => simp [resultAfterShapes] at h

theorem resultAfterShapes_arrows : ∀ (argTys : List Shape) (ρ : Shape),
    resultAfterShapes argTys (arrows argTys ρ) = some ρ
  | [], _ => rfl
  | a :: argTys, ρ => by
    simp only [arrows, resultAfterShapes, ↓reduceIte]
    exact resultAfterShapes_arrows argTys ρ

theorem resultAfterShapes_replicate_nat : ∀ (n : Nat) (σ : Shape),
    resultAfterShapes (List.replicate n .nat) σ = resultAfter n σ
  | 0, _ => rfl
  | n + 1, σ => by
    cases σ with
    | «fn» dom τ =>
      cases dom with
      | nat =>
        simp only [List.replicate_succ, resultAfterShapes, ↓reduceIte, resultAfter]
        exact resultAfterShapes_replicate_nat n τ
      | _ => simp [List.replicate_succ, resultAfterShapes, resultAfter]
    | _ => simp [List.replicate_succ, resultAfterShapes, resultAfter]

/-- **The structured shape decision for root `r` on argument shapes `argTys` (`S2-5`)**:
the certificate passes `SrcShape.certOk` on `src`, and lists an instance of root `r`'s constant
at no universe levels whose shape takes arguments `argTys` (with any result shape). -/
def checkShapeStructured (src : Src.Program) (cert : SrcShape.Cert) (r : Nat)
    (argTys : List Shape) : Bool :=
  SrcShape.certOk src cert &&
    match src.roots[r]? with
    | some (_, c) => cert.insts.any fun e =>
        decide (e.1 = c) && decide (e.2.1 = ([] : Src.Levels)) &&
          (resultAfterShapes argTys e.2.2).isSome
    | none => false

/-- `SrcShape.certOk` + `SrcShape.structRootOk` implies `checkShapeStructured`. -/
theorem checkShapeStructured_of_structRootOk {src : Src.Program} {cert : SrcShape.Cert}
    {r : Nat} {argTys : List Shape} {retTy : Shape}
    (hcert : SrcShape.certOk src cert = true)
    (hroot : SrcShape.structRootOk src cert r argTys retTy = true) :
    checkShapeStructured src cert r argTys = true := by
  unfold SrcShape.structRootOk at hroot
  unfold checkShapeStructured
  simp only [hcert, Bool.true_and]
  cases hr : src.roots[r]? with
  | none => rw [hr] at hroot; simp at hroot
  | some ac =>
    obtain ⟨addr, c⟩ := ac
    rw [hr] at hroot
    simp only [decide_eq_true_eq] at hroot
    refine List.any_eq_true.mpr ⟨(c, ([] : Src.Levels), arrows argTys retTy), hroot, ?_⟩
    simp [resultAfterShapes_arrows]

/-- `checkShape` is the `List.replicate n .nat` specialization of `checkShapeStructured`. -/
theorem checkShapeStructured_of_checkShape {src : Src.Program} {cert : SrcShape.Cert}
    {r n : Nat} (h : checkShape src cert r n = true) :
    checkShapeStructured src cert r (List.replicate n .nat) = true := by
  unfold checkShape at h
  unfold checkShapeStructured
  simp only [resultAfterShapes_replicate_nat]
  exact h

/-- **Structured progress from `checkShapeStructured` (`S2-5`)**: a root passing
`checkShapeStructured` is neither stuck nor trapping at any clock on shape-valid structured
arguments (`SrcShape.argsOk`), via `SrcShape.neverStuck_structured_checked`. -/
theorem neverStuck_of_checkShapeStructured {src : Src.Program} {cert : SrcShape.Cert}
    {r : Nat} {addr : Ixon.Address} {c : Src.CId}
    (hroot : src.roots[r]? = some (addr, c))
    {argTys : List Shape} {args : List Src.Value}
    (h : checkShapeStructured src cert r argTys = true)
    (hargs : SrcShape.argsOk src cert args argTys) (k : Nat) :
    Src.run src k c args ≠ .stuck ∧ Src.run src k c args ≠ .trap := by
  unfold checkShapeStructured at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hcert, hinst⟩ := h
  rw [hroot] at hinst
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Option.isSome_iff_exists] at hinst
  obtain ⟨⟨c', ls, σ⟩, hmem, ⟨hc, hls⟩, ρ, hρ⟩ := hinst
  have hc : c' = c := hc
  have hls : ls = [] := hls
  have hσ : σ = arrows argTys ρ := resultAfterShapes_sound argTys σ ρ hρ
  subst hc hls hσ
  exact SrcShape.neverStuck_structured_checked hcert hmem hargs k

/-- **Escape-free structured backward simulation (`Fir` → `Src`, `S2-5`)**:
eliminates the `.stuck` disjunct of `Recheck.front_fir_structured_backward` directly from
`checkShapeStructured` and `SrcShape.argsOk` via `Recheck.front_fir_structured_backward_safe`. -/
theorem front_fir_structured_backward_of_shape {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : Recheck.StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {k : Nat} {w : Fir.Val} (hrun : Fir.run f.fir k g firArgs = .ok w)
    {shapes : SrcShape.Cert} {argTys : List Shape}
    (hshape : checkShapeStructured f.src shapes idx argTys = true)
    (hargOk : SrcShape.argsOk f.src shapes srcArgs argTys) :
    ∃ k' v, Src.run f.src k' root srcArgs = .ok v ∧ f.srcObs v = Fir.obsV w :=
  Recheck.front_fir_structured_backward_safe hf hsrc hexp hargs hcov hrun
    (fun k' => (neverStuck_of_checkShapeStructured hsrc hshape hargOk k').1)

/-- **Non-lossy escape-free structured backward simulation (`Fir` → `Src`, `S2-5`)**:
eliminates the `.stuck` disjunct via `checkShapeStructured` and retains the full
`Recheck.StructuredOutRel` (preserving kept erased sibling fields). -/
theorem front_fir_structured_backward_rel_of_shape {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : Recheck.StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {k : Nat} {w : Fir.Val} (hrun : Fir.run f.fir k g firArgs = .ok w)
    {shapes : SrcShape.Cert} {argTys : List Shape}
    (hshape : checkShapeStructured f.src shapes idx argTys = true)
    (hargOk : SrcShape.argsOk f.src shapes srcArgs argTys) :
    ∃ k' v, Src.run f.src k' root srcArgs = .ok v ∧
      Recheck.StructuredOutRel f v w ∧ f.srcObs v = Fir.obsV w :=
  Recheck.front_fir_structured_backward_rel_safe hf hsrc hexp hargs hcov hrun
    (fun k' => (neverStuck_of_checkShapeStructured hsrc hshape hargOk k').1)

/-! ## Axiom Footprint Pins -/

/--
info: 'IxCC.AiurBackend.Progress.neverStuck_of_checkShapeCanonNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms neverStuck_of_checkShapeCanonNat

/--
info: 'IxCC.AiurBackend.Progress.canonNat_of_checkShapeCanonNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms canonNat_of_checkShapeCanonNat

/--
info: 'IxCC.AiurBackend.Progress.accepted_nat_canon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms accepted_nat_canon

/--
info: 'IxCC.AiurBackend.Progress.neverStuck_of_checkShapeCanonEnum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms neverStuck_of_checkShapeCanonEnum

/--
info: 'IxCC.AiurBackend.Progress.canonEnum_of_checkShapeCanonEnum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms canonEnum_of_checkShapeCanonEnum

/--
info: 'IxCC.AiurBackend.Progress.neverStuck_of_checkShapeStructured' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms neverStuck_of_checkShapeStructured

/--
info: 'IxCC.AiurBackend.Progress.front_fir_structured_backward_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms front_fir_structured_backward_of_shape

/--
info: 'IxCC.AiurBackend.Progress.front_fir_structured_backward_rel_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms front_fir_structured_backward_rel_of_shape

end IxCC.AiurBackend.Progress
