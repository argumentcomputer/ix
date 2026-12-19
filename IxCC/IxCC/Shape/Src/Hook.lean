import IxCC.Shape.Src.Check

/-!
# The shape check on the recheck path (`IxCC.Shape.Src.Hook`; was `IxCCCorrect.ShapeHook`)

`Recheck.sound` leaves one escape: "or the source goes wrong". `IxCCCorrect.Shape2Check`
removes it for a root whose shape certificate checks, from three hypotheses beyond the
artifact: `certOk` is true, the root's instance is in the certificate, and the root's
readback type is `Nat`. This module turns the three into **what a checker computes**, so
that "the checker accepted" is the only hypothesis left:

* `tys_nat_of_resultTy`: the readback type of a root (`Front.tys`, by `Recheck.rootTy`)
  is `Nat` when the root's declared result type is the pinned `Nat`
  (`Recheck.resultTy`), a test on the checked source alone.
* `natRootOk src sc r n`: root `r` has the instance `Nat → … → Nat → Nat` (`n`
  parameters) in the certificate `sc`, and its declared result type is `Nat`.
* `runShaped cfg P c sc arities`: **the recheck path with the shape check**:
  `Recheck.run`, then `certOk` on the checked source the run made, then `natRootOk` for
  each root at its stated parameter count (`rootOk`: a `Nat` root, or an enumeration
  root every constructor of which the root's view reads back). It only *checks* `sc`; the producer of `sc`
  (`IxCCCorrect.Shape2Produce`, unproved) is not on this path.
* `runShaped_sound`: `Recheck.sound` with no "source goes wrong" case, for every covered
  input of a stated root, from `runShaped … = .ok a` alone.
* `rcRunShaped`, `rcRunShaped_sound`: the same on the reference-counted path for `Nat`
  roots (at the end); `rcRunShapedTree` (`IxCC.Shape.Src.Tree`) adds enumeration and tree roots.
* `neverStuck_checked`: the unviewed statement, for any result shape: the checked
  source (not the source viewed at readback types) is stuck or trapping at no clock.
  This is the proposition `Compose.NeverStuck` of the circuit back end, with never-trap
  added.

The interface another lane needs is two functions and one theorem: `certOk` (or
`runShaped`), `natRootOk`, and `runShaped_sound`. Nothing in `IxCC/Recheck` changes: the
shape certificate travels beside `Recheck.Cert`, not inside it.
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.X86
open IxCC.Sem (Lang Obs Result)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Progress
open IxCC.Shape (Shape arrows)

/-- A root's readback type is `Nat` when its declared result type is the pinned `Nat`. -/
theorem tys_nat_of_resultTy {f : Recheck.Front} {r : Nat} {addr : Ixon.Address} {c : CId}
    (hroot : f.src.roots[r]? = some (addr, c)) (h : Recheck.resultTy f.src c = some .nat) :
    f.tys r = some ({}, .nat) := by
  simp [Recheck.Front.tys, hroot, Recheck.rootTy, h]

/-- **A `Nat` root of the certificate**: root `r` has the instance of `n` `Nat`
parameters and a `Nat` result, and its declared result type is `Nat`. -/
def natRootOk (src : Src.Program) (sc : Cert) (r n : Nat) : Bool :=
  match src.roots[r]? with
  | some (_, c) =>
    decide ((c, ([] : Levels), arrows (List.replicate n .nat) .nat) ∈ sc.insts) &&
      decide (Recheck.resultTy src c = some .nat)
  | none => false

/-- Diagnostic text for a refused `natRootOk src sc r n`: which conjunct failed. Not read by
any check. -/
def natRootMiss (src : Src.Program) (sc : Cert) (r n : Nat) : String :=
  match src.roots[r]? with
  | none => s!"there is no root {r}"
  | some (_, c) =>
    if Recheck.resultTy src c != some .nat then
      "its declared result type is not Nat"
    else
      match (sc.insts.filter (·.1 == c)).length with
      | 0 => "the shape producer proposed no instance for it"
      | k => s!"the shape producer proposed {k} instance(s) for it, none at {n} Nat parameters"

/-- Each root from `r` on is a `Nat` root at its stated parameter count. -/
def rootsOk (src : Src.Program) (sc : Cert) : Nat → List Nat → Bool
  | _, [] => true
  | r, n :: rest => natRootOk src sc r n && rootsOk src sc (r + 1) rest

theorem rootsOk_get {src : Src.Program} {sc : Cert} : ∀ (arities : List Nat) (r0 : Nat),
    rootsOk src sc r0 arities = true → ∀ (i n : Nat), arities[i]? = some n →
    natRootOk src sc (r0 + i) n = true
  | [], _, _, i, n, hi => by simp at hi
  | m :: rest, r0, h, i, n, hi => by
    simp only [rootsOk, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact h.1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have := rootsOk_get rest (r0 + 1) h.2 i n hi
      have e : r0 + (i + 1) = r0 + 1 + i := by omega
      rw [e]
      exact this

/-- **Functional progress from the two checks**: no clock at which the viewed source is
stuck, traps, or returns a value its root's view rejects. -/
theorem neverWrong_of_check {f : Recheck.Front} {sc : Cert} (h : certOk f.src sc = true)
    {r : Nat} (ns : List Nat) (hn : natRootOk f.src sc r ns.length = true) :
    NeverWrong f.source (r, ns) := by
  unfold natRootOk at hn
  cases hroot : f.src.roots[r]? with
  | none => simp [hroot] at hn
  | some e =>
    obtain ⟨addr, c⟩ := e
    simp only [hroot, Bool.and_eq_true, decide_eq_true_eq] at hn
    exact neverWrong_of_cert_nat h hroot ns hn.1 (.inr (tys_nat_of_resultTy hroot hn.2))

/-- **Never stuck and never a trap, unviewed.** The checked source itself (no root
view), at a root of any result shape the certificate gives it. -/
theorem neverStuck_checked {src : Src.Program} {ch : Src.Relevance.Checked} {sc : Cert}
    (h : certOk src sc = true) {r : Nat} {addr : Ixon.Address} {c : CId}
    (hroot : src.roots[r]? = some (addr, c)) (ns : List Nat) {ρ : Shape}
    (hc : (c, ([] : Levels), arrows (List.replicate ns.length .nat) ρ) ∈ sc.insts) (k : Nat) :
    Lang.run (⟨src, ch⟩ : CheckedProgram) (r, ns) k ≠ .stuck ∧
      Lang.run (⟨src, ch⟩ : CheckedProgram) (r, ns) k ≠ .trap := by
  have e : Lang.run (⟨src, ch⟩ : CheckedProgram) (r, ns) k =
      IxCC.Lam.Erase.Proof.srcRun ⟨src, ch⟩ (r, ns) k := rfl
  unfold IxCC.Lam.Erase.Proof.srcRun at e
  simp only [hroot] at e
  rcases run_ok (sig := sc.sig) (sigOk_of_cert h) ns hc k with hr | ⟨v, hr, _⟩
  · rw [hr] at e
    have e' : Lang.run (⟨src, ch⟩ : CheckedProgram) (r, ns) k = .timeout := e
    rw [e']
    exact ⟨fun hw => (by cases hw), fun hw => (by cases hw)⟩
  · rw [hr] at e
    have e' : Lang.run (⟨src, ch⟩ : CheckedProgram) (r, ns) k =
        .ok (IxCC.Lam.Erase.Input.ofProgram src ch, v) := e
    rw [e']
    exact ⟨fun hw => (by cases hw), fun hw => (by cases hw)⟩

/-- **An enumeration root of the certificate, on a front**: root `r` has the instance of
`n` `Nat` parameters and a result that is an enumeration of the certificate, none of
whose constructors has a universe parameter and each of which the root's view reads
back (finitely many evaluations of the view). -/
def enumRootOk (f : Recheck.Front) (sc : Cert) (r n : Nat) : Bool :=
  match f.src.roots[r]? with
  | some (_, c) =>
    sc.enums.any fun e =>
      decide (lookupEnum sc.enums e.1 = some e.2) &&
      decide ((c, ([] : Levels), arrows (List.replicate n .nat) (.enum e.1)) ∈ sc.insts) &&
      e.2.all fun c' =>
        decide ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked).lvls c' = 0) &&
        (f.view r (Lang.obs (S := CheckedProgram)
          ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, Value.con c' [] [] []) :
            Lang.Val CheckedProgram))).isSome
  | none => false

/-- **Functional progress at an enumeration root, from the two checks.** -/
theorem neverWrong_of_enumRoot {f : Recheck.Front} {sc : Cert} (h : certOk f.src sc = true)
    {r : Nat} (ns : List Nat) (hn : enumRootOk f sc r ns.length = true) :
    NeverWrong f.source (r, ns) := by
  unfold enumRootOk at hn
  cases hroot : f.src.roots[r]? with
  | none => simp [hroot] at hn
  | some e =>
    obtain ⟨addr, c⟩ := e
    simp only [hroot] at hn
    obtain ⟨⟨B, cs⟩, -, he⟩ := List.any_eq_true.1 hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨hB, hc⟩, hall⟩ := he
    refine neverWrong_of_cert_enum h hroot ns hc hB ?_
    intro c' hc'
    have hc2 := List.all_eq_true.1 hall c' hc'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
    refine ⟨hc2.1, ?_⟩
    intro hnone
    have h2 := hc2.2
    rw [hnone] at h2
    exact Bool.noConfusion h2

/-- A root the corollaries read: a `Nat` root or an enumeration root. -/
def rootOk (f : Recheck.Front) (sc : Cert) (r n : Nat) : Bool :=
  natRootOk f.src sc r n || enumRootOk f sc r n

/-- Each root from `r` on is a `Nat` or enumeration root at its stated parameter count. -/
def frontRootsOk (f : Recheck.Front) (sc : Cert) : Nat → List Nat → Bool
  | _, [] => true
  | r, n :: rest => rootOk f sc r n && frontRootsOk f sc (r + 1) rest

theorem frontRootsOk_get {f : Recheck.Front} {sc : Cert} : ∀ (arities : List Nat) (r0 : Nat),
    frontRootsOk f sc r0 arities = true → ∀ (i n : Nat), arities[i]? = some n →
    rootOk f sc (r0 + i) n = true
  | [], _, _, i, n, hi => by simp at hi
  | m :: rest, r0, h, i, n, hi => by
    simp only [frontRootsOk, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact h.1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have := frontRootsOk_get rest (r0 + 1) h.2 i n hi
      have e : r0 + (i + 1) = r0 + 1 + i := by omega
      rw [e]
      exact this

/-- What the shaped recheck path refuses with. -/
inductive Refusal where
  /-- the recheck path declined or rejected the program -/
  | recheck (e : Recheck.Err)
  /-- the shape certificate does not check, or a root is not a `Nat` root of its stated
  parameter count -/
  | shape

/-- **The shape check on an artifact the recheck path made**: the certificate checks on
its checked source, and each root is a `Nat` or enumeration root at its stated parameter
count. This is what `compile` calls, having run the replay itself. -/
def checkShaped (a : Recheck.Artifact) (sc : Cert) (arities : List Nat) : Bool :=
  certOk a.src sc && frontRootsOk a.front sc 0 arities

/-- **`Recheck.sound` with no escape, from the replay and the shape check.** -/
theorem checkShaped_sound {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (hrun : Recheck.run cfg P c = .ok a) {sc : Cert}
    {arities : List Nat} (h : checkShaped a sc arities = true)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) (r : Nat) (ns : List Nat)
    (hr : arities[r]? = some ns.length) (hi : a.front.Covered c (r, ns)) :
    (∀ k w, Lang.run (a.linked D) (r, ns) k = .ok w →
      ∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) (r, ns) k' = .ok v ∧
        a.front.view r (Lang.obs v) = some w) ∧
    (∀ k, ¬ (Lang.run (a.linked D) (r, ns) k).GoesWrong) := by
  simp only [checkShaped, Bool.and_eq_true] at h
  have hn := frontRootsOk_get arities 0 h.2 r ns.length hr
  rw [Nat.zero_add] at hn
  refine recheck_sound_of_neverWrong hrun D hD (r, ns) hi ?_
  unfold rootOk at hn
  simp only [Bool.or_eq_true] at hn
  rcases hn with hn | hn
  · exact neverWrong_of_check (f := a.front) h.1 ns hn
  · exact neverWrong_of_enumRoot (f := a.front) h.1 ns hn

/-- **The recheck path with the shape check.** `arities` states, root by root from root
0, how many `Nat` parameters the root takes; each must be a `Nat` root or an enumeration
root (`rootOk`). The shape certificate `sc` is only checked. -/
def runShaped (cfg : Recheck.Config) (P : Src.Program) (c : Recheck.Cert) (sc : Cert)
    (arities : List Nat) : Except Refusal Recheck.Artifact :=
  match Recheck.run cfg P c with
  | .error e => .error (.recheck e)
  | .ok a =>
    if certOk a.src sc && frontRootsOk a.front sc 0 arities then .ok a else .error .shape

/-- What `runShaped` accepted, `Recheck.run` made, and the two checks hold of it. -/
theorem runShaped_ok {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {sc : Cert}
    {arities : List Nat} {a : Recheck.Artifact} (h : runShaped cfg P c sc arities = .ok a) :
    Recheck.run cfg P c = .ok a ∧ certOk a.src sc = true ∧
      frontRootsOk a.front sc 0 arities = true := by
  unfold runShaped at h
  cases hrun : Recheck.run cfg P c with
  | error e => simp [hrun] at h
  | ok a' =>
    simp only [hrun] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      exact ⟨rfl, hc.1, hc.2⟩
    · cases h

/-- **`Recheck.sound` with no escape, from the checker's acceptance alone.** If the
shaped recheck path accepts, then for every covered input of a root at its stated
parameter count: a value the object returns is the view of a value SrcEval returns, and
the object goes wrong at no clock. There is no "or the source goes wrong". -/
theorem runShaped_sound {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {sc : Cert}
    {arities : List Nat} {a : Recheck.Artifact} (h : runShaped cfg P c sc arities = .ok a)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) (r : Nat) (ns : List Nat)
    (hr : arities[r]? = some ns.length) (hi : a.front.Covered c (r, ns)) :
    (∀ k w, Lang.run (a.linked D) (r, ns) k = .ok w →
      ∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) (r, ns) k' = .ok v ∧
        a.front.view r (Lang.obs v) = some w) ∧
    (∀ k, ¬ (Lang.run (a.linked D) (r, ns) k).GoesWrong) := by
  obtain ⟨hrun, hcert, hroots⟩ := runShaped_ok h
  have hn := frontRootsOk_get arities 0 hroots r ns.length hr
  rw [Nat.zero_add] at hn
  refine recheck_sound_of_neverWrong hrun D hD (r, ns) hi ?_
  unfold rootOk at hn
  simp only [Bool.or_eq_true] at hn
  rcases hn with hn | hn
  · exact neverWrong_of_check (f := a.front) hcert ns hn
  · exact neverWrong_of_enumRoot (f := a.front) hcert ns hn

/-! ## Any view, and the reference-counted path -/

/-- **Functional progress of a viewed checked source from a shape signature, whatever
the view** (`neverWrong_of_shape` without a front): a shaped root on `Nat` arguments is
never stuck and never traps, and its result is accepted by any view that accepts every
value of the result shape. -/
theorem neverWrong_of_shape_view {src : Src.Program} {ch : Src.Relevance.Checked} {sig : Sig}
    {view : Nat → Option Obs → Option (Option Obs)} (hsig : SigOk src sig) {r : Nat}
    {addr : Ixon.Address} {c : CId} (hroot : src.roots[r]? = some (addr, c)) (ns : List Nat)
    {ρ : Shape} (hc : sig.inst c [] (arrows (List.replicate ns.length .nat) ρ))
    (hview : ∀ v, ValOk src sig v ρ → view r (Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram src ch, v) : Lang.Val CheckedProgram)) ≠ none) :
    NeverWrong (⟨⟨src, ch⟩, view⟩ : Source) (r, ns) := by
  rw [neverWrong_iff]
  intro k
  have e : Lang.run (⟨⟨src, ch⟩, view⟩ : Source).prog (r, ns) k =
      IxCC.Lam.Erase.Proof.srcRun ⟨src, ch⟩ (r, ns) k := rfl
  unfold IxCC.Lam.Erase.Proof.srcRun at e
  simp only [hroot] at e
  rcases run_ok hsig ns hc k with hr | ⟨v, hr, hv⟩
  · rw [hr] at e
    constructor
    · rw [e]
      intro hw
      exact hw
    · intro v hv
      rw [e] at hv
      cases hv
  · rw [hr] at e
    constructor
    · rw [e]
      intro hw
      exact hw
    · intro v' hv'
      rw [e] at hv'
      cases hv'
      exact hview v hv

/-- On the reference-counted path too, a root's readback type is `Nat` when its
declared result type is. -/
theorem rc_tys_nat_of_resultTy {f : Recheck.RcReplay.Front} {r : Nat} {addr : Ixon.Address}
    {c : CId} (hroot : f.src.roots[r]? = some (addr, c))
    (h : Recheck.resultTy f.src c = some .nat) : f.tys r = some ({}, .nat) := by
  simp [Recheck.RcReplay.Front.tys, hroot, Recheck.rootTy, h]

/-- The tree view at a root read back as `Nat` accepts every value of shape `nat`. -/
theorem rc_view_nat_ok {f : Recheck.RcReplay.Front} {sig : Sig} {r : Nat}
    (hty : f.tys r = some ({}, .nat)) (v : Value) (hv : ValOk f.src sig v .nat) :
    f.view r (Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, v) : Lang.Val CheckedProgram)) ≠ none := by
  obtain ⟨n, rfl⟩ := hv.nat_inv
  have ho : Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, Value.lit n) : Lang.Val CheckedProgram) =
      some (.nat n) := by
    show (IxCC.Lam.Erase.eraseVal _ (Value.lit n)).bind IxCC.Lam.Erase.Proof.obsV = some (.nat n)
    simp [IxCC.Lam.Erase.eraseVal_eq_lit, IxCC.Lam.Erase.Proof.obsV]
  rw [ho]
  simp [Recheck.RcReplay.Front.view, Recheck.RcReplay.treeViewOf, hty,
    IxCC.Rt.Rc.Procs.Readback.treeView]

/-- **Functional progress on the reference-counted path from the two checks.** -/
theorem rc_neverWrong_of_check {f : Recheck.RcReplay.Front} {sc : Cert}
    (h : certOk f.src sc = true) {r : Nat} (ns : List Nat)
    (hn : natRootOk f.src sc r ns.length = true) : NeverWrong f.source (r, ns) := by
  unfold natRootOk at hn
  cases hroot : f.src.roots[r]? with
  | none => simp [hroot] at hn
  | some e =>
    obtain ⟨addr, c⟩ := e
    simp only [hroot, Bool.and_eq_true, decide_eq_true_eq] at hn
    exact neverWrong_of_shape_view (sig := sc.sig) (view := f.view) (sigOk_of_cert h) hroot ns
      hn.1 (rc_view_nat_ok (rc_tys_nat_of_resultTy hroot hn.2))

/-- **`RcReplay.soundUnified` for a shaped root of any result shape, given that the tree view
reads the shape.** The reference-counted path reads first-order constructor trees
back, so a root may return a list or a tree. What is left as a hypothesis is `hview`:
the root's view accepts every value of the result shape. For `nat` it is
`rc_view_nat_ok`; for a data entry it is a statement about erasure (unboxing, kept
fields, constructor tags) at that entry, not proved here. -/
theorem rc_sound_of_shape {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok a) {sig : Sig}
    (hsig : SigOk a.front.src sig) {r : Nat} {addr : Ixon.Address} {root : CId}
    (hroot : a.front.src.roots[r]? = some (addr, root)) (ns : List Nat) {ρ : Shape}
    (hc : sig.inst root [] (arrows (List.replicate ns.length .nat) ρ))
    (hview : ∀ v, ValOk a.front.src sig v ρ → a.front.view r (Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram a.front.src a.front.checked, v) :
        Lang.Val CheckedProgram)) ≠ none)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) (hi : a.front.Covered c (r, ns)) :
    (∀ k w, Lang.run (a.linked D) (r, ns) k = .ok w →
      ∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) (r, ns) k' = .ok v ∧
        a.front.view r (Lang.obs v) = some w) ∧
    (∀ k, ¬ (Lang.run (a.linked D) (r, ns) k).GoesWrong) :=
  rc_sound_of_neverWrong h D hD (r, ns) hi
    (neverWrong_of_shape_view (view := a.front.view) hsig hroot ns hc hview)


/-! ## The reference-counted path, `Nat` roots (its name and statement as integrated; the
enumeration and tree roots are `rcRunShapedTree`, `IxCC.Shape.Src.Tree`) -/

/-- **The reference-counted recheck path with the shape check.** As `runShaped`. -/
def rcRunShaped (cfg : Recheck.Config) (P : Src.Program) (c : Recheck.RcReplay.Cert) (sc : Cert)
    (arities : List Nat) : Except Refusal Recheck.RcReplay.Artifact :=
  match Recheck.RcReplay.runUnified cfg P c with
  | .error e => .error (.recheck e)
  | .ok a =>
    if certOk a.front.src sc && rootsOk a.front.src sc 0 arities then .ok a else .error .shape

/-- **`RcReplay.soundUnified` with no escape, from the checker's acceptance alone**, for the
roots with a `Nat` result. -/
theorem rcRunShaped_sound {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {sc : Cert} {arities : List Nat} {a : Recheck.RcReplay.Artifact}
    (h : rcRunShaped cfg P c sc arities = .ok a) (D : X86.Driver)
    (hD : D.Ok a.backend.encoded.text.size) (r : Nat) (ns : List Nat)
    (hr : arities[r]? = some ns.length) (hi : a.front.Covered c (r, ns)) :
    (∀ k w, Lang.run (a.linked D) (r, ns) k = .ok w →
      ∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) (r, ns) k' = .ok v ∧
        a.front.view r (Lang.obs v) = some w) ∧
    (∀ k, ¬ (Lang.run (a.linked D) (r, ns) k).GoesWrong) := by
  unfold rcRunShaped at h
  cases hrun : Recheck.RcReplay.runUnified cfg P c with
  | error e => simp [hrun] at h
  | ok a' =>
    simp only [hrun] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      have hn := rootsOk_get arities 0 hc.2 r ns.length hr
      rw [Nat.zero_add] at hn
      exact rc_sound_of_neverWrong hrun D hD (r, ns) hi (rc_neverWrong_of_check hc.1 ns hn)
    · cases h

/-! ## Structured arguments -/

/-- **Structured arguments match their shapes**: pointwise `ValOk src sc.sig` along
`args` and `argTys` (reducible to `ValsOk src sc.sig args argTys`, the pointwise
equal-length relation on values and shapes). -/
abbrev argsOk (src : Src.Program) (sc : Cert) (args : List Value) (argTys : List Shape) : Prop :=
  ValsOk src sc.sig args argTys

theorem argsOk_nil {src : Src.Program} {sc : Cert} : argsOk src sc [] [] := .nil

theorem argsOk_cons {src : Src.Program} {sc : Cert} {v : Value} {vs : List Value}
    {σ : Shape} {σs : List Shape} (hv : ValOk src sc.sig v σ) (hvs : argsOk src sc vs σs) :
    argsOk src sc (v :: vs) (σ :: σs) :=
  .cons hv hvs

theorem argsOk_length {src : Src.Program} {sc : Cert} :
    ∀ {args : List Value} {argTys : List Shape},
      argsOk src sc args argTys → args.length = argTys.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ hvs => by simp [argsOk_length hvs]

theorem argsOk_append {src : Src.Program} {sc : Cert} :
    ∀ {xs₁ xs₂ : List Value} {τs₁ τs₂ : List Shape},
      argsOk src sc xs₁ τs₁ → argsOk src sc xs₂ τs₂ →
      argsOk src sc (xs₁ ++ xs₂) (τs₁ ++ τs₂)
  | [], _, [], _, .nil, h₂ => h₂
  | _ :: _, _, _ :: _, _, .cons hv h₁, h₂ => .cons hv (argsOk_append h₁ h₂)

theorem argsOk_lits {src : Src.Program} {sc : Cert} :
    ∀ (ns : List Nat), argsOk src sc (ns.map Value.lit) (List.replicate ns.length .nat)
  | [] => .nil
  | _ :: ns => .cons .lit (argsOk_lits ns)

theorem argsOk_iff_getElem? {src : Src.Program} {sc : Cert} :
    ∀ {args : List Value} {argTys : List Shape},
      argsOk src sc args argTys ↔
        args.length = argTys.length ∧
          ∀ (i : Nat) (v : Value) (σ : Shape),
            args[i]? = some v → argTys[i]? = some σ → ValOk src sc.sig v σ
  | [], [] => ⟨fun _ => ⟨rfl, fun _ _ _ h _ => by simp at h⟩, fun _ => .nil⟩
  | [], _ :: _ => ⟨fun h => (by cases h), fun ⟨hlen, _⟩ => (by simp at hlen)⟩
  | _ :: _, [] => ⟨fun h => (by cases h), fun ⟨hlen, _⟩ => (by simp at hlen)⟩
  | v :: vs, σ :: σs => by
    constructor
    · intro h
      cases h with
      | cons hv hvs =>
        obtain ⟨hlen, hall⟩ := (argsOk_iff_getElem? (args := vs) (argTys := σs)).1 hvs
        refine ⟨by simp [hlen], fun i v' σ' hv' hσ' => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hv' hσ'
          subst hv' hσ'
          exact hv
        | succ i =>
          simp only [List.getElem?_cons_succ] at hv' hσ'
          exact hall i v' σ' hv' hσ'
    · rintro ⟨hlen, hall⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      refine .cons (hall 0 v σ rfl rfl) ?_
      exact (argsOk_iff_getElem? (args := vs) (argTys := σs)).2
        ⟨hlen, fun i v' σ' hv' hσ' => hall (i + 1) v' σ' hv' hσ'⟩

theorem argsOk_of_getElem {src : Src.Program} {sc : Cert}
    {args : List Value} {argTys : List Shape}
    (hlen : args.length = argTys.length)
    (h : ∀ (i : Nat) (h1 : i < args.length) (h2 : i < argTys.length),
      ValOk src sc.sig args[i] argTys[i]) :
    argsOk src sc args argTys := by
  refine argsOk_iff_getElem?.2 ⟨hlen, fun i v σ hv hσ => ?_⟩
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hv
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 hσ
  exact h i h1 h2

/-- **Structured progress with result shape.** On a program whose shape certificate checks,
running a constant `c` whose certificate instance is `arrows argTys ρ` on shape-valid
structured arguments `args` times out or returns a value of shape `ρ` at every clock `k`. -/
theorem run_structured_ok {src : Src.Program} {sc : Cert} (h : certOk src sc = true)
    {c : CId} {argTys : List Shape} {ρ : Shape}
    (hc : (c, ([] : Levels), arrows argTys ρ) ∈ sc.insts)
    {args : List Value} (hargs : argsOk src sc args argTys) (k : Nat) :
    Src.run src k c args = .timeout ∨ ∃ v, Src.run src k c args = .ok v ∧ ValOk src sc.sig v ρ :=
  run_ok_vals (sig := sc.sig) (sigOk_of_cert h) args argTys hargs hc k

/-- **Never stuck and never a trap on structured arguments.** Generalizes
`neverStuck_checked` from `Nat`-only arguments to arbitrary shape-valid `Value` lists. -/
theorem neverStuck_structured_checked {src : Src.Program} {sc : Cert}
    (h : certOk src sc = true) {c : CId} {argTys : List Shape} {ρ : Shape}
    (hc : (c, ([] : Levels), arrows argTys ρ) ∈ sc.insts)
    {args : List Value} (hargs : argsOk src sc args argTys) (k : Nat) :
    Src.run src k c args ≠ .stuck ∧ Src.run src k c args ≠ .trap := by
  rcases run_structured_ok h hc hargs k with hr | ⟨_, hr, _⟩
  · rw [hr]
    exact ⟨fun hw => (by cases hw), fun hw => (by cases hw)⟩
  · rw [hr]
    exact ⟨fun hw => (by cases hw), fun hw => (by cases hw)⟩

/-- Structured runs of a checked constant never go wrong (`Result.GoesWrong`) at any clock. -/
theorem not_goesWrong_structured_checked {src : Src.Program} {sc : Cert}
    (h : certOk src sc = true) {c : CId} {argTys : List Shape} {ρ : Shape}
    (hc : (c, ([] : Levels), arrows argTys ρ) ∈ sc.insts)
    {args : List Value} (hargs : argsOk src sc args argTys) (k : Nat) :
    ¬ (Src.run src k c args).GoesWrong := by
  rcases run_structured_ok h hc hargs k with hr | ⟨_, hr, _⟩
  · rw [hr]
    exact Result.not_goesWrong_timeout
  · rw [hr]
    exact Result.not_goesWrong_ok _

/-- **A structured root of the certificate**: root `r` resolves to some constant `c`
that has the instance `arrows argTys retTy` at no universe levels in `sc.insts`. -/
def structRootOk (src : Src.Program) (sc : Cert) (r : Nat) (argTys : List Shape)
    (retTy : Shape) : Bool :=
  match src.roots[r]? with
  | some (_, c) => decide ((c, ([] : Levels), arrows argTys retTy) ∈ sc.insts)
  | none => false

/-- What `structRootOk = true` establishes: root `r` resolves to some `(addr, c)` whose
certificate instance is `arrows argTys retTy`. -/
theorem structRootOk_spec {src : Src.Program} {sc : Cert} {r : Nat}
    {argTys : List Shape} {retTy : Shape}
    (hr : structRootOk src sc r argTys retTy = true) :
    ∃ addr c, src.roots[r]? = some (addr, c) ∧
      (c, ([] : Levels), arrows argTys retTy) ∈ sc.insts := by
  unfold structRootOk at hr
  cases hroot : src.roots[r]? with
  | none => simp [hroot] at hr
  | some e =>
    obtain ⟨addr, c⟩ := e
    simp only [hroot, decide_eq_true_eq] at hr
    exact ⟨addr, c, rfl, hr⟩

/-- At a known root `(addr, c)`, `structRootOk` supplies the certificate instance. -/
theorem structRootOk_inst {src : Src.Program} {sc : Cert} {r : Nat}
    {addr : Ixon.Address} {c : CId} (hroot : src.roots[r]? = some (addr, c))
    {argTys : List Shape} {retTy : Shape}
    (hr : structRootOk src sc r argTys retTy = true) :
    (c, ([] : Levels), arrows argTys retTy) ∈ sc.insts := by
  unfold structRootOk at hr
  simp only [hroot, decide_eq_true_eq] at hr
  exact hr

/-- Each root from `r` on is a structured root at its stated argument and result shapes. -/
def structRootsOk (src : Src.Program) (sc : Cert) : Nat → List (List Shape × Shape) → Bool
  | _, [] => true
  | r, (argTys, retTy) :: rest =>
    structRootOk src sc r argTys retTy && structRootsOk src sc (r + 1) rest

theorem structRootsOk_get {src : Src.Program} {sc : Cert} :
    ∀ (sigs : List (List Shape × Shape)) (r0 : Nat),
      structRootsOk src sc r0 sigs = true →
      ∀ (i : Nat) (argTys : List Shape) (retTy : Shape),
        sigs[i]? = some (argTys, retTy) →
        structRootOk src sc (r0 + i) argTys retTy = true
  | [], _, _, _, _, _, hi => by simp at hi
  | (_, _) :: rest, r0, h, i, argTys, retTy, hi => by
    simp only [structRootsOk, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact h.1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have := structRootsOk_get rest (r0 + 1) h.2 i argTys retTy hi
      have e : r0 + (i + 1) = r0 + 1 + i := by omega
      rw [e]
      exact this

/-- `natRootOk` is a special case of `structRootOk` at `List.replicate n .nat` and `.nat`. -/
theorem natRootOk_imp_structRootOk {src : Src.Program} {sc : Cert} {r n : Nat}
    (hn : natRootOk src sc r n = true) :
    structRootOk src sc r (List.replicate n .nat) .nat = true := by
  unfold natRootOk at hn
  unfold structRootOk
  cases hroot : src.roots[r]? with
  | none => simp [hroot] at hn
  | some e =>
    simp only [hroot, Bool.and_eq_true] at hn ⊢
    exact hn.1

/-- **Structured progress with result shape, from the two Boolean checks (`certOk` and
`structRootOk`).** -/
theorem run_structured_of_check {src : Src.Program} {sc : Cert}
    (h : certOk src sc = true) {r : Nat} {addr : Ixon.Address} {c : CId}
    (hroot : src.roots[r]? = some (addr, c)) {argTys : List Shape} {retTy : Shape}
    (hr : structRootOk src sc r argTys retTy = true)
    {args : List Value} (hargs : argsOk src sc args argTys) (k : Nat) :
    Src.run src k c args = .timeout ∨
      ∃ v, Src.run src k c args = .ok v ∧ ValOk src sc.sig v retTy :=
  run_structured_ok h (structRootOk_inst hroot hr) hargs k

/-- **Never stuck and never a trap on structured arguments, from the two Boolean checks
(`certOk` and `structRootOk`).** -/
theorem neverStuck_structured_of_check {src : Src.Program} {sc : Cert}
    (h : certOk src sc = true) {r : Nat} {addr : Ixon.Address} {c : CId}
    (hroot : src.roots[r]? = some (addr, c)) {argTys : List Shape} {retTy : Shape}
    (hr : structRootOk src sc r argTys retTy = true)
    {args : List Value} (hargs : argsOk src sc args argTys) (k : Nat) :
    Src.run src k c args ≠ .stuck ∧ Src.run src k c args ≠ .trap :=
  neverStuck_structured_checked h (structRootOk_inst hroot hr) hargs k

/-- Existential form of `neverStuck_structured_of_check`, when `src.roots[r]?` has not
yet been destructured by the caller. -/
theorem neverStuck_structured_of_check_exists {src : Src.Program} {sc : Cert}
    (h : certOk src sc = true) {r : Nat} {argTys : List Shape} {retTy : Shape}
    (hr : structRootOk src sc r argTys retTy = true)
    {args : List Value} (hargs : argsOk src sc args argTys) :
    ∃ addr c, src.roots[r]? = some (addr, c) ∧
      ∀ k, Src.run src k c args ≠ .stuck ∧ Src.run src k c args ≠ .trap := by
  obtain ⟨addr, c, hroot, hc⟩ := structRootOk_spec hr
  exact ⟨addr, c, hroot, fun k => neverStuck_structured_checked h hc hargs k⟩

end IxCC.SrcShape
