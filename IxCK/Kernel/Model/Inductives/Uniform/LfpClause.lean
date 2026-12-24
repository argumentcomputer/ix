module

public import IxCK.Kernel.Semantics.Sat
public import IxCK.Kernel.Semantics.Tower.FixLeafI
public import IxCK.Kernel.Model.Annot.EnvModelM
public import IxCK.Kernel.Model.Install
public import IxCK.Kernel.Model.Inductives.Uniform.Access
public import IxCK.Kernel.Model.Inductives.Uniform.HoleClose
public import IxCK.Kernel.Model.Inductives.Uniform.FieldsEqOn

@[expose] public section

/-!
# The LFP clause of a uniform inductive block and additive `EnvModelU`

Ports `BlockLfp` and `BlockLfpMono` from `con-leche` `7efab4142` to IxCK's
`Mode`-indexed keys (`Key md`), `LevelParam → Nat` assignments, and `AnnotTerm`,
and defines the strictly additive `EnvModelU` wrapper carrying `EnvModelM`
together with the recorded `lfpBlocks`, `lfp_ok`, and `LfpCover` — without
modifying `EnvModelM.lean`.
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel (lamR app_lamR_pos)
open Ix.Kernel.SetTheory.Tower (projS)
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam ConstantInfo ConstantVal IndCaps)
open Ix.Kernel.Model (EnvModel EnvModelM ConsCrossAt ConsCrossEnv denoteMeta_cons_mono)

universe w

/-! ## `holeFam` and `spineFit_frameIdx_of_sat` -/

section HoleFam

variable {V : Type w} [SetTheory V]

/-- **The λ-tower over a telescope** `Fs`, read progressively from `ρ`,
of `g` at the bound values — in the graph regime (a type-valued
function; the hole values). -/
noncomputable def holeFam (ρ : Nat → V) : List AnnotTerm → (List V → V) → V
  | [], g => g []
  | F :: Fs, g => lamR 1 (interp V ρ F) fun a => holeFam (cons a ρ) Fs fun as => g (a :: as)

omit [SetTheory V] in
theorem shiftE_one_succ (n : Nat) (ρ : Nat → V) :
    shiftE n 0 (fun j => ρ (j + 1)) = shiftE (n + 1) 0 ρ := by
  funext i; simp only [shiftE, Nat.not_lt_zero, if_false]; rw [Nat.add_assoc]

omit [SetTheory V] in
theorem frameIdx_concat (n : Nat) (ρ : Nat → V) :
    frameIdx (n + 1) ρ = frameIdx n (fun j => ρ (j + 1)) ++ [ρ 0] := by
  unfold frameIdx
  rw [List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro l hl
    have := List.mem_range.mp hl
    show ρ (n + 1 - 1 - l) = ρ (n - 1 - l + 1)
    congr 1; omega
  · simp

/-- `spineFit_frameIdx_of_sat`, by induction on the length. -/
theorem spineFit_frameIdx_of_sat_len :
    ∀ (n : Nat) {Ds : List AnnotTerm} {ρ : Nat → V}, Ds.length = n → Sat V Ds.reverse ρ →
      SpineFit (shiftE Ds.length 0 ρ) Ds (frameIdx Ds.length ρ)
  | 0, Ds, _, hn, _ => by
    obtain rfl := List.eq_nil_of_length_eq_zero hn; trivial
  | n + 1, Ds, ρ, hn, h => by
    rcases List.eq_nil_or_concat Ds with rfl | ⟨Ds', D, rfl⟩
    · exact absurd hn (by simp)
    rw [List.concat_eq_append] at hn h ⊢
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at h
    have h0 : ρ 0 ∈ˢ interp V (fun j => ρ (j + 1)) D := by
      have := h 0 D rfl; simpa using this
    have htl : Sat V Ds'.reverse (fun j => ρ (j + 1)) := Sat_tail h
    have hlen : Ds'.length = n := by simpa using hn
    have hih := spineFit_frameIdx_of_sat_len n hlen htl
    rw [List.length_append, List.length_singleton, frameIdx_concat, ← shiftE_one_succ]
    refine hih.append ⟨?_, trivial⟩
    rw [consList_frameIdx]
    exact h0

/-- **A satisfied reversed context is a fitting spine of its own frame
index over its shift.** -/
theorem spineFit_frameIdx_of_sat {Ds : List AnnotTerm} {σ : Nat → V}
    (h : Sat V Ds.reverse σ) :
    SpineFit (shiftE Ds.length 0 σ) Ds (frameIdx Ds.length σ) :=
  spineFit_frameIdx_of_sat_len _ rfl h

/-- A λ-tower applied to a spine fitting its telescope computes. -/
theorem holeFam_app :
    ∀ {ρ : Nat → V} {Fs : List AnnotTerm} {as : List V} (g : List V → V),
      SpineFit ρ Fs as → as.foldl app (holeFam ρ Fs g) = g as
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, h => h.elim
  | _, _ :: _, [], _, h => h.elim
  | ρ, F :: Fs, a :: as, g, h => by
    show as.foldl app (app (lamR 1 (interp V ρ F) _) a) = g (a :: as)
    rw [app_lamR_pos (by decide) h.1]
    exact holeFam_app (fun bs => g (a :: bs)) h.2

end HoleFam

/-! ## `LfpDatum` and `LfpClause` -/

/-- **The part of a block's representation the lfp clause reads.** -/
structure LfpDatum (V : Type w) (md : Mode) where
  /-- the members' keys, by position -/
  names : List (Key md)
  /-- the number of MEMBERS -/
  k : Nat
  /-- the operator's WIDTH (members, then instance components) -/
  N : Nat
  /-- the result sort's value, per level assignment -/
  w : (LevelParam → Nat) → Nat
  /-- the parameter telescope -/
  params : (LevelParam → Nat) → List AnnotTerm
  /-- member `m`'s OWN parameter telescope -/
  pars : Nat → (LevelParam → Nat) → List AnnotTerm
  /-- per component: its own index telescope -/
  ids : Nat → (LevelParam → Nat) → List AnnotTerm
  /-- per component: its index-tuple sort -/
  u : Nat → (LevelParam → Nat) → Nat
  /-- **the tuple operator**, at a level assignment and a parameter frame -/
  Φ : (LevelParam → Nat) → (Nat → V) → (Nat → V) → Nat → V
  /-- the constructor injections -/
  inj : (LevelParam → Nat) → Nat → Nat → List V → V
  /-- component `c`'s constructor count -/
  nctors : Nat → Nat
  /-- component `c`'s constructor `j`'s key -/
  ctorName : Nat → Nat → Key md
  /-- component `c`'s constructor `j`'s FIELD READINGS WITH HOLES -/
  fields : (LevelParam → Nat) → Nat → Nat → List AnnotTerm
  /-- component `c`'s constructor `j`'s result index readings, below the fields -/
  resIdx : (LevelParam → Nat) → Nat → Nat → List AnnotTerm

namespace LfpDatum

variable {V : Type w} [SetTheory V] {md : Mode} (D : LfpDatum V md)

/-- Member `mm`'s key. -/
def member (mm : Nat) : Key md := D.names.getD mm default

/-- The tuple of index-tuple sets at a parameter frame. -/
noncomputable def idx (ψ : LevelParam → Nat) (ρp : Nat → V) : Nat → V :=
  fun c => idxSet (D.u c ψ) ρp (D.ids c ψ)

/-- **The carrier**: the least pre-fixed tuple of the operator. -/
noncomputable def carrier (ψ : LevelParam → Nat) (ρp : Nat → V) : Nat → V :=
  lfpTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp)

/-- **Member `m`'s hole value** at the tuple `X`: the λ-tower over `m`'s indices
(read at the parameter frame) of `X m` at the index tuple. -/
noncomputable def holeVal (ψ : LevelParam → Nat) (ρp X : Nat → V) (m : Nat) : V :=
  holeFam ρp (D.ids m ψ) fun vs => app (X m) (tupW (D.u m ψ) vs)

/-- **The hole frame** at `(ρp, X)`: the parameter frame with member `m`'s hole
value at variable `nP + m` (last member innermost). -/
noncomputable def frame (ψ : LevelParam → Nat) (ρp X : Nat → V) : Nat → V :=
  consList ((List.range D.k).map (D.holeVal ψ ρp X)) ρp

/-- **The hole fit**: `fs` fits component `c`'s constructor `j` at the hole frame
of `(ρp, X)` and its result index readings are the components of `t`. -/
def HFits (ψ : LevelParam → Nat) (ρp X : Nat → V) (t : V) (c j : Nat) (fs : List V) : Prop :=
  j < D.nctors c ∧ SpineFit (D.frame ψ ρp X) (D.fields ψ c j) fs ∧
    ∀ l, l < (D.ids c ψ).length → ∃ e, (D.resIdx ψ c j)[l]? = some e ∧
      interp V (consList fs (D.frame ψ ρp X)) e = projS l t

/-- **The hole fit is accessible with bound `A`.** -/
def FitAcc (ψ : LevelParam → Nat) (ρp : Nat → V) (A : V) : Prop :=
  ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → ∀ c, c < D.N → ∀ (t : V) (j : Nat) (fs : List V),
    D.HFits ψ ρp X t c j fs → ∃ (B : V) (g : V → Nat × V × V), B ⊆ˢ A ∧
      (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X (g b)) ∧
      ∀ X', InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X' →
        (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X' (g b)) → D.HFits ψ ρp X' t c j fs

variable {D}

/-- **A hole applied to fitting indices is the tuple's component** at the index tuple. -/
theorem holeVal_app {ψ : LevelParam → Nat} {ρp X : Nat → V} {m : Nat} {is : List V}
    (his : SpineFit ρp (D.ids m ψ) is) :
    is.foldl app (D.holeVal ψ ρp X m) = app (X m) (tupW (D.u m ψ) is) := by
  unfold holeVal
  exact holeFam_app _ his

/-- **An accessible fit grows with the tuple.** -/
theorem FitAcc.mono {ψ : LevelParam → Nat} {ρp : Nat → V} {A : V} (h : D.FitAcc ψ ρp A)
    {X Y : Nat → V} (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X)
    (hY : InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) Y) (hXY : TupleLe D.N (D.idx ψ ρp) X Y)
    {c : Nat} (hc : c < D.N) {t : V} {j : Nat} {fs : List V} (hf : D.HFits ψ ρp X t c j fs) :
    D.HFits ψ ρp Y t c j fs := by
  obtain ⟨B, g, -, hg, hs⟩ := h X hX c hc t j fs hf
  exact hs Y hY fun b hb =>
    ⟨(hg b hb).1, (hg b hb).2.1, hXY _ (hg b hb).1 _ (hg b hb).2.1 _ (hg b hb).2.2⟩

/-- **An operator whose fibres are the injections of an accessible fit is accessible.** -/
theorem FitAcc.accTuple {ψ : LevelParam → Nat} {ρp : Nat → V} {A : V} (h : D.FitAcc ψ ρp A)
    (hfib : ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → ∀ c, c < D.N →
      ∀ t, t ∈ˢ D.idx ψ ρp c → ∀ x,
        x ∈ˢ app (D.Φ ψ ρp X c) t ↔ ∃ j fs, D.HFits ψ ρp X t c j fs ∧ x = D.inj ψ c j fs) :
    AccTuple (D.w ψ) D.N (D.idx ψ ρp) D.N (D.idx ψ ρp) (D.Φ ψ ρp) A := by
  intro X hX c hc t ht x hx
  obtain ⟨j, fs, hf, rfl⟩ := (hfib X hX c hc t ht x).mp hx
  obtain ⟨B, g, hB, hg, hs⟩ := h X hX c hc t j fs hf
  exact ⟨B, g, hB, hg, fun X' hX' h' => (hfib X' hX' c hc t ht _).mpr ⟨j, fs, hs X' hX' h', rfl⟩⟩

/-- **The fit's accessibility is congruent** in the readings the fit reads. -/
theorem FitAcc.congr {D' : LfpDatum V md} {ψ : LevelParam → Nat} {ρp : Nat → V} {A : V}
    (hw : D.w ψ = D'.w ψ) (hN : D.N = D'.N) (hk : D.k = D'.k)
    (hu : ∀ m, D.u m ψ = D'.u m ψ) (hi : ∀ c, D.ids c ψ = D'.ids c ψ)
    (hn : ∀ c, D.nctors c = D'.nctors c)
    (hf : ∀ c j, j < D.nctors c → D.fields ψ c j = D'.fields ψ c j)
    (he : ∀ c j, j < D.nctors c → D.resIdx ψ c j = D'.resIdx ψ c j)
    (h : D.FitAcc ψ ρp A) : D'.FitAcc ψ ρp A := by
  have hfr : ∀ X, D.frame ψ ρp X = D'.frame ψ ρp X := by
    intro X; unfold frame holeVal; simp only [hk, hu, hi]
  have hH : ∀ X t c j fs, D.HFits ψ ρp X t c j fs ↔ D'.HFits ψ ρp X t c j fs := by
    intro X t c j fs
    unfold HFits
    constructor
    · rintro ⟨hj, hsp, hr⟩
      rw [hf c j hj, hfr X] at hsp
      rw [he c j hj, hfr X, hi c] at hr
      exact ⟨hn c ▸ hj, hsp, hr⟩
    · rintro ⟨hj, hsp, hr⟩
      have hj0 : j < D.nctors c := (hn c) ▸ hj
      rw [← hf c j hj0, ← hfr X] at hsp
      rw [← he c j hj0, ← hfr X, ← hi c] at hr
      exact ⟨hj0, hsp, hr⟩
  have hidx : D.idx ψ ρp = D'.idx ψ ρp := by
    unfold idx; simp only [hu, hi]
  unfold FitAcc at h ⊢
  rw [← hw, ← hN, ← hidx]
  intro X hX c hc t j fs hfit
  obtain ⟨B, g, hB, hg, hs⟩ := h X hX c hc t j fs ((hH X t c j fs).mpr hfit)
  exact ⟨B, g, hB, hg, fun X' hX' h' => (hH X' t c j fs).mp (hs X' hX' h')⟩

end LfpDatum

variable {V : Type w} [SetTheory V] {md : Mode}

/-- **The constructors' result indices fit the index telescope** at the carrier. -/
def LfpResIdxFit (D : LfpDatum V md) : Prop :=
  ∀ (ψ : LevelParam → Nat) (ρp : Nat → V), Sat V (D.params ψ).reverse ρp →
    ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ fs : List V,
      SpineFit (D.frame ψ ρp (D.carrier ψ ρp)) (D.fields ψ c j) fs →
      SpineFit ρp (D.ids c ψ)
        ((D.resIdx ψ c j).map (interp V (consList fs (D.frame ψ ρp (D.carrier ψ ρp)))))

/-- **The lfp clause** of the block `D`, over the leaf valuation `acval`. -/
structure LfpClause (acval : Key md → (LevelParam → Nat) → AnnotTerm) (D : LfpDatum V md) : Prop where
  kN : D.k ≤ D.N
  idxOk : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V), Sat V (D.params ψ).reverse ρp →
    ∀ c, c < D.N → IdxOk (D.u c ψ) ρp (D.ids c ψ)
  maps : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V), Sat V (D.params ψ).reverse ρp →
    MapsTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp)
  fitAcc : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V), Sat V (D.params ψ).reverse ρp →
    ∃ A, (D.w ψ ≠ 0 → A ∈ˢ (univ (D.w ψ) : V)) ∧ D.FitAcc ψ ρp A
  fibre : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V), Sat V (D.params ψ).reverse ρp →
    ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → ∀ c, c < D.N →
    ∀ t, t ∈ˢ D.idx ψ ρp c → ∀ x,
      x ∈ˢ app (D.Φ ψ ρp X c) t ↔ ∃ j fs, D.HFits ψ ρp X t c j fs ∧ x = D.inj ψ c j fs
  leaf : ∀ mm, mm < D.k → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V) (as is : List V),
    SpineFit ρ (D.params ψ) as → SpineFit (consList as ρ) (D.ids mm ψ) is →
    (as ++ is).foldl app (interp V ρ (acval (D.member mm) ψ))
      = app (D.carrier ψ (consList as ρ) mm) (tupW (D.u mm ψ) is)
  mkZero : ∀ ψ : LevelParam → Nat, D.w ψ = 0 → ∀ c j fs, D.inj ψ c j fs = pt
  mkInj : ∀ ψ : LevelParam → Nat, D.w ψ ≠ 0 → ∀ c, c < D.N → ∀ j fs j' fs',
    j < D.nctors c → j' < D.nctors c →
    fs.length = (D.fields ψ c j).length → fs'.length = (D.fields ψ c j').length →
    D.inj ψ c j fs = D.inj ψ c j' fs' → j = j' ∧ fs = fs'
  ctor : ∀ c, c < D.N → ∀ j (ψ : LevelParam → Nat) (ρ : Nat → V) (as fs : List V) (t : V),
    SpineFit ρ (D.params ψ) as → t ∈ˢ D.idx ψ (consList as ρ) c →
    D.HFits ψ (consList as ρ) (D.carrier ψ (consList as ρ)) t c j fs →
    (as ++ fs).foldl app (interp V ρ (acval (D.ctorName c j) ψ)) = D.inj ψ c j fs
  parsLen : ∀ mm, mm < D.k → ∀ ψ : LevelParam → Nat, (D.pars mm ψ).length = (D.params ψ).length
  parsSat : ∀ mm, mm < D.k → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
    Sat V (D.params ψ).reverse ρ → Sat V (D.pars mm ψ).reverse ρ
  parsSatInv : ∀ mm, mm < D.k → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
    Sat V (D.pars mm ψ).reverse ρ → Sat V (D.params ψ).reverse ρ
  resIdxFit : LfpResIdxFit D
  injNePt : ∀ ψ : LevelParam → Nat, D.w ψ ≠ 0 → (D.params ψ).length ≠ 0 →
    ∀ c j fs, D.inj ψ c j fs ≠ pt
  fieldsOk : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V), Sat V (D.params ψ).reverse ρp → D.w ψ ≠ 0 →
    ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → ∀ c, c < D.N → ∀ j, j < D.nctors c →
      FieldsOkB (D.w ψ) (D.frame ψ ρp X) (D.fields ψ c j)

namespace LfpClause

variable {acval : Key md → (LevelParam → Nat) → AnnotTerm} {D : LfpDatum V md}

/-- **Transport**: the clause reads the leaf valuation only at the members' and
constructors' keys. -/
theorem congr (h : LfpClause acval D) {acval' : Key md → (LevelParam → Nat) → AnnotTerm}
    (hag : ∀ mm, mm < D.k → acval' (D.member mm) = acval (D.member mm))
    (hagC : ∀ c, c < D.N → ∀ j, j < D.nctors c → acval' (D.ctorName c j) = acval (D.ctorName c j)) :
    LfpClause acval' D where
  kN := h.kN
  idxOk := h.idxOk
  maps := h.maps
  fitAcc := h.fitAcc
  fibre := h.fibre
  leaf := fun mm hmm ψ ρ as is hsa hsi => by
    rw [hag mm hmm]; exact h.leaf mm hmm ψ ρ as is hsa hsi
  mkZero := h.mkZero
  mkInj := h.mkInj
  ctor := fun c hc j ψ ρ as fs t hsa ht hf => by
    rw [hagC c hc j hf.1]; exact h.ctor c hc j ψ ρ as fs t hsa ht hf
  parsLen := h.parsLen
  parsSat := h.parsSat
  parsSatInv := h.parsSatInv
  resIdxFit := h.resIdxFit
  injNePt := h.injNePt
  fieldsOk := h.fieldsOk

/-- **The operator is accessible** (`AccW`). -/
theorem acc (h : LfpClause acval D) (ψ : LevelParam → Nat) (ρp : Nat → V)
    (hsat : Sat V (D.params ψ).reverse ρp) : AccW (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp) :=
  (h.fitAcc ψ ρp hsat).elim fun A hA => ⟨A, hA.1, hA.2.accTuple (h.fibre ψ ρp hsat)⟩

/-- **The hole fit grows with the tuple.** -/
theorem fitsMono (h : LfpClause acval D) (ψ : LevelParam → Nat) (ρp : Nat → V)
    (hsat : Sat V (D.params ψ).reverse ρp) (X Y : Nat → V)
    (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X) (hY : InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) Y)
    (hXY : TupleLe D.N (D.idx ψ ρp) X Y) (c : Nat) (hc : c < D.N) (t : V) (j : Nat)
    (fs : List V) (hf : D.HFits ψ ρp X t c j fs) : D.HFits ψ ρp Y t c j fs :=
  (h.fitAcc ψ ρp hsat).elim fun _ hA => hA.2.mono hX hY hXY hc hf

/-- **(W)**: the operator has a closed tuple, from its accessibility (`AccW.closed`). -/
theorem closed (h : LfpClause acval D) {ψ : LevelParam → Nat} {ρp : Nat → V}
    (hsat : Sat V (D.params ψ).reverse ρp) :
    ∃ L, IsClosedTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp) L :=
  (h.acc ψ ρp hsat).closed (h.maps ψ ρp hsat)

/-- **The operator is monotone**, from its accessibility (`AccW.mono`). -/
theorem mono (h : LfpClause acval D) {ψ : LevelParam → Nat} {ρp : Nat → V}
    (hsat : Sat V (D.params ψ).reverse ρp) :
    MonoTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp) :=
  (h.acc ψ ρp hsat).mono

/-- **The carrier is a fixed point**, componentwise. -/
theorem carrier_eq (h : LfpClause acval D) {ψ : LevelParam → Nat} {ρp : Nat → V}
    (hsat : Sat V (D.params ψ).reverse ρp) {c : Nat} (hc : c < D.N) :
    D.Φ ψ ρp (D.carrier ψ ρp) c = D.carrier ψ ρp c :=
  lfpTuple_eq (h.closed hsat) (h.mono hsat) (h.maps ψ ρp hsat) hc

/-- **The carrier's case analysis.** -/
theorem carrier_case (h : LfpClause acval D) {ψ : LevelParam → Nat} {ρp : Nat → V}
    (hsat : Sat V (D.params ψ).reverse ρp) {c : Nat} (hc : c < D.N) {t : V}
    (ht : t ∈ˢ D.idx ψ ρp c) {x : V} (hx : x ∈ˢ app (D.carrier ψ ρp c) t) :
    ∃ j fs, D.HFits ψ ρp (D.carrier ψ ρp) t c j fs ∧ x = D.inj ψ c j fs := by
  rw [← h.carrier_eq hsat hc] at hx
  exact (h.fibre ψ ρp hsat _ (lfpTuple_mem _ _ _ _) c hc t ht x).mp hx

/-- **The fibre in hole form.** -/
theorem fibre_holes (h : LfpClause acval D) {ψ : LevelParam → Nat} {ρp : Nat → V}
    (hsat : Sat V (D.params ψ).reverse ρp) {X : Nat → V}
    (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X) {c : Nat} (hc : c < D.N) {t : V}
    (ht : t ∈ˢ D.idx ψ ρp c) (x : V) :
    x ∈ˢ app (D.Φ ψ ρp X c) t ↔ ∃ j fs, D.HFits ψ ρp X t c j fs ∧ x = D.inj ψ c j fs :=
  h.fibre ψ ρp hsat X hX c hc t ht x

open Classical in
/-- **The container case** (`BlockLfpMono.carrier_le_on_group'`): a stored
container's reached group-mates grow across parameter frames as soon as the hole
fit moves along the group (`lfpTuple_le_on`). -/
theorem carrier_le_on_group' (h : LfpClause acval D) {ψ : LevelParam → Nat} {ρp ρp' : Nat → V}
    (hs : Sat V (D.params ψ).reverse ρp) (hs' : Sat V (D.params ψ).reverse ρp')
    (G : Nat → Prop) (hidx : ∀ g, g < D.N → G g → D.idx ψ ρp g = D.idx ψ ρp' g)
    (hwalk : ∀ g, g < D.N → G g → ∀ t, t ∈ˢ D.idx ψ ρp g → ∀ j fs,
      D.HFits ψ ρp (fun x => if G x then D.carrier ψ ρp' x else D.carrier ψ ρp x) t g j fs →
      D.HFits ψ ρp' (D.carrier ψ ρp') t g j fs) :
    ∀ g, g < D.N → G g → FamLe (D.idx ψ ρp g) (D.carrier ψ ρp g) (D.carrier ψ ρp' g) := by
  have hmono := h.mono hs
  have hcl := h.closed hs
  let B : Nat → V := fun x => if G x then D.carrier ψ ρp' x else D.carrier ψ ρp x
  have hB : InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) B := by
    intro m hm
    by_cases hGm : G m
    · simp only [B, if_pos hGm, hidx m hm hGm]; exact lfpTuple_mem _ _ _ _ m hm
    · simp only [B, if_neg hGm]; exact lfpTuple_mem _ _ _ _ m hm
  have hle := lfpTuple_le_on hcl hmono G hB fun g hg hG t ht x hx => ?_
  · intro g hg hG
    have := hle g hg hG
    simp only [B, if_pos hG] at this
    exact this
  · change x ∈ˢ app (D.Φ ψ ρp (fun x => if G x then B x else D.carrier ψ ρp x) g) t at hx
    have hZeq : (fun x => if G x then B x else D.carrier ψ ρp x)
        = fun x => if G x then D.carrier ψ ρp' x else D.carrier ψ ρp x := by
      funext x; by_cases hx : G x <;> simp [B, hx]
    rw [hZeq] at hx
    have hZ : InTupleSpace (D.w ψ) D.N (D.idx ψ ρp)
        (fun x => if G x then D.carrier ψ ρp' x else D.carrier ψ ρp x) := hB
    obtain ⟨j, fs, hf, rfl⟩ := (h.fibre_holes hs hZ hg ht x).mp hx
    have hf' := hwalk g hg hG t ht j fs hf
    simp only [B, if_pos hG]
    rw [← h.carrier_eq hs' hg]
    exact (h.fibre_holes hs' (lfpTuple_mem _ _ _ _) hg (by rw [← hidx g hg hG]; exact ht) _).mpr
      ⟨j, fs, hf', rfl⟩

end LfpClause

/-! ## Canonical constructor crests, container ownership, and coverage -/

section CanonCrest

/-- Instantiate the leading `∀`-binders of `e` at `args`, in order. -/
def uInstPisWith : List (Expr md) → Expr md → Option (Expr md)
  | [], e => some e
  | a :: as, .forallE _ body _ => uInstPisWith as (body.instantiate1 a)
  | _ :: _, _ => none

/-- Canonical parameter placeholder variables `fvar 0, ..., fvar (n - 1)`. -/
def uNestPhs (n : Nat) : List (Expr md) :=
  (List.range n).map fun i => .fvar i (.sort .zero)

/-- `e` is a constant applied to exact placeholder variables `fvar b, ..., fvar (b + n - 1)`. -/
def uPhApp? (b : Nat) : Expr md → Nat → Option (Key md × List Level)
  | .const c us, 0 => some (c, us)
  | .app f (.fvar j _), n + 1 => if j = b + n then uPhApp? b f n else none
  | _, _ => none

def uAppHole? (f : Key md → List Level → Option (Expr md)) (b n : Nat) (e : Expr md) :
    Option (Expr md) :=
  (uPhApp? b e n).bind fun p => f p.1 p.2

/-- Whole-application pre-order replacement of `f`-matched constant applications. -/
def uReplaceApps (f : Key md → List Level → Option (Expr md)) (b n : Nat) : Expr md → Expr md
  | .app a x => (uAppHole? f b n (.app a x)).getD (.app (uReplaceApps f b n a) (uReplaceApps f b n x))
  | .const c us => (uAppHole? f b n (.const c us)).getD (.const c us)
  | .lam t body m => .lam (uReplaceApps f b n t) (uReplaceApps f b n body) m
  | .forallE t body m => .forallE (uReplaceApps f b n t) (uReplaceApps f b n body) m
  | .letE t v body lm => .letE (uReplaceApps f b n t) (uReplaceApps f b n v) (uReplaceApps f b n body) lm
  | .proj s i x => .proj s i (uReplaceApps f b n x)
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i ty
  | .sort u => .sort u
  | .lit l => .lit l

/-- Whole free-variable replacement (annotations not descended). -/
def uReplaceFVars (f : Nat → Option (Expr md)) : Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar i ty => (f i).getD (.fvar i ty)
  | .sort u => .sort u
  | .const n us => .const n us
  | .app a b => .app (uReplaceFVars f a) (uReplaceFVars f b)
  | .lam t b m => .lam (uReplaceFVars f t) (uReplaceFVars f b) m
  | .forallE t b m => .forallE (uReplaceFVars f t) (uReplaceFVars f b) m
  | .letE t v b lm => .letE (uReplaceFVars f t) (uReplaceFVars f v) (uReplaceFVars f b) lm
  | .lit l => .lit l
  | .proj s i e => .proj s i (uReplaceFVars f e)

/-- Canonical whole-application substitution of group `names` at levels `us` over `n` params. -/
def uNestCanonSub (names : List (Key md)) (us : List Level) (n : Nat) :
    Key md → List Level → Option (Expr md) :=
  fun c v => if v == us then (names.findIdx? (· == c)).map fun m => .fvar (n + m) (.sort .zero)
    else none

/-- Stored constructor type canonically abstracted at placeholder parameters `0 ..< n`. -/
def uNestCanonCrest (names : List (Key md)) (us : List Level) (n : Nat) (cty : Expr md) :
    Option (Expr md) :=
  (uInstPisWith (uNestPhs n) cty).map (uReplaceApps (uNestCanonSub names us n) 0 n)

/-- Key variable replacement: canonical params `0..|ds|-1` → `ds`, canonical holes → `holes`. -/
def uNestKeyMap (ds holes : List (Expr md)) : Nat → Option (Expr md) :=
  fun i => if i < ds.length then ds[i]? else holes[i - ds.length]?

/-- Stored constructor type instantiated at key `(us, ds)` with frame holes `holes`. -/
def uNestCrest (names : List (Key md)) (us : List Level) (ds holes : List (Expr md))
    (cty : Expr md) : Option (Expr md) :=
  (uNestCanonCrest names us ds.length cty).map (uReplaceFVars (uNestKeyMap ds holes))

/-- Does `e` mention any member constant in `names` (including `.proj` struct names) or
any free variable `fvar i _` with `lo ≤ i < hi`? -/
def uNestOcc (names : List (Key md)) (lo hi : Nat) : Expr md → Bool
  | .bvar _ | .sort _ | .lit _ => false
  | .const n _ => names.contains n
  | .fvar i _ => decide (lo ≤ i && i < hi)
  | .app f a => uNestOcc names lo hi f || uNestOcc names lo hi a
  | .lam t b _ | .forallE t b _ => uNestOcc names lo hi t || uNestOcc names lo hi b
  | .letE t v b _ => uNestOcc names lo hi t || uNestOcc names lo hi v || uNestOcc names lo hi b
  | .proj s _ e => names.contains s || uNestOcc names lo hi e

/-- A stored constant's entry as a constructor of `C`. -/
def uCtorEntry (C : Key md) : ConstantInfo md → Option (ConstantVal md × Nat × Nat)
  | .ctorInfo cv nPc nF =>
    match cv.type.stripPis (nPc + nF) with
    | some (_, body) =>
      match body.getAppFn with
      | .const n _ => if n == C then some (cv, nPc, nF) else none
      | _ => none
    | none => none
  | _ => none

/-- Look up constructor name `n` as a constructor of `C`. -/
def uCtorLook (find? : Key md → Option (ConstantInfo md)) (C n : Key md) :
    Option (ConstantVal md × Nat × Nat) :=
  (find? n).bind (uCtorEntry C)

/-- Container constructor list picked from `caps` and its matching entries. -/
def uNestPick (caps : IndCaps md) :
    List (ConstantVal md × Nat × Nat) → Option (Nat × List (ConstantVal md × Nat))
  | [] => some (caps.nparams, [])
  | cs@((_, nPc, _) :: _) => some (nPc, cs.map fun c => (c.1, c.2.2))

/-- The constructors of stored inductive `C` and its parameter count in `env`. -/
def uNestContainer (env : Env md) (C : Key md) : Option (Nat × List (ConstantVal md × Nat)) :=
  match env.find? C with
  | some (.indInfo _ caps) => uNestPick caps (caps.ctors.filterMap (uCtorLook env.find? C))
  | _ => none

theorem uInstPisWith_constsBound {env : Env md} :
    ∀ {args : List (Expr md)} {e res : Expr md},
      (∀ a ∈ args, ConstsBound env a) → ConstsBound env e →
      uInstPisWith args e = some res → ConstsBound env res
  | [], _, _, _, he, h => by cases h; exact he
  | a :: as, .forallE _ body _, res, ha, he, h =>
    uInstPisWith_constsBound (fun x hx => ha x (.tail _ hx))
      (ConstsBound.instantiate1 (ha a (.head _)) body 0 (constsBound_forallE.mp he).2) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h
  | _ :: _, .sort _, _, _, _, h | _ :: _, .const _ _, _, _, _, h
  | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, h => by simp [uInstPisWith] at h

theorem uInstPisWith_consCrossAt {c₀ : ConstantInfo md} :
    ∀ {args : List (Expr md)} {e res : Expr md},
      (∀ a ∈ args, ConsCrossAt c₀ a) → ConsCrossAt c₀ e →
      uInstPisWith args e = some res → ConsCrossAt c₀ res
  | [], _, _, _, he, h => by cases h; exact he
  | a :: as, .forallE _ body _, res, ha, he, h =>
    uInstPisWith_consCrossAt (fun x hx => ha x (.tail _ hx))
      (ConsCrossAt.instantiate1 (fun tbl ht i => (by simpa [Ix.Kernel.Expr.NoProjAt] using he tbl ht i : _ ∧ _).2)
        (ha a (.head _)) 0) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h
  | _ :: _, .sort _, _, _, _, h | _ :: _, .const _ _, _, _, _, h
  | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, h => by simp [uInstPisWith] at h

theorem uNestPhs_constsBound {env : Env md} (n : Nat) :
    ∀ a ∈ (uNestPhs n : List (Expr md)), ConstsBound env a := by
  intro a ha
  simp only [uNestPhs, List.mem_map] at ha
  obtain ⟨_, _, rfl⟩ := ha
  simp

theorem uNestPhs_consCrossAt {c₀ : ConstantInfo md} (n : Nat) :
    ∀ a ∈ (uNestPhs n : List (Expr md)), ConsCrossAt c₀ a := by
  intro a ha
  simp only [uNestPhs, List.mem_map] at ha
  obtain ⟨_, _, rfl⟩ := ha
  exact ConsCrossAt.fvar_sort _ _

theorem uReplaceApps_constsBound {env : Env md}
    {f : Key md → List Level → Option (Expr md)} {b n : Nat}
    (hf : ∀ c us r, f c us = some r → ConstsBound env r) :
    ∀ (e : Expr md), ConstsBound env e → ConstsBound env (uReplaceApps f b n e)
  | .bvar _, he => he
  | .fvar _ _, he => he
  | .sort _, he => he
  | .lit _, he => he
  | .const c us, he => by
    simp only [uReplaceApps]
    cases h : uAppHole? f b n (.const c us) with
    | none => exact he
    | some r =>
      simp only [Option.getD_some]
      simp only [uAppHole?, Option.bind_eq_some_iff] at h
      obtain ⟨⟨c', us'⟩, _, hfr⟩ := h
      exact hf c' us' r hfr
  | .app a x, he => by
    simp only [uReplaceApps]
    cases h : uAppHole? f b n (.app a x) with
    | none =>
      simp only [Option.getD_none, constsBound_app] at he ⊢
      exact ⟨uReplaceApps_constsBound hf a he.1, uReplaceApps_constsBound hf x he.2⟩
    | some r =>
      simp only [Option.getD_some]
      simp only [uAppHole?, Option.bind_eq_some_iff] at h
      obtain ⟨⟨c', us'⟩, _, hfr⟩ := h
      exact hf c' us' r hfr
  | .lam t body _, he => by
    simp only [uReplaceApps, constsBound_lam] at he ⊢
    exact ⟨uReplaceApps_constsBound hf t he.1, uReplaceApps_constsBound hf body he.2⟩
  | .forallE t body _, he => by
    simp only [uReplaceApps, constsBound_forallE] at he ⊢
    exact ⟨uReplaceApps_constsBound hf t he.1, uReplaceApps_constsBound hf body he.2⟩
  | .letE t v body _, he => by
    simp only [uReplaceApps, constsBound_letE] at he ⊢
    exact ⟨uReplaceApps_constsBound hf t he.1, uReplaceApps_constsBound hf v he.2.1,
      uReplaceApps_constsBound hf body he.2.2⟩
  | .proj _ _ x, he => by
    simp only [uReplaceApps, constsBound_proj] at he ⊢
    exact uReplaceApps_constsBound hf x he

theorem uReplaceApps_consCrossAt {c₀ : ConstantInfo md}
    {f : Key md → List Level → Option (Expr md)} {b n : Nat}
    (hf : ∀ c us r, f c us = some r → ConsCrossAt c₀ r) :
    ∀ (e : Expr md), ConsCrossAt c₀ e → ConsCrossAt c₀ (uReplaceApps f b n e)
  | .bvar _, he => he
  | .fvar _ _, he => he
  | .sort _, he => he
  | .lit _, he => he
  | .const c us, he => by
    simp only [uReplaceApps]
    cases h : uAppHole? f b n (.const c us) with
    | none => exact he
    | some r =>
      simp only [Option.getD_some]
      simp only [uAppHole?, Option.bind_eq_some_iff] at h
      obtain ⟨⟨c', us'⟩, _, hfr⟩ := h
      exact hf c' us' r hfr
  | .app a x, he => by
    simp only [uReplaceApps]
    cases h : uAppHole? f b n (.app a x) with
    | none =>
      intro tbl ht i
      have ha := uReplaceApps_consCrossAt (b := b) (n := n) hf a
        (fun tbl' ht' j => (by simpa [Ix.Kernel.Expr.NoProjAt] using he tbl' ht' j : _ ∧ _).1) tbl ht i
      have hx := uReplaceApps_consCrossAt (b := b) (n := n) hf x
        (fun tbl' ht' j => (by simpa [Ix.Kernel.Expr.NoProjAt] using he tbl' ht' j : _ ∧ _).2) tbl ht i
      simpa [Ix.Kernel.Expr.NoProjAt] using And.intro ha hx
    | some r =>
      simp only [Option.getD_some]
      simp only [uAppHole?, Option.bind_eq_some_iff] at h
      obtain ⟨⟨c', us'⟩, _, hfr⟩ := h
      exact hf c' us' r hfr
  | .lam t body _, he => fun tbl ht i => by
    have h1 := uReplaceApps_consCrossAt (b := b) (n := n) hf t
      (fun tbl' ht' j => (by simpa [Ix.Kernel.Expr.NoProjAt] using he tbl' ht' j : _ ∧ _).1) tbl ht i
    have h2 := uReplaceApps_consCrossAt (b := b) (n := n) hf body
      (fun tbl' ht' j => (by simpa [Ix.Kernel.Expr.NoProjAt] using he tbl' ht' j : _ ∧ _).2) tbl ht i
    simpa [uReplaceApps, Ix.Kernel.Expr.NoProjAt] using And.intro h1 h2
  | .forallE t body _, he => fun tbl ht i => by
    have h1 := uReplaceApps_consCrossAt (b := b) (n := n) hf t
      (fun tbl' ht' j => (by simpa [Ix.Kernel.Expr.NoProjAt] using he tbl' ht' j : _ ∧ _).1) tbl ht i
    have h2 := uReplaceApps_consCrossAt (b := b) (n := n) hf body
      (fun tbl' ht' j => (by simpa [Ix.Kernel.Expr.NoProjAt] using he tbl' ht' j : _ ∧ _).2) tbl ht i
    simpa [uReplaceApps, Ix.Kernel.Expr.NoProjAt] using And.intro h1 h2
  | .letE t v body _, he => fun tbl ht i => by
    have h1 := uReplaceApps_consCrossAt (b := b) (n := n) hf t
      (fun tbl' ht' j => (by simpa [Ix.Kernel.Expr.NoProjAt] using he tbl' ht' j : _ ∧ _ ∧ _).1) tbl ht i
    have h2 := uReplaceApps_consCrossAt (b := b) (n := n) hf v
      (fun tbl' ht' j => (by simpa [Ix.Kernel.Expr.NoProjAt] using he tbl' ht' j : _ ∧ _ ∧ _).2.1) tbl ht i
    have h3 := uReplaceApps_consCrossAt (b := b) (n := n) hf body
      (fun tbl' ht' j => (by simpa [Ix.Kernel.Expr.NoProjAt] using he tbl' ht' j : _ ∧ _ ∧ _).2.2) tbl ht i
    simpa [uReplaceApps, Ix.Kernel.Expr.NoProjAt] using And.intro h1 (And.intro h2 h3)
  | .proj _ _ x, he => fun tbl ht i => by
    have h1 := (by simpa [Ix.Kernel.Expr.NoProjAt] using he tbl ht i : _ ∧ _).1
    have h2 := uReplaceApps_consCrossAt (b := b) (n := n) hf x
      (fun tbl' ht' j => (by simpa [Ix.Kernel.Expr.NoProjAt] using he tbl' ht' j : _ ∧ _).2) tbl ht i
    simpa [uReplaceApps, Ix.Kernel.Expr.NoProjAt] using And.intro h1 h2

theorem uNestCanonCrest_constsBound {env : Env md} {names : List (Key md)} {us : List Level}
    {n : Nat} {cty A : Expr md} (hcb : ConstsBound env cty)
    (hA : uNestCanonCrest names us n cty = some A) : ConstsBound env A := by
  simp only [uNestCanonCrest, Option.map_eq_some_iff] at hA
  obtain ⟨e', he', rfl⟩ := hA
  refine uReplaceApps_constsBound (fun c v r hr => ?_) e'
    (uInstPisWith_constsBound (uNestPhs_constsBound n) hcb he')
  simp only [uNestCanonSub] at hr
  split at hr
  · simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
  · exact nomatch hr

theorem uNestCanonCrest_consCrossAt {c₀ : ConstantInfo md} {names : List (Key md)}
    {us : List Level} {n : Nat} {cty A : Expr md} (hcc : ConsCrossAt c₀ cty)
    (hA : uNestCanonCrest names us n cty = some A) : ConsCrossAt c₀ A := by
  simp only [uNestCanonCrest, Option.map_eq_some_iff] at hA
  obtain ⟨e', he', rfl⟩ := hA
  refine uReplaceApps_consCrossAt (fun c v r hr => ?_) e'
    (uInstPisWith_consCrossAt (uNestPhs_consCrossAt n) hcc he')
  simp only [uNestCanonSub] at hr
  split at hr
  · simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, rfl⟩ := hr
    exact ConsCrossAt.fvar_sort _ _
  · exact nomatch hr

theorem uNestContainer_congr {env env' : Env md} {C : Key md}
    (hC : env'.find? C = env.find? C)
    (hn : ∀ n, uCtorLook env'.find? C n = uCtorLook env.find? C n) :
    uNestContainer env' C = uNestContainer env C := by
  unfold uNestContainer
  have : uCtorLook env'.find? C = uCtorLook env.find? C := funext hn
  rw [hC, this]

theorem uNestContainer_cons {env : Env md} {c₀ : ConstantInfo md} {C : Key md}
    (hfresh : env.find? c₀.name = none) (hC : (env.find? C).isSome = true)
    (hent : uCtorEntry C c₀ = none) :
    uNestContainer ⟨c₀ :: env.consts⟩ C = uNestContainer env C := by
  have hne : c₀.name ≠ C := by
    intro heq; subst heq; rw [hfresh] at hC; simp at hC
  refine uNestContainer_congr (by rw [Ix.Kernel.Env.find?_cons, if_neg hne]) fun n => ?_
  simp only [uCtorLook]
  rw [Ix.Kernel.Env.find?_cons]
  split
  · rename_i heq; subst heq; rw [hfresh]; simp [hent]
  · rfl

theorem uCtorEntry_self {c₀ : ConstantInfo md} {cv : ConstantVal md} {nPc nF : Nat}
    {bs : List (Expr md × Ix.Kernel.BinderMeta)} {body : Expr md} {T : Key md} {us : List Level}
    (hc : c₀ = .ctorInfo cv nPc nF) (hs : cv.type.stripPis (nPc + nF) = some (bs, body))
    (hg : body.getAppFn = .const T us) : uCtorEntry T c₀ = some (cv, nPc, nF) := by
  subst hc
  simp only [uCtorEntry, hs, hg, beq_self_eq_true, if_true]

theorem uCtorEntry_head {c₀ : ConstantInfo md} {cv : ConstantVal md} {nPc nF : Nat}
    {bs : List (Expr md × Ix.Kernel.BinderMeta)} {body : Expr md} {T : Key md} {us : List Level}
    (hc : c₀ = .ctorInfo cv nPc nF) (hs : cv.type.stripPis (nPc + nF) = some (bs, body))
    (hg : body.getAppFn = .const T us) {C : Key md} (h : (uCtorEntry C c₀).isSome = true) :
    C = T := by
  subst hc
  simp only [uCtorEntry, hs, hg] at h
  by_cases hne : T = C
  · exact hne.symm
  · rw [if_neg (by simpa using hne)] at h
    exact nomatch h

end CanonCrest

/-! ## Additive `EnvModelU`: `EnvModelM` + recorded `lfpBlocks` + `LfpCoverEx` (zero edits to `EnvModelM`) -/

/-- A recorded block is stored in `env`: its members are stored `indInfo`s and
its constructors are stored `ctorInfo`s. -/
def LfpStored (env : Env md) (D : LfpDatum V md) : Prop :=
  D.names.length = D.k ∧
  (∀ mm, mm < D.k → ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps)) ∧
  ∀ c, c < D.N → ∀ j, j < D.nctors c →
    ∃ cv nP nF, env.find? (D.ctorName c j) = some (.ctorInfo cv nP nF)

/-- A recorded block's formers read as its hole telescopes (allowing alias formers
whose `denoteMeta` reading interprets identically to the Π-tower `mkPisAV ab (.sort (D.w ψ))`,
while syntactic Π-to-Sort formers read directly as `mkPisAV ab (.sort (D.w ψ))`). -/
def LfpReads (acval : Key md → (LevelParam → Nat) → AnnotTerm) (env : Env md)
    (D : LfpDatum V md) : Prop :=
  ∀ mm, mm < D.k → ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) ∧
    ∀ ψ : LevelParam → Nat, ∃ (ta : AnnotTerm) (ab : List (Nat × Nat × AnnotTerm)),
      denoteMeta acval env ψ 0 cv.type = some ta ∧
      (∀ ρ : Nat → V, interp V ρ ta = interp V ρ (mkPisAV ab (.sort (D.w ψ)))) ∧
      ab.map (·.2.2) = D.pars mm ψ ++ D.ids mm ψ ∧ (∀ d ∈ ab, d.2.1 ≠ 0) ∧
      (∀ k bs s, cv.type.stripPis k = some (bs, .sort s) → ta = mkPisAV ab (.sort (D.w ψ)))

/-- Convenience constructor for `LfpReads` when `cv.type` reads syntactically to `mkPisAV`. -/
theorem LfpReads.of_eq {acval : Key md → (LevelParam → Nat) → AnnotTerm} {env : Env md}
    {D : LfpDatum V md}
    (h : ∀ mm, mm < D.k → ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) ∧
      ∀ ψ : LevelParam → Nat, ∃ ab : List (Nat × Nat × AnnotTerm),
        denoteMeta acval env ψ 0 cv.type = some (mkPisAV ab (.sort (D.w ψ))) ∧
        ab.map (·.2.2) = D.pars mm ψ ++ D.ids mm ψ ∧ ∀ d ∈ ab, d.2.1 ≠ 0) :
    LfpReads acval env D := fun mm hmm => by
  obtain ⟨cv, caps, hf, hψ⟩ := h mm hmm
  refine ⟨cv, caps, hf, fun ψ => ?_⟩
  obtain ⟨ab, hta, hmap, hpos⟩ := hψ ψ
  exact ⟨mkPisAV ab (.sort (D.w ψ)), ab, hta, fun _ => rfl, hmap, hpos, fun _ _ _ _ => rfl⟩

/-- **A recorded block's constructors read as their canonical hole telescopes** (M2):
links each stored constructor's `uNestCanonCrest` reading to `D.fields` and `D.resIdx`
via `FieldsEqOn`, powering nested container positivity (`PosFieldD.cont`). -/
def LfpCtorReads (acval : Key md → (LevelParam → Nat) → AnnotTerm) (env : Env md)
    (D : LfpDatum V md) : Prop :=
  D.names.length = D.k ∧
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∃ cv nPc nF,
    env.find? (D.ctorName c j) = some (.ctorInfo cv nPc nF) ∧
    cv.type.hasFvar = false ∧
    (∀ mm, mm < D.k → ∃ cvm caps, env.find? (D.member mm) = some (.indInfo cvm caps) ∧
      cvm.levelParams = cv.levelParams) ∧
    (∀ (ψ : LevelParam → Nat) (dsC : List (Nat × Nat × AnnotTerm)) (bodyC : AnnotTerm),
      denoteMeta acval env ψ 0 cv.type = some (mkPisAV dsC bodyC) → nPc ≤ dsC.length →
      ∀ ρ : Nat → V, Sat V (D.params ψ).reverse ρ →
        Sat V ((dsC.take nPc).map (·.2.2)).reverse ρ) ∧
    ∃ A, uNestCanonCrest D.names (cv.levelParams.map .param) nPc cv.type = some A ∧
      uNestOcc D.names 0 0 A = false ∧
      ∀ ψ : LevelParam → Nat, (D.params ψ).length = nPc ∧ (D.fields ψ c j).length = nF ∧
        ∃ (ab : List (Nat × Nat × AnnotTerm)) (Tys : List AnnotTerm),
          denoteMeta acval env ψ (nPc + D.k) A
            = some (mkPisAV ab (AnnotTerm.mkAppN (.bvar (nF + (D.k - 1 - c)))
                (D.resIdx ψ c j))) ∧
          ab.length = nF ∧ Tys.length = D.k ∧
          (∀ mm, mm < D.k → ∃ cvm caps, env.find? (D.member mm) = some (.indInfo cvm caps) ∧
            (∀ ty, uInstPisWith (uNestPhs nPc) cvm.type = some ty →
              denoteMeta acval env ψ (nPc + mm) ty = some (Tys.getD mm default)) ∧
            (∀ ρp X, Sat V (D.params ψ).reverse ρp → InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X →
              D.holeVal ψ ρp X mm ∈ˢ
                interp V (consList ((List.range mm).map (D.holeVal ψ ρp X)) ρp)
                  (Tys.getD mm default))) ∧
          FieldsEqOn V (D.params ψ ++ Tys).reverse (ab.map (·.2.2)) (D.fields ψ c j)

/-- **A recorded block's constructor ownership** (`uNestContainer` agrees with `D`'s
constructors, level params are nodup, and every constructor concludes in its member). -/
structure LfpOwn (env : Env md) (D : LfpDatum V md) : Prop where
  ctors : ∀ c, c < D.k → ∃ nP' L, uNestContainer env (D.member c) = some (nP', L) ∧
    L.length = D.nctors c ∧ ∀ j (hj : j < L.length),
      env.find? (D.ctorName c j) = some (.ctorInfo L[j].1 nP' L[j].2)
  noCtors : ∀ c, c < D.k → ∀ nP',
    uNestContainer env (D.member c) = some (nP', []) →
    ∃ cv caps, env.find? (D.member c) = some (.indInfo cv caps) ∧ cv.levelParams.Nodup ∧
      (∀ ψ, (D.params ψ).length = nP') ∧
      ∀ mm, mm < D.k → ∃ cvm capsm, env.find? (D.member mm) = some (.indInfo cvm capsm) ∧
        cvm.levelParams = cv.levelParams
  lvlNodup : ∀ c, c < D.k → ∃ cv caps, env.find? (D.member c) = some (.indInfo cv caps) ∧
    cv.levelParams.Nodup
  ctorConcl : ∀ c, c < D.k → ∀ j, j < D.nctors c → ∃ cv nPc nF,
    env.find? (D.ctorName c j) = some (.ctorInfo cv nPc nF) ∧
    ∃ bs args, cv.type.stripPis (nPc + nF)
        = some (bs, Expr.mkAppN (.const (D.member c) (cv.levelParams.map .param)) args) ∧
      ∀ ψ, args.length = nPc + (D.ids c ψ).length
  capsCtors : ∀ c, c < D.k → ∀ cv caps,
    env.find? (D.member c) = some (.indInfo cv caps) →
    caps.ctors.length = D.nctors c ∧
    (∀ j, j < D.nctors c → caps.ctors.getD j default = D.ctorName c j) ∧
    (∀ ψ, (D.params ψ).length = caps.nparams)
  formerSort : ∀ c, c < D.k → ∀ cv caps,
    env.find? (D.member c) = some (.indInfo cv caps) →
    ∀ (lps : List LevelParam) (us : List Level) (pArgs : List (Expr md)) (instTy : Expr md)
      (nI : Nat) (ibs : List (Expr md × Ix.Kernel.BinderMeta)) (sC : Level),
      lps = cv.levelParams → us.length = lps.length → pArgs.length = caps.nparams →
      uInstPisWith pArgs (cv.type.instantiateLevelParams lps us) = some instTy →
      instTy.stripPis nI = some (ibs, .sort sC) →
      (∃ bs₀ s₀, cv.type.stripPis (caps.nparams + nI) = some (bs₀, .sort s₀)) ∧
      ∀ φ : LevelParam → Nat,
        Level.eval φ sC = D.w (Level.substFn φ lps us) ∧
        nI = (D.ids c (Level.substFn φ lps us)).length

theorem stripPis_sort_unique :
    ∀ {e : Expr md} {n₁ n₂ : Nat} {bs₁ bs₂ : List (Expr md × Ix.Kernel.BinderMeta)} {s₁ s₂ : Level},
      e.stripPis n₁ = some (bs₁, .sort s₁) →
      e.stripPis n₂ = some (bs₂, .sort s₂) →
      n₁ = n₂ ∧ s₁ = s₂
  | .sort _, 0, 0, _, _, _, _, h1, h2 => by cases h1; cases h2; exact ⟨rfl, rfl⟩
  | .sort _, 0, _ + 1, _, _, _, _, _, h2 => by simp [Expr.stripPis] at h2
  | .sort _, _ + 1, _, _, _, _, _, h1, _ => by simp [Expr.stripPis] at h1
  | .forallE _ b _, n₁ + 1, n₂ + 1, _, _, _, _, h1, h2 => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h1 h2
    obtain ⟨⟨_, _⟩, hb1, heq1⟩ := h1
    obtain ⟨⟨_, _⟩, hb2, heq2⟩ := h2
    cases heq1; cases heq2
    obtain ⟨hn, hs⟩ := stripPis_sort_unique hb1 hb2
    exact ⟨congrArg Nat.succ hn, hs⟩
  | .forallE _ _ _, 0, _, _, _, _, _, h1, _ => by simp [Expr.stripPis] at h1
  | .forallE _ _ _, _ + 1, 0, _, _, _, _, _, h2 => by simp [Expr.stripPis] at h2
  | .bvar _, 0, _, _, _, _, _, h1, _ | .fvar _ _, 0, _, _, _, _, _, h1, _
  | .const _ _, 0, _, _, _, _, _, h1, _ | .app _ _, 0, _, _, _, _, _, h1, _
  | .lam _ _ _, 0, _, _, _, _, _, h1, _ | .letE _ _ _ _, 0, _, _, _, _, _, h1, _
  | .lit _, 0, _, _, _, _, _, h1, _ | .proj _ _ _, 0, _, _, _, _, _, h1, _ => by
    simp [Expr.stripPis] at h1
  | .bvar _, _ + 1, _, _, _, _, _, h1, _ | .fvar _ _, _ + 1, _, _, _, _, _, h1, _
  | .const _ _, _ + 1, _, _, _, _, _, h1, _ | .app _ _, _ + 1, _, _, _, _, _, h1, _
  | .lam _ _ _, _ + 1, _, _, _, _, _, h1, _ | .letE _ _ _ _, _ + 1, _, _, _, _, _, h1, _
  | .lit _, _ + 1, _, _, _, _, _, h1, _ | .proj _ _ _, _ + 1, _, _, _, _, _, h1, _ => by
    simp [Expr.stripPis] at h1

theorem stripPis_instantiate1 :
    ∀ {n : Nat} {e a : Expr md} {k : Nat} {bs : List (Expr md × Ix.Kernel.BinderMeta)} {s : Level},
      e.stripPis n = some (bs, .sort s) →
      ∃ bs', (e.instantiate1 a k).stripPis n = some (bs', .sort s)
  | 0, .sort _, _, _, _, _, h => by cases h; exact ⟨[], rfl⟩
  | 0, .bvar _, _, _, _, _, h | 0, .fvar _ _, _, _, _, _, h | 0, .const _ _, _, _, _, _, h
  | 0, .app _ _, _, _, _, _, h | 0, .lam _ _ _, _, _, _, _, h | 0, .forallE _ _ _, _, _, _, _, h
  | 0, .letE _ _ _ _, _, _, _, _, h | 0, .lit _, _, _, _, _, h | 0, .proj _ _ _, _, _, _, _, h => by
    simp [Expr.stripPis] at h
  | n + 1, .forallE ty b m, a, k, _, s, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs0, _⟩, hb, heq⟩ := h
    cases heq
    obtain ⟨bs', hb'⟩ := stripPis_instantiate1 (a := a) (k := k + 1) hb
    exact ⟨(ty.instantiate1 a k, m) :: bs', by simp [Expr.instantiate1, Expr.stripPis, hb']⟩
  | _ + 1, .bvar _, _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, _, h | _ + 1, .sort _, _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, _, h | _ + 1, .app _ _, _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, _, h | _ + 1, .lit _, _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, _, h => by
    simp [Expr.stripPis] at h

theorem stripPis_instantiateLevelParams :
    ∀ {n : Nat} {e : Expr md} {lps : List LevelParam} {us : List Level}
      {bs : List (Expr md × Ix.Kernel.BinderMeta)} {s : Level},
      e.stripPis n = some (bs, .sort s) →
      ∃ bs', (e.instantiateLevelParams lps us).stripPis n = some (bs', .sort (Level.subst lps us s))
  | 0, .sort _, _, _, _, _, h => by cases h; exact ⟨[], rfl⟩
  | 0, .bvar _, _, _, _, _, h | 0, .fvar _ _, _, _, _, _, h | 0, .const _ _, _, _, _, _, h
  | 0, .app _ _, _, _, _, _, h | 0, .lam _ _ _, _, _, _, _, h | 0, .forallE _ _ _, _, _, _, _, h
  | 0, .letE _ _ _ _, _, _, _, _, h | 0, .lit _, _, _, _, _, h | 0, .proj _ _ _, _, _, _, _, h => by
    simp [Expr.stripPis] at h
  | n + 1, .forallE ty b m, lps, us, _, s, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs0, _⟩, hb, heq⟩ := h
    cases heq
    obtain ⟨bs', hb'⟩ := stripPis_instantiateLevelParams (lps := lps) (us := us) hb
    exact ⟨(ty.instantiateLevelParams lps us, { pw := Ix.Kernel.Level.substPW lps us m.pw, display := m.display }) :: bs',
      by simp [Expr.instantiateLevelParams, Expr.stripPis, hb']⟩
  | _ + 1, .bvar _, _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, _, h | _ + 1, .sort _, _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, _, h | _ + 1, .app _ _, _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, _, h | _ + 1, .lit _, _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, _, h => by
    simp [Expr.stripPis] at h

theorem stripPis_uInstPisWith :
    ∀ {args : List (Expr md)} {n : Nat} {e inst : Expr md}
      {bs : List (Expr md × Ix.Kernel.BinderMeta)} {s : Level},
      e.stripPis (args.length + n) = some (bs, .sort s) →
      uInstPisWith args e = some inst →
      ∃ bs', inst.stripPis n = some (bs', .sort s)
  | [], _, _, _, bs, _, hsp, hi => by cases hi; exact ⟨bs, by simpa using hsp⟩
  | a :: as, n, .forallE _ b _, inst, _, s, hsp, hi => by
    simp only [List.length_cons, Nat.succ_add, Expr.stripPis, Option.map_eq_some_iff] at hsp
    obtain ⟨⟨bs0, _⟩, hb, heq⟩ := hsp
    cases heq
    obtain ⟨bs1, hb1⟩ := stripPis_instantiate1 (a := a) (k := 0) hb
    exact stripPis_uInstPisWith hb1 hi
  | _ :: _, _, .bvar _, _, _, _, _, hi | _ :: _, _, .fvar _ _, _, _, _, _, hi
  | _ :: _, _, .sort _, _, _, _, _, hi | _ :: _, _, .const _ _, _, _, _, _, hi
  | _ :: _, _, .app _ _, _, _, _, _, hi | _ :: _, _, .lam _ _ _, _, _, _, _, hi
  | _ :: _, _, .letE _ _ _ _, _, _, _, _, hi | _ :: _, _, .lit _, _, _, _, _, hi
  | _ :: _, _, .proj _ _ _, _, _, _, _, hi => by simp [uInstPisWith] at hi

omit [SetTheory V] in
/-- Prove `LfpOwn.formerSort` for any former whose type syntactically strips to `.sort s₀`. -/
theorem formerSort_of_stripPis {D : LfpDatum V md} {c nP nI₀ : Nat} {cv : ConstantVal md}
    {caps : IndCaps md} {bs₀ : List (Expr md × Ix.Kernel.BinderMeta)} {s₀ : Level}
    (hnP : caps.nparams = nP)
    (hsp : cv.type.stripPis (nP + nI₀) = some (bs₀, .sort s₀))
    (hw : ∀ ψ, Level.eval ψ s₀ = D.w ψ)
    (hid : ∀ ψ, (D.ids c ψ).length = nI₀) :
    ∀ (lps : List LevelParam) (us : List Level) (pArgs : List (Expr md)) (instTy : Expr md)
      (nI : Nat) (ibs : List (Expr md × Ix.Kernel.BinderMeta)) (sC : Level),
      lps = cv.levelParams → us.length = lps.length → pArgs.length = caps.nparams →
      uInstPisWith pArgs (cv.type.instantiateLevelParams lps us) = some instTy →
      instTy.stripPis nI = some (ibs, .sort sC) →
      (∃ bs' s', cv.type.stripPis (caps.nparams + nI) = some (bs', .sort s')) ∧
      ∀ φ : LevelParam → Nat,
        Level.eval φ sC = D.w (Level.substFn φ lps us) ∧
        nI = (D.ids c (Level.substFn φ lps us)).length := by
  intro lps us pArgs instTy nI ibs sC _ _ hp hinst hspI
  obtain ⟨bs1, hsp1⟩ := stripPis_instantiateLevelParams (lps := lps) (us := us) hsp
  have hsp1' : (cv.type.instantiateLevelParams lps us).stripPis (pArgs.length + nI₀) =
      some (bs1, .sort (Level.subst lps us s₀)) := by
    rwa [hp, hnP]
  obtain ⟨bs2, hsp2⟩ := stripPis_uInstPisWith hsp1' hinst
  obtain ⟨rfl, rfl⟩ := stripPis_sort_unique hspI hsp2
  refine ⟨⟨bs₀, s₀, by rwa [hnP]⟩, fun φ => ⟨?_, (hid _).symm⟩⟩
  rw [Level.eval_subst, hw]

omit [SetTheory V] in
theorem LfpOwn.mono {env env' : Env md} {D : LfpDatum V md} (h : LfpOwn env D)
    (hfwd : ∀ n ci, env.find? n = some ci → (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
      env'.find? n = some ci)
    (hnc : ∀ c, c < D.k → uNestContainer env' (D.member c) = uNestContainer env (D.member c)) :
    LfpOwn env' D where
  ctors := fun c hc => by
    obtain ⟨nP', L, hL, hlen, hj⟩ := h.ctors c hc
    exact ⟨nP', L, (hnc c hc).trans hL, hlen, fun j hjl =>
      hfwd _ _ (hj j hjl) fun _ _ _ _ heq => nomatch heq⟩
  noCtors := fun c hc nP' hL => by
    obtain ⟨cv, caps, hf, hnd, hlen, hall⟩ := h.noCtors c hc nP' ((hnc c hc).symm.trans hL)
    refine ⟨cv, caps, hfwd _ _ hf (fun _ _ _ _ heq => nomatch heq), hnd, hlen, fun mm hmm => ?_⟩
    obtain ⟨cvm, capsm, hfm, hl⟩ := hall mm hmm
    exact ⟨cvm, capsm, hfwd _ _ hfm (fun _ _ _ _ heq => nomatch heq), hl⟩
  lvlNodup := fun c hc => by
    obtain ⟨cv, caps, hf, hnd⟩ := h.lvlNodup c hc
    exact ⟨cv, caps, hfwd _ _ hf (fun _ _ _ _ heq => nomatch heq), hnd⟩
  ctorConcl := fun c hc j hj => by
    obtain ⟨cv, nPc, nF, hf, hsh⟩ := h.ctorConcl c hc j hj
    exact ⟨cv, nPc, nF, hfwd _ _ hf (fun _ _ _ _ heq => nomatch heq), hsh⟩
  capsCtors := fun c hc cv caps hf' => by
    obtain ⟨cv0, caps0, hf0, _⟩ := h.lvlNodup c hc
    have h1 := hfwd _ _ hf0 (fun _ _ _ _ heq => nomatch heq)
    rw [h1] at hf'
    injection hf' with hf'
    injection hf' with _ hcaps
    subst hcaps
    exact h.capsCtors c hc cv0 caps0 hf0
  formerSort := fun c hc cv caps hf' => by
    obtain ⟨cv0, caps0, hf0, _⟩ := h.lvlNodup c hc
    have h1 := hfwd _ _ hf0 (fun _ _ _ _ heq => nomatch heq)
    rw [h1] at hf'
    injection hf' with hf'
    injection hf' with hcv hcaps
    subst hcv; subst hcaps
    exact h.formerSort c hc cv0 caps0 hf0

omit [SetTheory V] in
/-- Ownership for a one-member block (`D.k = 1`). -/
theorem lfpOwn_one {env : Env md} {D : LfpDatum V md} {T : Key md} {cv : ConstantVal md}
    {caps : IndCaps md} {cs : List (ConstantVal md × Nat × Nat)}
    (hk : D.k = 1) (hm : D.member 0 = T) (hf : env.find? T = some (.indInfo cv caps))
    (hcs : caps.ctors.filterMap (uCtorLook env.find? T) = cs)
    (hctors : ∃ nP' L, uNestPick caps cs = some (nP', L) ∧ L.length = D.nctors 0 ∧
      ∀ j (hj : j < L.length), env.find? (D.ctorName 0 j) = some (.ctorInfo L[j].1 nP' L[j].2))
    (hno : ∀ nP', uNestPick caps cs = some (nP', []) →
      cv.levelParams.Nodup ∧ ∀ ψ, (D.params ψ).length = nP')
    (hnd : cv.levelParams.Nodup)
    (hconcl : ∀ nP' L, uNestPick caps cs = some (nP', L) → ∀ j (hj : j < L.length),
      ∃ bs args, L[j].1.type.stripPis (nP' + L[j].2)
          = some (bs, Expr.mkAppN (.const T (L[j].1.levelParams.map .param)) args) ∧
        ∀ ψ, args.length = nP' + (D.ids 0 ψ).length)
    (hcaps : caps.ctors.length = D.nctors 0 ∧
      (∀ j, j < D.nctors 0 → caps.ctors.getD j default = D.ctorName 0 j) ∧
      (∀ ψ, (D.params ψ).length = caps.nparams))
    (hfs : ∀ (lps : List LevelParam) (us : List Level) (pArgs : List (Expr md)) (instTy : Expr md)
      (nI : Nat) (ibs : List (Expr md × Ix.Kernel.BinderMeta)) (sC : Level),
      lps = cv.levelParams → us.length = lps.length → pArgs.length = caps.nparams →
      uInstPisWith pArgs (cv.type.instantiateLevelParams lps us) = some instTy →
      instTy.stripPis nI = some (ibs, .sort sC) →
      (∃ bs₀ s₀, cv.type.stripPis (caps.nparams + nI) = some (bs₀, .sort s₀)) ∧
      ∀ φ : LevelParam → Nat,
        Level.eval φ sC = D.w (Level.substFn φ lps us) ∧
        nI = (D.ids 0 (Level.substFn φ lps us)).length) : LfpOwn env D := by
  have hnc : uNestContainer env T = uNestPick caps cs := by
    unfold uNestContainer; rw [hf]; dsimp only; rw [hcs]
  refine ⟨fun c hc => ?_, fun c hc nP' hL => ?_, fun c hc => ?_, fun c hc j hj => ?_,
    fun c hc cv' caps' hf' => ?_, fun c hc cv' caps' hf' => ?_⟩
  · obtain rfl : c = 0 := by omega
    rw [hm, hnc]; exact hctors
  · obtain rfl : c = 0 := by omega
    rw [hm, hnc] at hL
    obtain ⟨h1, h2⟩ := hno nP' hL
    refine ⟨cv, caps, by rw [hm]; exact hf, h1, h2, fun mm hmm => ?_⟩
    obtain rfl : mm = 0 := by omega
    exact ⟨cv, caps, by rw [hm]; exact hf, rfl⟩
  · obtain rfl : c = 0 := by omega
    exact ⟨cv, caps, by rw [hm]; exact hf, hnd⟩
  · obtain rfl : c = 0 := by omega
    obtain ⟨nP', L, hL, hlen, hfj⟩ := hctors
    have hjL : j < L.length := by rw [hlen]; exact hj
    refine ⟨L[j].1, nP', L[j].2, hfj j hjL, ?_⟩
    rw [hm]
    exact hconcl nP' L hL j hjL
  · obtain rfl : c = 0 := by omega
    rw [hm, hf] at hf'
    injection hf' with hf'
    injection hf' with _ hc'
    subst hc'
    exact hcaps
  · obtain rfl : c = 0 := by omega
    rw [hm, hf] at hf'
    injection hf' with hf'
    injection hf' with hcv' hc'
    subst hcv'; subst hc'
    exact hfs

/-- **Full coverage invariant** except at pending names `ex`: every stored inductive
in `env` other than `Quot` and `ex` is a member of a recorded `D ∈ lfpBlocks` with
distinct member names, matching `caps.all`, `D.N = D.k`, and `LfpOwn env D`. -/
structure LfpCoverEx (env : Env md) (lfpBlocks : List (LfpDatum V md)) (ex : List (Key md)) : Prop where
  cover : ∀ n cv caps, env.find? n = some (.indInfo cv caps) → n ∉ ex →
    n ≠ Ix.Kernel.quotName → ∃ D ∈ lfpBlocks, ∃ mm, mm < D.k ∧ D.member mm = n
  nodup : ∀ D ∈ lfpBlocks, D.names.Nodup
  len : ∀ D ∈ lfpBlocks, D.names.length = D.k
  all : ∀ D ∈ lfpBlocks, ∀ mm, mm < D.k → ∀ cv caps,
    env.find? (D.member mm) = some (.indInfo cv caps) → caps.all = D.names
  fresh : ∀ D ∈ lfpBlocks, ∀ mm, mm < D.k → D.member mm ∉ ex
  own : ∀ D ∈ lfpBlocks, LfpOwn env D
  wid : ∀ D ∈ lfpBlocks, D.N = D.k
  ordered : ∀ (i : Nat) (hi : i < lfpBlocks.length),
    ∃ envD : Env md,
      (∀ n ci, envD.find? n = some ci → (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
        env.find? n = some ci) ∧
      Ix.Kernel.EnvWF envD ∧
      (∀ mm, mm < lfpBlocks[i].k → ∀ j, j < lfpBlocks[i].nctors mm →
        ∃ cv nPc nF, envD.find? (lfpBlocks[i].ctorName mm j) = some (.ctorInfo cv nPc nF)) ∧
      (∀ n cv caps, envD.find? n = some (.indInfo cv caps) → n ∉ lfpBlocks[i].names →
        n ≠ Ix.Kernel.quotName →
        ∃ D' ∈ lfpBlocks.drop (i + 1), ∃ mm, mm < D'.k ∧ D'.member mm = n)

omit [SetTheory V] in
theorem LfpCoverEx.empty : LfpCoverEx (V := V) (md := md) Env.empty [] [] where
  cover := fun _ _ _ h => by simp [Env.find?, Env.empty] at h
  nodup := fun _ hD => nomatch hD
  len := fun _ hD => nomatch hD
  all := fun _ hD => nomatch hD
  fresh := fun _ hD => nomatch hD
  own := fun _ hD => nomatch hD
  wid := fun _ hD => nomatch hD
  ordered := fun _ hi => by simp at hi

/-- **The additive uniform-inductive environment model** (with optional pending
exemption list `ex` during intermediate block staging): wraps `EnvModelM V μ env`
together with `lfpBlocks`, `lfp_ok` (`LfpClause`, `LfpStored`, `LfpReads`, `LfpCtorReads`),
and `lfpCover : LfpCoverEx env lfpBlocks ex`. Leaves `EnvModelM` untouched. -/
structure EnvModelUEx (V : Type w) [SetTheory V] (μ : CheckMode) (env : Env md)
    (ex : List (Key md)) where
  mp : EnvModelM V μ env
  lfpBlocks : List (LfpDatum V md)
  lfp_ok : ∀ D ∈ lfpBlocks,
    LfpClause mp.base2.acval D ∧ LfpStored env D ∧
    LfpReads mp.base2.acval env D ∧ LfpCtorReads mp.base2.acval env D
  lfpCover : LfpCoverEx env lfpBlocks ex

/-- **The additive uniform-inductive environment model** with empty exemption list
(every stored non-`Quot` inductive in `env` is covered in `lfpBlocks`). -/
abbrev EnvModelU (V : Type w) [SetTheory V] (μ : CheckMode) (env : Env md) :=
  EnvModelUEx V μ env []

namespace EnvModelUEx

variable {μ : CheckMode} {env : Env md} {ex : List (Key md)}

/-- Project back to the untouched `EnvModelM`. -/
abbrev toEnvModelM (u : EnvModelUEx V μ env ex) : EnvModelM V μ env := u.mp

/-- The empty environment's uniform model. -/
noncomputable def empty (V : Type w) [SetTheory V] (μ : CheckMode) :
    EnvModelU (md := md) V μ Env.empty where
  mp := EnvModelM.empty V μ
  lfpBlocks := []
  lfp_ok := fun _ h => nomatch h
  lfpCover := LfpCoverEx.empty

/-- Record a newly installed block's lfp clause when all pending exemptions are
covered by `D.names`, clearing `ex` to `[]`. -/
def addLfp (u : EnvModelUEx V μ env ex) (D : LfpDatum V md)
    (hL : LfpClause u.mp.base2.acval D) (hst : LfpStored env D)
    (hrd : LfpReads u.mp.base2.acval env D) (hrdC : LfpCtorReads u.mp.base2.acval env D)
    (hnd : D.names.Nodup) (hlen : D.names.length = D.k)
    (hall : ∀ mm, mm < D.k → ∀ cv caps,
      env.find? (D.member mm) = some (.indInfo cv caps) → caps.all = D.names)
    (hown : LfpOwn env D) (hwid : D.N = D.k)
    (hsub : ∀ n ∈ ex, n ∈ D.names) :
    EnvModelUEx V μ env (ex.filter (fun n => !D.names.contains n)) where
  mp := u.mp
  lfpBlocks := D :: u.lfpBlocks
  lfp_ok := fun D' hD' => by
    rcases List.mem_cons.mp hD' with rfl | h
    · exact ⟨hL, hst, hrd, hrdC⟩
    · exact u.lfp_ok D' h
  lfpCover :=
    { cover := fun n cv caps hf hnex hq => by
        by_cases hmem : n ∈ D.names
        · obtain ⟨mm, hmm, rfl⟩ := List.getElem_of_mem hmem
          refine ⟨D, List.mem_cons_self, mm, hlen ▸ hmm, ?_⟩
          simp [LfpDatum.member, hmm]
        · have hnex0 : n ∉ ex := fun h0 => hmem (hsub n h0)
          obtain ⟨D', hD', mm, hmm, hm⟩ := u.lfpCover.cover n cv caps hf hnex0 hq
          exact ⟨D', List.mem_cons_of_mem D hD', mm, hmm, hm⟩
      nodup := fun D' hD' => (List.mem_cons.mp hD').elim (fun h => h ▸ hnd) (u.lfpCover.nodup D')
      len := fun D' hD' => (List.mem_cons.mp hD').elim (fun h => h ▸ hlen) (u.lfpCover.len D')
      all := fun D' hD' => (List.mem_cons.mp hD').elim (fun h => h ▸ hall) (u.lfpCover.all D')
      fresh := fun D' hD' mm hmm hmem => by
        have hf := List.mem_filter.mp hmem
        rcases List.mem_cons.mp hD' with rfl | hD'
        · have hmemD : D'.member mm ∈ D'.names := by
            simp only [LfpDatum.member, List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_getElem (by omega)]
            exact List.getElem_mem (by omega)
          have hfalse : (!D'.names.contains (D'.member mm)) = false := by
            simp [hmemD]
          rw [hfalse] at hf; exact nomatch hf.2
        · exact u.lfpCover.fresh D' hD' mm hmm hf.1
      own := fun D' hD' => (List.mem_cons.mp hD').elim (fun h => h ▸ hown) (u.lfpCover.own D')
      wid := fun D' hD' => (List.mem_cons.mp hD').elim (fun h => h ▸ hwid) (u.lfpCover.wid D')
      ordered := fun i hi => by
        cases i with
        | zero =>
          refine ⟨env, fun _ _ hf _ => hf, u.mp.base2.wf, ?_, ?_⟩
          · intro mm hmm j hj
            exact hst.2.2 mm (hwid.symm ▸ hmm) j hj
          · intro n cv caps hf hnotD hq
            have hnex0 : n ∉ ex := fun h0 => hnotD (hsub n h0)
            simpa using u.lfpCover.cover n cv caps hf hnex0 hq
        | succ i' =>
          have hi' : i' < u.lfpBlocks.length := by simpa using hi
          simpa using u.lfpCover.ordered i' hi' }

/-- Record a newly installed block's lfp clause, clearing all pending exemptions `ex` to `[]`. -/
def addLfpEx (u : EnvModelUEx V μ env ex) (D : LfpDatum V md)
    (hL : LfpClause u.mp.base2.acval D) (hst : LfpStored env D)
    (hrd : LfpReads u.mp.base2.acval env D) (hrdC : LfpCtorReads u.mp.base2.acval env D)
    (hnd : D.names.Nodup) (hlen : D.names.length = D.k)
    (hall : ∀ mm, mm < D.k → ∀ cv caps,
      env.find? (D.member mm) = some (.indInfo cv caps) → caps.all = D.names)
    (hown : LfpOwn env D) (hwid : D.N = D.k)
    (hex : ex.filter (fun n => !D.names.contains n) = []) :
    EnvModelU V μ env :=
  have hsub : ∀ n ∈ ex, n ∈ D.names := fun n hn =>
    Classical.byContradiction fun hnot => by
      have hmem : n ∈ ex.filter (fun x => !D.names.contains x) :=
        List.mem_filter.mpr ⟨hn, by simp [hnot]⟩
      rw [hex] at hmem; exact nomatch hmem
  { mp := u.mp
    lfpBlocks := D :: u.lfpBlocks
    lfp_ok := (u.addLfp D hL hst hrd hrdC hnd hlen hall hown hwid hsub).lfp_ok
    lfpCover := hex ▸ (u.addLfp D hL hst hrd hrdC hnd hlen hall hown hwid hsub).lfpCover }

/-- Record a block when `ex = []` (no pending exemptions), staying directly in `EnvModelU`. -/
def addLfpNil (u : EnvModelU V μ env) (D : LfpDatum V md)
    (hL : LfpClause u.mp.base2.acval D) (hst : LfpStored env D)
    (hrd : LfpReads u.mp.base2.acval env D) (hrdC : LfpCtorReads u.mp.base2.acval env D)
    (hnd : D.names.Nodup) (hlen : D.names.length = D.k)
    (hall : ∀ mm, mm < D.k → ∀ cv caps,
      env.find? (D.member mm) = some (.indInfo cv caps) → caps.all = D.names)
    (hown : LfpOwn env D) (hwid : D.N = D.k) : EnvModelU V μ env :=
  u.addLfp D hL hst hrd hrdC hnd hlen hall hown hwid (fun _ h => nomatch h)

theorem mem_addLfp (u : EnvModelUEx V μ env ex) (D : LfpDatum V md)
    (hL hst hrd hrdC hnd hlen hall hown hwid hsub) :
    D ∈ (u.addLfp D hL hst hrd hrdC hnd hlen hall hown hwid hsub).lfpBlocks := List.mem_cons_self

theorem lfpClause_of_mem (u : EnvModelUEx V μ env ex) {D : LfpDatum V md} (hD : D ∈ u.lfpBlocks) :
    LfpClause u.mp.base2.acval D :=
  (u.lfp_ok D hD).1

/-- Transport recorded `lfpBlocks` and `lfpCover` across any environment extension
that preserves non-recursor lookups, their leaves, stored & canonical readings,
and coverage/ownership. -/
def transport (u : EnvModelUEx V μ env ex) {env' : Env md} {ex' : List (Key md)}
    (mp' : EnvModelM V μ env')
    (hfind : ∀ n ci, env.find? n = some ci → (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
      env'.find? n = some ci)
    (hag : ∀ n ci, env.find? n = some ci → (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
      mp'.base2.acval n = u.mp.base2.acval n)
    (hreadInd : ∀ n cv caps, env.find? n = some (.indInfo cv caps) → ∀ (ψ : LevelParam → Nat)
      (ta : AnnotTerm), denoteMeta u.mp.base2.acval env ψ 0 cv.type = some ta →
      denoteMeta mp'.base2.acval env' ψ 0 cv.type = some ta)
    (hreadCtor : ∀ n cv nP nF, env.find? n = some (.ctorInfo cv nP nF) → ∀ (ψ : LevelParam → Nat)
      (ta : AnnotTerm), denoteMeta u.mp.base2.acval env ψ 0 cv.type = some ta →
      denoteMeta mp'.base2.acval env' ψ 0 cv.type = some ta)
    (hreadCanon : ∀ n cv nP nF, env.find? n = some (.ctorInfo cv nP nF) →
      ∀ (names : List (Key md)) (A : Expr md),
        uNestCanonCrest names (cv.levelParams.map .param) nP cv.type = some A →
        ∀ (ψ : LevelParam → Nat) (d : Nat) (ta : AnnotTerm),
          denoteMeta u.mp.base2.acval env ψ d A = some ta →
          denoteMeta mp'.base2.acval env' ψ d A = some ta)
    (hreadInst : ∀ n cv caps, env.find? n = some (.indInfo cv caps) →
      ∀ (nP : Nat) (ty : Expr md),
        uInstPisWith (uNestPhs nP) cv.type = some ty →
        ∀ (ψ : LevelParam → Nat) (d : Nat) (ta : AnnotTerm),
          denoteMeta u.mp.base2.acval env ψ d ty = some ta →
          denoteMeta mp'.base2.acval env' ψ d ty = some ta)
    (hback : ∀ n cv caps, env'.find? n = some (.indInfo cv caps) → n ∉ ex' →
      n ≠ Ix.Kernel.quotName → env.find? n = some (.indInfo cv caps) ∧ n ∉ ex)
    (hex' : ∀ n ∈ ex', n ∈ ex ∨ env.find? n = none)
    (hnc : ∀ D ∈ u.lfpBlocks, ∀ c, c < D.k →
      uNestContainer env' (D.member c) = uNestContainer env (D.member c)) :
    EnvModelUEx V μ env' ex' where
  mp := mp'
  lfpBlocks := u.lfpBlocks
  lfp_ok := by
    intro D hD
    obtain ⟨hL, ⟨hlen, hst, hstC⟩, hrd, hrdC⟩ := u.lfp_ok D hD
    refine ⟨hL.congr (fun mm hmm => ?_) (fun c hc j hj => ?_),
      ⟨hlen, fun mm hmm => ?_, fun c hc j hj => ?_⟩, fun mm hmm => ?_, ?_⟩
    · obtain ⟨cv, caps, hf⟩ := hst mm hmm
      exact hag _ _ hf fun _ _ _ _ h => nomatch h
    · obtain ⟨cv, a, b, hf⟩ := hstC c hc j hj
      exact hag _ _ hf fun _ _ _ _ h => nomatch h
    · obtain ⟨cv, caps, hf⟩ := hst mm hmm
      exact ⟨cv, caps, hfind _ _ hf fun _ _ _ _ h => nomatch h⟩
    · obtain ⟨cv, a, b, hf⟩ := hstC c hc j hj
      exact ⟨cv, a, b, hfind _ _ hf fun _ _ _ _ h => nomatch h⟩
    · obtain ⟨cv, caps, hf, hab⟩ := hrd mm hmm
      refine ⟨cv, caps, (hfind _ _ hf fun _ _ _ _ h => nomatch h), fun ψ => ?_⟩
      obtain ⟨ta, ab, hta, heq, h1, h2, h3⟩ := hab ψ
      exact ⟨ta, ab, hreadInd _ _ _ hf ψ _ hta, heq, h1, h2, h3⟩
    · refine ⟨hrdC.1, fun c hc j hj => ?_⟩
      obtain ⟨cv, nPc, nF, hfC, hfv, hlps, hpar, A, hA, hocc, hψ⟩ := hrdC.2 c hc j hj
      refine ⟨cv, nPc, nF, hfind _ _ hfC (fun _ _ _ _ h => nomatch h), hfv, fun mm hmm => ?_,
        fun ψ dsC bodyC hden' hle ρ hsat => ?_, A, hA, hocc, fun ψ => ?_⟩
      · obtain ⟨cvm, caps, hfm, hl⟩ := hlps mm hmm
        exact ⟨cvm, caps, hfind _ _ hfm (fun _ _ _ _ h => nomatch h), hl⟩
      · obtain ⟨ta, hta⟩ := u.mp.type_reads _ (Ix.Kernel.Semantics.Env.find?_mem hfC) ψ
        have hta' := hreadCtor _ _ _ _ hfC ψ ta hta
        have heq : mkPisAV dsC bodyC = ta := Option.some.inj (hden'.symm.trans hta')
        exact hpar ψ dsC bodyC (heq ▸ hta) hle ρ hsat
      · obtain ⟨hpLen, hfLen, ab, Tys, hdenA, habLen, hTysLen, hTys, hfeq⟩ := hψ ψ
        refine ⟨hpLen, hfLen, ab, Tys, hreadCanon _ _ _ _ hfC _ _ hA ψ _ _ hdenA,
          habLen, hTysLen, fun mm hmm => ?_, hfeq⟩
        obtain ⟨cvm, caps, hfm, hinst, hhole⟩ := hTys mm hmm
        exact ⟨cvm, caps, hfind _ _ hfm (fun _ _ _ _ h => nomatch h),
          fun ty hty => hreadInst _ _ _ hfm nPc ty hty ψ _ _ (hinst ty hty), hhole⟩
  lfpCover :=
    { cover := fun n cv caps hf hnex hq => by
        obtain ⟨hf0, hnex0⟩ := hback n cv caps hf hnex hq
        exact u.lfpCover.cover n cv caps hf0 hnex0 hq
      nodup := u.lfpCover.nodup
      len := u.lfpCover.len
      all := fun D hD mm hmm cv caps hf => by
        obtain ⟨cv0, caps0, hf0⟩ := (u.lfp_ok D hD).2.1.2.1 mm hmm
        have hf1 := hfind _ _ hf0 (fun _ _ _ _ h => nomatch h)
        rw [hf1] at hf
        injection hf with hf
        injection hf with _ hcaps
        subst hcaps
        exact u.lfpCover.all D hD mm hmm cv0 caps0 hf0
      fresh := fun D hD mm hmm hmem => by
        rcases hex' _ hmem with h0 | hnone
        · exact u.lfpCover.fresh D hD mm hmm h0
        · obtain ⟨_, _, hf0⟩ := (u.lfp_ok D hD).2.1.2.1 mm hmm
          rw [hnone] at hf0; exact nomatch hf0
      own := fun D hD => (u.lfpCover.own D hD).mono hfind (hnc D hD)
      wid := u.lfpCover.wid
      ordered := fun i hi => by
        obtain ⟨envD, hsubD, hwfD, hctD, hcovD⟩ := u.lfpCover.ordered i hi
        exact ⟨envD, fun n ci hf hnr => hfind n ci (hsubD n ci hf hnr) hnr, hwfD, hctD, hcovD⟩ }

/-- Transport `EnvModelUEx` across a single fresh cons step `c₀` with leaf `A`. -/
def transportCons (u : EnvModelUEx V μ env ex) {c₀ : ConstantInfo md}
    {A : (LevelParam → Nat) → AnnotTerm} {ex' : List (Key md)}
    (mp' : EnvModelM V μ ⟨c₀ :: env.consts⟩)
    (hfresh : env.find? c₀.name = none)
    (hcross : ConsCrossEnv env c₀)
    (hac : mp'.base2.acval = acvalWith u.mp.base2.acval c₀.name A)
    (hex : ∀ n ∈ ex, n ∈ ex')
    (hni : ∀ cv caps, c₀ = .indInfo cv caps → c₀.name = Ix.Kernel.quotName ∨ c₀.name ∈ ex')
    (hex' : ∀ n ∈ ex', n ∈ ex ∨ n = c₀.name)
    (hhead : ∀ D ∈ u.lfpBlocks, ∀ c, c < D.k → uCtorEntry (D.member c) c₀ = none) :
    EnvModelUEx V μ ⟨c₀ :: env.consts⟩ ex' :=
  u.transport mp'
    (fun n ci hf _ => by
      have hne : c₀.name ≠ n := by intro heq; subst heq; rw [hfresh] at hf; exact nomatch hf
      rw [Ix.Kernel.Env.find?_cons, if_neg hne]; exact hf)
    (fun n ci hf _ => by
      have hne : n ≠ c₀.name := by intro heq; subst heq; rw [hfresh] at hf; exact nomatch hf
      rw [hac, acvalWith_ne hne])
    (fun n cv caps hf ψ ta hta => by
      rw [hac]
      have hcb := constsBound_of_constsResolve _
        ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)
      exact denoteMeta_cons_mono hfresh (hcross.typeOf hf) ψ 0 hcb hta)
    (fun n cv nP nF hf ψ ta hta => by
      rw [hac]
      have hcb := constsBound_of_constsResolve _
        ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)
      exact denoteMeta_cons_mono hfresh (hcross.typeOf hf) ψ 0 hcb hta)
    (fun n cv nP nF hf names B hB ψ d ta hta => by
      rw [hac]
      have hcb := uNestCanonCrest_constsBound
        (constsBound_of_constsResolve _
          ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)) hB
      exact denoteMeta_cons_mono hfresh (uNestCanonCrest_consCrossAt (hcross.typeOf hf) hB)
        ψ d hcb hta)
    (fun n cv caps hf nP ty hty ψ d ta hta => by
      rw [hac]
      have hcb := uInstPisWith_constsBound (uNestPhs_constsBound nP)
        (constsBound_of_constsResolve _
          ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)) hty
      exact denoteMeta_cons_mono hfresh
        (uInstPisWith_consCrossAt (uNestPhs_consCrossAt nP) (hcross.typeOf hf) hty)
        ψ d hcb hta)
    (fun n cv caps hf hnex hq => by
      rw [Ix.Kernel.Env.find?_cons] at hf
      split at hf
      · rename_i heq
        subst heq
        rcases hni cv caps (Option.some.inj hf) with hq' | hex''
        · exact absurd hq' hq
        · exact absurd hex'' hnex
      · exact ⟨hf, fun h0 => hnex (hex n h0)⟩)
    (fun n hn => (hex' n hn).imp id fun (h : n = c₀.name) => h ▸ hfresh)
    (fun D hD c hc => by
      obtain ⟨cv, caps, hf⟩ := (u.lfp_ok D hD).2.1.2.1 c hc
      exact uNestContainer_cons hfresh (by rw [hf]; rfl) (hhead D hD c hc))

/-- Transport `EnvModelUEx` across an atomic recursor-rule swap (`EnvModelM.swapP`),
which preserves all non-recursor lookups, all leaves, and all `denoteMeta` readings. -/
def transportSwap (u : EnvModelUEx V μ env ex) {env' : Env md}
    (mp' : EnvModelM V μ env')
    (hfind : ∀ n ci, env.find? n = some ci → (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
      env'.find? n = some ci)
    (hfindBack : ∀ n ci, env'.find? n = some ci → (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
      env.find? n = some ci)
    (hden : ∀ (ψ : LevelParam → Nat) (d : Nat) (e : Expr md),
      denoteMeta u.mp.base2.acval env ψ d e = denoteMeta u.mp.base2.acval env' ψ d e)
    (hac : mp'.base2.acval = u.mp.base2.acval) :
    EnvModelUEx V μ env' ex :=
  u.transport mp' hfind (fun _ _ _ _ => congrFun hac _)
    (fun _ _ _ _ ψ _ h => by rw [hac, ← hden ψ 0 _]; exact h)
    (fun _ _ _ _ _ ψ _ h => by rw [hac, ← hden ψ 0 _]; exact h)
    (fun _ _ _ _ _ _ _ _ ψ d _ h => by rw [hac, ← hden ψ d _]; exact h)
    (fun _ _ _ _ _ _ _ ψ d _ h => by rw [hac, ← hden ψ d _]; exact h)
    (fun n cv caps hf hnex _ => ⟨hfindBack n _ hf (fun _ _ _ _ h => nomatch h), hnex⟩)
    (fun _ hn => Or.inl hn)
    (fun D hD c hc => by
      obtain ⟨cv, caps, hf⟩ := (u.lfp_ok D hD).2.1.2.1 c hc
      refine uNestContainer_congr (by rw [hf, hfind _ _ hf (fun _ _ _ _ h => nomatch h)]) fun n => ?_
      simp only [uCtorLook]
      cases h1 : env.find? n with
      | none =>
        cases h2 : env'.find? n with
        | none => rfl
        | some ci =>
          cases ci with
          | recInfo => rfl
          | _ =>
            have := hfindBack n _ h2 (fun _ _ _ _ h => nomatch h)
            rw [h1] at this; exact nomatch this
      | some ci =>
        cases ci with
        | recInfo =>
          cases h2 : env'.find? n with
          | none => rfl
          | some ci' =>
            cases ci' with
            | recInfo => rfl
            | _ =>
              have := hfindBack n _ h2 (fun _ _ _ _ h => nomatch h)
              rw [h1] at this; exact nomatch this
        | _ =>
          rw [hfind n _ h1 (fun _ _ _ _ h => nomatch h)])

end EnvModelUEx

namespace EnvModelU

variable {μ : CheckMode} {env : Env md}

abbrev toEnvModelM (u : EnvModelU V μ env) : EnvModelM V μ env := u.mp

noncomputable def empty (V : Type w) [SetTheory V] (μ : CheckMode) :
    EnvModelU (md := md) V μ Env.empty :=
  EnvModelUEx.empty V μ

theorem lfpClause_of_mem (u : EnvModelU V μ env) {D : LfpDatum V md} (hD : D ∈ u.lfpBlocks) :
    LfpClause u.mp.base2.acval D :=
  (u.lfp_ok D hD).1

/-- Coverage predicate for a set of covered container names: every name `C` in a
covered set is a member of some recorded `D ∈ u.lfpBlocks` with distinct member names. -/
def LfpCover (u : EnvModelU V μ env) (covered : Key md → Prop) : Prop :=
  ∀ C, covered C → ∃ D ∈ u.lfpBlocks, D.names.Nodup ∧ ∃ mm, mm < D.k ∧ D.member mm = C

/-- `u.lfpCover` immediately implies `LfpCover` for every stored non-`Quot` inductive. -/
theorem lfpCover_stored (u : EnvModelU V μ env) :
    LfpCover u (fun C => C ≠ Ix.Kernel.quotName ∧ ∃ cv caps, env.find? C = some (.indInfo cv caps)) := by
  rintro C ⟨hne, cv, caps, hf⟩
  obtain ⟨D, hD, mm, hmm, hm⟩ := u.lfpCover.cover C cv caps hf (by simp) hne
  exact ⟨D, hD, u.lfpCover.nodup D hD, mm, hmm, hm⟩

end EnvModelU

end Ix.Kernel.Model.Uniform
