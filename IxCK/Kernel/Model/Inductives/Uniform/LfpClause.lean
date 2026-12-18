module

public import IxCK.Kernel.Semantics.Sat
public import IxCK.Kernel.Semantics.Tower.FixLeafI
public import IxCK.Kernel.Model.Annot.EnvModelM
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
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam ConstantInfo ConstantVal)
open Ix.Kernel.Model (EnvModel EnvModelM)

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

/-! ## Additive `EnvModelU`: `EnvModelM` + recorded `lfpBlocks` (zero edits to `EnvModelM`) -/

/-- A recorded block is stored in `env`: its members are stored `indInfo`s and
its constructors are stored `ctorInfo`s. -/
def LfpStored (env : Env md) (D : LfpDatum V md) : Prop :=
  D.names.length = D.k ∧
  (∀ mm, mm < D.k → ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps)) ∧
  ∀ c, c < D.N → ∀ j, j < D.nctors c →
    ∃ cv nP nF, env.find? (D.ctorName c j) = some (.ctorInfo cv nP nF)

/-- A recorded block's formers read as its hole telescopes. -/
def LfpReads (acval : Key md → (LevelParam → Nat) → AnnotTerm) (env : Env md)
    (D : LfpDatum V md) : Prop :=
  ∀ mm, mm < D.k → ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) ∧
    ∀ ψ : LevelParam → Nat, ∃ ab : List (Nat × Nat × AnnotTerm),
      denoteMeta acval env ψ 0 cv.type = some (mkPisAV ab (.sort (D.w ψ))) ∧
      ab.map (·.2.2) = D.pars mm ψ ++ D.ids mm ψ ∧ ∀ d ∈ ab, d.2.1 ≠ 0

/-- **The additive uniform-inductive environment model**: wraps `EnvModelM V μ env`
together with the list of recorded `LfpDatum` blocks and their `LfpClause` /
`LfpStored` / `LfpReads` invariants. Leaves `EnvModelM` untouched. -/
structure EnvModelU (V : Type w) [SetTheory V] (μ : CheckMode) (env : Env md) where
  mp : EnvModelM V μ env
  lfpBlocks : List (LfpDatum V md)
  lfp_ok : ∀ D ∈ lfpBlocks,
    LfpClause mp.base2.acval D ∧ LfpStored env D ∧ LfpReads mp.base2.acval env D

namespace EnvModelU

variable {μ : CheckMode} {env : Env md}

/-- Project back to the untouched `EnvModelM`. -/
abbrev toEnvModelM (u : EnvModelU V μ env) : EnvModelM V μ env := u.mp

/-- Wrap any `EnvModelM` with an empty `lfpBlocks` list. -/
def ofEnvModelM (mp : EnvModelM V μ env) : EnvModelU V μ env where
  mp := mp
  lfpBlocks := []
  lfp_ok := fun _ h => nomatch h

/-- The empty environment's uniform model. -/
noncomputable def empty (V : Type w) [SetTheory V] (μ : CheckMode) :
    EnvModelU (md := md) V μ Env.empty :=
  ofEnvModelM (EnvModelM.empty V μ)

/-- Record a newly installed block's lfp clause. -/
def addLfp (u : EnvModelU V μ env) (D : LfpDatum V md)
    (hL : LfpClause u.mp.base2.acval D) (hst : LfpStored env D)
    (hrd : LfpReads u.mp.base2.acval env D) : EnvModelU V μ env where
  mp := u.mp
  lfpBlocks := D :: u.lfpBlocks
  lfp_ok := fun D' hD' => by
    rcases List.mem_cons.mp hD' with rfl | h
    · exact ⟨hL, hst, hrd⟩
    · exact u.lfp_ok D' h

theorem mem_addLfp (u : EnvModelU V μ env) (D : LfpDatum V md) (hL hst hrd) :
    D ∈ (u.addLfp D hL hst hrd).lfpBlocks := List.mem_cons_self

theorem lfpClause_of_mem (u : EnvModelU V μ env) {D : LfpDatum V md} (hD : D ∈ u.lfpBlocks) :
    LfpClause u.mp.base2.acval D :=
  (u.lfp_ok D hD).1

/-- Transport recorded `lfpBlocks` across any environment extension that preserves
non-recursor lookups, their leaves, and stored former type readings. -/
def transport (u : EnvModelU V μ env) {env' : Env md} (mp' : EnvModelM V μ env')
    (hfind : ∀ n ci, env.find? n = some ci → (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
      env'.find? n = some ci)
    (hag : ∀ n ci, env.find? n = some ci → (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
      mp'.base2.acval n = u.mp.base2.acval n)
    (hread : ∀ n cv caps, env.find? n = some (.indInfo cv caps) → ∀ (ψ : LevelParam → Nat)
      (ta : AnnotTerm), denoteMeta u.mp.base2.acval env ψ 0 cv.type = some ta →
      denoteMeta mp'.base2.acval env' ψ 0 cv.type = some ta) :
    EnvModelU V μ env' where
  mp := mp'
  lfpBlocks := u.lfpBlocks
  lfp_ok := by
    intro D hD
    obtain ⟨hL, ⟨hlen, hst, hstC⟩, hrd⟩ := u.lfp_ok D hD
    refine ⟨hL.congr (fun mm hmm => ?_) (fun c hc j hj => ?_),
      ⟨hlen, fun mm hmm => ?_, fun c hc j hj => ?_⟩, fun mm hmm => ?_⟩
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
      obtain ⟨ab, hta, h1, h2⟩ := hab ψ
      exact ⟨ab, hread _ _ _ hf ψ _ hta, h1, h2⟩

/-- Coverage predicate for a set of covered container names: every name `C` in a
covered set (other than `ex`) is a member of some recorded `D ∈ u.lfpBlocks` with
distinct member names. -/
def LfpCover (u : EnvModelU V μ env) (covered : Key md → Prop) : Prop :=
  ∀ C, covered C → ∃ D ∈ u.lfpBlocks, D.names.Nodup ∧ ∃ mm, mm < D.k ∧ D.member mm = C

end EnvModelU

end Ix.Kernel.Model.Uniform
