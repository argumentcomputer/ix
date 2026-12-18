module

public import IxCK.Kernel.Model.Inductives.Uniform.PosContKit
public import IxCK.Kernel.Model.Inductives.Uniform.SetModel
import IxCK.Kernel.Model.CtxOkKit

@[expose] public section

/-!
# Rules-tier constructor telescope accessibility & `LfpDatum.FitAcc` assembly

Bridges `PosFieldD` / `PosTeleD` (over ANY `J : JudgementsW md` satisfying
`JudgeSoundW J m`, including nested containers via `PosFieldD.cont`) directly
into `TeleAcc.teleBound_support`, `LfpDatum.FitAcc`, Brouwer-tree accessibility
(`closed_of_acc` at `w ≠ 0`, `closedTuple_zero` at `w = 0`), and the fixed-point
/ induction theorems of `LfpTuple`.

Shared by:
* `TransferExperiment.lean` (flat `Even`/`Odd` transfer experiment), and
* `BlockFormerSound.lean` / `DeclBlockStep.lean` (full uniform inductive blocks,
  including nested containers through `Access.lfpP_acc_group`).
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam ConstantInfo ConstantVal BinderMeta)

universe w

variable {V : Type w} [SetTheory V]

/-! ## `holeFam` application equivalence & `holeRel` -/

/-- Folding `app` over `empty` stays `empty`. -/
theorem foldl_app_empty : ∀ (as : List V), as.foldl app (empty : V) = (empty : V)
  | [] => rfl
  | _ :: as => by
    simp only [List.foldl_cons, app_empty]
    exact foldl_app_empty as

/-- **Membership in a `holeFam` application is exact**: when `as.length = Fs.length`,
`x ∈ˢ as.foldl app (holeFam ρ Fs g)` holds iff `as` fits `Fs` AND `x ∈ˢ g as`. -/
theorem mem_foldl_app_holeFam_iff :
    ∀ {ρ : Nat → V} {Fs : List AnnotTerm} {as : List V} {g : List V → V} {x : V},
      as.length = Fs.length →
      (x ∈ˢ as.foldl app (holeFam ρ Fs g) ↔ SpineFit ρ Fs as ∧ x ∈ˢ g as)
  | _, [], [], _, _, _ => by simp [holeFam, SpineFit]
  | _, _ :: _, [], _, _, h => by simp at h
  | _, [], _ :: _, _, _, h => by simp at h
  | ρ, F :: Fs, a :: as, g, x, hlen => by
    have htl : as.length = Fs.length := by simpa using hlen
    simp only [holeFam, List.foldl_cons, SpineFit]
    by_cases ha : a ∈ˢ interp V ρ F
    · rw [app_lamR_pos (by decide) ha, mem_foldl_app_holeFam_iff htl]
      exact ⟨fun ⟨hf, hg⟩ => ⟨⟨ha, hf⟩, hg⟩, fun ⟨⟨_, hf⟩, hg⟩ => ⟨hf, hg⟩⟩
    · rw [app_lamR_of_not_mem (by decide) ha, foldl_app_empty]
      exact ⟨fun hx => absurd hx (not_mem_empty x), fun ⟨⟨h1, _⟩, _⟩ => absurd h1 ha⟩

omit [SetTheory V] in
/-- Lookup into `consList ((List.range n).map f) ρ` at index `n - 1 - m` for `m < n`. -/
theorem consList_range_map_get (f : Nat → V) (ρ : Nat → V) :
    ∀ (n m : Nat), m < n →
      consList ((List.range n).map f) ρ (n - 1 - m) = f m
  | 0, _, hm => by omega
  | n + 1, m, hm => by
    rw [List.range_succ, List.map_append, List.map_singleton, consList_append]
    simp only [consList]
    by_cases heq : m = n
    · subst heq
      simp
    · have hlt : m < n := by omega
      have hidx : n + 1 - 1 - m = (n - 1 - m) + 1 := by omega
      rw [hidx, cons_succ]
      exact consList_range_map_get f ρ n m hlt

omit [SetTheory V] in
/-- Lookup into `consList vs ρ` at index `≥ vs.length` reads `ρ (i - vs.length)`. -/
theorem consList_get_ge :
    ∀ (vs : List V) (ρ : Nat → V) (i : Nat), vs.length ≤ i →
      consList vs ρ i = ρ (i - vs.length)
  | [], ρ, i, _ => by simp [consList]
  | v :: vs, ρ, i, hi => by
    simp only [List.length_cons] at hi ⊢
    simp only [consList]
    rw [consList_get_ge vs (cons v ρ) i (by omega)]
    have h1 : i - vs.length = (i - (vs.length + 1)) + 1 := by omega
    rw [h1, cons_succ]

omit [SetTheory V] in
/-- Lookup into `consList vs ρ` at index `< vs.length` depends only on `vs`. -/
theorem consList_get_lt :
    ∀ (vs : List V) (σ₁ σ₂ : Nat → V) (i : Nat), i < vs.length →
      consList vs σ₁ i = consList vs σ₂ i
  | [], _, _, _, hi => by simp at hi
  | v :: vs, σ₁, σ₂, i, hi => by
    simp only [consList]
    by_cases hlt : i < vs.length
    · exact consList_get_lt vs _ _ i hlt
    · have heq : i = vs.length := by simp at hi; omega
      subst heq
      rw [consList_get_ge vs (cons v σ₁) vs.length (Nat.le_refl _),
          consList_get_ge vs (cons v σ₂) vs.length (Nat.le_refl _)]
      simp

/-- **The hole frame relation** for a block datum `D`: relates any two hole frames
`D.frame ψ ρp X` and `D.frame ψ ρp X'` built from tuples in `InTupleSpace`. -/
def holeRel (D : LfpDatum V md) (ψ : LevelParam → Nat) (ρp : Nat → V) : FrameRel V :=
  fun σ σ' => ∃ X X',
    InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X ∧
    InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X' ∧
    σ = D.frame ψ ρp X ∧ σ' = D.frame ψ ρp X'

theorem holeRel_symm (D : LfpDatum V md) (ψ : LevelParam → Nat) (ρp : Nat → V) :
    (holeRel D ψ ρp).Symm := by
  rintro σ σ' ⟨X, X', hX, hX', rfl, rfl⟩
  exact ⟨X', X, hX', hX, rfl, rfl⟩

theorem holeRel_agreesOff (D : LfpDatum V md) (ψ : LevelParam → Nat) (ρp : Nat → V)
    {ctx : PosCtx md} (hk : ctx.totalHoles = D.k) :
    (holeRel D ψ ρp).AgreesOff (ctx.isHolePos ctx.hi) := by
  rintro σ σ' ⟨X, X', _, _, rfl, rfl⟩ i hi
  have hge : D.k ≤ i := by
    dsimp only [PosCtx.isHolePos, PosCtx.hi] at hi
    omega
  unfold LfpDatum.frame
  rw [consList_get_ge _ ρp i (by simp; omega), consList_get_ge _ ρp i (by simp; omega)]
  simp only [List.length_map, List.length_range]

/-- In `univ w` for `w ≠ 0`, there exists a set `z ∈ˢ univ w` distinct from `pt`. -/
theorem exists_mem_univ_ne_pt {w : Nat} (hw : w ≠ 0) :
    ∃ z : V, z ∈ˢ (univ w : V) ∧ z ≠ (pt : V) := by
  have hU := univ_isTGUniverse (V := V) hw
  have he : (empty : V) ∈ˢ (univ w : V) := empty_mem_univ w
  have hs : (sing (empty : V) : V) ∈ˢ (univ w : V) := hU.sing_mem he he
  by_cases h : (empty : V) = (pt : V)
  · refine ⟨sing empty, hs, fun h' => ?_⟩
    have hmem : (empty : V) ∈ˢ (empty : V) := by
      have : (empty : V) ∈ˢ sing (empty : V) := mem_sing.mpr rfl
      rw [h', ← h] at this
      exact this
    exact not_mem_empty _ hmem
  · exact ⟨empty, he, h⟩

/-- **`holeRel` is rich at `w ≠ 0`**: any tuple in `InTupleSpace` can be enlarged by
adjoining a fixed `z₀ ∈ˢ univ w` with `z₀ ≠ pt` to every fibre. -/
theorem holeRel_richOn (D : LfpDatum V md) (ψ : LevelParam → Nat) (ρp : Nat → V)
    {ctx : PosCtx md} (hw : D.w ψ ≠ 0) (hk : ctx.totalHoles = D.k)
    (hids : ∀ m, m < D.k → ctx.holeAr m = (D.ids m ψ).length) :
    RichOn (ctx.holeQ ctx.hi) (holeRel D ψ ρp) := by
  obtain ⟨z₀, hz₀, hne⟩ := exists_mem_univ_ne_pt (V := V) hw
  have hU := univ_isTGUniverse (V := V) hw
  have he : (empty : V) ∈ˢ (univ (D.w ψ) : V) := empty_mem_univ (D.w ψ)
  have hsing : sing z₀ ∈ˢ (univ (D.w ψ) : V) := hU.sing_mem he hz₀
  rintro σ σ₀ ⟨X, _, hX, _, rfl, rfl⟩ i vs hQ hpt
  let X'' : Nat → V := fun c => graph (fun t => binUnion (app (X c) t) (sing z₀)) (D.idx ψ ρp c)
  have hX'' : InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X'' := by
    intro c hc
    refine graph_mem_famSpace fun t ht => ?_
    exact hU.binUnion_mem he (famSpace_app (hX c hc) ht) hsing
  refine ⟨D.frame ψ ρp X'', ⟨X, X'', hX, hX'', rfl, rfl⟩, ?_, z₀, ?_, hne⟩
  · rintro ⟨j, us, y⟩ hQj hy
    obtain ⟨m, hm, rfl, hlen⟩ := hQj
    have hmD : m < D.k := hk ▸ hm
    have hpos : ctx.hi - 1 - (ctx.nP + m) = D.k - 1 - m := by
      dsimp only [PosCtx.hi] at hk ⊢; omega
    have hulen : us.length = (D.ids m ψ).length := by rw [hlen, hids m hmD]
    unfold Holds at hy ⊢
    dsimp only at hy ⊢
    rw [hpos] at hy ⊢
    unfold LfpDatum.frame at hy ⊢
    rw [consList_range_map_get _ ρp D.k m hmD] at hy ⊢
    unfold LfpDatum.holeVal at hy ⊢
    obtain ⟨hfit, hmem⟩ := (mem_foldl_app_holeFam_iff hulen).mp hy
    refine (mem_foldl_app_holeFam_iff hulen).mpr ⟨hfit, ?_⟩
    have ht : tupW (D.u m ψ) us ∈ˢ D.idx ψ ρp m := tupW_mem hfit
    dsimp only [X'']
    rw [app_graph ht]
    exact mem_binUnion.mpr (Or.inl hmem)
  · obtain ⟨m, hm, rfl, hlen⟩ := hQ
    have hmD : m < D.k := hk ▸ hm
    have hpos : ctx.hi - 1 - (ctx.nP + m) = D.k - 1 - m := by
      dsimp only [PosCtx.hi] at hk ⊢; omega
    have hvlen : vs.length = (D.ids m ψ).length := by rw [hlen, hids m hmD]
    rw [hpos] at hpt ⊢
    unfold LfpDatum.frame at hpt ⊢
    rw [consList_range_map_get _ ρp D.k m hmD] at hpt ⊢
    unfold LfpDatum.holeVal at hpt ⊢
    obtain ⟨hfit, _⟩ := (mem_foldl_app_holeFam_iff hvlen).mp hpt
    refine (mem_foldl_app_holeFam_iff hvlen).mpr ⟨hfit, ?_⟩
    have ht : tupW (D.u m ψ) vs ∈ˢ D.idx ψ ρp m := tupW_mem hfit
    dsimp only [X'']
    rw [app_graph ht]
    exact mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))

/-! ## `TeleSmallSat`, `TeleSmallOn`, and `TeleAccP.congr` -/

/-- Every field in the telescope is `SmallAt w` along satisfying prefixes. -/
def TeleSmallSat (V : Type w) [SetTheory V] (w : Nat) :
    List AnnotTerm → List AnnotTerm → Prop
  | _, [] => True
  | Δ, F :: Fs =>
      (∀ ρ : Nat → V, Sat V Δ ρ → SmallAt w (interp V ρ F)) ∧
      TeleSmallSat V w (F :: Δ) Fs

/-- Every field in the telescope is `SmallAt w` along frames related by `R`. -/
def TeleSmallOn (V : Type w) [SetTheory V] (w : Nat) :
    FrameRel V → List AnnotTerm → Prop
  | _, [] => True
  | R, F :: Fs =>
      (∀ ρ ρ₀, R ρ ρ₀ → SmallAt w (interp V ρ F)) ∧
      TeleSmallOn V w (R.underBoth F) Fs

theorem TeleSmallSat.toOn {w : Nat} :
    ∀ {Δ Fs : List AnnotTerm} {R : FrameRel V},
      (∀ ρ ρ₀, R ρ ρ₀ → Sat V Δ ρ ∧ Sat V Δ ρ₀) →
      TeleSmallSat V w Δ Fs → TeleSmallOn V w R Fs
  | _, [], _, _, _ => trivial
  | _, _ :: _, _, hdom, ⟨h1, h2⟩ =>
      ⟨fun ρ ρ₀ hR => h1 ρ (hdom ρ ρ₀ hR).1,
       TeleSmallSat.toOn
         (fun _ _ ⟨_, ρ, ρ₀, h1', h2', hR, hx, hx₀⟩ =>
           ⟨h1' ▸ Sat_cons V (hdom ρ ρ₀ hR).1 hx, h2' ▸ Sat_cons V (hdom ρ ρ₀ hR).2 hx₀⟩)
         h2⟩

theorem TeleSmallSat.of_sat_iff {w : Nat} :
    ∀ {Δ₁ Δ₂ Xs : List AnnotTerm},
      (∀ ρ : Nat → V, Sat V Δ₁ ρ ↔ Sat V Δ₂ ρ) →
      TeleSmallSat V w Δ₁ Xs → TeleSmallSat V w Δ₂ Xs
  | _, _, [], _, _ => trivial
  | Δ₁, Δ₂, X :: Xs, hiff, ⟨h1, h2⟩ => by
    refine ⟨fun ρ hρ => h1 ρ ((hiff ρ).mpr hρ), TeleSmallSat.of_sat_iff (fun ρ => ?_) h2⟩
    have hcons : cons (ρ 0) (fun j => ρ (j + 1)) = ρ := by funext i; cases i <;> rfl
    exact ⟨fun hs => by
        have h' := Sat_cons V ((hiff _).mp (Sat_tail hs)) (by simpa using hs 0 X rfl)
        rwa [hcons] at h',
      fun hs => by
        have h' := Sat_cons V ((hiff _).mpr (Sat_tail hs)) (by simpa using hs 0 X rfl)
        rwa [hcons] at h'⟩

theorem FieldsEqOn.of_sat_iff :
    ∀ {Δ₁ Δ₂ Xs Ys : List AnnotTerm},
      (∀ ρ : Nat → V, Sat V Δ₁ ρ ↔ Sat V Δ₂ ρ) →
      FieldsEqOn V Δ₁ Xs Ys → FieldsEqOn V Δ₂ Xs Ys
  | _, _, [], [], _, _ => trivial
  | _, _, [], _ :: _, _, h => h.elim
  | _, _, _ :: _, [], _, h => h.elim
  | Δ₁, Δ₂, X :: Xs, Y :: Ys, hiff, ⟨h1, h2⟩ => by
    refine ⟨fun ρ hρ => h1 ρ ((hiff ρ).mpr hρ), FieldsEqOn.of_sat_iff (fun ρ => ?_) h2⟩
    have hcons : cons (ρ 0) (fun j => ρ (j + 1)) = ρ := by funext i; cases i <;> rfl
    exact ⟨fun hs => by
        have h' := Sat_cons V ((hiff _).mp (Sat_tail hs)) (by simpa using hs 0 X rfl)
        rwa [hcons] at h',
      fun hs => by
        have h' := Sat_cons V ((hiff _).mpr (Sat_tail hs)) (by simpa using hs 0 X rfl)
        rwa [hcons] at h'⟩

theorem TeleSmallSat.of_fieldsEqOn {w : Nat} :
    ∀ {Δ As Bs : List AnnotTerm},
      FieldsEqOn V Δ As Bs → TeleSmallSat V w Δ As → TeleSmallSat V w Δ Bs
  | _, [], [], _, _ => trivial
  | Δ, A :: As, B :: Bs, ⟨hAB, hrest⟩, ⟨hsmA, hsmRest⟩ => by
    have hiff : ∀ ρ : Nat → V, Sat V (A :: Δ) ρ ↔ Sat V (B :: Δ) ρ :=
      fun ρ => ⟨sat_cons_congr hAB, sat_cons_congr fun σ hσ => (hAB σ hσ).symm⟩
    refine ⟨fun ρ hρ => by rw [← hAB ρ hρ]; exact hsmA ρ hρ,
      TeleSmallSat.of_fieldsEqOn (FieldsEqOn.of_sat_iff hiff hrest)
        (TeleSmallSat.of_sat_iff hiff hsmRest)⟩
  | _, [], _ :: _, h, _ => h.elim
  | _, _ :: _, [], h, _ => h.elim

theorem TeleSmallOn.of_fieldsEqOn {w : Nat} :
    ∀ {Δ As Bs : List AnnotTerm} {R : FrameRel V},
      (∀ ρ ρ₀, R ρ ρ₀ → Sat V Δ ρ ∧ Sat V Δ ρ₀) →
      FieldsEqOn V Δ As Bs → TeleSmallOn V w R As → TeleSmallOn V w R Bs
  | _, [], [], _, _, _, _ => trivial
  | _, [], _ :: _, _, _, h, _ => h.elim
  | _, _ :: _, [], _, _, h, _ => h.elim
  | Δ, A :: As, B :: Bs, R, hdom, ⟨hAB, hrest⟩, ⟨hsmA, hsmRest⟩ => by
    have hRsub : R.underBoth B = R.underBoth A := by
      funext σ σ'
      apply propext
      constructor
      · rintro ⟨x, ρ, ρ', rfl, rfl, hR, hx, hx'⟩
        exact ⟨x, ρ, ρ', rfl, rfl, hR, (hAB ρ (hdom ρ ρ' hR).1).symm ▸ hx,
          (hAB ρ' (hdom ρ ρ' hR).2).symm ▸ hx'⟩
      · rintro ⟨x, ρ, ρ', rfl, rfl, hR, hx, hx'⟩
        exact ⟨x, ρ, ρ', rfl, rfl, hR, (hAB ρ (hdom ρ ρ' hR).1) ▸ hx,
          (hAB ρ' (hdom ρ ρ' hR).2) ▸ hx'⟩
    refine ⟨fun ρ ρ₀ hR => by rw [← hAB ρ (hdom ρ ρ₀ hR).1]; exact hsmA ρ ρ₀ hR, ?_⟩
    rw [hRsub]
    exact TeleSmallOn.of_fieldsEqOn
      (fun _ _ ⟨x, ρ, ρ', h1, h2, hR, hx, hx'⟩ =>
        ⟨h1 ▸ Sat_cons V (hdom ρ ρ' hR).1 hx, h2 ▸ Sat_cons V (hdom ρ ρ' hR).2 hx'⟩)
      hrest hsmRest

theorem FieldsEqOn.interp_eq_of_spineFit :
    ∀ {Δ As Bs : List AnnotTerm} {ρ : Nat → V},
      FieldsEqOn V Δ As Bs → Sat V Δ ρ →
      ∀ (i : Nat) (A B : AnnotTerm) (vs : List V),
        As[i]? = some A → Bs[i]? = some B → SpineFit ρ (As.take i) vs →
          interp V (consList vs ρ) A = interp V (consList vs ρ) B
  | _, [], [], _, _, _, _, _, _, _, hA, _, _ => by simp at hA
  | _, [], _ :: _, _, h, _, _, _, _, _, _, _, _ => h.elim
  | _, _ :: _, [], _, h, _, _, _, _, _, _, _, _ => h.elim
  | Δ, A :: As, B :: Bs, ρ, ⟨hAB, hrest⟩, hρ, 0, A', B', vs, hA, hB, hsp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hA hB
    subst hA; subst hB
    cases vs with
    | nil => exact hAB ρ hρ
    | cons _ _ => simp [List.take, SpineFit] at hsp
  | Δ, A :: As, B :: Bs, ρ, ⟨_, hrest⟩, hρ, i + 1, A', B', vs, hA, hB, hsp => by
    cases vs with
    | nil => simp [List.take, SpineFit] at hsp
    | cons v vs =>
      simp only [List.take_succ_cons, SpineFit] at hsp
      simp only [List.getElem?_cons_succ] at hA hB
      simp only [consList]
      exact FieldsEqOn.interp_eq_of_spineFit hrest (Sat_cons V hρ hsp.1) i A' B' vs hA hB hsp.2

theorem FieldsEqOn.symm :
    ∀ {Δ As Bs : List AnnotTerm}, FieldsEqOn V Δ As Bs → FieldsEqOn V Δ Bs As
  | _, [], [], _ => trivial
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim
  | _, _ :: _, _ :: _, ⟨hAB, hrest⟩ =>
    ⟨fun ρ hρ => (hAB ρ hρ).symm,
     FieldsEqOn.of_sat_iff (fun _ => ⟨sat_cons_congr hAB, sat_cons_congr fun σ hσ => (hAB σ hσ).symm⟩)
       (FieldsEqOn.symm hrest)⟩

theorem spineFit_congr_of_teleOfFields_eq :
    ∀ {Fs : List AnnotTerm} {ρ₁ ρ₂ : Nat → V} {vs : List V},
      Ix.Kernel.Semantics.teleOfFields ρ₁ Fs = Ix.Kernel.Semantics.teleOfFields ρ₂ Fs →
      (SpineFit ρ₁ Fs vs ↔ SpineFit ρ₂ Fs vs)
  | [], _, _, [], _ => Iff.rfl
  | [], _, _, _ :: _, _ => Iff.rfl
  | _ :: _, _, _, [], _ => Iff.rfl
  | F :: Fs, ρ₁, ρ₂, v :: vs, h => by
    simp only [Ix.Kernel.Semantics.teleOfFields, Ix.Kernel.SetTheory.Tower.TeleS.cons.injEq] at h
    obtain ⟨hF, htail⟩ := h
    simp only [SpineFit, hF]
    exact and_congr_right fun _ => spineFit_congr_of_teleOfFields_eq (congrFun htail v)

theorem TeleSmallOn.of_fieldsOkB_eq {w : Nat} :
    ∀ {Fs Fs' : List AnnotTerm} {R : FrameRel V}
      (f : (Nat → V) → Nat → V),
      (∀ ρ ρ₀, R ρ ρ₀ → w ≠ 0 → FieldsOkB w (f ρ) Fs') →
      (∀ ρ ρ₀, R ρ ρ₀ → ∀ (i : Nat) (F F' : AnnotTerm) (vs : List V),
        Fs[i]? = some F → Fs'[i]? = some F' → SpineFit (f ρ) (Fs'.take i) vs →
          interp V (consList vs ρ) F = interp V (consList vs (f ρ)) F') →
      Fs.length = Fs'.length →
      TeleSmallOn V w R Fs := by
  intro Fs
  induction Fs with
  | nil => intro _ _ _ _ _ _; trivial
  | cons F Fs ih =>
    intro Fs' R f hok heq hlen
    cases Fs' with
    | nil => simp at hlen
    | cons F' Fs' =>
      refine ⟨fun ρ ρ₀ hR hw => ?_, ?_⟩
      · have h0 := heq ρ ρ₀ hR 0 F F' [] rfl rfl (by simp [List.take, SpineFit])
        simp only [consList] at h0
        rw [h0]
        exact (hok ρ ρ₀ hR hw).2.1 hw
      · refine ih (Fs' := Fs') (R := R.underBoth F) (fun σ => cons (σ 0) (f (fun j => σ (j + 1))))
          ?_ ?_ (by simpa using hlen)
        · rintro _ _ ⟨x, ρ, ρ₀, rfl, rfl, hR, hx, _⟩ hw
          have h0 := heq ρ ρ₀ hR 0 F F' [] rfl rfl (by simp [List.take, SpineFit])
          simp only [consList] at h0
          have hx' : x ∈ˢ interp V (f ρ) F' := h0 ▸ hx
          simpa using (hok ρ ρ₀ hR hw).2.2 x hx'
        · rintro _ _ ⟨x, ρ, ρ₀, rfl, rfl, hR, hx, _⟩ i Fi Fi' vs hFi hFi' hsp
          have h0 := heq ρ ρ₀ hR 0 F F' [] rfl rfl (by simp [List.take, SpineFit])
          simp only [consList] at h0
          have hx' : x ∈ˢ interp V (f ρ) F' := h0 ▸ hx
          have hsp' : SpineFit (f ρ) ((F' :: Fs').take (i + 1)) (x :: vs) :=
            ⟨hx', by simpa using hsp⟩
          have h1 := heq ρ ρ₀ hR (i + 1) Fi Fi' (x :: vs) hFi hFi' hsp'
          simpa [consList] using h1

theorem TeleAccP.congr {w : Nat} {Af Af' : Nat → (Nat → V) → V} :
    ∀ {l : Nat} {Q : Nat → Nat → Prop} {R : FrameRel V} {Fs : List AnnotTerm},
      (∀ p, l ≤ p → Af p = Af' p) →
      TeleAccP w Af l Q R Fs → TeleAccP w Af' l Q R Fs
  | _, _, _, [], _, _ => trivial
  | l, Q, R, F :: Fs, h, ⟨h1, h2, h3, h4⟩ => by
    rw [h l (Nat.le_refl l)] at h1 h2
    exact ⟨h1, h2, h3, TeleAccP.congr (fun p hp => h p (by omega)) h4⟩

/-! ## `PosTeleD` semantic reduction (`posTeleD_redJ_full` and `posTeleD_redJ`) -/

section TeleSem

variable {J : JudgementsW md} {env : Env md} {m : EnvModel V env} {φ : LevelParam → Nat}

private theorem denoteMetaSpine_length' {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} {d : Nat} :
    ∀ {xs : List (Expr md)} {ys : List AnnotTerm},
      DenoteMetaSpine acval env φ d xs ys → xs.length = ys.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => congrArg Nat.succ (denoteMetaSpine_length' h)

private theorem wscoped_mkAppN_args' {d : Nat} :
    ∀ {f : Expr md} {args : List (Expr md)},
      Expr.WScoped d (Expr.mkAppN f args) → ∀ a ∈ args, Expr.WScoped d a
  | _, [], _, _, ha => nomatch ha
  | f, _ :: as, h, x, hx => by
    dsimp only [Expr.mkAppN] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · have hfa : Expr.WScoped d (.app f x) := by
        have go : ∀ {g : Expr md} {ys : List (Expr md)},
            Expr.WScoped d (Expr.mkAppN g ys) → Expr.WScoped d g := by
          intro g ys
          induction ys generalizing g with
          | nil => intro hg; exact hg
          | cons y ys ih =>
            intro hg
            dsimp only [Expr.mkAppN] at hg
            exact (by simpa only [Expr.WScoped] using ih hg : Expr.WScoped d g ∧ _).1
        exact go h
      exact (by simpa only [Expr.WScoped] using hfa : _ ∧ Expr.WScoped d x).2
    · exact wscoped_mkAppN_args' h x hx

/-- Full telescope reduction theorem (`posTeleD_redJ_full`): returns the exact `mkPisAV`
decomposition `cura = mkPisAV ab (AnnotTerm.mkAppN hdB resAs)` alongside `domAs`, `nfAs`,
and `resAs`. -/
theorem posTeleD_redJ_full (hJ : JudgeSoundW J m) {ctx : PosCtx md} {base : Nat} :
    ∀ {nF j mm : Nat} {cur : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)},
      PosTeleD J env ctx base nF j cur ords nfs mm resArgs →
      Rules.Frame (base + j) cur →
      ∀ {Δa : List AnnotTerm} {cura : AnnotTerm},
        CtxOk m φ (base + j) Δa cur →
        denoteMeta m.acval env φ (base + j) cur = some cura →
        Rules.Graded V Δa cura →
        ∃ (ab : List (Nat × Nat × AnnotTerm)) (hdB : AnnotTerm)
          (domAs nfAs resAs : List AnnotTerm),
          cura = mkPisAV ab (AnnotTerm.mkAppN hdB resAs) ∧
          ab.map (·.2.2) = domAs ∧
          domAs.length = nF ∧ nfAs.length = nF ∧
          resAs.length = ctx.holeAr mm ∧
          FieldsEqOn V Δa domAs nfAs ∧
          (∀ i, i < nF → ∃ nf nfa,
            nfs[i]? = some nf ∧ nfAs[i]? = some nfa ∧
            denoteMeta m.acval env φ (base + j + i) nf = some nfa ∧
            Rules.Frame (base + j + i) nf) ∧
          DenoteMetaSpine m.acval env φ (base + j + nF) resArgs resAs ∧
          (∀ a ∈ resArgs, Expr.WScoped (base + j + nF) a) := by
  intro nF j mm cur ords nfs resArgs ht
  match ht with
  | .nil (hty := hty) (resArgs := resArgs) hmm hlen hargs =>
    intro hfr Δa cura _ hcur _
    obtain ⟨hdB, as, _, has, rfl⟩ := denoteMeta_mkAppN_inv hcur
    refine ⟨[], hdB, [], [], as, rfl, rfl, rfl, rfl, ?_, trivial, fun _ hi => by omega, ?_, ?_⟩
    · rw [← denoteMetaSpine_length' has, hlen]
    · simpa using has
    · simpa using wscoped_mkAppN_args' hfr.1
  | .cons (nF := nF') (dom := dom) (body := body) (domNf := domNf) (mb := mb)
      (ord := ord) (ords := ords) (restNfs := restNfs) (resArgs := resArgs) hfd hord hu4 hrest =>
    intro hfr Δa cura hC hcur hg
    obtain ⟨da, ba, hda, hba, rfl⟩ := denoteMeta_forallE_inv hcur
    have hCDom : CtxOk m φ (base + j) Δa dom :=
      hC.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
    have hCBody : CtxOk m φ (base + j) Δa body :=
      hC.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
    have hwsP : Expr.WScoped (base + j) dom ∧ Expr.WScoped (base + j) body := by
      simpa only [Expr.WScoped] using hfr.1
    have hfrDom : Rules.Frame (base + j) dom :=
      ⟨hwsP.1, (Bool.and_eq_true _ _ ▸ hfr.2.1).1,
       fun l hl => hfr.2.2 l (by simp [Expr.fvarLeaves, hl])⟩
    have hgDom : Rules.Graded V Δa da := fun ρ hρ =>
      ⟨(WellDenoted_pi V ρ _ _ da ba ▸ (hg ρ hρ).1).1,
       (AnnotValid_pi V ρ _ _ da ba ▸ (hg ρ hρ).2).1⟩
    have hgBody : Rules.Graded V (da :: Δa) ba := fun ρ hρ => by
      have h0 : ρ 0 ∈ˢ interp V (fun j => ρ (j + 1)) da := by
        have := hρ 0 da rfl; simpa using this
      have htl : Sat V Δa (fun j => ρ (j + 1)) := Sat_tail hρ
      have hcons : cons (ρ 0) (fun j => ρ (j + 1)) = ρ := by funext i; cases i <;> rfl
      have h1 := (WellDenoted_pi V _ _ _ da ba ▸ (hg _ htl).1).2 (ρ 0) h0
      have h2 := (AnnotValid_pi V _ _ _ da ba ▸ (hg _ htl).2).2.1 (ρ 0) h0
      rw [hcons] at h1 h2
      exact ⟨h1, h2⟩
    have hfrOpen : Rules.Frame (base + (j + 1)) (body.instantiate1 (.fvar (base + j) dom)) := by
      rw [show base + (j + 1) = base + j + 1 by omega]
      refine ⟨hwsP.1.instantiate1 0 hwsP.2,
        Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 (Bool.and_eq_true _ _ ▸ hfr.2.1).2, ?_⟩
      intro l hl
      rcases Expr.fvarLeaves_instantiate1 body 0 hl with hl' | hl'
      · exact hfr.2.2 l (by simp [Expr.fvarLeaves, hl'])
      · simp only [Expr.fvarLeaves, List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact hfrDom.2.1
        · exact hfr.2.2 l (by simp [Expr.fvarLeaves, hl'])
    have hCOpen : CtxOk m φ (base + (j + 1)) (da :: Δa)
        (body.instantiate1 (.fvar (base + j) dom)) := by
      rw [show base + (j + 1) = base + j + 1 by omega]
      exact CtxOk.open hCBody hCDom hda hgDom
    have hba' : denoteMeta m.acval env φ (base + (j + 1))
        (body.instantiate1 (.fvar (base + j) dom)) = some ba := by
      rwa [show base + (j + 1) = base + j + 1 by omega]
    obtain ⟨hfrNf, _, dnfa, hdnfa, _, heqDom⟩ := posFieldD_redJ hJ hfd hfrDom hCDom hda hgDom
    obtain ⟨abRest, hdB, domAs, nfAs, resAs, hbaEq, hmapRest, hlenD, hlenN, hlenR, hfeq, hstep, hresSp, hresWs⟩ :=
      posTeleD_redJ_full hJ hrest hfrOpen hCOpen hba' hgBody
    refine ⟨(0, pwBit φ mb.pw, da) :: abRest, hdB, da :: domAs, dnfa :: nfAs, resAs,
      by simp [mkPisAV, hbaEq], by simp [hmapRest], by simp [hlenD], by simp [hlenN], hlenR,
      ⟨heqDom, hfeq⟩, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨domNf, dnfa, rfl, rfl, by simpa using hdnfa, by simpa using hfrNf⟩
      | succ i =>
        obtain ⟨nf, nfa, h1, h2, h3, h4⟩ := hstep i (by omega)
        refine ⟨nf, nfa, by simpa using h1, by simpa using h2, ?_, ?_⟩
        · rwa [show base + j + (i + 1) = base + (j + 1) + i by omega]
        · rwa [show base + j + (i + 1) = base + (j + 1) + i by omega]
    · rwa [show base + j + (nF' + 1) = base + (j + 1) + nF' by omega]
    · rwa [show base + j + (nF' + 1) = base + (j + 1) + nF' by omega]

/-- **Telescope reduction theorem (`posTeleD_redJ`)**: walking a `PosTeleD`
derivation over ANY `JudgeSoundW J m` produces declared field readings `domAs`,
carried normal-form readings `nfAs` (`FieldsEqOn V Δa domAs nfAs`), and result
index readings `resAs` (`DenoteMetaSpine`), with every carried `nf` framed and
reading to its entry in `nfAs`. -/
theorem posTeleD_redJ (hJ : JudgeSoundW J m) {ctx : PosCtx md} {base : Nat}
    {nF j mm : Nat} {cur : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)}
    (ht : PosTeleD J env ctx base nF j cur ords nfs mm resArgs)
    (hfr : Rules.Frame (base + j) cur)
    {Δa : List AnnotTerm} {cura : AnnotTerm}
    (hC : CtxOk m φ (base + j) Δa cur)
    (hcur : denoteMeta m.acval env φ (base + j) cur = some cura)
    (hg : Rules.Graded V Δa cura) :
    ∃ (domAs nfAs resAs : List AnnotTerm),
      domAs.length = nF ∧ nfAs.length = nF ∧
      resAs.length = ctx.holeAr mm ∧
      FieldsEqOn V Δa domAs nfAs ∧
      (∀ i, i < nF → ∃ nf nfa,
        nfs[i]? = some nf ∧ nfAs[i]? = some nfa ∧
        denoteMeta m.acval env φ (base + j + i) nf = some nfa ∧
        Rules.Frame (base + j + i) nf) ∧
      DenoteMetaSpine m.acval env φ (base + j + nF) resArgs resAs ∧
      (∀ a ∈ resArgs, Expr.WScoped (base + j + nF) a) := by
  obtain ⟨_, _, domAs, nfAs, resAs, _, _, h1, h2, h3, h4, h5, h6, h7⟩ :=
    posTeleD_redJ_full hJ ht hfr hC hcur hg
  exact ⟨domAs, nfAs, resAs, h1, h2, h3, h4, h5, h6, h7⟩

/-! ## Helper mask & container-frame machinery for mutual `posFieldD_accJ` / `posTeleD_accJ` -/

/-- Telescope `SpineFit` invariance when domain `i` only reads bvars `< k + i`. -/
private theorem nodup_getElem_inj {α : Type _} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have h' : x = xs[j]'(by simpa using hj) := heq
        exact absurd (h' ▸ List.getElem_mem (by simpa using hj)) hnd.1
    | succ i =>
      cases j with
      | zero =>
        have h' : xs[i]'(by simpa using hi) = x := heq
        exact absurd (h' ▸ List.getElem_mem (by simpa using hi)) hnd.1
      | succ j => exact congrArg Nat.succ (ih hnd.2 (by simpa using hi) (by simpa using hj) heq)

theorem spineFit_congr_of_bvarsBelow {Fs : List AnnotTerm} {k : Nat} {xs : List V} {σ₁ σ₂ : Nat → V}
    (hbv : ∀ i F, Fs[i]? = some F → Term.bvarsBelow (k + i) F.erase)
    (hag : ∀ j, j < k → σ₁ j = σ₂ j) :
    SpineFit σ₁ Fs xs ↔ SpineFit σ₂ Fs xs := by
  induction Fs generalizing k xs σ₁ σ₂ with
  | nil => cases xs <;> exact Iff.rfl
  | cons F Fs ih =>
    cases xs with
    | nil => exact Iff.rfl
    | cons x xs =>
      have hF : interp V σ₁ F = interp V σ₂ F :=
        interp_congr_noBVar F (noBVar_of_bvarsBelow_all (by simpa using hbv 0 F rfl))
          fun j hj => hag j (Nat.lt_of_not_ge hj)
      simp only [SpineFit, hF]
      refine and_congr_right fun _ =>
        ih (k := k + 1)
          (fun i G hG => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbv (i + 1) G hG)
          fun j hj => by
            cases j with
            | zero => rfl
            | succ j => exact hag j (by omega)

/-- Extracting per-domain `bvarsBelow` from a closed `mkPisAV` tower. -/
theorem bvarsBelow_of_mkPisAV_aux :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {body : AnnotTerm} {k : Nat},
      Term.bvarsBelow k (mkPisAV ab body).erase →
      ∀ i F, (ab.map (·.2.2))[i]? = some F → Term.bvarsBelow (k + i) F.erase
  | [], _, _, _, _, _, h => by simp at h
  | d :: rest, body, k, hbv, i, F, hi => by
    have h1 : Term.bvarsBelow k d.2.2.erase ∧ Term.bvarsBelow (k + 1) (mkPisAV rest body).erase := hbv
    cases i with
    | zero =>
      simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi; simpa using h1.1
    | succ i =>
      simp only [List.map_cons, List.getElem?_cons_succ] at hi
      have ih := bvarsBelow_of_mkPisAV_aux h1.2 i F hi
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

/-- Helper mask corresponding to `TAgr totalHoles ord l`: positions `< l` that are
ordinary, plus positions `≥ l + totalHoles`. -/
def tagrMask (k : Nat) (ord : Nat → Bool) (l i : Nat) : Prop :=
  (i < l ∧ ord (l - 1 - i) = true) ∨ l + k ≤ i

omit [SetTheory V] in
theorem tagrMask_iff_tagr {k : Nat} {ord : Nat → Bool} {l : Nat} {τ τ' : Nat → V} :
    (∀ i, tagrMask k ord l i → τ i = τ' i) ↔ TAgr k ord l τ τ' := by
  constructor
  · intro h i
    exact ⟨fun hi ho => h i (Or.inl ⟨hi, ho⟩), fun hi => h i (Or.inr hi)⟩
  · intro h i hm
    rcases hm with ⟨hi, ho⟩ | hi
    · exact (h i).1 hi ho
    · exact (h i).2 hi

/-- Lift a single `Occ V` from depth `d₀` up by `k` slots to `d₀ + k`. -/
def liftOcc (k : Nat) (o : Occ V) : Occ V :=
  (o.1 + k, o.2)

theorem holds_shiftFrame_iff {k : Nat} {ρ : Nat → V} {o : Occ V} :
    Holds (shiftFrame k ρ) o ↔ Holds ρ (liftOcc k o) := Iff.rfl

/-- Container-frame extension of `σ` at `ctxBase.hi` with `grpNames.length` inner holes
permuted from `D`'s `holeVal`s via `idxInD`. -/
noncomputable def contExtFrame (D : LfpDatum V md) (ψC : LevelParam → Nat)
    (paAs : List AnnotTerm) (nG : Nat) (idxInD : Nat → Nat)
    (σ Y : Nat → V) : Nat → V :=
  let ρp := consList (paAs.map (interp V σ)) σ
  consList ((List.range nG).map fun c => D.holeVal ψC ρp Y (idxInD c)) σ

/-- Extended frame relation on `ctxBase.hi + nG` combining outer `R₀` on `σ` with
inner `InTupleSpace w D.N (D.idx ψC (ρp σ))` on `Y`. -/
def contExtRel (D : LfpDatum V md) (ψC : LevelParam → Nat)
    (paAs : List AnnotTerm) (nG : Nat) (idxInD : Nat → Nat)
    (R₀ : FrameRel V) : FrameRel V :=
  fun τ τ' => ∃ σ σ' Y Y',
    R₀ σ σ' ∧
    InTupleSpace (D.w ψC) D.N (D.idx ψC (consList (paAs.map (interp V σ)) σ)) Y ∧
    InTupleSpace (D.w ψC) D.N (D.idx ψC (consList (paAs.map (interp V σ')) σ')) Y' ∧
    τ = contExtFrame D ψC paAs nG idxInD σ Y ∧
    τ' = contExtFrame D ψC paAs nG idxInD σ' Y'

theorem contExtRel_symm {D : LfpDatum V md} {ψC : LevelParam → Nat}
    {paAs : List AnnotTerm} {nG : Nat} {idxInD : Nat → Nat} {R₀ : FrameRel V}
    (hS : R₀.Symm) : (contExtRel D ψC paAs nG idxInD R₀).Symm := by
  rintro _ _ ⟨σ, σ', Y, Y', hR, hY, hY', rfl, rfl⟩
  exact ⟨σ', σ, Y', Y, hS σ σ' hR, hY', hY, rfl, rfl⟩

theorem contExtRel_agreesOff {D : LfpDatum V md} {ψC : LevelParam → Nat}
    {paAs : List AnnotTerm} {ctxBase : PosCtx md} {cIdxs : List Nat} {idxInD : Nat → Nat}
    {R₀ : FrameRel V} (hAg : R₀.AgreesOff (ctxBase.isHolePos ctxBase.hi)) :
    (contExtRel D ψC paAs cIdxs.length idxInD R₀).AgreesOff
      ((ctxBase.pushCont cIdxs).isHolePos (ctxBase.pushCont cIdxs).hi) := by
  rintro _ _ ⟨σ, σ', Y, Y', hR, _, _, rfl, rfl⟩ i hi
  have hge : cIdxs.length ≤ i := by
    simp only [PosCtx.isHolePos, PosCtx.hi, PosCtx.totalHoles_pushCont,
      Nat.sub_self, Nat.zero_le, true_and, Nat.not_lt] at hi
    dsimp only [PosCtx.pushCont] at hi
    omega
  unfold contExtFrame
  rw [consList_get_ge _ σ i (by simp; omega), consList_get_ge _ σ' i (by simp; omega)]
  simp only [List.length_map, List.length_range]
  refine hAg σ σ' hR (i - cIdxs.length) ?_
  have hnP : (ctxBase.pushCont cIdxs).nP = ctxBase.nP := rfl
  simp only [PosCtx.isHolePos, PosCtx.hi, PosCtx.totalHoles_pushCont, hnP] at hi ⊢
  omega

/-- `holeFam` depends on `ρ` only through `teleOfFields ρ Fs`. -/
theorem holeFam_eq_of_teleOfFields_eq :
    ∀ {Fs : List AnnotTerm} {ρ₁ ρ₂ : Nat → V} {g : List V → V},
      Ix.Kernel.Semantics.teleOfFields ρ₁ Fs = Ix.Kernel.Semantics.teleOfFields ρ₂ Fs →
      holeFam ρ₁ Fs g = holeFam ρ₂ Fs g
  | [], _, _, _, _ => rfl
  | F :: Fs, ρ₁, ρ₂, g, h => by
    simp only [Ix.Kernel.Semantics.teleOfFields, Ix.Kernel.SetTheory.Tower.TeleS.cons.injEq] at h
    obtain ⟨hF, htail⟩ := h
    simp only [holeFam]
    rw [hF]
    refine lamR_congr fun a _ => ?_
    exact holeFam_eq_of_teleOfFields_eq (congrFun htail a)

/-- `D.holeVal` and `D.idx` are identical at any two parameter frames with equal `teleOfFields`. -/
theorem holeVal_eq_of_teleOfFields_eq {D : LfpDatum V md} {ψC : LevelParam → Nat}
    {ρp₁ ρp₂ : Nat → V} {Y : Nat → V} {mc : Nat}
    (h : Ix.Kernel.Semantics.teleOfFields ρp₁ (D.ids mc ψC) =
         Ix.Kernel.Semantics.teleOfFields ρp₂ (D.ids mc ψC)) :
    D.idx ψC ρp₁ mc = D.idx ψC ρp₂ mc ∧
    D.holeVal ψC ρp₁ Y mc = D.holeVal ψC ρp₂ Y mc :=
  ⟨by unfold LfpDatum.idx idxSet; rw [h],
   by unfold LfpDatum.holeVal; exact holeFam_eq_of_teleOfFields_eq h⟩

theorem contExtRel_richOn {D : LfpDatum V md} {ψC : LevelParam → Nat}
    {paAs : List AnnotTerm} {ctxBase : PosCtx md} {cIdxs : List Nat} {idxInD : Nat → Nat}
    {R₀ : FrameRel V}
    (hw : D.w ψC ≠ 0)
    (hRefl : ∀ σ σ', R₀ σ σ' → R₀ σ σ)
    (hTeleEq : ∀ σ σ', R₀ σ σ' → ∀ cD, cD < D.N →
      Ix.Kernel.Semantics.teleOfFields (consList (paAs.map (interp V σ)) σ) (D.ids cD ψC) =
      Ix.Kernel.Semantics.teleOfFields (consList (paAs.map (interp V σ')) σ') (D.ids cD ψC))
    (hRich₀ : RichOn (ctxBase.holeQ ctxBase.hi) R₀)
    (hIdxInD : ∀ c, c < cIdxs.length → idxInD c < D.N ∧ cIdxs.getD c 0 = (D.ids (idxInD c) ψC).length) :
    RichOn ((ctxBase.pushCont cIdxs).holeQ (ctxBase.pushCont cIdxs).hi)
      (contExtRel D ψC paAs cIdxs.length idxInD R₀) := by
  obtain ⟨z₀, hz₀, hne⟩ := exists_mem_univ_ne_pt (V := V) hw
  have hU := univ_isTGUniverse (V := V) hw
  have he : (empty : V) ∈ˢ (univ (D.w ψC) : V) := empty_mem_univ (D.w ψC)
  have hsing : sing z₀ ∈ˢ (univ (D.w ψC) : V) := hU.sing_mem he hz₀
  rintro _ _ ⟨σ, σ₀, Y, _, hR, hY, _, rfl, rfl⟩ i vs hQ hpt
  obtain ⟨m, hm, hiEq, harEq⟩ := hQ
  rw [PosCtx.totalHoles_pushCont] at hm
  by_cases hmOuter : m < ctxBase.totalHoles
  · -- Outer hole: enlarge `σ` to `σ''` via `hRich₀`, keep `Y` fixed!
    have hpos : i = (ctxBase.hi - 1 - (ctxBase.nP + m)) + cIdxs.length := by
      rw [hiEq, PosCtx.hi_pushCont, PosCtx.pushCont]
      simp only [PosCtx.hi] at hmOuter ⊢
      omega
    have harOuter : vs.length = ctxBase.holeAr m := by
      rwa [PosCtx.holeAr_pushCont_lt ctxBase cIdxs hmOuter] at harEq
    have hQouter : ctxBase.holeQ ctxBase.hi (ctxBase.hi - 1 - (ctxBase.nP + m)) vs.length :=
      ⟨m, hmOuter, rfl, harOuter⟩
    have hptOuter : (pt : V) ∈ˢ vs.foldl app (σ (ctxBase.hi - 1 - (ctxBase.nP + m))) := by
      rw [hpos] at hpt
      unfold contExtFrame at hpt
      rw [consList_get_ge _ σ _ (by simp)] at hpt
      simpa only [List.length_map, List.length_range, Nat.add_sub_cancel] using hpt
    obtain ⟨σ'', hR'', hle'', z, hz, hzne⟩ := hRich₀ σ σ₀ hR _ vs hQouter hptOuter
    have hY'' : InTupleSpace (D.w ψC) D.N (D.idx ψC (consList (paAs.map (interp V σ'')) σ'')) Y := by
      intro cD hcD
      rw [← (holeVal_eq_of_teleOfFields_eq (Y := Y) (hTeleEq σ σ'' hR'' cD hcD)).1]
      exact hY cD hcD
    refine ⟨contExtFrame D ψC paAs cIdxs.length idxInD σ'' Y,
      ⟨σ, σ'', Y, Y, hR'', hY, hY'', rfl, rfl⟩, ?_, z, ?_, hzne⟩
    · rintro ⟨j, us, y⟩ hQj hy
      obtain ⟨m', hm', rfl, har'⟩ := hQj
      rw [PosCtx.totalHoles_pushCont] at hm'
      by_cases hm'Outer : m' < ctxBase.totalHoles
      · have hpos' : (ctxBase.pushCont cIdxs).hi - 1 - ((ctxBase.pushCont cIdxs).nP + m') =
            (ctxBase.hi - 1 - (ctxBase.nP + m')) + cIdxs.length := by
          rw [PosCtx.hi_pushCont]; dsimp only [PosCtx.pushCont, PosCtx.hi]; omega
        have har'' : us.length = ctxBase.holeAr m' := by
          rwa [PosCtx.holeAr_pushCont_lt ctxBase cIdxs hm'Outer] at har'
        unfold Holds contExtFrame at hy ⊢
        dsimp only at hy ⊢
        rw [hpos'] at hy ⊢
        rw [consList_get_ge _ σ _ (by simp)] at hy
        rw [consList_get_ge _ σ'' _ (by simp)]
        simp only [List.length_map, List.length_range, Nat.add_sub_cancel] at hy ⊢
        exact hle'' (ctxBase.hi - 1 - (ctxBase.nP + m'), us, y) ⟨m', hm'Outer, rfl, har''⟩ hy
      · let c' := m' - ctxBase.totalHoles
        have hc' : c' < cIdxs.length := by omega
        have hpos' : (ctxBase.pushCont cIdxs).hi - 1 - ((ctxBase.pushCont cIdxs).nP + m') =
            cIdxs.length - 1 - c' := by
          rw [PosCtx.hi_pushCont]; dsimp only [PosCtx.pushCont, PosCtx.hi]; omega
        unfold Holds contExtFrame at hy ⊢
        dsimp only at hy ⊢
        rw [hpos'] at hy ⊢
        rw [consList_range_map_get _ σ cIdxs.length c' hc'] at hy
        rw [consList_range_map_get _ σ'' cIdxs.length c' hc']
        rw [← (holeVal_eq_of_teleOfFields_eq (Y := Y) (hTeleEq σ σ'' hR'' _ (hIdxInD c' hc').1)).2]
        exact hy
    · rw [hpos]
      unfold contExtFrame
      rw [consList_get_ge _ σ'' _ (by simp)]
      simpa only [List.length_map, List.length_range, Nat.add_sub_cancel] using hz
  · -- Inner container hole `c = m - ctxBase.totalHoles`: keep `σ`, enlarge `Y` to `Y''`!
    let c := m - ctxBase.totalHoles
    have hc : c < cIdxs.length := by omega
    have hmEq : m = ctxBase.totalHoles + c := by omega
    let ρp := consList (paAs.map (interp V σ)) σ
    let Y'' : Nat → V := fun cD => graph (fun t => binUnion (app (Y cD) t) (sing z₀)) (D.idx ψC ρp cD)
    have hY'' : InTupleSpace (D.w ψC) D.N (D.idx ψC ρp) Y'' := fun cD hcD =>
      graph_mem_famSpace fun t ht => hU.binUnion_mem he (famSpace_app (hY cD hcD) ht) hsing
    refine ⟨contExtFrame D ψC paAs cIdxs.length idxInD σ Y'',
      ⟨σ, σ, Y, Y'', hRefl σ σ₀ hR, hY, hY'', rfl, rfl⟩, ?_, z₀, ?_, hne⟩
    · rintro ⟨j, us, y⟩ hQj hy
      obtain ⟨m', hm', rfl, har'⟩ := hQj
      rw [PosCtx.totalHoles_pushCont] at hm'
      by_cases hm'Outer : m' < ctxBase.totalHoles
      · have hpos' : (ctxBase.pushCont cIdxs).hi - 1 - ((ctxBase.pushCont cIdxs).nP + m') ≥ cIdxs.length := by
          rw [PosCtx.hi_pushCont]; dsimp only [PosCtx.pushCont, PosCtx.hi]; omega
        unfold Holds contExtFrame at hy ⊢
        dsimp only at hy ⊢
        rw [consList_get_ge _ σ _ (by simp; omega)] at hy ⊢
        simp only [List.length_map, List.length_range] at hy ⊢
        exact hy
      · let c' := m' - ctxBase.totalHoles
        have hc' : c' < cIdxs.length := by omega
        have hm'Eq : m' = ctxBase.totalHoles + c' := by omega
        have hpos' : (ctxBase.pushCont cIdxs).hi - 1 - ((ctxBase.pushCont cIdxs).nP + m') =
            cIdxs.length - 1 - c' := by
          rw [PosCtx.hi_pushCont]; dsimp only [PosCtx.pushCont, PosCtx.hi]; omega
        have hulen : us.length = (D.ids (idxInD c') ψC).length := by
          rw [har', hm'Eq, PosCtx.holeAr_pushCont_add, (hIdxInD c' hc').2]
        unfold Holds contExtFrame at hy ⊢
        dsimp only at hy ⊢
        rw [hpos'] at hy ⊢
        rw [consList_range_map_get _ σ cIdxs.length c' hc'] at hy ⊢
        unfold LfpDatum.holeVal at hy ⊢
        obtain ⟨hfit, hmem⟩ := (mem_foldl_app_holeFam_iff hulen).mp hy
        refine (mem_foldl_app_holeFam_iff hulen).mpr ⟨hfit, ?_⟩
        have ht : tupW (D.u (idxInD c') ψC) us ∈ˢ D.idx ψC ρp (idxInD c') := tupW_mem hfit
        dsimp only [Y'']
        rw [app_graph ht]
        exact mem_binUnion.mpr (Or.inl hmem)
    · have hpos : i = cIdxs.length - 1 - c := by
        rw [hiEq, PosCtx.hi_pushCont]; dsimp only [PosCtx.pushCont, PosCtx.hi]; omega
      have hvlen : vs.length = (D.ids (idxInD c) ψC).length := by
        rw [harEq, hmEq, PosCtx.holeAr_pushCont_add, (hIdxInD c hc).2]
      rw [hpos] at hpt ⊢
      unfold contExtFrame at hpt ⊢
      rw [consList_range_map_get _ σ cIdxs.length c hc] at hpt ⊢
      unfold LfpDatum.holeVal at hpt ⊢
      obtain ⟨hfit, _⟩ := (mem_foldl_app_holeFam_iff hvlen).mp hpt
      refine (mem_foldl_app_holeFam_iff hvlen).mpr ⟨hfit, ?_⟩
      have ht : tupW (D.u (idxInD c) ψC) vs ∈ˢ D.idx ψC ρp (idxInD c) := tupW_mem hfit
      dsimp only [Y'']
      rw [app_graph ht]
      exact mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))

/-- Fold a finite list of `SizeOn`/`InvOn` per-index bounds into a single `binUnion` bound. -/
theorem fold_frame_bounds {w : Nat} {R : FrameRel V} {M : Nat → Prop} :
    ∀ (n : Nat) (P : Nat → ((Nat → V) → V) → Prop),
      (∀ i, i < n → ∃ A : (Nat → V) → V, SizeOn w R A ∧ InvOn M A ∧ P i A) →
      (∀ i (A₁ A₂ : (Nat → V) → V), (∀ σ, A₁ σ ⊆ˢ A₂ σ) → P i A₁ → P i A₂) →
      ∃ A : (Nat → V) → V, SizeOn w R A ∧ InvOn M A ∧ ∀ i, i < n → P i A
  | 0, _, _, _ =>
    ⟨fun _ => empty, fun _ _ _ hw => empty_mem_univ w, InvOn.const M empty, fun _ hi => by omega⟩
  | n + 1, P, hall, hmono => by
    obtain ⟨A₁, hS₁, hI₁, hP₁⟩ := fold_frame_bounds n P (fun i hi => hall i (by omega)) hmono
    obtain ⟨A₂, hS₂, hI₂, hP₂⟩ := hall n (by omega)
    let A : (Nat → V) → V := fun σ => binUnion (A₁ σ) (A₂ σ)
    refine ⟨A, fun σ σ₀ hR hw =>
      (univ_isTGUniverse hw).binUnion_mem (empty_mem_univ w) (hS₁ σ σ₀ hR hw) (hS₂ σ σ₀ hR hw),
      fun σ₁ σ₂ hM => by simp only [A, hI₁ σ₁ σ₂ hM, hI₂ σ₁ σ₂ hM], fun i hi => ?_⟩
    by_cases hlt : i < n
    · exact hmono i A₁ A (fun σ x hx => mem_binUnion.mpr (Or.inl hx)) (hP₁ i hlt)
    · have heq : i = n := by omega
      subst heq
      exact hmono i A₂ A (fun σ x hx => mem_binUnion.mpr (Or.inr hx)) hP₂

/-- Type regime for a covered container application `C.{us} (pArgs ++ iArgs)` at `w ≠ 0`:
if `nPc = 0` then `pArgs = []` and the term is hole-free; if `nPc ≠ 0` then `LfpClause.injNePt`
forces every element `x ≠ pt`, so truth-valuedness forces every fibre to be `empty`. -/
theorem typeReg_cont {D : LfpDatum V md} {ψC : LevelParam → Nat} {mmC : Nat}
    {paAs iAs : List AnnotTerm} {R : FrameRel V} {kBase : Nat} {nfa : AnnotTerm}
    (hClause : LfpClause m.acval D) (hSymm : R.Symm)
    (hw : D.w ψC ≠ 0) (hmmC : mmC < D.N)
    (hVal : ∀ ρ ρ', R ρ ρ' →
      let σ := shiftFrame kBase ρ
      let ρp := consList (paAs.map (interp V σ)) σ
      Sat V (D.params ψC).reverse ρp ∧
      tupW (D.u mmC ψC) (iAs.map (interp V ρ)) ∈ˢ D.idx ψC ρp mmC ∧
      interp V ρ nfa = app (D.carrier ψC ρp mmC) (tupW (D.u mmC ψC) (iAs.map (interp V ρ))))
    (hZeroPar : (D.params ψC).length = 0 → ConstOn R nfa) :
    TypeReg R nfa := by
  by_cases hp0 : (D.params ψC).length = 0
  · exact fun _ => hZeroPar hp0
  · intro htv
    have hemp : ∀ ρ ρ', R ρ ρ' → interp V ρ nfa = empty := by
      intro ρ ρ' hR
      obtain ⟨hSat, ht, hEq⟩ := hVal ρ ρ' hR
      have hsub := mem_univZero.mp (htv ρ ρ' hR).1
      refine ext fun y => ⟨fun hy => ?_, fun hy => absurd hy (not_mem_empty y)⟩
      exfalso
      have hypt : y = pt := mem_unitSet_iff.mp (hsub y hy)
      rw [hEq] at hy
      obtain ⟨j, fs, _, hyeq⟩ := hClause.carrier_case hSat hmmC ht hy
      exact hClause.injNePt ψC hw hp0 mmC j fs (hyeq.symm.trans hypt)
    intro ρ ρ' hR
    rw [hemp ρ ρ' hR, hemp ρ' ρ (hSymm ρ ρ' hR)]

/-! ## Mutual accessibility theorems: `posFieldD_accJ_aux` / `posContMem_accJ_aux` / `posContCtor_accJ_aux` / `posTeleD_accJ_aux` -/

/-- Return predicate of `posContCtor_accJ_aux` for constructor `j` of container member `cD`. -/
def ContCtorAccOut (D : LfpDatum V md) (ψC : LevelParam → Nat)
    (paAs : List AnnotTerm) (ctxBase : PosCtx md) (R₀ : FrameRel V)
    (M₀ : Nat → Prop) (cD j : Nat) : Prop :=
  ∃ A : (Nat → V) → V,
    SizeOn (D.w ψC) R₀ A ∧ InvOn M₀ A ∧
    ∀ σ σ₀, R₀ σ σ₀ →
      let ρp := consList (paAs.map (interp V σ)) σ
      ∀ Y, InTupleSpace (D.w ψC) D.N (D.idx ψC ρp) Y →
        ∀ t, t ∈ˢ D.idx ψC ρp cD → ∀ fs,
          D.HFits ψC ρp Y t cD j fs →
          ∃ (B : V) (g : V → Occ V ⊕ (Nat × V × V)),
            B ⊆ˢ A σ ∧
            (∀ b, b ∈ˢ B →
              ItemIn D.N (fun m => m < D.N)
                (fun s o => Adm (ctxBase.holeQ ctxBase.hi) o ∧ Holds s o)
                (D.idx ψC ρp) σ Y (g b)) ∧
            ∀ σ' Y', R₀ σ σ' →
              let ρp' := consList (paAs.map (interp V σ')) σ'
              InTupleSpace (D.w ψC) D.N (D.idx ψC ρp') Y' →
              (∀ b, b ∈ˢ B →
                ItemIn D.N (fun m => m < D.N)
                  (fun s o => Adm (ctxBase.holeQ ctxBase.hi) o ∧ Holds s o)
                  (D.idx ψC ρp') σ' Y' (g b)) →
              D.HFits ψC ρp' Y' t cD j fs

/-! ## Mutual induction motives and constructor cases for `@PosFieldD.rec` / `@PosTeleD.rec` -/

private def AccMotiveField (m : EnvModel V env) (φ : LevelParam → Nat) (w : Nat)
    (ctx : PosCtx md) (dep : Nat) (e nf : Expr md)
    (_ : PosFieldD J env ctx dep e nf) : Prop :=
  ∀ (_ : ContCoverAt m ctx φ w) (_ : ctx.hi ≤ dep) (_ : Rules.Frame dep e)
    {Δa : List AnnotTerm} {ea : AnnotTerm}
    (_ : CtxOk m φ dep Δa e)
    (_ : ctx.sort.isSome = true → CtxOkPrefix m φ dep Δa e)
    (_ : denoteMeta m.acval env φ dep e = some ea)
    (_ : Rules.Graded V Δa ea)
    {R : FrameRel V} {M : Nat → Prop}
    (_ : R.AgreesOff (ctx.isHolePos dep))
    (_ : R.Symm)
    (_ : ∀ ρ ρ', R ρ ρ' → Sat V Δa ρ ∧ Sat V Δa ρ')
    (_ : w ≠ 0 → RichOn (ctx.holeQ dep) R)
    (_ : ∀ i, ¬ M i → ctx.isHolePos dep i ∨
      (i < dep - ctx.hi ∧ exprNoFvarIn (dep - 1 - i) (dep - 1 - i + 1) nf = true)),
    ∃ (nfa : AnnotTerm) (A : (Nat → V) → V),
      denoteMeta m.acval env φ dep nf = some nfa ∧
      (∀ ρ : Nat → V, Sat V Δa ρ → interp V ρ ea = interp V ρ nfa) ∧
      AccOn w (ctx.holeQ dep) R A nfa ∧
      AccOn w (ctx.holeQ dep) R A ea ∧
      SizeOn w R A ∧
      InvOn M A ∧
      (w ≠ 0 → TypeReg R nfa)

private def AccMotiveMem (m : EnvModel V env) (φ : LevelParam → Nat) (w : Nat)
    (ctx ctxBase : PosCtx md) (lpsC : List LevelParam) (nPc : Nat)
    (us : List Level) (pArgs : List (Expr md)) (sC : Level)
    (grpNames : List (Key md)) (cIdxs : List Nat) (instTys : List (Expr md)) (c : Nat)
    (_ : PosContMem J env ctx ctxBase lpsC nPc us pArgs sC grpNames cIdxs instTys c) : Prop :=
  ∀ (_ : ContCoverAt m (ctxBase.pushCont cIdxs) φ w)
    {D : LfpDatum V md} {pAsBase : List AnnotTerm} {ΔBase : List AnnotTerm}
    {idxInD idxInGrp : Nat → Nat} {R₀ : FrameRel V} {instTysAs : List AnnotTerm}
    (_ : LfpClause m.acval D) (_ : LfpStored env D)
    (_ : LfpReads m.acval env D) (_ : LfpCtorReads m.acval env D)
    (_ : LfpOwn env D) (_ : D.names.Nodup) (_ : D.names.length = D.k)
    (_ : D.N = D.k)
    (_ : grpNames.Nodup) (_ : ∀ x, x ∈ grpNames ↔ x ∈ D.names)
    (_ : grpNames.length = D.k) (_ : cIdxs.length = grpNames.length)
    (_ : instTys.length = grpNames.length)
    (_ : D.w (Level.substFn φ lpsC us) = w)
    (_ : us.length = lpsC.length) (_ : pArgs.length = nPc)
    (_ : ∀ a ∈ pArgs, Rules.Frame ctxBase.hi a)
    (_ : ∀ a ∈ pArgs, CtxOkPrefix m φ ctxBase.hi ΔBase a)
    (_ : DenoteMetaSpine m.acval env φ ctxBase.hi pArgs pAsBase)
    (_ : ΔBase.length = ctxBase.hi)
    (_ : ∀ c', c' < grpNames.length → idxInD c' < D.k ∧ D.member (idxInD c') = grpNames.getD c' default)
    (_ : ∀ cD, cD < D.k → idxInGrp cD < grpNames.length ∧ grpNames.getD (idxInGrp cD) default = D.member cD)
    (_ : ∀ c', c' < grpNames.length → idxInGrp (idxInD c') = c')
    (_ : ∀ cD, cD < D.k → idxInD (idxInGrp cD) = cD)
    (_ : R₀.Symm) (_ : R₀.AgreesOff (ctxBase.isHolePos ctxBase.hi))
    (_ : D.w (Level.substFn φ lpsC us) ≠ 0 → RichOn (ctxBase.holeQ ctxBase.hi) R₀)
    (_ : ∀ σ σ', R₀ σ σ' → R₀ σ σ)
    (_ : ∀ σ σ', R₀ σ σ' →
      Sat V ΔBase σ ∧ Sat V ΔBase σ' ∧
      (∀ a ∈ pAsBase, WellDenotedV V σ a) ∧
      (∀ a ∈ pAsBase, WellDenotedV V σ' a) ∧
      Sat V (D.params (Level.substFn φ lpsC us)).reverse (consList (pAsBase.map (interp V σ)) σ) ∧
      Sat V (D.params (Level.substFn φ lpsC us)).reverse (consList (pAsBase.map (interp V σ')) σ'))
    (_ : ∀ σ σ', R₀ σ σ' → ∀ cD, cD < D.N →
      Ix.Kernel.Semantics.teleOfFields (consList (pAsBase.map (interp V σ)) σ) (D.ids cD (Level.substFn φ lpsC us)) =
      Ix.Kernel.Semantics.teleOfFields (consList (pAsBase.map (interp V σ')) σ') (D.ids cD (Level.substFn φ lpsC us)))
    (_ : instTysAs.length = grpNames.length)
    (_ : ∀ c', c' < grpNames.length →
      denoteMeta m.acval env φ ctxBase.hi (instTys.getD c' default) = some (instTysAs.getD c' default) ∧
      (∀ σ : Nat → V, Sat V ΔBase σ → WellDenotedV V σ (instTysAs.getD c' default)) ∧
      (∀ σ σ₀, R₀ σ σ₀ →
        ∀ Y, InTupleSpace (D.w (Level.substFn φ lpsC us)) D.N
          (D.idx (Level.substFn φ lpsC us) (consList (pAsBase.map (interp V σ)) σ)) Y →
          D.holeVal (Level.substFn φ lpsC us) (consList (pAsBase.map (interp V σ)) σ) Y (idxInD c') ∈ˢ
            interp V σ (instTysAs.getD c' default)))
    (_ : ∀ c', c' < grpNames.length → cIdxs.getD c' 0 = (D.ids (idxInD c') (Level.substFn φ lpsC us)).length)
    (_ : ∀ c', c' < grpNames.length → Rules.Frame ctxBase.hi (instTys.getD c' default))
    (_ : ∀ c', c' < grpNames.length → CtxOkPrefix m φ ctxBase.hi ΔBase (instTys.getD c' default))
    (_ : c < grpNames.length),
    let ψC := Level.substFn φ lpsC us
    let M₀ : Nat → Prop := fun j => ctxBase.totalHoles ≤ j
    ∃ A : (Nat → V) → V, SizeOn (D.w ψC) R₀ A ∧ InvOn M₀ A ∧
      ∀ j, j < D.nctors (idxInD c) →
        ∀ σ σ₀, R₀ σ σ₀ →
          let ρp := consList (pAsBase.map (interp V σ)) σ
          ∀ Y, InTupleSpace (D.w ψC) D.N (D.idx ψC ρp) Y →
            ∀ t, t ∈ˢ D.idx ψC ρp (idxInD c) → ∀ fs,
              D.HFits ψC ρp Y t (idxInD c) j fs →
              ∃ (B : V) (g : V → Occ V ⊕ (Nat × V × V)),
                B ⊆ˢ A σ ∧
                (∀ b, b ∈ˢ B →
                  ItemIn D.N (fun m => m < D.N)
                    (fun s o => Adm (ctxBase.holeQ ctxBase.hi) o ∧ Holds s o)
                    (D.idx ψC ρp) σ Y (g b)) ∧
                ∀ σ' Y', R₀ σ σ' →
                  let ρp' := consList (pAsBase.map (interp V σ')) σ'
                  InTupleSpace (D.w ψC) D.N (D.idx ψC ρp') Y' →
                  (∀ b, b ∈ˢ B →
                    ItemIn D.N (fun m => m < D.N)
                      (fun s o => Adm (ctxBase.holeQ ctxBase.hi) o ∧ Holds s o)
                      (D.idx ψC ρp') σ' Y' (g b)) →
                  D.HFits ψC ρp' Y' t (idxInD c) j fs

private def AccMotiveCtor (m : EnvModel V env) (φ : LevelParam → Nat) (w : Nat)
    (ctxBase : PosCtx md) (nPc : Nat) (us : List Level) (pArgs : List (Expr md))
    (grpNames : List (Key md)) (cIdxs : List Nat) (instTys : List (Expr md))
    (c : Nat) (ctorKey : Key md) (cvCj : ConstantVal md) (nFj : Nat)
    (_ : PosContCtor J env ctxBase nPc us pArgs grpNames cIdxs instTys c ctorKey cvCj nFj) : Prop :=
  ∀ (_ : ContCoverAt m (ctxBase.pushCont cIdxs) φ w)
    {D : LfpDatum V md} {lpsC : List LevelParam} {pAsBase : List AnnotTerm} {ΔBase : List AnnotTerm}
    {idxInD idxInGrp : Nat → Nat} {R₀ : FrameRel V} {instTysAs : List AnnotTerm}
    {j : Nat} {cvCm : ConstantVal md} {capsCm : IndCaps md}
    (_ : LfpClause m.acval D) (_ : LfpStored env D)
    (_ : LfpReads m.acval env D) (_ : LfpCtorReads m.acval env D)
    (_ : LfpOwn env D) (_ : D.names.Nodup) (_ : D.names.length = D.k)
    (_ : D.N = D.k)
    (_ : grpNames.Nodup) (_ : ∀ x, x ∈ grpNames ↔ x ∈ D.names)
    (_ : grpNames.length = D.k) (_ : cIdxs.length = grpNames.length)
    (_ : instTys.length = grpNames.length)
    (_ : D.w (Level.substFn φ lpsC us) = w)
    (_ : us.length = lpsC.length) (_ : pArgs.length = nPc)
    (_ : ∀ a ∈ pArgs, Rules.Frame ctxBase.hi a)
    (_ : ∀ a ∈ pArgs, CtxOkPrefix m φ ctxBase.hi ΔBase a)
    (_ : DenoteMetaSpine m.acval env φ ctxBase.hi pArgs pAsBase)
    (_ : ΔBase.length = ctxBase.hi)
    (_ : ∀ c', c' < grpNames.length → idxInD c' < D.k ∧ D.member (idxInD c') = grpNames.getD c' default)
    (_ : ∀ cD, cD < D.k → idxInGrp cD < grpNames.length ∧ grpNames.getD (idxInGrp cD) default = D.member cD)
    (_ : ∀ c', c' < grpNames.length → idxInGrp (idxInD c') = c')
    (_ : ∀ cD, cD < D.k → idxInD (idxInGrp cD) = cD)
    (_ : R₀.Symm) (_ : R₀.AgreesOff (ctxBase.isHolePos ctxBase.hi))
    (_ : D.w (Level.substFn φ lpsC us) ≠ 0 → RichOn (ctxBase.holeQ ctxBase.hi) R₀)
    (_ : ∀ σ σ', R₀ σ σ' → R₀ σ σ)
    (_ : ∀ σ σ', R₀ σ σ' →
      Sat V ΔBase σ ∧ Sat V ΔBase σ' ∧
      (∀ a ∈ pAsBase, WellDenotedV V σ a) ∧
      (∀ a ∈ pAsBase, WellDenotedV V σ' a) ∧
      Sat V (D.params (Level.substFn φ lpsC us)).reverse (consList (pAsBase.map (interp V σ)) σ) ∧
      Sat V (D.params (Level.substFn φ lpsC us)).reverse (consList (pAsBase.map (interp V σ')) σ'))
    (_ : ∀ σ σ', R₀ σ σ' → ∀ cD, cD < D.N →
      Ix.Kernel.Semantics.teleOfFields (consList (pAsBase.map (interp V σ)) σ) (D.ids cD (Level.substFn φ lpsC us)) =
      Ix.Kernel.Semantics.teleOfFields (consList (pAsBase.map (interp V σ')) σ') (D.ids cD (Level.substFn φ lpsC us)))
    (_ : instTysAs.length = grpNames.length)
    (_ : ∀ c', c' < grpNames.length →
      denoteMeta m.acval env φ ctxBase.hi (instTys.getD c' default) = some (instTysAs.getD c' default) ∧
      (∀ σ : Nat → V, Sat V ΔBase σ → WellDenotedV V σ (instTysAs.getD c' default)) ∧
      (∀ σ σ₀, R₀ σ σ₀ →
        ∀ Y, InTupleSpace (D.w (Level.substFn φ lpsC us)) D.N
          (D.idx (Level.substFn φ lpsC us) (consList (pAsBase.map (interp V σ)) σ)) Y →
          D.holeVal (Level.substFn φ lpsC us) (consList (pAsBase.map (interp V σ)) σ) Y (idxInD c') ∈ˢ
            interp V σ (instTysAs.getD c' default)))
    (_ : ∀ c', c' < grpNames.length → cIdxs.getD c' 0 = (D.ids (idxInD c') (Level.substFn φ lpsC us)).length)
    (_ : ∀ c', c' < grpNames.length → Rules.Frame ctxBase.hi (instTys.getD c' default))
    (_ : ∀ c', c' < grpNames.length → CtxOkPrefix m φ ctxBase.hi ΔBase (instTys.getD c' default))
    (_ : c < grpNames.length) (_ : j < D.nctors (idxInD c))
    (_ : ctorKey = D.ctorName (idxInD c) j)
    (_ : env.find? (D.member (idxInD c)) = some (.indInfo cvCm capsCm))
    (_ : cvCm.levelParams = lpsC),
    ContCtorAccOut D (Level.substFn φ lpsC us) pAsBase ctxBase R₀ (fun i => ctxBase.totalHoles ≤ i) (idxInD c) j

private def AccMotiveTele (m : EnvModel V env) (φ : LevelParam → Nat) (w : Nat)
    (ctx : PosCtx md) (base nF l : Nat) (cur : Expr md)
    (ords : List Bool) (nfs : List (Expr md)) (mm : Nat) (resArgs : List (Expr md))
    (_ : PosTeleD J env ctx base nF l cur ords nfs mm resArgs) : Prop :=
  ∀ {ord : Nat → Bool}
    (_ : base = ctx.hi)
    (_ : ContCoverAt m ctx φ w)
    (_ : ∀ i, i < nF → ords.getD i false = ord (l + i))
    (_ : ∀ p, p < l → ord p = false → ∀ nf ∈ nfs,
      exprNoFvarIn (base + p) (base + p + 1) nf = true)
    (_ : Rules.Frame (base + l) cur)
    {Δa : List AnnotTerm} {cura : AnnotTerm} {R : FrameRel V}
    {nfAs resAs : List AnnotTerm}
    (_ : CtxOk m φ (base + l) Δa cur)
    (_ : ctx.sort.isSome = true → CtxOkPrefix m φ (base + l) Δa cur)
    (_ : denoteMeta m.acval env φ (base + l) cur = some cura)
    (_ : Rules.Graded V Δa cura)
    (_ : R.AgreesOff (ctx.isHolePos (base + l)))
    (_ : R.Symm)
    (_ : ∀ ρ ρ', R ρ ρ' → Sat V Δa ρ ∧ Sat V Δa ρ')
    (_ : w ≠ 0 → RichOn (ctx.holeQ (base + l)) R)
    (_ : nfAs.length = nF)
    (_ : TeleSmallOn V w R nfAs)
    (_ : ∀ i, i < nF → ∃ nf nfa,
      nfs[i]? = some nf ∧ nfAs[i]? = some nfa ∧
      denoteMeta m.acval env φ (base + l + i) nf = some nfa ∧
      Rules.Frame (base + l + i) nf)
    (_ : DenoteMetaSpine m.acval env φ (base + l + nF) resArgs resAs)
    (_ : ∀ a ∈ resArgs, Expr.WScoped (base + l + nF) a),
    ∃ (Af : Nat → (Nat → V) → V),
      TeleAccP w Af l (ctx.holeQ (base + l)) R nfAs ∧
      (∀ p τ τ', TAgr ctx.totalHoles ord p τ τ' → Af p τ = Af p τ') ∧
      (∀ i F, nfAs[i]? = some F → ord (l + i) = true →
        ∀ τ τ', TAgr ctx.totalHoles ord (l + i) τ τ' → interp V τ F = interp V τ' F) ∧
      (∀ e ∈ resAs, NoBVar (ctx.isHolePos (base + l + nF)) e)

private theorem accCase_constSelf {w : Nat}
    {ctx : PosCtx md} {dep : Nat} {e : Expr md}
    (hmf : exprMemberFree ctx.names e = true) (hno : exprNoFvarIn ctx.nP ctx.hi e = true) :
    AccMotiveField (J := J) m φ w ctx dep e e (.constSelf hmf hno) := by
  intro _ hdep hfr _ ea _ _ hea _ R M hAg _ _ _ _
  have hnb : NoBVar (ctx.isHolePos dep) ea :=
    denoteMeta_noBVar_of_noFvarIn m.cval_closed hdep hea hfr.1 hno
  have hconst : ConstOn R ea := fun ρ ρ' hR => interp_congr_noBVar ea hnb (hAg ρ ρ' hR)
  exact ⟨ea, fun _ => empty, hea, fun _ _ => rfl, hconst.accOn, hconst.accOn,
    fun _ _ _ hw => empty_mem_univ w, InvOn.const M empty, fun _ => hconst.typeReg⟩

private theorem accCase_const (hJ : JudgeSoundW J m) {w : Nat}
    {ctx : PosCtx md} {dep : Nat} {e w' : Expr md}
    (hw : J.whnf env dep e w') (hmf : exprMemberFree ctx.names w' = true)
    (hno : exprNoFvarIn ctx.nP ctx.hi w' = true) :
    AccMotiveField m φ w ctx dep e w' (.const hw hmf hno) := by
  intro _ hdep hfr Δa ea hC _ hea hg R M hAg _ hdom _ _
  obtain ⟨hfrW, _, wa, hwa, _, heqW⟩ := hJ.whnf φ hw hfr hC hea hg
  have hnb : NoBVar (ctx.isHolePos dep) wa :=
    denoteMeta_noBVar_of_noFvarIn m.cval_closed hdep hwa hfrW.1 hno
  have hconst : ConstOn R wa := fun ρ ρ' hR => interp_congr_noBVar wa hnb (hAg ρ ρ' hR)
  have haccEa : AccOn w (ctx.holeQ dep) R (fun _ => empty) ea :=
    AccOn.of_eqOn hdom heqW hconst.accOn
  exact ⟨wa, fun _ => empty, hwa, heqW, hconst.accOn, haccEa,
    fun _ _ _ hw => empty_mem_univ w, InvOn.const M empty, fun _ => hconst.typeReg⟩

private theorem accCase_hole (hJ : JudgeSoundW J m) {w : Nat}
    {ctx : PosCtx md} {dep mm : Nat} {e hty : Expr md} {args : List (Expr md)}
    (hw : J.whnf env dep e (Expr.mkAppN (.fvar (ctx.nP + mm) hty) args))
    (hmm : mm < ctx.totalHoles) (hlen : args.length = ctx.holeAr mm)
    (hargs : ∀ a ∈ args, exprMemberFree ctx.names a = true ∧ exprNoFvarIn ctx.nP ctx.hi a = true) :
    AccMotiveField m φ w ctx dep e (Expr.mkAppN (.fvar (ctx.nP + mm) hty) args)
      (.hole hw hmm hlen hargs) := by
  intro _ hdep hfr Δa ea hC _ hea hg R M hAg hSymm hdom hrich _
  obtain ⟨hfrW, _, wa, hwa, _, heqW⟩ := hJ.whnf φ hw hfr hC hea hg
  obtain ⟨hf, as, hfh, has, rfl⟩ := denoteMeta_mkAppN_inv hwa
  simp only [denoteMeta_fvar, Option.some.injEq] at hfh
  subst hfh
  have hQ : ctx.holeQ dep (dep - 1 - (ctx.nP + mm)) as.length :=
    ⟨mm, hmm, rfl, by rw [← denoteMetaSpine_length' has, hlen]⟩
  have hconstAs : ∀ a ∈ as, ConstOn R a := by
    have go : ∀ {xs : List (Expr md)} {ys : List AnnotTerm},
        DenoteMetaSpine m.acval env φ dep xs ys →
        (∀ x ∈ xs, Expr.WScoped dep x) →
        (∀ x ∈ xs, exprNoFvarIn ctx.nP ctx.hi x = true) →
        ∀ y ∈ ys, ConstOn R y := by
      intro xs ys hsp
      induction hsp with
      | nil => intro _ _ _ hy; exact nomatch hy
      | cons hx hrest ih =>
        intro hws hno y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · have hnb' := denoteMeta_noBVar_of_noFvarIn m.cval_closed hdep hx
            (hws _ (.head _)) (hno _ (.head _))
          exact fun ρ ρ' hR => interp_congr_noBVar _ hnb' (hAg ρ ρ' hR)
        · exact ih (fun x hx' => hws x (.tail _ hx')) (fun x hx' => hno x (.tail _ hx')) y hy
    exact go has (wscoped_mkAppN_args' hfrW.1) fun a ha => (hargs a ha).2
  have haccW : AccOn w (ctx.holeQ dep) R (fun _ => unitSet)
      (AnnotTerm.mkAppN (.bvar (dep - 1 - (ctx.nP + mm))) as) :=
    AccOn.holeApp hQ hconstAs
  have haccEa : AccOn w (ctx.holeQ dep) R (fun _ => unitSet) ea :=
    AccOn.of_eqOn hdom heqW haccW
  exact ⟨_, fun _ => unitSet, hwa, heqW, haccW, haccEa,
    fun _ _ _ hw => unitSet_mem_univ w, InvOn.const M unitSet,
    fun hw => TypeReg.holeApp (hrich hw) hSymm hQ hconstAs⟩

private theorem accCase_pi (hJ : JudgeSoundW J m) {w : Nat}
    {ctx : PosCtx md} {dep : Nat} {e dom body bodyNf : Expr md} {mb : BinderMeta}
    (hw : J.whnf env dep e (.forallE dom body mb))
    (hmfDom : exprMemberFree ctx.names dom = true)
    (hnoDom : exprNoFvarIn ctx.nP ctx.hi dom = true)
    (hbody : PosFieldD J env ctx (dep + 1) (body.instantiate1 (.fvar dep dom)) bodyNf)
    (ih : AccMotiveField m φ w ctx (dep + 1) (body.instantiate1 (.fvar dep dom)) bodyNf hbody) :
    AccMotiveField m φ w ctx dep e (.forallE dom (bodyNf.abstract1 dep) mb)
      (.pi hw hmfDom hnoDom hbody) := by
    intro hcov hdep hfr Δa ea hC hCP hea hg R M hAg hSymm hdom hrich hM
    obtain ⟨hfrP, hsubP, pa, hpa, hgP, heqP⟩ := hJ.whnf φ hw hfr hC hea hg
    obtain ⟨da, ba, hda, hba, rfl⟩ := denoteMeta_forallE_inv hpa
    have hCP0 : CtxOk m φ dep Δa (.forallE dom body mb) := hC.of_subset hsubP
    have hCDom : CtxOk m φ dep Δa dom :=
      hCP0.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
    have hCBody : CtxOk m φ dep Δa body :=
      hCP0.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
    have hwsP : Expr.WScoped dep dom ∧ Expr.WScoped dep body := by
      simpa only [Expr.WScoped] using hfrP.1
    have hfrDom : Rules.Frame dep dom :=
      ⟨hwsP.1, (Bool.and_eq_true _ _ ▸ hfrP.2.1).1,
       fun l hl => hfrP.2.2 l (by simp [Expr.fvarLeaves, hl])⟩
    have hgDom : Rules.Graded V Δa da := fun ρ hρ =>
      ⟨(WellDenoted_pi V ρ _ _ da ba ▸ (hgP ρ hρ).1).1,
       (AnnotValid_pi V ρ _ _ da ba ▸ (hgP ρ hρ).2).1⟩
    have hgBody : Rules.Graded V (da :: Δa) ba := fun ρ hρ => by
      have h0 : ρ 0 ∈ˢ interp V (fun j => ρ (j + 1)) da := by
        have := hρ 0 da rfl; simpa using this
      have htl : Sat V Δa (fun j => ρ (j + 1)) := Sat_tail hρ
      have hcons : cons (ρ 0) (fun j => ρ (j + 1)) = ρ := by funext i; cases i <;> rfl
      have h1 := (WellDenoted_pi V _ _ _ da ba ▸ (hgP _ htl).1).2 (ρ 0) h0
      have h2 := (AnnotValid_pi V _ _ _ da ba ▸ (hgP _ htl).2).2.1 (ρ 0) h0
      rw [hcons] at h1 h2
      exact ⟨h1, h2⟩
    have hfrOpen : Rules.Frame (dep + 1) (body.instantiate1 (.fvar dep dom)) := by
      refine ⟨hwsP.1.instantiate1 0 hwsP.2,
        Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 (Bool.and_eq_true _ _ ▸ hfrP.2.1).2, ?_⟩
      intro l hl
      rcases Expr.fvarLeaves_instantiate1 body 0 hl with hl' | hl'
      · exact hfrP.2.2 l (by simp [Expr.fvarLeaves, hl'])
      · simp only [Expr.fvarLeaves, List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact hfrDom.2.1
        · exact hfrP.2.2 l (by simp [Expr.fvarLeaves, hl'])
    have hCOpen : CtxOk m φ (dep + 1) (da :: Δa) (body.instantiate1 (.fvar dep dom)) :=
      CtxOk.open hCBody hCDom hda hgDom
    have hCPOpen : ctx.sort.isSome = true →
        CtxOkPrefix m φ (dep + 1) (da :: Δa) (body.instantiate1 (.fvar dep dom)) := fun hs => by
      have hCP1 := (hCP hs).of_subset hsubP
      exact CtxOkPrefix.open
        (hCP1.of_subset fun l hl => by simp [Expr.fvarLeaves, hl])
        (hCP1.of_subset fun l hl => by simp [Expr.fvarLeaves, hl])
        hwsP.1 hda hgDom
    have hnbDomHole : NoBVar (ctx.isHolePos dep) da :=
      denoteMeta_noBVar_of_noFvarIn m.cval_closed hdep hda hwsP.1 hnoDom
    have hconstDom : ConstOn R da := fun ρ ρ' hR => interp_congr_noBVar da hnbDomHole (hAg ρ ρ' hR)
    have hAg' : (R.underBoth da).AgreesOff (ctx.isHolePos (dep + 1)) := by
      rw [← PosCtx.shiftP_isHolePos hdep]; exact hAg.underBoth da
    have hdom' : ∀ σ σ', R.underBoth da σ σ' → Sat V (da :: Δa) σ ∧ Sat V (da :: Δa) σ' := by
      rintro _ _ ⟨x, ρ, ρ', rfl, rfl, hR, hx, hx'⟩
      exact ⟨Sat_cons V (hdom ρ ρ' hR).1 hx, Sat_cons V (hdom ρ ρ' hR).2 hx'⟩
    have hrich' : w ≠ 0 → RichOn (ctx.holeQ (dep + 1)) (R.underBoth da) := by
      intro hw0
      rw [← PosCtx.shiftQ_holeQ hdep]
      exact (hrich hw0).underBoth fun ρ _ ρ'' _ hR'' _ x hx _ => by
        rwa [← hconstDom ρ ρ'' hR'']
    have hM' : ∀ i, ¬ Ix.Kernel.Semantics.liftM M i → ctx.isHolePos (dep + 1) i ∨
        (i < dep + 1 - ctx.hi ∧ exprNoFvarIn (dep + 1 - 1 - i) (dep + 1 - 1 - i + 1) bodyNf = true) := by
      intro i hi
      cases i with
      | zero => exact absurd trivial hi
      | succ i =>
        simp only [Ix.Kernel.Semantics.liftM] at hi
        rcases hM i hi with hh | ⟨hlt, hnf⟩
        · left; dsimp only [PosCtx.isHolePos] at hh ⊢; omega
        · right
          simp only [exprNoFvarIn, Bool.and_eq_true] at hnf
          refine ⟨by omega, ?_⟩
          have hnfB := exprNoFvarIn_of_abstract1_lt (lo := dep - 1 - i) (hi := dep - 1 - i + 1)
            (idx := dep) (by omega) bodyNf 0 hnf.2
          simpa only [show dep + 1 - 1 - (i + 1) = dep - 1 - i by omega] using hnfB
    obtain ⟨bnfa, Bb, hbnfa, heqB, haccB, _, hszB, hinvB, hregB⟩ :=
      ih hcov (by omega) hfrOpen hCOpen hCPOpen hba hgBody
        hAg' (hSymm.underBoth da) hdom' hrich' hM'
    -- `nf = .forallE dom (bodyNf.abstract1 dep) mb` reads to `.pi 0 (pwBit φ mb.pw) da bnfa`
    obtain ⟨hfrNf, _, nfaFull, hnfaFull, _, heqFull⟩ :=
      posFieldD_redJ hJ (.pi hw hmfDom hnoDom hbody) hfr hC hea hg
    obtain ⟨da', bnfa', hda', hbnfa', rfl⟩ := denoteMeta_forallE_inv hnfaFull
    have hdaEq : da' = da := Option.some.inj (hda'.symm.trans hda)
    subst da'
    obtain ⟨hfrBodyNf, hsubBodyNf, _, _, _, _⟩ := posFieldD_redJ hJ hbody hfrOpen hCOpen hba hgBody
    have hty_eq : ∀ ty', (dep, ty') ∈ bodyNf.fvarLeaves → ty' = dom := by
      intro ty' hl
      have hl' := hsubBodyNf (dep, ty') hl
      rcases Expr.fvarLeaves_instantiate1 body 0 hl' with h1 | h1
      · have := Expr.fvarLeaves_lt_of_wscoped hwsP.2 (dep, ty') h1; omega
      · simp only [Expr.fvarLeaves, List.mem_cons] at h1
        rcases h1 with h2 | h2
        · exact (Prod.mk.inj h2).2
        · have := Expr.fvarLeaves_lt_of_wscoped hwsP.1 (dep, ty') h2; omega
    have hinstAbs : (bodyNf.abstract1 dep).instantiate1 (.fvar dep dom) = bodyNf :=
      Ix.Kernel.abstract1_instantiate1 bodyNf 0
        (by
          have go : ∀ (x : Expr md), (∀ ty', (dep, ty') ∈ x.fvarLeaves → ty' = dom) →
              Expr.fvarConsistent dep dom x := by
            intro x
            induction x with
            | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial
            | fvar idx ty' _ => intro h hidx; subst hidx; exact h ty' (by simp [Expr.fvarLeaves])
            | app f a ihf iha =>
              intro h; exact ⟨ihf fun t ht => h t (by simp [Expr.fvarLeaves, ht]),
                iha fun t ht => h t (by simp [Expr.fvarLeaves, ht])⟩
            | lam t b _ iht ihb | forallE t b _ iht ihb =>
              intro h; exact ⟨iht fun t ht => h t (by simp [Expr.fvarLeaves, ht]),
                ihb fun t ht => h t (by simp [Expr.fvarLeaves, ht])⟩
            | letE t v b _ iht ihv ihb =>
              intro h; exact ⟨iht fun t ht => h t (by simp [Expr.fvarLeaves, ht]),
                ihv fun t ht => h t (by simp [Expr.fvarLeaves, ht]),
                ihb fun t ht => h t (by simp [Expr.fvarLeaves, ht])⟩
            | proj _ _ x ih => intro h; exact ih fun t ht => h t (by simpa [Expr.fvarLeaves] using ht)
          exact go bodyNf hty_eq) hfrBodyNf.2.1
    rw [hinstAbs] at hbnfa'
    have hbnfaEq : bnfa' = bnfa := Option.some.inj (hbnfa'.symm.trans hbnfa)
    subst bnfa'
    have haccB' : AccOn w (shiftQ (ctx.holeQ dep)) (R.underBoth da) Bb bnfa := by
      rwa [PosCtx.shiftQ_holeQ hdep]
    have hB0 : pwBit φ mb.pw = 0 → ∀ σ σ', R.underBoth da σ σ' →
        interp V σ bnfa ∈ˢ (univZero : V) ∧ interp V σ' bnfa ∈ˢ (univZero : V) := by
      intro hv
      rintro _ _ ⟨x, ρ₁, ρ₂, rfl, rfl, hR₁, hx₁, hx₂⟩
      have hv1 := (hgP ρ₁ (hdom ρ₁ ρ₂ hR₁).1).2
      have hv2 := (hgP ρ₂ (hdom ρ₁ ρ₂ hR₁).2).2
      rw [AnnotValid_pi] at hv1 hv2
      have h1 := hv1.2.2 hv x hx₁
      have h2 := hv2.2.2 hv x hx₂
      rw [heqB (cons x ρ₁) (Sat_cons V (hdom ρ₁ ρ₂ hR₁).1 hx₁)] at h1
      rw [heqB (cons x ρ₂) (Sat_cons V (hdom ρ₁ ρ₂ hR₁).2 hx₂)] at h2
      exact ⟨h1, h2⟩
    have haccPi : AccOn w (ctx.holeQ dep) R (piBound w da Bb) (.pi 0 (pwBit φ mb.pw) da bnfa) := by
      by_cases hv : pwBit φ mb.pw = 0
      · rw [hv]
        by_cases hw0 : w = 0
        · subst hw0
          exact AccOn.pi0 0 hconstDom haccB'
        · have hconstPi : ConstOn R (.pi 0 0 da bnfa) :=
            ConstOn.pi 0 0 hconstDom (hregB hw0 (hB0 hv))
          intro ρ ρ₀ hR x _ hx
          exact ⟨empty, fun _ => (0, [], empty), fun _ h => absurd h (not_mem_empty _),
            fun _ h => absurd h (not_mem_empty _), fun ρ' hR' _ => hconstPi ρ ρ' hR' ▸ hx⟩
      · exact AccOn.pi 0 hv hconstDom haccB'
    have haccEa : AccOn w (ctx.holeQ dep) R (piBound w da Bb) ea :=
      AccOn.of_eqOn hdom heqFull haccPi
    have hnbDomM : NoBVar (fun i => ¬ M i) da := by
      refine noBVar_of_pointwise fun i hi => ?_
      rcases hM i hi with hh | ⟨hlt, hnf⟩
      · exact NoBVar.mono (fun b hb => by subst hb; exact hh) hnbDomHole
      · simp only [exprNoFvarIn, Bool.and_eq_true] at hnf
        have h1 := denoteMeta_noBVar_of_noFvarIn m.cval_closed
          (lo := dep - 1 - i) (hi := dep - 1 - i + 1) (by omega) hda hwsP.1 hnf.1
        exact NoBVar.mono (fun b hb => by subst hb; exact ⟨by omega, by omega⟩) h1
    refine ⟨.pi 0 (pwBit φ mb.pw) da bnfa, piBound w da Bb, hnfaFull, heqFull,
      haccPi, haccEa, SizeOn.pi hconstDom hszB, InvOn.pi hnbDomM hinvB, fun hw0 => ?_⟩
    exact TypeReg.pi 0 (pwBit φ mb.pw) hconstDom (hregB hw0) hB0

private theorem accCase_cont (hJ : JudgeSoundW J m) {w : Nat}
    {ctx ctxBase : PosCtx md} {dep : Nat} {e : Expr md} {C : Key md}
    {cvC : ConstantVal md} {capsC : IndCaps md}
    {us : List Level} {pArgs iArgs : List (Expr md)}
    {bs : Level} {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
    (hbase : ctxBase = ctx ∨ ctxBase = ctx.resetCont)
    (hw : J.whnf env dep e (Expr.mkAppN (.const C us) (pArgs ++ iArgs)))
    (hfC : env.find? C = some (.indInfo cvC capsC))
    (hneQ : C ≠ Ix.Kernel.quotName)
    (hnotMem : ctx.names.contains C = false)
    (hneAll : capsC.all ≠ [])
    (husLen : us.length = cvC.levelParams.length)
    (hpLen : pArgs.length = capsC.nparams)
    (hpArgs : ∀ d ∈ pArgs, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow ctxBase.hi ∧
      exprMemberFree ctx.names d = true)
    (hiArgs : ∀ a ∈ iArgs, exprMemberFree ctx.names a = true ∧ exprNoFvarIn ctx.nP ctx.hi a = true)
    (hsort : ctx.sort = some bs)
    (hnd : grpNames.Nodup)
    (hgrpEq : ∀ x, x ∈ grpNames ↔ x ∈ capsC.all)
    (hcIdxsLen : cIdxs.length = grpNames.length)
    (hinstLen : instTys.length = grpNames.length)
    (hiAr : ∃ cC, cC < grpNames.length ∧ grpNames.getD cC default = C ∧ iArgs.length = cIdxs.getD cC 0)
    (hinfFrame : ∃ tyF, J.infer env ctxBase.hi (Expr.mkAppN (.const (grpNames.getD 0 default) us) pArgs) tyF)
    (hmem : ∀ c, c < grpNames.length →
      PosContMem J env ctx ctxBase cvC.levelParams capsC.nparams us pArgs bs grpNames cIdxs instTys c)
    (ih : ∀ c (hc : c < grpNames.length),
      AccMotiveMem m φ w ctx ctxBase cvC.levelParams capsC.nparams us pArgs bs grpNames cIdxs instTys c (hmem c hc)) :
    AccMotiveField m φ w ctx dep e (Expr.mkAppN (.const C us) (pArgs ++ iArgs))
      (.cont hbase hw hfC hneQ hnotMem hneAll husLen hpLen hpArgs hiArgs hsort hnd hgrpEq
        hcIdxsLen hinstLen hiAr hinfFrame hmem) := by
    intro hcov hdep hfr Δa ea hC hCP hea hg R M hAg hSymm hdom hrich hM
    -- Step 1: reduce `e` to `Expr.mkAppN (.const C us) (pArgs ++ iArgs)` and unpack `hcov`
    obtain ⟨hfrW, hsubW, nfa, hnfa, hgW, heqW⟩ := hJ.whnf φ hw hfr hC hea hg
    obtain ⟨hdA, argsA, hhdA, hargsSp, rfl⟩ := denoteMeta_mkAppN_inv hnfa
    obtain ⟨pAs, iAs, rfl, hpSp, hiSp⟩ := denoteMetaSpine_append_inv hargsSp
    have hCden : hdA = m.acval C (Level.substFn φ cvC.levelParams us) := by
      simp only [denoteMeta, hfC, ConstantInfo.toConstantVal, husLen, ↓reduceIte, Option.some.injEq] at hhdA
      exact hhdA.symm
    subst hCden
    let ψC : LevelParam → Nat := Level.substFn φ cvC.levelParams us
    obtain ⟨hwb, hreads, lfpBlocks, ex, hex, hlfpOk, hlfpCov⟩ := hcov bs hsort
    have hnotEx : C ∉ ex := fun h0 => by
      have h1 : C ∈ ctx.names := hex C h0
      have h2 : ctx.names.contains C = true := by simp [h1]
      rw [hnotMem] at h2; exact nomatch h2
    obtain ⟨D, hDin, mmC, hmmC, hmemC⟩ := hlfpCov.cover C cvC capsC hfC hnotEx hneQ
    obtain ⟨hClause, hStored, hReads, hCtorReads⟩ := hlfpOk D hDin
    have hDnd : D.names.Nodup := hlfpCov.nodup D hDin
    have hDlen : D.names.length = D.k := hlfpCov.len D hDin
    have hDown : LfpOwn env D := hlfpCov.own D hDin
    have hDwid : D.N = D.k := hlfpCov.wid D hDin
    have hCapsAll : capsC.all = D.names := hlfpCov.all D hDin mmC hmmC cvC capsC (hmemC.symm ▸ hfC)
    have hGrpIffD : ∀ x, x ∈ grpNames ↔ x ∈ D.names := fun x => (hgrpEq x).trans (hCapsAll ▸ Iff.rfl)
    have hGrpLen : grpNames.length = D.k :=
      (nodup_length_eq_of_iff hnd hDnd hGrpIffD).trans hDlen
    -- Bijection between `c < grpNames.length` and `cD < D.k`
    let idxInD : Nat → Nat := fun c => (D.names.findIdx? (· == grpNames.getD c default)).getD 0
    let idxInGrp : Nat → Nat := fun cD => (grpNames.findIdx? (· == D.member cD)).getD 0
    have hIdxInD : ∀ c, c < grpNames.length → idxInD c < D.k ∧ D.member (idxInD c) = grpNames.getD c default := by
      intro c hc
      have hmemG : grpNames.getD c default ∈ D.names := by
        refine (hGrpIffD _).mp ?_
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
        exact List.getElem_mem hc
      obtain ⟨j, hjFind, hjLt, hjEq⟩ := findIdx?_eq_some_of_mem hmemG
      refine ⟨hDlen ▸ (by simp only [idxInD, hjFind, Option.getD_some]; exact hjLt), ?_⟩
      unfold idxInD LfpDatum.member
      rw [hjFind, Option.getD_some, List.getD_eq_getElem?_getD, hjEq, Option.getD_some]
    have hIdxInGrp : ∀ cD, cD < D.k → idxInGrp cD < grpNames.length ∧
        grpNames.getD (idxInGrp cD) default = D.member cD := by
      intro cD hcD
      have hmemD : D.member cD ∈ grpNames := by
        refine (hGrpIffD _).mpr ?_
        simp only [LfpDatum.member, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (hDlen.symm ▸ hcD), Option.getD_some]
        exact List.getElem_mem (hDlen.symm ▸ hcD)
      obtain ⟨g, hgFind, hgLt, hgEq⟩ := findIdx?_eq_some_of_mem hmemD
      refine ⟨by simp only [idxInGrp, hgFind, Option.getD_some]; exact hgLt, ?_⟩
      unfold idxInGrp
      rw [hgFind, Option.getD_some, List.getD_eq_getElem?_getD, hgEq, Option.getD_some]
    have hIdxInvL : ∀ c, c < grpNames.length → idxInGrp (idxInD c) = c := by
      intro c hc
      obtain ⟨hcD, hEq⟩ := hIdxInD c hc
      have hfind := findIdx?_nodup_getElem hnd (List.getElem?_eq_getElem hc)
      have hEq' : D.member (idxInD c) = grpNames[c] := by
        rw [hEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
      simp only [idxInGrp, hEq', hfind, Option.getD_some]
    have hIdxInvR : ∀ cD, cD < D.k → idxInD (idxInGrp cD) = cD := by
      intro cD hcD
      obtain ⟨hc, hEq⟩ := hIdxInGrp cD hcD
      have hcD' : cD < D.names.length := hDlen.symm ▸ hcD
      have hfind := findIdx?_nodup_getElem hDnd (List.getElem?_eq_getElem hcD')
      have hEq' : grpNames.getD (idxInGrp cD) default = D.names[cD] := by
        rw [hEq]; simp [LfpDatum.member, hcD']
      simp only [idxInD, hEq', hfind, Option.getD_some]
    -- Step 2: lower `pArgs` from `dep` down to `ctxBase.hi`, build `R₀` and `ΔBase`
    have hBaseLe : ctxBase.hi ≤ dep := by
      rcases hbase with rfl | rfl
      · exact hdep
      · simp only [PosCtx.resetCont, PosCtx.hi, PosCtx.totalHoles, PosCtx.k, List.length_nil,
          Nat.add_zero]
        dsimp only [PosCtx.hi, PosCtx.totalHoles, PosCtx.k] at hdep
        omega
    let kBase : Nat := dep - ctxBase.hi
    let ΔBase : List AnnotTerm := Δa.drop kBase
    have hCPW : CtxOkPrefix m φ dep Δa (Expr.mkAppN (.const C us) (pArgs ++ iArgs)) :=
      (hCP (by simp [hsort])).of_subset hsubW
    have hpFrDep : ∀ a ∈ pArgs, Rules.Frame dep a := fun a ha =>
      ⟨wscoped_mkAppN_args' hfrW.1 a (List.mem_append_left iArgs ha), (hpArgs a ha).1,
       fun l hl => hfrW.2.2 l (by
         have go : ∀ {f : Expr md} {xs : List (Expr md)}, ∀ x ∈ xs,
             ∀ l' ∈ x.fvarLeaves, l' ∈ (Expr.mkAppN f xs).fvarLeaves := by
           intro f xs
           induction xs generalizing f with
           | nil => intro _ hx; exact nomatch hx
           | cons y ys ih =>
             intro x hx l' hl'
             dsimp only [Expr.mkAppN]
             rcases List.mem_cons.mp hx with rfl | hx
             · have go2 : ∀ {g : Expr md} {zs : List (Expr md)},
                   ∀ l'' ∈ g.fvarLeaves, l'' ∈ (Expr.mkAppN g zs).fvarLeaves := by
                 intro g zs
                 induction zs generalizing g with
                 | nil => intro _ h0; exact h0
                 | cons z zs ih2 =>
                   intro l'' h0; exact ih2 l'' (by simp [Expr.fvarLeaves, h0])
               exact go2 l' (by simp [Expr.fvarLeaves, hl'])
             · exact ih x hx l' hl'
         exact go a (List.mem_append_left iArgs ha) l hl)⟩
    have hpWsBase : ∀ a ∈ pArgs, Expr.WScoped ctxBase.hi a := by
      have go : ∀ {e : Expr md}, Expr.WScoped dep e → e.fvarsBelow ctxBase.hi →
          Expr.WScoped ctxBase.hi e := by
        intro e
        induction e with
        | bvar _ | sort _ | const _ _ | lit _ =>
          intro _ _; simp only [Expr.WScoped]
        | fvar _ _ =>
          intro hw hb; simp only [Expr.WScoped] at hw ⊢; exact ⟨hb, hw.2⟩
        | app _ _ ihf iha =>
          intro hw hb; simp only [Expr.WScoped] at hw ⊢
          exact ⟨ihf hw.1 hb.1, iha hw.2 hb.2⟩
        | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
          intro hw hb; simp only [Expr.WScoped] at hw ⊢
          exact ⟨iht hw.1 hb.1, ihb hw.2 hb.2⟩
        | letE _ _ _ _ iht ihv ihb =>
          intro hw hb; simp only [Expr.WScoped] at hw ⊢
          exact ⟨iht hw.1 hb.1, ihv hw.2.1 hb.2.1, ihb hw.2.2 hb.2.2⟩
        | proj _ _ _ ih =>
          intro hw hb; simp only [Expr.WScoped] at hw ⊢; exact ih hw hb
      exact fun a ha => go (hpFrDep a ha).1 (hpArgs a ha).2.1
    have hpBaseExists : ∃ pAsBase : List AnnotTerm,
        DenoteMetaSpine m.acval env φ ctxBase.hi pArgs pAsBase ∧
        pAs = pAsBase.map (AnnotTerm.liftN kBase · 0) := by
      have go : ∀ {xs : List (Expr md)} {ys : List AnnotTerm},
          DenoteMetaSpine m.acval env φ dep xs ys →
          (∀ x ∈ xs, Expr.WScoped ctxBase.hi x) →
          ∃ ys₀, DenoteMetaSpine m.acval env φ ctxBase.hi xs ys₀ ∧
            ys = ys₀.map (AnnotTerm.liftN kBase · 0) := by
        intro xs ys hsp
        induction hsp with
        | nil => intro _; exact ⟨[], .nil, rfl⟩
        | cons hx hrest ih =>
          intro hws
          obtain ⟨y₀, hy₀, rfl⟩ := denoteMeta_drop_wscoped m hBaseLe (hws _ (.head _)) hx
          obtain ⟨ys₀, hys₀, rfl⟩ := ih fun x hx' => hws x (.tail _ hx')
          exact ⟨y₀ :: ys₀, .cons hy₀ hys₀, rfl⟩
      exact go hpSp hpWsBase
    obtain ⟨pAsBase, hpSpBase, hpAsEq⟩ := hpBaseExists
    have hpFrBase : ∀ a ∈ pArgs, Rules.Frame ctxBase.hi a := fun a ha =>
      ⟨hpWsBase a ha, (hpArgs a ha).1, (hpFrDep a ha).2.2⟩
    have hpCPBase : ∀ a ∈ pArgs, CtxOkPrefix m φ ctxBase.hi ΔBase a := fun a ha => by
      have hSub : Rules.LeavesSub a (Expr.mkAppN (.const C us) (pArgs ++ iArgs)) := by
        intro l hl
        have go : ∀ {f : Expr md} {xs : List (Expr md)}, ∀ x ∈ xs,
            ∀ l' ∈ x.fvarLeaves, l' ∈ (Expr.mkAppN f xs).fvarLeaves := by
          intro f xs
          induction xs generalizing f with
          | nil => intro _ hx; exact nomatch hx
          | cons y ys ih =>
            intro x hx l' hl'
            dsimp only [Expr.mkAppN]
            rcases List.mem_cons.mp hx with rfl | hx
            · have go2 : ∀ {g : Expr md} {zs : List (Expr md)},
                  ∀ l'' ∈ g.fvarLeaves, l'' ∈ (Expr.mkAppN g zs).fvarLeaves := by
                intro g zs
                induction zs generalizing g with
                | nil => intro _ h0; exact h0
                | cons z zs ih2 =>
                  intro l'' h0; exact ih2 l'' (by simp [Expr.fvarLeaves, h0])
              exact go2 l' (by simp [Expr.fvarLeaves, hl'])
            · exact ih x hx l' hl'
        exact go a (List.mem_append_left iArgs ha) l hl
      exact (hCPW.of_subset hSub).drop hBaseLe (hpWsBase a ha)
    have hpCBase : ∀ a ∈ pArgs, CtxOk m φ ctxBase.hi ΔBase a :=
      fun a ha => (hpCPBase a ha).toCtxOk
    have hΔBaseLen : ΔBase.length = ctxBase.hi := by
      simp only [ΔBase, kBase, List.length_drop, hC.1]
      omega
    -- Semantic `pAs` at `ρ` equals `pAsBase` at `shiftFrame kBase ρ`!
    have hpMapEq : ∀ ρ : Nat → V,
        pAs.map (interp V ρ) = pAsBase.map (interp V (shiftFrame kBase ρ)) := by
      intro ρ
      rw [hpAsEq, List.map_map]
      refine List.map_congr_left fun a _ => ?_
      simp only [Function.comp_apply, interp_liftN]
      have hsh : shiftE kBase 0 ρ = shiftFrame kBase ρ := by funext j; simp [shiftE, shiftFrame]
      rw [hsh]
    -- `D.w ψC = w` and `cIdxs.getD c 0 = (D.ids (idxInD c) ψC).length`
    have hMemFacts : ∀ c, c < grpNames.length →
        D.w ψC = w ∧ cIdxs.getD c 0 = (D.ids (idxInD c) ψC).length ∧
        Rules.Frame ctxBase.hi (instTys.getD c default) ∧
        CtxOkPrefix m φ ctxBase.hi ΔBase (instTys.getD c default) ∧
        ∃ instTyA abI,
          denoteMeta m.acval env φ ctxBase.hi (instTys.getD c default) = some instTyA ∧
          abI.map (·.2.2) = D.ids (idxInD c) ψC ∧
          instTyA = Ix.Kernel.Model.AnnotTerm.instSeq pAsBase (pAsBase.length - 1)
            (mkPisAV abI (.sort (D.w ψC))) ∧
          (∀ σ₁ σ₂, AgreeOff (ctxBase.isHolePos ctxBase.hi) σ₁ σ₂ →
            Ix.Kernel.Semantics.teleOfFields
              (consList (pAsBase.map (interp V σ₁)) σ₁) (D.ids (idxInD c) ψC) =
            Ix.Kernel.Semantics.teleOfFields
              (consList (pAsBase.map (interp V σ₂)) σ₂) (D.ids (idxInD c) ψC)) ∧
          (∀ σ : Nat → V, (∀ a ∈ pAsBase, WellDenotedV V σ a) →
            Sat V (D.params ψC).reverse (consList (pAsBase.map (interp V σ)) σ) →
            WellDenotedV V σ instTyA ∧
            ∀ Y, InTupleSpace (D.w ψC) D.N (D.idx ψC (consList (pAsBase.map (interp V σ)) σ)) Y →
              D.holeVal ψC (consList (pAsBase.map (interp V σ)) σ) Y (idxInD c) ∈ˢ interp V σ instTyA) := by
      intro c hc
      match hmem c hc with
      | .mk (sM := sM) (cvCm := cvCm) (capsCm := capsCm) (ibs := ibs) (ctors := ctors)
          hfm hlps hinst hstrip hsM hibs _ _ =>
        obtain ⟨hcD, hEqD⟩ := hIdxInD c hc
        have hfm' : env.find? (D.member (idxInD c)) = some (.indInfo cvCm capsCm) := by
          rwa [hEqD]
        have hpLenM : pArgs.length = capsCm.nparams := by
          have h1 := (hDown.capsCtors mmC hmmC cvC capsC (hmemC.symm ▸ hfC)).2.2 ψC
          have h2 := (hDown.capsCtors (idxInD c) hcD cvCm capsCm hfm').2.2 ψC
          omega
        obtain ⟨_, hfsEval⟩ := hDown.formerSort (idxInD c) hcD cvCm capsCm hfm'
          cvC.levelParams us pArgs (instTys.getD c default) (cIdxs.getD c 0) ibs sM
          hlps.symm husLen hpLenM hinst hstrip
        have hDw : D.w ψC = w := by
          have h1 := (hfsEval φ).1
          rw [hsM φ, hwb] at h1
          exact h1.symm
        have hcIdxEq : cIdxs.getD c 0 = (D.ids (idxInD c) ψC).length := (hfsEval φ).2
        have hTypeWd : ∀ ta, denoteMeta m.acval env ψC 0 cvCm.type = some ta →
            ∀ ρ : Nat → V, WellDenotedV V ρ ta :=
          fun ta hta => (hreads _ (Ix.Kernel.Semantics.Env.find?_mem hfm') ψC).2 ta hta |>.1
        obtain ⟨hfrI, _, instTyA, abI, hdenI, hdropI, hinstAEq, hmemI⟩ :=
          denoteMeta_uInstPisWith_former hfm' hcD hlps husLen hpLenM hinst hstrip
            hDown hReads hClause hTypeWd hΔBaseLen hpFrBase hpCBase hpSpBase
        have hCPI : CtxOkPrefix m φ ctxBase.hi ΔBase (instTys.getD c default) := by
          have hwfM := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfm')
          have hnfInst : (cvCm.type.instantiateLevelParams cvC.levelParams us).fvarLeaves = [] :=
            fvarLeaves_instantiateLevelParams_eq_nil hwfM.1
          refine ⟨hΔBaseLen, fun l hl => ?_⟩
          rcases uInstPisWith_fvarLeaves pArgs hinst l hl with h0 | ⟨a, ha, hlA⟩
          · rw [hnfInst] at h0; exact nomatch h0
          · exact (hpCPBase a ha).2 l hlA
        refine ⟨hDw, hcIdxEq, hfrI, hCPI, instTyA, abI, hdenI, hdropI, hinstAEq, ?_, hmemI⟩
        intro σ₁ σ₂ hag
        have hnfI : exprNoFvarIn ctx.nP ctxBase.hi (instTys.getD c default) = true :=
          exprNoFvarIn_of_stripPis_sort hstrip hibs
        have hnbI : NoBVar (ctxBase.isHolePos ctxBase.hi) instTyA := by
          have hbn : ctxBase.nP = ctx.nP := by rcases hbase with rfl | rfl <;> rfl
          have h1 := denoteMeta_noBVar_of_noFvarIn m.cval_closed (Nat.le_refl ctxBase.hi)
            hdenI hfrI.1 hnfI
          show NoBVar (fun i => ctxBase.hi - ctxBase.hi ≤ i ∧ i < ctxBase.hi - ctxBase.nP) instTyA
          rwa [hbn]
        rw [hinstAEq] at hnbI
        rw [← hdropI]
        exact teleOfFields_eq_of_instSeq_noBVar (wC := D.w ψC) (vs := [])
          (by simpa using hnbI) (by simpa [consList] using hag)
    have h0Grp : 0 < grpNames.length := by
      cases hgn : grpNames with
      | nil =>
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil capsC.all hneAll
        have := (hgrpEq x).mpr hx; rw [hgn] at this; exact nomatch this
      | cons _ _ => simp
    have hDw : D.w ψC = w := (hMemFacts 0 h0Grp).1
    -- Step 2b: use `hinfFrame` at `ctxBase.hi` to get `WellDenotedV` + `Sat V (D.params ψC).reverse` on ALL `Sat V ΔBase`!
    have hBaseSat : ∀ σ : Nat → V, Sat V ΔBase σ →
        (∀ a ∈ pAsBase, WellDenotedV V σ a) ∧
        Sat V (D.params ψC).reverse (consList (pAsBase.map (interp V σ)) σ) := by
      obtain ⟨tyF, hinfF⟩ := hinfFrame
      obtain ⟨hcD0, hEqD0⟩ := hIdxInD 0 h0Grp
      obtain ⟨cv0, caps0, hf0, hR0⟩ := hReads (idxInD 0) hcD0
      have hf0' : env.find? (grpNames.getD 0 default) = some (.indInfo cv0 caps0) := by
        rwa [← hEqD0]
      have hlps0 : cv0.levelParams = cvC.levelParams := by
        match hmem 0 h0Grp with
        | .mk (cvCm := cvM) (capsCm := capsM) hfm hlps _ _ _ _ _ _ =>
          rw [hf0'] at hfm
          injection hfm with hfm; injection hfm with h1 _; subst h1; exact hlps
      have hdenHead0 : denoteMeta m.acval env φ ctxBase.hi (.const (grpNames.getD 0 default) us) =
          some (m.acval (grpNames.getD 0 default) ψC) := by
        simp only [denoteMeta, hf0', ConstantInfo.toConstantVal, hlps0, husLen, ↓reduceIte]
        rfl
      have hdenF : denoteMeta m.acval env φ ctxBase.hi
          (Expr.mkAppN (.const (grpNames.getD 0 default) us) pArgs) =
          some (AnnotTerm.mkAppN (m.acval (grpNames.getD 0 default) ψC) pAsBase) := by
        have go : ∀ {f : Expr md} {fa : AnnotTerm} {xs : List (Expr md)} {ys : List AnnotTerm},
            denoteMeta m.acval env φ ctxBase.hi f = some fa →
            DenoteMetaSpine m.acval env φ ctxBase.hi xs ys →
            denoteMeta m.acval env φ ctxBase.hi (Expr.mkAppN f xs) = some (AnnotTerm.mkAppN fa ys) := by
          intro f fa xs ys hf hsp
          induction hsp generalizing f fa with
          | nil => exact hf
          | cons hx _ ih => exact ih (by rw [denoteMeta_app, hf, hx]; rfl)
        exact go hdenHead0 hpSpBase
      have hfrF : Rules.Frame ctxBase.hi (Expr.mkAppN (.const (grpNames.getD 0 default) us) pArgs) := by
        have go : ∀ {f : Expr md} {xs : List (Expr md)},
            Rules.Frame ctxBase.hi f → (∀ x ∈ xs, Rules.Frame ctxBase.hi x) →
            Rules.Frame ctxBase.hi (Expr.mkAppN f xs) := by
          intro f xs hf hxs
          induction xs generalizing f with
          | nil => exact hf
          | cons x xs ih =>
            refine ih ⟨by simp [Expr.WScoped, hf.1, (hxs x (.head _)).1],
              by simp [Expr.looseBVarsBounded, hf.2.1, (hxs x (.head _)).2.1],
              fun l hl => by
                simp only [Expr.fvarLeaves, List.mem_append] at hl
                rcases hl with hl | hl
                · exact hf.2.2 l hl
                · exact (hxs x (.head _)).2.2 l hl⟩ fun y hy => hxs y (.tail _ hy)
        exact go ⟨by simp [Expr.WScoped], rfl, fun _ h => by simp [Expr.fvarLeaves] at h⟩ hpFrBase
      have hCF : CtxOk m φ ctxBase.hi ΔBase (Expr.mkAppN (.const (grpNames.getD 0 default) us) pArgs) := by
        have go : ∀ {f : Expr md} {xs : List (Expr md)},
            CtxOk m φ ctxBase.hi ΔBase f → (∀ x ∈ xs, CtxOk m φ ctxBase.hi ΔBase x) →
            CtxOk m φ ctxBase.hi ΔBase (Expr.mkAppN f xs) := by
          intro f xs hf hxs
          induction xs generalizing f with
          | nil => exact hf
          | cons x xs ih =>
            exact ih (CtxOk.app hf (hxs x (.head _))) fun y hy => hxs y (.tail _ hy)
        exact go (CtxOk.of_fvarLeaves_nil hΔBaseLen (by simp [Expr.fvarLeaves])) hpCBase
      obtain ⟨taF, htaF⟩ := hJ.reads φ hinfF hfrF.1 hfrF.2.1 hfrF.2.2 hCF hdenF
      have hWdF := (hJ.infer φ hinfF hfrF.1 hfrF.2.1 hfrF.2.2 hCF hdenF htaF).1
      obtain ⟨ta0, ab0, hta0, hta0Eq, hab0Map, hab0Pos, _⟩ := hR0 ψC
      have hpLenPar0 : pAsBase.length = (D.pars (idxInD 0) ψC).length := by
        rw [← denoteMetaSpine_length_eq hpSpBase, hpLen, hClause.parsLen (idxInD 0) hcD0 ψC,
          (hDown.capsCtors mmC hmmC cvC capsC (hmemC.symm ▸ hfC)).2.2 ψC]
      have hab0Split : mkPisAV ab0 (.sort (D.w ψC)) =
          mkPisAV (ab0.take pAsBase.length) (mkPisAV (ab0.drop pAsBase.length) (.sort (D.w ψC))) := by
        have go : ∀ (xs ys : List (Nat × Nat × AnnotTerm)) (r : AnnotTerm),
            mkPisAV (xs ++ ys) r = mkPisAV xs (mkPisAV ys r) := by
          intro xs ys r; induction xs with | nil => rfl | cons d xs ih => simp [mkPisAV, ih]
        rw [← go, List.take_append_drop]
      have hlenTake : pAsBase.length = (ab0.take pAsBase.length).length := by
        have h1 := congrArg List.length hab0Map
        simp only [List.length_map, List.length_append] at h1
        rw [List.length_take]; omega
      have hmapTake : (ab0.take pAsBase.length).map (·.2.2) = D.pars (idxInD 0) ψC := by
        rw [List.map_take, hab0Map, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
      intro σ hσ
      have hWdσ := hWdF σ hσ
      have hacMem0 : interp V σ (m.acval (grpNames.getD 0 default) ψC) ∈ˢ
          interp V σ (mkPisAV (ab0.take pAsBase.length) (mkPisAV (ab0.drop pAsBase.length) (.sort (D.w ψC)))) := by
        have hnm0 : (ConstantInfo.indInfo cv0 caps0).name = grpNames.getD 0 default := by
          unfold Env.find? at hf0'
          have h1 := List.find?_some hf0'
          exact eq_of_beq h1
        rw [← hab0Split, ← hta0Eq σ, ← hnm0]
        exact (hreads _ (Ix.Kernel.Semantics.Env.find?_mem hf0') ψC).2 ta0 hta0 |>.2 σ
      have hFitPars0 : SpineFit σ (D.pars (idxInD 0) ψC) (pAsBase.map (interp V σ)) := by
        rw [← hmapTake]
        exact spineFit_of_wellDenoted_mkAppN_pi hlenTake
          (fun d hd => hab0Pos d (List.mem_of_mem_take hd)) hWdσ.1 hacMem0
      exact ⟨(wellDenotedV_mkAppN_inv hWdσ).2,
        hClause.parsSatInv (idxInD 0) hcD0 ψC _ (sat_reverse_of_spineFit hFitPars0)⟩
    -- Step 3: show `Sat V (D.params ψC).reverse (ρp σ)` and `interp V ρ nfa = app (D.carrier ...) t`
    have hSatAndLeaf : ∀ ρ : Nat → V, Sat V Δa ρ →
        let σ := shiftFrame kBase ρ
        let ρp := consList (pAsBase.map (interp V σ)) σ
        (∀ a ∈ pAsBase, WellDenotedV V σ a) ∧
        Sat V (D.params ψC).reverse ρp ∧
        SpineFit ρp (D.ids mmC ψC) (iAs.map (interp V ρ)) ∧
        tupW (D.u mmC ψC) (iAs.map (interp V ρ)) ∈ˢ D.idx ψC ρp mmC ∧
        interp V ρ (AnnotTerm.mkAppN (m.acval C ψC) (pAs ++ iAs)) =
          app (D.carrier ψC ρp mmC) (tupW (D.u mmC ψC) (iAs.map (interp V ρ))) := by
      intro ρ hρ
      have hWdAll := hgW ρ hρ
      have hWdV : WellDenotedV V ρ (AnnotTerm.mkAppN (m.acval C ψC) (pAs ++ iAs)) := ⟨hWdAll.1, hWdAll.2⟩
      obtain ⟨_, hargsWd⟩ := wellDenotedV_mkAppN_inv hWdV
      have hpWdBase : ∀ a ∈ pAsBase, WellDenotedV V (shiftFrame kBase ρ) a := by
        intro a ha
        have ha' : a.liftN kBase 0 ∈ pAs ++ iAs :=
          List.mem_append_left iAs (hpAsEq ▸ List.mem_map_of_mem ha)
        have h1 := hargsWd _ ha'
        have hsh : shiftE kBase 0 ρ = shiftFrame kBase ρ := by funext j; simp [shiftE, shiftFrame]
        exact ⟨by have h' := h1.1; rw [WellDenoted_liftN, hsh] at h'; exact h',
               by have h' := h1.2; rw [AnnotValid_liftN, hsh] at h'; exact h'⟩
      obtain ⟨cC, hcC, hgcC, hiEqC⟩ := hiAr
      obtain ⟨hcDC, hEqDC⟩ := hIdxInD cC hcC
      have heqMC : idxInD cC = mmC := by
        have h1 : D.names[idxInD cC]'(hDlen.symm ▸ hcDC) = D.names[mmC]'(hDlen.symm ▸ hmmC) := by
          have hL : D.member (idxInD cC) = D.member mmC := hEqDC.trans (hgcC.trans hmemC.symm)
          simpa [LfpDatum.member, hDlen.symm ▸ hcDC, hDlen.symm ▸ hmmC] using hL
        exact nodup_getElem_inj hDnd _ _ h1
      have hStripC : ∃ bs₀ s₀, cvC.type.stripPis (capsC.nparams + cIdxs.getD cC 0) = some (bs₀, .sort s₀) := by
        match hmem cC hcC with
        | .mk (sM := sM) (cvCm := cvCm) (capsCm := capsCm) (ibs := ibs) hfm hlps hinst hstrip _ _ _ _ =>
          rw [hgcC, hfC] at hfm
          injection hfm with hfm; injection hfm with h1 h2; subst h1; subst h2
          exact (hDown.formerSort mmC hmmC cvC capsC (hmemC.symm ▸ hfC)
            cvC.levelParams us pArgs (instTys.getD cC default) (cIdxs.getD cC 0) ibs sM
            rfl husLen hpLen hinst hstrip).1
      obtain ⟨bs₀, s₀, hsp0⟩ := hStripC
      obtain ⟨cvR, capsR, hfR, hRψ⟩ := hReads mmC hmmC
      rw [hmemC, hfC] at hfR
      injection hfR with hfR; injection hfR with hcvEq hcapsEq; subst hcvEq; subst hcapsEq
      obtain ⟨ta, ab, hta0, htaEq, habMap, habPos, habSyn⟩ := hRψ ψC
      have htaMk : ta = mkPisAV ab (.sort (D.w ψC)) := habSyn _ bs₀ s₀ hsp0
      subst htaMk
      have hwfC := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfC)
      have hClosedPi : Term.Closed (mkPisAV ab (.sort (D.w ψC))).erase :=
        denote_closed m.cval_closed hwfC.1 hwfC.2.2.2.1 (denoteMeta_erase m.acval_erase 0 _ hta0)
      have hbvAb : ∀ i F, (ab.map (·.2.2))[i]? = some F → Term.bvarsBelow (0 + i) F.erase :=
        bvarsBelow_of_mkPisAV_aux hClosedPi
      have hacMem : interp V ρ (m.acval C ψC) ∈ˢ interp V ρ (mkPisAV ab (.sort (D.w ψC))) := by
        have hnmC : (ConstantInfo.indInfo cvC capsC).name = C := by
          unfold Env.find? at hfC
          have h1 := List.find?_some hfC
          exact eq_of_beq h1
        rw [← htaEq ρ, ← hnmC]
        exact (hreads _ (Ix.Kernel.Semantics.Env.find?_mem hfC) ψC).2 _ hta0 |>.2 ρ
      have hiLen : iArgs.length = (D.ids mmC ψC).length := by
        rw [hiEqC, (hMemFacts cC hcC).2.1, heqMC]
      have hpLenPar : (pAs.map (interp V ρ)).length = (D.pars mmC ψC).length := by
        rw [List.length_map, ← denoteMetaSpine_length_eq hpSp, hpLen, hClause.parsLen mmC hmmC ψC,
          (hDown.capsCtors mmC hmmC cvC capsC (hmemC.symm ▸ hfC)).2.2 ψC]
      have hlenApp : (pAs ++ iAs).length = ab.length := by
        have h1 := congrArg List.length habMap
        simp only [List.length_map, List.length_append] at h1
        have h2 : pAs.length = (D.pars mmC ψC).length := by simpa using hpLenPar
        have h3 : iAs.length = (D.ids mmC ψC).length := by
          rw [← denoteMetaSpine_length_eq hiSp, hiLen]
        simp only [List.length_append]; omega
      have hFitBothRho : SpineFit ρ (ab.map (·.2.2)) ((pAs ++ iAs).map (interp V ρ)) :=
        spineFit_of_wellDenoted_mkAppN_pi hlenApp habPos hWdV.1 hacMem
      let σ := shiftFrame kBase ρ
      have hFitBothSig : SpineFit σ (ab.map (·.2.2)) ((pAsBase.map (interp V σ)) ++ iAs.map (interp V ρ)) := by
        rw [← hpMapEq ρ, ← List.map_append]
        exact (spineFit_congr_of_bvarsBelow hbvAb (fun _ h => nomatch h)).mp hFitBothRho
      rw [habMap] at hFitBothSig
      have hpLenBase : (pAsBase.map (interp V σ)).length = (D.pars mmC ψC).length := by
        rw [← hpMapEq ρ]; exact hpLenPar
      obtain ⟨hFitPars, hFitIds⟩ := spineFit_append_inv hpLenBase hFitBothSig
      have hSatPars : Sat V (D.pars mmC ψC).reverse (consList (pAsBase.map (interp V σ)) σ) :=
        sat_reverse_of_spineFit hFitPars
      have hSatParams : Sat V (D.params ψC).reverse (consList (pAsBase.map (interp V σ)) σ) :=
        hClause.parsSatInv mmC hmmC ψC _ hSatPars
      have hFitParams : SpineFit σ (D.params ψC) (pAsBase.map (interp V σ)) :=
        spineFit_of_sat_reverse (by rw [hpLenBase, hClause.parsLen mmC hmmC ψC]) hSatParams
      refine ⟨hpWdBase, hSatParams, hFitIds, tupW_mem hFitIds, ?_⟩
      rw [interp_mkAppN_foldl, List.map_append, hpMapEq ρ,
        interp_eq_of_closed (m.cval_closed C ψC) ρ σ, ← hmemC]
      exact hClause.leaf mmC hmmC ψC σ (pAsBase.map (interp V σ)) (iAs.map (interp V ρ))
        hFitParams hFitIds
    -- Step 4: build `R₀ := refDomRel (projRel kBase R)` on `ctxBase.hi` and `M₀`
    let R₀ : FrameRel V := refDomRel (projRel kBase R)
    let M₀ : Nat → Prop := fun j => ctxBase.totalHoles ≤ j
    have hR₀Symm : R₀.Symm := refDomRel_symm (projRel_symm hSymm)
    have hR₀Ag : R₀.AgreesOff (ctxBase.isHolePos ctxBase.hi) :=
      refDomRel_agreesOff (projRel_agreesOff hbase hdep rfl hAg)
    have hR₀Rich : D.w ψC ≠ 0 → RichOn (ctxBase.holeQ ctxBase.hi) R₀ := fun hw' =>
      refDomRel_richOn (projRel_richOn hbase hdep rfl (hrich (hDw ▸ hw')))
    have hR₀Refl : ∀ σ σ', R₀ σ σ' → R₀ σ σ := by
      rintro σ σ' (hR | ⟨rfl, σ₀, hR⟩)
      · exact Or.inr ⟨rfl, σ', hR⟩
      · exact Or.inr ⟨rfl, σ₀, hR⟩
    have hR₀Sat : ∀ σ σ', R₀ σ σ' →
        Sat V ΔBase σ ∧ Sat V ΔBase σ' ∧
        (∀ a ∈ pAsBase, WellDenotedV V σ a) ∧
        (∀ a ∈ pAsBase, WellDenotedV V σ' a) ∧
        Sat V (D.params ψC).reverse (consList (pAsBase.map (interp V σ)) σ) ∧
        Sat V (D.params ψC).reverse (consList (pAsBase.map (interp V σ')) σ') := by
      have hProjSat : ∀ σ σ', projRel kBase R σ σ' →
          Sat V ΔBase σ ∧ Sat V ΔBase σ' ∧
          (∀ a ∈ pAsBase, WellDenotedV V σ a) ∧
          (∀ a ∈ pAsBase, WellDenotedV V σ' a) ∧
          Sat V (D.params ψC).reverse (consList (pAsBase.map (interp V σ)) σ) ∧
          Sat V (D.params ψC).reverse (consList (pAsBase.map (interp V σ')) σ') := by
        rintro _ _ ⟨ρ₁, ρ₂, hR, rfl, rfl⟩
        have h1 := hdom ρ₁ ρ₂ hR
        have hs1 := hSatAndLeaf ρ₁ h1.1
        have hs2 := hSatAndLeaf ρ₂ h1.2
        exact ⟨sat_drop h1.1, sat_drop h1.2, hs1.1, hs2.1, hs1.2.1, hs2.2.1⟩
      rintro σ σ' (hR | ⟨rfl, σ₀, hR⟩)
      · exact hProjSat σ σ' hR
      · obtain ⟨a, _, b, _, c, _⟩ := hProjSat σ σ₀ hR
        exact ⟨a, a, b, b, c, c⟩
    -- Build `instTysAs` and `Δ' := instTysLifted.reverse ++ ΔBase`
    have hInstAsEx : ∃ instTysAs : List AnnotTerm,
        instTysAs.length = grpNames.length ∧
        ∀ c, c < grpNames.length →
          denoteMeta m.acval env φ ctxBase.hi (instTys.getD c default) = some (instTysAs.getD c default) ∧
          (∀ σ : Nat → V, Sat V ΔBase σ → WellDenotedV V σ (instTysAs.getD c default)) ∧
          (∀ σ σ₀, R₀ σ σ₀ →
            ∀ Y, InTupleSpace (D.w ψC) D.N (D.idx ψC (consList (pAsBase.map (interp V σ)) σ)) Y →
              D.holeVal ψC (consList (pAsBase.map (interp V σ)) σ) Y (idxInD c) ∈ˢ
                interp V σ (instTysAs.getD c default)) := by
      have go : ∀ n, n ≤ grpNames.length → ∃ ls : List AnnotTerm, ls.length = n ∧
          ∀ c, c < n →
            denoteMeta m.acval env φ ctxBase.hi (instTys.getD c default) = some (ls.getD c default) ∧
            (∀ σ : Nat → V, Sat V ΔBase σ → WellDenotedV V σ (ls.getD c default)) ∧
            (∀ σ σ₀, R₀ σ σ₀ →
              ∀ Y, InTupleSpace (D.w ψC) D.N (D.idx ψC (consList (pAsBase.map (interp V σ)) σ)) Y →
                D.holeVal ψC (consList (pAsBase.map (interp V σ)) σ) Y (idxInD c) ∈ˢ
                  interp V σ (ls.getD c default)) := by
        intro n
        induction n with
        | zero => intro _; exact ⟨[], rfl, fun _ h => by omega⟩
        | succ n ih =>
          intro hle
          obtain ⟨ls, hlen, hprev⟩ := ih (by omega)
          obtain ⟨_, _, _, _, instTyA, _, hdenI, _, _, _, hmemI⟩ := hMemFacts n (by omega)
          refine ⟨ls ++ [instTyA], by simp [hlen], fun c hc => ?_⟩
          by_cases hcn : c < n
          · have hget : (ls ++ [instTyA]).getD c default = ls.getD c default := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega)]
            rw [hget]; exact hprev c hcn
          · have hceq : c = n := by omega
            subst hceq
            have hget : (ls ++ [instTyA]).getD c default = instTyA := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
              rfl
            rw [hget]
            refine ⟨hdenI, fun σ hσ => (hmemI σ (hBaseSat σ hσ).1 (hBaseSat σ hσ).2).1,
              fun σ σ₀ hR => ?_⟩
            have hs := hR₀Sat σ σ₀ hR
            exact (hmemI σ hs.2.2.1 hs.2.2.2.2.1).2
      exact go grpNames.length (Nat.le_refl _)
    obtain ⟨instTysAs, hInstAsLen, hInstAs⟩ := hInstAsEx
    have hTeleEq : ∀ σ σ', R₀ σ σ' → ∀ cD, cD < D.N →
        Ix.Kernel.Semantics.teleOfFields (consList (pAsBase.map (interp V σ)) σ) (D.ids cD ψC) =
        Ix.Kernel.Semantics.teleOfFields (consList (pAsBase.map (interp V σ')) σ') (D.ids cD ψC) := by
      intro σ σ' hR cD hcD
      have hcDk : cD < D.k := hDwid ▸ hcD
      obtain ⟨hc, _⟩ := hIdxInGrp cD hcDk
      have h1 := (hMemFacts (idxInGrp cD) hc).2.2.2.2.choose_spec.choose_spec.2.2.2.1 σ σ' (hR₀Ag σ σ' hR)
      rwa [hIdxInvR cD hcDk] at h1
    have hIdxEq : ∀ σ σ', R₀ σ σ' → ∀ cD, cD < D.N →
        D.idx ψC (consList (pAsBase.map (interp V σ)) σ) cD =
        D.idx ψC (consList (pAsBase.map (interp V σ')) σ') cD := fun σ σ' hR cD hcD =>
      (holeVal_eq_of_teleOfFields_eq (Y := fun _ => empty) (hTeleEq σ σ' hR cD hcD)).1
    have hCtxBaseCov : ContCoverAt m (ctxBase.pushCont cIdxs) φ w := by
      have hnames : (ctxBase.pushCont cIdxs).names = ctx.names := by
        rcases hbase with rfl | rfl <;> rfl
      have hsortEq : (ctxBase.pushCont cIdxs).sort = ctx.sort := by
        rcases hbase with rfl | rfl <;> rfl
      exact hcov.of_sort_eq hnames hsortEq
    -- Step 5: run mutual `posContMem_accJ_aux` on every member `c < grpNames.length`,
    -- then glue all `D.k` members into `AccJointG` and apply `Access.lfpP_acc_group`!
    have hPerMember : ∀ cD, cD < D.k →
        ∃ A : (Nat → V) → V, SizeOn (D.w ψC) R₀ A ∧ InvOn M₀ A ∧
          ∀ j, j < D.nctors cD →
            ∀ σ σ₀, R₀ σ σ₀ →
              let ρp := consList (pAsBase.map (interp V σ)) σ
              ∀ Y, InTupleSpace (D.w ψC) D.N (D.idx ψC ρp) Y →
                ∀ t, t ∈ˢ D.idx ψC ρp cD → ∀ fs,
                  D.HFits ψC ρp Y t cD j fs →
                  ∃ (B : V) (g : V → Occ V ⊕ (Nat × V × V)),
                    B ⊆ˢ A σ ∧
                    (∀ b, b ∈ˢ B →
                      ItemIn D.N (fun m => m < D.N)
                        (fun s o => Adm (ctxBase.holeQ ctxBase.hi) o ∧ Holds s o)
                        (D.idx ψC ρp) σ Y (g b)) ∧
                    ∀ σ' Y', R₀ σ σ' →
                      let ρp' := consList (pAsBase.map (interp V σ')) σ'
                      InTupleSpace (D.w ψC) D.N (D.idx ψC ρp') Y' →
                      (∀ b, b ∈ˢ B →
                        ItemIn D.N (fun m => m < D.N)
                          (fun s o => Adm (ctxBase.holeQ ctxBase.hi) o ∧ Holds s o)
                          (D.idx ψC ρp') σ' Y' (g b)) →
                      D.HFits ψC ρp' Y' t cD j fs := by
      intro cD hcD
      obtain ⟨hc, _⟩ := hIdxInGrp cD hcD
      have hInv := hIdxInvR cD hcD
      have hmemC' := ih (idxInGrp cD) hc hCtxBaseCov
        hClause hStored hReads hCtorReads hDown hDnd hDlen hDwid
        hnd hGrpIffD hGrpLen hcIdxsLen hinstLen hDw
        husLen hpLen hpFrBase hpCPBase hpSpBase hΔBaseLen
        hIdxInD hIdxInGrp hIdxInvL hIdxInvR
        hR₀Symm hR₀Ag hR₀Rich hR₀Refl hR₀Sat hTeleEq
        hInstAsLen hInstAs
        (fun c' hc' => (hMemFacts c' hc').2.1)
        (fun c' hc' => (hMemFacts c' hc').2.2.1)
        (fun c' hc' => (hMemFacts c' hc').2.2.2.1)
        hc
      rw [hInv] at hmemC'
      exact hmemC'
    obtain ⟨Agrp, hAgrpSz, hAgrpInv, hAgrpAll⟩ :=
      fold_frame_bounds D.k
        (fun cD A => ∀ j, j < D.nctors cD →
          ∀ σ σ₀, R₀ σ σ₀ →
            let ρp := consList (pAsBase.map (interp V σ)) σ
            ∀ Y, InTupleSpace (D.w ψC) D.N (D.idx ψC ρp) Y →
              ∀ t, t ∈ˢ D.idx ψC ρp cD → ∀ fs,
                D.HFits ψC ρp Y t cD j fs →
                ∃ (B : V) (g : V → Occ V ⊕ (Nat × V × V)),
                  B ⊆ˢ A σ ∧
                  (∀ b, b ∈ˢ B →
                    ItemIn D.N (fun m => m < D.N)
                      (fun s o => Adm (ctxBase.holeQ ctxBase.hi) o ∧ Holds s o)
                      (D.idx ψC ρp) σ Y (g b)) ∧
                  ∀ σ' Y', R₀ σ σ' →
                    let ρp' := consList (pAsBase.map (interp V σ')) σ'
                    InTupleSpace (D.w ψC) D.N (D.idx ψC ρp') Y' →
                    (∀ b, b ∈ˢ B →
                      ItemIn D.N (fun m => m < D.N)
                        (fun s o => Adm (ctxBase.holeQ ctxBase.hi) o ∧ Holds s o)
                        (D.idx ψC ρp') σ' Y' (g b)) →
                    D.HFits ψC ρp' Y' t cD j fs)
        hPerMember
        (fun _ A₁ A₂ hsub h j hj σ σ₀ hR Y hY t ht fs hfit => by
          obtain ⟨B, g, hB, hg, hs⟩ := h j hj σ σ₀ hR Y hY t ht fs hfit
          exact ⟨B, g, fun b hb => hsub σ _ (hB b hb), hg, hs⟩)
    -- Apply `Access.lfpP_acc_group`!
    have hAccJoint : AccJointG (D.w ψC) D.N
        (fun σ => D.idx ψC (consList (pAsBase.map (interp V σ)) σ))
        (fun σ => ∃ σ₀, R₀ σ σ₀) R₀
        (fun s o => Adm (ctxBase.holeQ ctxBase.hi) o ∧ Holds s o)
        (fun m => m < D.N)
        (fun σ Y => D.Φ ψC (consList (pAsBase.map (interp V σ)) σ) Y) Agrp := by
      rintro σ Y ⟨σ₀, hR₀⟩ hY cD hcD _ t ht x hx
      have hSatσ := (hR₀Sat σ σ₀ hR₀).2.2.2.2.1
      obtain ⟨j, fs, hfit, rfl⟩ := (hClause.fibre ψC _ hSatσ Y hY cD hcD t ht x).mp hx
      have hcDk : cD < D.k := hDwid ▸ hcD
      obtain ⟨B, g, hB, hg, hs⟩ := hAgrpAll cD hcDk j hfit.1 σ σ₀ hR₀ Y hY t ht fs hfit
      refine ⟨B, g, hB, hg, fun σ' Y' hR' _ hY' h' => ?_⟩
      have hSatσ' := (hR₀Sat σ σ' hR').2.2.2.2.2
      have ht' : t ∈ˢ D.idx ψC (consList (pAsBase.map (interp V σ')) σ') cD :=
        hIdxEq σ σ' hR' cD hcD ▸ ht
      exact (hClause.fibre ψC _ hSatσ' Y' hY' cD hcD t ht' _).mpr ⟨j, fs, hs σ' Y' hR' hY' h', rfl⟩
    haveI : Nonempty (Occ V) := ⟨(0, [], empty)⟩
    have hLfpAcc := lfpP_acc_group
      (P := Nat → V) (O := Occ V)
      (w := D.w ψC) (kY := D.N)
      (IsY := fun σ => D.idx ψC (consList (pAsBase.map (interp V σ)) σ))
      (Sp := fun σ => ∃ σ₀, R₀ σ σ₀) (Rp := R₀)
      (HasP := fun s o => Adm (ctxBase.holeQ ctxBase.hi) o ∧ Holds s o)
      (G := fun m => m < D.N)
      (Θ := fun σ Y => D.Φ ψC (consList (pAsBase.map (interp V σ)) σ) Y)
      (A := Agrp)
      (fun σ σ' hR cD hcD => hIdxEq σ σ' hR cD hcD)
      (fun σ ⟨σ₀, hR⟩ => hClause.closed (hR₀Sat σ σ₀ hR).2.2.2.2.1)
      (fun σ ⟨σ₀, hR⟩ => by
        obtain ⟨A', _, hFA⟩ := hClause.fitAcc ψC _ (hR₀Sat σ σ₀ hR).2.2.2.2.1
        exact ⟨A', hFA.accTuple (hClause.fibre ψC _ (hR₀Sat σ σ₀ hR).2.2.2.2.1)⟩)
      hAccJoint
    -- Step 6: lift `Occ V` from `ctxBase.hi` up by `kBase` to `dep`, verify `AccOn`, `SizeOn`, `InvOn`, `TypeReg`
    have hconstIAs : ∀ a ∈ iAs, ConstOn R a := by
      have go : ∀ {xs : List (Expr md)} {ys : List AnnotTerm},
          DenoteMetaSpine m.acval env φ dep xs ys →
          (∀ x ∈ xs, Expr.WScoped dep x) →
          (∀ x ∈ xs, exprNoFvarIn ctx.nP ctx.hi x = true) →
          ∀ y ∈ ys, ConstOn R y := by
        intro xs ys hsp
        induction hsp with
        | nil => intro _ _ _ hy; exact nomatch hy
        | cons hx _ ih =>
          intro hws hno y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · have hnb' := denoteMeta_noBVar_of_noFvarIn m.cval_closed hdep hx
              (hws _ (.head _)) (hno _ (.head _))
            exact fun ρ ρ' hR => interp_congr_noBVar _ hnb' (hAg ρ ρ' hR)
          · exact ih (fun x hx' => hws x (.tail _ hx')) (fun x hx' => hno x (.tail _ hx')) y hy
      exact go hiSp (fun a ha => wscoped_mkAppN_args' hfrW.1 a (List.mem_append_right pArgs ha))
        fun a ha => (hiArgs a ha).2
    have hAdmLift : ∀ o : Occ V, Adm (ctxBase.holeQ ctxBase.hi) o → Adm (ctx.holeQ dep) (liftOcc kBase o) := by
      rintro ⟨i, vs, y⟩ ⟨mm, hmm, hiEq, harEq⟩
      rcases hbase with rfl | rfl
      · refine ⟨mm, hmm, ?_, by simpa [liftOcc] using harEq⟩
        simp only [liftOcc, kBase, PosCtx.hi] at hiEq hdep ⊢
        omega
      · have hmk : mm < ctx.k := by
          simpa [PosCtx.resetCont, PosCtx.totalHoles, PosCtx.k] using hmm
        have htot : mm < ctx.totalHoles := by unfold PosCtx.totalHoles; omega
        refine ⟨mm, htot, ?_, ?_⟩
        · simp only [liftOcc, kBase, PosCtx.resetCont, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
            List.length_nil, Nat.add_zero] at hiEq hdep hmk ⊢
          omega
        · dsimp only [liftOcc]
          rw [PosCtx.holeAr_lt_k hmk]
          have hmk' : mm < ctx.names.length := hmk
          simpa [PosCtx.resetCont, PosCtx.holeAr, PosCtx.k, hmk'] using harEq
    let Aout : (Nat → V) → V := fun ρ => accPaths (Agrp (shiftFrame kBase ρ))
    have haccW : AccOn w (ctx.holeQ dep) R Aout (AnnotTerm.mkAppN (m.acval C ψC) (pAs ++ iAs)) := by
      intro ρ ρ₀ hR x _ hx
      let σ := shiftFrame kBase ρ
      let σ₀ := shiftFrame kBase ρ₀
      have hR₀ : R₀ σ σ₀ := Or.inl ⟨ρ, ρ₀, hR, rfl, rfl⟩
      have hSL := hSatAndLeaf ρ (hdom ρ ρ₀ hR).1
      rw [hSL.2.2.2.2] at hx
      obtain ⟨B, g, hB, hg, hs⟩ := hLfpAcc σ ⟨σ₀, hR₀⟩ mmC (hDwid.symm ▸ hmmC) (hDwid.symm ▸ hmmC)
        _ hSL.2.2.2.1 x hx
      refine ⟨B, fun b => liftOcc kBase (g b), hB,
        fun b hb => ⟨hAdmLift _ (hg b hb).1, holds_shiftFrame_iff.mp (hg b hb).2⟩,
        fun ρ' hR' hheld => ?_⟩
      have hR₀' : R₀ σ (shiftFrame kBase ρ') := Or.inl ⟨ρ, ρ', hR', rfl, rfl⟩
      have hSL' := hSatAndLeaf ρ' (hdom ρ ρ' hR').2
      have hEqI : iAs.map (interp V ρ) = iAs.map (interp V ρ') :=
        List.map_congr_left fun a ha => hconstIAs a ha ρ ρ' hR'
      rw [hSL'.2.2.2.2, ← hEqI]
      exact hs (shiftFrame kBase ρ') hR₀' ⟨σ, hR₀Symm _ _ hR₀'⟩
        fun b hb => ⟨(hg b hb).1, holds_shiftFrame_iff.mpr (hheld b hb)⟩
    have haccEa : AccOn w (ctx.holeQ dep) R Aout ea :=
      AccOn.of_eqOn hdom heqW haccW
    have hszOut : SizeOn w R Aout := by
      intro ρ ρ₀ hR hw0
      have hR₀ : R₀ (shiftFrame kBase ρ) (shiftFrame kBase ρ₀) := Or.inl ⟨ρ, ρ₀, hR, rfl, rfl⟩
      have h1 := hAgrpSz (shiftFrame kBase ρ) (shiftFrame kBase ρ₀) hR₀ (hDw.symm ▸ hw0)
      have h2 := accPaths_mem (hDw.symm ▸ hw0) h1
      rwa [hDw] at h2
    have hinvOut : InvOn M Aout := by
      intro ρ₁ ρ₂ hMag
      change accPaths (Agrp (shiftFrame kBase ρ₁)) = accPaths (Agrp (shiftFrame kBase ρ₂))
      congr 1
      refine hAgrpInv (shiftFrame kBase ρ₁) (shiftFrame kBase ρ₂) fun j hj => ?_
      have hiM : M (j + kBase) := Classical.byContradiction fun hnot => by
        have hbn : ctxBase.nP = ctx.nP := by rcases hbase with rfl | rfl <;> rfl
        have hble : ctxBase.hi ≤ ctx.hi := by
          rcases hbase with rfl | rfl
          · exact Nat.le_refl _
          · simp only [PosCtx.resetCont, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
              List.length_nil, Nat.add_zero]; omega
        rcases hM (j + kBase) hnot with hh | ⟨hlt, _⟩
        · dsimp only [PosCtx.isHolePos, PosCtx.hi, M₀, kBase] at hh hj hbn hble ⊢
          omega
        · dsimp only [PosCtx.hi, M₀, kBase] at hlt hj hbn hble ⊢
          omega
      exact hMag (j + kBase) hiM
    have hregOut : w ≠ 0 → TypeReg R (AnnotTerm.mkAppN (m.acval C ψC) (pAs ++ iAs)) := fun hw0 =>
      typeReg_cont hClause hSymm (hDw.symm ▸ hw0) (hDwid.symm ▸ hmmC)
        (fun ρ ρ' hR =>
          let hSL := hSatAndLeaf ρ (hdom ρ ρ' hR).1
          ⟨hSL.2.1, hSL.2.2.2.1, hSL.2.2.2.2⟩)
        (fun hzero => by
          have hp0 : pArgs.length = 0 := by
            rw [hpLen, ← (hDown.capsCtors mmC hmmC cvC capsC (hmemC.symm ▸ hfC)).2.2 ψC, hzero]
          have hpAs0 : pAs = [] := List.eq_nil_of_length_eq_zero (by rw [← denoteMetaSpine_length_eq hpSp, hp0])
          rw [hpAs0, List.nil_append]
          have go : ∀ (f : AnnotTerm) (xs : List AnnotTerm),
              ConstOn R f → (∀ x ∈ xs, ConstOn R x) → ConstOn R (AnnotTerm.mkAppN f xs) := by
            intro f xs
            induction xs generalizing f with
            | nil => intro hf _; exact hf
            | cons x xs ih =>
              intro hf hxs
              exact ih (.app f x)
                (fun ρ₁ ρ₂ hR => by rw [interp_app, interp_app, hf ρ₁ ρ₂ hR, hxs x (.head _) ρ₁ ρ₂ hR])
                fun y hy => hxs y (.tail _ hy)
          exact go _ iAs (fun ρ₁ ρ₂ _ => interp_eq_of_closed (m.cval_closed C ψC) ρ₁ ρ₂) hconstIAs)
    exact ⟨AnnotTerm.mkAppN (m.acval C ψC) (pAs ++ iAs), Aout, hnfa, heqW,
      haccW, haccEa, hszOut, hinvOut, hregOut⟩

private theorem accCase_mem {w : Nat}
    {ctx ctxBase : PosCtx md} {lpsC : List LevelParam} {nPc : Nat}
    {us : List Level} {pArgs : List (Expr md)} {bs sM : Level}
    {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
    {c : Nat} {cvCm : ConstantVal md} {capsCm : IndCaps md}
    {ibs : List (Expr md × BinderMeta)} {ctors : List (ConstantVal md × Nat)}
    (hfm : env.find? (grpNames.getD c default) = some (.indInfo cvCm capsCm))
    (hlps : cvCm.levelParams = lpsC)
    (hinst : uInstPisWith pArgs (cvCm.type.instantiateLevelParams lpsC us) = some (instTys.getD c default))
    (hstrip : (instTys.getD c default).stripPis (cIdxs.getD c 0) = some (ibs, .sort sM))
    (hsM : ∀ φ : LevelParam → Nat, Level.eval φ sM = Level.eval φ bs)
    (hibs : ∀ b ∈ ibs, exprNoFvarIn ctx.nP ctxBase.hi b.1 = true)
    (hclen : ctors.length = capsCm.ctors.length)
    (hctors : ∀ j (hj : j < ctors.length),
      PosContCtor J env ctxBase nPc us pArgs grpNames cIdxs instTys c
        (capsCm.ctors.getD j default) ctors[j].1 ctors[j].2)
    (ih : ∀ j (hj : j < ctors.length),
      AccMotiveCtor m φ w ctxBase nPc us pArgs grpNames cIdxs instTys c
        (capsCm.ctors.getD j default) ctors[j].1 ctors[j].2 (hctors j hj)) :
    AccMotiveMem m φ w ctx ctxBase lpsC nPc us pArgs bs grpNames cIdxs instTys c
      (.mk hfm hlps hinst hstrip hsM hibs hclen hctors) := by
  intro hcov' D pAsBase ΔBase idxInD idxInGrp R₀ instTysAs
    hClause hStored hReads hCtorReads hDown hDnd hDlen hDwid
    hnd hGrpIffD hGrpLen hcIdxsLen hinstLen hDw
    husLen hpLen hpFrBase hpCPBase hpSpBase hΔBaseLen
    hIdxInD hIdxInGrp hIdxInvL hIdxInvR
    hR₀Symm hR₀Ag hR₀Rich hR₀Refl hR₀Sat hTeleEq
    hInstAsLen hInstAs hcIdxsEq hInstFr hInstCP hc
  let ψC := Level.substFn φ lpsC us
  obtain ⟨hcD, hEqD⟩ := hIdxInD c hc
  have hfm' : env.find? (D.member (idxInD c)) = some (.indInfo cvCm capsCm) := by rwa [hEqD]
  obtain ⟨hCapsLen, hCapsGet, _⟩ := hDown.capsCtors (idxInD c) hcD cvCm capsCm hfm'
  have hctorsLen : ctors.length = D.nctors (idxInD c) := hclen.trans hCapsLen
  refine fold_frame_bounds (D.nctors (idxInD c))
    (fun j A =>
      ∀ σ σ₀, R₀ σ σ₀ →
        let ρp := consList (pAsBase.map (interp V σ)) σ
        ∀ Y, InTupleSpace (D.w ψC) D.N (D.idx ψC ρp) Y →
          ∀ t, t ∈ˢ D.idx ψC ρp (idxInD c) → ∀ fs,
            D.HFits ψC ρp Y t (idxInD c) j fs →
            ∃ (B : V) (g : V → Occ V ⊕ (Nat × V × V)),
              B ⊆ˢ A σ ∧
              (∀ b, b ∈ˢ B →
                ItemIn D.N (fun m => m < D.N)
                  (fun s o => Adm (ctxBase.holeQ ctxBase.hi) o ∧ Holds s o)
                  (D.idx ψC ρp) σ Y (g b)) ∧
              ∀ σ' Y', R₀ σ σ' →
                let ρp' := consList (pAsBase.map (interp V σ')) σ'
                InTupleSpace (D.w ψC) D.N (D.idx ψC ρp') Y' →
                (∀ b, b ∈ˢ B →
                  ItemIn D.N (fun m => m < D.N)
                    (fun s o => Adm (ctxBase.holeQ ctxBase.hi) o ∧ Holds s o)
                    (D.idx ψC ρp') σ' Y' (g b)) →
                D.HFits ψC ρp' Y' t (idxInD c) j fs)
    (fun j hj => by
      have hj' : j < ctors.length := hctorsLen.symm ▸ hj
      have hkeyEq : capsCm.ctors.getD j default = D.ctorName (idxInD c) j := hCapsGet j hj
      exact ih j hj' hcov'
        hClause hStored hReads hCtorReads hDown hDnd hDlen hDwid
        hnd hGrpIffD hGrpLen hcIdxsLen hinstLen hDw
        husLen hpLen hpFrBase hpCPBase hpSpBase hΔBaseLen
        hIdxInD hIdxInGrp hIdxInvL hIdxInvR
        hR₀Symm hR₀Ag hR₀Rich hR₀Refl hR₀Sat hTeleEq
        hInstAsLen hInstAs hcIdxsEq hInstFr hInstCP hc hj hkeyEq hfm' hlps)
    (fun _ A₁ A₂ hsub h σ σ₀ hR Y hY t ht fs hfit => by
      obtain ⟨B, g, hB, hg, hs⟩ := h σ σ₀ hR Y hY t ht fs hfit
      exact ⟨B, g, fun b hb => hsub σ _ (hB b hb), hg, hs⟩)

private theorem accCase_ctor (hJ : JudgeSoundW J m) {w : Nat}
    {ctxBase : PosCtx md} {nPc : Nat} {us : List Level} {pArgs : List (Expr md)}
    {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
    {c : Nat} {ctorKey : Key md} {cvCj : ConstantVal md} {nFj : Nat}
    {instCur ty_cj : Expr md} {s_cj : Level}
    {ords : List Bool} {nfs resArgs : List (Expr md)}
    (hfcj : env.find? ctorKey = some (.ctorInfo cvCj nPc nFj))
    (hcrest : uNestCrest grpNames us pArgs
      ((List.range grpNames.length).map fun c' =>
        .fvar (ctxBase.hi + c') (instTys.getD c' default))
      (cvCj.type.instantiateLevelParams cvCj.levelParams us) = some instCur)
    (hinfer : J.infer env (ctxBase.hi + grpNames.length) instCur ty_cj)
    (hsort : J.sort env (ctxBase.hi + grpNames.length) ty_cj s_cj)
    (htele : PosTeleD J env (ctxBase.pushCont cIdxs) (ctxBase.hi + grpNames.length) nFj 0
      instCur ords nfs (ctxBase.totalHoles + c) resArgs)
    (ih : AccMotiveTele m φ w (ctxBase.pushCont cIdxs) (ctxBase.hi + grpNames.length) nFj 0
      instCur ords nfs (ctxBase.totalHoles + c) resArgs htele) :
    AccMotiveCtor m φ w ctxBase nPc us pArgs grpNames cIdxs instTys c ctorKey cvCj nFj
      (.mk hfcj hcrest hinfer hsort htele) := by
    intro hcov' D lpsC pAsBase ΔBase idxInD idxInGrp R₀ instTysAs j cvCm capsCm
      hClause hStored hReads hCtorReads hDown hDnd hDlen hDwid
      hnd hGrpIffD hGrpLen hcIdxsLen hinstLen hDw
      husLen hpLen hpFrBase hpCPBase hpSpBase hΔBaseLen
      hIdxInD hIdxInGrp hIdxInvL hIdxInvR
      hR₀Symm hR₀Ag hR₀Rich hR₀Refl hR₀Sat hTeleEq
      hInstAsLen hInstAs hcIdxsEq hInstFr hInstCP hc hj hkeyEq hfm' hlps
    let ψC := Level.substFn φ lpsC us
    let cD := idxInD c
    let nG := grpNames.length
    let ctx' := ctxBase.pushCont cIdxs
    obtain ⟨hcD, _⟩ := hIdxInD c hc
    have hctx'Hi : ctx'.hi = ctxBase.hi + nG := by
      rw [PosCtx.hi_pushCont, hcIdxsLen]
    -- Step 1: unpack `hCtorReads` and `hDown.lvlNodup`
    obtain ⟨cv', nPc', nF', hfcj', hcvNf, hmemLps, _, A_cj, hA_cj, hOcc, hAψ⟩ :=
      hCtorReads.2 cD hcD j hj
    rw [hkeyEq] at hfcj
    rw [hfcj'] at hfcj
    injection hfcj with hfcj; injection hfcj with h1 h2 h3
    subst cv'; subst nPc'; subst nF'
    have hcvLps : cvCj.levelParams = lpsC := by
      obtain ⟨cvm, capsm, hfm2, hle⟩ := hmemLps cD hcD
      rw [hfm'] at hfm2
      injection hfm2 with hfm2; injection hfm2 with h1 _; subst h1
      exact hle.symm.trans hlps
    have hlpsNd : lpsC.Nodup := by
      obtain ⟨cvm, capsm, hfm2, hnd2⟩ := hDown.lvlNodup cD hcD
      rw [hfm'] at hfm2
      injection hfm2 with hfm2; injection hfm2 with h1 _; subst h1
      rwa [← hlps]
    obtain ⟨hpLenD, hfLenD, ab, Tys, hAden, habLen, hTysLen, hTysMem, hFeqOn⟩ := hAψ ψC
    -- Step 2: link `instCur` to `A_cj` via `uNestCrest_eq_replaceFVars_canon`
    let holes : List (Expr md) :=
      (List.range nG).map fun c' => .fvar (ctxBase.hi + c') (instTys.getD c' default)
    let permHoles : List (Expr md) :=
      (List.range D.k).map fun m => holes.getD (idxInGrp m) default
    have hperm : ∀ m x, m < D.names.length → D.names[m]? = some x →
        ∀ g, grpNames.findIdx? (· == x) = some g → permHoles[m]? = holes[g]? := by
      intro m x hm hx g hg
      have hmK : m < D.k := hDlen ▸ hm
      have hmx : D.member m = x := by
        simp [LfpDatum.member, List.getD_eq_getElem?_getD, hx]
      obtain ⟨hgLt, hgGet⟩ := findIdx?_eq_some_getElem hg
      obtain ⟨hidxLt, hidxEq⟩ := hIdxInGrp m hmK
      have hgEq : idxInGrp m = g := by
        have h1 : grpNames[idxInGrp m]'hidxLt = grpNames[g]'hgLt := by
          have hL : grpNames.getD (idxInGrp m) default = x := hidxEq.trans hmx
          have hR : grpNames[g]'hgLt = x := Option.some.inj ((List.getElem?_eq_getElem hgLt).symm.trans hgGet)
          rw [hR, ← hL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt]; rfl
        exact nodup_getElem_inj hnd _ _ h1
      have hholesLen : holes.length = nG := by simp [holes]
      simp only [permHoles, List.getElem?_map, List.getElem?_range hmK, Option.map_some, hgEq,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : g < holes.length),
        Option.getD_some]
    have hA_cj' : uNestCanonCrest D.names (lpsC.map .param) pArgs.length cvCj.type = some A_cj := by
      rwa [hpLen, ← hcvLps]
    have hcrest' : uNestCrest grpNames us pArgs holes (cvCj.type.instantiateLevelParams lpsC us) = some instCur := by
      rwa [← hcvLps]
    have hInstEq : instCur = uReplaceFVars (uNestKeyMap pArgs permHoles) (A_cj.instantiateLevelParams lpsC us) :=
      uNestCrest_eq_replaceFVars_canon hlpsNd husLen (by simp [holes, nG]) hcvNf hGrpIffD hperm hA_cj' hOcc hcrest'
    have hwfCj := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfcj')
    have hA_fv_lb : (∀ i ty, (i, ty) ∈ A_cj.fvarLeaves → i < nPc + D.k) ∧
        A_cj.looseBVarsBounded 0 = true := by
      simp only [uNestCanonCrest, Option.map_eq_some_iff] at hA_cj
      obtain ⟨e0, he0, rfl⟩ := hA_cj
      have he0Fv : ∀ i ty, (i, ty) ∈ e0.fvarLeaves → i < nPc + D.k := by
        intro i ty hm
        rcases uInstPisWith_fvarLeaves (uNestPhs nPc) he0 (i, ty) hm with h1 | ⟨a, ha, h1⟩
        · rw [fvarLeaves_eq_nil_of_not_hasFvar hcvNf] at h1; exact nomatch h1
        · exact Nat.lt_of_lt_of_le (uNestPhs_fvarLeaves_lt a ha i ty h1) (Nat.le_add_right _ _)
      have he0Lb : e0.looseBVarsBounded 0 = true :=
        uInstPisWith_looseBVarsBounded (uNestPhs nPc)
          (fun a ha => by
            simp only [uNestPhs, List.mem_map] at ha
            obtain ⟨_, _, rfl⟩ := ha; rfl)
          hwfCj.2.2.2.1 he0
      refine ⟨uReplaceApps_fvarLeaves_lt (fun c' vs' r hsub i ty hm => ?_) he0Fv,
        uReplaceApps_looseBVarsBounded (fun c' vs' r hsub => ?_) he0Lb⟩
      · simp only [uNestCanonSub] at hsub
        split at hsub
        · simp only [Option.map_eq_some_iff] at hsub
          obtain ⟨m', hm', rfl⟩ := hsub
          simp only [Expr.fvarLeaves, List.mem_cons, List.not_mem_nil, or_false] at hm
          obtain ⟨rfl, _⟩ := Prod.mk.inj hm
          have hlt := (findIdx?_eq_some_getElem hm').1
          omega
        · exact nomatch hsub
      · simp only [uNestCanonSub] at hsub
        split at hsub
        · simp only [Option.map_eq_some_iff] at hsub
          obtain ⟨_, _, rfl⟩ := hsub; rfl
        · exact nomatch hsub
    -- Step 3: construct `Δ'`, `hfrCur`, `hCPCur`, `hCCur`, `cura`, `hgCur`
    let instTysLifted : List AnnotTerm :=
      (List.range nG).map fun g => (instTysAs.getD g default).liftN g 0
    let Δ' : List AnnotTerm := instTysLifted.reverse ++ ΔBase
    have hΔ'Len : Δ'.length = ctxBase.hi + nG := by
      simp only [Δ', instTysLifted, List.length_append, List.length_reverse, List.length_map,
        List.length_range, hΔBaseLen]
      omega
    have hKeyMap : ∀ i r, uNestKeyMap pArgs permHoles i = some r →
        Rules.Frame (ctxBase.hi + nG) r ∧ CtxOkPrefix m φ (ctxBase.hi + nG) Δ' r := by
      intro i r hfi
      simp only [uNestKeyMap] at hfi
      by_cases hil : i < pArgs.length
      · simp only [hil, ↓reduceIte] at hfi
        have hmemP : r ∈ pArgs := List.mem_of_getElem? hfi
        have hfr := hpFrBase r hmemP
        have hcp := (hpCPBase r hmemP).weaken_append instTysLifted.reverse
        have hlenL : instTysLifted.reverse.length = nG := by simp [instTysLifted]
        rw [hlenL] at hcp
        exact ⟨⟨hfr.1.mono (by omega), hfr.2.1, hfr.2.2⟩, hcp⟩
      · simp only [hil, ↓reduceIte] at hfi
        have hmlt : i - pArgs.length < D.k := Classical.byContradiction fun hge => by
          have hnone : permHoles[i - pArgs.length]? = none :=
            List.getElem?_eq_none (by simp [permHoles]; omega)
          rw [hnone] at hfi; exact nomatch hfi
        simp only [permHoles, List.getElem?_map, List.getElem?_range hmlt, Option.map_some,
          Option.some.injEq] at hfi
        subst hfi
        let g := idxInGrp (i - pArgs.length)
        have hgLt : g < nG := (hIdxInGrp _ hmlt).1
        have hholeEq : holes.getD g default = .fvar (ctxBase.hi + g) (instTys.getD g default) := by
          simp [holes, List.getD_eq_getElem?_getD, hgLt]
        rw [hholeEq]
        have hfrI := hInstFr g hgLt
        have hcpI := (hInstCP g hgLt).weaken_append instTysLifted.reverse
        have hlenL : instTysLifted.reverse.length = nG := by simp [instTysLifted]
        rw [hlenL] at hcpI
        refine ⟨⟨by simp only [Expr.WScoped]; exact ⟨by omega, hfrI.1.mono (by omega)⟩, rfl, ?_⟩, ?_⟩
        · intro l hl
          simp only [Expr.fvarLeaves, List.mem_cons] at hl
          rcases hl with rfl | hl
          · exact hfrI.2.1
          · exact hfrI.2.2 l hl
        · refine ⟨hΔ'Len, fun l hl => ?_⟩
          simp only [Expr.fvarLeaves, List.mem_cons] at hl
          rcases hl with rfl | hl
          · refine ⟨by omega, hfrI.1.mono (by omega), (instTysAs.getD g default).liftN g 0, ?_, ?_, ?_⟩
            · have h1 := denoteMeta_weaken_add m (φ := φ) g hfrI.1
              rw [(hInstAs g hgLt).1] at h1
              simpa using h1
            · rw [show ctxBase.hi + nG - 1 - (ctxBase.hi + g) = nG - 1 - g by omega]
              rw [List.getElem?_append_left (by simp [instTysLifted]; omega)]
              rw [List.getElem?_reverse (by simp [instTysLifted]; omega)]
              simp [instTysLifted, show nG - 1 - (nG - 1 - g) = g by omega, hgLt]
            · intro τ hτ
              have hdrop : (Δ'.drop (ctxBase.hi + nG - (ctxBase.hi + g))).drop g = ΔBase := by
                rw [List.drop_drop, show ctxBase.hi + nG - (ctxBase.hi + g) + g = nG by omega]
                simp [Δ', instTysLifted]
              have hsatB : Sat V ΔBase (shiftFrame g τ) := by
                rw [← hdrop]; exact sat_drop hτ
              have hwd0 := (hInstAs g hgLt).2.1 (shiftFrame g τ) hsatB
              have hsh : shiftE g 0 τ = shiftFrame g τ := by funext idx; simp [shiftE, shiftFrame]
              exact ⟨by rw [WellDenoted_liftN, hsh]; exact hwd0.1,
                     by rw [AnnotValid_liftN, hsh]; exact hwd0.2⟩
          · exact hcpI.2 l hl
    have hKeyTot : ∀ i, i < nPc + D.k → (uNestKeyMap pArgs permHoles i).isSome = true := by
      intro i hi
      simp only [uNestKeyMap]
      by_cases hil : i < pArgs.length
      · simp [hil]
      · simp only [hil, ↓reduceIte]
        have : i - pArgs.length < permHoles.length := by simp [permHoles]; omega
        simp [this]
    have hA_inst_fv : ∀ i ty, (i, ty) ∈ (A_cj.instantiateLevelParams lpsC us).fvarLeaves → i < nPc + D.k :=
      fvarLeaves_instantiateLevelParams_lt hA_fv_lb.1
    have hfrCur : Rules.Frame (ctxBase.hi + nG) instCur := by
      rw [hInstEq]
      refine ⟨uReplaceFVars_wscoped (fun i r hr => (hKeyMap i r hr).1.1) (fun i ty hm hnone => by
          have := hKeyTot i (hA_inst_fv i ty hm); rw [hnone] at this; exact nomatch this),
        uReplaceFVars_looseBVarsBounded (fun i r hr => (hKeyMap i r hr).1.2.1)
          (looseBVarsBounded_instantiateLevelParams hA_fv_lb.2),
        fun l hl => ?_⟩
      obtain ⟨i, r, _, hfi, hlr⟩ := uReplaceFVars_fvarLeaves_of_total hKeyTot hA_inst_fv hl
      exact (hKeyMap i r hfi).1.2.2 l hlr
    have hCPCur : CtxOkPrefix m φ (ctxBase.hi + nG) Δ' instCur := by
      rw [hInstEq]
      refine ⟨hΔ'Len, fun l hl => ?_⟩
      obtain ⟨i, r, _, hfi, hlr⟩ := uReplaceFVars_fvarLeaves_of_total hKeyTot hA_inst_fv hl
      exact (hKeyMap i r hfi).2.2 l hlr
    have hCCur : CtxOk m φ (ctxBase.hi + nG) Δ' instCur := hCPCur.toCtxOk
    obtain ⟨cura, hcura⟩ := hJ.accepted φ hinfer hfrCur.1 hfrCur.2.1 hfrCur.2.2
    obtain ⟨tya, htya⟩ := hJ.reads φ hinfer hfrCur.1 hfrCur.2.1 hfrCur.2.2 hCCur hcura
    have hInfCur := hJ.infer φ hinfer hfrCur.1 hfrCur.2.1 hfrCur.2.2 hCCur hcura htya
    have hgCur : Rules.Graded V Δ' cura := fun τ hτ => ⟨(hInfCur.1 τ hτ).1, (hInfCur.1 τ hτ).2⟩
    -- Step 4: run `posTeleD_redJ_full` on `htele`
    have htele' : PosTeleD J env ctx' ctx'.hi nFj 0 instCur ords nfs (ctxBase.totalHoles + c) resArgs := by
      rwa [hctx'Hi]
    obtain ⟨abB, hdB, domAs, nfAs, resAs, hcuraEq, hmapB, hdomLen, hnfLen, hresLen,
        hFeqB, hstepB, hresSpB, hresWsB⟩ :=
      posTeleD_redJ_full hJ htele' (by rwa [Nat.add_zero, hctx'Hi])
        (by rwa [Nat.add_zero, hctx'Hi]) (by rwa [Nat.add_zero, hctx'Hi]) hgCur
    have hresArgsLen : resArgs.length = (D.ids cD ψC).length := by
      rw [denoteMetaSpine_length_eq hresSpB, hresLen, PosCtx.holeAr_pushCont_add, hcIdxsEq c hc]
    have hresALen : (D.resIdx ψC cD j).length = resArgs.length := by
      have hfb : ∀ i, i < nPc + D.k → nFj + (D.k - 1 - cD) = nFj + (nPc + D.k - 1 - i) →
          ∃ j' ty', uNestKeyMap pArgs permHoles i = some (.fvar j' ty') := by
        intro i hi hb
        have hiEq : i = nPc + cD := by omega
        subst hiEq
        have hnotlt : ¬ (nPc + cD < pArgs.length) := by omega
        have hsub : nPc + cD - pArgs.length = cD := by omega
        have hinv : idxInGrp cD = c := hIdxInvL c hc
        refine ⟨ctxBase.hi + c, instTys.getD c default, ?_⟩
        simp only [uNestKeyMap, hnotlt, ↓reduceIte, hsub, permHoles, List.getElem?_map]
        rw [List.getElem?_range hcD, Option.map_some, hinv]
        simp only [holes, List.getD_eq_getElem?_getD, List.getElem?_map]
        rw [List.getElem?_range (show c < nG from hc)]
        rfl
      exact denoteMeta_uReplaceFVars_tele_resLen m htele' habLen hA_fv_lb.1
        (fun i r hr => (hKeyMap i r hr).1.2.1) hfb hInstEq.symm hAden
    -- Step 5: equate `D.fields`/`D.resIdx` with `nfAs`/`resAs` via `denoteMeta_uReplaceFVars_tele_agree`
    let ra : Nat → AnnotTerm := fun i =>
      if i < nPc then (pAsBase.getD i default).liftN nG 0
      else .bvar (nG - 1 - idxInGrp (i - nPc))
    have hraSpec : ∀ i, i < nPc + D.k → ∃ r, uNestKeyMap pArgs permHoles i = some r ∧
        Expr.WScoped (ctx'.hi + 0) r ∧ r.looseBVarsBounded 0 = true ∧
        denoteMeta m.acval env φ (ctx'.hi + 0) r = some (ra i) := by
      intro i hi
      by_cases hil : i < nPc
      · have hil' : i < pArgs.length := by omega
        have hpi : pArgs[i]? = some (pArgs.getD i default) := by
          simp [List.getD_eq_getElem?_getD, hil']
        obtain ⟨y, hyGet, hyDen⟩ := denoteMetaSpine_getElem? hpSpBase i (pArgs.getD i default) hpi
        have hyEq : y = pAsBase.getD i default := by
          simp [List.getD_eq_getElem?_getD, hyGet]
        subst hyEq
        have hmemP : pArgs.getD i default ∈ pArgs := List.mem_of_getElem? hpi
        have hfrP := hpFrBase _ hmemP
        refine ⟨pArgs.getD i default, by simp [uNestKeyMap, hil'],
          hfrP.1.mono (by omega), hfrP.2.1, ?_⟩
        rw [Nat.add_zero, hctx'Hi]
        have h1 := denoteMeta_weaken_add m (φ := φ) nG hfrP.1
        rw [hyDen] at h1
        simpa [ra, hil] using h1
      · have hnotlt : ¬ (i < pArgs.length) := by omega
        have hsub : i - pArgs.length = i - nPc := by omega
        have hmK : i - nPc < D.k := by omega
        let g := idxInGrp (i - nPc)
        have hgLt : g < nG := (hIdxInGrp _ hmK).1
        have hfrI := hInstFr g hgLt
        refine ⟨.fvar (ctxBase.hi + g) (instTys.getD g default), ?_, ?_, rfl, ?_⟩
        · simp only [uNestKeyMap, hnotlt, ↓reduceIte, hsub, permHoles, List.getElem?_map,
            List.getElem?_range hmK, Option.map_some]
          simp [holes, g, List.getD_eq_getElem?_getD, hgLt]
        · rw [Nat.add_zero, hctx'Hi]
          simpa only [Expr.WScoped] using And.intro (by omega : ctxBase.hi + g < ctxBase.hi + nG)
            (hfrI.1.mono (by omega))
        · rw [Nat.add_zero, hctx'Hi, denoteMeta_fvar]
          simp only [ra, hil, ↓reduceIte, Option.some.injEq, AnnotTerm.bvar.injEq, g]
          omega
    have hTeleAgree : ∀ (σ Y : Nat → V),
        let ρp := consList (pAsBase.map (interp V σ)) σ
        let σA := D.frame ψC ρp Y
        let σB := contExtFrame D ψC pAsBase nG idxInD σ Y
        (∀ fs : List V, SpineFit σA (ab.map (·.2.2)) fs ↔ SpineFit σB domAs fs) ∧
        (∀ i F_A F_B, (ab.map (·.2.2))[i]? = some F_A → domAs[i]? = some F_B →
          ∀ vs : List V, vs.length = i →
            interp V (consList vs σA) F_A = interp V (consList vs σB) F_B) ∧
        ∀ fs : List V, fs.length = nFj → ∀ k, k < (D.resIdx ψC cD j).length →
          interp V (consList fs σA) ((D.resIdx ψC cD j).getD k default) =
          interp V (consList fs σB) (resAs.getD k default) := by
      intro σ Y
      refine denoteMeta_uReplaceFVars_tele_agree m htele' habLen hdomLen hmapB
        hresALen (hresLen.trans (by rw [PosCtx.holeAr_pushCont_add, hcIdxsEq c hc, hresArgsLen]))
        hA_fv_lb.1 hraSpec
        (fun i r hr => ⟨(hKeyMap i r hr).1.1.mono (by omega), (hKeyMap i r hr).1.2.1⟩)
        hInstEq.symm hAden (by rw [Nat.add_zero, hctx'Hi, ← hcuraEq]; exact hcura) fun i hi => ?_
      by_cases hil : i < nPc
      · simp only [ra, hil, ↓reduceIte]
        have hsh : shiftE nG 0 (contExtFrame D ψC pAsBase nG idxInD σ Y) = σ := by
          funext idx
          simp only [shiftE, Nat.not_lt_zero, ↓reduceIte, contExtFrame]
          rw [consList_get_ge _ σ (idx + nG) (by simp)]
          simp [Nat.add_sub_cancel]
        rw [interp_liftN, hsh]
        have hpos : nPc + D.k - 1 - i = (nPc - 1 - i) + D.k := by omega
        rw [hpos]
        unfold LfpDatum.frame
        rw [consList_get_ge _ _ ((nPc - 1 - i) + D.k) (by simp)]
        simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
        have hpBaseLen : pAsBase.length = nPc := by rw [← denoteMetaSpine_length_eq hpSpBase, hpLen]
        have hrange : pAsBase.map (interp V σ) =
            (List.range nPc).map fun idx => interp V σ (pAsBase.getD idx default) := by
          apply List.ext_getElem
          · simp [hpBaseLen]
          · intro idx h1 h2
            simp [List.getD_eq_getElem?_getD, show idx < pAsBase.length by simp at h1; omega]
        rw [hrange, consList_range_map_get _ σ nPc i hil]
      · simp only [ra, hil, ↓reduceIte, interp_bvar]
        let m' := i - nPc
        have hm' : m' < D.k := by omega
        let g := idxInGrp m'
        have hgLt : g < nG := (hIdxInGrp m' hm').1
        have hposA : nPc + D.k - 1 - i = D.k - 1 - m' := by omega
        rw [hposA]
        unfold LfpDatum.frame contExtFrame
        rw [consList_range_map_get _ _ D.k m' hm', consList_range_map_get _ σ nG g hgLt,
          hIdxInvR m' hm']
    -- Context satisfaction for `D.frame` and `contExtFrame`
    have hSatDFrame : ∀ σ σ₀, R₀ σ σ₀ →
        let ρp := consList (pAsBase.map (interp V σ)) σ
        ∀ Y, InTupleSpace (D.w ψC) D.N (D.idx ψC ρp) Y →
          Sat V (D.params ψC ++ Tys).reverse (D.frame ψC ρp Y) := by
      intro σ σ₀ hR₀ ρp Y hY
      have hSatP := (hR₀Sat σ σ₀ hR₀).2.2.2.2.1
      have go : ∀ m, m ≤ D.k →
          Sat V ((Tys.take m).reverse ++ (D.params ψC).reverse)
            (consList ((List.range m).map (D.holeVal ψC ρp Y)) ρp) := by
        intro m
        induction m with
        | zero => intro _; simpa [consList] using hSatP
        | succ m ih =>
          intro hle
          have hprev := ih (by omega)
          have htake : Tys.take (m + 1) = Tys.take m ++ [Tys.getD m default] := by
            have hmT : m < Tys.length := by omega
            rw [List.take_succ, List.getElem?_eq_getElem hmT]
            simp [List.getD_eq_getElem?_getD, hmT]
          rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.cons_append, List.range_succ, List.map_append, List.map_singleton, consList_append]
          simp only [consList]
          obtain ⟨_, _, _, _, hmem⟩ := hTysMem m (by omega)
          exact Sat_cons V hprev (hmem ρp Y hSatP hY)
      have hfull := go D.k (Nat.le_refl D.k)
      rw [List.take_of_length_le (by omega : Tys.length ≤ D.k)] at hfull
      simpa [List.reverse_append, LfpDatum.frame] using hfull
    have hSatExt : ∀ σ σ₀, R₀ σ σ₀ →
        let ρp := consList (pAsBase.map (interp V σ)) σ
        ∀ Y, InTupleSpace (D.w ψC) D.N (D.idx ψC ρp) Y →
          Sat V Δ' (contExtFrame D ψC pAsBase nG idxInD σ Y) := by
      intro σ σ₀ hR₀ ρp Y hY
      have hSatB := (hR₀Sat σ σ₀ hR₀).1
      have go : ∀ m, m ≤ nG →
          Sat V ((instTysLifted.take m).reverse ++ ΔBase)
            (consList ((List.range m).map fun c' => D.holeVal ψC ρp Y (idxInD c')) σ) := by
        intro m
        induction m with
        | zero => intro _; simpa [consList] using hSatB
        | succ m ih =>
          intro hle
          have hprev := ih (by omega)
          have hlenL : instTysLifted.length = nG := by simp [instTysLifted]
          have htake : instTysLifted.take (m + 1) =
              instTysLifted.take m ++ [(instTysAs.getD m default).liftN m 0] := by
            have hmG : m < nG := by omega
            rw [List.take_succ]
            simp [instTysLifted, hmG]
          rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.cons_append, List.range_succ, List.map_append, List.map_singleton, consList_append]
          simp only [consList]
          refine Sat_cons V hprev ?_
          have hsh : shiftE m 0 (consList ((List.range m).map fun c' => D.holeVal ψC ρp Y (idxInD c')) σ) = σ := by
            funext idx
            simp only [shiftE, Nat.not_lt_zero, ↓reduceIte]
            rw [consList_get_ge _ σ (idx + m) (by simp)]
            simp [Nat.add_sub_cancel]
          rw [interp_liftN, hsh]
          exact (hInstAs m (by omega)).2.2 σ σ₀ hR₀ Y hY
      have hfull := go nG (Nat.le_refl nG)
      rw [List.take_of_length_le (by simp [instTysLifted])] at hfull
      exact hfull
    -- Step 6: build `R'`, `TeleSmallOn`, and call `posTeleD_accJ_aux`!
    let R' : FrameRel V := contExtRel D ψC pAsBase nG idxInD R₀
    have hR'Dom : ∀ τ τ', R' τ τ' → Sat V Δ' τ ∧ Sat V Δ' τ' := by
      rintro _ _ ⟨σ, σ', Y, Y', hR, hY, hY', rfl, rfl⟩
      exact ⟨hSatExt σ σ' hR Y hY, hSatExt σ' σ (hR₀Symm σ σ' hR) Y' hY'⟩
    have hR'Ag : R'.AgreesOff (ctx'.isHolePos ctx'.hi) := by
      simpa only [R', nG, ← hcIdxsLen] using contExtRel_agreesOff (ctxBase := ctxBase) (cIdxs := cIdxs) hR₀Ag
    have hR'Rich : D.w ψC ≠ 0 → RichOn (ctx'.holeQ ctx'.hi) R' := fun hw' => by
      simpa only [R', nG, ← hcIdxsLen] using contExtRel_richOn (ctxBase := ctxBase) (cIdxs := cIdxs)
        hw' hR₀Refl hTeleEq (hR₀Rich hw') fun c' hc' =>
          ⟨hDwid.symm ▸ (hIdxInD c' (hcIdxsLen ▸ hc')).1, hcIdxsEq c' (hcIdxsLen ▸ hc')⟩
    have hSpineEquiv : ∀ σ σ₀, R₀ σ σ₀ →
        let ρp := consList (pAsBase.map (interp V σ)) σ
        ∀ Y, InTupleSpace (D.w ψC) D.N (D.idx ψC ρp) Y →
          ∀ fs : List V, SpineFit (D.frame ψC ρp Y) (D.fields ψC cD j) fs ↔
            SpineFit (contExtFrame D ψC pAsBase nG idxInD σ Y) nfAs fs := by
      intro σ σ₀ hR₀ ρp Y hY fs
      have h1 := (FieldsEqOn.spineFit_iff hFeqOn (hSatDFrame σ σ₀ hR₀ Y hY) fs).symm
      have h2 := (hTeleAgree σ Y).1 fs
      have h3 := FieldsEqOn.spineFit_iff hFeqB (hSatExt σ σ₀ hR₀ Y hY) fs
      exact h1.trans (h2.trans h3)
    have hSmall : TeleSmallOn V (D.w ψC) R' nfAs := by
      let fExact : (Nat → V) → Nat → V := fun τ =>
        let σ := shiftFrame nG τ
        let ρp := consList (pAsBase.map (interp V σ)) σ
        consList ((List.range D.k).map fun m => τ (nG - 1 - idxInGrp m)) ρp
      have hfExact : ∀ σ Y,
          fExact (contExtFrame D ψC pAsBase nG idxInD σ Y) =
          D.frame ψC (consList (pAsBase.map (interp V σ)) σ) Y := by
        intro σ Y
        have hsh : shiftFrame nG (contExtFrame D ψC pAsBase nG idxInD σ Y) = σ := by
          funext idx; simp only [shiftFrame, contExtFrame]
          rw [consList_get_ge _ σ (idx + nG) (by simp)]
          simp [Nat.add_sub_cancel]
        simp only [fExact, hsh, LfpDatum.frame]
        congr 1
        refine List.map_congr_left fun m hm => ?_
        have hmK : m < D.k := List.mem_range.mp hm
        have hgLt : idxInGrp m < nG := (hIdxInGrp m hmK).1
        simp only [contExtFrame]
        rw [consList_range_map_get _ σ nG (idxInGrp m) hgLt, hIdxInvR m hmK]
      refine TeleSmallOn.of_fieldsOkB_eq fExact ?_ ?_ (hnfLen.trans hfLenD.symm)
      · rintro _ _ ⟨σ, σ', Y, _, hR, hY, _, rfl, rfl⟩ hw'
        rw [hfExact σ Y]
        exact hClause.fieldsOk ψC _ (hR₀Sat σ σ' hR).2.2.2.2.1 hw' Y hY cD (hDwid.symm ▸ hcD) j hj
      · rintro _ _ ⟨σ, σ', Y, _, hR, hY, _, rfl, rfl⟩ i F F' vs hF hF' hsp
        rw [hfExact σ Y] at hsp ⊢
        have hiLt : i < nFj := by
          have : i < nfAs.length := Classical.byContradiction fun hge => by
            rw [List.getElem?_eq_none (by omega)] at hF; exact nomatch hF
          omega
        have hDomSome : ∃ D_B, domAs[i]? = some D_B := by
          have hlt : i < domAs.length := by omega
          exact ⟨domAs[i], List.getElem?_eq_getElem hlt⟩
        have hAbSome : ∃ D_A, (ab.map (·.2.2))[i]? = some D_A := by
          have hlt : i < (ab.map (·.2.2)).length := by simp [habLen]; omega
          exact ⟨(ab.map (·.2.2))[i], List.getElem?_eq_getElem hlt⟩
        obtain ⟨D_B, hDB⟩ := hDomSome
        obtain ⟨D_A, hDA⟩ := hAbSome
        have hvsLen : vs.length = i := by
          have hlen1 := SpineFit.length_eq hsp
          have htakeLen : ((D.fields ψC cD j).take i).length = i := by
            rw [List.length_take]; omega
          omega
        have hspAb : SpineFit (D.frame ψC (consList (pAsBase.map (interp V σ)) σ) Y)
            ((ab.map (·.2.2)).take i) vs := by
          have hFeqTake : FieldsEqOn V (D.params ψC ++ Tys).reverse
              ((ab.map (·.2.2)).take i) ((D.fields ψC cD j).take i) := by
            have go : ∀ (k : Nat) {Δ As Bs : List AnnotTerm},
                FieldsEqOn V Δ As Bs → FieldsEqOn V Δ (As.take k) (Bs.take k) := by
              intro k
              induction k with
              | zero => intro _ _ _ _; trivial
              | succ k ih =>
                intro Δ As Bs h
                cases As with
                | nil => cases Bs with | nil => trivial | cons _ _ => exact h.elim
                | cons A As => cases Bs with | nil => exact h.elim | cons B Bs => exact ⟨h.1, ih h.2⟩
            exact go i hFeqOn
          exact (FieldsEqOn.spineFit_iff hFeqTake (hSatDFrame σ σ' hR Y hY) vs).mpr hsp
        have hspDom : SpineFit (contExtFrame D ψC pAsBase nG idxInD σ Y) (domAs.take i) vs := by
          refine (spineFit_congr_all (by simp [habLen, hdomLen]) (fun idx as hidx has => ?_) vs).mp hspAb
          have hidxLt : idx < i := by simp [habLen] at hidx; omega
          have hgetA : ((ab.map (·.2.2)).take i).getD idx default = (ab.map (·.2.2))[idx]'(by simp [habLen]; omega) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidxLt,
              List.getElem?_eq_getElem (by simp [habLen]; omega : idx < (ab.map (·.2.2)).length)]
          have hgetB : (domAs.take i).getD idx default = domAs[idx]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidxLt,
              List.getElem?_eq_getElem (by omega : idx < domAs.length)]
          rw [hgetA, hgetB]
          exact (hTeleAgree σ Y).2.1 idx _ _
            (List.getElem?_eq_getElem (by simp [habLen]; omega))
            (List.getElem?_eq_getElem (by omega)) as has
        have hEq1 : interp V (consList vs (contExtFrame D ψC pAsBase nG idxInD σ Y)) F =
            interp V (consList vs (contExtFrame D ψC pAsBase nG idxInD σ Y)) D_B :=
          (FieldsEqOn.interp_eq_of_spineFit hFeqB (hSatExt σ σ' hR Y hY) i D_B F vs hDB hF hspDom).symm
        have hEq2 : interp V (consList vs (D.frame ψC (consList (pAsBase.map (interp V σ)) σ) Y)) D_A =
            interp V (consList vs (contExtFrame D ψC pAsBase nG idxInD σ Y)) D_B :=
          (hTeleAgree σ Y).2.1 i D_A D_B hDA hDB vs hvsLen
        have hEq3 : interp V (consList vs (D.frame ψC (consList (pAsBase.map (interp V σ)) σ) Y)) D_A =
            interp V (consList vs (D.frame ψC (consList (pAsBase.map (interp V σ)) σ) Y)) F' :=
          FieldsEqOn.interp_eq_of_spineFit hFeqOn (hSatDFrame σ σ' hR Y hY) i D_A F' vs hDA hF' hspAb
        rw [hEq1, ← hEq2, hEq3]
    let ord : Nat → Bool := fun i => ords.getD i false
    obtain ⟨Af, hTA, hAfAgr, hFagr, hresNb⟩ :=
      ih (ord := ord) hctx'Hi.symm hcov' (fun i _ => by simp [ord])
        (fun p hp => by omega)
        (by simpa only [Nat.add_zero] using hfrCur)
        (by simpa only [Nat.add_zero] using hCCur)
        (fun _ => by simpa only [Nat.add_zero] using hCPCur)
        (by simpa only [Nat.add_zero] using hcura) hgCur
        (by simpa only [Nat.add_zero, hctx'Hi] using hR'Ag)
        (contExtRel_symm hR₀Symm) hR'Dom
        (fun hw' => by simpa only [Nat.add_zero, hctx'Hi] using hR'Rich (hDw.symm ▸ hw'))
        hnfLen (hDw ▸ hSmall)
        (by simpa only [Nat.add_zero, hctx'Hi] using hstepB)
        (by simpa only [Nat.add_zero, hctx'Hi] using hresSpB)
        (by simpa only [Nat.add_zero, hctx'Hi] using hresWsB)
    -- Step 7: build `A` via `teleBound`, extract support via `teleBound_support`, split into `.inl`/`.inr`!
    let A : (Nat → V) → V := fun σ =>
      teleBound (D.w ψC) ord Af 0 nfAs (contExtFrame D ψC pAsBase nG idxInD σ (fun _ => empty))
    have hTAgrFrame : ∀ (σ₁ σ₂ Y₁ Y₂ : Nat → V),
        (∀ i, ctxBase.totalHoles ≤ i → σ₁ i = σ₂ i) →
        TAgr ctx'.totalHoles ord 0
          (contExtFrame D ψC pAsBase nG idxInD σ₁ Y₁)
          (contExtFrame D ψC pAsBase nG idxInD σ₂ Y₂) := by
      intro σ₁ σ₂ Y₁ Y₂ hσ i
      refine ⟨fun hi => by omega, fun hi => ?_⟩
      have htot' : ctx'.totalHoles = ctxBase.totalHoles + nG := by
        rw [PosCtx.totalHoles_pushCont, hcIdxsLen]
      have hge : nG ≤ i := by omega
      unfold contExtFrame
      rw [consList_get_ge _ σ₁ i (by simp; omega), consList_get_ge _ σ₂ i (by simp; omega)]
      simp only [List.length_map, List.length_range]
      exact hσ (i - nG) (by omega)
    refine ⟨A, fun σ _ _ hw' => teleBound_mem hw' ord Af nfAs 0 _,
      fun σ₁ σ₂ hM => teleBound_agr hAfAgr nfAs 0 hFagr _ _ (hTAgrFrame σ₁ σ₂ _ _ hM), ?_⟩
    intro σ σ₀ hR₀ ρp Y hY t ht fs hfit
    let τ := contExtFrame D ψC pAsBase nG idxInD σ Y
    have hR'τ : R' τ τ := ⟨σ, σ, Y, Y, hR₀Refl σ σ₀ hR₀, hY, hY, rfl, rfl⟩
    have hfitNf : SpineFit τ nfAs fs := (hSpineEquiv σ σ₀ hR₀ Y hY fs).mp hfit.2.1
    obtain ⟨B, gOcc, hBsub, hgOcc, hsOcc⟩ :=
      teleBound_support hAfAgr nfAs 0 (ctx'.holeQ ctx'.hi) R' hFagr
        (by simpa only [Nat.add_zero, hctx'Hi] using hTA) τ hR'τ fs hfitNf
    have hBoundEq : teleBound (D.w ψC) ord Af 0 nfAs τ = A σ :=
      teleBound_agr hAfAgr nfAs 0 hFagr _ _ (hTAgrFrame σ σ Y _ fun _ _ => rfl)
    rw [← hDw, hBoundEq] at hBsub
    let g : V → Occ V ⊕ (Nat × V × V) := fun b =>
      let o := gOcc b
      if o.1 < nG then
        let c' := nG - 1 - o.1
        .inr (idxInD c', tupW (D.u (idxInD c') ψC) o.2.1, o.2.2)
      else .inl (o.1 - nG, o.2.1, o.2.2)
    have hItemFwd : ∀ b, b ∈ˢ B →
        ItemIn D.N (fun m => m < D.N)
          (fun s o => Adm (ctxBase.holeQ ctxBase.hi) o ∧ Holds s o)
          (D.idx ψC ρp) σ Y (g b) := by
      intro b hb
      obtain ⟨hAdm, hHold⟩ := hgOcc b hb
      obtain ⟨mm, hmm, hiEq, harEq⟩ := hAdm
      have htot' : ctx'.totalHoles = ctxBase.totalHoles + nG := by
        rw [PosCtx.totalHoles_pushCont, hcIdxsLen]
      rw [htot'] at hmm
      dsimp only [g]
      split
      · rename_i hilt
        have hmInner : ctxBase.totalHoles ≤ mm := by
          rw [hctx'Hi] at hiEq; dsimp only [ctx', PosCtx.pushCont, PosCtx.hi] at hiEq ⊢; omega
        let c' := nG - 1 - (gOcc b).1
        have hc' : c' < nG := by omega
        have hmEq : mm = ctxBase.totalHoles + c' := by
          rw [hctx'Hi] at hiEq; dsimp only [ctx', PosCtx.pushCont, PosCtx.hi] at hiEq ⊢; omega
        have hvsLen : (gOcc b).2.1.length = (D.ids (idxInD c') ψC).length := by
          rw [harEq, hmEq, PosCtx.holeAr_pushCont_add, hcIdxsEq c' hc']
        have hpos : (gOcc b).1 = nG - 1 - c' := by omega
        unfold Holds at hHold
        rw [hpos] at hHold
        dsimp only [τ, contExtFrame] at hHold
        rw [consList_range_map_get _ σ nG c' hc'] at hHold
        unfold LfpDatum.holeVal at hHold
        obtain ⟨hfitVs, hmemY⟩ := (mem_foldl_app_holeFam_iff hvsLen).mp hHold
        have hc'N : idxInD c' < D.N := hDwid.symm ▸ (hIdxInD c' hc').1
        exact ⟨hc'N, hc'N, tupW_mem hfitVs, hmemY⟩
      · rename_i hige
        have hmOuter : mm < ctxBase.totalHoles := by
          rw [hctx'Hi] at hiEq; dsimp only [ctx', PosCtx.pushCont, PosCtx.hi] at hiEq ⊢; omega
        have hposBase : (gOcc b).1 - nG = ctxBase.hi - 1 - (ctxBase.nP + mm) := by
          rw [hctx'Hi] at hiEq; dsimp only [ctx', PosCtx.pushCont, PosCtx.hi] at hiEq ⊢; omega
        have harBase : (gOcc b).2.1.length = ctxBase.holeAr mm := by
          rwa [PosCtx.holeAr_pushCont_lt ctxBase cIdxs hmOuter] at harEq
        refine ⟨⟨mm, hmOuter, hposBase, harBase⟩, ?_⟩
        unfold Holds at hHold ⊢
        dsimp only [τ, contExtFrame] at hHold
        rw [consList_get_ge _ σ (gOcc b).1 (by simp; omega)] at hHold
        simpa only [List.length_map, List.length_range] using hHold
    refine ⟨B, g, hBsub, hItemFwd, fun σ' Y' hR' hY' hItem' => ?_⟩
    let ρp' := consList (pAsBase.map (interp V σ')) σ'
    let τ' := contExtFrame D ψC pAsBase nG idxInD σ' Y'
    have hHold' : ∀ b, b ∈ˢ B → Holds τ' (gOcc b) := by
      intro b hb
      have hIt := hItem' b hb
      obtain ⟨hAdm, hHold⟩ := hgOcc b hb
      obtain ⟨mm, hmm, hiEq, harEq⟩ := hAdm
      have htot' : ctx'.totalHoles = ctxBase.totalHoles + nG := by
        rw [PosCtx.totalHoles_pushCont, hcIdxsLen]
      rw [htot'] at hmm
      dsimp only [g] at hIt
      split at hIt
      · rename_i hilt
        let c' := nG - 1 - (gOcc b).1
        have hc' : c' < nG := by omega
        have hmEq : mm = ctxBase.totalHoles + c' := by
          rw [hctx'Hi] at hiEq; dsimp only [ctx', PosCtx.pushCont, PosCtx.hi] at hiEq ⊢; omega
        have hvsLen : (gOcc b).2.1.length = (D.ids (idxInD c') ψC).length := by
          rw [harEq, hmEq, PosCtx.holeAr_pushCont_add, hcIdxsEq c' hc']
        have hpos : (gOcc b).1 = nG - 1 - c' := by omega
        unfold Holds at hHold ⊢
        rw [hpos] at hHold ⊢
        dsimp only [τ, τ', contExtFrame] at hHold ⊢
        rw [consList_range_map_get _ σ nG c' hc'] at hHold
        rw [consList_range_map_get _ σ' nG c' hc']
        unfold LfpDatum.holeVal at hHold ⊢
        obtain ⟨hfitVs, _⟩ := (mem_foldl_app_holeFam_iff hvsLen).mp hHold
        have hfitVs' : SpineFit ρp' (D.ids (idxInD c') ψC) (gOcc b).2.1 :=
          (spineFit_congr_of_teleOfFields_eq (hTeleEq σ σ' hR' _ (hDwid.symm ▸ (hIdxInD c' hc').1))).mp hfitVs
        exact (mem_foldl_app_holeFam_iff hvsLen).mpr ⟨hfitVs', hIt.2.2.2⟩
      · rename_i hige
        unfold Holds
        dsimp only [τ', contExtFrame]
        rw [consList_get_ge _ σ' (gOcc b).1 (by simp; omega)]
        simpa only [Holds, List.length_map, List.length_range] using hIt.2
    have hfitNf' : SpineFit τ' nfAs fs :=
      hsOcc τ' ⟨σ, σ', Y, Y', hR', hY, hY', rfl, rfl⟩ hHold'
    have hfitD' : SpineFit (D.frame ψC ρp' Y') (D.fields ψC cD j) fs :=
      (hSpineEquiv σ' σ (hR₀Symm σ σ' hR') Y' hY' fs).mpr hfitNf'
    have hfsLen : fs.length = nFj := (SpineFit.length_eq hfitNf').trans hnfLen
    refine ⟨hj, hfitD', fun l hl => ?_⟩
    obtain ⟨e, heGet, heEq⟩ := hfit.2.2 l hl
    refine ⟨e, heGet, ?_⟩
    have hlRes : l < (D.resIdx ψC cD j).length := by rw [hresALen, hresArgsLen]; exact hl
    have heEq' : e = (D.resIdx ψC cD j).getD l default := by
      have heGet' : (D.resIdx ψC cD j)[l]? = some e := heGet
      simp [List.getD_eq_getElem?_getD, heGet']
    rw [heEq'] at heEq ⊢
    rw [hTeleAgree σ' Y' |>.2.2 fs hfsLen l hlRes]
    rw [hTeleAgree σ Y |>.2.2 fs hfsLen l hlRes] at heEq
    have hresMem : resAs.getD l default ∈ resAs := by
      have hl' : l < resAs.length := by rw [hresLen, PosCtx.holeAr_pushCont_add, hcIdxsEq c hc]; exact hl
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl', Option.getD_some]
      exact List.getElem_mem hl'
    have hresEq : interp V (consList fs τ') (resAs.getD l default) =
        interp V (consList fs τ) (resAs.getD l default) := by
      refine interp_congr_noBVar _ (hresNb _ hresMem) fun i hi => ?_
      by_cases hif : i < fs.length
      · exact consList_get_lt fs τ' τ i hif
      · rw [consList_get_ge fs τ' i (by omega), consList_get_ge fs τ i (by omega)]
        refine hR'Ag τ' τ (contExtRel_symm hR₀Symm τ τ' ⟨σ, σ', Y, Y', hR', hY, hY', rfl, rfl⟩)
          (i - fs.length) fun hh => hi ?_
        have hctx'Hi' : (ctxBase.pushCont cIdxs).hi = ctxBase.hi + grpNames.length := hctx'Hi
        dsimp only [PosCtx.isHolePos, ctx'] at hh ⊢
        rw [hctx'Hi'] at hh ⊢
        omega
    rw [hresEq, heEq]

private theorem accCase_nil {w : Nat}
    {ctx : PosCtx md} {base l mm : Nat} {hty : Expr md} {resArgs : List (Expr md)}
    (hmm : mm < ctx.totalHoles) (hlen : resArgs.length = ctx.holeAr mm)
    (hargs : ∀ a ∈ resArgs, exprMemberFree ctx.names a = true ∧ exprNoFvarIn ctx.nP ctx.hi a = true) :
    AccMotiveTele (J := J) m φ w ctx base 0 l (Expr.mkAppN (.fvar (ctx.nP + mm) hty) resArgs)
      [] [] mm resArgs (.nil hmm hlen hargs) := by
  intro ord hbase _ _ _ _ _ _ _ nfAs resAs _ _ _ _ _ _ _ _ hlenN _ _ hresSp hresWs
  subst hbase
  obtain rfl := List.eq_nil_of_length_eq_zero hlenN
  refine ⟨fun _ _ => empty, trivial, fun _ _ _ _ => rfl, fun _ _ hi => by simp at hi, ?_⟩
  have go : ∀ {xs : List (Expr md)} {ys : List AnnotTerm},
      DenoteMetaSpine m.acval env φ (ctx.hi + l + 0) xs ys →
      (∀ x ∈ xs, Expr.WScoped (ctx.hi + l + 0) x) →
      (∀ x ∈ xs, exprNoFvarIn ctx.nP ctx.hi x = true) →
      ∀ y ∈ ys, NoBVar (ctx.isHolePos (ctx.hi + l + 0)) y := by
    intro xs ys hsp
    induction hsp with
    | nil => intro _ _ _ hy; exact nomatch hy
    | cons hx hrest ih =>
      intro hws hno y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact denoteMeta_noBVar_of_noFvarIn m.cval_closed (by omega) hx
          (hws _ (.head _)) (hno _ (.head _))
      · exact ih (fun x hx' => hws x (.tail _ hx'))
          (fun x hx' => hno x (.tail _ hx')) y hy
  exact go hresSp hresWs fun a ha => (hargs a ha).2

private theorem accCase_cons {w : Nat}
    {ctx : PosCtx md} {base nF' l mm : Nat} {dom body domNf : Expr md} {mb : BinderMeta}
    {ord0 : Bool} {ords : List Bool} {restNfs resArgs : List (Expr md)}
    (hfd : PosFieldD J env ctx (base + l) dom domNf)
    (hord : ord0 = true → exprNoFvarIn ctx.nP ctx.hi domNf = true)
    (hu4 : ord0 = false → ∀ nf ∈ restNfs, exprNoFvarIn (base + l) (base + l + 1) nf = true)
    (hrest : PosTeleD J env ctx base nF' (l + 1) (body.instantiate1 (.fvar (base + l) dom))
      ords restNfs mm resArgs)
    (ihF : AccMotiveField m φ w ctx (base + l) dom domNf hfd)
    (ihRest : AccMotiveTele m φ w ctx base nF' (l + 1) (body.instantiate1 (.fvar (base + l) dom))
      ords restNfs mm resArgs hrest) :
    AccMotiveTele m φ w ctx base (nF' + 1) l (.forallE dom body mb) (ord0 :: ords) (domNf :: restNfs)
      mm resArgs (.cons hfd hord hu4 hrest) := by
  intro ord hbase hcov hordEq hu4Prev hfr Δa cura R nfAs resAs
    hC hCP hcur hg hAg hSymm hdom hrich hlenN hsmall hstep hresSp hresWs
  cases nfAs with
    | nil => simp at hlenN
    | cons dnfa nfAsRest =>
      obtain ⟨da, ba, hda, hba, rfl⟩ := denoteMeta_forallE_inv hcur
      have hCDom : CtxOk m φ (base + l) Δa dom :=
        hC.of_subset fun lk hlk => by simp [Expr.fvarLeaves, hlk]
      have hCBody : CtxOk m φ (base + l) Δa body :=
        hC.of_subset fun lk hlk => by simp [Expr.fvarLeaves, hlk]
      have hwsP : Expr.WScoped (base + l) dom ∧ Expr.WScoped (base + l) body := by
        simpa only [Expr.WScoped] using hfr.1
      have hfrDom : Rules.Frame (base + l) dom :=
        ⟨hwsP.1, (Bool.and_eq_true _ _ ▸ hfr.2.1).1,
         fun lk hlk => hfr.2.2 lk (by simp [Expr.fvarLeaves, hlk])⟩
      have hgDom : Rules.Graded V Δa da := fun ρ hρ =>
        ⟨(WellDenoted_pi V ρ _ _ da ba ▸ (hg ρ hρ).1).1,
         (AnnotValid_pi V ρ _ _ da ba ▸ (hg ρ hρ).2).1⟩
      have hgBody : Rules.Graded V (da :: Δa) ba := fun ρ hρ => by
        have h0 : ρ 0 ∈ˢ interp V (fun j => ρ (j + 1)) da := by
          have := hρ 0 da rfl; simpa using this
        have htl : Sat V Δa (fun j => ρ (j + 1)) := Sat_tail hρ
        have hcons : cons (ρ 0) (fun j => ρ (j + 1)) = ρ := by funext i; cases i <;> rfl
        have h1 := (WellDenoted_pi V _ _ _ da ba ▸ (hg _ htl).1).2 (ρ 0) h0
        have h2 := (AnnotValid_pi V _ _ _ da ba ▸ (hg _ htl).2).2.1 (ρ 0) h0
        rw [hcons] at h1 h2
        exact ⟨h1, h2⟩
      have hfrOpen : Rules.Frame (base + (l + 1)) (body.instantiate1 (.fvar (base + l) dom)) := by
        rw [show base + (l + 1) = base + l + 1 by omega]
        refine ⟨hwsP.1.instantiate1 0 hwsP.2,
          Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 (Bool.and_eq_true _ _ ▸ hfr.2.1).2, ?_⟩
        intro lk hlk
        rcases Expr.fvarLeaves_instantiate1 body 0 hlk with hlk' | hlk'
        · exact hfr.2.2 lk (by simp [Expr.fvarLeaves, hlk'])
        · simp only [Expr.fvarLeaves, List.mem_cons] at hlk'
          rcases hlk' with rfl | hlk'
          · exact hfrDom.2.1
          · exact hfr.2.2 lk (by simp [Expr.fvarLeaves, hlk'])
      have hCOpen : CtxOk m φ (base + (l + 1)) (da :: Δa)
          (body.instantiate1 (.fvar (base + l) dom)) := by
        rw [show base + (l + 1) = base + l + 1 by omega]
        exact CtxOk.open hCBody hCDom hda hgDom
      have hCPDom : ctx.sort.isSome = true → CtxOkPrefix m φ (base + l) Δa dom := fun hs =>
        (hCP hs).of_subset fun lk hlk => by simp [Expr.fvarLeaves, hlk]
      have hCPOpen : ctx.sort.isSome = true →
          CtxOkPrefix m φ (base + (l + 1)) (da :: Δa) (body.instantiate1 (.fvar (base + l) dom)) :=
        fun hs => by
          rw [show base + (l + 1) = base + l + 1 by omega]
          exact CtxOkPrefix.open
            ((hCP hs).of_subset fun lk hlk => by simp [Expr.fvarLeaves, hlk])
            (hCPDom hs) hwsP.1 hda hgDom
      have hba' : denoteMeta m.acval env φ (base + (l + 1))
          (body.instantiate1 (.fvar (base + l) dom)) = some ba := by
        rwa [show base + (l + 1) = base + l + 1 by omega]
      -- Step 1: apply `posFieldD_accJ_aux` with mask `tagrMask ctx.totalHoles ord l`
      have hM : ∀ i, ¬ tagrMask ctx.totalHoles ord l i → ctx.isHolePos (base + l) i ∨
          (i < base + l - ctx.hi ∧
            exprNoFvarIn (base + l - 1 - i) (base + l - 1 - i + 1) domNf = true) := by
        intro i hi
        simp only [tagrMask, not_or, not_and, Nat.not_le] at hi
        obtain ⟨h1, hlt⟩ := hi
        by_cases hil : i < l
        · right
          have hfalse : ord (l - 1 - i) = false := by
            cases ho : ord (l - 1 - i)
            · rfl
            · exact absurd ho (h1 hil)
          refine ⟨by omega, ?_⟩
          rw [show base + l - 1 - i = base + (l - 1 - i) by omega]
          exact hu4Prev (l - 1 - i) (by omega) hfalse domNf (.head _)
        · left
          dsimp only [PosCtx.isHolePos, PosCtx.hi] at hlt ⊢
          rw [hbase]; dsimp only [PosCtx.hi]; omega
      obtain ⟨dnfa', A₀, hdnfa', heqDom, hacc₀, _, hsz₀, hinv₀, _⟩ :=
        ihF hcov (by omega) hfrDom hCDom hCPDom hda hgDom
          hAg hSymm hdom hrich hM
      obtain ⟨nf0, nfa0, hst0, hst1, hden0, hfrNf0⟩ := hstep 0 (by omega)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hst0 hst1
      subst hst0; subst hst1
      have hden0' : denoteMeta m.acval env φ (base + l) domNf = some dnfa := by
        simpa using hden0
      have hfrNf0' : Rules.Frame (base + l) domNf := by simpa using hfrNf0
      obtain rfl : dnfa = dnfa' := Option.some.inj (hden0'.symm.trans hdnfa')
      have hsm₀ : ∀ ρ ρ₀, R ρ ρ₀ → SmallAt w (interp V ρ dnfa) := hsmall.1
      -- Step 2: prepare IH premises at `l + 1`, `R.underBoth dnfa`, `da :: Δa`
      have hord0 : ord0 = ord l := by simpa using hordEq 0 (by omega)
      have hordRest : ∀ i, i < nF' → ords.getD i false = ord (l + 1 + i) := by
        intro i hi
        have := hordEq (i + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have hu4Next : ∀ p, p < l + 1 → ord p = false → ∀ nf ∈ restNfs,
          exprNoFvarIn (base + p) (base + p + 1) nf = true := by
        intro p hp hop nf hnf
        by_cases hpl : p < l
        · exact hu4Prev p hpl hop nf (.tail _ hnf)
        · have hpeq : p = l := by omega
          subst hpeq
          exact hu4 (hord0.trans hop) nf hnf
      have hAg' : (R.underBoth dnfa).AgreesOff (ctx.isHolePos (base + (l + 1))) := by
        rw [show base + (l + 1) = base + l + 1 by omega, ← PosCtx.shiftP_isHolePos (by omega)]
        exact hAg.underBoth dnfa
      have hdom' : ∀ σ σ', R.underBoth dnfa σ σ' → Sat V (da :: Δa) σ ∧ Sat V (da :: Δa) σ' := by
        rintro _ _ ⟨x, ρ, ρ', rfl, rfl, hR, hx, hx'⟩
        have h1 : Sat V (dnfa :: Δa) (cons x ρ) := Sat_cons V (hdom ρ ρ' hR).1 hx
        have h2 : Sat V (dnfa :: Δa) (cons x ρ') := Sat_cons V (hdom ρ ρ' hR).2 hx'
        exact ⟨sat_cons_congr (fun σ hσ => (heqDom σ hσ).symm) h1,
               sat_cons_congr (fun σ hσ => (heqDom σ hσ).symm) h2⟩
      have hrich' : w ≠ 0 → RichOn (ctx.holeQ (base + (l + 1))) (R.underBoth dnfa) := by
        intro hw0
        rw [show base + (l + 1) = base + l + 1 by omega, ← PosCtx.shiftQ_holeQ (by omega)]
        refine (hrich hw0).underBoth fun ρ ρ₀ ρ'' hR₀ hR'' hle x hx _ => ?_
        have hU := univ_isTGUniverse (V := V) hw0
        have hxw : SmallAt w x := fun _ => hU.transitive (hsm₀ ρ ρ₀ hR₀ hw0) hx
        exact hacc₀.transfer hR₀ hR'' hle hxw hx
      have hstepRest : ∀ i, i < nF' → ∃ nf nfa,
          restNfs[i]? = some nf ∧ nfAsRest[i]? = some nfa ∧
          denoteMeta m.acval env φ (base + (l + 1) + i) nf = some nfa ∧
          Rules.Frame (base + (l + 1) + i) nf := by
        intro i hi
        obtain ⟨nf, nfa, h1, h2, h3, h4⟩ := hstep (i + 1) (by omega)
        refine ⟨nf, nfa, by simpa using h1, by simpa using h2, ?_, ?_⟩
        · rwa [show base + (l + 1) + i = base + l + (i + 1) by omega]
        · rwa [show base + (l + 1) + i = base + l + (i + 1) by omega]
      obtain ⟨AfRest, hTArest, hAfRest, hFrest, hresNb⟩ :=
        ihRest (ord := ord) hbase hcov hordRest hu4Next hfrOpen hCOpen hCPOpen hba' hgBody
          hAg' (hSymm.underBoth dnfa) hdom' hrich' (by simpa using hlenN) hsmall.2 hstepRest
          (by rwa [show base + (l + 1) + nF' = base + l + (nF' + 1) by omega])
          (by rwa [show base + (l + 1) + nF' = base + l + (nF' + 1) by omega])
      -- Step 3: glue `A₀` at `l` and `AfRest` elsewhere
      let Af : Nat → (Nat → V) → V := fun p => if p = l then A₀ else AfRest p
      refine ⟨Af, ?_, ?_, ?_, ?_⟩
      · refine ⟨by simp only [Af, ↓reduceIte]; exact hacc₀,
          by simp only [Af, ↓reduceIte]; exact hsz₀, hsm₀, ?_⟩
        rw [PosCtx.shiftQ_holeQ (by omega),
          show base + l + 1 = base + (l + 1) by omega]
        exact TeleAccP.congr (Af := AfRest) (Af' := Af)
          (fun p hp => by simp only [Af, show p ≠ l by omega, ↓reduceIte]) hTArest
      · intro p τ τ' htagr
        dsimp only [Af]
        split
        · rename_i hp; subst hp
          exact hinv₀ τ τ' (tagrMask_iff_tagr.mpr htagr)
        · exact hAfRest p τ τ' htagr
      · intro i F hi ho τ τ' htagr
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          simp only [Nat.add_zero] at ho htagr
          have hnoHole : exprNoFvarIn ctx.nP ctx.hi domNf = true := hord (hord0.trans ho)
          have hnb : NoBVar (fun b => ¬ tagrMask ctx.totalHoles ord l b) dnfa := by
            refine noBVar_of_pointwise fun b hb => ?_
            rcases hM b hb with hh | ⟨hlt, hnf⟩
            · have h1 := denoteMeta_noBVar_of_noFvarIn m.cval_closed (by omega)
                hden0' hfrNf0'.1 hnoHole
              exact NoBVar.mono (fun j hj => by subst hj; exact hh) h1
            · have h1 := denoteMeta_noBVar_of_noFvarIn m.cval_closed
                (lo := base + l - 1 - b) (hi := base + l - 1 - b + 1)
                (by omega) hden0' hfrNf0'.1 hnf
              exact NoBVar.mono (fun j hj => by subst hj; exact ⟨by omega, by omega⟩) h1
          exact interp_congr_noBVar dnfa hnb
            (fun i hi => tagrMask_iff_tagr.mpr htagr i (Classical.byContradiction hi))
        | succ i =>
          have h1 := hFrest i F (by simpa using hi)
          rw [show l + 1 + i = l + (i + 1) by omega] at h1
          exact h1 ho τ τ' htagr
      · rwa [show base + l + (nF' + 1) = base + (l + 1) + nF' by omega]

private theorem posFieldD_accJ_aux (hJ : JudgeSoundW J m) {w : Nat}
    {ctx : PosCtx md} {dep : Nat} {e nf : Expr md}
    (hfd : PosFieldD J env ctx dep e nf) :
    AccMotiveField m φ w ctx dep e nf hfd :=
  @PosFieldD.rec md J env
    (AccMotiveField m φ w) (AccMotiveMem m φ w) (AccMotiveCtor m φ w) (AccMotiveTele m φ w)
    (fun hmf hno => accCase_constSelf (J := J) hmf hno)
    (fun hw hmf hno => accCase_const hJ hw hmf hno)
    (fun hw hmf hno hb ih => accCase_pi hJ hw hmf hno hb ih)
    (fun hw hmm hlen hargs => accCase_hole hJ hw hmm hlen hargs)
    (fun hbase hw hfC hneQ hnotMem hneAll husLen hpLen hpArgs hiArgs hsort hnd hgrpEq
        hcIdxsLen hinstLen hiAr hinfFrame hmem ih =>
      accCase_cont hJ hbase hw hfC hneQ hnotMem hneAll husLen hpLen hpArgs hiArgs hsort hnd
        hgrpEq hcIdxsLen hinstLen hiAr hinfFrame hmem ih)
    (fun hfm hlps hinst hstrip hsM hibs hclen hctors ih =>
      accCase_mem hfm hlps hinst hstrip hsM hibs hclen hctors ih)
    (fun hfcj hcrest hinfer hsort htele ih =>
      accCase_ctor hJ hfcj hcrest hinfer hsort htele ih)
    (fun hmm hlen hargs => accCase_nil (J := J) hmm hlen hargs)
    (fun hfd' hord hu4 hrest ihF ihRest => accCase_cons hfd' hord hu4 hrest ihF ihRest)
    ctx dep e nf hfd

private theorem posTeleD_accJ_aux (hJ : JudgeSoundW J m) {w : Nat}
    {ctx : PosCtx md} {base nF l mm : Nat} {cur : Expr md}
    {ords : List Bool} {nfs resArgs : List (Expr md)}
    (ht : PosTeleD J env ctx base nF l cur ords nfs mm resArgs) :
    AccMotiveTele m φ w ctx base nF l cur ords nfs mm resArgs ht :=
  @PosTeleD.rec md J env
    (AccMotiveField m φ w) (AccMotiveMem m φ w) (AccMotiveCtor m φ w) (AccMotiveTele m φ w)
    (fun hmf hno => accCase_constSelf (J := J) hmf hno)
    (fun hw hmf hno => accCase_const hJ hw hmf hno)
    (fun hw hmf hno hb ih => accCase_pi hJ hw hmf hno hb ih)
    (fun hw hmm hlen hargs => accCase_hole hJ hw hmm hlen hargs)
    (fun hbase hw hfC hneQ hnotMem hneAll husLen hpLen hpArgs hiArgs hsort hnd hgrpEq
        hcIdxsLen hinstLen hiAr hinfFrame hmem ih =>
      accCase_cont hJ hbase hw hfC hneQ hnotMem hneAll husLen hpLen hpArgs hiArgs hsort hnd
        hgrpEq hcIdxsLen hinstLen hiAr hinfFrame hmem ih)
    (fun hfm hlps hinst hstrip hsM hibs hclen hctors ih =>
      accCase_mem hfm hlps hinst hstrip hsM hibs hclen hctors ih)
    (fun hfcj hcrest hinfer hsort htele ih =>
      accCase_ctor hJ hfcj hcrest hinfer hsort htele ih)
    (fun hmm hlen hargs => accCase_nil (J := J) hmm hlen hargs)
    (fun hfd' hord hu4 hrest ihF ihRest => accCase_cons hfd' hord hu4 hrest ihF ihRest)
    ctx base nF l cur ords nfs mm resArgs ht

/-! ## Public exports (`posFieldD_accJ`, `posTeleD_accJ`, `ctor_fitAcc_of_posTeleD`, `fitAcc_lfpTuple_fixed`) -/

/-- **Field accessibility theorem (`posFieldD_accJ`)**: every positive field
`PosFieldD J env ctx dep e nf` (including nested containers `.cont`) produces a
bound `A` of universe `w` that makes both `nfa` and `ea` `AccOn` under `R`,
invariant under any mask `M` covering non-hole positions, and satisfying `TypeReg`. -/
theorem posFieldD_accJ (hJ : JudgeSoundW J m) {w : Nat}
    {ctx : PosCtx md} {dep : Nat} {e nf : Expr md}
    (hfd : PosFieldD J env ctx dep e nf)
    (hdep : ctx.hi ≤ dep)
    (hfr : Rules.Frame dep e)
    {Δa : List AnnotTerm} {ea : AnnotTerm}
    (hC : CtxOk m φ dep Δa e)
    (hea : denoteMeta m.acval env φ dep e = some ea)
    (hg : Rules.Graded V Δa ea)
    {R : FrameRel V} {M : Nat → Prop}
    (hAg : R.AgreesOff (ctx.isHolePos dep))
    (hSymm : R.Symm)
    (hdom : ∀ ρ ρ', R ρ ρ' → Sat V Δa ρ ∧ Sat V Δa ρ')
    (hrich : w ≠ 0 → RichOn (ctx.holeQ dep) R)
    (hM : ∀ i, ¬ M i → ctx.isHolePos dep i ∨
      (i < dep - ctx.hi ∧ exprNoFvarIn (dep - 1 - i) (dep - 1 - i + 1) nf = true))
    (hcov : ContCoverAt m ctx φ w := by exact ContCoverAt.none rfl)
    (hCP : ctx.sort.isSome = true → CtxOkPrefix m φ dep Δa e := by intro h; simp at h) :
    ∃ (nfa : AnnotTerm) (A : (Nat → V) → V),
      denoteMeta m.acval env φ dep nf = some nfa ∧
      (∀ ρ : Nat → V, Sat V Δa ρ → interp V ρ ea = interp V ρ nfa) ∧
      AccOn w (ctx.holeQ dep) R A nfa ∧
      AccOn w (ctx.holeQ dep) R A ea ∧
      SizeOn w R A ∧
      InvOn M A ∧
      (w ≠ 0 → TypeReg R nfa) :=
  posFieldD_accJ_aux hJ hfd hcov hdep hfr hC hCP hea hg hAg hSymm hdom hrich hM

/-- **Telescope accessibility theorem (`posTeleD_accJ`)**: every `PosTeleD`
derivation produces per-field bounds `Af` satisfying `TeleAccP`, `TAgr` invariance
for `Af` and ordinary fields, and hole-freeness (`NoBVar`) for result indices. -/
theorem posTeleD_accJ (hJ : JudgeSoundW J m) {w : Nat}
    {ctx : PosCtx md} {ord : Nat → Bool} {nF l mm : Nat} {cur : Expr md}
    {ords : List Bool} {nfs resArgs : List (Expr md)}
    (ht : PosTeleD J env ctx ctx.hi nF l cur ords nfs mm resArgs)
    (hordEq : ∀ i, i < nF → ords.getD i false = ord (l + i))
    (hu4Prev : ∀ p, p < l → ord p = false → ∀ nf ∈ nfs,
      exprNoFvarIn (ctx.hi + p) (ctx.hi + p + 1) nf = true)
    (hfr : Rules.Frame (ctx.hi + l) cur)
    {Δa : List AnnotTerm} {cura : AnnotTerm} {R : FrameRel V}
    {nfAs resAs : List AnnotTerm}
    (hC : CtxOk m φ (ctx.hi + l) Δa cur)
    (hcur : denoteMeta m.acval env φ (ctx.hi + l) cur = some cura)
    (hg : Rules.Graded V Δa cura)
    (hAg : R.AgreesOff (ctx.isHolePos (ctx.hi + l)))
    (hSymm : R.Symm)
    (hdom : ∀ ρ ρ', R ρ ρ' → Sat V Δa ρ ∧ Sat V Δa ρ')
    (hrich : w ≠ 0 → RichOn (ctx.holeQ (ctx.hi + l)) R)
    (hlenN : nfAs.length = nF)
    (hsmall : TeleSmallSat V w Δa nfAs)
    (hstep : ∀ i, i < nF → ∃ nf nfa,
      nfs[i]? = some nf ∧ nfAs[i]? = some nfa ∧
      denoteMeta m.acval env φ (ctx.hi + l + i) nf = some nfa ∧
      Rules.Frame (ctx.hi + l + i) nf)
    (hresSp : DenoteMetaSpine m.acval env φ (ctx.hi + l + nF) resArgs resAs)
    (hresWs : ∀ a ∈ resArgs, Expr.WScoped (ctx.hi + l + nF) a)
    (hcov : ContCoverAt m ctx φ w := by exact ContCoverAt.none rfl)
    (hCP : ctx.sort.isSome = true → CtxOkPrefix m φ (ctx.hi + l) Δa cur := by intro h; simp at h) :
    ∃ (Af : Nat → (Nat → V) → V),
      TeleAccP w Af l (ctx.holeQ (ctx.hi + l)) R nfAs ∧
      (∀ p τ τ', TAgr ctx.totalHoles ord p τ τ' → Af p τ = Af p τ') ∧
      (∀ i F, nfAs[i]? = some F → ord (l + i) = true →
        ∀ τ τ', TAgr ctx.totalHoles ord (l + i) τ τ' → interp V τ F = interp V τ' F) ∧
      (∀ e ∈ resAs, NoBVar (ctx.isHolePos (ctx.hi + l + nF)) e) :=
  posTeleD_accJ_aux hJ ht (ord := ord) rfl hcov hordEq hu4Prev hfr hC hCP hcur hg hAg hSymm hdom hrich
    hlenN (hsmall.toOn hdom) hstep hresSp hresWs

/-- **Per-constructor `FitAcc` from `PosTeleD`**: turns a `PosTeleD` derivation for
constructor `(c, j)` of `D` (including nested containers when `hcov` & `hCP` are
provided) directly into a single uniform bound `A` of universe `D.w φ` carrying
`D.HFits` across tuples in `InTupleSpace`. -/
theorem ctor_fitAcc_of_posTeleD (hJ : JudgeSoundW J m)
    {D : LfpDatum V md} {ρp : Nat → V} {ctx : PosCtx md}
    {c j nF : Nat} {cur : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)}
    {Δh : List AnnotTerm} {cura : AnnotTerm}
    (hk : ctx.totalHoles = D.k) (hkn : D.k ≤ D.N)
    (hids : ∀ mm, mm < D.k → ctx.holeAr mm = (D.ids mm φ).length)
    (ht : PosTeleD J env ctx ctx.hi nF 0 cur ords nfs c resArgs)
    (hfr : Rules.Frame ctx.hi cur)
    (hC : CtxOk m φ ctx.hi Δh cur)
    (hcur : denoteMeta m.acval env φ ctx.hi cur = some cura)
    (hg : Rules.Graded V Δh cura)
    (hdom : ∀ X, InTupleSpace (D.w φ) D.N (D.idx φ ρp) X → Sat V Δh (D.frame φ ρp X))
    (hstep : ∀ i, i < nF → ∃ nf nfa,
      nfs[i]? = some nf ∧ (D.fields φ c j)[i]? = some nfa ∧
      denoteMeta m.acval env φ (ctx.hi + i) nf = some nfa ∧
      Rules.Frame (ctx.hi + i) nf)
    (hlenF : (D.fields φ c j).length = nF)
    (hsmall : TeleSmallSat V (D.w φ) Δh (D.fields φ c j))
    (hresSp : DenoteMetaSpine m.acval env φ (ctx.hi + nF) resArgs (D.resIdx φ c j))
    (hresWs : ∀ a ∈ resArgs, Expr.WScoped (ctx.hi + nF) a)
    (hcov : ContCoverAt m ctx φ (D.w φ) := by exact ContCoverAt.none rfl)
    (hCP : ctx.sort.isSome = true → CtxOkPrefix m φ ctx.hi Δh cur := by intro h; simp at h) :
    ∃ A : V, SmallAt (D.w φ) A ∧
      ∀ X, InTupleSpace (D.w φ) D.N (D.idx φ ρp) X → ∀ (t : V) (fs : List V),
        D.HFits φ ρp X t c j fs → ∃ (B : V) (g : V → Nat × V × V), B ⊆ˢ A ∧
          (∀ b, b ∈ˢ B → InTup D.N (D.idx φ ρp) X (g b)) ∧
          ∀ X', InTupleSpace (D.w φ) D.N (D.idx φ ρp) X' →
            (∀ b, b ∈ˢ B → InTup D.N (D.idx φ ρp) X' (g b)) →
            D.HFits φ ρp X' t c j fs := by
  let R := holeRel D φ ρp
  let ord : Nat → Bool := fun i => ords.getD i false
  have hRdom : ∀ σ σ', R σ σ' → Sat V Δh σ ∧ Sat V Δh σ' := by
    rintro _ _ ⟨X, X', hX, hX', rfl, rfl⟩
    exact ⟨hdom X hX, hdom X' hX'⟩
  obtain ⟨Af, hTA, hAfAgr, hFagr, hresNb⟩ :=
    posTeleD_accJ_aux hJ ht (ord := ord) rfl hcov (fun _ _ => by simp [ord]) (fun _ hp => by omega)
      (by simpa only [Nat.add_zero] using hfr)
      (by simpa only [Nat.add_zero] using hC)
      (fun hs => by simpa only [Nat.add_zero] using hCP hs)
      (by simpa only [Nat.add_zero] using hcur) hg
      (by simpa only [Nat.add_zero] using holeRel_agreesOff D φ ρp hk)
      (holeRel_symm D φ ρp) hRdom
      (fun hw => by simpa only [Nat.add_zero] using holeRel_richOn D φ ρp hw hk hids)
      hlenF (hsmall.toOn hRdom)
      (by simpa only [Nat.add_zero] using hstep)
      (by simpa only [Nat.add_zero] using hresSp)
      (by simpa only [Nat.add_zero] using hresWs)
  let A : V := teleBound (D.w φ) ord Af 0 (D.fields φ c j) (D.frame φ ρp (fun _ => empty))
  refine ⟨A, fun hw => teleBound_mem hw ord Af (D.fields φ c j) 0 _, ?_⟩
  intro X hX t fs hfit
  have hRX : R (D.frame φ ρp X) (D.frame φ ρp X) := ⟨X, X, hX, hX, rfl, rfl⟩
  obtain ⟨B, gOcc, hB, hgOcc, hsOcc⟩ :=
    teleBound_support hAfAgr (D.fields φ c j) 0 (ctx.holeQ ctx.hi) R hFagr
      (by simpa only [Nat.add_zero] using hTA) (D.frame φ ρp X) hRX fs hfit.2.1
  have hAeq : teleBound (D.w φ) ord Af 0 (D.fields φ c j) (D.frame φ ρp X) = A := by
    refine teleBound_agr hAfAgr (D.fields φ c j) 0 hFagr _ _ fun i => ⟨fun hi => by omega, fun hi => ?_⟩
    have hge : D.k ≤ i := by omega
    unfold LfpDatum.frame
    rw [consList_get_ge _ ρp i (by simp; omega), consList_get_ge _ ρp i (by simp; omega)]
    simp only [List.length_map, List.length_range]
  rw [hAeq] at hB
  let g : V → Nat × V × V := fun b =>
    let o := gOcc b
    let mm := D.k - 1 - o.1
    (mm, tupW (D.u mm φ) o.2.1, o.2.2)
  have hInTup : ∀ b, b ∈ˢ B → InTup D.N (D.idx φ ρp) X (g b) := by
    intro b hb
    obtain ⟨⟨mm, hmm, hiEq, harEq⟩, hHold⟩ := hgOcc b hb
    have hmK : mm < D.k := hk ▸ hmm
    have hpos : (gOcc b).1 = D.k - 1 - mm := by
      dsimp only [PosCtx.hi] at hiEq hk; omega
    have hmmEq : D.k - 1 - (gOcc b).1 = mm := by omega
    have hvsLen : (gOcc b).2.1.length = (D.ids mm φ).length := by rw [harEq, hids mm hmK]
    unfold Holds at hHold
    rw [hpos] at hHold
    unfold LfpDatum.frame at hHold
    rw [consList_range_map_get _ ρp D.k mm hmK] at hHold
    unfold LfpDatum.holeVal at hHold
    obtain ⟨hfitVs, hmemX⟩ := (mem_foldl_app_holeFam_iff hvsLen).mp hHold
    dsimp only [g]
    rw [hmmEq]
    exact ⟨by omega, tupW_mem hfitVs, hmemX⟩
  refine ⟨B, g, hB, hInTup, fun X' hX' hIn' => ?_⟩
  have hHold' : ∀ b, b ∈ˢ B → Holds (D.frame φ ρp X') (gOcc b) := by
    intro b hb
    obtain ⟨⟨mm, hmm, hiEq, harEq⟩, hHold⟩ := hgOcc b hb
    have hmK : mm < D.k := hk ▸ hmm
    have hpos : (gOcc b).1 = D.k - 1 - mm := by
      dsimp only [PosCtx.hi] at hiEq hk; omega
    have hmmEq : D.k - 1 - (gOcc b).1 = mm := by omega
    have hvsLen : (gOcc b).2.1.length = (D.ids mm φ).length := by rw [harEq, hids mm hmK]
    have hmemX' := (hIn' b hb).2.2
    dsimp only [g] at hmemX'
    rw [hmmEq] at hmemX'
    unfold Holds at hHold ⊢
    rw [hpos] at hHold ⊢
    unfold LfpDatum.frame at hHold ⊢
    rw [consList_range_map_get _ ρp D.k mm hmK] at hHold ⊢
    unfold LfpDatum.holeVal at hHold ⊢
    obtain ⟨hfitVs, _⟩ := (mem_foldl_app_holeFam_iff hvsLen).mp hHold
    exact (mem_foldl_app_holeFam_iff hvsLen).mpr ⟨hfitVs, hmemX'⟩
  have hfit' := hsOcc (D.frame φ ρp X') ⟨X, X', hX, hX', rfl, rfl⟩ hHold'
  have hfsLen : fs.length = nF := (SpineFit.length_eq hfit').trans hlenF
  refine ⟨hfit.1, hfit', fun l hl => ?_⟩
  obtain ⟨e, heGet, heEq⟩ := hfit.2.2 l hl
  refine ⟨e, heGet, ?_⟩
  have heMem : e ∈ D.resIdx φ c j := List.mem_of_getElem? heGet
  have hresEq : interp V (consList fs (D.frame φ ρp X')) e =
      interp V (consList fs (D.frame φ ρp X)) e := by
    refine interp_congr_noBVar e (hresNb e heMem) fun i hi => ?_
    by_cases hif : i < fs.length
    · exact consList_get_lt fs _ _ i hif
    · rw [consList_get_ge fs _ i (by omega), consList_get_ge fs _ i (by omega)]
      refine holeRel_agreesOff D φ ρp hk _ _ ⟨X', X, hX', hX, rfl, rfl⟩ (i - fs.length) fun hh => hi ?_
      dsimp only [PosCtx.isHolePos] at hh ⊢
      omega
  rw [hresEq, heEq]

/-- Combine per-constructor `FitAcc` bounds across all `c < D.N` and `j < D.nctors c`
into a single block-wide `D.FitAcc ψ ρp A`. -/
theorem fitAcc_of_per_ctor {D : LfpDatum V md} {ψ : LevelParam → Nat} {ρp : Nat → V}
    (hper : ∀ c, c < D.N → ∀ j, j < D.nctors c →
      ∃ A : V, SmallAt (D.w ψ) A ∧
        ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → ∀ (t : V) (fs : List V),
          D.HFits ψ ρp X t c j fs → ∃ (B : V) (g : V → Nat × V × V), B ⊆ˢ A ∧
            (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X (g b)) ∧
            ∀ X', InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X' →
              (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X' (g b)) →
              D.HFits ψ ρp X' t c j fs) :
    ∃ A : V, SmallAt (D.w ψ) A ∧ D.FitAcc ψ ρp A := by
  have foldB : ∀ (n : Nat) (P : Nat → V → Prop),
      (∀ i, i < n → ∃ A : V, SmallAt (D.w ψ) A ∧ P i A) →
      (∀ i A₁ A₂, A₁ ⊆ˢ A₂ → P i A₁ → P i A₂) →
      ∃ A : V, SmallAt (D.w ψ) A ∧ ∀ i, i < n → P i A := by
    intro n P hall hmono
    induction n with
    | zero => exact ⟨empty, fun hw => empty_mem_univ _, fun _ hi => by omega⟩
    | succ n ih =>
      obtain ⟨A₁, hS₁, hP₁⟩ := ih (fun i hi => hall i (by omega))
      obtain ⟨A₂, hS₂, hP₂⟩ := hall n (by omega)
      refine ⟨binUnion A₁ A₂,
        fun hw => (univ_isTGUniverse hw).binUnion_mem (empty_mem_univ _) (hS₁ hw) (hS₂ hw),
        fun i hi => ?_⟩
      by_cases hlt : i < n
      · exact hmono i A₁ (binUnion A₁ A₂) (fun x hx => mem_binUnion.mpr (Or.inl hx)) (hP₁ i hlt)
      · have heq : i = n := by omega
        subst heq
        exact hmono i A₂ (binUnion A₁ A₂) (fun x hx => mem_binUnion.mpr (Or.inr hx)) hP₂
  have hPerComp : ∀ c, c < D.N →
      ∃ A : V, SmallAt (D.w ψ) A ∧
        ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → ∀ (t : V) (j : Nat) (fs : List V),
          D.HFits ψ ρp X t c j fs → ∃ (B : V) (g : V → Nat × V × V), B ⊆ˢ A ∧
            (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X (g b)) ∧
            ∀ X', InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X' →
              (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X' (g b)) →
              D.HFits ψ ρp X' t c j fs := by
    intro c hc
    obtain ⟨A, hS, hall⟩ := foldB (D.nctors c)
      (fun j A => ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → ∀ (t : V) (fs : List V),
        D.HFits ψ ρp X t c j fs → ∃ (B : V) (g : V → Nat × V × V), B ⊆ˢ A ∧
          (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X (g b)) ∧
          ∀ X', InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X' →
            (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X' (g b)) →
            D.HFits ψ ρp X' t c j fs)
      (hper c hc)
      (fun _ A₁ A₂ hsub h X hX t fs hf => by
        obtain ⟨B, g, hB, hg, hs⟩ := h X hX t fs hf
        exact ⟨B, g, Subset.trans hB hsub, hg, hs⟩)
    exact ⟨A, hS, fun X hX t j fs hf => hall j hf.1 X hX t fs hf⟩
  obtain ⟨A, hS, hall⟩ := foldB D.N
    (fun c A => ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → ∀ (t : V) (j : Nat) (fs : List V),
      D.HFits ψ ρp X t c j fs → ∃ (B : V) (g : V → Nat × V × V), B ⊆ˢ A ∧
        (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X (g b)) ∧
        ∀ X', InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X' →
          (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X' (g b)) →
          D.HFits ψ ρp X' t c j fs)
    hPerComp
    (fun _ A₁ A₂ hsub h X hX t j fs hf => by
      obtain ⟨B, g, hB, hg, hs⟩ := h X hX t j fs hf
      exact ⟨B, g, Subset.trans hB hsub, hg, hs⟩)
  exact ⟨A, hS, fun X hX c hc => hall c hc X hX⟩

/-- **From `D.FitAcc` to the full Brouwer-tree fixed point (`lfpTuple_fixed`)**:
monotonicity, closure `(W)` (`AccW.closed`), and componentwise fixed point. -/
theorem fitAcc_lfpTuple_fixed {D : LfpDatum V md} {ψ : LevelParam → Nat} {ρp : Nat → V} {A : V}
    (hSmall : SmallAt (D.w ψ) A) (hFit : D.FitAcc ψ ρp A)
    (hmaps : MapsTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp))
    (hfib : ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → ∀ c, c < D.N →
      ∀ t, t ∈ˢ D.idx ψ ρp c → ∀ x,
        x ∈ˢ app (D.Φ ψ ρp X c) t ↔ ∃ j fs, D.HFits ψ ρp X t c j fs ∧ x = D.inj ψ c j fs) :
    MonoTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp) ∧
    (∃ L, IsClosedTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp) L) ∧
    ∀ c, c < D.N → ∀ t, t ∈ˢ D.idx ψ ρp c →
      app (D.Φ ψ ρp (D.carrier ψ ρp) c) t = app (D.carrier ψ ρp c) t := by
  have hAccW : AccW (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp) := ⟨A, hSmall, hFit.accTuple hfib⟩
  have hmono := hAccW.mono
  have hex := hAccW.closed hmaps
  refine ⟨hmono, hex, fun c hc t _ => ?_⟩
  unfold LfpDatum.carrier
  rw [lfpTuple_eq hex hmono hmaps hc]

end TeleSem

end Ix.Kernel.Model.Uniform
