module

public import IxCK.Kernel.Model.Inductives.Uniform.PosDerivJ
public import IxCK.Kernel.Model.Inductives.Uniform.SetModel
import IxCK.Kernel.Model.CtxOkKit

@[expose] public section

/-!
# Rules-tier constructor telescope accessibility & `LfpDatum.FitAcc` assembly

Bridges `PosTeleD` (over ANY `J : JudgementsW md` satisfying `JudgeSoundW J m`)
directly into `TeleAcc.teleBound_support`, `LfpDatum.FitAcc`, Brouwer-tree
accessibility (`closed_of_acc` at `w ≠ 0`, `closedTuple_zero` at `w = 0`), and
the fixed-point / induction theorems of `LfpTuple`.

Shared by:
* Milestone 1 (`TransferExperiment.lean`, `D13 §7.3` go/no-go experiment), and
* Milestone 2 (`DeclBlockStep.lean`, full uniform block model theorem).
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
    {ctx : PosCtx md} (hk : ctx.k = D.k) :
    (holeRel D ψ ρp).AgreesOff (ctx.isHolePos ctx.hi) := by
  rintro σ σ' ⟨X, X', _, _, rfl, rfl⟩ i hi
  have hge : D.k ≤ i := by
    dsimp only [PosCtx.isHolePos, PosCtx.hi, PosCtx.k] at hi
    dsimp only [PosCtx.k] at hk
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
    {ctx : PosCtx md} (hw : D.w ψ ≠ 0) (hk : ctx.k = D.k)
    (hids : ∀ m, m < D.k → ctx.nIdxs.getD m 0 = (D.ids m ψ).length) :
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
      dsimp only [PosCtx.hi, PosCtx.k] at hk ⊢; omega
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
      dsimp only [PosCtx.hi, PosCtx.k] at hk ⊢; omega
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

/-! ## `PosTeleD` semantic reduction (`posTeleD_redJ`) and accessibility (`posTeleD_accJ`) -/

/-- Every field in the telescope is `SmallAt w` along satisfying prefixes. -/
def TeleSmallSat (V : Type w) [SetTheory V] (w : Nat) :
    List AnnotTerm → List AnnotTerm → Prop
  | _, [] => True
  | Δ, F :: Fs =>
      (∀ ρ : Nat → V, Sat V Δ ρ → SmallAt w (interp V ρ F)) ∧
      TeleSmallSat V w (F :: Δ) Fs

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

theorem TeleAccP.congr {w : Nat} {Af Af' : Nat → (Nat → V) → V} :
    ∀ {l : Nat} {Q : Nat → Nat → Prop} {R : FrameRel V} {Fs : List AnnotTerm},
      (∀ p, l ≤ p → Af p = Af' p) →
      TeleAccP w Af l Q R Fs → TeleAccP w Af' l Q R Fs
  | _, _, _, [], _, _ => trivial
  | l, Q, R, F :: Fs, h, ⟨h1, h2, h3, h4⟩ => by
    rw [h l (Nat.le_refl l)] at h1 h2
    exact ⟨h1, h2, h3, TeleAccP.congr (fun p hp => h p (by omega)) h4⟩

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

/-- **Telescope reduction theorem (`posTeleD_redJ`)**: walking a `PosTeleD`
derivation over ANY `JudgeSoundW J m` produces declared field readings `domAs`,
carried normal-form readings `nfAs` (`FieldsEqOn V Δa domAs nfAs`), and result
index readings `resAs` (`DenoteMetaSpine`), with every carried `nf` framed and
reading to its entry in `nfAs`. -/
theorem posTeleD_redJ (hJ : JudgeSoundW J m) {ctx : PosCtx md} {base : Nat} :
    ∀ {nF j mm : Nat} {cur : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)},
      PosTeleD J env ctx base nF j cur ords nfs mm resArgs →
      Rules.Frame (base + j) cur →
      ∀ {Δa : List AnnotTerm} {cura : AnnotTerm},
        CtxOk m φ (base + j) Δa cur →
        denoteMeta m.acval env φ (base + j) cur = some cura →
        Rules.Graded V Δa cura →
        ∃ (domAs nfAs resAs : List AnnotTerm),
          domAs.length = nF ∧ nfAs.length = nF ∧
          resAs.length = ctx.nIdxs.getD mm 0 ∧
          FieldsEqOn V Δa domAs nfAs ∧
          (∀ i, i < nF → ∃ nf nfa,
            nfs[i]? = some nf ∧ nfAs[i]? = some nfa ∧
            denoteMeta m.acval env φ (base + j + i) nf = some nfa ∧
            Rules.Frame (base + j + i) nf) ∧
          DenoteMetaSpine m.acval env φ (base + j + nF) resArgs resAs ∧
          (∀ a ∈ resArgs, Expr.WScoped (base + j + nF) a) := by
  intro nF j mm cur ords nfs resArgs ht
  induction ht with
  | @nil j mm cur hty resArgs hw hmm hlen hargs =>
    intro hfr Δa cura hC hcur hg
    obtain ⟨hfrW, _, wa, hwa, _, _⟩ := hJ.whnf φ hw hfr hC hcur hg
    obtain ⟨_, as, _, has, rfl⟩ := denoteMeta_mkAppN_inv hwa
    refine ⟨[], [], as, rfl, rfl, ?_, trivial, fun _ hi => by omega, ?_, ?_⟩
    · rw [← denoteMetaSpine_length' has, hlen]
    · simpa using has
    · simpa using wscoped_mkAppN_args' hfrW.1
  | @cons nF j mm cur dom body domNf mb ord ords restNfs resArgs hw hfd hord hu4 hrest ih =>
    intro hfr Δa cura hC hcur hg
    obtain ⟨hfrP, hsubP, pa, hpa, hgP, _⟩ := hJ.whnf φ hw hfr hC hcur hg
    obtain ⟨da, ba, hda, hba, rfl⟩ := denoteMeta_forallE_inv hpa
    have hCP : CtxOk m φ (base + j) Δa (.forallE dom body mb) := hC.of_subset hsubP
    have hCDom : CtxOk m φ (base + j) Δa dom :=
      hCP.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
    have hCBody : CtxOk m φ (base + j) Δa body :=
      hCP.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
    have hwsP : Expr.WScoped (base + j) dom ∧ Expr.WScoped (base + j) body := by
      simpa only [Expr.WScoped] using hfrP.1
    have hfrDom : Rules.Frame (base + j) dom :=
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
    have hfrOpen : Rules.Frame (base + (j + 1)) (body.instantiate1 (.fvar (base + j) dom)) := by
      rw [show base + (j + 1) = base + j + 1 by omega]
      refine ⟨hwsP.1.instantiate1 0 hwsP.2,
        Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 (Bool.and_eq_true _ _ ▸ hfrP.2.1).2, ?_⟩
      intro l hl
      rcases Expr.fvarLeaves_instantiate1 body 0 hl with hl' | hl'
      · exact hfrP.2.2 l (by simp [Expr.fvarLeaves, hl'])
      · simp only [Expr.fvarLeaves, List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact hfrDom.2.1
        · exact hfrP.2.2 l (by simp [Expr.fvarLeaves, hl'])
    have hCOpen : CtxOk m φ (base + (j + 1)) (da :: Δa)
        (body.instantiate1 (.fvar (base + j) dom)) := by
      rw [show base + (j + 1) = base + j + 1 by omega]
      exact CtxOk.open hCBody hCDom hda hgDom
    have hba' : denoteMeta m.acval env φ (base + (j + 1))
        (body.instantiate1 (.fvar (base + j) dom)) = some ba := by
      rwa [show base + (j + 1) = base + j + 1 by omega]
    obtain ⟨hfrNf, _, dnfa, hdnfa, _, heqDom⟩ := posFieldD_redJ hJ hfd hfrDom hCDom hda hgDom
    obtain ⟨domAs, nfAs, resAs, hlenD, hlenN, hlenR, hfeq, hstep, hresSp, hresWs⟩ :=
      ih hfrOpen hCOpen hba' hgBody
    refine ⟨da :: domAs, dnfa :: nfAs, resAs, by simp [hlenD], by simp [hlenN], hlenR,
      ⟨heqDom, hfeq⟩, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨domNf, dnfa, rfl, rfl, by simpa using hdnfa, by simpa using hfrNf⟩
      | succ i =>
        obtain ⟨nf, nfa, h1, h2, h3, h4⟩ := hstep i (by omega)
        refine ⟨nf, nfa, by simpa using h1, by simpa using h2, ?_, ?_⟩
        · rwa [show base + j + (i + 1) = base + (j + 1) + i by omega]
        · rwa [show base + j + (i + 1) = base + (j + 1) + i by omega]
    · rwa [show base + j + (nF + 1) = base + (j + 1) + nF by omega]
    · rwa [show base + j + (nF + 1) = base + (j + 1) + nF by omega]

/-- Helper mask corresponding to `TAgr ctx.k ord l`: positions `< l` that are
ordinary, plus positions `≥ l + ctx.k`. -/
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

/-- **Telescope accessibility theorem (`posTeleD_accJ`)**: walks `PosTeleD`
starting at `base = ctx.hi` and depth `ctx.hi + l`, producing the exact three
ingredients of `TeleAcc.teleBound_support` (`TeleAccP`, `TAgr`-invariance of `Af`,
and `TAgr`-invariance of ordinary fields) together with hole-freeness of `resAs`. -/
theorem posTeleD_accJ (hJ : JudgeSoundW J m) {ctx : PosCtx md} {w : Nat}
    {ord : Nat → Bool} :
    ∀ {nF l mm : Nat} {cur : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)},
      PosTeleD J env ctx ctx.hi nF l cur ords nfs mm resArgs →
      (∀ i, i < nF → ords.getD i false = ord (l + i)) →
      (∀ p, p < l → ord p = false → ∀ nf ∈ nfs,
        exprNoFvarIn (ctx.hi + p) (ctx.hi + p + 1) nf = true) →
      Rules.Frame (ctx.hi + l) cur →
      ∀ {Δa : List AnnotTerm} {cura : AnnotTerm} {R : FrameRel V}
        {nfAs resAs : List AnnotTerm},
        CtxOk m φ (ctx.hi + l) Δa cur →
        denoteMeta m.acval env φ (ctx.hi + l) cur = some cura →
        Rules.Graded V Δa cura →
        R.AgreesOff (ctx.isHolePos (ctx.hi + l)) →
        R.Symm →
        (∀ ρ ρ', R ρ ρ' → Sat V Δa ρ ∧ Sat V Δa ρ') →
        (w ≠ 0 → RichOn (ctx.holeQ (ctx.hi + l)) R) →
        nfAs.length = nF →
        TeleSmallSat V w Δa nfAs →
        (∀ i, i < nF → ∃ nf nfa,
          nfs[i]? = some nf ∧ nfAs[i]? = some nfa ∧
          denoteMeta m.acval env φ (ctx.hi + l + i) nf = some nfa ∧
          Rules.Frame (ctx.hi + l + i) nf) →
        DenoteMetaSpine m.acval env φ (ctx.hi + l + nF) resArgs resAs →
        (∀ a ∈ resArgs, Expr.WScoped (ctx.hi + l + nF) a) →
        ∃ (Af : Nat → (Nat → V) → V),
          TeleAccP w Af l (ctx.holeQ (ctx.hi + l)) R nfAs ∧
          (∀ p τ τ', TAgr ctx.k ord p τ τ' → Af p τ = Af p τ') ∧
          (∀ i F, nfAs[i]? = some F → ord (l + i) = true →
            ∀ τ τ', TAgr ctx.k ord (l + i) τ τ' → interp V τ F = interp V τ' F) ∧
          (∀ e ∈ resAs, NoBVar (ctx.isHolePos (ctx.hi + l + nF)) e) := by
  intro nF l mm cur ords nfs resArgs ht
  induction ht with
  | @nil l mm cur hty resArgs hw hmm hlen hargs =>
    intro _ _ _ Δa cura R nfAs resAs _ _ _ _ _ _ _ hlenN _ _ hresSp hresWs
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
  | @cons nF l mm cur dom body domNf mb ord0 ords restNfs resArgs hw hfd hord hu4 hrest ih =>
    intro hordEq hu4Prev hfr Δa cura R nfAs resAs hC hcur hg hAg hSymm hdom hrich
      hlenN hsmall hstep hresSp hresWs
    cases nfAs with
    | nil => simp at hlenN
    | cons dnfa nfAsRest =>
      obtain ⟨hfrP, hsubP, pa, hpa, hgP, _⟩ := hJ.whnf φ hw hfr hC hcur hg
      obtain ⟨da, ba, hda, hba, rfl⟩ := denoteMeta_forallE_inv hpa
      have hCP : CtxOk m φ (ctx.hi + l) Δa (.forallE dom body mb) := hC.of_subset hsubP
      have hCDom : CtxOk m φ (ctx.hi + l) Δa dom :=
        hCP.of_subset fun lk hlk => by simp [Expr.fvarLeaves, hlk]
      have hCBody : CtxOk m φ (ctx.hi + l) Δa body :=
        hCP.of_subset fun lk hlk => by simp [Expr.fvarLeaves, hlk]
      have hwsP : Expr.WScoped (ctx.hi + l) dom ∧ Expr.WScoped (ctx.hi + l) body := by
        simpa only [Expr.WScoped] using hfrP.1
      have hfrDom : Rules.Frame (ctx.hi + l) dom :=
        ⟨hwsP.1, (Bool.and_eq_true _ _ ▸ hfrP.2.1).1,
         fun lk hlk => hfrP.2.2 lk (by simp [Expr.fvarLeaves, hlk])⟩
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
      have hfrOpen : Rules.Frame (ctx.hi + (l + 1)) (body.instantiate1 (.fvar (ctx.hi + l) dom)) := by
        rw [show ctx.hi + (l + 1) = ctx.hi + l + 1 by omega]
        refine ⟨hwsP.1.instantiate1 0 hwsP.2,
          Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 (Bool.and_eq_true _ _ ▸ hfrP.2.1).2, ?_⟩
        intro lk hlk
        rcases Expr.fvarLeaves_instantiate1 body 0 hlk with hlk' | hlk'
        · exact hfrP.2.2 lk (by simp [Expr.fvarLeaves, hlk'])
        · simp only [Expr.fvarLeaves, List.mem_cons] at hlk'
          rcases hlk' with rfl | hlk'
          · exact hfrDom.2.1
          · exact hfrP.2.2 lk (by simp [Expr.fvarLeaves, hlk'])
      have hCOpen : CtxOk m φ (ctx.hi + (l + 1)) (da :: Δa)
          (body.instantiate1 (.fvar (ctx.hi + l) dom)) := by
        rw [show ctx.hi + (l + 1) = ctx.hi + l + 1 by omega]
        exact CtxOk.open hCBody hCDom hda hgDom
      have hba' : denoteMeta m.acval env φ (ctx.hi + (l + 1))
          (body.instantiate1 (.fvar (ctx.hi + l) dom)) = some ba := by
        rwa [show ctx.hi + (l + 1) = ctx.hi + l + 1 by omega]
      -- Step 1: apply `posFieldD_accJ` with mask `tagrMask ctx.k ord l`
      have hM : ∀ i, ¬ tagrMask ctx.k ord l i → ctx.isHolePos (ctx.hi + l) i ∨
          (i < ctx.hi + l ∧
            exprNoFvarIn (ctx.hi + l - 1 - i) (ctx.hi + l - 1 - i + 1) domNf = true) := by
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
          rw [show ctx.hi + l - 1 - i = ctx.hi + (l - 1 - i) by omega]
          exact hu4Prev (l - 1 - i) (by omega) hfalse domNf (.head _)
        · left
          dsimp only [PosCtx.isHolePos, PosCtx.hi, PosCtx.k] at hlt ⊢
          omega
      obtain ⟨dnfa', A₀, hdnfa', heqDom, hacc₀, _, hsz₀, hinv₀, _⟩ :=
        posFieldD_accJ hJ hfd (by omega) hfrDom hCDom hda hgDom hAg hSymm hdom hrich hM
      obtain ⟨nf0, nfa0, hst0, hst1, hden0, hfrNf0⟩ := hstep 0 (by omega)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hst0 hst1
      subst hst0; subst hst1
      have hden0' : denoteMeta m.acval env φ (ctx.hi + l) domNf = some dnfa := by
        simpa using hden0
      have hfrNf0' : Rules.Frame (ctx.hi + l) domNf := by simpa using hfrNf0
      obtain rfl : dnfa = dnfa' := Option.some.inj (hden0'.symm.trans hdnfa')
      -- `dnfa` is small on `R`
      have hsm₀ : ∀ ρ ρ₀, R ρ ρ₀ → SmallAt w (interp V ρ dnfa) :=
        fun ρ ρ₀ hR => hsmall.1 ρ (hdom ρ ρ₀ hR).1
      -- Step 2: prepare IH premises at `l + 1`, `R.underBoth dnfa`, `da :: Δa`
      have hord0 : ord0 = ord l := by simpa using hordEq 0 (by omega)
      have hordRest : ∀ i, i < nF → ords.getD i false = ord (l + 1 + i) := by
        intro i hi
        have := hordEq (i + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have hu4Next : ∀ p, p < l + 1 → ord p = false → ∀ nf ∈ restNfs,
          exprNoFvarIn (ctx.hi + p) (ctx.hi + p + 1) nf = true := by
        intro p hp hop nf hnf
        by_cases hpl : p < l
        · exact hu4Prev p hpl hop nf (.tail _ hnf)
        · have hpeq : p = l := by omega
          subst hpeq
          exact (hu4 (hord0.trans hop)).2 nf hnf
      have hAg' : (R.underBoth dnfa).AgreesOff (ctx.isHolePos (ctx.hi + (l + 1))) := by
        rw [show ctx.hi + (l + 1) = ctx.hi + l + 1 by omega, ← PosCtx.shiftP_isHolePos (by omega)]
        exact hAg.underBoth dnfa
      have hdom' : ∀ σ σ', R.underBoth dnfa σ σ' → Sat V (da :: Δa) σ ∧ Sat V (da :: Δa) σ' := by
        rintro _ _ ⟨x, ρ, ρ', rfl, rfl, hR, hx, hx'⟩
        have h1 : Sat V (dnfa :: Δa) (cons x ρ) := Sat_cons V (hdom ρ ρ' hR).1 hx
        have h2 : Sat V (dnfa :: Δa) (cons x ρ') := Sat_cons V (hdom ρ ρ' hR).2 hx'
        exact ⟨sat_cons_congr (fun σ hσ => (heqDom σ hσ).symm) h1,
               sat_cons_congr (fun σ hσ => (heqDom σ hσ).symm) h2⟩
      have hrich' : w ≠ 0 → RichOn (ctx.holeQ (ctx.hi + (l + 1))) (R.underBoth dnfa) := by
        intro hw0
        rw [show ctx.hi + (l + 1) = ctx.hi + l + 1 by omega, ← PosCtx.shiftQ_holeQ (by omega)]
        refine (hrich hw0).underBoth fun ρ ρ₀ ρ'' hR₀ hR'' hle x hx _ => ?_
        have hU := univ_isTGUniverse (V := V) hw0
        have hxw : SmallAt w x := fun _ => hU.transitive (hsm₀ ρ ρ₀ hR₀ hw0) hx
        exact hacc₀.transfer hR₀ hR'' hle hxw hx
      have hsmallRest : TeleSmallSat V w (da :: Δa) nfAsRest :=
        TeleSmallSat.of_sat_iff
          (fun ρ => ⟨sat_cons_congr fun σ hσ => (heqDom σ hσ).symm, sat_cons_congr heqDom⟩)
          hsmall.2
      have hstepRest : ∀ i, i < nF → ∃ nf nfa,
          restNfs[i]? = some nf ∧ nfAsRest[i]? = some nfa ∧
          denoteMeta m.acval env φ (ctx.hi + (l + 1) + i) nf = some nfa ∧
          Rules.Frame (ctx.hi + (l + 1) + i) nf := by
        intro i hi
        obtain ⟨nf, nfa, h1, h2, h3, h4⟩ := hstep (i + 1) (by omega)
        refine ⟨nf, nfa, by simpa using h1, by simpa using h2, ?_, ?_⟩
        · rwa [show ctx.hi + (l + 1) + i = ctx.hi + l + (i + 1) by omega]
        · rwa [show ctx.hi + (l + 1) + i = ctx.hi + l + (i + 1) by omega]
      obtain ⟨AfRest, hTArest, hAfRest, hFrest, hresNb⟩ :=
        ih hordRest hu4Next hfrOpen hCOpen hba' hgBody hAg' (hSymm.underBoth dnfa)
          hdom' hrich' (by simpa using hlenN) hsmallRest hstepRest
          (by rwa [show ctx.hi + (l + 1) + nF = ctx.hi + l + (nF + 1) by omega])
          (by rwa [show ctx.hi + (l + 1) + nF = ctx.hi + l + (nF + 1) by omega])
      -- Step 3: glue `A₀` at `l` and `AfRest` elsewhere
      let Af : Nat → (Nat → V) → V := fun p => if p = l then A₀ else AfRest p
      refine ⟨Af, ?_, ?_, ?_, ?_⟩
      · -- `TeleAccP w Af l (ctx.holeQ (ctx.hi + l)) R (dnfa :: nfAsRest)`
        refine ⟨by simp only [Af, if_pos rfl]; exact hacc₀,
          by simp only [Af, if_pos rfl]; exact hsz₀, hsm₀, ?_⟩
        rw [PosCtx.shiftQ_holeQ (by omega),
          show ctx.hi + l + 1 = ctx.hi + (l + 1) by omega]
        exact TeleAccP.congr (Af := AfRest) (Af' := Af)
          (fun p hp => by simp only [Af, if_neg (by omega : p ≠ l)]) hTArest
      · -- `TAgr` invariance of `Af`
        intro p τ τ' htagr
        dsimp only [Af]
        split
        · rename_i hp; subst hp
          exact hinv₀ τ τ' (tagrMask_iff_tagr.mpr htagr)
        · exact hAfRest p τ τ' htagr
      · -- `TAgr` invariance of ordinary fields in `dnfa :: nfAsRest`
        intro i F hi ho τ τ' htagr
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          simp only [Nat.add_zero] at ho htagr
          have hnoHole : exprNoFvarIn ctx.nP ctx.hi domNf = true := hord (hord0.trans ho)
          have hnb : NoBVar (fun b => ¬ tagrMask ctx.k ord l b) dnfa := by
            refine noBVar_of_pointwise fun b hb => ?_
            rcases hM b hb with hh | ⟨hlt, hnf⟩
            · have h1 := denoteMeta_noBVar_of_noFvarIn m.cval_closed (by omega)
                hden0' hfrNf0'.1 hnoHole
              exact NoBVar.mono (fun j hj => by subst hj; exact hh) h1
            · have h1 := denoteMeta_noBVar_of_noFvarIn m.cval_closed
                (lo := ctx.hi + l - 1 - b) (hi := ctx.hi + l - 1 - b + 1)
                (by omega) hden0' hfrNf0'.1 hnf
              exact NoBVar.mono (fun j hj => by subst hj; exact ⟨by omega, by omega⟩) h1
          exact interp_congr_noBVar dnfa hnb
            (fun i hi => tagrMask_iff_tagr.mpr htagr i (Classical.byContradiction hi))
        | succ i =>
          have h1 := hFrest i F (by simpa using hi)
          rw [show l + 1 + i = l + (i + 1) by omega] at h1
          exact h1 ho τ τ' htagr
      · rwa [show ctx.hi + l + (nF + 1) = ctx.hi + (l + 1) + nF by omega]

/-! ## Bridging `posTeleD_accJ` + `teleBound_support` → `LfpDatum.FitAcc` → `lfpTuple_fixed` -/

/-- **Single-constructor `FitAcc` bound**: if constructor `j` of component `c` has
a `PosTeleD` derivation at `l = 0` whose normal-form fields and result indices match
`D.fields ψ c j` and `D.resIdx ψ c j`, then there is a single bound `A_cj ∈ˢ univ (D.w ψ)`
uniform across all `X ∈ InTupleSpace` supporting every `D.HFits ψ ρp X t c j fs`. -/
theorem ctor_fitAcc_of_posTeleD (hJ : JudgeSoundW J m)
    {D : LfpDatum V md} {ψ : LevelParam → Nat} {ρp : Nat → V}
    {ctx : PosCtx md} (hk : ctx.k = D.k) (hkN : D.k ≤ D.N)
    (hids : ∀ mm, mm < D.k → ctx.nIdxs.getD mm 0 = (D.ids mm ψ).length)
    {c j nF mm : Nat} {cur : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)}
    {Δh : List AnnotTerm} {cura : AnnotTerm}
    (ht : PosTeleD J env ctx ctx.hi nF 0 cur ords nfs mm resArgs)
    (hfr : Rules.Frame ctx.hi cur)
    (hC : CtxOk m φ ctx.hi Δh cur)
    (hcur : denoteMeta m.acval env φ ctx.hi cur = some cura)
    (hg : Rules.Graded V Δh cura)
    (hdomH : ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → Sat V Δh (D.frame ψ ρp X))
    (hfields_eq : ∀ i, i < nF → ∃ nf nfa,
      nfs[i]? = some nf ∧ (D.fields ψ c j)[i]? = some nfa ∧
      denoteMeta m.acval env φ (ctx.hi + i) nf = some nfa ∧
      Rules.Frame (ctx.hi + i) nf)
    (hfields_len : (D.fields ψ c j).length = nF)
    (hsmall : TeleSmallSat V (D.w ψ) Δh (D.fields ψ c j))
    (hresSp : DenoteMetaSpine m.acval env φ (ctx.hi + nF) resArgs (D.resIdx ψ c j))
    (hresWs : ∀ a ∈ resArgs, Expr.WScoped (ctx.hi + nF) a) :
    ∃ A : V, SmallAt (D.w ψ) A ∧
      ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → ∀ (t : V) (fs : List V),
        D.HFits ψ ρp X t c j fs → ∃ (B : V) (g : V → Nat × V × V), B ⊆ˢ A ∧
          (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X (g b)) ∧
          ∀ X', InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X' →
            (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X' (g b)) →
            D.HFits ψ ρp X' t c j fs := by
  let ord : Nat → Bool := fun i => ords.getD i false
  have hdomR : ∀ σ σ', holeRel D ψ ρp σ σ' → Sat V Δh σ ∧ Sat V Δh σ' := by
    rintro _ _ ⟨X, X', hX, hX', rfl, rfl⟩
    exact ⟨hdomH X hX, hdomH X' hX'⟩
  have hrichR : D.w ψ ≠ 0 → RichOn (ctx.holeQ ctx.hi) (holeRel D ψ ρp) :=
    fun hw => holeRel_richOn D ψ ρp hw hk hids
  obtain ⟨Af, hTA, hAf, hF, hresNb⟩ :=
    posTeleD_accJ hJ (ord := ord) ht
      (fun i _ => by simp [ord])
      (fun _ hp => by omega)
      (by simpa using hfr) (by simpa using hC) (by simpa using hcur) hg
      (by simpa using holeRel_agreesOff D ψ ρp hk)
      (holeRel_symm D ψ ρp) hdomR (by simpa using hrichR)
      hfields_len hsmall
      (by simpa using hfields_eq)
      (by simpa using hresSp)
      (by simpa using hresWs)
  -- Pick a canonical witness tuple `X₀ ∈ InTupleSpace` (the all-empty family)
  let X₀ : Nat → V := fun c' => graph (fun _ => empty) (D.idx ψ ρp c')
  have hX₀ : InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X₀ := fun c' _ =>
    graph_mem_famSpace fun _ _ => empty_mem_univ (D.w ψ)
  let τ₀ : Nat → V := D.frame ψ ρp X₀
  let A : V := teleBound (D.w ψ) ord Af 0 (D.fields ψ c j) τ₀
  have hAmem : SmallAt (D.w ψ) A :=
    fun hw => teleBound_mem hw ord Af (D.fields ψ c j) 0 τ₀
  refine ⟨A, hAmem, ?_⟩
  intro X hX t fs hfit
  let τ : Nat → V := D.frame ψ ρp X
  have hRτ : holeRel D ψ ρp τ τ := ⟨X, X, hX, hX, rfl, rfl⟩
  have hRX : TAgr ctx.k ord 0 τ τ₀ := by
    intro i
    refine ⟨fun hi => by omega, fun hi => ?_⟩
    have hge : D.k ≤ i := by omega
    unfold τ τ₀ LfpDatum.frame
    rw [consList_get_ge _ ρp i (by simp; omega), consList_get_ge _ ρp i (by simp; omega)]
    simp only [List.length_map, List.length_range]
  have hAeq : teleBound (D.w ψ) ord Af 0 (D.fields ψ c j) τ = A :=
    teleBound_agr hAf (D.fields ψ c j) 0 (by simpa using hF) τ τ₀ hRX
  obtain ⟨B, gOcc, hBsub, hgAdm, hsupp⟩ :=
    teleBound_support hAf (D.fields ψ c j) 0 (ctx.holeQ ctx.hi) (holeRel D ψ ρp)
      (by simpa using hF) (by simpa using hTA) τ hRτ fs hfit.2.1
  rw [hAeq] at hBsub
  -- Translate `Occ V` (`(D.k - 1 - m, as, x)`) into `Nat × V × V` (`(m, tupW (D.u m ψ) as, x)`)
  let gTup : V → Nat × V × V := fun b =>
    let o := gOcc b
    let m' := D.k - 1 - o.1
    (m', tupW (D.u m' ψ) o.2.1, o.2.2)
  have hgIn : ∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X (gTup b) := by
    intro b hb
    obtain ⟨hAdm, hHold⟩ := hgAdm b hb
    obtain ⟨m', hm', hpos, hlen⟩ := hAdm
    have hmD : m' < D.k := hk ▸ hm'
    have hpos' : (gOcc b).1 = D.k - 1 - m' := by
      dsimp only [PosCtx.hi, PosCtx.k] at hk hpos; omega
    have hm_rec : D.k - 1 - (gOcc b).1 = m' := by omega
    have halen : (gOcc b).2.1.length = (D.ids m' ψ).length := by rw [hlen, hids m' hmD]
    unfold Holds at hHold
    rw [hpos'] at hHold
    dsimp only [τ] at hHold
    unfold LfpDatum.frame at hHold
    rw [consList_range_map_get _ ρp D.k m' hmD] at hHold
    unfold LfpDatum.holeVal at hHold
    obtain ⟨hsp, hmem⟩ := (mem_foldl_app_holeFam_iff halen).mp hHold
    dsimp only [gTup, InTup]
    rw [hm_rec]
    exact ⟨by omega, tupW_mem hsp, hmem⟩
  refine ⟨B, gTup, hBsub, hgIn, ?_⟩
  intro X' hX' hgX'
  have hHolds' : ∀ b, b ∈ˢ B → Holds (D.frame ψ ρp X') (gOcc b) := by
    intro b hb
    obtain ⟨hAdm, hHold⟩ := hgAdm b hb
    obtain ⟨m', hm', hpos, hlen⟩ := hAdm
    have hmD : m' < D.k := hk ▸ hm'
    have hpos' : (gOcc b).1 = D.k - 1 - m' := by
      dsimp only [PosCtx.hi, PosCtx.k] at hk hpos; omega
    have hm_rec : D.k - 1 - (gOcc b).1 = m' := by omega
    have halen : (gOcc b).2.1.length = (D.ids m' ψ).length := by rw [hlen, hids m' hmD]
    -- Extract `SpineFit` from `hHold` at `X`, and `x ∈ˢ app (X' m') (tupW ...)` from `hgX'`!
    unfold Holds at hHold ⊢
    rw [hpos'] at hHold ⊢
    dsimp only [τ] at hHold
    unfold LfpDatum.frame at hHold ⊢
    rw [consList_range_map_get _ ρp D.k m' hmD] at hHold ⊢
    unfold LfpDatum.holeVal at hHold ⊢
    obtain ⟨hsp, _⟩ := (mem_foldl_app_holeFam_iff halen).mp hHold
    have hIn' := hgX' b hb
    dsimp only [gTup, InTup] at hIn'
    rw [hm_rec] at hIn'
    exact (mem_foldl_app_holeFam_iff halen).mpr ⟨hsp, hIn'.2.2⟩
  -- `SpineFit` transfers via `hsupp`; `resIdx` transfers because every `e ∈ D.resIdx ψ c j` is hole-free!
  refine ⟨hfit.1, hsupp (D.frame ψ ρp X') ⟨X, X', hX, hX', rfl, rfl⟩ hHolds', ?_⟩
  intro l hl
  obtain ⟨e, he, hval⟩ := hfit.2.2 l hl
  refine ⟨e, he, ?_⟩
  have heMem : e ∈ D.resIdx ψ c j := List.mem_of_getElem? he
  have hnbE : NoBVar (ctx.isHolePos (ctx.hi + nF)) e := by
    simpa using hresNb e heMem
  have hfslen : fs.length = nF := by
    have := hfit.2.1.length_eq
    omega
  have hag : AgreeOff (ctx.isHolePos (ctx.hi + nF))
      (consList fs (D.frame ψ ρp X')) (consList fs (D.frame ψ ρp X)) := by
    intro idx hnot
    by_cases hlt : idx < nF
    · -- Below `nF`: both `consList fs` read the same element of `fs`!
      have go : ∀ (xs : List V) (σ₁ σ₂ : Nat → V) (k : Nat), k < xs.length →
          consList xs σ₁ k = consList xs σ₂ k := by
        intro xs
        induction xs with
        | nil => intro _ _ _ hk'; simp at hk'
        | cons x xs ih =>
          intro σ₁ σ₂ k hk'
          simp only [consList]
          by_cases hkl : k < xs.length
          · exact ih _ _ k hkl
          · have hkeq : k = xs.length := by simp at hk'; omega
            subst hkeq
            rw [consList_get_ge xs (cons x σ₁) xs.length (Nat.le_refl _),
                consList_get_ge xs (cons x σ₂) xs.length (Nat.le_refl _)]
            simp
      exact go fs _ _ idx (by omega)
    · -- Above `nF`: not in hole range `[nF, nF + D.k)`, so `idx ≥ nF + D.k`
      have hge : nF + D.k ≤ idx := by
        dsimp only [PosCtx.isHolePos, PosCtx.hi, PosCtx.k] at hnot hk
        omega
      rw [consList_get_ge fs _ idx (by omega), consList_get_ge fs _ idx (by omega)]
      unfold LfpDatum.frame
      rw [consList_get_ge _ ρp (idx - fs.length) (by simp; omega),
          consList_get_ge _ ρp (idx - fs.length) (by simp; omega)]
      simp only [List.length_map, List.length_range]
  rw [interp_congr_noBVar e hnbE hag, hval]

/-- **Combine per-constructor bounds into a single `D.FitAcc ψ ρp A` bound with `SmallAt (D.w ψ) A`.** -/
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
  have union_small : ∀ (a b : V), SmallAt (D.w ψ) a → SmallAt (D.w ψ) b →
      SmallAt (D.w ψ) (binUnion a b) := by
    intro a b ha hb hw
    exact (univ_isTGUniverse hw).binUnion_mem (empty_mem_univ (D.w ψ)) (ha hw) (hb hw)
  have fold_bounds : ∀ (n : Nat) (P : Nat → V → Prop),
      (∀ i, i < n → ∃ A, SmallAt (D.w ψ) A ∧ P i A) →
      (∀ i A₁ A₂, A₁ ⊆ˢ A₂ → P i A₁ → P i A₂) →
      ∃ A, SmallAt (D.w ψ) A ∧ ∀ i, i < n → P i A := by
    intro n
    induction n with
    | zero =>
      intro P _ _
      exact ⟨empty, SmallAt.of_mem (empty_mem_univ (D.w ψ)), fun _ hi => by omega⟩
    | succ n ih =>
      intro P hall hmono
      obtain ⟨A₁, hA₁, hP₁⟩ := ih P (fun i hi => hall i (by omega)) hmono
      obtain ⟨A₂, hA₂, hP₂⟩ := hall n (by omega)
      refine ⟨binUnion A₁ A₂, union_small A₁ A₂ hA₁ hA₂, fun i hi => ?_⟩
      by_cases hlt : i < n
      · exact hmono i A₁ (binUnion A₁ A₂) (fun x hx => mem_binUnion.mpr (Or.inl hx)) (hP₁ i hlt)
      · have heq : i = n := by omega
        subst heq
        exact hmono i A₂ (binUnion A₁ A₂) (fun x hx => mem_binUnion.mpr (Or.inr hx)) hP₂
  let Q (c j : Nat) (A : V) : Prop :=
    ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → ∀ (t : V) (fs : List V),
      D.HFits ψ ρp X t c j fs → ∃ (B : V) (g : V → Nat × V × V), B ⊆ˢ A ∧
        (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X (g b)) ∧
        ∀ X', InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X' →
          (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ρp) X' (g b)) →
          D.HFits ψ ρp X' t c j fs
  have hQmono : ∀ c j A₁ A₂, A₁ ⊆ˢ A₂ → Q c j A₁ → Q c j A₂ := by
    intro c j A₁ A₂ hsub hQ X hX t fs hfit
    obtain ⟨B, g, hBA, hg, hs⟩ := hQ X hX t fs hfit
    exact ⟨B, g, fun b hb => hsub _ (hBA b hb), hg, hs⟩
  have hperC : ∀ c, c < D.N → ∃ A, SmallAt (D.w ψ) A ∧ ∀ j, j < D.nctors c → Q c j A :=
    fun c hc => fold_bounds (D.nctors c) (Q c) (hper c hc) (hQmono c)
  obtain ⟨A, hA, hTall⟩ := fold_bounds D.N (fun c A => ∀ j, j < D.nctors c → Q c j A)
    hperC (fun c A₁ A₂ hsub h j hj => hQmono c j A₁ A₂ hsub (h j hj))
  exact ⟨A, hA, fun X hX c hc t j fs hfit => hTall c hc j hfit.1 X hX t fs hfit⟩

/-- **Closure & least fixed point from `FitAcc` (`closed_of_acc` at `w ≠ 0`, `closedTuple_zero` at `w = 0`)**:
completes the entire `PosTeleD` → `FitAcc` → `AccTuple` → Brouwer-tree closure → `lfpTuple_fixed` pipeline! -/
theorem fitAcc_lfpTuple_fixed {D : LfpDatum V md} {ψ : LevelParam → Nat} {ρp : Nat → V} {A : V}
    (hA : SmallAt (D.w ψ) A)
    (hfit : D.FitAcc ψ ρp A)
    (hmaps : MapsTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp))
    (hfib : ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → ∀ c, c < D.N →
      ∀ t, t ∈ˢ D.idx ψ ρp c → ∀ x,
        x ∈ˢ app (D.Φ ψ ρp X c) t ↔ ∃ j fs, D.HFits ψ ρp X t c j fs ∧ x = D.inj ψ c j fs) :
    MonoTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp) ∧
    (∃ L, IsClosedTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp) L) ∧
    (∀ c, c < D.N → ∀ t, t ∈ˢ D.idx ψ ρp c →
      app (D.Φ ψ ρp (D.carrier ψ ρp) c) t = app (D.carrier ψ ρp c) t) := by
  have hacc : AccTuple (D.w ψ) D.N (D.idx ψ ρp) D.N (D.idx ψ ρp) (D.Φ ψ ρp) A :=
    hfit.accTuple hfib
  have hmono : MonoTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp) := hacc.monoTuple
  have hex : ∃ L, IsClosedTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp) L := by
    rcases Nat.eq_zero_or_pos (D.w ψ) with hw0 | hpos
    · rw [hw0] at hmaps ⊢
      exact closedTuple_zero hmaps
    · have hne : D.w ψ ≠ 0 := Nat.ne_of_gt hpos
      exact closed_of_acc hne (hA hne) hmaps hacc
  exact ⟨hmono, hex, fun c hc t ht => app_lfpTuple_eq hex hmono hmaps hc ht⟩

end TeleSem

end Ix.Kernel.Model.Uniform
