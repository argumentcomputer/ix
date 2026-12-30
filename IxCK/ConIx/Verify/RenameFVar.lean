module

public import IxCK.ConIx.ScopedFVar
public import IxCK.ConIx.Verify.EpochTable
public import IxCK.ConIx.Verify.BVarMask
public import IxCK.Kernel.Rules.Transport
public import IxCK.Kernel.Rules.Derived
public import IxCK.Kernel.Rules.Annot
public import IxCK.Kernel.Verify.PropWhen
public import IxCK.Kernel.Verify.StrLitExpr
import all IxCK.Kernel.Verify.Level

public section

/-!
# Soundness of Scoped Canonical `fvar` Reuse & Renaming Invariance (`IxCK.ConIx.Verify.RenameFVar`)

Machine-checked soundness proofs for Module 4 of `ConIx-KHM` (`Ix 0.6.0` "Bourbaki"):
1. Exact agreement of `ScopedFVarTable.renFVarExpr` with `Ix.Kernel.Expr.renFV`, plus
   `OccFVarExpr` / `FVarsIn` / `FVarsOrdered` algebra and `ApartPred` partial injectivity.
2. Full `ScopeValid` & `ActiveChainExact` preservation for `ScopedFVarTable.{empty,
   clearStamps, resetSession, resetActiveDepth, closeBinder, openBinder, openLetBinder}`,
   exact binary-search soundness of `activeIndexOf`, `fromSeqRenaming` ↔ `toSeqRenaming`
   bijection, session-invariant `canonDepth`, and `fromSeqRenaming_transport` into full
   `Ix.Kernel.Rules.Transport`.
3. Checker-fragment inductive `KhmRules` (`KhmRed`, `KhmDefEq`, `KhmInfer`, `KhmCerts`,
   `KhmDefEqList`) with 1-line `.toRules` embeddings into `Ix.Kernel.Rules`, environment
   weakening (`EnvExt`), **`PartialShift` bidirectional renaming invariance** (working
   BOTH upward AND downward, including `d₂ = 0` and cache lifting/lowering!), and
   **`LevelEquivExpr` congruence** (bridging simplified levels from `Arena.mkLvlMax`/`mkLvlIMax`).
4. **Two-renaming invariance theorems** (`khmRed_renFVar_two`, `khmInfer_renFVar_two`,
   `khmDefEq_renFVar_two`, and `red_renFVar_two`, `infer_renFVar_two`, `defEq_renFVar_two`)!
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.ConIx.ScopedFVarTable
open Ix.Kernel (Env Expr Key Level LevelParam Literal BinderMeta ConstantInfo ConstantVal
  RecRule ProjEntry PropWhen EnvExt StoreClosed unfoldDefinition natLitSupported
  strLitSupported natOpStored natOpResult natLitToConstructor strLitToConstructor
  rawNatLit? isProofFast isUnitLikeTy typeSortPW proofPW headProofPW headTypePW
  residualPW piResidual recFireComparands natName stringName natZeroName natSuccName natPredName)
open Ix.Kernel.Rules (Red Infer DefEq Certs DefEqList Grade Transport FireSem natBinOpNames
  natAddTyOk natAddLit natOffsetOf natOffsetAdd natOffsetStep)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## 1. `renFVarExpr` = `Expr.renFV`, `OccFVarExpr`, `FVarsIn`, & `FVarsOrdered` -/

theorem renFVarExpr_eq_renFV {md : Ix.Kernel.Mode} (ρ : Nat → Nat) (e : Expr md) :
    renFVarExpr ρ e = e.renFV ρ := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => rfl
  | fvar _ _ ih => simp [renFVarExpr, Expr.renFV, ih]
  | app _ _ ih1 ih2 => simp [renFVarExpr, Expr.renFV, ih1, ih2]
  | lam _ _ _ ih1 ih2 => simp [renFVarExpr, Expr.renFV, ih1, ih2]
  | forallE _ _ _ ih1 ih2 => simp [renFVarExpr, Expr.renFV, ih1, ih2]
  | letE _ _ _ _ ih1 ih2 ih3 => simp [renFVarExpr, Expr.renFV, ih1, ih2, ih3]
  | proj _ _ _ ih => simp [renFVarExpr, Expr.renFV, ih]

theorem renFV_comp {md : Ix.Kernel.Mode} (ρ₁ ρ₂ : Nat → Nat) (e : Expr md) :
    (e.renFV ρ₁).renFV ρ₂ = e.renFV (fun i => ρ₂ (ρ₁ i)) := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => rfl
  | fvar _ _ ih => simp [Expr.renFV, ih]
  | app _ _ ih1 ih2 => simp [Expr.renFV, ih1, ih2]
  | lam _ _ _ ih1 ih2 => simp [Expr.renFV, ih1, ih2]
  | forallE _ _ _ ih1 ih2 => simp [Expr.renFV, ih1, ih2]
  | letE _ _ _ _ ih1 ih2 ih3 => simp [Expr.renFV, ih1, ih2, ih3]
  | proj _ _ _ ih => simp [Expr.renFV, ih]

theorem renFV_congr_occ {md : Ix.Kernel.Mode} {ρ₁ ρ₂ : Nat → Nat} {e : Expr md} :
    (∀ i, OccFVarExpr e i → ρ₁ i = ρ₂ i) → e.renFV ρ₁ = e.renFV ρ₂ := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar idx ty ih =>
    intro h; simp only [Expr.renFV]
    rw [h idx (Or.inl rfl), ih (fun i hi => h i (Or.inr hi))]
  | app f a ihf iha =>
    intro h; simp only [Expr.renFV]
    rw [ihf (fun i hi => h i (Or.inl hi)), iha (fun i hi => h i (Or.inr hi))]
  | lam ty b _ iht ihb =>
    intro h; simp only [Expr.renFV]
    rw [iht (fun i hi => h i (Or.inl hi)), ihb (fun i hi => h i (Or.inr hi))]
  | forallE ty b _ iht ihb =>
    intro h; simp only [Expr.renFV]
    rw [iht (fun i hi => h i (Or.inl hi)), ihb (fun i hi => h i (Or.inr hi))]
  | letE ty v b _ iht ihv ihb =>
    intro h; simp only [Expr.renFV]
    rw [iht (fun i hi => h i (Or.inl hi)),
        ihv (fun i hi => h i (Or.inr (Or.inl hi))),
        ihb (fun i hi => h i (Or.inr (Or.inr hi)))]
  | proj _ _ _ ih =>
    intro h; simp only [Expr.renFV]
    rw [ih (fun i hi => h i hi)]

/-- All free variables occurring anywhere in `e` satisfy `S`. -/
@[expose] def FVarsIn {md : Ix.Kernel.Mode} (S : Nat → Prop) (e : Expr md) : Prop :=
  ∀ i : Nat, OccFVarExpr e i → S i

theorem fVarsIn_mono {md : Ix.Kernel.Mode} {S₁ S₂ : Nat → Prop}
    (hm : ∀ i, S₁ i → S₂ i) {e : Expr md} (h : FVarsIn S₁ e) : FVarsIn S₂ e :=
  fun i hi => hm i (h i hi)

theorem fVarsIn_of_not_hasFvar {md : Ix.Kernel.Mode} (S : Nat → Prop) {e : Expr md} :
    e.hasFvar = false → FVarsIn S e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _ h; exact False.elim h
  | fvar _ _ _ => intro hf; simp [Expr.hasFvar] at hf
  | app _ _ ih1 ih2 =>
    intro hf; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    intro i hi; rcases hi with h | h; exact ih1 hf.1 i h; exact ih2 hf.2 i h
  | lam _ _ _ ih1 ih2 =>
    intro hf; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    intro i hi; rcases hi with h | h; exact ih1 hf.1 i h; exact ih2 hf.2 i h
  | forallE _ _ _ ih1 ih2 =>
    intro hf; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    intro i hi; rcases hi with h | h; exact ih1 hf.1 i h; exact ih2 hf.2 i h
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro hf; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    intro i hi; rcases hi with h | h | h
    · exact ih1 hf.1.1 i h
    · exact ih2 hf.1.2 i h
    · exact ih3 hf.2 i h
  | proj _ _ _ ih => intro hf; exact ih hf

/-- Telescope-ordered free-variable scoping: every `.fvar i ty` in `e` satisfies `S i`,
and every free variable occurring inside `ty` satisfies `S j ∧ j < i`.
Preserved across `abstract1 d`, `instantiate1`, `instantiateList`, `unfoldDefinition`,
and every `KhmRules` derivation! -/
@[expose] def FVarsOrdered {md : Ix.Kernel.Mode} (S : Nat → Prop) : Expr md → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar i ty => S i ∧ FVarsOrdered (fun j => S j ∧ j < i) ty
  | .app f a => FVarsOrdered S f ∧ FVarsOrdered S a
  | .lam ty b _ | .forallE ty b _ => FVarsOrdered S ty ∧ FVarsOrdered S b
  | .letE ty v b _ => FVarsOrdered S ty ∧ FVarsOrdered S v ∧ FVarsOrdered S b
  | .proj _ _ e => FVarsOrdered S e

theorem fVarsOrdered_mono {md : Ix.Kernel.Mode} {e : Expr md} :
    ∀ {S₁ S₂ : Nat → Prop}, (∀ i, S₁ i → S₂ i) → FVarsOrdered S₁ e → FVarsOrdered S₂ e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _ _ _; trivial
  | fvar i _ ih =>
    intro _ _ hm ⟨h1, h2⟩
    exact ⟨hm i h1, ih (fun j ⟨hj1, hj2⟩ => ⟨hm j hj1, hj2⟩) h2⟩
  | app _ _ ih1 ih2 => intro _ _ hm ⟨h1, h2⟩; exact ⟨ih1 hm h1, ih2 hm h2⟩
  | lam _ _ _ ih1 ih2 => intro _ _ hm ⟨h1, h2⟩; exact ⟨ih1 hm h1, ih2 hm h2⟩
  | forallE _ _ _ ih1 ih2 => intro _ _ hm ⟨h1, h2⟩; exact ⟨ih1 hm h1, ih2 hm h2⟩
  | letE _ _ _ _ ih1 ih2 ih3 => intro _ _ hm ⟨h1, h2, h3⟩; exact ⟨ih1 hm h1, ih2 hm h2, ih3 hm h3⟩
  | proj _ _ _ ih => intro _ _ hm h; exact ih hm h

theorem fVarsOrdered_to_fVarsIn {md : Ix.Kernel.Mode} {e : Expr md} :
    ∀ {S : Nat → Prop}, FVarsOrdered S e → FVarsIn S e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _ _ h; exact False.elim h
  | fvar _ _ ih =>
    intro _ ⟨h1, h2⟩ j hj
    rcases hj with rfl | hj
    · exact h1
    · exact (ih h2 j hj).1
  | app _ _ ih1 ih2 =>
    intro _ ⟨h1, h2⟩ j hj; rcases hj with hj | hj; exact ih1 h1 j hj; exact ih2 h2 j hj
  | lam _ _ _ ih1 ih2 =>
    intro _ ⟨h1, h2⟩ j hj; rcases hj with hj | hj; exact ih1 h1 j hj; exact ih2 h2 j hj
  | forallE _ _ _ ih1 ih2 =>
    intro _ ⟨h1, h2⟩ j hj; rcases hj with hj | hj; exact ih1 h1 j hj; exact ih2 h2 j hj
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro _ ⟨h1, h2, h3⟩ j hj; rcases hj with hj | hj | hj
    · exact ih1 h1 j hj
    · exact ih2 h2 j hj
    · exact ih3 h3 j hj
  | proj _ _ _ ih => intro _ h; exact ih h

theorem fVarsOrdered_of_not_hasFvar {md : Ix.Kernel.Mode} (S : Nat → Prop) {e : Expr md} :
    e.hasFvar = false → FVarsOrdered S e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial
  | fvar _ _ _ => intro hf; simp [Expr.hasFvar] at hf
  | app _ _ ih1 ih2 =>
    intro hf; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf; exact ⟨ih1 hf.1, ih2 hf.2⟩
  | lam _ _ _ ih1 ih2 =>
    intro hf; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf; exact ⟨ih1 hf.1, ih2 hf.2⟩
  | forallE _ _ _ ih1 ih2 =>
    intro hf; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf; exact ⟨ih1 hf.1, ih2 hf.2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro hf; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    exact ⟨ih1 hf.1.1, ih2 hf.1.2, ih3 hf.2⟩
  | proj _ _ _ ih => intro hf; exact ih hf

theorem hasFvar_instantiateLevelParams {md : Ix.Kernel.Mode}
    (ks : List LevelParam) (us : List Level) {e : Expr md} :
    e.hasFvar = false → (e.instantiateLevelParams ks us).hasFvar = false := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar _ _ _ => intro h; simp [Expr.hasFvar] at h
  | app _ _ ih1 ih2 =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiateLevelParams, Expr.hasFvar, ih1 h.1, ih2 h.2]
  | lam _ _ _ ih1 ih2 =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiateLevelParams, Expr.hasFvar, ih1 h.1, ih2 h.2]
  | forallE _ _ _ ih1 ih2 =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiateLevelParams, Expr.hasFvar, ih1 h.1, ih2 h.2]
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiateLevelParams, Expr.hasFvar, ih1 h.1.1, ih2 h.1.2, ih3 h.2]
  | proj _ _ _ ih => intro h; exact ih h

theorem fVarsOrdered_instantiateLevelParams {md : Ix.Kernel.Mode}
    (ks : List LevelParam) (us : List Level) {e : Expr md} :
    ∀ {S : Nat → Prop}, FVarsOrdered S e → FVarsOrdered S (e.instantiateLevelParams ks us) := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _; trivial
  | fvar _ _ ih => intro _ ⟨h1, h2⟩; exact ⟨h1, ih h2⟩
  | app _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | lam _ _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | forallE _ _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ _ ih1 ih2 ih3 => intro _ ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj _ _ _ ih => intro _ h; exact ih h

theorem fVarsOrdered_instantiate1 {md : Ix.Kernel.Mode} {S : Nat → Prop} {v : Expr md}
    (hv : FVarsOrdered S v) {e : Expr md} :
    ∀ (k : Nat), FVarsOrdered S e → FVarsOrdered S (e.instantiate1 v k) := by
  induction e with
  | bvar _ =>
    intro k _; unfold Expr.instantiate1; split
    · exact hv
    · split <;> trivial
  | fvar _ _ _ => intro _ h; exact h
  | sort _ | const _ _ | lit _ => intro _ _; trivial
  | app _ _ ih1 ih2 => intro k ⟨h1, h2⟩; exact ⟨ih1 k h1, ih2 k h2⟩
  | lam _ _ _ ih1 ih2 => intro k ⟨h1, h2⟩; exact ⟨ih1 k h1, ih2 (k + 1) h2⟩
  | forallE _ _ _ ih1 ih2 => intro k ⟨h1, h2⟩; exact ⟨ih1 k h1, ih2 (k + 1) h2⟩
  | letE _ _ _ _ ih1 ih2 ih3 => intro k ⟨h1, h2, h3⟩; exact ⟨ih1 k h1, ih2 k h2, ih3 (k + 1) h3⟩
  | proj _ _ _ ih => intro k h; exact ih k h

private theorem fVarsOrdered_instantiateList_aux {md : Ix.Kernel.Mode} {S : Nat → Prop} :
    ∀ (n : Nat) (vs : List (Expr md)), vs.length ≤ n → (∀ v ∈ vs, FVarsOrdered S v) →
      ∀ (e : Expr md) (k : Nat), FVarsOrdered S e → FVarsOrdered S (e.instantiateList vs k)
  | 0, vs, hlen, _, e, k, he => by
    obtain rfl : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
    induction e generalizing k with
    | bvar i =>
      unfold Expr.instantiateList; split
      · trivial
      · split <;> trivial
    | fvar _ _ _ => simpa [Expr.instantiateList] using he
    | sort _ | const _ _ | lit _ => simp [Expr.instantiateList]; trivial
    | app _ _ ih1 ih2 => simp only [Expr.instantiateList]; exact ⟨ih1 k he.1, ih2 k he.2⟩
    | lam _ _ _ ih1 ih2 => simp only [Expr.instantiateList]; exact ⟨ih1 k he.1, ih2 (k + 1) he.2⟩
    | forallE _ _ _ ih1 ih2 => simp only [Expr.instantiateList]; exact ⟨ih1 k he.1, ih2 (k + 1) he.2⟩
    | letE _ _ _ _ ih1 ih2 ih3 => simp only [Expr.instantiateList]; exact ⟨ih1 k he.1, ih2 k he.2.1, ih3 (k + 1) he.2.2⟩
    | proj _ _ _ ih => simp only [Expr.instantiateList]; exact ih k he
  | n + 1, vs, hlen, hvs, e, k, he => by
    induction e generalizing k with
    | bvar i =>
      unfold Expr.instantiateList; split
      · trivial
      · split
        · rename_i hge hlt
          have htakeLen : (vs.take (i - k)).length ≤ n := by rw [List.length_take]; omega
          exact fVarsOrdered_instantiateList_aux n (vs.take (i - k)) htakeLen
            (fun v hv => hvs v (List.mem_of_mem_take hv)) vs[i - k] k (hvs _ (List.getElem_mem hlt))
        · trivial
    | fvar _ _ _ => simpa [Expr.instantiateList] using he
    | sort _ | const _ _ | lit _ => simp [Expr.instantiateList]; trivial
    | app _ _ ih1 ih2 => simp only [Expr.instantiateList]; exact ⟨ih1 k he.1, ih2 k he.2⟩
    | lam _ _ _ ih1 ih2 => simp only [Expr.instantiateList]; exact ⟨ih1 k he.1, ih2 (k + 1) he.2⟩
    | forallE _ _ _ ih1 ih2 => simp only [Expr.instantiateList]; exact ⟨ih1 k he.1, ih2 (k + 1) he.2⟩
    | letE _ _ _ _ ih1 ih2 ih3 => simp only [Expr.instantiateList]; exact ⟨ih1 k he.1, ih2 k he.2.1, ih3 (k + 1) he.2.2⟩
    | proj _ _ _ ih => simp only [Expr.instantiateList]; exact ih k he

theorem fVarsOrdered_instantiateList {md : Ix.Kernel.Mode} {S : Nat → Prop} {vs : List (Expr md)}
    (hvs : ∀ v ∈ vs, FVarsOrdered S v) {e : Expr md} (k : Nat) (he : FVarsOrdered S e) :
    FVarsOrdered S (e.instantiateList vs k) :=
  fVarsOrdered_instantiateList_aux vs.length vs (Nat.le_refl _) hvs e k he

theorem fVarsOrdered_abstract1_top {md : Ix.Kernel.Mode} {S : Nat → Prop} {D : Nat}
    (hS : ∀ j, S j → j < D) {e : Expr md} :
    ∀ (k : Nat), FVarsOrdered (fun i => S i ∨ i = D) e → FVarsOrdered S (e.abstract1 D k) := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _; trivial
  | fvar i ty _ =>
    intro k ⟨h1, h2⟩
    unfold Expr.abstract1
    by_cases hiD : i = D
    · simp only [hiD, ↓reduceIte]; trivial
    · simp only [hiD, ↓reduceIte]
      have hSi : S i := h1.resolve_right hiD
      have hiLt : i < D := hS i hSi
      exact ⟨hSi, fVarsOrdered_mono (fun j ⟨hj1, hj2⟩ => ⟨hj1.resolve_right (by omega), hj2⟩) h2⟩
  | app _ _ ih1 ih2 => intro k ⟨h1, h2⟩; exact ⟨ih1 k h1, ih2 k h2⟩
  | lam _ _ _ ih1 ih2 => intro k ⟨h1, h2⟩; exact ⟨ih1 k h1, ih2 (k + 1) h2⟩
  | forallE _ _ _ ih1 ih2 => intro k ⟨h1, h2⟩; exact ⟨ih1 k h1, ih2 (k + 1) h2⟩
  | letE _ _ _ _ ih1 ih2 ih3 => intro k ⟨h1, h2, h3⟩; exact ⟨ih1 k h1, ih2 k h2, ih3 (k + 1) h3⟩
  | proj _ _ _ ih => intro k h; exact ih k h

theorem fVarsOrdered_mkAppN {md : Ix.Kernel.Mode} {S : Nat → Prop} :
    ∀ (as : List (Expr md)) (f : Expr md),
      FVarsOrdered S f → (∀ a ∈ as, FVarsOrdered S a) → FVarsOrdered S (Expr.mkAppN f as)
  | [], _, hf, _ => hf
  | a :: as, f, hf, has =>
    fVarsOrdered_mkAppN as (.app f a) ⟨hf, has a (List.Mem.head _)⟩
      (fun x hx => has x (List.Mem.tail _ hx))

theorem fVarsOrdered_getAppArgs {md : Ix.Kernel.Mode} {S : Nat → Prop} {e : Expr md} :
    FVarsOrdered S e → ∀ a ∈ e.getAppArgs, FVarsOrdered S a := by
  induction e with
  | app _ _ ihf _ =>
    intro ⟨hf, ha⟩ x hx
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ihf hf x hx
    · exact ha
  | _ => intro _ _ hx; simp [Expr.getAppArgs] at hx

private theorem list_getD_prop {α : Type} {P : α → Prop} {d : α} (hd : P d) :
    ∀ (l : List α) (idx : Nat), (∀ a ∈ l, P a) → P (l.getD idx d)
  | [], _, _ => hd
  | a :: _, 0, h => h a (List.Mem.head _)
  | _ :: l, idx + 1, h => list_getD_prop hd l idx (fun x hx => h x (List.Mem.tail _ hx))

theorem fVarsOrdered_getAppArgs_getD {md : Ix.Kernel.Mode} {S : Nat → Prop}
    {e : Expr md} (he : FVarsOrdered S e) (idx : Nat) :
    FVarsOrdered S (e.getAppArgs.getD idx (.bvar 0)) :=
  list_getD_prop trivial e.getAppArgs idx (fVarsOrdered_getAppArgs he)

theorem fVarsOrdered_renFV {md : Ix.Kernel.Mode} {ρ : Nat → Nat} {e : Expr md} :
    ∀ {S₁ S₂ : Nat → Prop},
      (∀ i, S₁ i → S₂ (ρ i)) →
      (∀ i j, S₁ i → S₁ j → j < i → ρ j < ρ i) →
      FVarsOrdered S₁ e → FVarsOrdered S₂ (e.renFV ρ) := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _ _ _ _; trivial
  | fvar i _ ih =>
    intro S₁ S₂ hmap hmono ⟨h1, h2⟩
    exact ⟨hmap i h1,
      ih (S₁ := fun j => S₁ j ∧ j < i) (S₂ := fun k => S₂ k ∧ k < ρ i)
        (fun j ⟨hj1, hj2⟩ => ⟨hmap j hj1, hmono i j h1 hj1 hj2⟩)
        (fun a b ⟨ha1, _⟩ ⟨hb1, _⟩ hba => hmono a b ha1 hb1 hba) h2⟩
  | app _ _ ih1 ih2 => intro _ _ hm hmo ⟨h1, h2⟩; exact ⟨ih1 hm hmo h1, ih2 hm hmo h2⟩
  | lam _ _ _ ih1 ih2 => intro _ _ hm hmo ⟨h1, h2⟩; exact ⟨ih1 hm hmo h1, ih2 hm hmo h2⟩
  | forallE _ _ _ ih1 ih2 => intro _ _ hm hmo ⟨h1, h2⟩; exact ⟨ih1 hm hmo h1, ih2 hm hmo h2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro _ _ hm hmo ⟨h1, h2, h3⟩; exact ⟨ih1 hm hmo h1, ih2 hm hmo h2, ih3 hm hmo h3⟩
  | proj _ _ _ ih => intro _ _ hm hmo h; exact ih hm hmo h

theorem renFV_abstract1_partial {md : Ix.Kernel.Mode} {ρ : Nat → Nat} {S : Nat → Prop} {D : Nat}
    (hD : ∀ i, S i → ρ i = ρ D → i = D) (e : Expr md) :
    ∀ (k : Nat), FVarsIn S e → (e.abstract1 D k).renFV ρ = (e.renFV ρ).abstract1 (ρ D) k := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _; rfl
  | fvar i _ _ =>
    intro k h
    by_cases hiD : i = D
    · subst hiD; simp [Expr.abstract1, Expr.renFV]
    · have hne : ρ i ≠ ρ D := fun heq => hiD (hD i (h i (Or.inl rfl)) heq)
      simp [Expr.abstract1, Expr.renFV, hiD, hne]
  | app _ _ ih1 ih2 =>
    intro k h; simp only [Expr.abstract1, Expr.renFV]
    rw [ih1 k (fun i hi => h i (Or.inl hi)), ih2 k (fun i hi => h i (Or.inr hi))]
  | lam _ _ _ ih1 ih2 =>
    intro k h; simp only [Expr.abstract1, Expr.renFV]
    rw [ih1 k (fun i hi => h i (Or.inl hi)), ih2 (k + 1) (fun i hi => h i (Or.inr hi))]
  | forallE _ _ _ ih1 ih2 =>
    intro k h; simp only [Expr.abstract1, Expr.renFV]
    rw [ih1 k (fun i hi => h i (Or.inl hi)), ih2 (k + 1) (fun i hi => h i (Or.inr hi))]
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro k h; simp only [Expr.abstract1, Expr.renFV]
    rw [ih1 k (fun i hi => h i (Or.inl hi)),
        ih2 k (fun i hi => h i (Or.inr (Or.inl hi))),
        ih3 (k + 1) (fun i hi => h i (Or.inr (Or.inr hi)))]
  | proj _ _ _ ih =>
    intro k h; simp only [Expr.abstract1, Expr.renFV]; rw [ih k h]

/-! ## 2. `ScopedFVarTable`: `ScopeValid`, `ActiveChainExact`, `activeIndexOf`, & `canonDepth` -/

private theorem u32_ofNat_toNat_rv (n : Nat) : (UInt32.ofNat n).toNat = n % 2 ^ 32 :=
  BitVec.toNat_ofNat (w := 32) (x := n)

private theorem u32_eq_of_toNat_eq {x y : UInt32} (h : x.toNat = y.toNat) : x = y :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u32_add_one_toNat {x : UInt32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + (1 : UInt32)).toNat = x.toNat + 1 := by
  rw [UInt32.toNat_add]
  change (x.toNat + 1) % 2 ^ 32 = x.toNat + 1
  rw [Nat.mod_eq_of_lt h]

private theorem u32_sub_one_toNat {x : UInt32} (h : 1 ≤ x.toNat) :
    (x - (1 : UInt32)).toNat = x.toNat - 1 :=
  UInt32.toNat_sub_of_le x (1 : UInt32) (UInt32.le_iff_toNat_le.mpr h)

/-- Every active stack entry's recorded `fvarParent` equals its exact predecessor on
`activeStack` (`0` at index `0`). This guarantees every canonical `fvar` ID in a
session has a unique fixed binder depth `canonDepth`. -/
@[expose] def ActiveChainExact (t : ScopedFVarTable) : Prop :=
  ∀ m : Nat, m < t.activeDepth.toNat →
    (t.fvarParent[(t.activeStack[m]!).toNat]!).toNat =
      if m = 0 then 0 else (t.activeStack[m - 1]!).toNat

theorem empty_scopeValid (maxFVars maxDepth : Nat) (hmd : maxDepth < 2 ^ 32) (epoch : UInt32) :
    (ScopedFVarTable.empty maxFVars maxDepth).ScopeValid epoch ∧
    ActiveChainExact (ScopedFVarTable.empty maxFVars maxDepth) := by
  unfold ScopedFVarTable.empty ScopeValid ActiveChainExact
  dsimp only
  have hmax : maxCanonFVarId.toNat = 65534 := by decide
  have hinner : 64 ≤ (if Nat.blt maxFVars 64 then 64 else maxFVars) := by
    by_cases h : maxFVars < 64
    · simp [(nat_blt_eq_true _ _).mpr h]
    · have hb : Nat.blt maxFVars 64 = false := by
        cases hb0 : Nat.blt maxFVars 64 with
        | false => rfl | true => exact absurd ((nat_blt_eq_true _ _).mp hb0) h
      simp [hb]; omega
  generalize (if Nat.blt maxFVars 64 then 64 else maxFVars) = A at hinner ⊢
  have hmf1 : 64 ≤ natMin maxCanonFVarId.toNat A := by
    unfold natMin; split <;> omega
  have hmf2 : natMin maxCanonFVarId.toNat A ≤ 65534 := by
    unfold natMin; split
    · omega
    · rename_i hle
      by_cases h : A ≤ 65534
      · exact h
      · exfalso; exact hle ((nat_ble_eq_true _ _).mpr (by omega))
  have hmf32 : (UInt32.ofNat (natMin maxCanonFVarId.toNat A)).toNat =
      natMin maxCanonFVarId.toNat A := by
    rw [u32_ofNat_toNat_rv, Nat.mod_eq_of_lt (by omega)]
  have hmdLt : (if Nat.blt maxDepth 64 then 64 else maxDepth) < 2 ^ 32 := by
    split <;> omega
  have hmd32 : (UInt32.ofNat (if Nat.blt maxDepth 64 then 64 else maxDepth)).toNat =
      (if Nat.blt maxDepth 64 then 64 else maxDepth) := by
    rw [u32_ofNat_toNat_rv, Nat.mod_eq_of_lt hmdLt]
  refine ⟨⟨EpochMap64.empty_wellFormed _ _, EpochMap64.empty_stampsBounded _ _ epoch,
    EpochMap64.empty_wellFormed _ _, EpochMap64.empty_stampsBounded _ _ epoch,
    by decide, by rw [hmf32]; change 1 ≤ _; omega,
    by rw [mkFill32_size, hmf32], by rw [mkFill32_size, hmf32], by rw [mkFill32_size, hmf32],
    by rw [mkFill32_size, hmf32], by rw [mkFill32_size, hmf32],
    Nat.zero_le _, by rw [mkFill32_size, hmd32],
    fun _ _ _ hj => by simp at hj,
    fun _ hi => by simp at hi,
    fun _ hv1 hv2 => by change _ < 1 at hv2; omega⟩,
    fun _ hm => by simp at hm⟩

theorem scopeValid_mono_epoch {t : ScopedFVarTable} {ep1 ep2 : UInt32}
    (hle : ep1.toNat ≤ ep2.toNat) (hsv : t.ScopeValid ep1) : t.ScopeValid ep2 := by
  obtain ⟨h1, h2, h3, h4, hrest⟩ := hsv
  exact ⟨h1, fun i hi => Nat.le_trans (h2 i hi) hle, h3, fun i hi => Nat.le_trans (h4 i hi) hle, hrest⟩

theorem clearStamps_scopeValid {t : ScopedFVarTable} {ep1 ep2 : UInt32}
    (hsv : t.ScopeValid ep1) (hac : ActiveChainExact t) :
    t.clearStamps.ScopeValid ep2 ∧ ActiveChainExact t.clearStamps := by
  obtain ⟨h1, _, h3, _, hrest⟩ := hsv
  exact ⟨⟨EpochMap64.clearStamps_wellFormed h1, EpochMap64.clearStamps_stampsBounded _ ep2,
    EpochMap64.clearStamps_wellFormed h3, EpochMap64.clearStamps_stampsBounded _ ep2, hrest⟩, hac⟩

theorem resetSession_scopeValid {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep) :
    t.resetSession.ScopeValid ep ∧ ActiveChainExact t.resetSession := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, h13, _, _, _⟩ := hsv
  refine ⟨⟨h1, h2, h3, h4, show 1 ≤ 1 from Nat.le_refl _, by change 1 ≤ t.maxFVars.toNat; omega,
    h7, h8, h9, h10, h11, Nat.zero_le _, h13,
    fun _ _ _ hj => by simp [ScopedFVarTable.resetSession] at hj,
    fun _ hi => by simp [ScopedFVarTable.resetSession] at hi,
    fun _ hv1 hv2 => by simp [ScopedFVarTable.resetSession] at hv2; omega⟩,
    fun _ hm => by simp [ScopedFVarTable.resetSession] at hm⟩

theorem resetActiveDepth_scopeValid {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep) :
    t.resetActiveDepth.ScopeValid ep ∧ ActiveChainExact t.resetActiveDepth := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, h13, _, _, h16⟩ := hsv
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, Nat.zero_le _, h13,
    fun _ _ _ hj => by simp [ScopedFVarTable.resetActiveDepth] at hj,
    fun _ hi => by simp [ScopedFVarTable.resetActiveDepth] at hi, h16⟩,
    fun _ hm => by simp [ScopedFVarTable.resetActiveDepth] at hm⟩

theorem closeBinder_scopeValid {t : ScopedFVarTable} {ep : UInt32}
    (hsv : t.ScopeValid ep) (hac : ActiveChainExact t) :
    t.closeBinder.ScopeValid ep ∧ ActiveChainExact t.closeBinder := by
  unfold ScopedFVarTable.closeBinder
  by_cases hz : (t.activeDepth == (0 : UInt32)) = true
  · simp only [hz, ↓reduceIte]; exact ⟨hsv, hac⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hpos : 1 ≤ t.activeDepth.toNat := by
      have hne : t.activeDepth ≠ (0 : UInt32) := fun h => hz ((beqU32_eq_true _ _).mpr h)
      have : t.activeDepth.toNat ≠ 0 := fun h0 => hne (u32_eq_of_toNat_eq h0)
      omega
    have hsub : (t.activeDepth - (1 : UInt32)).toNat = t.activeDepth.toNat - 1 := u32_sub_one_toNat hpos
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hsv
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, by dsimp only; omega, h13,
      fun i j hij hj => h14 i j hij (by dsimp only at hj; omega),
      fun i hi => h15 i (by dsimp only at hi; omega), h16⟩,
      fun m hm => hac m (by dsimp only at hm; omega)⟩

private theorem currentParent_spec {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep) :
    (t.activeDepth.toNat = 0 → t.currentParent = (0 : UInt32)) ∧
    (0 < t.activeDepth.toNat → t.currentParent = t.activeStack[t.activeDepth.toNat - 1]!) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hadCap, hstkSz, _, _, _⟩ := hsv
  constructor
  · intro hz
    unfold ScopedFVarTable.currentParent
    have heq : t.activeDepth = (0 : UInt32) := u32_eq_of_toNat_eq hz
    have hb : (t.activeDepth == (0 : UInt32)) = true := (beqU32_eq_true _ _).mpr heq
    simp only [hb, ↓reduceIte]
  · intro hpos
    unfold ScopedFVarTable.currentParent
    have hne : t.activeDepth ≠ (0 : UInt32) := fun h => by
      have : t.activeDepth.toNat = 0 := congrArg UInt32.toNat h; omega
    have hb : (t.activeDepth == (0 : UInt32)) = false := (beqU32_eq_false _ _).mpr hne
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hsub : (t.activeDepth - (1 : UInt32)).toNat = t.activeDepth.toNat - 1 :=
      u32_sub_one_toNat hpos
    rw [hsub, array_getD_eq_getElem! _ _ _ (by omega), u32_or_zero]

private theorem strictlyAscending_push {stk : Array UInt32} {ad : Nat} {v : UInt32}
    (hadLt : ad < stk.size)
    (hsa : ∀ i j, i < j → j < ad → (stk[i]!).toNat < (stk[j]!).toNat)
    (hprev : 0 < ad → (stk[ad - 1]!).toNat < v.toNat) :
    ∀ i j, i < j → j < ad + 1 →
      ((stk.setIfInBounds ad v)[i]!).toNat < ((stk.setIfInBounds ad v)[j]!).toNat := by
  intro i j hij hj
  rw [array_setIfInBounds_getElem! stk ad i v (by omega),
      array_setIfInBounds_getElem! stk ad j v (by omega)]
  have hine : i ≠ ad := by omega
  simp only [hine, ↓reduceIte]
  by_cases hjad : j = ad
  · simp only [hjad, ↓reduceIte]
    have hpos : 0 < ad := by omega
    by_cases him1 : i = ad - 1
    · rw [him1]; exact hprev hpos
    · exact Nat.lt_trans (hsa i (ad - 1) (by omega) (by omega)) (hprev hpos)
  · simp only [hjad, ↓reduceIte]
    exact hsa i j hij (by omega)

/-- **`openBinder` preserves `ScopeValid` and `ActiveChainExact`**, and on success
(`res.fvarExpr ≠ fallbackSentinel32`) pushes `res.fvarId` on top of `activeStack`, never
overwrites earlier `fvarParent` entries, and enforces `parent < res.fvarId < nextFVarId'`. -/
theorem openBinder_scopeValid {t : ScopedFVarTable} {a : ConIxArena} {domTy ep : UInt32}
    {isPrf : Bool} (hsv : t.ScopeValid ep) (hac : ActiveChainExact t) :
    let (t', res) := t.openBinder a domTy ep isPrf
    t'.ScopeValid ep ∧ ActiveChainExact t' ∧
    t.nextFVarId.toNat ≤ t'.nextFVarId.toNat ∧
    (∀ v, v < t.nextFVarId.toNat → t'.fvarParent[v]! = t.fvarParent[v]!) ∧
    (res.fvarExpr ≠ fallbackSentinel32 →
      t'.activeDepth.toNat = t.activeDepth.toNat + 1 ∧
      t'.activeStack[t.activeDepth.toNat]! = res.fvarId ∧
      (∀ i < t.activeDepth.toNat, t'.activeStack[i]! = t.activeStack[i]!) ∧
      0 < res.fvarId.toNat ∧ res.fvarId.toNat < t'.nextFVarId.toNat ∧
      t'.domOf res.fvarId = domTy ∧ t'.exprOf res.fvarId = res.fvarExpr) := by
  have ⟨hcp0, hcpPos⟩ := currentParent_spec hsv
  obtain ⟨hbpdWF, hbpdSB, hblkWF, hblkSB, hnfv1, hnfvLe, hdomSz, hexprSz, hparSz,
    hletSz, hocSz, hadCap, hstkSz, hsa, hab, hpm⟩ := hsv
  unfold ScopedFVarTable.openBinder
  dsimp only
  by_cases hcap : u32Le t.activeCap t.activeDepth = true
  · simp only [hcap, ↓reduceIte]
    exact ⟨⟨hbpdWF, hbpdSB, hblkWF, hblkSB, hnfv1, hnfvLe, hdomSz, hexprSz, hparSz,
      hletSz, hocSz, hadCap, hstkSz, hsa, hab, hpm⟩, hac, Nat.le_refl _, fun _ _ => trivial,
      fun h => absurd rfl h⟩
  · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
    have hadLtCap : t.activeDepth.toNat < t.activeCap.toNat := by
      have hne : ¬ t.activeCap.toNat ≤ t.activeDepth.toNat := fun hle =>
        hcap ((u32Le_eq_true _ _).mpr hle)
      omega
    have hadLtStk : t.activeDepth.toNat < t.activeStack.size := hstkSz ▸ hadLtCap
    have hadAdd : (t.activeDepth + (1 : UInt32)).toNat = t.activeDepth.toNat + 1 :=
      u32_add_one_toNat (Nat.lt_of_le_of_lt hadLtCap t.activeCap.toNat_lt)
    let hit := t.byParentDom.getSessionRaw (packPair31 t.currentParent domTy) ep
    by_cases hvalid :
        (hit != notFound32 &&
         u32Lt t.currentParent hit &&
         u32Lt hit t.nextFVarId &&
         t.parentOf hit == t.currentParent &&
         t.domOf hit == domTy &&
         t.letValOf hit == nullHandle &&
         a.exprIsProofFast (t.exprOf hit) == isPrf) = true
    · simp only [hit] at hvalid
      simp only [hvalid, ↓reduceIte]
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          Bool.and_eq_true, Bool.and_eq_true] at hvalid
      obtain ⟨⟨⟨⟨⟨⟨_, hParLt⟩, hHitLt⟩, hParEq⟩, hDomEq⟩, _⟩, _⟩ := hvalid
      have hParLt' := (u32Lt_eq_true _ _).mp hParLt
      have hHitLt' := (u32Lt_eq_true _ _).mp hHitLt
      have hParEq' := (beqU32_eq_true _ _).mp hParEq
      have hDomEq' := (beqU32_eq_true _ _).mp hDomEq
      have hHitPos : 0 < hit.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hParLt'
      have hParAtHit : t.fvarParent[hit.toNat]! = t.currentParent := by
        unfold ScopedFVarTable.parentOf at hParEq'
        rw [array_getD_eq_getElem! _ _ _ (by omega), u32_or_zero] at hParEq'
        exact hParEq'
      rcases t with ⟨bpd, blk, fd, fe, fp, flv, foc, stk, ad, nfv, mf, ac⟩
      dsimp only [ScopeValid, StrictlyAscending, ActiveBounded, ParentMonotone, ActiveChainExact] at *
      have hsa' := strictlyAscending_push hadLtStk hsa (fun hpos => by
        rw [← hcpPos hpos]; exact hParLt')
      refine ⟨⟨hbpdWF, hbpdSB, hblkWF, hblkSB, hnfv1, hnfvLe, hdomSz, hexprSz, hparSz,
        hletSz, hocSz, by omega, by simp [hstkSz],
        fun i j hij hj => hsa' i j hij (by omega), ?_, hpm⟩, ?_,
        Nat.le_refl _, fun _ _ => trivial, fun _ => ?_⟩
      · intro i hi
        rw [array_setIfInBounds_getElem! stk ad.toNat i hit (by omega)]
        by_cases hiad : i = ad.toNat
        · simp only [hiad, ↓reduceIte]; exact ⟨hHitPos, hHitLt'⟩
        · simp only [hiad, ↓reduceIte]; exact hab i (by omega)
      · intro m hm
        rw [array_setIfInBounds_getElem! stk ad.toNat m hit (by omega)]
        by_cases hmad : m = ad.toNat
        · subst hmad
          simp only [↓reduceIte, hParAtHit]
          by_cases hm0 : ad.toNat = 0
          · simp only [hm0, ↓reduceIte, hcp0 hm0]; rfl
          · simp only [hm0, ↓reduceIte]
            rw [array_setIfInBounds_getElem! stk ad.toNat (ad.toNat - 1) hit (by omega)]
            have hne : ad.toNat - 1 ≠ ad.toNat := by omega
            simp only [hne, ↓reduceIte, hcpPos (by omega)]
        · simp only [hmad, ↓reduceIte]
          have hmOld : m < ad.toNat := by omega
          have := hac m hmOld
          by_cases hm0 : m = 0
          · simp only [hm0, ↓reduceIte] at this ⊢; exact this
          · simp only [hm0, ↓reduceIte] at this ⊢
            rw [array_setIfInBounds_getElem! stk ad.toNat (m - 1) hit (by omega)]
            have hne : m - 1 ≠ ad.toNat := by omega
            simp only [hne, ↓reduceIte]; exact this
      · refine ⟨hadAdd, ?_, ?_, hHitPos, hHitLt', hDomEq', rfl⟩
        · rw [array_setIfInBounds_getElem! stk ad.toNat ad.toNat hit hadLtStk]; simp only [↓reduceIte]; rfl
        · intro i hi
          rw [array_setIfInBounds_getElem! stk ad.toNat i hit (by omega)]
          have hne : i ≠ ad.toNat := by omega
          simp only [hne, ↓reduceIte]
    · simp only [hit] at hvalid
      simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
      by_cases hov : (u32Le t.maxFVars t.nextFVarId || !u32Lt t.currentParent t.nextFVarId) = true
      · simp only [hov, ↓reduceIte]
        exact ⟨⟨hbpdWF, hbpdSB, hblkWF, hblkSB, hnfv1, hnfvLe, hdomSz, hexprSz, hparSz,
          hletSz, hocSz, hadCap, hstkSz, hsa, hab, hpm⟩, hac, Nat.le_refl _, fun _ _ => trivial,
          fun h => absurd rfl h⟩
      · simp only [hov, Bool.false_eq_true, ↓reduceIte]
        have hnfvLtMax : t.nextFVarId.toNat < t.maxFVars.toNat := by
          have h1 : u32Le t.maxFVars t.nextFVarId = false := by
            cases hb : u32Le t.maxFVars t.nextFVarId with
            | false => rfl | true => rw [hb] at hov; exact absurd rfl hov
          by_cases hlt : t.nextFVarId.toNat < t.maxFVars.toNat
          · exact hlt
          · have := (u32Le_eq_true t.maxFVars t.nextFVarId).mpr (by omega)
            rw [this] at h1; exact Bool.noConfusion h1
        have hParLtNfv : t.currentParent.toNat < t.nextFVarId.toNat := by
          have h2 : u32Lt t.currentParent t.nextFVarId = true := by
            cases hb : u32Lt t.currentParent t.nextFVarId with
            | true => rfl | false => rw [hb] at hov; simp at hov
          exact (u32Lt_eq_true _ _).mp h2
        have hnfvAdd : (t.nextFVarId + (1 : UInt32)).toNat = t.nextFVarId.toNat + 1 :=
          u32_add_one_toNat (Nat.lt_of_le_of_lt hnfvLtMax t.maxFVars.toNat_lt)
        rcases hmk : a.mkFVar t.nextFVarId domTy ep isPrf with ⟨a1, fExpr⟩
        dsimp only
        by_cases hsent : isSentinel32 fExpr = true
        · simp only [hsent, ↓reduceIte]
          exact ⟨⟨hbpdWF, hbpdSB, hblkWF, hblkSB, hnfv1, hnfvLe, hdomSz, hexprSz, hparSz,
            hletSz, hocSz, hadCap, hstkSz, hsa, hab, hpm⟩, hac, Nat.le_refl _, fun _ _ => trivial,
            fun h => absurd rfl h⟩
        · simp only [hsent, Bool.false_eq_true, ↓reduceIte]
          rcases t with ⟨bpd, blk, fd, fe, fp, flv, foc, stk, ad, nfv, mf, ac⟩
          dsimp only [ScopeValid, StrictlyAscending, ActiveBounded, ParentMonotone, ActiveChainExact] at *
          have hsa' := strictlyAscending_push hadLtStk hsa (fun hpos => by
            rw [← hcpPos hpos]; exact hParLtNfv)
          refine ⟨⟨EpochMap64.insertSession_wellFormed hbpdWF _ _ _,
            EpochMap64.insertSession_stampsBounded hbpdSB _ _,
            hblkWF, hblkSB, by omega, by omega,
            by simp [hdomSz], by simp [hexprSz], by simp [hparSz],
            by simp [hletSz], by simp [hocSz], by omega, by simp [hstkSz],
            fun i j hij hj => hsa' i j hij (by omega), ?_, ?_⟩, ?_,
            by omega, ?_, fun _ => ?_⟩
          · intro i hi
            rw [array_setIfInBounds_getElem! stk ad.toNat i nfv (by omega)]
            by_cases hiad : i = ad.toNat
            · simp only [hiad, ↓reduceIte]; omega
            · simp only [hiad, ↓reduceIte]
              have ⟨h1, h2⟩ := hab i (by omega); omega
          · intro v hv1 hv2
            rw [array_setIfInBounds_getElem! fp nfv.toNat v _ (by omega)]
            by_cases hvn : v = nfv.toNat
            · simp only [hvn, ↓reduceIte]; exact hParLtNfv
            · simp only [hvn, ↓reduceIte]; exact hpm v hv1 (by omega)
          · intro m hm
            rw [array_setIfInBounds_getElem! stk ad.toNat m nfv (by omega)]
            by_cases hmad : m = ad.toNat
            · subst hmad
              simp only [↓reduceIte]
              rw [array_setIfInBounds_getElem! fp nfv.toNat nfv.toNat _ (by omega)]
              simp only [↓reduceIte]
              by_cases hm0 : ad.toNat = 0
              · simp only [hm0, ↓reduceIte, hcp0 hm0]; rfl
              · simp only [hm0, ↓reduceIte]
                rw [array_setIfInBounds_getElem! stk ad.toNat (ad.toNat - 1) nfv (by omega)]
                have hne : ad.toNat - 1 ≠ ad.toNat := by omega
                simp only [hne, ↓reduceIte, hcpPos (by omega)]
            · simp only [hmad, ↓reduceIte]
              have hmOld : m < ad.toNat := by omega
              have hltNfv : (stk[m]!).toNat < nfv.toNat := (hab m hmOld).2
              rw [array_setIfInBounds_getElem! fp nfv.toNat (stk[m]!).toNat _ (by omega)]
              have hne : (stk[m]!).toNat ≠ nfv.toNat := by omega
              simp only [hne, ↓reduceIte]
              have := hac m hmOld
              by_cases hm0 : m = 0
              · simp only [hm0, ↓reduceIte] at this ⊢; exact this
              · simp only [hm0, ↓reduceIte] at this ⊢
                rw [array_setIfInBounds_getElem! stk ad.toNat (m - 1) nfv (by omega)]
                have hne2 : m - 1 ≠ ad.toNat := by omega
                simp only [hne2, ↓reduceIte]; exact this
          · intro v hv
            rw [array_setIfInBounds_getElem! fp nfv.toNat v _ (by omega)]
            have hne : v ≠ nfv.toNat := by omega
            simp only [hne, ↓reduceIte]
          · refine ⟨hadAdd, ?_, ?_, by omega, by omega, ?_, ?_⟩
            · rw [array_setIfInBounds_getElem! stk ad.toNat ad.toNat nfv hadLtStk]; simp
            · intro i hi
              rw [array_setIfInBounds_getElem! stk ad.toNat i nfv (by omega)]
              have hne : i ≠ ad.toNat := by omega
              simp only [hne, ↓reduceIte]
            · unfold ScopedFVarTable.domOf
              rw [array_getD_eq_getElem! _ nfv.toNat _ (by simp [hdomSz]; omega),
                  array_setIfInBounds_getElem! fd nfv.toNat nfv.toNat domTy (by omega)]
              simp
            · unfold ScopedFVarTable.exprOf
              rw [array_getD_eq_getElem! _ nfv.toNat _ (by simp [hexprSz]; omega),
                  array_setIfInBounds_getElem! fe nfv.toNat nfv.toNat fExpr (by omega)]
              simp

theorem openLetBinder_scopeValid {t : ScopedFVarTable} {a : ConIxArena} {domTy letVal ep : UInt32}
    {isPrf : Bool} (hsv : t.ScopeValid ep) (hac : ActiveChainExact t) :
    let (t', _) := t.openLetBinder a domTy letVal ep isPrf
    t'.ScopeValid ep ∧ ActiveChainExact t' := by
  have ⟨hcp0, hcpPos⟩ := currentParent_spec hsv
  obtain ⟨hbpdWF, hbpdSB, hblkWF, hblkSB, hnfv1, hnfvLe, hdomSz, hexprSz, hparSz,
    hletSz, hocSz, hadCap, hstkSz, hsa, hab, hpm⟩ := hsv
  unfold ScopedFVarTable.openLetBinder
  dsimp only
  by_cases hcap : u32Le t.activeCap t.activeDepth = true
  · simp only [hcap, ↓reduceIte]
    exact ⟨⟨hbpdWF, hbpdSB, hblkWF, hblkSB, hnfv1, hnfvLe, hdomSz, hexprSz, hparSz,
      hletSz, hocSz, hadCap, hstkSz, hsa, hab, hpm⟩, hac⟩
  · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
    have hadLtCap : t.activeDepth.toNat < t.activeCap.toNat := by
      have hne : ¬ t.activeCap.toNat ≤ t.activeDepth.toNat := fun hle =>
        hcap ((u32Le_eq_true _ _).mpr hle)
      omega
    have hadLtStk : t.activeDepth.toNat < t.activeStack.size := hstkSz ▸ hadLtCap
    have hadAdd : (t.activeDepth + (1 : UInt32)).toNat = t.activeDepth.toNat + 1 :=
      u32_add_one_toNat (Nat.lt_of_le_of_lt hadLtCap t.activeCap.toNat_lt)
    let hit := t.byLetKey.getSessionRaw (packLetKey t.currentParent domTy letVal t.activeDepth) ep
    by_cases hvalid :
        (hit != notFound32 &&
         u32Lt t.currentParent hit &&
         u32Lt hit t.nextFVarId &&
         t.parentOf hit == t.currentParent &&
         t.domOf hit == domTy &&
         t.letValOf hit == letVal &&
         t.openCntOf hit == t.activeDepth &&
         a.exprIsProofFast (t.exprOf hit) == isPrf) = true
    · simp only [hit] at hvalid
      simp only [hvalid, ↓reduceIte]
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hvalid
      obtain ⟨⟨⟨⟨⟨⟨⟨_, hParLt⟩, hHitLt⟩, hParEq⟩, _⟩, _⟩, _⟩, _⟩ := hvalid
      have hParLt' := (u32Lt_eq_true _ _).mp hParLt
      have hHitLt' := (u32Lt_eq_true _ _).mp hHitLt
      have hParEq' := (beqU32_eq_true _ _).mp hParEq
      have hHitPos : 0 < hit.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hParLt'
      have hParAtHit : t.fvarParent[hit.toNat]! = t.currentParent := by
        unfold ScopedFVarTable.parentOf at hParEq'
        rw [array_getD_eq_getElem! _ _ _ (by omega), u32_or_zero] at hParEq'
        exact hParEq'
      rcases t with ⟨bpd, blk, fd, fe, fp, flv, foc, stk, ad, nfv, mf, ac⟩
      dsimp only [ScopeValid, StrictlyAscending, ActiveBounded, ParentMonotone, ActiveChainExact] at *
      have hsa' := strictlyAscending_push hadLtStk hsa (fun hpos => by
        rw [← hcpPos hpos]; exact hParLt')
      refine ⟨⟨hbpdWF, hbpdSB, hblkWF, hblkSB, hnfv1, hnfvLe, hdomSz, hexprSz, hparSz,
        hletSz, hocSz, by omega, by simp [hstkSz],
        fun i j hij hj => hsa' i j hij (by omega), ?_, hpm⟩, ?_⟩
      · intro i hi
        rw [array_setIfInBounds_getElem! stk ad.toNat i hit (by omega)]
        by_cases hiad : i = ad.toNat
        · simp only [hiad, ↓reduceIte]; exact ⟨hHitPos, hHitLt'⟩
        · simp only [hiad, ↓reduceIte]; exact hab i (by omega)
      · intro m hm
        rw [array_setIfInBounds_getElem! stk ad.toNat m hit (by omega)]
        by_cases hmad : m = ad.toNat
        · subst hmad
          simp only [↓reduceIte, hParAtHit]
          by_cases hm0 : ad.toNat = 0
          · simp only [hm0, ↓reduceIte, hcp0 hm0]; rfl
          · simp only [hm0, ↓reduceIte]
            rw [array_setIfInBounds_getElem! stk ad.toNat (ad.toNat - 1) hit (by omega)]
            have hne : ad.toNat - 1 ≠ ad.toNat := by omega
            simp only [hne, ↓reduceIte, hcpPos (by omega)]
        · simp only [hmad, ↓reduceIte]
          have hmOld : m < ad.toNat := by omega
          have := hac m hmOld
          by_cases hm0 : m = 0
          · simp only [hm0, ↓reduceIte] at this ⊢; exact this
          · simp only [hm0, ↓reduceIte] at this ⊢
            rw [array_setIfInBounds_getElem! stk ad.toNat (m - 1) hit (by omega)]
            have hne : m - 1 ≠ ad.toNat := by omega
            simp only [hne, ↓reduceIte]; exact this
    · simp only [hit] at hvalid
      simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
      by_cases hov : (u32Le t.maxFVars t.nextFVarId || !u32Lt t.currentParent t.nextFVarId) = true
      · simp only [hov, ↓reduceIte]
        exact ⟨⟨hbpdWF, hbpdSB, hblkWF, hblkSB, hnfv1, hnfvLe, hdomSz, hexprSz, hparSz,
          hletSz, hocSz, hadCap, hstkSz, hsa, hab, hpm⟩, hac⟩
      · simp only [hov, Bool.false_eq_true, ↓reduceIte]
        have hnfvLtMax : t.nextFVarId.toNat < t.maxFVars.toNat := by
          have h1 : u32Le t.maxFVars t.nextFVarId = false := by
            cases hb : u32Le t.maxFVars t.nextFVarId with
            | false => rfl | true => rw [hb] at hov; exact absurd rfl hov
          by_cases hlt : t.nextFVarId.toNat < t.maxFVars.toNat
          · exact hlt
          · have := (u32Le_eq_true t.maxFVars t.nextFVarId).mpr (by omega)
            rw [this] at h1; exact Bool.noConfusion h1
        have hParLtNfv : t.currentParent.toNat < t.nextFVarId.toNat := by
          have h2 : u32Lt t.currentParent t.nextFVarId = true := by
            cases hb : u32Lt t.currentParent t.nextFVarId with
            | true => rfl | false => rw [hb] at hov; simp at hov
          exact (u32Lt_eq_true _ _).mp h2
        have hnfvAdd : (t.nextFVarId + (1 : UInt32)).toNat = t.nextFVarId.toNat + 1 :=
          u32_add_one_toNat (Nat.lt_of_le_of_lt hnfvLtMax t.maxFVars.toNat_lt)
        rcases hmk : a.mkFVar t.nextFVarId domTy ep isPrf with ⟨a1, fExpr⟩
        dsimp only
        by_cases hsent : isSentinel32 fExpr = true
        · simp only [hsent, ↓reduceIte]
          exact ⟨⟨hbpdWF, hbpdSB, hblkWF, hblkSB, hnfv1, hnfvLe, hdomSz, hexprSz, hparSz,
            hletSz, hocSz, hadCap, hstkSz, hsa, hab, hpm⟩, hac⟩
        · simp only [hsent, Bool.false_eq_true, ↓reduceIte]
          rcases t with ⟨bpd, blk, fd, fe, fp, flv, foc, stk, ad, nfv, mf, ac⟩
          dsimp only [ScopeValid, StrictlyAscending, ActiveBounded, ParentMonotone, ActiveChainExact] at *
          have hsa' := strictlyAscending_push hadLtStk hsa (fun hpos => by
            rw [← hcpPos hpos]; exact hParLtNfv)
          refine ⟨⟨hbpdWF, hbpdSB, EpochMap64.insertSession_wellFormed hblkWF _ _ _,
            EpochMap64.insertSession_stampsBounded hblkSB _ _,
            by omega, by omega,
            by simp [hdomSz], by simp [hexprSz], by simp [hparSz],
            by simp [hletSz], by simp [hocSz], by omega, by simp [hstkSz],
            fun i j hij hj => hsa' i j hij (by omega), ?_, ?_⟩, ?_⟩
          · intro i hi
            rw [array_setIfInBounds_getElem! stk ad.toNat i nfv (by omega)]
            by_cases hiad : i = ad.toNat
            · simp only [hiad, ↓reduceIte]; omega
            · simp only [hiad, ↓reduceIte]
              have ⟨h1, h2⟩ := hab i (by omega); omega
          · intro v hv1 hv2
            rw [array_setIfInBounds_getElem! fp nfv.toNat v _ (by omega)]
            by_cases hvn : v = nfv.toNat
            · simp only [hvn, ↓reduceIte]; exact hParLtNfv
            · simp only [hvn, ↓reduceIte]; exact hpm v hv1 (by omega)
          · intro m hm
            rw [array_setIfInBounds_getElem! stk ad.toNat m nfv (by omega)]
            by_cases hmad : m = ad.toNat
            · subst hmad
              simp only [↓reduceIte]
              rw [array_setIfInBounds_getElem! fp nfv.toNat nfv.toNat _ (by omega)]
              simp only [↓reduceIte]
              by_cases hm0 : ad.toNat = 0
              · simp only [hm0, ↓reduceIte, hcp0 hm0]; rfl
              · simp only [hm0, ↓reduceIte]
                rw [array_setIfInBounds_getElem! stk ad.toNat (ad.toNat - 1) nfv (by omega)]
                have hne : ad.toNat - 1 ≠ ad.toNat := by omega
                simp only [hne, ↓reduceIte, hcpPos (by omega)]
            · simp only [hmad, ↓reduceIte]
              have hmOld : m < ad.toNat := by omega
              have hltNfv : (stk[m]!).toNat < nfv.toNat := (hab m hmOld).2
              rw [array_setIfInBounds_getElem! fp nfv.toNat (stk[m]!).toNat _ (by omega)]
              have hne : (stk[m]!).toNat ≠ nfv.toNat := by omega
              simp only [hne, ↓reduceIte]
              have := hac m hmOld
              by_cases hm0 : m = 0
              · simp only [hm0, ↓reduceIte] at this ⊢; exact this
              · simp only [hm0, ↓reduceIte] at this ⊢
                rw [array_setIfInBounds_getElem! stk ad.toNat (m - 1) nfv (by omega)]
                have hne2 : m - 1 ≠ ad.toNat := by omega
                simp only [hne2, ↓reduceIte]; exact this

/-! ### Exact Binary-Search Bijection (`activeIndexOf`, `fromSeqRenaming`, `toSeqRenaming`, `canonDepth`) -/

theorem activeStack_lower_bound {t : ScopedFVarTable} (hsa : StrictlyAscending t)
    (hab : ActiveBounded t) :
    ∀ i, i < t.activeDepth.toNat → i + 1 ≤ (t.activeStack[i]!).toNat
  | 0, hi => (hab 0 hi).1
  | i + 1, hi =>
    have hprev := activeStack_lower_bound hsa hab i (by omega)
    have hlt := hsa i (i + 1) (by omega) hi
    by omega

theorem activeDepth_lt_nextFVarId {t : ScopedFVarTable} (hsa : StrictlyAscending t)
    (hab : ActiveBounded t) (hnfv : 1 ≤ t.nextFVarId.toNat) :
    t.activeDepth.toNat < t.nextFVarId.toNat := by
  by_cases hz : t.activeDepth.toNat = 0
  · omega
  · have hlb := activeStack_lower_bound hsa hab (t.activeDepth.toNat - 1) (by omega)
    have hub := (hab (t.activeDepth.toNat - 1) (by omega)).2
    omega

theorem activeIndexLoop_spec {t : ScopedFVarTable} (hsa : StrictlyAscending t)
    (hsz : t.activeDepth.toNat ≤ t.activeStack.size) (v : UInt32) :
    ∀ (fuel : Nat) (lo hi : UInt32),
      lo.toNat ≤ hi.toNat →
      hi.toNat ≤ t.activeDepth.toNat →
      hi.toNat - lo.toNat < 2 ^ fuel →
      ((∃ m, lo.toNat ≤ m ∧ m < hi.toNat ∧ t.activeStack[m]! = v) →
        ∃ m, lo.toNat ≤ m ∧ m < hi.toNat ∧ t.activeStack[m]! = v ∧
          activeIndexLoop t.activeStack v fuel lo hi = UInt32.ofNat m) ∧
      ((∀ m, lo.toNat ≤ m → m < hi.toNat → t.activeStack[m]! ≠ v) →
        activeIndexLoop t.activeStack v fuel lo hi = notFound32)
  | 0, lo, hi, hle, _, hspan => by
    have heq : lo.toNat = hi.toNat := by simp at hspan; omega
    constructor
    · rintro ⟨m, h1, h2, _⟩; omega
    · intro _; rfl
  | fuel + 1, lo, hi, hle, hhi, hspan => by
    unfold activeIndexLoop
    by_cases hdone : u32Le hi lo = true
    · simp only [hdone, ↓reduceIte]
      have hge := (u32Le_eq_true hi lo).mp hdone
      constructor
      · rintro ⟨m, h1, h2, _⟩; omega
      · intro _; trivial
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hlt : lo.toNat < hi.toNat := by
        by_cases h : lo.toNat < hi.toNat
        · exact h
        · exact absurd ((u32Le_eq_true hi lo).mpr (by omega)) hdone
      have hdiff : (hi - lo).toNat = hi.toNat - lo.toNat :=
        UInt32.toNat_sub_of_le hi lo (UInt32.le_iff_toNat_le.mpr hle)
      have hhalf : ((hi - lo) >>> (1 : UInt32)).toNat = (hi.toNat - lo.toNat) / 2 := by
        rw [UInt32.toNat_shiftRight, hdiff]
        change (hi.toNat - lo.toNat) >>> 1 = (hi.toNat - lo.toNat) / 2
        rw [Nat.shiftRight_eq_div_pow]
      let mid := lo + ((hi - lo) >>> (1 : UInt32))
      have hmidNat : mid.toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
        change (lo + ((hi - lo) >>> (1 : UInt32))).toNat = _
        rw [UInt32.toNat_add, hhalf, Nat.mod_eq_of_lt]
        have := hi.toNat_lt; omega
      have hmidLtHi : mid.toNat < hi.toNat := by omega
      have hmidLtStk : mid.toNat < t.activeStack.size := by omega
      have hcurEq : (t.activeStack.getD mid.toNat (0 : UInt32) ||| (0 : UInt32)) = t.activeStack[mid.toNat]! := by
        rw [array_getD_eq_getElem! _ _ _ hmidLtStk, u32_or_zero]
      change (let cur := t.activeStack.getD mid.toNat (0 : UInt32) ||| (0 : UInt32); _)
      rw [hcurEq]
      by_cases heq : (t.activeStack[mid.toNat]! == v) = true
      · simp only [heq, ↓reduceIte]
        have hv : t.activeStack[mid.toNat]! = v := (beqU32_eq_true _ _).mp heq
        constructor
        · intro _
          exact ⟨mid.toNat, by omega, hmidLtHi, hv, u32_eq_of_toNat_eq (by
            rw [u32_ofNat_toNat_rv, Nat.mod_eq_of_lt mid.toNat_lt])⟩
        · intro hnone; exact absurd hv (hnone mid.toNat (by omega) hmidLtHi)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hne : t.activeStack[mid.toNat]! ≠ v := fun h => heq ((beqU32_eq_true _ _).mpr h)
        by_cases hltv : u32Lt t.activeStack[mid.toNat]! v = true
        · simp only [hltv, ↓reduceIte]
          have hltv' := (u32Lt_eq_true _ _).mp hltv
          have hmid1 : (mid + (1 : UInt32)).toNat = mid.toNat + 1 :=
            u32_add_one_toNat (Nat.lt_of_le_of_lt hmidLtHi hi.toNat_lt)
          have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by
            rw [Nat.pow_succ]; omega
          have ⟨hFound, hMiss⟩ := activeIndexLoop_spec hsa hsz v fuel (mid + (1 : UInt32)) hi
            (by omega) hhi (by omega)
          constructor
          · rintro ⟨m, hm1, hm2, hmv⟩
            have hmGt : mid.toNat < m := by
              by_cases hle' : m ≤ mid.toNat
              · by_cases heq' : m = mid.toNat
                · subst heq'; exact absurd hmv hne
                · have := hsa m mid.toNat (by omega) (by omega)
                  rw [hmv] at this; omega
              · omega
            obtain ⟨m', h1, h2, h3, h4⟩ := hFound ⟨m, by omega, hm2, hmv⟩
            exact ⟨m', by omega, h2, h3, h4⟩
          · intro hnone
            exact hMiss (fun m hm1 hm2 => hnone m (by omega) hm2)
        · simp only [hltv, Bool.false_eq_true, ↓reduceIte]
          have hgtv : v.toNat < (t.activeStack[mid.toNat]!).toNat := by
            have hge : v.toNat ≤ (t.activeStack[mid.toNat]!).toNat := by
              by_cases h : (t.activeStack[mid.toNat]!).toNat < v.toNat
              · exact absurd ((u32Lt_eq_true _ _).mpr h) hltv
              · omega
            have hneq : (t.activeStack[mid.toNat]!).toNat ≠ v.toNat :=
              fun h => hne (u32_eq_of_toNat_eq h)
            omega
          have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by
            rw [Nat.pow_succ]; omega
          have ⟨hFound, hMiss⟩ := activeIndexLoop_spec hsa hsz v fuel lo mid
            (by omega) (by omega) (by omega)
          constructor
          · rintro ⟨m, hm1, hm2, hmv⟩
            have hmLt : m < mid.toNat := by
              by_cases hge' : mid.toNat ≤ m
              · by_cases heq' : m = mid.toNat
                · subst heq'; exact absurd hmv hne
                · have := hsa mid.toNat m (by omega) (by omega)
                  rw [hmv] at this; omega
              · omega
            obtain ⟨m', h1, h2, h3, h4⟩ := hFound ⟨m, hm1, hmLt, hmv⟩
            exact ⟨m', h1, by omega, h3, h4⟩
          · intro hnone
            exact hMiss (fun m hm1 hm2 => hnone m hm1 (by omega))

theorem activeIndexOf_spec {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep)
    (hdepth : t.activeDepth.toNat < 2 ^ 16) (v : UInt32) :
    (∀ m, m < t.activeDepth.toNat → t.activeStack[m]! = v →
      t.activeIndexOf v = UInt32.ofNat m) ∧
    ((∀ m, m < t.activeDepth.toNat → t.activeStack[m]! ≠ v) →
      t.activeIndexOf v = notFound32) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hadCap, hstkSz, hsa, hab, _⟩ := hsv
  have hsz : t.activeDepth.toNat ≤ t.activeStack.size := by omega
  have ⟨hF, hM⟩ := activeIndexLoop_spec hsa hsz v 16 (0 : UInt32) t.activeDepth
    (Nat.zero_le _) (Nat.le_refl _) (by simpa using hdepth)
  constructor
  · intro m hm hmv
    unfold ScopedFVarTable.activeIndexOf
    have hvPos : 0 < v.toNat := hmv ▸ (hab m hm).1
    have hv0 : (v == (0 : UInt32)) = false := (beqU32_eq_false _ _).mpr
      (fun h => by have : v.toNat = 0 := congrArg UInt32.toNat h; omega)
    have hd0 : (t.activeDepth == (0 : UInt32)) = false := (beqU32_eq_false _ _).mpr
      (fun h => by have : t.activeDepth.toNat = 0 := congrArg UInt32.toNat h; omega)
    simp only [hv0, hd0, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨m', _, hm'Lt, hm'v, hres⟩ := hF ⟨m, Nat.zero_le _, hm, hmv⟩
    have hmEq : m' = m := by
      rcases Nat.lt_trichotomy m' m with hlt | heq | hgt
      · have := hsa m' m hlt hm; rw [hm'v, hmv] at this; omega
      · exact heq
      · have := hsa m m' hgt hm'Lt; rw [hm'v, hmv] at this; omega
    rw [hres, hmEq]
  · intro hnone
    unfold ScopedFVarTable.activeIndexOf
    by_cases hskip : (v == (0 : UInt32) || t.activeDepth == (0 : UInt32)) = true
    · simp only [hskip, ↓reduceIte]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      exact hM (fun m _ hm => hnone m hm)

theorem isActive_iff {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep)
    (hdepth : t.activeDepth.toNat < 2 ^ 16) (v : UInt32) :
    t.isActive v = true ↔ ∃ m, m < t.activeDepth.toNat ∧ t.activeStack[m]! = v := by
  have ⟨hF, hM⟩ := activeIndexOf_spec hsv hdepth v
  unfold ScopedFVarTable.isActive
  constructor
  · intro his
    have hne := (bneU32_eq_true _ _).mp his
    by_cases hex : ∃ m, m < t.activeDepth.toNat ∧ t.activeStack[m]! = v
    · exact hex
    · exfalso
      have hnone : ∀ m, m < t.activeDepth.toNat → t.activeStack[m]! ≠ v :=
        fun m hm heq => hex ⟨m, hm, heq⟩
      exact hne (hM hnone)
  · rintro ⟨m, hm, hmv⟩
    rw [hF m hm hmv]
    apply (bneU32_eq_true _ _).mpr
    intro heq
    have h1 := congrArg UInt32.toNat heq
    rw [u32_ofNat_toNat_rv, Nat.mod_eq_of_lt (by omega)] at h1
    have hnf : notFound32.toNat = 4294967295 := by decide
    omega

theorem fromSeqRenaming_lt {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep)
    {m : Nat} (hm : m < t.activeDepth.toNat) :
    fromSeqRenaming t m = (t.activeStack[m]!).toNat := by
  unfold fromSeqRenaming
  have hb : Nat.blt m t.activeDepth.toNat = true := (nat_blt_eq_true _ _).mpr hm
  simp only [hb, ↓reduceIte]
  have hsz : m < t.activeStack.size := by
    have := hsv.2.2.2.2.2.2.2.2.2.2.2.1
    have := hsv.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  rw [array_getD_eq_getElem! _ _ _ hsz]

theorem fromSeqRenaming_ge {t : ScopedFVarTable} {m : Nat} (hm : t.activeDepth.toNat ≤ m) :
    fromSeqRenaming t m = m + t.nextFVarId.toNat := by
  unfold fromSeqRenaming
  have hb : Nat.blt m t.activeDepth.toNat = false := by
    cases h : Nat.blt m t.activeDepth.toNat with
    | false => rfl | true => have := (nat_blt_eq_true _ _).mp h; omega
  simp only [hb, Bool.false_eq_true, ↓reduceIte]

theorem toSeqRenaming_fromSeqRenaming {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep)
    (hdepth : t.activeDepth.toNat < 2 ^ 16) {m : Nat} (hm : m < t.activeDepth.toNat) :
    toSeqRenaming t (fromSeqRenaming t m) = m := by
  rw [fromSeqRenaming_lt hsv hm]
  unfold toSeqRenaming
  have hcast : UInt32.ofNat (t.activeStack[m]!).toNat = t.activeStack[m]! :=
    u32_eq_of_toNat_eq (by rw [u32_ofNat_toNat_rv, Nat.mod_eq_of_lt (t.activeStack[m]!).toNat_lt])
  rw [hcast, (activeIndexOf_spec hsv hdepth _).1 m hm rfl]
  have hne : (UInt32.ofNat m != notFound32) = true := by
    apply (bneU32_eq_true _ _).mpr
    intro heq; have h1 := congrArg UInt32.toNat heq
    rw [u32_ofNat_toNat_rv, Nat.mod_eq_of_lt (by omega)] at h1
    have hnf : notFound32.toNat = 4294967295 := by decide
    omega
  simp only [hne, ↓reduceIte, u32_ofNat_toNat_rv, Nat.mod_eq_of_lt (by omega : m < 2 ^ 32)]

theorem fromSeqRenaming_toSeqRenaming {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep)
    (hdepth : t.activeDepth.toNat < 2 ^ 16) {m : Nat} (hm : m < t.activeDepth.toNat) :
    fromSeqRenaming t (toSeqRenaming t (t.activeStack[m]!).toNat) = (t.activeStack[m]!).toNat := by
  rw [← fromSeqRenaming_lt hsv hm, toSeqRenaming_fromSeqRenaming hsv hdepth hm]

theorem fromSeqRenaming_strictMono {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep) :
    ∀ {i j : Nat}, i < j → fromSeqRenaming t i < fromSeqRenaming t j := by
  intro i j hij
  by_cases hj : j < t.activeDepth.toNat
  · rw [fromSeqRenaming_lt hsv (Nat.lt_trans hij hj), fromSeqRenaming_lt hsv hj]
    exact hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j hij hj
  · rw [fromSeqRenaming_ge (m := j) (by omega)]
    by_cases hi : i < t.activeDepth.toNat
    · rw [fromSeqRenaming_lt hsv hi]
      have := (hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi).2
      omega
    · rw [fromSeqRenaming_ge (m := i) (by omega)]; omega

theorem toSeqRenaming_apart_active {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep)
    (hdepth : t.activeDepth.toNat < 2 ^ 16) :
    ApartPred (toSeqRenaming t)
      (fun v => ∃ m, m < t.activeDepth.toNat ∧ (t.activeStack[m]!).toNat = v) := by
  rintro i j ⟨mi, hmi, rfl⟩ ⟨mj, hmj, rfl⟩ heq
  have hi := fromSeqRenaming_toSeqRenaming hsv hdepth hmi
  have hj := fromSeqRenaming_toSeqRenaming hsv hdepth hmj
  rw [← hi, ← hj, heq]

/-- **`fromSeqRenaming` directly instantiates `Ix.Kernel.Rules.Transport`** for ANY
`EnvExt env env'` and `StoreClosed env`, transporting sequential derivations at depths
`≥ t.activeDepth` into canonical `ScopedFVarTable` derivations! -/
theorem fromSeqRenaming_transport {t : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep)
    {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env) :
    Transport (fromSeqRenaming t) (fun d => d + t.nextFVarId.toNat)
      (fun d => t.activeDepth.toNat ≤ d) env env' where
  mono := fun hij => fromSeqRenaming_strictMono hsv hij
  ok_succ := fun {D} h => by omega
  δ_succ := fun {D} _ => by omega
  open_eq := fun {D} h => fromSeqRenaming_ge h
  lt := fun {D i} h hi => by
    by_cases hiD : i < t.activeDepth.toNat
    · rw [fromSeqRenaming_lt hsv hiD]
      have := (hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hiD).2; omega
    · rw [fromSeqRenaming_ge (by omega)]; omega
  ext := hExt
  store := .inr hsc

/-- Session-invariant canonical binder depth of `v` computed solely from `fvarParent`
(strictly decreasing by `ParentMonotone`: `parent[v] < v`). -/
@[expose] def canonDepthLoop (t : ScopedFVarTable) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, v =>
    let p := (t.fvarParent.getD v (0 : UInt32)).toNat
    if p = 0 then 0 else canonDepthLoop t fuel p + 1

@[expose] def canonDepth (t : ScopedFVarTable) (v : Nat) : Nat :=
  canonDepthLoop t v v

private theorem canonDepthLoop_fuel_indep {t : ScopedFVarTable} {ep : UInt32}
    (hsv : t.ScopeValid ep) :
    ∀ (f1 f2 v : Nat), 0 < v → v ≤ f1 → v ≤ f2 → v < t.nextFVarId.toNat →
      canonDepthLoop t f1 v = canonDepthLoop t f2 v
  | 0, _, _, hv0, hf1, _, _ => by omega
  | _, 0, _, hv0, _, hf2, _ => by omega
  | f1 + 1, f2 + 1, v, hv0, hf1, hf2, hv => by
    unfold canonDepthLoop
    have hsz : v < t.fvarParent.size := by
      have := hsv.2.2.2.2.2.1; have := hsv.2.2.2.2.2.2.2.2.1; omega
    have hpLt : (t.fvarParent.getD v (0 : UInt32)).toNat < v := by
      rw [array_getD_eq_getElem! _ v _ hsz]
      exact hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 v hv0 hv
    dsimp only
    by_cases hp0 : (t.fvarParent.getD v (0 : UInt32)).toNat = 0
    · simp only [hp0, ↓reduceIte]
    · simp only [hp0, ↓reduceIte]
      rw [canonDepthLoop_fuel_indep hsv f1 f2 _ (by omega) (by omega) (by omega) (by omega)]

/-- On ANY active stack satisfying `ScopeValid ∧ ActiveChainExact`, the session-invariant
`canonDepth t` agrees EXACTLY with the 0-based sequential position `m`! -/
theorem canonDepth_active {t : ScopedFVarTable} {ep : UInt32}
    (hsv : t.ScopeValid ep) (hac : ActiveChainExact t) :
    ∀ m, m < t.activeDepth.toNat → canonDepth t (t.activeStack[m]!).toNat = m
  | 0, hm => by
    unfold canonDepth
    have ⟨hvPos, hvLt⟩ := hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 hm
    have hparSz : (t.activeStack[0]!).toNat < t.fvarParent.size := by
      have := hsv.2.2.2.2.2.1; have := hsv.2.2.2.2.2.2.2.2.1; omega
    obtain ⟨k, hk⟩ : ∃ k, (t.activeStack[0]!).toNat = k + 1 := ⟨(t.activeStack[0]!).toNat - 1, by omega⟩
    rw [hk]; unfold canonDepthLoop
    have hpar0 : (t.fvarParent.getD (k + 1) (0 : UInt32)).toNat = 0 := by
      rw [array_getD_eq_getElem! _ _ _ (hk ▸ hparSz), ← hk]
      simpa using hac 0 hm
    dsimp only
    rw [hpar0]
    simp only [↓reduceIte]
  | m + 1, hm => by
    unfold canonDepth
    have ⟨hvPos, hvLt⟩ := hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (m + 1) hm
    have hparSz : (t.activeStack[m + 1]!).toNat < t.fvarParent.size := by
      have := hsv.2.2.2.2.2.1; have := hsv.2.2.2.2.2.2.2.2.1; omega
    obtain ⟨k, hk⟩ : ∃ k, (t.activeStack[m + 1]!).toNat = k + 1 :=
      ⟨(t.activeStack[m + 1]!).toNat - 1, by omega⟩
    rw [hk]; unfold canonDepthLoop
    have hpar : (t.fvarParent.getD (k + 1) (0 : UInt32)).toNat = (t.activeStack[m]!).toNat := by
      rw [array_getD_eq_getElem! _ _ _ (hk ▸ hparSz), ← hk]
      simpa using hac (m + 1) hm
    have hprevPos : 0 < (t.activeStack[m]!).toNat :=
      (hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m (by omega)).1
    have hprevLt : (t.activeStack[m]!).toNat < k + 1 := by
      rw [← hk]; exact hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m (m + 1) (by omega) hm
    dsimp only
    rw [hpar]
    have hne0 : (t.activeStack[m]!).toNat ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    rw [canonDepthLoop_fuel_indep hsv k (t.activeStack[m]!).toNat (t.activeStack[m]!).toNat
          hprevPos (by omega) (Nat.le_refl _) (by omega)]
    exact congrArg (· + 1) (canonDepth_active hsv hac m (by omega))

/-- `canonDepth` is invariant under extending a session (`openBinder` / `closeBinder` / `resetActiveDepth`). -/
theorem canonDepth_ext {t t' : ScopedFVarTable} {ep : UInt32} (hsv : t.ScopeValid ep)
    (hsv' : t'.ScopeValid ep)
    (hmono : t.nextFVarId.toNat ≤ t'.nextFVarId.toNat)
    (hpar : ∀ v, v < t.nextFVarId.toNat → t'.fvarParent[v]! = t.fvarParent[v]!) :
    ∀ v, 0 < v → v < t.nextFVarId.toNat → canonDepth t' v = canonDepth t v := by
  have hloop : ∀ (f v : Nat), v ≤ f → 0 < v → v < t.nextFVarId.toNat →
      canonDepthLoop t' f v = canonDepthLoop t f v := by
    intro f
    induction f with
    | zero => intro v hv1 hv2 _; omega
    | succ f ih =>
      intro v hv1 hv2 hv3
      unfold canonDepthLoop
      have hsz : v < t.fvarParent.size := by
        have := hsv.2.2.2.2.2.1; have := hsv.2.2.2.2.2.2.2.2.1; omega
      have hsz' : v < t'.fvarParent.size := by
        have := hsv'.2.2.2.2.2.1; have := hsv'.2.2.2.2.2.2.2.2.1; omega
      rw [array_getD_eq_getElem! _ v _ hsz, array_getD_eq_getElem! _ v _ hsz', hpar v hv3]
      dsimp only
      by_cases hp0 : (t.fvarParent[v]!).toNat = 0
      · simp only [hp0, ↓reduceIte]
      · simp only [hp0, ↓reduceIte]
        have hpLt : (t.fvarParent[v]!).toNat < v :=
          hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 v hv2 hv3
        rw [ih _ (by omega) (by omega) (by omega)]
  intro v hv1 hv2
  exact hloop v v (Nat.le_refl _) hv1 hv2

/-! ## 3. Checker-Fragment `KhmRules` + `PartialShift` Bidirectional Renaming Invariance -/

mutual

/-- Checker-fragment head reduction (`ConIx-KHM` subset of `Ix.Kernel.Rules.Red`). -/
inductive KhmRed (env : Env .anon) : Nat → Expr .anon → Expr .anon → Prop where
  | refl {d : Nat} {e : Expr .anon} : KhmRed env d e e
  | trans {d : Nat} {e₁ e₂ e₃ : Expr .anon} :
      KhmRed env d e₁ e₂ → KhmRed env d e₂ e₃ → KhmRed env d e₁ e₃
  | appFn {d : Nat} {f f' a : Expr .anon} :
      KhmRed env d f f' → KhmRed env d (.app f a) (.app f' a)
  | projArg {d : Nat} {sn : Key .anon} {i : Nat} {e e' : Expr .anon} :
      KhmRed env d e e' → KhmRed env d (.proj sn i e) (.proj sn i e')
  | betaGate {d : Nat} {ty body a : Expr .anon} {mb : BinderMeta} :
      mb.pw.isNever = true →
      KhmRed env d (.app (.lam ty body mb) a) (body.instantiate1 a)
  | beta {d : Nat} {ty body a ta : Expr .anon} {mb : BinderMeta} :
      KhmInfer env .io d a ta → KhmDefEq env d ta ty →
      KhmRed env d (.app (.lam ty body mb) a) (body.instantiate1 a)
  | delta {d : Nat} {e e' : Expr .anon} :
      unfoldDefinition env e = some e' → KhmRed env d e e'
  | natLit {d : Nat} {n : Nat} :
      natLitSupported env = true → KhmRed env d (.lit (.natVal n)) (natLitToConstructor n)
  | strLit {d : Nat} {s : String} :
      strLitSupported env = true → KhmRed env d (.lit (.strVal s)) (strLitToConstructor s)
  | natSucc {d : Nat} {a w : Expr .anon} {n : Nat} :
      natLitSupported env = true → KhmRed env d a w → rawNatLit? w = some n →
      KhmRed env d (.app (.const natSuccName []) a) (.lit (.natVal (n + 1)))
  | natPred {d : Nat} {a w : Expr .anon} {n : Nat} :
      natOpStored env natPredName = true → KhmRed env d a w → rawNatLit? w = some n →
      KhmRed env d (.app (.const natPredName []) a) (.lit (.natVal (n - 1)))
  | natOp {d : Nat} {c : Key .anon} {a wa b wb r : Expr .anon} {n₁ n₂ : Nat} :
      c ∈ natBinOpNames → natOpStored env c = true →
      KhmRed env d a wa → rawNatLit? wa = some n₁ →
      KhmRed env d b wb → rawNatLit? wb = some n₂ →
      natOpResult c n₁ n₂ = some r →
      KhmRed env d (.app (.app (.const c []) a) b) r
  | natAddSucc {d : Nat} {us : List Level} {b : Expr .anon} {k : Nat} :
      natLitSupported env = true → natAddTyOk (env.find? Ix.Kernel.natAddName) = true →
      KhmRed env d (.app (.app (.const Ix.Kernel.natAddName us) b) (.lit (.natVal (k + 1))))
        (.app (.const natSuccName []) (natAddLit b k))
  | natAddZero {d : Nat} {us : List Level} {b a w : Expr .anon} :
      natLitSupported env = true → natAddTyOk (env.find? Ix.Kernel.natAddName) = true →
      KhmRed env d a w → rawNatLit? w = some 0 →
      KhmRed env d (.app (.app (.const Ix.Kernel.natAddName us) b) a) b
  | proj {d : Nat} {sn : Key .anon} {i : Nat} {e : Expr .anon} {entry : ProjEntry .anon}
      {us : List Level} {cvC : ConstantVal .anon} {nP nF : Nat} :
      env.findProj? sn i = some entry →
      e.getAppFn = .const entry.ctor us →
      i < entry.numFields →
      e.getAppArgs.length = entry.numParams + entry.numFields →
      us.length = entry.levelParams.length →
      FireSem entry us →
      env.find? entry.ctor = some (.ctorInfo cvC nP nF) →
      KhmCerts env d true (cvC.type.instantiateLevelParams cvC.levelParams us) e.getAppArgs →
      KhmRed env d (.proj sn i e) (e.getAppArgs.getD (entry.numParams + i) (.bvar 0))
  | iota {d : Nat} {e : Expr .anon} {c : Key .anon} {us : List Level} {cv : ConstantVal .anon}
      {mI rP : Nat} {rules : List (RecRule .anon)} {major : Expr .anon} {cj : Key .anon}
      {usj : List Level} {cvj : ConstantVal .anon} {cnP cnF : Nat} {rl : RecRule .anon}
      {residual : Expr .anon} :
      e.getAppFn = .const c us →
      env.find? c = some (.recInfo cv mI rP rules) →
      e.getAppArgs.length = mI + 1 →
      us.length = cv.levelParams.length →
      KhmRed env d (e.getAppArgs.getD mI (.bvar 0)) major →
      major.getAppFn = .const cj usj →
      env.find? cj = some (.ctorInfo cvj cnP cnF) →
      rules.find? (fun r' => r'.ctor == cj) = some rl →
      major.getAppArgs.length = rl.ctorParams + rl.nfields →
      rl.fire ≠ .inert →
      (∀ φ, Level.EvalEqList φ usj
        (recFireComparands rl cv.levelParams us cvj.levelParams e.getAppArgs rP).1) →
      (rl.compareParams = true →
        KhmDefEqList env d (major.getAppArgs.take rl.ctorParams)
          (recFireComparands rl cv.levelParams us cvj.levelParams e.getAppArgs rP).2) →
      KhmCerts env d true (cv.type.instantiateLevelParams cv.levelParams us)
        (e.getAppArgs.take mI ++ [major]) →
      KhmCerts env d true (cvj.type.instantiateLevelParams cvj.levelParams usj)
        major.getAppArgs →
      (mI ≠ rP →
        piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj)
          major.getAppArgs = some residual) →
      (mI ≠ rP →
        KhmDefEqList env d (residual.getAppArgs.drop rl.ctorParams)
          ((e.getAppArgs.take mI).drop rP)) →
      KhmRed env d e
        (Expr.mkAppN (rl.rhs.instantiateLevelParams cv.levelParams us)
          (e.getAppArgs.take rP ++ major.getAppArgs.drop rl.ctorParams))

/-- Checker-fragment definitional equality (`ConIx-KHM` subset of `Ix.Kernel.Rules.DefEq`). -/
inductive KhmDefEq (env : Env .anon) : Nat → Expr .anon → Expr .anon → Prop where
  | refl {d : Nat} {a : Expr .anon} : KhmDefEq env d a a
  | symm {d : Nat} {a b : Expr .anon} : KhmDefEq env d a b → KhmDefEq env d b a
  | redL {d : Nat} {a a' b : Expr .anon} :
      KhmRed env d a a' → KhmDefEq env d a' b → KhmDefEq env d a b
  | sort {d : Nat} {u v : Level} :
      (∀ φ, Level.eval φ u = Level.eval φ v) → KhmDefEq env d (.sort u) (.sort v)
  | fvar {d i : Nat} {ty₁ ty₂ : Expr .anon} :
      KhmDefEq env d (.fvar i ty₁) (.fvar i ty₂)
  | const {d : Nat} {n : Key .anon} {us us' : List Level} :
      (∀ φ, Level.EvalEqList φ us us') → KhmDefEq env d (.const n us) (.const n us')
  | natZero {d : Nat} : KhmDefEq env d (.lit (.natVal 0)) (.const natZeroName [])
  | natSucc {d : Nat} {k : Nat} {x : Expr .anon} :
      KhmDefEq env d (.lit (.natVal k)) x →
      KhmDefEq env d (.lit (.natVal (k + 1))) (.app (.const natSuccName []) x)
  | natOffset {d : Nat} {a b ba bb : Expr .anon} {k : Nat} :
      natLitSupported env = true →
      (natOffsetAdd a = true ∨ natOffsetAdd b = true →
        natAddTyOk (env.find? Ix.Kernel.natAddName) = true) →
      natOffsetOf a = some (ba, k) → natOffsetOf b = some (bb, k) →
      KhmDefEq env d ba bb → KhmDefEq env d a b
  | forallE {d : Nat} {ty₁ body₁ ty₂ body₂ : Expr .anon} {m₁ m₂ : BinderMeta} :
      KhmDefEq env d ty₁ ty₂ →
      KhmDefEq env (d + 1) (body₁.instantiate1 (.fvar d ty₂))
        (body₂.instantiate1 (.fvar d ty₂)) →
      m₁.pw = m₂.pw →
      KhmDefEq env d (.forallE ty₁ body₁ m₁) (.forallE ty₂ body₂ m₂)
  | lam {d : Nat} {ty₁ body₁ ty₂ body₂ : Expr .anon} {m₁ m₂ : BinderMeta} :
      KhmDefEq env d ty₁ ty₂ →
      KhmDefEq env (d + 1) (body₁.instantiate1 (.fvar d ty₂))
        (body₂.instantiate1 (.fvar d ty₂)) →
      m₁.pw = m₂.pw →
      KhmDefEq env d (.lam ty₁ body₁ m₁) (.lam ty₂ body₂ m₂)
  | app {d : Nat} {f₁ a₁ f₂ a₂ : Expr .anon} :
      KhmDefEq env d f₁ f₂ → KhmDefEq env d a₁ a₂ →
      KhmDefEq env d (.app f₁ a₁) (.app f₂ a₂)
  | proj {d : Nat} {s : Key .anon} {i : Nat} {e₁ e₂ : Expr .anon} :
      KhmDefEq env d e₁ e₂ → KhmDefEq env d (.proj s i e₁) (.proj s i e₂)
  | eta {d : Nat} {ty₁ body₁ b tb ty₂ B : Expr .anon} {m₁ m₂ : BinderMeta} :
      KhmInfer env .io d b tb → KhmRed env d tb (.forallE ty₂ B m₂) →
      KhmDefEq env d ty₂ ty₁ →
      KhmDefEq env (d + 1) (body₁.instantiate1 (.fvar d ty₁)) (.app b (.fvar d ty₁)) →
      m₁.pw = m₂.pw →
      KhmDefEq env d (.lam ty₁ body₁ m₁) b
  | proofFast {d : Nat} {a b : Expr .anon} :
      isProofFast env.find? a = true → isProofFast env.find? b = true →
      KhmDefEq env d a b
  | proofIrrel {d : Nat} {a ta tta b tb ttb : Expr .anon} {u v : Level} :
      KhmInfer env .io d a ta → KhmInfer env .io d ta tta →
      KhmRed env d tta (.sort u) → (∀ φ, Level.eval φ u = 0) →
      KhmInfer env .io d b tb → KhmInfer env .io d tb ttb →
      KhmRed env d ttb (.sort v) → (∀ φ, Level.eval φ v = 0) →
      KhmDefEq env d a b
  | unitLike {d : Nat} {a ta wta b tb wtb : Expr .anon} :
      KhmInfer env .io d a ta → KhmRed env d ta wta → isUnitLikeTy env wta = true →
      KhmInfer env .io d b tb → KhmRed env d tb wtb → isUnitLikeTy env wtb = true →
      KhmDefEq env d a b
  | structEta {d : Nat} {a b tb wtb : Expr .anon} {c : Key .anon} {us : List Level}
      {cvc : ConstantVal .anon} {cnP cnF : Nat} {T : Key .anon} {us' : List Level}
      {cvT : ConstantVal .anon} {caps : Ix.Kernel.IndCaps .anon} :
      KhmInfer env .io d b tb → KhmRed env d tb wtb →
      a.getAppFn = .const c us →
      env.find? c = some (.ctorInfo cvc cnP cnF) →
      a.getAppArgs.length = cnP + cnF →
      wtb.getAppFn = .const T us' →
      env.find? T = some (.indInfo cvT caps) →
      caps.eta = true → caps.etaCtor = some c →
      Ix.Kernel.reservedBasisNames.contains T = false →
      Ix.Kernel.reservedBasisNames.contains c = false →
      wtb.getAppArgs.length = caps.etaParams →
      us'.length = cvT.levelParams.length →
      cvc.levelParams = cvT.levelParams →
      Ix.Kernel.towerSlotsAll env T caps.etaFields = true →
      (∀ φ, Level.EvalEqList φ us us') →
      KhmCerts env d false (cvT.type.instantiateLevelParams cvT.levelParams us') wtb.getAppArgs →
      KhmDefEqList env d (a.getAppArgs.take caps.etaParams) wtb.getAppArgs →
      KhmDefEqList env d (a.getAppArgs.drop caps.etaParams)
        ((List.range caps.etaFields).map fun j => .proj T j b) →
      KhmDefEq env d a b
  | structUnit {d : Nat} {a ta wta b tb wtb : Expr .anon} {T : Key .anon}
      {us' : List Level} {cvT : ConstantVal .anon} {caps : Ix.Kernel.IndCaps .anon} :
      KhmInfer env .io d a ta → KhmRed env d ta wta →
      wta.getAppFn = .const T us' →
      env.find? T = some (.indInfo cvT caps) →
      caps.unitlike = true →
      Ix.Kernel.reservedBasisNames.contains T = false →
      wta.getAppArgs.length = caps.unitParams →
      us'.length = cvT.levelParams.length →
      KhmInfer env .io d b tb → KhmRed env d tb wtb →
      KhmDefEq env d wta wtb →
      KhmCerts env d false (cvT.type.instantiateLevelParams cvT.levelParams us') wta.getAppArgs →
      KhmDefEq env d a b

/-- Checker-fragment type inference (`ConIx-KHM` subset of `Ix.Kernel.Rules.Infer`). -/
inductive KhmInfer (env : Env .anon) : Grade → Nat → Expr .anon → Expr .anon → Prop where
  | sort {g : Grade} {d : Nat} {u : Level} :
      KhmInfer env g d (.sort u) (.sort (.succ u))
  | fvar {g : Grade} {d idx : Nat} {ty : Expr .anon} :
      idx < d → KhmInfer env g d (.fvar idx ty) ty
  | const {g : Grade} {d : Nat} {n : Key .anon} {us : List Level} {ci : ConstantInfo .anon} :
      env.find? n = some ci → ci.isTowerEntry = false →
      us.length = ci.toConstantVal.levelParams.length →
      KhmInfer env g d (.const n us)
        (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
  | natLit {g : Grade} {d n : Nat} :
      natLitSupported env = true → KhmInfer env g d (.lit (.natVal n)) (.const natName [])
  | strLit {g : Grade} {d : Nat} {s : String} :
      strLitSupported env = true → KhmInfer env g d (.lit (.strVal s)) (.const stringName [])
  | forallE {g : Grade} {d : Nat} {ty body s bs : Expr .anon} {u v : Level} {mb : BinderMeta} :
      KhmInfer env g d ty s → KhmRed env d s (.sort u) →
      KhmInfer env g (d + 1) (body.instantiate1 (.fvar d ty)) bs →
      KhmRed env (d + 1) bs (.sort v) →
      Level.zeronessOf v = mb.pw →
      KhmInfer env g d (.forallE ty body mb) (.sort (.imax u v))
  | lam {g : Grade} {d : Nat} {ty body s bt btt : Expr .anon} {u v : Level} {mb : BinderMeta} :
      (g = .full → KhmInfer env .full d ty s) →
      (g = .full → KhmRed env d s (.sort u)) →
      KhmInfer env g (d + 1) (body.instantiate1 (.fvar d ty)) bt →
      (∀ pwI, body.lamPw = some pwI → mb.pw = pwI) →
      (body.lamPw = none → KhmInfer env .io (d + 1) bt btt) →
      (body.lamPw = none → KhmRed env (d + 1) btt (.sort v)) →
      (body.lamPw = none → Level.zeronessOf v = mb.pw) →
      KhmInfer env g d (.lam ty body mb) (.forallE ty (bt.abstract1 d) mb)
  | lamPW {g : Grade} {d : Nat} {ty body s bt : Expr .anon} {u : Level} {mb : BinderMeta} :
      (g = .full → KhmInfer env .full d ty s) →
      (g = .full → KhmRed env d s (.sort u)) →
      KhmInfer env g (d + 1) (body.instantiate1 (.fvar d ty)) bt →
      body.lamPw = none →
      typeSortPW env.find? bt = some mb.pw →
      KhmInfer env g d (.lam ty body mb) (.forallE ty (bt.abstract1 d) mb)
  | app {g : Grade} {d : Nat} {f a tf ty body ta : Expr .anon} {mt : BinderMeta} :
      KhmInfer env g d f tf → KhmRed env d tf (.forallE ty body mt) →
      KhmInfer env g d a ta → KhmDefEq env d ta ty →
      KhmInfer env g d (.app f a) (body.instantiate1 a)
  | appSkip {d : Nat} {f a tf ty body : Expr .anon} {mt : BinderMeta} :
      KhmInfer env .io d f tf → KhmRed env d tf (.forallE ty body mt) →
      mt.pw.isNever = true →
      KhmInfer env .io d (.app f a) (body.instantiate1 a)
  | proj {g : Grade} {d : Nat} {sn : Key .anon} {i : Nat} {pe tpe te : Expr .anon}
      {us : List Level} {entry : ProjEntry .anon} :
      KhmInfer env g d pe tpe → KhmRed env d tpe te →
      te.getAppFn = .const sn us →
      env.findProj? sn i = some entry →
      te.getAppArgs.length = entry.numParams →
      us.length = entry.levelParams.length →
      FireSem entry us →
      KhmInfer env g d (.proj sn i pe) (entry.typeAt us te.getAppArgs pe)

/-- Checker-fragment telescope certificate (`ConIx-KHM` subset of `Ix.Kernel.Rules.Certs`). -/
inductive KhmCerts (env : Env .anon) : Nat → Bool → Expr .anon → List (Expr .anon) → Prop where
  | nil {d : Nat} {lic : Bool} {T : Expr .anon} : KhmCerts env d lic T []
  | skip {d : Nat} {lic : Bool} {ty body arg : Expr .anon} {mb : BinderMeta}
      {rest : List (Expr .anon)} :
      lic = true → mb.pw.isNever = true →
      KhmCerts env d lic (body.instantiate1 arg) rest →
      KhmCerts env d lic (.forallE ty body mb) (arg :: rest)
  | cert {d : Nat} {lic : Bool} {ty body arg ta : Expr .anon} {mb : BinderMeta}
      {rest : List (Expr .anon)} :
      KhmInfer env .io d arg ta → KhmDefEq env d ta ty →
      KhmCerts env d lic (body.instantiate1 arg) rest →
      KhmCerts env d lic (.forallE ty body mb) (arg :: rest)

/-- Checker-fragment pairwise conversion (`ConIx-KHM` subset of `Ix.Kernel.Rules.DefEqList`). -/
inductive KhmDefEqList (env : Env .anon) : Nat → List (Expr .anon) → List (Expr .anon) → Prop where
  | nil {d : Nat} : KhmDefEqList env d [] []
  | cons {d : Nat} {a b : Expr .anon} {as bs : List (Expr .anon)} :
      KhmDefEq env d a b → KhmDefEqList env d as bs →
      KhmDefEqList env d (a :: as) (b :: bs)

end

/-! ### Exact Embeddings into `Ix.Kernel.Rules` -/

mutual

theorem KhmRed.toRules {env : Env .anon} :
    ∀ {d : Nat} {e e' : Expr .anon}, KhmRed env d e e' → Red env d e e'
  | _, _, _, .refl => .refl
  | _, _, _, .trans h1 h2 => .trans h1.toRules h2.toRules
  | _, _, _, .appFn h => .appFn h.toRules
  | _, _, _, .projArg h => .projArg h.toRules
  | _, _, _, .betaGate h => .betaGate h
  | _, _, _, .beta h1 h2 => .beta h1.toRules h2.toRules
  | _, _, _, .delta h => .delta h
  | _, _, _, .natLit h => .natLit h
  | _, _, _, .strLit h => .strLit h
  | _, _, _, .natSucc h1 h2 h3 => .natSucc h1 h2.toRules h3
  | _, _, _, .natPred h1 h2 h3 => .natPred h1 h2.toRules h3
  | _, _, _, .natOp h1 h2 h3 h4 h5 h6 h7 => .natOp h1 h2 h3.toRules h4 h5.toRules h6 h7
  | _, _, _, .natAddSucc h1 h2 => .natAddSucc h1 h2
  | _, _, _, .natAddZero h1 h2 h3 h4 => .natAddZero h1 h2 h3.toRules h4
  | _, _, _, .proj h1 h2 h3 h4 h5 h6 h7 h8 => .proj h1 h2 h3 h4 h5 h6 h7 h8.toRules
  | _, _, _, .iota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
    .iota h1 h2 h3 h4 h5.toRules h6 h7 h8 h9 h10 h11
      (fun hc => (h12 hc).toRules) h13.toRules h14.toRules h15 (fun hne => (h16 hne).toRules)

theorem KhmDefEq.toRules {env : Env .anon} :
    ∀ {d : Nat} {a b : Expr .anon}, KhmDefEq env d a b → DefEq env d a b
  | _, _, _, .refl => .refl
  | _, _, _, .symm h => .symm h.toRules
  | _, _, _, .redL h1 h2 => .redL h1.toRules h2.toRules
  | _, _, _, .sort h => .sort h
  | _, _, _, .fvar => .fvar
  | _, _, _, .const h => .const h
  | _, _, _, .natZero => .natZero
  | _, _, _, .natSucc h => .natSucc h.toRules
  | _, _, _, .natOffset h1 h2 h3 h4 h5 => .natOffset h1 h2 h3 h4 h5.toRules
  | _, _, _, .forallE h1 h2 h3 => .forallE h1.toRules h2.toRules h3
  | _, _, _, .lam h1 h2 h3 => .lam h1.toRules h2.toRules h3
  | _, _, _, .app h1 h2 => .app h1.toRules h2.toRules
  | _, _, _, .proj h => .proj h.toRules
  | _, _, _, .eta h1 h2 h3 h4 h5 => .eta h1.toRules h2.toRules h3.toRules h4.toRules h5
  | _, _, _, .proofFast h1 h2 => .proofFast h1 h2
  | _, _, _, .proofIrrel h1 h2 h3 h4 h5 h6 h7 h8 =>
    .proofIrrel h1.toRules h2.toRules h3.toRules h4 h5.toRules h6.toRules h7.toRules h8
  | _, _, _, .unitLike h1 h2 h3 h4 h5 h6 =>
    .unitLike h1.toRules h2.toRules h3 h4.toRules h5.toRules h6
  | _, _, _, .structEta h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 =>
    .structEta h1.toRules h2.toRules h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      (by simp [h15]) h16 h17.toRules
      (fun h => by rw [h15] at h; exact Bool.noConfusion h)
      h18.toRules (by unfold Ix.Kernel.etaProjs; simp [h15]; exact h19.toRules)
  | _, _, _, .structUnit h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    .structUnit h1.toRules h2.toRules h3 h4 h5 h6 h7 h8 h9.toRules h10.toRules h11.toRules h12.toRules

theorem KhmInfer.toRules {env : Env .anon} :
    ∀ {g : Grade} {d : Nat} {e t : Expr .anon}, KhmInfer env g d e t → Infer env g d e t
  | _, _, _, _, .sort => .sort
  | _, _, _, _, .fvar h => .fvar h
  | _, _, _, _, .const h1 h2 h3 => .const h1 h2 h3
  | _, _, _, _, .natLit h => .natLit h
  | _, _, _, _, .strLit h => .strLit h
  | _, _, _, _, .forallE h1 h2 h3 h4 h5 => .forallE h1.toRules h2.toRules h3.toRules h4.toRules h5
  | _, _, _, _, .lam h1 h2 h3 h4 h5 h6 h7 =>
    .lam (fun hg => (h1 hg).toRules) (fun hg => (h2 hg).toRules) h3.toRules h4
      (fun hn => (h5 hn).toRules) (fun hn => (h6 hn).toRules) h7
  | _, _, _, _, .lamPW h1 h2 h3 h4 h5 =>
    .lamPW (fun hg => (h1 hg).toRules) (fun hg => (h2 hg).toRules) h3.toRules h4 h5
  | _, _, _, _, .app h1 h2 h3 h4 => .app h1.toRules h2.toRules h3.toRules h4.toRules
  | _, _, _, _, .appSkip h1 h2 h3 => .appSkip h1.toRules h2.toRules h3
  | _, _, _, _, .proj h1 h2 h3 h4 h5 h6 h7 => .proj h1.toRules h2.toRules h3 h4 h5 h6 h7

theorem KhmCerts.toRules {env : Env .anon} :
    ∀ {d : Nat} {lic : Bool} {T : Expr .anon} {args : List (Expr .anon)},
      KhmCerts env d lic T args → Certs env d lic T args
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .skip h1 h2 h3 => .skip h1 h2 h3.toRules
  | _, _, _, _, .cert h1 h2 h3 => .cert h1.toRules h2.toRules h3.toRules

theorem KhmDefEqList.toRules {env : Env .anon} :
    ∀ {d : Nat} {as bs : List (Expr .anon)}, KhmDefEqList env d as bs → DefEqList env d as bs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h1 h2 => .cons h1.toRules h2.toRules

end

/-! ### `PartialShift` Bidirectional Renaming Invariance (Upward, Downward, & `d₂ = 0`) -/

/-- A partial binder-shift renaming `σ` from depth `d₁` to depth `d₂` over active domain `Dom`:
* `domLt`: every active variable in `Dom` is `< d₁`,
* `below`: `σ` maps every active variable in `Dom` strictly `< d₂`,
* `above`: `σ` shifts all binder positions `≥ d₁` rigidly to `(i - d₁) + d₂`.
Works BOTH upward (`d₁ ≤ d₂`) AND downward (`d₁ ≥ d₂`, including `d₂ = 0`!). -/
structure PartialShift (Dom : Nat → Prop) (σ : Nat → Nat) (d₁ d₂ : Nat) : Prop where
  domLt : ∀ i, Dom i → i < d₁
  below : ∀ i, Dom i → σ i < d₂
  above : ∀ i, d₁ ≤ i → σ i = (i - d₁) + d₂

namespace PartialShift

theorem openBinder {Dom : Nat → Prop} {σ : Nat → Nat} {d₁ d₂ : Nat}
    (h : PartialShift Dom σ d₁ d₂) :
    PartialShift (fun i => Dom i ∨ i = d₁) σ (d₁ + 1) (d₂ + 1) where
  domLt := fun i hi => by rcases hi with hi | rfl; exact Nat.lt_succ_of_lt (h.domLt i hi); omega
  below := fun i hi => by
    rcases hi with hi | rfl
    · exact Nat.lt_succ_of_lt (h.below i hi)
    · rw [h.above _ (Nat.le_refl _)]; omega
  above := fun i hi => by rw [h.above i (by omega)]; omega

theorem σ_at_d {Dom : Nat → Prop} {σ : Nat → Nat} {d₁ d₂ : Nat}
    (h : PartialShift Dom σ d₁ d₂) : σ d₁ = d₂ := by
  rw [h.above d₁ (Nat.le_refl _)]; omega

theorem inj_at_d {Dom : Nat → Prop} {σ : Nat → Nat} {d₁ d₂ : Nat}
    (h : PartialShift Dom σ d₁ d₂) :
    ∀ i, (Dom i ∨ d₁ ≤ i) → σ i = σ d₁ → i = d₁ := by
  intro i hi heq
  rw [h.σ_at_d] at heq
  rcases hi with hdom | hge
  · have := h.below i hdom; omega
  · rw [h.above i hge] at heq; omega

theorem renFV_open {Dom : Nat → Prop} {σ : Nat → Nat} {d₁ d₂ : Nat}
    (h : PartialShift Dom σ d₁ d₂) (b ty : Expr .anon) :
    (b.instantiate1 (.fvar d₁ ty)).renFV σ =
      (b.renFV σ).instantiate1 (.fvar d₂ (ty.renFV σ)) := by
  rw [Expr.renFV_instantiate1]
  show (b.renFV σ).instantiate1 (.fvar (σ d₁) (ty.renFV σ)) 0 = _
  rw [h.σ_at_d]

end PartialShift

private theorem fix_closed_renFV {env : Env .anon} (hsc : StoreClosed env) {σ : Nat → Nat}
    {e : Expr .anon} (h : StoreClosed env → e.hasFvar = false)
    (lps : List LevelParam) (us : List Level) :
    (e.instantiateLevelParams lps us).renFV σ = e.instantiateLevelParams lps us :=
  Expr.renFV_instantiateLevelParams_closed lps us (h hsc)

private theorem unfoldDefinition_renFV {env env' : Env .anon} (hExt : EnvExt env env')
    (hsc : StoreClosed env) (σ : Nat → Nat) {e e' : Expr .anon}
    (hu : unfoldDefinition env e = some e') :
    unfoldDefinition env' (e.renFV σ) = some (e'.renFV σ) := by
  unfold unfoldDefinition at hu ⊢
  split at hu
  · rename_i n us hfn
    cases hf : env.find? n with
    | none => rw [hf] at hu; exact nomatch hu
    | some c =>
      rw [hf] at hu
      cases c with
      | defnInfo cv value hint =>
        dsimp only at hu
        split at hu
        · next hlen =>
          obtain rfl := Option.some.inj hu
          rw [Expr.getAppFn_renFV_const hfn]
          dsimp only
          rw [hExt.find hf]
          dsimp only
          simp only [hlen, ↓reduceIte, Expr.renFV_mkAppN,
            fix_closed_renFV hsc (fun hs => hs.defn hf), Expr.getAppArgs_renFV]
        · exact nomatch hu
      | _ => exact nomatch hu
  · exact nomatch hu

private theorem unfoldDefinition_fVarsOrdered {env : Env .anon} (hsc : StoreClosed env)
    {S : Nat → Prop} {e e' : Expr .anon}
    (hu : unfoldDefinition env e = some e') (he : FVarsOrdered S e) : FVarsOrdered S e' := by
  unfold unfoldDefinition at hu
  split at hu
  · rename_i n us _
    cases hf : env.find? n with
    | none => rw [hf] at hu; exact nomatch hu
    | some c =>
      rw [hf] at hu
      cases c with
      | defnInfo cv value _ =>
        dsimp only at hu
        split at hu
        · obtain rfl := Option.some.inj hu
          exact fVarsOrdered_mkAppN _ _
            (fVarsOrdered_instantiateLevelParams _ _ (fVarsOrdered_of_not_hasFvar S (hsc.defn hf)))
            (fVarsOrdered_getAppArgs he)
        · exact nomatch hu
      | _ => exact nomatch hu
  · exact nomatch hu

private theorem recFireComparands_renFV_snd {env : Env .anon} (hsc : StoreClosed env)
    (σ : Nat → Nat) {k : Key .anon} {cv : ConstantVal .anon} {mI rP' : Nat}
    {rules : List (RecRule .anon)} (hf : env.find? k = some (.recInfo cv mI rP' rules))
    {rl : RecRule .anon} (hrl : rl ∈ rules) (lps : List LevelParam) (us : List Level)
    (cvjLps : List LevelParam) (args : List (Expr .anon)) (rP : Nat) :
    (recFireComparands rl lps us cvjLps (args.map (Expr.renFV σ)) rP).2 =
      (recFireComparands rl lps us cvjLps args rP).2.map (Expr.renFV σ) := by
  unfold recFireComparands
  split
  · next lvls pins hfire =>
    simp only [List.map_map]
    apply List.map_congr_left
    intro p hp
    simp only [Function.comp]
    rw [Expr.renFV_instSpine, List.map_take,
      fix_closed_renFV hsc (fun hs => (hs.rhs hf rl hrl).2 lvls pins hfire p hp)]
  · simp only [List.map_take]

private theorem recFireComparands_fVarsOrdered_snd {env : Env .anon} (hsc : StoreClosed env)
    {S : Nat → Prop} {k : Key .anon} {cv : ConstantVal .anon} {mI rP' : Nat}
    {rules : List (RecRule .anon)} (hf : env.find? k = some (.recInfo cv mI rP' rules))
    {rl : RecRule .anon} (hrl : rl ∈ rules) (lps : List LevelParam) (us : List Level)
    (cvjLps : List LevelParam) (args : List (Expr .anon)) (rP : Nat)
    (hargs : ∀ a ∈ args, FVarsOrdered S a) :
    ∀ x ∈ (recFireComparands rl lps us cvjLps args rP).2, FVarsOrdered S x := by
  have hinst : ∀ (as : List (Expr .anon)) (t : Nat) (e : Expr .anon),
      (∀ a ∈ as, FVarsOrdered S a) → FVarsOrdered S e → FVarsOrdered S (Expr.instSpine as t e) := by
    intro as
    induction as with
    | nil => intro _ _ _ he; exact he
    | cons a as ih =>
      intro t e has he
      exact ih (t - 1) _ (fun x hx => has x (List.Mem.tail _ hx))
        (fVarsOrdered_instantiate1 (has a (List.Mem.head _)) t he)
  unfold recFireComparands
  split
  · next lvls pins hfire =>
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact hinst _ (rP - 1) _ (fun a ha => hargs a (List.mem_of_mem_take ha))
      (fVarsOrdered_instantiateLevelParams _ _
        (fVarsOrdered_of_not_hasFvar S ((hsc.rhs hf rl hrl).2 lvls pins hfire p hp)))
  · intro x hx; exact hargs x (List.mem_of_mem_take hx)

private theorem piResidual_fVarsOrdered {S : Nat → Prop} :
    ∀ (args : List (Expr .anon)) (T r : Expr .anon),
      piResidual T args = some r →
      FVarsOrdered S T → (∀ a ∈ args, FVarsOrdered S a) → FVarsOrdered S r
  | [], T, r, h, hT, _ => by
    simp only [piResidual, Option.some.injEq] at h; subst h; exact hT
  | a :: as, .forallE _ b _, r, h, ⟨_, hb⟩, has =>
    piResidual_fVarsOrdered as _ r h
      (fVarsOrdered_instantiate1 (has a (List.Mem.head _)) 0 hb)
      (fun x hx => has x (List.Mem.tail _ hx))
  | _ :: _, .bvar _, _, h, _, _ | _ :: _, .fvar _ _, _, h, _, _ | _ :: _, .sort _, _, h, _, _
  | _ :: _, .const _ _, _, h, _, _ | _ :: _, .app _ _, _, h, _, _ | _ :: _, .lam _ _ _, _, h, _, _
  | _ :: _, .letE _ _ _ _, _, h, _, _ | _ :: _, .lit _, _, h, _, _ | _ :: _, .proj _ _ _, _, h, _, _ =>
    by simp [piResidual] at h

private theorem typeAt_renFV {env : Env .anon} (hsc : StoreClosed env) (σ : Nat → Nat)
    {sn : Key .anon} {i : Nat} {entry : ProjEntry .anon}
    (hent : env.findProj? sn i = some entry) (us : List Level) (targs : List (Expr .anon))
    (pe : Expr .anon) :
    (entry.typeAt us targs pe).renFV σ = entry.typeAt us (targs.map (Expr.renFV σ)) (pe.renFV σ) := by
  unfold ProjEntry.typeAt
  rw [Expr.renFV_instantiateList _ _ (Nat.le_refl _),
      fix_closed_renFV hsc (fun hs => hs.proj hent)]
  simp [List.map_reverse]

private theorem typeAt_fVarsOrdered {env : Env .anon} (hsc : StoreClosed env) {S : Nat → Prop}
    {sn : Key .anon} {i : Nat} {entry : ProjEntry .anon}
    (hent : env.findProj? sn i = some entry) (us : List Level) (targs : List (Expr .anon))
    (pe : Expr .anon) (htargs : ∀ a ∈ targs, FVarsOrdered S a) (hpe : FVarsOrdered S pe) :
    FVarsOrdered S (entry.typeAt us targs pe) := by
  unfold ProjEntry.typeAt
  refine fVarsOrdered_instantiateList (fun v hv => ?_) 0
    (fVarsOrdered_instantiateLevelParams _ _ (fVarsOrdered_of_not_hasFvar S (hsc.proj hent)))
  simp only [List.mem_cons, List.mem_reverse] at hv
  rcases hv with rfl | hv
  · exact hpe
  · exact htargs v hv

private theorem fVarsOrdered_fvar_open {S : Nat → Prop} {d : Nat} {ty : Expr .anon}
    (hS : ∀ i, S i → i < d) (hty : FVarsOrdered S ty) :
    FVarsOrdered (fun i => S i ∨ i = d) (.fvar d ty) :=
  ⟨Or.inr rfl, fVarsOrdered_mono (fun j hj => ⟨Or.inl hj, hS j hj⟩) hty⟩

private theorem hasFvar_false_of_renFV_succ {md : Ix.Kernel.Mode} {e : Expr md} :
    e.renFV (fun i => i + 1) = e → e.hasFvar = false := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar i _ _ => intro h; simp only [Expr.renFV, Expr.fvar.injEq] at h; omega
  | app _ _ ih1 ih2 =>
    intro h; injection h with h1 h2; simp [Expr.hasFvar, ih1 h1, ih2 h2]
  | lam _ _ _ ih1 ih2 =>
    intro h; injection h with h1 h2; simp [Expr.hasFvar, ih1 h1, ih2 h2]
  | forallE _ _ _ ih1 ih2 =>
    intro h; injection h with h1 h2; simp [Expr.hasFvar, ih1 h1, ih2 h2]
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro h; injection h with h1 h2 h3; simp [Expr.hasFvar, ih1 h1, ih2 h2, ih3 h3]
  | proj _ _ _ ih => intro h; injection h with _ _ h1; exact ih h1

/- Preserve `FVarsOrdered S` through `KhmRed` and `KhmInfer` for any `S ⊆ (· < d)`. -/
mutual

theorem khmRed_fVarsOrdered {env : Env .anon} (hsc : StoreClosed env) :
    ∀ {d : Nat} {e e' : Expr .anon}, KhmRed env d e e' →
      ∀ {S : Nat → Prop}, (∀ i, S i → i < d) → FVarsOrdered S e → FVarsOrdered S e'
  | _, _, _, .refl, _, _, he => he
  | _, _, _, .trans h1 h2, _, hS, he =>
    khmRed_fVarsOrdered hsc h2 hS (khmRed_fVarsOrdered hsc h1 hS he)
  | _, _, _, .appFn h, _, hS, ⟨hf, ha⟩ => ⟨khmRed_fVarsOrdered hsc h hS hf, ha⟩
  | _, _, _, .projArg h, _, hS, he => khmRed_fVarsOrdered hsc h hS he
  | _, _, _, .betaGate _, _, _, ⟨⟨_, hb⟩, ha⟩ => fVarsOrdered_instantiate1 ha 0 hb
  | _, _, _, .beta _ _, _, _, ⟨⟨_, hb⟩, ha⟩ => fVarsOrdered_instantiate1 ha 0 hb
  | _, _, _, .delta hu, _, _, he => unfoldDefinition_fVarsOrdered hsc hu he
  | _, _, _, .natLit (n := n) _, _, _, _ =>
    fVarsOrdered_of_not_hasFvar _ (by cases n <;> rfl)
  | _, _, _, .strLit (s := s) _, _, _, _ =>
    fVarsOrdered_of_not_hasFvar _ (Ix.Kernel.strLitToConstructor_hasFvar s)
  | _, _, _, .natSucc _ _ _, _, _, _ => trivial
  | _, _, _, .natPred _ _ _, _, _, _ => trivial
  | _, _, _, .natOp _ _ _ _ _ _ hr, _, _, _ =>
    fVarsOrdered_of_not_hasFvar _ (hasFvar_false_of_renFV_succ (Expr.renFV_of_natOpResult hr))
  | _, _, _, .natAddSucc (k := k) _ _, _, _, ⟨⟨_, hb⟩, _⟩ => by
    cases k with
    | zero => exact ⟨trivial, hb⟩
    | succ k' => exact ⟨trivial, ⟨⟨trivial, hb⟩, trivial⟩⟩
  | _, _, _, .natAddZero _ _ _ _, _, _, ⟨⟨_, hb⟩, _⟩ => hb
  | _, _, _, .proj (e := e) _ _ _ _ _ _ _ _, _, _, he =>
    fVarsOrdered_getAppArgs_getD (e := e) he _
  | _, _, _, .iota _ hrec _ _ hmaj _ _ hrule _ _ _ _ _ _ _ _, _, hS, he => by
    have hrl := List.mem_of_find?_eq_some hrule
    have hmajO := khmRed_fVarsOrdered hsc hmaj hS (fVarsOrdered_getAppArgs_getD he _)
    refine fVarsOrdered_mkAppN _ _
      (fVarsOrdered_instantiateLevelParams _ _ (fVarsOrdered_of_not_hasFvar _ (hsc.rhs hrec _ hrl).1)) ?_
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact fVarsOrdered_getAppArgs he x (List.mem_of_mem_take hx)
    · exact fVarsOrdered_getAppArgs hmajO x (List.mem_of_mem_drop hx)

theorem khmInfer_fVarsOrdered {env : Env .anon} (hsc : StoreClosed env) :
    ∀ {g : Grade} {d : Nat} {e t : Expr .anon}, KhmInfer env g d e t →
      ∀ {S : Nat → Prop}, (∀ i, S i → i < d) → FVarsOrdered S e → FVarsOrdered S t
  | _, _, _, _, .sort, _, _, _ => trivial
  | _, _, _, _, .fvar _, _, _, ⟨_, hty⟩ => fVarsOrdered_mono (fun _ h => h.1) hty
  | _, _, _, _, .const hf _ _, _, _, _ =>
    fVarsOrdered_instantiateLevelParams _ _ (fVarsOrdered_of_not_hasFvar _ (hsc.type hf))
  | _, _, _, _, .natLit _, _, _, _ => trivial
  | _, _, _, _, .strLit _, _, _, _ => trivial
  | _, _, _, _, .forallE _ _ _ _ _, _, _, _ => trivial
  | _, d, _, _, .lam _ _ hbt _ _ _ _, S, hS, ⟨hty, hb⟩ => by
    have hS' : ∀ i, (S i ∨ i = d) → i < d + 1 := by
      rintro i (hi | rfl); exact Nat.lt_succ_of_lt (hS i hi); omega
    have hopen : FVarsOrdered (fun i => S i ∨ i = d) (Expr.instantiate1 _ (.fvar d _) 0) :=
      fVarsOrdered_instantiate1 (fVarsOrdered_fvar_open hS hty) 0
        (fVarsOrdered_mono (fun _ h => Or.inl h) hb)
    have hbtO := khmInfer_fVarsOrdered hsc hbt hS' hopen
    exact ⟨hty, fVarsOrdered_abstract1_top hS 0 hbtO⟩
  | _, d, _, _, .lamPW _ _ hbt _ _, S, hS, ⟨hty, hb⟩ => by
    have hS' : ∀ i, (S i ∨ i = d) → i < d + 1 := by
      rintro i (hi | rfl); exact Nat.lt_succ_of_lt (hS i hi); omega
    have hopen : FVarsOrdered (fun i => S i ∨ i = d) (Expr.instantiate1 _ (.fvar d _) 0) :=
      fVarsOrdered_instantiate1 (fVarsOrdered_fvar_open hS hty) 0
        (fVarsOrdered_mono (fun _ h => Or.inl h) hb)
    have hbtO := khmInfer_fVarsOrdered hsc hbt hS' hopen
    exact ⟨hty, fVarsOrdered_abstract1_top hS 0 hbtO⟩
  | _, _, _, _, .app htf hw _ _, _, hS, ⟨hf, ha⟩ => by
    have ⟨_, hbod⟩ := khmRed_fVarsOrdered hsc hw hS (khmInfer_fVarsOrdered hsc htf hS hf)
    exact fVarsOrdered_instantiate1 ha 0 hbod
  | _, _, _, _, .appSkip htf hw _, _, hS, ⟨hf, ha⟩ => by
    have ⟨_, hbod⟩ := khmRed_fVarsOrdered hsc hw hS (khmInfer_fVarsOrdered hsc htf hS hf)
    exact fVarsOrdered_instantiate1 ha 0 hbod
  | _, _, _, _, .proj htpe hte _ hent _ _ _, _, hS, hpe => by
    have hteO := khmRed_fVarsOrdered hsc hte hS (khmInfer_fVarsOrdered hsc htpe hS hpe)
    exact typeAt_fVarsOrdered hsc hent _ _ _ (fVarsOrdered_getAppArgs hteO) hpe

end

private theorem natOffsetOf_fVarsOrdered {S : Nat → Prop} :
    ∀ {e bx : Expr .anon} {kx : Nat},
      FVarsOrdered S e → natOffsetOf e = some (bx, kx) → FVarsOrdered S bx
  | .lit (.natVal _), _, _, _, ho => by simp [natOffsetOf] at ho; obtain ⟨rfl, _⟩ := ho; trivial
  | .app (.const c _) x, _, _, ⟨_, hOx⟩, ho => by
    unfold natOffsetOf at ho
    split at ho
    · injection ho with h1; unfold natOffsetStep at h1
      cases hox : natOffsetOf x with
      | none => rw [hox] at h1; injection h1 with hbx _; subst hbx; exact hOx
      | some p => rw [hox] at h1; injection h1 with hbx _; subst hbx; exact natOffsetOf_fVarsOrdered hOx hox
    · exact nomatch ho
  | .app (.app (.const c _) x) (.lit (.natVal _)), _, _, ⟨⟨_, hOx⟩, _⟩, ho => by
    unfold natOffsetOf at ho
    split at ho
    · injection ho with h1; unfold natOffsetStep at h1
      cases hox : natOffsetOf x with
      | none => rw [hox] at h1; injection h1 with hbx _; subst hbx; exact hOx
      | some p => rw [hox] at h1; injection h1 with hbx _; subst hbx; exact natOffsetOf_fVarsOrdered hOx hox
    · exact nomatch ho
  | .bvar _, _, _, _, ho | .fvar _ _, _, _, _, ho | .sort _, _, _, _, ho | .const _ _, _, _, _, ho
  | .lam _ _ _, _, _, _, ho | .forallE _ _ _, _, _, _, ho | .letE _ _ _ _, _, _, _, ho
  | .lit (.strVal _), _, _, _, ho | .proj _ _ _, _, _, _, ho => by simp [natOffsetOf] at ho
  | .app (.bvar _) _, _, _, _, ho | .app (.fvar _ _) _, _, _, _, ho | .app (.sort _) _, _, _, _, ho
  | .app (.lam _ _ _) _, _, _, _, ho | .app (.forallE _ _ _) _, _, _, _, ho
  | .app (.letE _ _ _ _) _, _, _, _, ho | .app (.lit _) _, _, _, _, ho
  | .app (.proj _ _ _) _, _, _, _, ho => by simp [natOffsetOf] at ho
  | .app (.app (.bvar _) _) _, _, _, _, ho | .app (.app (.fvar _ _) _) _, _, _, _, ho
  | .app (.app (.sort _) _) _, _, _, _, ho | .app (.app (.app _ _) _) _, _, _, _, ho
  | .app (.app (.lam _ _ _) _) _, _, _, _, ho | .app (.app (.forallE _ _ _) _) _, _, _, _, ho
  | .app (.app (.letE _ _ _ _) _) _, _, _, _, ho | .app (.app (.lit _) _) _, _, _, _, ho
  | .app (.app (.proj _ _ _) _) _, _, _, _, ho => by simp [natOffsetOf] at ho
  | .app (.app (.const _ _) _) (.bvar _), _, _, _, ho | .app (.app (.const _ _) _) (.fvar _ _), _, _, _, ho
  | .app (.app (.const _ _) _) (.sort _), _, _, _, ho | .app (.app (.const _ _) _) (.const _ _), _, _, _, ho
  | .app (.app (.const _ _) _) (.app _ _), _, _, _, ho | .app (.app (.const _ _) _) (.lam _ _ _), _, _, _, ho
  | .app (.app (.const _ _) _) (.forallE _ _ _), _, _, _, ho | .app (.app (.const _ _) _) (.letE _ _ _ _), _, _, _, ho
  | .app (.app (.const _ _) _) (.lit (.strVal _)), _, _, _, ho | .app (.app (.const _ _) _) (.proj _ _ _), _, _, _, ho => by
    simp [natOffsetOf] at ho

/- Main Bidirectional Renaming Invariance Theorem (`PartialShift`). -/
mutual

/-- Bidirectional `PartialShift` renaming invariance for `KhmRed`. -/
theorem khmRed_renFV_shift {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env) :
    ∀ {d₁ : Nat} {e e' : Expr .anon}, KhmRed env d₁ e e' →
      ∀ {Dom : Nat → Prop} {σ : Nat → Nat} {d₂ : Nat},
        PartialShift Dom σ d₁ d₂ → FVarsOrdered Dom e →
        KhmRed env' d₂ (e.renFV σ) (e'.renFV σ)
  | _, _, _, .refl, _, _, _, _, _ => .refl
  | _, _, _, .trans h1 h2, _, _, _, hP, he =>
    .trans (khmRed_renFV_shift hExt hsc h1 hP he)
      (khmRed_renFV_shift hExt hsc h2 hP (khmRed_fVarsOrdered hsc h1 hP.domLt he))
  | _, _, _, .appFn h, _, _, _, hP, ⟨hf, _⟩ => .appFn (khmRed_renFV_shift hExt hsc h hP hf)
  | _, _, _, .projArg h, _, _, _, hP, he => .projArg (khmRed_renFV_shift hExt hsc h hP he)
  | _, _, _, .betaGate hnev, _, _, _, _, _ => by
    rw [Expr.renFV_instantiate1]; exact .betaGate hnev
  | _, _, _, .beta hta hd, _, _, _, hP, ⟨⟨hty, _⟩, ha⟩ => by
    rw [Expr.renFV_instantiate1]
    exact .beta (khmInfer_renFV_shift hExt hsc hta hP ha)
      (khmDefEq_renFV_shift hExt hsc hd hP (khmInfer_fVarsOrdered hsc hta hP.domLt ha) hty)
  | _, _, _, .delta hu, _, _, _, _, _ => .delta (unfoldDefinition_renFV hExt hsc _ hu)
  | _, _, _, .natLit h, _, _, _, _, _ => by
    rw [Expr.renFV_natLitToConstructor]; exact .natLit (hExt.natLitSupported_mono h)
  | _, _, _, .strLit h, _, _, _, _, _ => by
    rw [Ix.Kernel.Expr.renFV_strLitToConstructor]; exact .strLit (hExt.strLitSupported_mono h)
  | _, _, _, .natSucc hsup hw hn, _, _, _, hP, ⟨_, ha⟩ =>
    .natSucc (hExt.natLitSupported_mono hsup) (khmRed_renFV_shift hExt hsc hw hP ha)
      (by rw [Ix.Kernel.rawNatLit?_renFV]; exact hn)
  | _, _, _, .natPred hst hw hn, _, _, _, hP, ⟨_, ha⟩ =>
    .natPred (hExt.natOpStored_mono hst) (khmRed_renFV_shift hExt hsc hw hP ha)
      (by rw [Ix.Kernel.rawNatLit?_renFV]; exact hn)
  | _, _, _, .natOp hc hst hwa hn1 hwb hn2 hr, _, _, _, hP, ⟨⟨_, ha⟩, hb⟩ => by
    rw [Expr.renFV_of_natOpResult hr]
    exact .natOp hc (hExt.natOpStored_mono hst)
      (khmRed_renFV_shift hExt hsc hwa hP ha) (by rw [Ix.Kernel.rawNatLit?_renFV]; exact hn1)
      (khmRed_renFV_shift hExt hsc hwb hP hb) (by rw [Ix.Kernel.rawNatLit?_renFV]; exact hn2) hr
  | _, _, _, .natAddSucc (b := b) (k := k) hsup hty, _, σ, _, _, _ => by
    have hnl : (natAddLit b k).renFV σ = natAddLit (b.renFV σ) k := by
      cases k <;> rfl
    show KhmRed _ _ _ (.app (.const natSuccName []) ((natAddLit b k).renFV σ))
    rw [hnl]
    exact .natAddSucc (hExt.natLitSupported_mono hsup) (hExt.opt_mono (p := natAddTyOk) hty rfl)
  | _, _, _, .natAddZero hsup hty hw hn, _, _, _, hP, ⟨_, ha⟩ =>
    .natAddZero (hExt.natLitSupported_mono hsup) (hExt.opt_mono (p := natAddTyOk) hty rfl)
      (khmRed_renFV_shift hExt hsc hw hP ha) (by rw [Ix.Kernel.rawNatLit?_renFV]; exact hn)
  | _, _, _, .proj (e := e) (us := us) (cvC := cvC) hent hhead hi hlen hus hfire hctor hcerts, _, σ, _, hP, he => by
    have hc := khmCerts_renFV_shift hExt hsc hcerts hP
      (fVarsOrdered_instantiateLevelParams _ _ (fVarsOrdered_of_not_hasFvar _ (hsc.type hctor)))
      (fVarsOrdered_getAppArgs (e := e) he)
    have hfix : (cvC.type.instantiateLevelParams cvC.levelParams us).renFV σ =
        cvC.type.instantiateLevelParams cvC.levelParams us :=
      Expr.renFV_instantiateLevelParams_closed _ _ (hsc.type hctor)
    rw [hfix, ← Expr.getAppArgs_renFV] at hc
    rw [← Expr.getD_map_renFV, ← Expr.getAppArgs_renFV]
    exact .proj (hExt.findProj? hent) (Expr.getAppFn_renFV_const hhead) hi
      (by rw [Expr.getAppArgs_renFV, List.length_map]; exact hlen) hus hfire (hExt.find hctor) hc
  | _, _, _, .iota (e := e) (us := us) (cv := cv) (rP := rP) (rules := rules)
      (major := major) (usj := usj) (cvj := cvj) (rl := rl)
      hhead hrec hlen hus hmajor hmhead hctor hrule hmlen hfire hlv hparams hcertR hcertC
      hres hidx, _, σ, _, hP, he => by
    have hrl : rl ∈ rules := List.mem_of_find?_eq_some hrule
    have hmajO := khmRed_fVarsOrdered hsc hmajor hP.domLt (fVarsOrdered_getAppArgs_getD he _)
    have hfixRhs : (rl.rhs.instantiateLevelParams cv.levelParams us).renFV σ =
        rl.rhs.instantiateLevelParams cv.levelParams us :=
      Expr.renFV_instantiateLevelParams_closed _ _ (hsc.rhs hrec rl hrl).1
    have hfixRec : (cv.type.instantiateLevelParams cv.levelParams us).renFV σ =
        cv.type.instantiateLevelParams cv.levelParams us :=
      Expr.renFV_instantiateLevelParams_closed _ _ (hsc.type hrec)
    have hfixCtor : (cvj.type.instantiateLevelParams cvj.levelParams usj).renFV σ =
        cvj.type.instantiateLevelParams cvj.levelParams usj :=
      Expr.renFV_instantiateLevelParams_closed _ _ (hsc.type hctor)
    have hgoal : (Expr.mkAppN (rl.rhs.instantiateLevelParams cv.levelParams us)
        (e.getAppArgs.take rP ++ major.getAppArgs.drop rl.ctorParams)).renFV σ =
        Expr.mkAppN (rl.rhs.instantiateLevelParams cv.levelParams us)
          ((e.renFV σ).getAppArgs.take rP ++ (major.renFV σ).getAppArgs.drop rl.ctorParams) := by
      rw [Expr.renFV_mkAppN, hfixRhs,
          Expr.getAppArgs_renFV, Expr.getAppArgs_renFV, List.map_append, List.map_take, List.map_drop]
    rw [hgoal]
    have hmaj := khmRed_renFV_shift hExt hsc hmajor hP (fVarsOrdered_getAppArgs_getD he _)
    rw [← Expr.getD_map_renFV, ← Expr.getAppArgs_renFV] at hmaj
    have hcR := khmCerts_renFV_shift hExt hsc hcertR hP
      (fVarsOrdered_instantiateLevelParams _ _ (fVarsOrdered_of_not_hasFvar _ (hsc.type hrec)))
      (fun a ha => by
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact fVarsOrdered_getAppArgs he a (List.mem_of_mem_take ha)
        · exact hmajO)
    rw [hfixRec, List.map_append, List.map_take, ← Expr.getAppArgs_renFV] at hcR
    have hcC := khmCerts_renFV_shift hExt hsc hcertC hP
      (fVarsOrdered_instantiateLevelParams _ _ (fVarsOrdered_of_not_hasFvar _ (hsc.type hctor)))
      (fVarsOrdered_getAppArgs hmajO)
    rw [hfixCtor, ← Expr.getAppArgs_renFV] at hcC
    exact .iota (Expr.getAppFn_renFV_const hhead) (hExt.find hrec)
      (by rw [Expr.getAppArgs_renFV, List.length_map]; exact hlen) hus hmaj
      (Expr.getAppFn_renFV_const hmhead) (hExt.find hctor) hrule
      (by rw [Expr.getAppArgs_renFV, List.length_map]; exact hmlen) hfire
      (by rw [Expr.getAppArgs_renFV, Transport.comparands_fst]; exact hlv)
      (fun hc => by
        have h := khmDefEqList_renFV_shift hExt hsc (hparams hc) hP
          (fun a ha => fVarsOrdered_getAppArgs hmajO a (List.mem_of_mem_take ha))
          (recFireComparands_fVarsOrdered_snd hsc hrec hrl _ _ _ _ _ (fVarsOrdered_getAppArgs he))
        rw [List.map_take, ← Expr.getAppArgs_renFV,
            ← recFireComparands_renFV_snd hsc σ hrec hrl, ← Expr.getAppArgs_renFV] at h
        exact h)
      hcR hcC
      (fun hne => by
        have h := Expr.piResidual_renFV (ρ := σ) _ _ _ (hres hne)
        rw [hfixCtor, ← Expr.getAppArgs_renFV] at h
        exact h)
      (fun hne => by
        have hresO := piResidual_fVarsOrdered _ _ _ (hres hne)
          (fVarsOrdered_instantiateLevelParams _ _ (fVarsOrdered_of_not_hasFvar _ (hsc.type hctor)))
          (fVarsOrdered_getAppArgs hmajO)
        have h := khmDefEqList_renFV_shift hExt hsc (hidx hne) hP
          (fun a ha => fVarsOrdered_getAppArgs hresO a (List.mem_of_mem_drop ha))
          (fun a ha => fVarsOrdered_getAppArgs he a (List.mem_of_mem_take (List.mem_of_mem_drop ha)))
        rw [List.map_drop, List.map_drop, List.map_take, ← Expr.getAppArgs_renFV,
            ← Expr.getAppArgs_renFV] at h
        exact h)

/-- Bidirectional `PartialShift` renaming invariance for `KhmDefEq`. -/
theorem khmDefEq_renFV_shift {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env) :
    ∀ {d₁ : Nat} {a b : Expr .anon}, KhmDefEq env d₁ a b →
      ∀ {Dom : Nat → Prop} {σ : Nat → Nat} {d₂ : Nat},
        PartialShift Dom σ d₁ d₂ → FVarsOrdered Dom a → FVarsOrdered Dom b →
        KhmDefEq env' d₂ (a.renFV σ) (b.renFV σ)
  | _, _, _, .refl, _, _, _, _, _, _ => .refl
  | _, _, _, .symm h, _, _, _, hP, ha, hb => .symm (khmDefEq_renFV_shift hExt hsc h hP hb ha)
  | _, _, _, .redL hr hd, _, _, _, hP, ha, hb =>
    .redL (khmRed_renFV_shift hExt hsc hr hP ha)
      (khmDefEq_renFV_shift hExt hsc hd hP (khmRed_fVarsOrdered hsc hr hP.domLt ha) hb)
  | _, _, _, .sort h, _, _, _, _, _, _ => .sort h
  | _, _, _, .fvar, _, _, _, _, _, _ => .fvar
  | _, _, _, .const h, _, _, _, _, _, _ => .const h
  | _, _, _, .natZero, _, _, _, _, _, _ => .natZero
  | _, _, _, .natSucc h, _, _, _, hP, _, ⟨_, hx⟩ =>
    .natSucc (khmDefEq_renFV_shift hExt hsc h hP trivial hx)
  | _, _, _, .natOffset hsup hty ha hb hbase, _, _, _, hP, hOa, hOb =>
    .natOffset (hExt.natLitSupported_mono hsup)
      (fun h' => hExt.opt_mono (p := natAddTyOk)
        (hty (by simp only [Ix.Kernel.Rules.natOffsetAdd_renFV] at h'; exact h')) rfl)
      (by rw [Ix.Kernel.Rules.natOffsetOf_renFV, ha]; rfl)
      (by rw [Ix.Kernel.Rules.natOffsetOf_renFV, hb]; rfl)
      (khmDefEq_renFV_shift hExt hsc hbase hP (natOffsetOf_fVarsOrdered hOa ha) (natOffsetOf_fVarsOrdered hOb hb))
  | _, _, _, .forallE hty hbody hpw, _, _, _, hP, ⟨ht1, hb1⟩, ⟨ht2, hb2⟩ => by
    have hfv := fVarsOrdered_fvar_open hP.domLt ht2
    have h2 := khmDefEq_renFV_shift hExt hsc hbody hP.openBinder
      (fVarsOrdered_instantiate1 hfv 0 (fVarsOrdered_mono (fun _ h => Or.inl h) hb1))
      (fVarsOrdered_instantiate1 hfv 0 (fVarsOrdered_mono (fun _ h => Or.inl h) hb2))
    rw [hP.renFV_open, hP.renFV_open] at h2
    exact .forallE (khmDefEq_renFV_shift hExt hsc hty hP ht1 ht2) h2 hpw
  | _, _, _, .lam hty hbody hpw, _, _, _, hP, ⟨ht1, hb1⟩, ⟨ht2, hb2⟩ => by
    have hfv := fVarsOrdered_fvar_open hP.domLt ht2
    have h2 := khmDefEq_renFV_shift hExt hsc hbody hP.openBinder
      (fVarsOrdered_instantiate1 hfv 0 (fVarsOrdered_mono (fun _ h => Or.inl h) hb1))
      (fVarsOrdered_instantiate1 hfv 0 (fVarsOrdered_mono (fun _ h => Or.inl h) hb2))
    rw [hP.renFV_open, hP.renFV_open] at h2
    exact .lam (khmDefEq_renFV_shift hExt hsc hty hP ht1 ht2) h2 hpw
  | _, _, _, .app hf ha, _, _, _, hP, ⟨hf1, ha1⟩, ⟨hf2, ha2⟩ =>
    .app (khmDefEq_renFV_shift hExt hsc hf hP hf1 hf2)
      (khmDefEq_renFV_shift hExt hsc ha hP ha1 ha2)
  | _, _, _, .proj h, _, _, _, hP, h1, h2 => .proj (khmDefEq_renFV_shift hExt hsc h hP h1 h2)
  | d₁, _, _, .eta (b := b) (ty₁ := ty₁) htb hwtb hty hbody hpw, _, σ, d₂, hP, ⟨ht1, hb1⟩, hb => by
    have hfv := fVarsOrdered_fvar_open hP.domLt ht1
    have ⟨ht2, _⟩ := khmRed_fVarsOrdered hsc hwtb hP.domLt (khmInfer_fVarsOrdered hsc htb hP.domLt hb)
    have h2 := khmDefEq_renFV_shift hExt hsc hbody hP.openBinder
      (fVarsOrdered_instantiate1 hfv 0 (fVarsOrdered_mono (fun _ h => Or.inl h) hb1))
      ⟨fVarsOrdered_mono (fun _ h => Or.inl h) hb, hfv⟩
    have hap : (Expr.app b (.fvar d₁ ty₁)).renFV σ = .app (b.renFV σ) (.fvar d₂ (ty₁.renFV σ)) := by
      show Expr.app (b.renFV σ) (.fvar (σ d₁) (ty₁.renFV σ)) = _
      rw [hP.σ_at_d]
    rw [hP.renFV_open, hap] at h2
    exact .eta (khmInfer_renFV_shift hExt hsc htb hP hb)
      (khmRed_renFV_shift hExt hsc hwtb hP (khmInfer_fVarsOrdered hsc htb hP.domLt hb))
      (khmDefEq_renFV_shift hExt hsc hty hP ht2 ht1) h2 hpw
  | _, _, _, .proofFast h1 h2, _, _, _, _, _, _ =>
    .proofFast (by rw [Ix.Kernel.isProofFast_renFV]; exact hExt.isProofFast_mono h1)
      (by rw [Ix.Kernel.isProofFast_renFV]; exact hExt.isProofFast_mono h2)
  | _, _, _, .proofIrrel hta htta hu hu0 htb httb hv hv0, _, _, _, hP, ha, hb => by
    have htaO := khmInfer_fVarsOrdered hsc hta hP.domLt ha
    have httaO := khmInfer_fVarsOrdered hsc htta hP.domLt htaO
    have htbO := khmInfer_fVarsOrdered hsc htb hP.domLt hb
    have httbO := khmInfer_fVarsOrdered hsc httb hP.domLt htbO
    exact .proofIrrel (khmInfer_renFV_shift hExt hsc hta hP ha)
      (khmInfer_renFV_shift hExt hsc htta hP htaO)
      (khmRed_renFV_shift hExt hsc hu hP httaO) hu0
      (khmInfer_renFV_shift hExt hsc htb hP hb)
      (khmInfer_renFV_shift hExt hsc httb hP htbO)
      (khmRed_renFV_shift hExt hsc hv hP httbO) hv0
  | _, _, _, .unitLike hta hwta hua htb hwtb hub, _, _, _, hP, ha, hb =>
    .unitLike (khmInfer_renFV_shift hExt hsc hta hP ha)
      (khmRed_renFV_shift hExt hsc hwta hP (khmInfer_fVarsOrdered hsc hta hP.domLt ha))
      (by rw [Ix.Kernel.isUnitLikeTy_renFV]; exact hExt.isUnitLikeTy_mono hua)
      (khmInfer_renFV_shift hExt hsc htb hP hb)
      (khmRed_renFV_shift hExt hsc hwtb hP (khmInfer_fVarsOrdered hsc htb hP.domLt hb))
      (by rw [Ix.Kernel.isUnitLikeTy_renFV]; exact hExt.isUnitLikeTy_mono hub)
  | _, _, _, .structEta (a := a) (b := b) (wtb := wtb) (T := T) (us' := us') (cvT := cvT) (caps := caps)
      htb hwtb hfnA hctor hlenA hfnW hind heta hetaC hresT hresC hlenW hus' hlps htow hlv hcerts hparams hfields,
      Dom, σ, d₂, hP, ha, hb => by
    have htbO := khmInfer_fVarsOrdered hsc htb hP.domLt hb
    have hwtbO := khmRed_fVarsOrdered hsc hwtb hP.domLt htbO
    have htow' : Ix.Kernel.towerSlotsAll env' T caps.etaFields = true := by
      unfold Ix.Kernel.towerSlotsAll at htow ⊢
      rw [List.all_eq_true] at htow ⊢
      intro j hj; have h1 := htow j hj
      cases hf : env.findProj? T j with
      | none => simp [hf] at h1
      | some e => rw [hExt.findProj? hf]; rfl
    have hc := khmCerts_renFV_shift hExt hsc hcerts hP
      (fVarsOrdered_of_not_hasFvar _ (hasFvar_instantiateLevelParams _ _ (hsc.type hind)))
      (fVarsOrdered_getAppArgs hwtbO)
    have hfix : (cvT.type.instantiateLevelParams cvT.levelParams us').renFV σ =
        cvT.type.instantiateLevelParams cvT.levelParams us' :=
      fix_closed_renFV hsc (fun hs => hs.type hind) cvT.levelParams us'
    rw [hfix, ← Expr.getAppArgs_renFV] at hc
    have hp := khmDefEqList_renFV_shift hExt hsc hparams hP
      (fun x hx => fVarsOrdered_getAppArgs ha x (List.mem_of_mem_take hx))
      (fVarsOrdered_getAppArgs hwtbO)
    rw [List.map_take, ← Expr.getAppArgs_renFV, ← Expr.getAppArgs_renFV] at hp
    have hf := khmDefEqList_renFV_shift hExt hsc hfields hP
      (fun x hx => fVarsOrdered_getAppArgs ha x (List.mem_of_mem_drop hx))
      (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact hb)
    rw [List.map_drop, ← Expr.getAppArgs_renFV, List.map_map] at hf
    exact .structEta (khmInfer_renFV_shift hExt hsc htb hP hb)
      (khmRed_renFV_shift hExt hsc hwtb hP htbO)
      (Expr.getAppFn_renFV_const hfnA) (hExt.find hctor)
      (by rw [Expr.getAppArgs_renFV, List.length_map]; exact hlenA)
      (Expr.getAppFn_renFV_const hfnW) (hExt.find hind) heta hetaC hresT hresC
      (by rw [Expr.getAppArgs_renFV, List.length_map]; exact hlenW)
      hus' hlps htow' hlv hc hp hf
  | _, _, _, .structUnit (wta := wta) (cvT := cvT) (us' := us')
      hta hwta hfnW hind hun hresT hlenW hus' htb hwtb hde hcerts,
      Dom, σ, d₂, hP, ha, hb => by
    have htaO := khmInfer_fVarsOrdered hsc hta hP.domLt ha
    have hwtaO := khmRed_fVarsOrdered hsc hwta hP.domLt htaO
    have htbO := khmInfer_fVarsOrdered hsc htb hP.domLt hb
    have hwtbO := khmRed_fVarsOrdered hsc hwtb hP.domLt htbO
    have hc := khmCerts_renFV_shift hExt hsc hcerts hP
      (fVarsOrdered_of_not_hasFvar _ (hasFvar_instantiateLevelParams _ _ (hsc.type hind)))
      (fVarsOrdered_getAppArgs hwtaO)
    have hfix : (cvT.type.instantiateLevelParams cvT.levelParams us').renFV σ =
        cvT.type.instantiateLevelParams cvT.levelParams us' :=
      fix_closed_renFV hsc (fun hs => hs.type hind) cvT.levelParams us'
    rw [hfix, ← Expr.getAppArgs_renFV] at hc
    exact .structUnit (khmInfer_renFV_shift hExt hsc hta hP ha)
      (khmRed_renFV_shift hExt hsc hwta hP htaO)
      (Expr.getAppFn_renFV_const hfnW) (hExt.find hind) hun hresT
      (by rw [Expr.getAppArgs_renFV, List.length_map]; exact hlenW)
      hus' (khmInfer_renFV_shift hExt hsc htb hP hb)
      (khmRed_renFV_shift hExt hsc hwtb hP htbO)
      (khmDefEq_renFV_shift hExt hsc hde hP hwtaO hwtbO) hc

/-- Bidirectional `PartialShift` renaming invariance for `KhmInfer`. -/
theorem khmInfer_renFV_shift {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env) :
    ∀ {g : Grade} {d₁ : Nat} {e t : Expr .anon}, KhmInfer env g d₁ e t →
      ∀ {Dom : Nat → Prop} {σ : Nat → Nat} {d₂ : Nat},
        PartialShift Dom σ d₁ d₂ → FVarsOrdered Dom e →
        KhmInfer env' g d₂ (e.renFV σ) (t.renFV σ)
  | _, _, _, _, .sort, _, _, _, _, _ => .sort
  | _, _, _, _, .fvar _, _, _, _, hP, ⟨hi, _⟩ => .fvar (hP.below _ hi)
  | _, _, _, _, .const (ci := ci) hf htw hus, _, _, _, _, _ => by
    rw [fix_closed_renFV hsc (fun hs => hs.type hf)]
    exact .const (hExt.find hf) htw hus
  | _, _, _, _, .natLit h, _, _, _, _, _ => .natLit (hExt.natLitSupported_mono h)
  | _, _, _, _, .strLit h, _, _, _, _, _ => .strLit (hExt.strLitSupported_mono h)
  | _, _, _, _, .forallE hs hu hbs hv hz, _, _, _, hP, ⟨hty, hb⟩ => by
    have hfv := fVarsOrdered_fvar_open hP.domLt hty
    have hopenO := fVarsOrdered_instantiate1 hfv 0 (fVarsOrdered_mono (fun _ h => Or.inl h) hb)
    have ibs := khmInfer_renFV_shift hExt hsc hbs hP.openBinder hopenO
    have rv := khmRed_renFV_shift hExt hsc hv hP.openBinder
      (khmInfer_fVarsOrdered hsc hbs hP.openBinder.domLt hopenO)
    rw [hP.renFV_open] at ibs
    exact .forallE (khmInfer_renFV_shift hExt hsc hs hP hty)
      (khmRed_renFV_shift hExt hsc hu hP (khmInfer_fVarsOrdered hsc hs hP.domLt hty))
      ibs rv hz
  | _, d₁, _, _, .lam (ty := ty) (bt := bt) (mb := mb) hs hu hbt hchain hbtt hv hz,
      Dom, σ, d₂, hP, ⟨hty, hb⟩ => by
    have hfv := fVarsOrdered_fvar_open hP.domLt hty
    have hopenO := fVarsOrdered_instantiate1 hfv 0 (fVarsOrdered_mono (fun _ h => Or.inl h) hb)
    have hbtO := khmInfer_fVarsOrdered hsc hbt hP.openBinder.domLt hopenO
    have ibt := khmInfer_renFV_shift hExt hsc hbt hP.openBinder hopenO
    rw [hP.renFV_open] at ibt
    have habs : (Expr.forallE ty (bt.abstract1 d₁) mb).renFV σ =
        .forallE (ty.renFV σ) ((bt.renFV σ).abstract1 d₂) mb := by
      show Expr.forallE (ty.renFV σ) ((bt.abstract1 d₁ 0).renFV σ) mb = _
      rw [renFV_abstract1_partial (S := fun i => Dom i ∨ d₁ ≤ i) hP.inj_at_d bt 0
            (fVarsIn_mono (fun i hi => by rcases hi with hi | rfl; exact Or.inl hi; exact Or.inr (Nat.le_refl _))
              (fVarsOrdered_to_fVarsIn hbtO)),
          hP.σ_at_d]
    rw [habs]
    exact .lam (fun hg => khmInfer_renFV_shift hExt hsc (hs hg) hP hty)
      (fun hg => khmRed_renFV_shift hExt hsc (hu hg) hP (khmInfer_fVarsOrdered hsc (hs hg) hP.domLt hty))
      ibt
      (fun pwI h => hchain pwI (by rwa [Expr.lamPw_renFV] at h))
      (fun h => khmInfer_renFV_shift hExt hsc (hbtt (by rwa [Expr.lamPw_renFV] at h)) hP.openBinder hbtO)
      (fun h =>
        have h' : _ := by rwa [Expr.lamPw_renFV] at h
        khmRed_renFV_shift hExt hsc (hv h') hP.openBinder
          (khmInfer_fVarsOrdered hsc (hbtt h') hP.openBinder.domLt hbtO))
      (fun h => hz (by rwa [Expr.lamPw_renFV] at h))
  | _, d₁, _, _, .lamPW (ty := ty) (bt := bt) (mb := mb) hs hu hbt hnone hts,
      Dom, σ, d₂, hP, ⟨hty, hb⟩ => by
    have hfv := fVarsOrdered_fvar_open hP.domLt hty
    have hopenO := fVarsOrdered_instantiate1 hfv 0 (fVarsOrdered_mono (fun _ h => Or.inl h) hb)
    have hbtO := khmInfer_fVarsOrdered hsc hbt hP.openBinder.domLt hopenO
    have ibt := khmInfer_renFV_shift hExt hsc hbt hP.openBinder hopenO
    rw [hP.renFV_open] at ibt
    have habs : (Expr.forallE ty (bt.abstract1 d₁) mb).renFV σ =
        .forallE (ty.renFV σ) ((bt.renFV σ).abstract1 d₂) mb := by
      show Expr.forallE (ty.renFV σ) ((bt.abstract1 d₁ 0).renFV σ) mb = _
      rw [renFV_abstract1_partial (S := fun i => Dom i ∨ d₁ ≤ i) hP.inj_at_d bt 0
            (fVarsIn_mono (fun i hi => by rcases hi with hi | rfl; exact Or.inl hi; exact Or.inr (Nat.le_refl _))
              (fVarsOrdered_to_fVarsIn hbtO)),
          hP.σ_at_d]
    rw [habs]
    exact .lamPW (fun hg => khmInfer_renFV_shift hExt hsc (hs hg) hP hty)
      (fun hg => khmRed_renFV_shift hExt hsc (hu hg) hP (khmInfer_fVarsOrdered hsc (hs hg) hP.domLt hty))
      ibt (by rw [Expr.lamPw_renFV]; exact hnone)
      (by rw [Ix.Kernel.typeSortPW_renFV]; exact hExt.typeSortPW_mono hts)
  | _, _, _, _, .app htf hw hta hd, _, _, _, hP, ⟨hf, ha⟩ => by
    have htfO := khmInfer_fVarsOrdered hsc htf hP.domLt hf
    have ⟨htyO, _⟩ := khmRed_fVarsOrdered hsc hw hP.domLt htfO
    rw [Expr.renFV_instantiate1]
    exact .app (khmInfer_renFV_shift hExt hsc htf hP hf)
      (khmRed_renFV_shift hExt hsc hw hP htfO)
      (khmInfer_renFV_shift hExt hsc hta hP ha)
      (khmDefEq_renFV_shift hExt hsc hd hP (khmInfer_fVarsOrdered hsc hta hP.domLt ha) htyO)
  | _, _, _, _, .appSkip htf hw hnev, _, _, _, hP, ⟨hf, _⟩ => by
    rw [Expr.renFV_instantiate1]
    exact .appSkip (khmInfer_renFV_shift hExt hsc htf hP hf)
      (khmRed_renFV_shift hExt hsc hw hP (khmInfer_fVarsOrdered hsc htf hP.domLt hf)) hnev
  | _, _, _, _, .proj htpe hte hhead hent hlen hus hprop, _, σ, _, hP, hpe => by
    rw [typeAt_renFV hsc σ hent, ← Expr.getAppArgs_renFV]
    exact .proj (khmInfer_renFV_shift hExt hsc htpe hP hpe)
      (khmRed_renFV_shift hExt hsc hte hP (khmInfer_fVarsOrdered hsc htpe hP.domLt hpe))
      (Expr.getAppFn_renFV_const hhead) (hExt.findProj? hent)
      (by rw [Expr.getAppArgs_renFV, List.length_map]; exact hlen) hus hprop

/-- Bidirectional `PartialShift` renaming invariance for `KhmCerts`. -/
theorem khmCerts_renFV_shift {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env) :
    ∀ {d₁ : Nat} {lic : Bool} {T : Expr .anon} {args : List (Expr .anon)},
      KhmCerts env d₁ lic T args →
      ∀ {Dom : Nat → Prop} {σ : Nat → Nat} {d₂ : Nat},
        PartialShift Dom σ d₁ d₂ → FVarsOrdered Dom T → (∀ a ∈ args, FVarsOrdered Dom a) →
        KhmCerts env' d₂ lic (T.renFV σ) (args.map (Expr.renFV σ))
  | _, _, _, _, .nil, _, _, _, _, _, _ => .nil
  | _, _, _, _, .skip hlic hnev hrest, _, _, _, hP, ⟨_, hb⟩, has => by
    have h := khmCerts_renFV_shift hExt hsc hrest hP
      (fVarsOrdered_instantiate1 (has _ (List.Mem.head _)) 0 hb)
      (fun x hx => has x (List.Mem.tail _ hx))
    rw [Expr.renFV_instantiate1] at h
    exact .skip hlic hnev h
  | _, _, _, _, .cert hta hd hrest, _, _, _, hP, ⟨hty, hb⟩, has => by
    have ha := has _ (List.Mem.head _)
    have h := khmCerts_renFV_shift hExt hsc hrest hP
      (fVarsOrdered_instantiate1 ha 0 hb)
      (fun x hx => has x (List.Mem.tail _ hx))
    rw [Expr.renFV_instantiate1] at h
    exact .cert (khmInfer_renFV_shift hExt hsc hta hP ha)
      (khmDefEq_renFV_shift hExt hsc hd hP (khmInfer_fVarsOrdered hsc hta hP.domLt ha) hty) h

/-- Bidirectional `PartialShift` renaming invariance for `KhmDefEqList`. -/
theorem khmDefEqList_renFV_shift {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env) :
    ∀ {d₁ : Nat} {as bs : List (Expr .anon)}, KhmDefEqList env d₁ as bs →
      ∀ {Dom : Nat → Prop} {σ : Nat → Nat} {d₂ : Nat},
        PartialShift Dom σ d₁ d₂ →
        (∀ a ∈ as, FVarsOrdered Dom a) → (∀ b ∈ bs, FVarsOrdered Dom b) →
        KhmDefEqList env' d₂ (as.map (Expr.renFV σ)) (bs.map (Expr.renFV σ))
  | _, _, _, .nil, _, _, _, _, _, _ => .nil
  | _, _, _, .cons h hs, _, _, _, hP, has, hbs =>
    .cons (khmDefEq_renFV_shift hExt hsc h hP (has _ (List.Mem.head _)) (hbs _ (List.Mem.head _)))
      (khmDefEqList_renFV_shift hExt hsc hs hP
        (fun x hx => has x (List.Mem.tail _ hx))
        (fun x hx => hbs x (List.Mem.tail _ hx)))

end

/-! ### Bidirectional Lifting / Lowering (Cache Hit Weakening Across Arbitrary Depths!) -/

private theorem partialShift_lower_lift {p d₁ d₂ : Nat} (h1 : p ≤ d₁) (h2 : p ≤ d₂) :
    PartialShift (· < p) (fun i => if i < p then i else (i - d₁) + d₂) d₁ d₂ where
  domLt := fun _ hi => by omega
  below := fun i hi => by
    show (if i < p then i else (i - d₁) + d₂) < d₂
    simp only [hi, ↓reduceIte]; omega
  above := fun i hi => by
    show (if i < p then i else (i - d₁) + d₂) = (i - d₁) + d₂
    have hnot : ¬ i < p := by omega
    simp only [hnot, ↓reduceIte]

private theorem renFV_fix_lt {p d₁ d₂ : Nat} {x : Expr .anon} (hx : FVarsOrdered (· < p) x) :
    x.renFV (fun i => if i < p then i else (i - d₁) + d₂) = x := by
  conv => rhs; rw [← Expr.renFV_of_id (ρ := id) (fun _ => rfl) x]
  exact renFV_congr_occ (fun i hi => by
    have hp : i < p := fVarsOrdered_to_fVarsIn hx i hi
    simp only [hp, ↓reduceIte, id])

/-- **Arbitrary depth lifting AND lowering for `KhmRed`** (with environment weakening):
whenever `p ≤ d₁`, `p ≤ d₂`, and `FVarsOrdered (· < p) e`, a `KhmRed` at `(env, d₁)` moves
directly to `(env', d₂)` with ZERO renaming of `e` or `e'`! -/
theorem khmRed_lower_lift {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env)
    {p d₁ d₂ : Nat} (h1 : p ≤ d₁) (h2 : p ≤ d₂) {e e' : Expr .anon}
    (he : FVarsOrdered (· < p) e) (hr : KhmRed env d₁ e e') :
    FVarsOrdered (· < p) e' ∧ KhmRed env' d₂ e e' := by
  have he' : FVarsOrdered (· < p) e' := khmRed_fVarsOrdered hsc hr (fun _ hi => by omega) he
  have htr := khmRed_renFV_shift hExt hsc hr (partialShift_lower_lift h1 h2) he
  rw [renFV_fix_lt he, renFV_fix_lt he'] at htr
  exact ⟨he', htr⟩

/-- **Arbitrary depth lifting AND lowering for `KhmInfer`** (with environment weakening). -/
theorem khmInfer_lower_lift {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env)
    {g : Grade} {p d₁ d₂ : Nat} (h1 : p ≤ d₁) (h2 : p ≤ d₂) {e t : Expr .anon}
    (he : FVarsOrdered (· < p) e) (hi : KhmInfer env g d₁ e t) :
    FVarsOrdered (· < p) t ∧ KhmInfer env' g d₂ e t := by
  have ht : FVarsOrdered (· < p) t := khmInfer_fVarsOrdered hsc hi (fun _ h => by omega) he
  have htr := khmInfer_renFV_shift hExt hsc hi (partialShift_lower_lift h1 h2) he
  rw [renFV_fix_lt he, renFV_fix_lt ht] at htr
  exact ⟨ht, htr⟩

/-- **Arbitrary depth lifting AND lowering for `KhmDefEq`** (with environment weakening). -/
theorem khmDefEq_lower_lift {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env)
    {p d₁ d₂ : Nat} (h1 : p ≤ d₁) (h2 : p ≤ d₂) {a b : Expr .anon}
    (ha : FVarsOrdered (· < p) a) (hb : FVarsOrdered (· < p) b) (hde : KhmDefEq env d₁ a b) :
    KhmDefEq env' d₂ a b := by
  have htr := khmDefEq_renFV_shift hExt hsc hde (partialShift_lower_lift h1 h2) ha hb
  rw [renFV_fix_lt ha, renFV_fix_lt hb] at htr
  exact htr

/-! ### Two-Renaming Invariance (`red_renFVar_two`, `infer_renFVar_two`, `defEq_renFVar_two`) -/

private theorem partialShift_two {Dom : Nat → Prop} {ρ₁ ρ₂ : Nat → Nat} {d₁ d₂ : Nat}
    (hApart : ApartPred ρ₁ Dom)
    (h1Lt : ∀ i, Dom i → ρ₁ i < d₁) (h2Lt : ∀ i, Dom i → ρ₂ i < d₂) :
    ∃ σ : Nat → Nat,
      PartialShift (fun k => ∃ i, Dom i ∧ ρ₁ i = k) σ d₁ d₂ ∧
      (∀ i, Dom i → σ (ρ₁ i) = ρ₂ i) := by
  classical
  refine ⟨fun k => if h : ∃ i, Dom i ∧ ρ₁ i = k then ρ₂ (Classical.choose h) else (k - d₁) + d₂,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro k ⟨i, hi, rfl⟩; exact h1Lt i hi
  · intro k hk
    show (if h : ∃ i, Dom i ∧ ρ₁ i = k then ρ₂ (Classical.choose h) else (k - d₁) + d₂) < d₂
    split
    · rename_i h'; exact h2Lt _ (Classical.choose_spec h').1
    · contradiction
  · intro k hk
    show (if h : ∃ i, Dom i ∧ ρ₁ i = k then ρ₂ (Classical.choose h) else (k - d₁) + d₂) = (k - d₁) + d₂
    split
    · rename_i h'; obtain ⟨i, hi, rfl⟩ := h'; have := h1Lt i hi; omega
    · rfl
  · intro i hi
    show (if h : ∃ j, Dom j ∧ ρ₁ j = ρ₁ i then ρ₂ (Classical.choose h) else (ρ₁ i - d₁) + d₂) = ρ₂ i
    split
    · rename_i h'
      have hspec := Classical.choose_spec h'
      rw [hApart _ i hspec.1 hi hspec.2]
    · rename_i hnot; exact absurd ⟨i, hi, rfl⟩ hnot

theorem khmRed_renFVar_two {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env)
    {Dom : Nat → Prop} {ρ₁ ρ₂ : Nat → Nat} {d₁ d₂ : Nat}
    (hApart : ApartPred ρ₁ Dom)
    (h1Lt : ∀ i, Dom i → ρ₁ i < d₁) (h2Lt : ∀ i, Dom i → ρ₂ i < d₂)
    (h1Mono : ∀ i j, Dom i → Dom j → j < i → ρ₁ j < ρ₁ i)
    {e e' : Expr .anon} (he : FVarsOrdered Dom e) (he' : FVarsOrdered Dom e')
    (hred : KhmRed env d₁ (renFVarExpr ρ₁ e) (renFVarExpr ρ₁ e')) :
    KhmRed env' d₂ (renFVarExpr ρ₂ e) (renFVarExpr ρ₂ e') := by
  obtain ⟨σ, hP, hσρ⟩ := partialShift_two hApart h1Lt h2Lt
  have he1 := fVarsOrdered_renFV (S₂ := fun k => ∃ i, Dom i ∧ ρ₁ i = k)
    (fun i hi => ⟨i, hi, rfl⟩) h1Mono he
  rw [renFVarExpr_eq_renFV, renFVarExpr_eq_renFV] at hred ⊢
  have htr := khmRed_renFV_shift hExt hsc hred hP he1
  rw [renFV_comp, renFV_comp] at htr
  rw [renFV_congr_occ (fun i hi => hσρ i (fVarsOrdered_to_fVarsIn he i hi)),
      renFV_congr_occ (fun i hi => hσρ i (fVarsOrdered_to_fVarsIn he' i hi))] at htr
  exact htr

theorem red_renFVar_two {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env)
    {Dom : Nat → Prop} {ρ₁ ρ₂ : Nat → Nat} {d₁ d₂ : Nat}
    (hApart : ApartPred ρ₁ Dom)
    (h1Lt : ∀ i, Dom i → ρ₁ i < d₁) (h2Lt : ∀ i, Dom i → ρ₂ i < d₂)
    (h1Mono : ∀ i j, Dom i → Dom j → j < i → ρ₁ j < ρ₁ i)
    {e e' : Expr .anon} (he : FVarsOrdered Dom e) (he' : FVarsOrdered Dom e')
    (hred : KhmRed env d₁ (renFVarExpr ρ₁ e) (renFVarExpr ρ₁ e')) :
    Red env' d₂ (renFVarExpr ρ₂ e) (renFVarExpr ρ₂ e') :=
  (khmRed_renFVar_two hExt hsc hApart h1Lt h2Lt h1Mono he he' hred).toRules

theorem khmInfer_renFVar_two {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env)
    {g : Grade} {Dom : Nat → Prop} {ρ₁ ρ₂ : Nat → Nat} {d₁ d₂ : Nat}
    (hApart : ApartPred ρ₁ Dom)
    (h1Lt : ∀ i, Dom i → ρ₁ i < d₁) (h2Lt : ∀ i, Dom i → ρ₂ i < d₂)
    (h1Mono : ∀ i j, Dom i → Dom j → j < i → ρ₁ j < ρ₁ i)
    {e t : Expr .anon} (he : FVarsOrdered Dom e) (ht : FVarsOrdered Dom t)
    (hinf : KhmInfer env g d₁ (renFVarExpr ρ₁ e) (renFVarExpr ρ₁ t)) :
    KhmInfer env' g d₂ (renFVarExpr ρ₂ e) (renFVarExpr ρ₂ t) := by
  obtain ⟨σ, hP, hσρ⟩ := partialShift_two hApart h1Lt h2Lt
  have he1 := fVarsOrdered_renFV (S₂ := fun k => ∃ i, Dom i ∧ ρ₁ i = k)
    (fun i hi => ⟨i, hi, rfl⟩) h1Mono he
  rw [renFVarExpr_eq_renFV, renFVarExpr_eq_renFV] at hinf ⊢
  have htr := khmInfer_renFV_shift hExt hsc hinf hP he1
  rw [renFV_comp, renFV_comp] at htr
  rw [renFV_congr_occ (fun i hi => hσρ i (fVarsOrdered_to_fVarsIn he i hi)),
      renFV_congr_occ (fun i hi => hσρ i (fVarsOrdered_to_fVarsIn ht i hi))] at htr
  exact htr

theorem infer_renFVar_two {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env)
    {g : Grade} {Dom : Nat → Prop} {ρ₁ ρ₂ : Nat → Nat} {d₁ d₂ : Nat}
    (hApart : ApartPred ρ₁ Dom)
    (h1Lt : ∀ i, Dom i → ρ₁ i < d₁) (h2Lt : ∀ i, Dom i → ρ₂ i < d₂)
    (h1Mono : ∀ i j, Dom i → Dom j → j < i → ρ₁ j < ρ₁ i)
    {e t : Expr .anon} (he : FVarsOrdered Dom e) (ht : FVarsOrdered Dom t)
    (hinf : KhmInfer env g d₁ (renFVarExpr ρ₁ e) (renFVarExpr ρ₁ t)) :
    Infer env' g d₂ (renFVarExpr ρ₂ e) (renFVarExpr ρ₂ t) :=
  (khmInfer_renFVar_two hExt hsc hApart h1Lt h2Lt h1Mono he ht hinf).toRules

theorem khmDefEq_renFVar_two {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env)
    {Dom : Nat → Prop} {ρ₁ ρ₂ : Nat → Nat} {d₁ d₂ : Nat}
    (hApart : ApartPred ρ₁ Dom)
    (h1Lt : ∀ i, Dom i → ρ₁ i < d₁) (h2Lt : ∀ i, Dom i → ρ₂ i < d₂)
    (h1Mono : ∀ i j, Dom i → Dom j → j < i → ρ₁ j < ρ₁ i)
    {a b : Expr .anon} (ha : FVarsOrdered Dom a) (hb : FVarsOrdered Dom b)
    (hde : KhmDefEq env d₁ (renFVarExpr ρ₁ a) (renFVarExpr ρ₁ b)) :
    KhmDefEq env' d₂ (renFVarExpr ρ₂ a) (renFVarExpr ρ₂ b) := by
  obtain ⟨σ, hP, hσρ⟩ := partialShift_two hApart h1Lt h2Lt
  have ha1 := fVarsOrdered_renFV (S₂ := fun k => ∃ i, Dom i ∧ ρ₁ i = k)
    (fun i hi => ⟨i, hi, rfl⟩) h1Mono ha
  have hb1 := fVarsOrdered_renFV (S₂ := fun k => ∃ i, Dom i ∧ ρ₁ i = k)
    (fun i hi => ⟨i, hi, rfl⟩) h1Mono hb
  rw [renFVarExpr_eq_renFV, renFVarExpr_eq_renFV] at hde ⊢
  have htr := khmDefEq_renFV_shift hExt hsc hde hP ha1 hb1
  rw [renFV_comp, renFV_comp] at htr
  rw [renFV_congr_occ (fun i hi => hσρ i (fVarsOrdered_to_fVarsIn ha i hi)),
      renFV_congr_occ (fun i hi => hσρ i (fVarsOrdered_to_fVarsIn hb i hi))] at htr
  exact htr

theorem defEq_renFVar_two {env env' : Env .anon} (hExt : EnvExt env env') (hsc : StoreClosed env)
    {Dom : Nat → Prop} {ρ₁ ρ₂ : Nat → Nat} {d₁ d₂ : Nat}
    (hApart : ApartPred ρ₁ Dom)
    (h1Lt : ∀ i, Dom i → ρ₁ i < d₁) (h2Lt : ∀ i, Dom i → ρ₂ i < d₂)
    (h1Mono : ∀ i j, Dom i → Dom j → j < i → ρ₁ j < ρ₁ i)
    {a b : Expr .anon} (ha : FVarsOrdered Dom a) (hb : FVarsOrdered Dom b)
    (hde : KhmDefEq env d₁ (renFVarExpr ρ₁ a) (renFVarExpr ρ₁ b)) :
    DefEq env' d₂ (renFVarExpr ρ₂ a) (renFVarExpr ρ₂ b) :=
  (khmDefEq_renFVar_two hExt hsc hApart h1Lt h2Lt h1Mono ha hb hde).toRules

/-! ## 4. `LevelEquivExpr` Congruence on `KhmRules` (Simplified `Arena` Level Bridge) -/

/-- Semantic equivalence of two `Level`s across all parameter valuations. -/
@[expose] def LevelEquiv (u v : Level) : Prop :=
  ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v

/-- Pointwise semantic equivalence of two `List Level`s. -/
@[expose] def LevelEquivList (us vs : List Level) : Prop :=
  ∀ φ : LevelParam → Nat, Level.EvalEqList φ us vs

theorem evalEqList_nil (φ : LevelParam → Nat) : Level.EvalEqList φ [] [] := trivial

theorem evalEqList_cons {φ : LevelParam → Nat} {u v : Level} {us vs : List Level}
    (h1 : Level.eval φ u = Level.eval φ v) (h2 : Level.EvalEqList φ us vs) :
    Level.EvalEqList φ (u :: us) (v :: vs) := ⟨h1, h2⟩

theorem levelEquivList_length {us vs : List Level} (h : LevelEquivList us vs) :
    us.length = vs.length :=
  Level.EvalEqList.length_eq (h (fun _ => 0))

theorem levelEquivList_refl : ∀ us : List Level, LevelEquivList us us
  | [], _ => trivial
  | _ :: us, φ => ⟨rfl, levelEquivList_refl us φ⟩

theorem levelEquivList_symm : ∀ {us vs : List Level}, LevelEquivList us vs → LevelEquivList vs us
  | [], [], _, _ => trivial
  | _ :: _, [], h, φ => False.elim (h φ)
  | [], _ :: _, h, φ => False.elim (h φ)
  | _ :: us, _ :: vs, h, φ =>
    ⟨(h φ).1.symm, levelEquivList_symm (us := us) (vs := vs) (fun ψ => (h ψ).2) φ⟩

theorem levelEquivList_trans : ∀ {us vs ws : List Level},
    LevelEquivList us vs → LevelEquivList vs ws → LevelEquivList us ws
  | [], [], [], _, _, _ => trivial
  | _ :: _, [], _, h1, _, φ => False.elim (h1 φ)
  | [], _ :: _, _, h1, _, φ => False.elim (h1 φ)
  | [], [], _ :: _, _, h2, φ => False.elim (h2 φ)
  | _ :: _, _ :: _, [], _, h2, φ => False.elim (h2 φ)
  | _ :: us, _ :: vs, _ :: ws, h1, h2, φ =>
    ⟨(h1 φ).1.trans (h2 φ).1,
     levelEquivList_trans (us := us) (vs := vs) (ws := ws)
       (fun ψ => (h1 ψ).2) (fun ψ => (h2 ψ).2) φ⟩

theorem levelEquiv_zeronessOf {u v : Level} (h : LevelEquiv u v) :
    Level.zeronessOf u = Level.zeronessOf v := by
  rw [PropWhen.eq_iff_holds]
  intro φ
  rw [PropWhen.zeronessOf_sound, PropWhen.zeronessOf_sound, h φ]

theorem levelEquiv_subst_congr (lps : List LevelParam) {us vs : List Level}
    (h : LevelEquivList us vs) (l : Level) :
    LevelEquiv (Level.subst lps us l) (Level.subst lps vs l) := by
  intro φ
  rw [Level.eval_subst, Level.eval_subst]
  have hfn : Level.substFn φ lps us = Level.substFn φ lps vs :=
    funext (Level.substFn_of_evalEqList lps (h φ))
  rw [hfn]

theorem levelEquiv_substPW_congr (lps : List LevelParam) {us vs : List Level}
    (h : LevelEquivList us vs) (pw : PropWhen) :
    Level.substPW lps us pw = Level.substPW lps vs pw := by
  rw [PropWhen.eq_iff_holds]
  intro φ
  rw [Level.holds_substPW, Level.holds_substPW]
  have hfn : Level.substFn φ lps us = Level.substFn φ lps vs :=
    funext (Level.substFn_of_evalEqList lps (h φ))
  rw [hfn]

/-- Structural equivalence of `Expr .anon` up to semantic equivalence of embedded `Level`s
(identical constructors, `bvar`/`fvar` indices, `BinderMeta.pw`, literals, and projection tags). -/
inductive LevelEquivExpr : Expr .anon → Expr .anon → Prop where
  | bvar {i : Nat} : LevelEquivExpr (.bvar i) (.bvar i)
  | fvar {i : Nat} {ty₁ ty₂ : Expr .anon} :
      LevelEquivExpr ty₁ ty₂ → LevelEquivExpr (.fvar i ty₁) (.fvar i ty₂)
  | sort {u v : Level} : LevelEquiv u v → LevelEquivExpr (.sort u) (.sort v)
  | const {n : Key .anon} {us vs : List Level} :
      LevelEquivList us vs → LevelEquivExpr (.const n us) (.const n vs)
  | app {f₁ a₁ f₂ a₂ : Expr .anon} :
      LevelEquivExpr f₁ f₂ → LevelEquivExpr a₁ a₂ → LevelEquivExpr (.app f₁ a₁) (.app f₂ a₂)
  | lam {ty₁ b₁ ty₂ b₂ : Expr .anon} {mb : BinderMeta} :
      LevelEquivExpr ty₁ ty₂ → LevelEquivExpr b₁ b₂ →
      LevelEquivExpr (.lam ty₁ b₁ mb) (.lam ty₂ b₂ mb)
  | forallE {ty₁ b₁ ty₂ b₂ : Expr .anon} {mb : BinderMeta} :
      LevelEquivExpr ty₁ ty₂ → LevelEquivExpr b₁ b₂ →
      LevelEquivExpr (.forallE ty₁ b₁ mb) (.forallE ty₂ b₂ mb)
  | lit {l : Literal} : LevelEquivExpr (.lit l) (.lit l)
  | proj {sn : Key .anon} {i : Nat} {e₁ e₂ : Expr .anon} :
      LevelEquivExpr e₁ e₂ → LevelEquivExpr (.proj sn i e₁) (.proj sn i e₂)

namespace LevelEquivExpr

theorem symm {a b : Expr .anon} (h : LevelEquivExpr a b) : LevelEquivExpr b a := by
  induction h with
  | bvar => exact .bvar
  | fvar _ ih => exact .fvar ih
  | sort h => exact .sort (fun φ => (h φ).symm)
  | const h => exact .const (levelEquivList_symm h)
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | forallE _ _ ih1 ih2 => exact .forallE ih1 ih2
  | lit => exact .lit
  | proj _ ih => exact .proj ih

theorem trans {a b c : Expr .anon} (h1 : LevelEquivExpr a b) (h2 : LevelEquivExpr b c) :
    LevelEquivExpr a c := by
  induction h1 generalizing c with
  | bvar => exact h2
  | fvar _ ih => cases h2 with | fvar h => exact .fvar (ih h)
  | sort h => cases h2 with | sort h' => exact .sort (fun φ => (h φ).trans (h' φ))
  | const h => cases h2 with | const h' => exact .const (levelEquivList_trans h h')
  | app _ _ ih1 ih2 => cases h2 with | app h1' h2' => exact .app (ih1 h1') (ih2 h2')
  | lam _ _ ih1 ih2 => cases h2 with | lam h1' h2' => exact .lam (ih1 h1') (ih2 h2')
  | forallE _ _ ih1 ih2 => cases h2 with | forallE h1' h2' => exact .forallE (ih1 h1') (ih2 h2')
  | lit => exact h2
  | proj _ ih => cases h2 with | proj h => exact .proj (ih h)

theorem instantiate1 {e₁ e₂ v₁ v₂ : Expr .anon} (he : LevelEquivExpr e₁ e₂)
    (hv : LevelEquivExpr v₁ v₂) :
    ∀ k, LevelEquivExpr (e₁.instantiate1 v₁ k) (e₂.instantiate1 v₂ k) := by
  induction he with
  | bvar =>
    intro k; unfold Expr.instantiate1; split
    · exact hv
    · split <;> exact .bvar
  | fvar h => intro _; exact .fvar h
  | sort h => intro _; exact .sort h
  | const h => intro _; exact .const h
  | lit => intro _; exact .lit
  | app _ _ ih1 ih2 => intro k; exact .app (ih1 k) (ih2 k)
  | lam _ _ ih1 ih2 => intro k; exact .lam (ih1 k) (ih2 (k + 1))
  | forallE _ _ ih1 ih2 => intro k; exact .forallE (ih1 k) (ih2 (k + 1))
  | proj _ ih => intro k; exact .proj (ih k)

theorem abstract1 (D : Nat) {e₁ e₂ : Expr .anon} (he : LevelEquivExpr e₁ e₂) :
    ∀ k, LevelEquivExpr (e₁.abstract1 D k) (e₂.abstract1 D k) := by
  induction he with
  | bvar => intro _; exact .bvar
  | fvar h =>
    intro k; unfold Expr.abstract1; split
    · exact .bvar
    · exact .fvar h
  | sort h => intro _; exact .sort h
  | const h => intro _; exact .const h
  | lit => intro _; exact .lit
  | app _ _ ih1 ih2 => intro k; exact .app (ih1 k) (ih2 k)
  | lam _ _ ih1 ih2 => intro k; exact .lam (ih1 k) (ih2 (k + 1))
  | forallE _ _ ih1 ih2 => intro k; exact .forallE (ih1 k) (ih2 (k + 1))
  | proj _ ih => intro k; exact .proj (ih k)

theorem renFV (ρ : Nat → Nat) {e₁ e₂ : Expr .anon} (he : LevelEquivExpr e₁ e₂) :
    LevelEquivExpr (e₁.renFV ρ) (e₂.renFV ρ) := by
  induction he with
  | bvar => exact .bvar
  | fvar _ ih => exact .fvar ih
  | sort h => exact .sort h
  | const h => exact .const h
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | forallE _ _ ih1 ih2 => exact .forallE ih1 ih2
  | lit => exact .lit
  | proj _ ih => exact .proj ih

theorem lamPw_eq {e₁ e₂ : Expr .anon} (he : LevelEquivExpr e₁ e₂) : e₁.lamPw = e₂.lamPw := by
  cases he <;> rfl

theorem rawNatLit?_eq {e₁ e₂ : Expr .anon} (he : LevelEquivExpr e₁ e₂) :
    rawNatLit? e₁ = rawNatLit? e₂ := by
  cases he with
  | @const n us vs h =>
    have hlen := levelEquivList_length h
    cases us <;> cases vs <;> simp_all [rawNatLit?]
  | bvar | fvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ | lit | proj _ => rfl

theorem numArgs_eq {e₁ e₂ : Expr .anon} (he : LevelEquivExpr e₁ e₂) : e₁.numArgs = e₂.numArgs := by
  induction he with
  | app _ _ ih _ => simp [Expr.numArgs, ih]
  | _ => rfl

theorem getAppFn {e₁ e₂ : Expr .anon} (he : LevelEquivExpr e₁ e₂) :
    LevelEquivExpr e₁.getAppFn e₂.getAppFn := by
  induction he with
  | app _ _ ih _ => exact ih
  | bvar => exact .bvar
  | fvar h => exact .fvar h
  | sort h => exact .sort h
  | const h => exact .const h
  | lam h1 h2 => exact .lam h1 h2
  | forallE h1 h2 => exact .forallE h1 h2
  | lit => exact .lit
  | proj h => exact .proj h

inductive LevelEquivExprList : List (Expr .anon) → List (Expr .anon) → Prop where
  | nil : LevelEquivExprList [] []
  | cons {a b : Expr .anon} {as bs : List (Expr .anon)} :
      LevelEquivExpr a b → LevelEquivExprList as bs → LevelEquivExprList (a :: as) (b :: bs)

theorem levelEquivExprList_append {as₁ bs₁ as₂ bs₂ : List (Expr .anon)}
    (h1 : LevelEquivExprList as₁ bs₁) (h2 : LevelEquivExprList as₂ bs₂) :
    LevelEquivExprList (as₁ ++ as₂) (bs₁ ++ bs₂) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact .cons ha ih

theorem getAppArgs {e₁ e₂ : Expr .anon} (he : LevelEquivExpr e₁ e₂) :
    LevelEquivExprList e₁.getAppArgs e₂.getAppArgs := by
  induction he with
  | app _ ha ih _ => exact levelEquivExprList_append ih (.cons ha .nil)
  | _ => exact .nil

theorem mkAppN {f₁ f₂ : Expr .anon} {as bs : List (Expr .anon)}
    (hf : LevelEquivExpr f₁ f₂) (hab : LevelEquivExprList as bs) :
    LevelEquivExpr (Expr.mkAppN f₁ as) (Expr.mkAppN f₂ bs) := by
  induction hab generalizing f₁ f₂ with
  | nil => exact hf
  | cons ha _ ih => exact ih (.app hf ha)

theorem instantiateLevelParams_congr (lps : List LevelParam) {us vs : List Level}
    (h : LevelEquivList us vs) {e₁ e₂ : Expr .anon} (he : LevelEquivExpr e₁ e₂) :
    LevelEquivExpr (e₁.instantiateLevelParams lps us) (e₂.instantiateLevelParams lps vs) := by
  induction he with
  | bvar => exact .bvar
  | fvar _ ih => exact .fvar ih
  | sort hu =>
    refine .sort (fun φ => ?_)
    rw [Level.eval_subst, Level.eval_subst,
        show Level.substFn φ lps us = Level.substFn φ lps vs from
          funext (Level.substFn_of_evalEqList lps (h φ))]
    exact hu _
  | @const n us0 vs0 hus =>
    refine .const (fun φ => ?_)
    have hfn : Level.substFn φ lps us = Level.substFn φ lps vs :=
      funext (Level.substFn_of_evalEqList lps (h φ))
    have aux : ∀ {xs ys : List Level}, LevelEquivList xs ys →
        Level.EvalEqList φ (xs.map (Level.subst lps us)) (ys.map (Level.subst lps vs)) := by
      intro xs ys hxy
      induction xs generalizing ys with
      | nil => cases ys with
        | nil => trivial
        | cons _ _ => exact False.elim (hxy φ)
      | cons x xs ih => cases ys with
        | nil => exact False.elim (hxy φ)
        | cons y ys =>
          refine ⟨?_, ih (fun ψ => (hxy ψ).2)⟩
          rw [Level.eval_subst, Level.eval_subst, hfn]
          exact (hxy _).1
    exact aux hus
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | @lam ty₁ b₁ ty₂ b₂ mb _ _ ih1 ih2 =>
    have hpw : Level.substPW lps us mb.pw = Level.substPW lps vs mb.pw :=
      levelEquiv_substPW_congr lps h mb.pw
    simp only [Expr.instantiateLevelParams, hpw]
    exact .lam ih1 ih2
  | @forallE ty₁ b₁ ty₂ b₂ mb _ _ ih1 ih2 =>
    have hpw : Level.substPW lps us mb.pw = Level.substPW lps vs mb.pw :=
      levelEquiv_substPW_congr lps h mb.pw
    simp only [Expr.instantiateLevelParams, hpw]
    exact .forallE ih1 ih2
  | lit => exact .lit
  | proj _ ih => exact .proj ih

theorem peelNeverPis : ∀ (n : Nat) {e₁ e₂ : Expr .anon}, LevelEquivExpr e₁ e₂ →
    Option.Rel LevelEquivExpr (e₁.peelNeverPis n) (e₂.peelNeverPis n)
  | 0, _, _, h => Option.Rel.some h
  | n + 1, _, _, .forallE _ hb => by
    unfold Expr.peelNeverPis; split
    · exact peelNeverPis n hb
    · exact Option.Rel.none
  | _ + 1, _, _, .bvar | _ + 1, _, _, .fvar _ | _ + 1, _, _, .sort _ | _ + 1, _, _, .const _
  | _ + 1, _, _, .app _ _ | _ + 1, _, _, .lam _ _ | _ + 1, _, _, .lit | _ + 1, _, _, .proj _ =>
    Option.Rel.none

theorem residualPW_eq {o₁ o₂ : Option (Expr .anon)} (h : Option.Rel LevelEquivExpr o₁ o₂) :
    residualPW o₁ = residualPW o₂ := by
  cases h with
  | none => rfl
  | some he =>
    cases he with
    | sort hu => simp [residualPW, levelEquiv_zeronessOf hu]
    | _ => rfl

theorem headTypePW_eq (f : Key .anon → Option (ConstantInfo .anon)) {e₁ e₂ : Expr .anon}
    (he : LevelEquivExpr e₁ e₂) (n : Nat) : headTypePW f e₁ n = headTypePW f e₂ n := by
  cases he with
  | @const cn us vs h =>
    unfold headTypePW
    dsimp only
    cases hf : f cn with
    | none => rfl
    | some ci =>
      dsimp only
      by_cases htw : ci.isTowerEntry = true
      · simp only [htw, ↓reduceIte]
      · simp only [htw, levelEquivList_length h]
        by_cases hlen : vs.length = ci.toConstantVal.levelParams.length
        · simp only [hlen, ↓reduceIte]
          cases hr : residualPW (ci.toConstantVal.type.peelNeverPis n) with
          | none => rfl
          | some pw => simp only [Option.map_some, levelEquiv_substPW_congr _ h pw]
        · simp only [hlen, ↓reduceIte]
  | fvar hty => exact residualPW_eq (peelNeverPis n hty)
  | _ => rfl

theorem typeSortPW_eq (f : Key .anon → Option (ConstantInfo .anon)) {e₁ e₂ : Expr .anon}
    (he : LevelEquivExpr e₁ e₂) : typeSortPW f e₁ = typeSortPW f e₂ := by
  have hfn := getAppFn he
  have hna := numArgs_eq he
  cases he with
  | forallE _ _ | sort _ | bvar | lit => rfl
  | fvar _ | const _ | app _ _ | lam _ _ | proj _ =>
    unfold typeSortPW
    dsimp only
    rw [hna]
    exact headTypePW_eq f hfn _

theorem headProofPW_eq (f : Key .anon → Option (ConstantInfo .anon)) {e₁ e₂ : Expr .anon}
    (he : LevelEquivExpr e₁ e₂) : headProofPW f e₁ = headProofPW f e₂ := by
  cases he with
  | @const cn us vs h =>
    unfold headProofPW
    dsimp only
    cases hf : f cn with
    | none => rfl
    | some ci =>
      dsimp only
      by_cases htw : ci.isTowerEntry = true
      · simp only [htw, ↓reduceIte]
      · simp only [htw, levelEquivList_length h]
        by_cases hlen : vs.length = ci.toConstantVal.levelParams.length
        · simp only [hlen, ↓reduceIte]
          cases ht : typeSortPW f ci.toConstantVal.type with
          | none => rfl
          | some pw => simp only [Option.map_some, levelEquiv_substPW_congr _ h pw]
        · simp only [hlen, ↓reduceIte]
  | fvar hty => exact typeSortPW_eq f hty
  | _ => rfl

theorem isProofFast_eq (f : Key .anon → Option (ConstantInfo .anon)) {e₁ e₂ : Expr .anon}
    (he : LevelEquivExpr e₁ e₂) : isProofFast f e₁ = isProofFast f e₂ := by
  unfold isProofFast
  have hfn := getAppFn he
  have : proofPW f e₁ = proofPW f e₂ := by
    cases he with
    | lam _ _ => rfl
    | _ => exact headProofPW_eq f hfn
  rw [this]

theorem isUnitLikeTy_eq (env : Env .anon) {e₁ e₂ : Expr .anon} (he : LevelEquivExpr e₁ e₂) :
    isUnitLikeTy env e₁ = isUnitLikeTy env e₂ := by
  cases he <;> rfl

/-- Any two `LevelEquivExpr` terms are immediately `KhmDefEq` at any `(env, d)`! -/
theorem to_khmDefEq {env : Env .anon} :
    ∀ {d : Nat} {a b : Expr .anon}, LevelEquivExpr a b → KhmDefEq env d a b
  | _, _, _, .bvar => .refl
  | _, _, _, .fvar _ => .fvar
  | _, _, _, .sort h => .sort h
  | _, _, _, .const h => .const h
  | _, _, _, .app h1 h2 => .app (to_khmDefEq h1) (to_khmDefEq h2)
  | d, .lam ty₁ b₁ mb, .lam ty₂ b₂ _, .lam h1 h2 =>
    .lam (to_khmDefEq h1) (to_khmDefEq (instantiate1 h2 (.fvar (trans (symm h1) h1)) 0)) rfl
  | d, .forallE ty₁ b₁ mb, .forallE ty₂ b₂ _, .forallE h1 h2 =>
    .forallE (to_khmDefEq h1) (to_khmDefEq (instantiate1 h2 (.fvar (trans (symm h1) h1)) 0)) rfl
  | _, _, _, .lit => .refl
  | _, _, _, .proj h => .proj (to_khmDefEq h)
termination_by _ a _ _ => a.sizeB
decreasing_by
  all_goals (try rw [Expr.sizeB_instantiate1 (.fvar _ _) rfl]); simp [Expr.sizeB]; try omega

end LevelEquivExpr

/-- Predicate asserting an expression contains NO `.letE` nodes (the invariant of every
annotated / `zeta`-reduced term in `IxCK`). -/
@[expose] def NoLetE : Expr .anon → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar _ ty => NoLetE ty
  | .app f a => NoLetE f ∧ NoLetE a
  | .lam ty b _ => NoLetE ty ∧ NoLetE b
  | .forallE ty b _ => NoLetE ty ∧ NoLetE b
  | .letE _ _ _ _ => False
  | .proj _ _ e => NoLetE e

/-- Every stored constant body/type/rule/proj-entry in an annotated `Env` is `.letE`-free. -/
structure StoreNoLetE (env : Env .anon) : Prop where
  type : ∀ {k ci}, env.find? k = some ci → NoLetE ci.toConstantVal.type
  defn : ∀ {k cv v h}, env.find? k = some (.defnInfo cv v h) → NoLetE v
  rhs : ∀ {k cv mI rP rules}, env.find? k = some (.recInfo cv mI rP rules) →
    ∀ rl ∈ rules, NoLetE rl.rhs ∧
      (∀ lvls pins, rl.fire = .nested lvls pins → ∀ p ∈ pins, NoLetE p)
  proj : ∀ {sn i entry}, env.findProj? sn i = some entry → NoLetE entry.body

theorem noLetE_levelEquiv_refl {e : Expr .anon} (h : NoLetE e) : LevelEquivExpr e e := by
  induction e with
  | bvar _ => exact .bvar
  | fvar _ _ ih => exact .fvar (ih h)
  | sort _ => exact .sort (fun _ => rfl)
  | const _ us => exact .const (levelEquivList_refl us)
  | app _ _ ih1 ih2 => exact .app (ih1 h.1) (ih2 h.2)
  | lam _ _ _ ih1 ih2 => exact .lam (ih1 h.1) (ih2 h.2)
  | forallE _ _ _ ih1 ih2 => exact .forallE (ih1 h.1) (ih2 h.2)
  | letE _ _ _ _ => exact False.elim h
  | lit _ => exact .lit
  | proj _ _ _ ih => exact .proj (ih h)

theorem levelEquivExprList_length {as bs : List (Expr .anon)}
    (h : LevelEquivExpr.LevelEquivExprList as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem levelEquivExprList_take : ∀ (n : Nat) {as bs : List (Expr .anon)},
    LevelEquivExpr.LevelEquivExprList as bs →
    LevelEquivExpr.LevelEquivExprList (as.take n) (bs.take n)
  | 0, _, _, _ => .nil
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons ha hr => .cons ha (levelEquivExprList_take n hr)

theorem levelEquivExprList_drop : ∀ (n : Nat) {as bs : List (Expr .anon)},
    LevelEquivExpr.LevelEquivExprList as bs →
    LevelEquivExpr.LevelEquivExprList (as.drop n) (bs.drop n)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons _ hr => levelEquivExprList_drop n hr

theorem levelEquivExprList_getD : ∀ (i : Nat) {as bs : List (Expr .anon)} {d₁ d₂ : Expr .anon},
    LevelEquivExpr.LevelEquivExprList as bs → LevelEquivExpr d₁ d₂ →
    LevelEquivExpr (as.getD i d₁) (bs.getD i d₂)
  | _, _, _, _, _, .nil, hd => hd
  | 0, _, _, _, _, .cons ha _, _ => ha
  | i + 1, _, _, _, _, .cons _ hr, hd => levelEquivExprList_getD i hr hd

theorem levelEquivExprList_reverse {as bs : List (Expr .anon)}
    (h : LevelEquivExpr.LevelEquivExprList as bs) :
    LevelEquivExpr.LevelEquivExprList as.reverse bs.reverse := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih =>
    simpa only [List.reverse_cons] using LevelEquivExpr.levelEquivExprList_append ih (.cons ha .nil)

theorem levelEquivExpr_instSpine : ∀ {as bs : List (Expr .anon)} (t : Nat) {e₁ e₂ : Expr .anon},
    LevelEquivExpr.LevelEquivExprList as bs → LevelEquivExpr e₁ e₂ →
    LevelEquivExpr (Expr.instSpine as t e₁) (Expr.instSpine bs t e₂)
  | _, _, _, _, _, .nil, he => he
  | _, _, t, _, _, .cons ha hr, he =>
    levelEquivExpr_instSpine (t - 1) hr (LevelEquivExpr.instantiate1 he ha t)

private theorem levelEquivExprList_getElem : ∀ (j : Nat) {xs ys : List (Expr .anon)},
    LevelEquivExpr.LevelEquivExprList xs ys →
    (hx : j < xs.length) → (hy : j < ys.length) →
    LevelEquivExpr xs[j] ys[j]
  | _, _, _, .nil, hx, _ => absurd hx (Nat.not_lt_zero _)
  | 0, _, _, .cons ha _, _, _ => ha
  | j + 1, _, _, .cons _ hr, hx, hy =>
    levelEquivExprList_getElem j hr (by simpa using hx) (by simpa using hy)

private theorem levelEquivExpr_instantiateList_aux : ∀ (n : Nat) {as bs : List (Expr .anon)},
    as.length ≤ n → LevelEquivExpr.LevelEquivExprList as bs →
    ∀ {e₁ e₂ : Expr .anon} (k : Nat), LevelEquivExpr e₁ e₂ →
      LevelEquivExpr (e₁.instantiateList as k) (e₂.instantiateList bs k)
  | 0, as, bs, hlen, hab, e₁, e₂, k, he => by
    have has : as = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst has
    cases hab
    induction he generalizing k with
    | @bvar i =>
      unfold Expr.instantiateList
      by_cases hlt : i < k
      · simp only [hlt, ↓reduceIte]; exact .bvar
      · simp only [hlt, ↓reduceIte, List.length_nil, Nat.not_lt_zero, Nat.sub_zero]; exact .bvar
    | fvar h => unfold Expr.instantiateList; exact .fvar h
    | sort h => unfold Expr.instantiateList; exact .sort h
    | const h => unfold Expr.instantiateList; exact .const h
    | lit => unfold Expr.instantiateList; exact .lit
    | app _ _ ih1 ih2 => unfold Expr.instantiateList; exact .app (ih1 k) (ih2 k)
    | lam _ _ ih1 ih2 => unfold Expr.instantiateList; exact .lam (ih1 k) (ih2 (k + 1))
    | forallE _ _ ih1 ih2 => unfold Expr.instantiateList; exact .forallE (ih1 k) (ih2 (k + 1))
    | proj _ ih => unfold Expr.instantiateList; exact .proj (ih k)
  | n + 1, as, bs, hlen, hab, e₁, e₂, k, he => by
    induction he generalizing k with
    | @bvar i =>
      unfold Expr.instantiateList
      by_cases hlt : i < k
      · simp only [hlt, ↓reduceIte]; exact .bvar
      · simp only [hlt, ↓reduceIte]
        have hlenEq := levelEquivExprList_length hab
        by_cases hin : i - k < as.length
        · have hin' : i - k < bs.length := hlenEq ▸ hin
          simp only [hin, hin', ↓reduceDIte]
          have htakeLen : (as.take (i - k)).length ≤ n := by
            rw [List.length_take]; omega
          exact levelEquivExpr_instantiateList_aux n htakeLen
            (levelEquivExprList_take (i - k) hab) k
            (levelEquivExprList_getElem (i - k) hab hin hin')
        · have hin' : ¬(i - k < bs.length) := hlenEq ▸ hin
          simp only [hin', ↓reduceDIte, hlenEq]; exact .bvar
    | fvar h => unfold Expr.instantiateList; exact .fvar h
    | sort h => unfold Expr.instantiateList; exact .sort h
    | const h => unfold Expr.instantiateList; exact .const h
    | lit => unfold Expr.instantiateList; exact .lit
    | app _ _ ih1 ih2 => unfold Expr.instantiateList; exact .app (ih1 k) (ih2 k)
    | lam _ _ ih1 ih2 => unfold Expr.instantiateList; exact .lam (ih1 k) (ih2 (k + 1))
    | forallE _ _ ih1 ih2 => unfold Expr.instantiateList; exact .forallE (ih1 k) (ih2 (k + 1))
    | proj _ ih => unfold Expr.instantiateList; exact .proj (ih k)

theorem levelEquivExpr_instantiateList {as bs : List (Expr .anon)}
    (hab : LevelEquivExpr.LevelEquivExprList as bs) :
    ∀ {e₁ e₂ : Expr .anon} (k : Nat), LevelEquivExpr e₁ e₂ →
      LevelEquivExpr (e₁.instantiateList as k) (e₂.instantiateList bs k) :=
  levelEquivExpr_instantiateList_aux as.length (Nat.le_refl _) hab

private theorem levelEquiv_fireSem {entry : ProjEntry .anon} {us vs : List Level}
    (h : LevelEquivList us vs) (hf : FireSem entry us) : FireSem entry vs := by
  intro hs φ
  rw [← levelEquiv_subst_congr entry.levelParams h entry.fieldSort φ]
  exact hf hs φ

private theorem levelEquiv_piResidual : ∀ {T₁ T₂ : Expr .anon} {as bs : List (Expr .anon)} {r₁ : Expr .anon},
    LevelEquivExpr T₁ T₂ → LevelEquivExpr.LevelEquivExprList as bs →
    piResidual T₁ as = some r₁ →
    ∃ r₂, piResidual T₂ bs = some r₂ ∧ LevelEquivExpr r₁ r₂
  | _, _, _, _, _, hT, .nil, hr => by
    simp only [piResidual, Option.some.injEq] at hr; subst hr; exact ⟨_, rfl, hT⟩
  | _, _, _, _, _, .forallE _ hb, .cons ha hr, hres => by
    simp only [piResidual] at hres ⊢
    exact levelEquiv_piResidual (LevelEquivExpr.instantiate1 hb ha 0) hr hres
  | _, _, _, _, _, .bvar, .cons _ _, hres | _, _, _, _, _, .fvar _, .cons _ _, hres
  | _, _, _, _, _, .sort _, .cons _ _, hres | _, _, _, _, _, .const _, .cons _ _, hres
  | _, _, _, _, _, .app _ _, .cons _ _, hres | _, _, _, _, _, .lam _ _, .cons _ _, hres
  | _, _, _, _, _, .lit, .cons _ _, hres | _, _, _, _, _, .proj _, .cons _ _, hres =>
    by simp [piResidual] at hres

private theorem levelEquivList_map_subst (lps : List LevelParam)
    {us₁ us₂ : List Level} (hus : LevelEquivList us₁ us₂) (ls : List Level) :
    LevelEquivList (ls.map (Level.subst lps us₁)) (ls.map (Level.subst lps us₂)) := by
  intro φ
  induction ls with
  | nil => trivial
  | cons l ls ih => exact ⟨levelEquiv_subst_congr lps hus l φ, ih⟩

private theorem levelEquiv_recFireComparands_fst (rl : RecRule .anon) (lps : List LevelParam)
    {us₁ us₂ : List Level} (hus : LevelEquivList us₁ us₂) (cvjLps : List LevelParam)
    (args₁ args₂ : List (Expr .anon)) (rP : Nat) :
    LevelEquivList (recFireComparands rl lps us₁ cvjLps args₁ rP).1
      (recFireComparands rl lps us₂ cvjLps args₂ rP).1 := by
  unfold recFireComparands
  cases rl.fire with
  | nested lvls pins => exact levelEquivList_map_subst lps hus lvls
  | plain | inert =>
    intro φ
    induction cvjLps with
    | nil => trivial
    | cons p ps ih => exact ⟨levelEquiv_subst_congr lps hus (.param p) φ, ih⟩

private theorem levelEquiv_pins_map (lps : List LevelParam) {us₁ us₂ : List Level}
    (hus : LevelEquivList us₁ us₂) {args₁ args₂ : List (Expr .anon)}
    (hargs : LevelEquivExpr.LevelEquivExprList args₁ args₂) (rP : Nat)
    (pins : List (Expr .anon)) (hpins : ∀ p ∈ pins, NoLetE p) :
    LevelEquivExpr.LevelEquivExprList
      (pins.map fun p => Expr.instSpine (args₁.take rP) (rP - 1) (p.instantiateLevelParams lps us₁))
      (pins.map fun p => Expr.instSpine (args₂.take rP) (rP - 1) (p.instantiateLevelParams lps us₂)) := by
  induction pins with
  | nil => exact .nil
  | cons p ps ih =>
    refine .cons ?_ (ih (fun q hq => hpins q (List.Mem.tail _ hq)))
    exact levelEquivExpr_instSpine (rP - 1) (levelEquivExprList_take rP hargs)
      (LevelEquivExpr.instantiateLevelParams_congr lps hus
        (noLetE_levelEquiv_refl (hpins p (List.Mem.head _))))

private theorem levelEquiv_recFireComparands_snd {env : Env .anon} (hnl : StoreNoLetE env)
    {c : Key .anon} {cv : ConstantVal .anon} {mI rP' : Nat} {rules : List (RecRule .anon)}
    (hrec : env.find? c = some (.recInfo cv mI rP' rules)) {rl : RecRule .anon} (hrl : rl ∈ rules)
    (lps : List LevelParam) {us₁ us₂ : List Level} (hus : LevelEquivList us₁ us₂)
    (cvjLps : List LevelParam) {args₁ args₂ : List (Expr .anon)}
    (hargs : LevelEquivExpr.LevelEquivExprList args₁ args₂) (rP : Nat) :
    LevelEquivExpr.LevelEquivExprList (recFireComparands rl lps us₁ cvjLps args₁ rP).2
      (recFireComparands rl lps us₂ cvjLps args₂ rP).2 := by
  unfold recFireComparands
  split
  · next lvls pins hfire =>
    exact levelEquiv_pins_map lps hus hargs rP pins ((hnl.rhs hrec rl hrl).2 lvls pins hfire)
  · exact levelEquivExprList_take rl.ctorParams hargs

private theorem levelEquivExpr_const_left {n : Key .anon} {us₁ : List Level} {x : Expr .anon}
    (h : LevelEquivExpr (.const n us₁) x) : ∃ us₂, x = .const n us₂ ∧ LevelEquivList us₁ us₂ := by
  cases h with
  | const hus => exact ⟨_, rfl, hus⟩

private theorem noLetE_of_natOpResult {c : Key .anon} {n₁ n₂ : Nat} {r : Expr .anon}
    (hr : natOpResult c n₁ n₂ = some r) : NoLetE r := by
  have h : (natOpResult c n₁ n₂).map (fun e => NoLetE e) =
      (natOpResult c n₁ n₂).map (fun _ => True) := by
    simp only [natOpResult, apply_ite (Option.map _), Option.map_some, Option.map_none, NoLetE]
  rw [hr] at h
  have h' : NoLetE r = True := Option.some.inj h
  exact of_eq_true h'

private theorem levelEquiv_unfoldDefinition {env : Env .anon} (hnl : StoreNoLetE env)
    {e₁ e₂ e₁' : Expr .anon} (he : LevelEquivExpr e₁ e₂) (hu : unfoldDefinition env e₁ = some e₁') :
    ∃ e₂', unfoldDefinition env e₂ = some e₂' ∧ LevelEquivExpr e₁' e₂' := by
  unfold unfoldDefinition at hu ⊢
  split at hu
  · rename_i n us₁ hfn₁
    have hfn₂ := LevelEquivExpr.getAppFn he
    rw [hfn₁] at hfn₂
    obtain ⟨us₂, hfn2eq, hus⟩ := levelEquivExpr_const_left hfn₂
    cases hf : env.find? n with
    | none => rw [hf] at hu; exact nomatch hu
    | some ci =>
      rw [hf] at hu
      cases ci with
      | defnInfo cv value hint =>
        dsimp only at hu
        split at hu
        · next hlen =>
          obtain rfl := Option.some.inj hu
          rw [hfn2eq]
          dsimp only
          rw [hf]
          dsimp only
          have hlen₂ : us₂.length = cv.levelParams.length := (levelEquivList_length hus).symm.trans hlen
          simp only [hlen₂, ↓reduceIte]
          refine ⟨_, rfl, LevelEquivExpr.mkAppN
            (LevelEquivExpr.instantiateLevelParams_congr cv.levelParams hus
              (noLetE_levelEquiv_refl (hnl.defn hf)))
            (LevelEquivExpr.getAppArgs he)⟩
        · exact nomatch hu
      | _ => exact nomatch hu
  · exact nomatch hu

private theorem levelEquivList_nil_right {us : List Level} (h : LevelEquivList [] us) : us = [] := by
  cases us with
  | nil => rfl
  | cons _ _ => exact False.elim (h (fun _ => 0))

/- Transport `KhmRules` derivations across `LevelEquivExpr` (simplified `Arena` levels). -/
private theorem noLetE_strLitList (cs : List Char) : NoLetE (Ix.Kernel.strLitList (md := .anon) cs) := by
  induction cs with
  | nil => trivial
  | cons _ _ ih => exact ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ih⟩

private theorem noLetE_strLitToConstructor (s : String) : NoLetE (strLitToConstructor (md := .anon) s) := by
  rw [Ix.Kernel.strLitToConstructor_eq]
  exact ⟨trivial, noLetE_strLitList s.toList⟩

private theorem natOffsetAdd_levelEquiv :
    ∀ {a₁ a₂ : Expr .anon}, LevelEquivExpr a₁ a₂ → natOffsetAdd a₁ = natOffsetAdd a₂
  | _, _, .bvar | _, _, .fvar _ | _, _, .sort _ | _, _, .const _ | _, _, .lam _ _
  | _, _, .forallE _ _ | _, _, .lit | _, _, .proj _ => rfl
  | _, _, .app hf hx => by
    cases hf with
    | const _ =>
      unfold natOffsetAdd
      split
      · exact natOffsetAdd_levelEquiv hx
      · rfl
    | app hff _ =>
      cases hff with
      | const _ =>
        cases hx with
        | @lit l => cases l <;> rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl

private theorem natOffsetOf_levelEquiv :
    ∀ {a₁ a₂ : Expr .anon}, LevelEquivExpr a₁ a₂ →
      (natOffsetOf a₁ = none → natOffsetOf a₂ = none) ∧
      (∀ b₁ k, natOffsetOf a₁ = some (b₁, k) →
        ∃ b₂, natOffsetOf a₂ = some (b₂, k) ∧ LevelEquivExpr b₁ b₂)
  | _, _, .bvar | _, _, .fvar _ | _, _, .sort _ | _, _, .const _ | _, _, .lam _ _
  | _, _, .forallE _ _ | _, _, .proj _ =>
    ⟨fun _ => rfl, fun _ _ h => nomatch h⟩
  | _, _, @LevelEquivExpr.lit l => by
    cases l with
    | natVal n =>
      constructor
      · intro h; simp [natOffsetOf] at h
      · intro b₁ k h; simp [natOffsetOf] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, rfl, .lit⟩
    | strVal _ => exact ⟨fun _ => rfl, fun _ _ h => nomatch h⟩
  | _, _, @LevelEquivExpr.app _ x₁ _ x₂ hf hx => by
    cases hf with
    | const _ =>
      have ihx := natOffsetOf_levelEquiv hx
      constructor
      · intro hn; unfold natOffsetOf at hn ⊢; split at hn <;> simp_all
      · intro b₁ k ho; unfold natOffsetOf at ho ⊢
        split at ho
        · rename_i hc
          injection ho with h1; unfold natOffsetStep at h1
          cases hox : natOffsetOf x₁ with
          | none =>
            rw [hox] at h1; injection h1 with hbx hkx; subst hbx; subst hkx
            exact ⟨_, by simp only [hc, ↓reduceIte, natOffsetStep, ihx.1 hox], hx⟩
          | some p =>
            rw [hox] at h1; injection h1 with hbx hkx; subst hbx; subst hkx
            obtain ⟨b₂, ho₂, hle⟩ := ihx.2 p.1 p.2 hox
            exact ⟨b₂, by simp only [hc, ↓reduceIte, natOffsetStep, ho₂], hle⟩
        · exact nomatch ho
    | @app _ x₁' _ x₂' hff hfx =>
      cases hff with
      | const _ =>
        cases hx with
        | @lit l =>
          cases l with
          | natVal m =>
            have ihx := natOffsetOf_levelEquiv hfx
            constructor
            · intro hn; unfold natOffsetOf at hn ⊢; split at hn <;> simp_all
            · intro b₁ k ho; unfold natOffsetOf at ho ⊢
              split at ho
              · rename_i hc
                injection ho with h1; unfold natOffsetStep at h1
                cases hox : natOffsetOf x₁' with
                | none =>
                  rw [hox] at h1; injection h1 with hbx hkx; subst hbx; subst hkx
                  exact ⟨_, by simp only [hc, ↓reduceIte, natOffsetStep, ihx.1 hox], hfx⟩
                | some p =>
                  rw [hox] at h1; injection h1 with hbx hkx; subst hbx; subst hkx
                  obtain ⟨b₂, ho₂, hle⟩ := ihx.2 p.1 p.2 hox
                  exact ⟨b₂, by simp only [hc, ↓reduceIte, natOffsetStep, ho₂], hle⟩
              · exact nomatch ho
          | strVal _ => exact ⟨fun _ => rfl, fun _ _ h => nomatch h⟩
        | _ => exact ⟨fun _ => rfl, fun _ _ h => nomatch h⟩
      | _ => exact ⟨fun _ => rfl, fun _ _ h => nomatch h⟩
    | _ => exact ⟨fun _ => rfl, fun _ _ h => nomatch h⟩

mutual

theorem khmRed_levelEquiv {env : Env .anon} (hnl : StoreNoLetE env) :
    ∀ {d : Nat} {e₁ e₁' : Expr .anon}, KhmRed env d e₁ e₁' →
      ∀ {e₂ : Expr .anon}, LevelEquivExpr e₁ e₂ →
        ∃ e₂', LevelEquivExpr e₁' e₂' ∧ KhmRed env d e₂ e₂'
  | _, _, _, .refl, _, he => ⟨_, he, .refl⟩
  | _, _, _, .trans h1 h2, _, he => by
    obtain ⟨m₂, hm, hr1⟩ := khmRed_levelEquiv hnl h1 he
    obtain ⟨e₂', he', hr2⟩ := khmRed_levelEquiv hnl h2 hm
    exact ⟨e₂', he', .trans hr1 hr2⟩
  | _, _, _, .appFn h, _, he => by
    cases he with
    | app hf ha =>
      obtain ⟨f₂', hf', hr⟩ := khmRed_levelEquiv hnl h hf
      exact ⟨.app f₂' _, .app hf' ha, .appFn hr⟩
  | _, _, _, .projArg h, _, he => by
    cases he with
    | proj he =>
      obtain ⟨e₂', he', hr⟩ := khmRed_levelEquiv hnl h he
      exact ⟨.proj _ _ e₂', .proj he', .projArg hr⟩
  | _, _, _, .betaGate hnev, _, he => by
    cases he with
    | app hf ha =>
      cases hf with
      | lam _ hb => exact ⟨_, LevelEquivExpr.instantiate1 hb ha 0, .betaGate hnev⟩
  | _, _, _, .beta hta hd, _, he => by
    cases he with
    | app hf ha =>
      cases hf with
      | lam hty hb =>
        obtain ⟨ta₂, htaE, hinf⟩ := khmInfer_levelEquiv hnl hta ha
        exact ⟨_, LevelEquivExpr.instantiate1 hb ha 0,
          .beta hinf (khmDefEq_levelEquiv hnl hd htaE hty)⟩
  | _, _, _, .delta hu, _, he => by
    obtain ⟨e₂', hu₂, he'⟩ := levelEquiv_unfoldDefinition hnl he hu
    exact ⟨e₂', he', .delta hu₂⟩
  | _, _, _, .natLit (n := n) h, _, he => by
    cases he with
    | lit =>
      exact ⟨natLitToConstructor n,
        by cases n <;> exact noLetE_levelEquiv_refl (by simp [natLitToConstructor, NoLetE]),
        .natLit h⟩
  | _, _, _, .strLit (s := s) h, _, he => by
    cases he with
    | lit =>
      exact ⟨strLitToConstructor s, noLetE_levelEquiv_refl (noLetE_strLitToConstructor s), .strLit h⟩
  | _, _, _, .natSucc hsup hw hn, _, he => by
    cases he with
    | app hf ha =>
      cases hf with
      | const hus =>
        obtain rfl := levelEquivList_nil_right hus
        obtain ⟨w₂, hwE, hr⟩ := khmRed_levelEquiv hnl hw ha
        exact ⟨_, .lit, .natSucc hsup hr (by rw [← LevelEquivExpr.rawNatLit?_eq hwE]; exact hn)⟩
  | _, _, _, .natPred hst hw hn, _, he => by
    cases he with
    | app hf ha =>
      cases hf with
      | const hus =>
        obtain rfl := levelEquivList_nil_right hus
        obtain ⟨w₂, hwE, hr⟩ := khmRed_levelEquiv hnl hw ha
        exact ⟨_, .lit, .natPred hst hr (by rw [← LevelEquivExpr.rawNatLit?_eq hwE]; exact hn)⟩
  | _, _, _, .natOp hc hst hwa hn1 hwb hn2 hr, _, he => by
    cases he with
    | app hf hb =>
      cases hf with
      | app hfn ha =>
        cases hfn with
        | const hus =>
          obtain rfl := levelEquivList_nil_right hus
          obtain ⟨wa₂, hwaE, hra⟩ := khmRed_levelEquiv hnl hwa ha
          obtain ⟨wb₂, hwbE, hrb⟩ := khmRed_levelEquiv hnl hwb hb
          exact ⟨_, noLetE_levelEquiv_refl (noLetE_of_natOpResult hr),
            .natOp hc hst hra (by rw [← LevelEquivExpr.rawNatLit?_eq hwaE]; exact hn1)
              hrb (by rw [← LevelEquivExpr.rawNatLit?_eq hwbE]; exact hn2) hr⟩
  | _, _, _, .natAddSucc (k := k) hsup hty, _, he => by
    cases he with
    | app hf hlit =>
      cases hf with
      | app hfn hb =>
        cases hfn with
        | const _ =>
          cases hlit with
          | lit =>
            refine ⟨.app (.const natSuccName []) (natAddLit _ k), ?_, .natAddSucc hsup hty⟩
            cases k with
            | zero => exact .app (.const (levelEquivList_refl [])) hb
            | succ k' => exact .app (.const (levelEquivList_refl [])) (.app (.app (.const (levelEquivList_refl [])) hb) .lit)
  | _, _, _, .natAddZero hsup hty hw hn, _, he => by
    cases he with
    | app hf ha =>
      cases hf with
      | app hfn hb =>
        cases hfn with
        | const _ =>
          obtain ⟨w₂, hwE, hr⟩ := khmRed_levelEquiv hnl hw ha
          exact ⟨_, hb, .natAddZero hsup hty hr (by rw [← LevelEquivExpr.rawNatLit?_eq hwE]; exact hn)⟩
  | _, _, _, .proj hent hhead hi hlen hus hfire hctor hcerts, _, hp => by
    cases hp with
    | proj he =>
      have hfn := LevelEquivExpr.getAppFn he
      rw [hhead] at hfn
      obtain ⟨us₂, hhead₂, husE⟩ := levelEquivExpr_const_left hfn
      have hargs := LevelEquivExpr.getAppArgs he
      have hlen₂ : _ = _ := (levelEquivExprList_length hargs).symm.trans hlen
      have hus₂ : us₂.length = _ := (levelEquivList_length husE).symm.trans hus
      have hfire₂ := levelEquiv_fireSem husE hfire
      have hc₂ := khmCerts_levelEquiv hnl hcerts
        (LevelEquivExpr.instantiateLevelParams_congr _ husE
          (noLetE_levelEquiv_refl (hnl.type hctor)))
        hargs
      exact ⟨_, levelEquivExprList_getD _ hargs .bvar,
        .proj hent hhead₂ hi hlen₂ hus₂ hfire₂ hctor hc₂⟩
  | _, _, _, .iota (cv := cv) (mI := mI) (rP := rP) (cvj := cvj) (rl := rl)
      hhead hrec hlen hus hmajor hmhead hctor hrule hmlen hfire
      hlv hparams hcertR hcertC hres hidx, e₂, he => by
    have hrl := List.mem_of_find?_eq_some hrule
    have hfn := LevelEquivExpr.getAppFn he
    rw [hhead] at hfn
    obtain ⟨us₂, hhead₂, husE⟩ := levelEquivExpr_const_left hfn
    have hargs := LevelEquivExpr.getAppArgs he
    obtain ⟨major₂, hmajE, hmajR⟩ := khmRed_levelEquiv hnl hmajor
      (levelEquivExprList_getD _ hargs .bvar)
    have hmfn := LevelEquivExpr.getAppFn hmajE
    rw [hmhead] at hmfn
    obtain ⟨usj₂, hmhead₂, husjE⟩ := levelEquivExpr_const_left hmfn
    have hmargs := LevelEquivExpr.getAppArgs hmajE
    have hlen₂ := (levelEquivExprList_length hargs).symm.trans hlen
    have hus₂ := (levelEquivList_length husE).symm.trans hus
    have hmlen₂ := (levelEquivExprList_length hmargs).symm.trans hmlen
    have hlv₂ : ∀ φ, Level.EvalEqList φ usj₂
        (recFireComparands rl cv.levelParams us₂ cvj.levelParams e₂.getAppArgs rP).1 :=
      levelEquivList_trans (levelEquivList_symm husjE)
        (levelEquivList_trans hlv (levelEquiv_recFireComparands_fst rl cv.levelParams husE cvj.levelParams _ e₂.getAppArgs rP))
    have hparams₂ := fun hc =>
      khmDefEqList_levelEquiv hnl (hparams hc)
        (levelEquivExprList_take rl.ctorParams hmargs)
        (levelEquiv_recFireComparands_snd hnl hrec hrl cv.levelParams husE cvj.levelParams hargs rP)
    have hcertR₂ := khmCerts_levelEquiv hnl hcertR
      (LevelEquivExpr.instantiateLevelParams_congr cv.levelParams husE
        (noLetE_levelEquiv_refl (hnl.type hrec)))
      (LevelEquivExpr.levelEquivExprList_append (levelEquivExprList_take mI hargs) (.cons hmajE .nil))
    have hcertC₂ := khmCerts_levelEquiv hnl hcertC
      (LevelEquivExpr.instantiateLevelParams_congr cvj.levelParams husjE
        (noLetE_levelEquiv_refl (hnl.type hctor)))
      hmargs
    by_cases hne : mI ≠ rP
    · obtain ⟨res₂, hres₂, hresE⟩ := levelEquiv_piResidual
        (LevelEquivExpr.instantiateLevelParams_congr cvj.levelParams husjE
          (noLetE_levelEquiv_refl (hnl.type hctor)))
        hmargs (hres hne)
      exact ⟨_,
        LevelEquivExpr.mkAppN
          (LevelEquivExpr.instantiateLevelParams_congr cv.levelParams husE
            (noLetE_levelEquiv_refl (hnl.rhs hrec rl hrl).1))
          (LevelEquivExpr.levelEquivExprList_append
            (levelEquivExprList_take rP hargs) (levelEquivExprList_drop rl.ctorParams hmargs)),
        .iota hhead₂ hrec hlen₂ hus₂ hmajR hmhead₂ hctor hrule hmlen₂ hfire hlv₂
          hparams₂ hcertR₂ hcertC₂ (fun _ => hres₂)
          (fun _ => khmDefEqList_levelEquiv hnl (hidx hne)
            (levelEquivExprList_drop rl.ctorParams (LevelEquivExpr.getAppArgs hresE))
            (levelEquivExprList_drop rP (levelEquivExprList_take mI hargs)))⟩
    · exact ⟨_,
        LevelEquivExpr.mkAppN
          (LevelEquivExpr.instantiateLevelParams_congr cv.levelParams husE
            (noLetE_levelEquiv_refl (hnl.rhs hrec rl hrl).1))
          (LevelEquivExpr.levelEquivExprList_append
            (levelEquivExprList_take rP hargs) (levelEquivExprList_drop rl.ctorParams hmargs)),
        .iota (residual := .bvar 0) hhead₂ hrec hlen₂ hus₂ hmajR hmhead₂ hctor hrule hmlen₂ hfire hlv₂
          hparams₂ hcertR₂ hcertC₂
          (fun h => absurd h hne) (fun h => absurd h hne)⟩

theorem khmDefEq_levelEquiv {env : Env .anon} (hnl : StoreNoLetE env) :
    ∀ {d : Nat} {a₁ b₁ : Expr .anon}, KhmDefEq env d a₁ b₁ →
      ∀ {a₂ b₂ : Expr .anon}, LevelEquivExpr a₁ a₂ → LevelEquivExpr b₁ b₂ →
        KhmDefEq env d a₂ b₂
  | _, _, _, .refl, _, _, ha, hb => (ha.symm.trans hb).to_khmDefEq
  | _, _, _, .symm h, _, _, ha, hb => .symm (khmDefEq_levelEquiv hnl h hb ha)
  | _, _, _, .redL hr hd, _, _, ha, hb => by
    obtain ⟨a₂', ha', hr₂⟩ := khmRed_levelEquiv hnl hr ha
    exact .redL hr₂ (khmDefEq_levelEquiv hnl hd ha' hb)
  | _, _, _, .sort h, _, _, ha, hb => by
    cases ha with | sort hu => cases hb with | sort hv =>
      exact .sort (fun φ => (hu φ).symm.trans ((h φ).trans (hv φ)))
  | _, _, _, .fvar, _, _, ha, hb => by
    cases ha with | fvar _ => cases hb with | fvar _ => exact .fvar
  | _, _, _, .const h, _, _, ha, hb => by
    cases ha with | const hu => cases hb with | const hv =>
      exact .const (levelEquivList_trans (levelEquivList_symm hu) (levelEquivList_trans h hv))
  | _, _, _, .natZero, _, _, ha, hb => by
    cases ha with | lit => cases hb with | const hus =>
      obtain rfl := levelEquivList_nil_right hus; exact .natZero
  | _, _, _, .natSucc h, _, _, ha, hb => by
    cases ha with | lit => cases hb with | app hf hx => cases hf with | const hus =>
      obtain rfl := levelEquivList_nil_right hus
      exact .natSucc (khmDefEq_levelEquiv hnl h .lit hx)
  | _, _, _, .natOffset hsup hty ha hb hbase, _, _, haE, hbE => by
    obtain ⟨ba₂, ha₂, hbaE⟩ := (natOffsetOf_levelEquiv haE).2 _ _ ha
    obtain ⟨bb₂, hb₂, hbbE⟩ := (natOffsetOf_levelEquiv hbE).2 _ _ hb
    exact .natOffset hsup
      (fun h' => hty (by rw [natOffsetAdd_levelEquiv haE, natOffsetAdd_levelEquiv hbE]; exact h'))
      ha₂ hb₂ (khmDefEq_levelEquiv hnl hbase hbaE hbbE)
  | _, _, _, .forallE h1 h2 hpw, _, _, ha, hb => by
    cases ha with | forallE hty1 hb1 => cases hb with | forallE hty2 hb2 =>
      exact .forallE (khmDefEq_levelEquiv hnl h1 hty1 hty2)
        (khmDefEq_levelEquiv hnl h2 (LevelEquivExpr.instantiate1 hb1 (.fvar hty2) 0)
          (LevelEquivExpr.instantiate1 hb2 (.fvar hty2) 0)) hpw
  | _, _, _, .lam h1 h2 hpw, _, _, ha, hb => by
    cases ha with | lam hty1 hb1 => cases hb with | lam hty2 hb2 =>
      exact .lam (khmDefEq_levelEquiv hnl h1 hty1 hty2)
        (khmDefEq_levelEquiv hnl h2 (LevelEquivExpr.instantiate1 hb1 (.fvar hty2) 0)
          (LevelEquivExpr.instantiate1 hb2 (.fvar hty2) 0)) hpw
  | _, _, _, .app h1 h2, _, _, ha, hb => by
    cases ha with | app hf1 ha1 => cases hb with | app hf2 ha2 =>
      exact .app (khmDefEq_levelEquiv hnl h1 hf1 hf2) (khmDefEq_levelEquiv hnl h2 ha1 ha2)
  | _, _, _, .proj h, _, _, ha, hb => by
    cases ha with | proj h1 => cases hb with | proj h2 =>
      exact .proj (khmDefEq_levelEquiv hnl h h1 h2)
  | _, _, _, .eta hb hr hdom hbody hpw, _, _, ha, hb2 => by
    cases ha with | lam hty1 hb1 =>
      obtain ⟨tb₂, htbE, hinf⟩ := khmInfer_levelEquiv hnl hb hb2
      obtain ⟨w₂, hwE, hr₂⟩ := khmRed_levelEquiv hnl hr htbE
      cases hwE with
      | forallE hty2 _ =>
        exact .eta hinf hr₂ (khmDefEq_levelEquiv hnl hdom hty2 hty1)
          (khmDefEq_levelEquiv hnl hbody
            (LevelEquivExpr.instantiate1 hb1 (.fvar hty1) 0) (.app hb2 (.fvar hty1))) hpw
  | _, _, _, .proofFast h1 h2, _, _, ha, hb =>
    .proofFast (by rw [← LevelEquivExpr.isProofFast_eq env.find? ha]; exact h1)
      (by rw [← LevelEquivExpr.isProofFast_eq env.find? hb]; exact h2)
  | _, _, _, .proofIrrel h1 h2 h3 h4 h5 h6 h7 h8, _, _, ha, hb => by
    obtain ⟨ta₂, htaE, hi1⟩ := khmInfer_levelEquiv hnl h1 ha
    obtain ⟨tta₂, httaE, hi2⟩ := khmInfer_levelEquiv hnl h2 htaE
    obtain ⟨su₂, hsuE, hr1⟩ := khmRed_levelEquiv hnl h3 httaE
    cases hsuE with
    | sort hu =>
      obtain ⟨tb₂, htbE, hi5⟩ := khmInfer_levelEquiv hnl h5 hb
      obtain ⟨ttb₂, httbE, hi6⟩ := khmInfer_levelEquiv hnl h6 htbE
      obtain ⟨sv₂, hsvE, hr5⟩ := khmRed_levelEquiv hnl h7 httbE
      cases hsvE with
      | sort hv =>
        exact .proofIrrel hi1 hi2 hr1 (fun φ => (hu φ).symm.trans (h4 φ))
          hi5 hi6 hr5 (fun φ => (hv φ).symm.trans (h8 φ))
  | _, _, _, .unitLike h1 h2 h3 h4 h5 h6, _, _, ha, hb => by
    obtain ⟨ta₂, htaE, hi1⟩ := khmInfer_levelEquiv hnl h1 ha
    obtain ⟨wta₂, hwtaE, hr1⟩ := khmRed_levelEquiv hnl h2 htaE
    obtain ⟨tb₂, htbE, hi4⟩ := khmInfer_levelEquiv hnl h4 hb
    obtain ⟨wtb₂, hwtbE, hr4⟩ := khmRed_levelEquiv hnl h5 htbE
    exact .unitLike hi1 hr1 (by rw [← LevelEquivExpr.isUnitLikeTy_eq env hwtaE]; exact h3)
      hi4 hr4 (by rw [← LevelEquivExpr.isUnitLikeTy_eq env hwtbE]; exact h6)
  | _, _, _, .structEta (b := b₁) (T := T) (cvT := cvT) (caps := caps)
      htb hwtb hfnA hctor hlenA hfnW hind heta hetaC hresT hresC hlenW hus' hlps htow hlv hcerts hparams hfields,
      a₂, b₂, ha, hb => by
    obtain ⟨tb₂, htbE, hiB⟩ := khmInfer_levelEquiv hnl htb hb
    obtain ⟨wtb₂, hwtbE, hrB⟩ := khmRed_levelEquiv hnl hwtb htbE
    have hfnA' := LevelEquivExpr.getAppFn ha; rw [hfnA] at hfnA'
    obtain ⟨us₂, hfnA₂, husE⟩ := levelEquivExpr_const_left hfnA'
    have hargsA := LevelEquivExpr.getAppArgs ha
    have hfnW' := LevelEquivExpr.getAppFn hwtbE; rw [hfnW] at hfnW'
    obtain ⟨us'₂, hfnW₂, hus'E⟩ := levelEquivExpr_const_left hfnW'
    have hargsW := LevelEquivExpr.getAppArgs hwtbE
    have hlv₂ : ∀ φ, Level.EvalEqList φ us₂ us'₂ :=
      levelEquivList_trans (levelEquivList_symm husE) (levelEquivList_trans hlv hus'E)
    have hc₂ := khmCerts_levelEquiv hnl hcerts
      (LevelEquivExpr.instantiateLevelParams_congr cvT.levelParams hus'E
        (noLetE_levelEquiv_refl (hnl.type hind))) hargsW
    have hp₂ := khmDefEqList_levelEquiv hnl hparams
      (levelEquivExprList_take caps.etaParams hargsA) hargsW
    have hprojsE : ∀ (l : List Nat),
        LevelEquivExpr.LevelEquivExprList (l.map fun j => .proj T j b₁) (l.map fun j => .proj T j b₂) := by
      intro l; induction l with
      | nil => exact .nil
      | cons _ _ ih => exact .cons (.proj hb) ih
    have hf₂ := khmDefEqList_levelEquiv hnl hfields
      (levelEquivExprList_drop caps.etaParams hargsA) (hprojsE (List.range caps.etaFields))
    exact .structEta hiB hrB hfnA₂ hctor ((levelEquivExprList_length hargsA).symm.trans hlenA)
      hfnW₂ hind heta hetaC hresT hresC ((levelEquivExprList_length hargsW).symm.trans hlenW)
      ((levelEquivList_length hus'E).symm.trans hus') hlps htow hlv₂ hc₂ hp₂ hf₂
  | _, _, _, .structUnit (cvT := cvT)
      hta hwta hfnW hind hun hresT hlenW hus' htb hwtb hde hcerts,
      a₂, b₂, ha, hb => by
    obtain ⟨ta₂, htaE, hiA⟩ := khmInfer_levelEquiv hnl hta ha
    obtain ⟨wta₂, hwtaE, hrA⟩ := khmRed_levelEquiv hnl hwta htaE
    obtain ⟨tb₂, htbE, hiB⟩ := khmInfer_levelEquiv hnl htb hb
    obtain ⟨wtb₂, hwtbE, hrB⟩ := khmRed_levelEquiv hnl hwtb htbE
    have hfnW' := LevelEquivExpr.getAppFn hwtaE; rw [hfnW] at hfnW'
    obtain ⟨us'₂, hfnW₂, hus'E⟩ := levelEquivExpr_const_left hfnW'
    have hargsW := LevelEquivExpr.getAppArgs hwtaE
    have hc₂ := khmCerts_levelEquiv hnl hcerts
      (LevelEquivExpr.instantiateLevelParams_congr cvT.levelParams hus'E
        (noLetE_levelEquiv_refl (hnl.type hind))) hargsW
    exact .structUnit hiA hrA hfnW₂ hind hun hresT
      ((levelEquivExprList_length hargsW).symm.trans hlenW)
      ((levelEquivList_length hus'E).symm.trans hus')
      hiB hrB (khmDefEq_levelEquiv hnl hde hwtaE hwtbE) hc₂

theorem khmInfer_levelEquiv {env : Env .anon} (hnl : StoreNoLetE env) :
    ∀ {g : Grade} {d : Nat} {e₁ t₁ : Expr .anon}, KhmInfer env g d e₁ t₁ →
      ∀ {e₂ : Expr .anon}, LevelEquivExpr e₁ e₂ →
        ∃ t₂, LevelEquivExpr t₁ t₂ ∧ KhmInfer env g d e₂ t₂
  | _, _, _, _, .sort, _, he => by
    cases he with | sort hu =>
      exact ⟨.sort (.succ _), .sort (fun φ => by simp [Level.eval, hu φ]), .sort⟩
  | _, _, _, _, .fvar h, _, he => by
    cases he with | fvar hty => exact ⟨_, hty, .fvar h⟩
  | _, _, _, _, .const hf htw hlen, _, he => by
    cases he with | const hus =>
      exact ⟨_, LevelEquivExpr.instantiateLevelParams_congr _ hus (noLetE_levelEquiv_refl (hnl.type hf)),
        .const hf htw ((levelEquivList_length hus).symm.trans hlen)⟩
  | _, _, _, _, .natLit h, _, he => by
    cases he with | lit => exact ⟨_, .const (levelEquivList_refl []), .natLit h⟩
  | _, _, _, _, .strLit h, _, he => by
    cases he with | lit => exact ⟨_, .const (levelEquivList_refl []), .strLit h⟩
  | _, _, _, _, .forallE hs hrs hbs hrbs hpw, _, he => by
    cases he with | forallE hty hb =>
      obtain ⟨s₂, hsE, his⟩ := khmInfer_levelEquiv hnl hs hty
      obtain ⟨su₂, hsuE, hrs₂⟩ := khmRed_levelEquiv hnl hrs hsE
      cases hsuE with
      | sort hu =>
        obtain ⟨bs₂, hbsE, hibs⟩ := khmInfer_levelEquiv hnl hbs
          (LevelEquivExpr.instantiate1 hb (.fvar hty) 0)
        obtain ⟨sv₂, hsvE, hrbs₂⟩ := khmRed_levelEquiv hnl hrbs hbsE
        cases hsvE with
        | sort hv =>
          refine ⟨.sort (.imax _ _),
            .sort (fun φ => by simp only [Level.eval, hu φ, hv φ]),
            .forallE his hrs₂ hibs hrbs₂ ((levelEquiv_zeronessOf hv).symm.trans hpw)⟩
  | _, _, _, _, .lam (g := g) (body := body) hs hrs hbt hpw1 hbt2 hrt2 hpw2, _, he => by
    cases he with | lam hty hb =>
      have hdom : g = .full → ∃ s₂ u₂, KhmInfer env .full _ _ s₂ ∧ KhmRed env _ s₂ (.sort u₂) := fun hg => by
        obtain ⟨s₂, hsE, his⟩ := khmInfer_levelEquiv hnl (hs hg) hty
        obtain ⟨su₂, hsuE, hrs₂⟩ := khmRed_levelEquiv hnl (hrs hg) hsE
        cases hsuE with
        | sort _ => exact ⟨s₂, _, his, hrs₂⟩
      obtain ⟨bt₂, hbtE, hibt⟩ := khmInfer_levelEquiv hnl hbt
        (LevelEquivExpr.instantiate1 hb (.fvar hty) 0)
      have hlpw := LevelEquivExpr.lamPw_eq hb
      by_cases hlp : body.lamPw = none
      · obtain ⟨btt₂, hbttE, hibtt⟩ := khmInfer_levelEquiv hnl (hbt2 hlp) hbtE
        obtain ⟨sv₂, hsvE, hrt₂⟩ := khmRed_levelEquiv hnl (hrt2 hlp) hbttE
        cases hsvE with
        | sort hv =>
          by_cases hg : g = .full
          · subst hg
            obtain ⟨s₂, u₂, his, hrs₂⟩ := hdom rfl
            exact ⟨_, .forallE hty (LevelEquivExpr.abstract1 _ hbtE 0),
              .lam (fun _ => his) (fun _ => hrs₂) hibt
                (fun _ hp => hpw1 _ (hlpw.trans hp))
                (fun _ => hibtt) (fun _ => hrt₂)
                (fun _ => (levelEquiv_zeronessOf hv).symm.trans (hpw2 hlp))⟩
          · exact ⟨_, .forallE hty (LevelEquivExpr.abstract1 _ hbtE 0),
              .lam (s := .bvar 0) (u := .zero) (fun h => absurd h hg) (fun h => absurd h hg) hibt
                (fun _ hp => hpw1 _ (hlpw.trans hp))
                (fun _ => hibtt) (fun _ => hrt₂)
                (fun _ => (levelEquiv_zeronessOf hv).symm.trans (hpw2 hlp))⟩
      · by_cases hg : g = .full
        · subst hg
          obtain ⟨s₂, u₂, his, hrs₂⟩ := hdom rfl
          exact ⟨_, .forallE hty (LevelEquivExpr.abstract1 _ hbtE 0),
            .lam (btt := .bvar 0) (v := .zero) (fun _ => his) (fun _ => hrs₂) hibt
              (fun _ hp => hpw1 _ (hlpw.trans hp))
              (fun hn => absurd (hlpw.trans hn) hlp)
              (fun hn => absurd (hlpw.trans hn) hlp)
              (fun hn => absurd (hlpw.trans hn) hlp)⟩
        · exact ⟨_, .forallE hty (LevelEquivExpr.abstract1 _ hbtE 0),
            .lam (s := .bvar 0) (u := .zero) (btt := .bvar 0) (v := .zero)
              (fun h => absurd h hg) (fun h => absurd h hg) hibt
              (fun _ hp => hpw1 _ (hlpw.trans hp))
              (fun hn => absurd (hlpw.trans hn) hlp)
              (fun hn => absurd (hlpw.trans hn) hlp)
              (fun hn => absurd (hlpw.trans hn) hlp)⟩
  | _, _, _, _, .lamPW (g := g) hs hrs hbt hlp hts, _, he => by
    cases he with | lam hty hb =>
      have hdom : g = .full → ∃ s₂ u₂, KhmInfer env .full _ _ s₂ ∧ KhmRed env _ s₂ (.sort u₂) := fun hg => by
        obtain ⟨s₂, hsE, his⟩ := khmInfer_levelEquiv hnl (hs hg) hty
        obtain ⟨su₂, hsuE, hrs₂⟩ := khmRed_levelEquiv hnl (hrs hg) hsE
        cases hsuE with
        | sort _ => exact ⟨s₂, _, his, hrs₂⟩
      obtain ⟨bt₂, hbtE, hibt⟩ := khmInfer_levelEquiv hnl hbt
        (LevelEquivExpr.instantiate1 hb (.fvar hty) 0)
      have hlp₂ : _ = none := (LevelEquivExpr.lamPw_eq hb).symm.trans hlp
      have hts₂ : typeSortPW env.find? bt₂ = some _ :=
        (LevelEquivExpr.typeSortPW_eq env.find? hbtE).symm.trans hts
      by_cases hg : g = .full
      · subst hg
        obtain ⟨s₂, u₂, his, hrs₂⟩ := hdom rfl
        exact ⟨_, .forallE hty (LevelEquivExpr.abstract1 _ hbtE 0),
          .lamPW (fun _ => his) (fun _ => hrs₂) hibt hlp₂ hts₂⟩
      · exact ⟨_, .forallE hty (LevelEquivExpr.abstract1 _ hbtE 0),
          .lamPW (s := .bvar 0) (u := .zero) (fun h => absurd h hg) (fun h => absurd h hg) hibt hlp₂ hts₂⟩
  | _, _, _, _, .app htf hw hta hde, _, he => by
    cases he with | app hf ha =>
      obtain ⟨tf₂, htfE, hitf⟩ := khmInfer_levelEquiv hnl htf hf
      obtain ⟨w₂, hwE, hrw⟩ := khmRed_levelEquiv hnl hw htfE
      cases hwE with
      | forallE hty hbod =>
        obtain ⟨ta₂, htaE, hita⟩ := khmInfer_levelEquiv hnl hta ha
        exact ⟨_, LevelEquivExpr.instantiate1 hbod ha 0,
          .app hitf hrw hita (khmDefEq_levelEquiv hnl hde htaE hty)⟩
  | _, _, _, _, .appSkip htf hw hnev, _, he => by
    cases he with | app hf ha =>
      obtain ⟨tf₂, htfE, hitf⟩ := khmInfer_levelEquiv hnl htf hf
      obtain ⟨w₂, hwE, hrw⟩ := khmRed_levelEquiv hnl hw htfE
      cases hwE with
      | forallE _ hbod =>
        exact ⟨_, LevelEquivExpr.instantiate1 hbod ha 0, .appSkip hitf hrw hnev⟩
  | _, _, _, _, .proj htpe hte hhead hent hlen hus hfire, _, he => by
    cases he with | proj hpe =>
      obtain ⟨tpe₂, htpeE, hitpe⟩ := khmInfer_levelEquiv hnl htpe hpe
      obtain ⟨te₂, hteE, hrte⟩ := khmRed_levelEquiv hnl hte htpeE
      have hfn := LevelEquivExpr.getAppFn hteE
      rw [hhead] at hfn
      obtain ⟨us₂, hhead₂, husE⟩ := levelEquivExpr_const_left hfn
      have hargs := LevelEquivExpr.getAppArgs hteE
      refine ⟨_,
        levelEquivExpr_instantiateList (.cons hpe (levelEquivExprList_reverse hargs)) 0
          (LevelEquivExpr.instantiateLevelParams_congr _ husE
            (noLetE_levelEquiv_refl (hnl.proj hent))),
        .proj hitpe hrte hhead₂ hent ((levelEquivExprList_length hargs).symm.trans hlen)
          ((levelEquivList_length husE).symm.trans hus) (levelEquiv_fireSem husE hfire)⟩

theorem khmCerts_levelEquiv {env : Env .anon} (hnl : StoreNoLetE env) :
    ∀ {d : Nat} {lic : Bool} {T₁ : Expr .anon} {args₁ : List (Expr .anon)},
      KhmCerts env d lic T₁ args₁ →
      ∀ {T₂ : Expr .anon} {args₂ : List (Expr .anon)},
        LevelEquivExpr T₁ T₂ → LevelEquivExpr.LevelEquivExprList args₁ args₂ →
        KhmCerts env d lic T₂ args₂
  | _, _, _, _, .nil, _, _, _, hargs => by cases hargs with | nil => exact .nil
  | _, _, _, _, .skip hlic hnev hr, _, _, hT, hargs => by
    cases hT with | forallE _ hbod => cases hargs with | cons ha hr' =>
      exact .skip hlic hnev (khmCerts_levelEquiv hnl hr (LevelEquivExpr.instantiate1 hbod ha 0) hr')
  | _, _, _, _, .cert hta hde hr, _, _, hT, hargs => by
    cases hT with | forallE hty hbod => cases hargs with | cons ha hr' =>
      obtain ⟨ta₂, htaE, hita⟩ := khmInfer_levelEquiv hnl hta ha
      exact .cert hita (khmDefEq_levelEquiv hnl hde htaE hty)
        (khmCerts_levelEquiv hnl hr (LevelEquivExpr.instantiate1 hbod ha 0) hr')

theorem khmDefEqList_levelEquiv {env : Env .anon} (hnl : StoreNoLetE env) :
    ∀ {d : Nat} {as₁ bs₁ : List (Expr .anon)}, KhmDefEqList env d as₁ bs₁ →
      ∀ {as₂ bs₂ : List (Expr .anon)},
        LevelEquivExpr.LevelEquivExprList as₁ as₂ →
        LevelEquivExpr.LevelEquivExprList bs₁ bs₂ →
        KhmDefEqList env d as₂ bs₂
  | _, _, _, .nil, _, _, ha, hb => by cases ha with | nil => cases hb with | nil => exact .nil
  | _, _, _, .cons h1 h2, _, _, ha, hb => by
    cases ha with | cons ha1 ha2 => cases hb with | cons hb1 hb2 =>
      exact .cons (khmDefEq_levelEquiv hnl h1 ha1 hb1) (khmDefEqList_levelEquiv hnl h2 ha2 hb2)

end

/-! ## 5. Direct Environment Weakening (`EnvExt`) on `KhmRules` -/

private theorem unfoldDefinition_weaken {env env' : Env .anon} (hExt : EnvExt env env')
    {e e' : Expr .anon} (hu : unfoldDefinition env e = some e') :
    unfoldDefinition env' e = some e' := by
  unfold unfoldDefinition at hu ⊢
  split at hu
  · rename_i n us hfn
    cases hf : env.find? n with
    | none => rw [hf] at hu; exact nomatch hu
    | some ci =>
      rw [hf] at hu
      rw [hExt.find hf]; exact hu
  · exact nomatch hu

private theorem isUnitLikeTy_weaken {env env' : Env .anon} (hExt : EnvExt env env')
    {e : Expr .anon} (h : isUnitLikeTy env e = true) : isUnitLikeTy env' e = true := by
  have := hExt.isUnitLikeTy_mono (e := e)
  exact this h

mutual

theorem khmRed_weaken {env env' : Env .anon} (hExt : EnvExt env env') :
    ∀ {d : Nat} {e e' : Expr .anon}, KhmRed env d e e' → KhmRed env' d e e'
  | _, _, _, .refl => .refl
  | _, _, _, .trans h1 h2 => .trans (khmRed_weaken hExt h1) (khmRed_weaken hExt h2)
  | _, _, _, .appFn h => .appFn (khmRed_weaken hExt h)
  | _, _, _, .projArg h => .projArg (khmRed_weaken hExt h)
  | _, _, _, .betaGate h => .betaGate h
  | _, _, _, .beta h1 h2 => .beta (khmInfer_weaken hExt h1) (khmDefEq_weaken hExt h2)
  | _, _, _, .delta h => .delta (unfoldDefinition_weaken hExt h)
  | _, _, _, .natLit h => .natLit (hExt.natLitSupported_mono h)
  | _, _, _, .strLit h => .strLit (hExt.strLitSupported_mono h)
  | _, _, _, .natSucc h1 h2 h3 => .natSucc (hExt.natLitSupported_mono h1) (khmRed_weaken hExt h2) h3
  | _, _, _, .natPred h1 h2 h3 => .natPred (hExt.natOpStored_mono h1) (khmRed_weaken hExt h2) h3
  | _, _, _, .natOp h1 h2 h3 h4 h5 h6 h7 =>
    .natOp h1 (hExt.natOpStored_mono h2) (khmRed_weaken hExt h3) h4 (khmRed_weaken hExt h5) h6 h7
  | _, _, _, .natAddSucc h1 h2 =>
    .natAddSucc (hExt.natLitSupported_mono h1) (hExt.opt_mono (p := natAddTyOk) h2 rfl)
  | _, _, _, .natAddZero h1 h2 h3 h4 =>
    .natAddZero (hExt.natLitSupported_mono h1) (hExt.opt_mono (p := natAddTyOk) h2 rfl) (khmRed_weaken hExt h3) h4
  | _, _, _, .proj h1 h2 h3 h4 h5 h6 h7 h8 =>
    .proj (hExt.findProj? h1) h2 h3 h4 h5 h6 (hExt.find h7) (khmCerts_weaken hExt h8)
  | _, _, _, .iota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
    .iota h1 (hExt.find h2) h3 h4 (khmRed_weaken hExt h5) h6 (hExt.find h7) h8 h9 h10 h11
      (fun hc => khmDefEqList_weaken hExt (h12 hc)) (khmCerts_weaken hExt h13)
      (khmCerts_weaken hExt h14) h15 (fun hne => khmDefEqList_weaken hExt (h16 hne))

theorem khmDefEq_weaken {env env' : Env .anon} (hExt : EnvExt env env') :
    ∀ {d : Nat} {a b : Expr .anon}, KhmDefEq env d a b → KhmDefEq env' d a b
  | _, _, _, .refl => .refl
  | _, _, _, .symm h => .symm (khmDefEq_weaken hExt h)
  | _, _, _, .redL h1 h2 => .redL (khmRed_weaken hExt h1) (khmDefEq_weaken hExt h2)
  | _, _, _, .sort h => .sort h
  | _, _, _, .fvar => .fvar
  | _, _, _, .const h => .const h
  | _, _, _, .natZero => .natZero
  | _, _, _, .natSucc h => .natSucc (khmDefEq_weaken hExt h)
  | _, _, _, .natOffset h1 h2 h3 h4 h5 =>
    .natOffset (hExt.natLitSupported_mono h1)
      (fun h => hExt.opt_mono (p := natAddTyOk) (h2 h) rfl)
      h3 h4 (khmDefEq_weaken hExt h5)
  | _, _, _, .forallE h1 h2 h3 => .forallE (khmDefEq_weaken hExt h1) (khmDefEq_weaken hExt h2) h3
  | _, _, _, .lam h1 h2 h3 => .lam (khmDefEq_weaken hExt h1) (khmDefEq_weaken hExt h2) h3
  | _, _, _, .app h1 h2 => .app (khmDefEq_weaken hExt h1) (khmDefEq_weaken hExt h2)
  | _, _, _, .proj h => .proj (khmDefEq_weaken hExt h)
  | _, _, _, .eta h1 h2 h3 h4 h5 =>
    .eta (khmInfer_weaken hExt h1) (khmRed_weaken hExt h2)
      (khmDefEq_weaken hExt h3) (khmDefEq_weaken hExt h4) h5
  | _, _, _, .proofFast h1 h2 =>
    .proofFast (hExt.isProofFast_mono h1) (hExt.isProofFast_mono h2)
  | _, _, _, .proofIrrel h1 h2 h3 h4 h5 h6 h7 h8 =>
    .proofIrrel (khmInfer_weaken hExt h1) (khmInfer_weaken hExt h2) (khmRed_weaken hExt h3) h4
      (khmInfer_weaken hExt h5) (khmInfer_weaken hExt h6) (khmRed_weaken hExt h7) h8
  | _, _, _, .unitLike h1 h2 h3 h4 h5 h6 =>
    .unitLike (khmInfer_weaken hExt h1) (khmRed_weaken hExt h2) (isUnitLikeTy_weaken hExt h3)
      (khmInfer_weaken hExt h4) (khmRed_weaken hExt h5) (isUnitLikeTy_weaken hExt h6)
  | _, _, _, .structEta h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 =>
    .structEta (khmInfer_weaken hExt h1) (khmRed_weaken hExt h2) h3 (hExt.find h4) h5 h6
      (hExt.find h7) h8 h9 h10 h11 h12 h13 h14
      (by
        unfold Ix.Kernel.towerSlotsAll at h15 ⊢
        rw [List.all_eq_true] at h15 ⊢
        intro j hj; have h := h15 j hj
        cases hf : env.findProj? _ j with
        | none => rw [hf] at h; exact Bool.noConfusion h
        | some e => rw [hExt.findProj? hf]; rfl)
      h16 (khmCerts_weaken hExt h17) (khmDefEqList_weaken hExt h18) (khmDefEqList_weaken hExt h19)
  | _, _, _, .structUnit h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    .structUnit (khmInfer_weaken hExt h1) (khmRed_weaken hExt h2) h3 (hExt.find h4) h5 h6 h7 h8
      (khmInfer_weaken hExt h9) (khmRed_weaken hExt h10) (khmDefEq_weaken hExt h11)
      (khmCerts_weaken hExt h12)

theorem khmInfer_weaken {env env' : Env .anon} (hExt : EnvExt env env') :
    ∀ {g : Grade} {d : Nat} {e t : Expr .anon}, KhmInfer env g d e t → KhmInfer env' g d e t
  | _, _, _, _, .sort => .sort
  | _, _, _, _, .fvar h => .fvar h
  | _, _, _, _, .const h1 h2 h3 => .const (hExt.find h1) h2 h3
  | _, _, _, _, .natLit h => .natLit (hExt.natLitSupported_mono h)
  | _, _, _, _, .strLit h => .strLit (hExt.strLitSupported_mono h)
  | _, _, _, _, .forallE h1 h2 h3 h4 h5 =>
    .forallE (khmInfer_weaken hExt h1) (khmRed_weaken hExt h2)
      (khmInfer_weaken hExt h3) (khmRed_weaken hExt h4) h5
  | _, _, _, _, .lam h1 h2 h3 h4 h5 h6 h7 =>
    .lam (fun hg => khmInfer_weaken hExt (h1 hg)) (fun hg => khmRed_weaken hExt (h2 hg))
      (khmInfer_weaken hExt h3) h4 (fun hn => khmInfer_weaken hExt (h5 hn))
      (fun hn => khmRed_weaken hExt (h6 hn)) h7
  | _, _, _, _, .lamPW h1 h2 h3 h4 h5 =>
    .lamPW (fun hg => khmInfer_weaken hExt (h1 hg)) (fun hg => khmRed_weaken hExt (h2 hg))
      (khmInfer_weaken hExt h3) h4 (hExt.typeSortPW_mono h5)
  | _, _, _, _, .app h1 h2 h3 h4 =>
    .app (khmInfer_weaken hExt h1) (khmRed_weaken hExt h2)
      (khmInfer_weaken hExt h3) (khmDefEq_weaken hExt h4)
  | _, _, _, _, .appSkip h1 h2 h3 =>
    .appSkip (khmInfer_weaken hExt h1) (khmRed_weaken hExt h2) h3
  | _, _, _, _, .proj h1 h2 h3 h4 h5 h6 h7 =>
    .proj (khmInfer_weaken hExt h1) (khmRed_weaken hExt h2) h3 (hExt.findProj? h4) h5 h6 h7

theorem khmCerts_weaken {env env' : Env .anon} (hExt : EnvExt env env') :
    ∀ {d : Nat} {lic : Bool} {T : Expr .anon} {args : List (Expr .anon)},
      KhmCerts env d lic T args → KhmCerts env' d lic T args
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .skip h1 h2 h3 => .skip h1 h2 (khmCerts_weaken hExt h3)
  | _, _, _, _, .cert h1 h2 h3 =>
    .cert (khmInfer_weaken hExt h1) (khmDefEq_weaken hExt h2) (khmCerts_weaken hExt h3)

theorem khmDefEqList_weaken {env env' : Env .anon} (hExt : EnvExt env env') :
    ∀ {d : Nat} {as bs : List (Expr .anon)}, KhmDefEqList env d as bs → KhmDefEqList env' d as bs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h1 h2 => .cons (khmDefEq_weaken hExt h1) (khmDefEqList_weaken hExt h2)

end

end Ix.ConIx.Verify
