import Ix.Aggr.Verification
import Ix.Address.Pure
import Mathlib.Data.Finset.Insert

/-! # Conditional Root Meaning & Backend Non-Mixing (`Ix.Cert.Aggr.ClaimMeaning`)

Circuit-agnostic semantic contract for aggregated claims across all 11 validator modes of
`Aggr.ValidatorMode` (`{3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17}`) and a constructive
single-backend non-mixing theorem for the 80-byte `allowed` identity blob of
`MultiStark::ix_aggr`:

1. **Abstract Leaf Semantics (`ClaimSemantics`) & Unified `AggrClaimMeaning`:**
   - Parameterized by an abstract environment-extension record (`Model`, `Consistent`, `EnvExt`,
     `AxiomAdmitted`, `Contains`, `BindingValid`, `LiteralClassOf`, `EvalHolds`, `LinkHolds`),
     so the same definitions instantiate both compiled-leaf and handwritten-leaf fidelity bridges
     without importing kernel proof internals or `IxCCAiur`.
   - `AggrClaimMeaning` assigns a single predicate to `(mode, Ax, S, A, EvalA, Linked)`:
     - `.validated b` (`3`) and `.evalDischarged b` (`14`, Mode 2 `@Eq` fully discharged):
       `EvalA = ∅`, `Linked = ∅`, and `BaseExtension sem b Ax S A`
       (`∀ X₀, Model b X₀ → AxiomsAdmitted b X₀ Ax → EnvContains b X₀ A →
        ∃ X, EnvExt X₀ X ∧ Model b X ∧ Consistent X ∧ EnvContains b X S`).
       Consistent even when `S ∩ A ≠ ∅`.
       Note: validator `3` leaves validate only the roles they use (or disable native primitives)
       rather than checking all 108 roles of `b`, matching `Aggr.ValidatorMode.bindingCond` and
       `MultiStark::ix_aggr`; accordingly, `.validated b` delivers `BaseExtension` unconditionally
       without asserting full 108-role `BindingValid b`.
     - `.assumedBinding b` (`4`) and `.bindingEvalDischarged b` (`15`):
       `EvalA = ∅`, `Linked = ∅`, and `sem.BindingValid b → BaseExtension sem b Ax S A`.
     - `.literalClass k` (`5`, Shape 15 `aggr_cross_binding`):
       `A = ∅`, `EvalA = ∅`, `Linked = ∅`, and existence of a finite cover
       `cover : List (δ × (α → Prop))` of `S` such that every `(bᵢ, Sᵢ) ∈ cover` satisfies
       `sem.LiteralClassOf bᵢ k` and `BaseExtension sem bᵢ Ax Sᵢ ∅` (without requiring a single
       shared binding `b` across all leaves).
     - `.evalAssumed b` (`10`) and `.evalMode2Partial b` (`16`):
       `Linked = ∅` and `CondExtension sem b Ax S A EvalA ∅`.
     - `.bindingEvalAssumed b` (`11`) and `.bindingEvalMode2Partial b` (`17`):
       `Linked = ∅` and `sem.BindingValid b → CondExtension sem b Ax S A EvalA ∅`.
     - `.linked b` (`12`): `CondExtension sem b Ax S A EvalA Linked`.
     - `.bindingLinked b` (`13`): `sem.BindingValid b → CondExtension sem b Ax S A EvalA Linked`.
   - Proves unidirectional pair composition (`aggrClaimMeaning_pair_compose`,
     `aggrClaimMeaning_pair_structural_compose`, `aggrClaimMeaning_pair_compose_of_subsets`)
     with overlapping subjects `SL ∩ SR ≠ ∅` allowed and no `WellFounded` dependency assumption;
     binding discharge (`aggrClaimMeaning_discharge_binding`, `4 → 3`);
     cross-binding join (`aggrClaimMeaning_crossBinding`, `{3, 5} → 5`);
     Shape 18 Mode 2 and Mode 3a eval discharge (`aggrClaimMeaning_discharge_eval_step`,
     `aggrClaimMeaning_discharge_eval_all`, `aggrClaimMeaning_discharge_eval_via_link`);
     unconditional corollaries (`aggrClaimMeaning_unconditional_check`,
     `aggrClaimMeaning_unconditional_evalDischarged`, `aggrClaimMeaning_unconditional_literalClass`);
     axiom monotonicity (`aggrClaimMeaning_axioms_mono`); and overlap/cyclic-pair controls.

2. **80-Byte `allowed` Blob Injectivity & Single-Backend Non-Mixing:**
   - Reuses `_root_.Aggr.allowedOfDigests` verbatim (`ixvmVkDigest (32B) ‖ verifyIdx (8B LE) ‖
     selfVkDigest (32B) ‖ aggrIdx (8B LE)`), proves exact length `80`, byte-slice extraction,
     round-trip with `decodeAllowed`, and injectivity (`encodeAllowed_injective`,
     `allowedOfDigests_injective`).
   - Defines an explicit, total, computable collision extractor `findAllowedCollision` over
     `AllowedAggrTree` and proves `aggr_no_mixed_backends_of_allowed`: either every `kind = 1`
     node uses the exact blob `encodeAllowed rootAllowed` and every `kind = 0` leaf is pinned to
     `rootAllowed.ixvmVkDigest`, or `findAllowedCollision` returns a concrete two-distinct-preimage
     `Blake3.Pure.hash` collision `(b₁, b₂)` with `b₁ = encodeAllowed rootAllowed` and `b₂`
     occurring as an actual node `allowedBlob` in the tree.

3. **Non-Vacuity Witnesses:**
   - Concrete `ClaimSemantics` instantiation over `Finset Nat` exercising overlapping pair
     composition, binding discharge, cross-binding cover separation (where no single binding
     covers the union), cyclic pair retention of `S ∩ A ≠ ∅`, and a concrete valid 2-level
     `AllowedAggrTree` witness.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

set_option autoImplicit false

universe u

namespace Ix.Cert.Aggr

open _root_.Aggr

/-! ## 1. Abstract Leaf Semantics & Unified `AggrClaimMeaning` -/

/-- Abstract environment-extension semantics for aggregated claims.

Type parameters mirror `Aggr.AggrSemantics`:
- `Env`: kernel environment (or environment-plus-metadata) carrier,
- `α`: subject / typing-assumption identifier (e.g. `Address`),
- `β`: user axiom identifier (e.g. `Address`),
- `γ`: deferred Tier 2 eval assumption (e.g. `Ix.DynamicLink.EvalAssumption`),
- `δ`: role-binding or literal-class digest (e.g. `Address`),
- `ι`: committed Mode 3a linked-circuit entry (e.g. `Ix.DynamicLink.LinkedCircuitEntry`). -/
structure ClaimSemantics (Env : Type u) (α β γ δ ι : Type) where
  /-- `Model b X` holds when `X` admits a valid model under role binding `b`. -/
  Model : δ → Env → Prop
  /-- `Consistent X` holds when `X` is logically consistent (no proof of `False`). -/
  Consistent : Env → Prop
  /-- `EnvExt X Y` holds when environment `Y` extends `X`. -/
  EnvExt : Env → Env → Prop
  /-- `AxiomAdmitted b X a` holds when user axiom `a` is admitted in `X` under binding `b`. -/
  AxiomAdmitted : δ → Env → β → Prop
  /-- `Contains b X x` holds when subject or assumption `x` is stored in `X` under binding `b`. -/
  Contains : δ → Env → α → Prop
  /-- `BindingValid b` holds when the full 108-role binding `b` is validated against the spec. -/
  BindingValid : δ → Prop
  /-- `LiteralClassOf b k` holds when role binding `b`'s 13-role literal class equals `k`. -/
  LiteralClassOf : δ → δ → Prop
  /-- `EvalHolds b X e` holds when eval assumption `e` is semantically valid in `X` under `b`. -/
  EvalHolds : δ → Env → γ → Prop
  /-- `LinkHolds b X l` holds when linked circuit entry `l` is semantically valid in `X` under `b`. -/
  LinkHolds : δ → Env → ι → Prop
  /-- Every binding admits a base model environment (used to specialize `Ax = ∅ ∧ A = ∅`). -/
  hasBaseEnv : ∀ b, ∃ X₀, Model b X₀
  /-- Environment extension is reflexive. -/
  envExt_refl : ∀ X, EnvExt X X
  /-- Environment extension is transitive. -/
  envExt_trans : ∀ {X Y Z}, EnvExt X Y → EnvExt Y Z → EnvExt X Z
  /-- Admitted user axioms persist along environment extension. -/
  axiomAdmitted_mono_ext : ∀ {b X Y a}, EnvExt X Y → AxiomAdmitted b X a → AxiomAdmitted b Y a
  /-- Contained subjects/assumptions persist along environment extension. -/
  contains_mono_ext : ∀ {b X Y x}, EnvExt X Y → Contains b X x → Contains b Y x
  /-- Valid eval assumptions persist along environment extension. -/
  evalHolds_mono_ext : ∀ {b X Y e}, EnvExt X Y → EvalHolds b X e → EvalHolds b Y e
  /-- Valid linked circuit entries persist along environment extension. -/
  linkHolds_mono_ext : ∀ {b X Y l}, EnvExt X Y → LinkHolds b X l → LinkHolds b Y l

/-- Pointwise admission of a user axiom set `Ax` in environment `X` under binding `b`. -/
def ClaimSemantics.AxiomsAdmitted {Env : Type u} {α β γ δ ι : Type}
    (sem : ClaimSemantics Env α β γ δ ι) (b : δ) (X : Env) (Ax : β → Prop) : Prop :=
  ∀ a, Ax a → sem.AxiomAdmitted b X a

/-- Pointwise containment of a constant set `S` in environment `X` under binding `b`. -/
def ClaimSemantics.EnvContains {Env : Type u} {α β γ δ ι : Type}
    (sem : ClaimSemantics Env α β γ δ ι) (b : δ) (X : Env) (S : α → Prop) : Prop :=
  ∀ x, S x → sem.Contains b X x

/-- Specialization of `ClaimSemantics` to Ix's concrete claim identifier types. -/
abbrev IxClaimSemantics (Env : Type u) :=
  ClaimSemantics Env Address Address Ix.DynamicLink.EvalAssumption
    Address Ix.DynamicLink.LinkedCircuitEntry

/-- Core unconditional-of-evals conditional-extension judgment under a single binding `b`. -/
def BaseExtension {Env : Type u} {α β γ δ ι : Type}
    (sem : ClaimSemantics Env α β γ δ ι)
    (b : δ) (Ax : β → Prop) (S A : α → Prop) : Prop :=
  ∀ X₀ : Env,
    sem.Model b X₀ →
    sem.AxiomsAdmitted b X₀ Ax →
    sem.EnvContains b X₀ A →
    ∃ X : Env,
      sem.EnvExt X₀ X ∧
      sem.Model b X ∧
      sem.Consistent X ∧
      sem.EnvContains b X S

/-- Conditional-extension judgment under a single binding `b`, additionally conditioned on
open Tier 2 eval assumptions `EvalA` and committed Mode 3a linked-circuit entries `Linked`. -/
def CondExtension {Env : Type u} {α β γ δ ι : Type}
    (sem : ClaimSemantics Env α β γ δ ι)
    (b : δ) (Ax : β → Prop) (S A : α → Prop)
    (EvalA : γ → Prop) (Linked : ι → Prop) : Prop :=
  ∀ X₀ : Env,
    sem.Model b X₀ →
    sem.AxiomsAdmitted b X₀ Ax →
    sem.EnvContains b X₀ A →
    (∀ e, EvalA e → sem.EvalHolds b X₀ e) →
    (∀ l, Linked l → sem.LinkHolds b X₀ l) →
    ∃ X : Env,
      sem.EnvExt X₀ X ∧
      sem.Model b X ∧
      sem.Consistent X ∧
      sem.EnvContains b X S

/-- Exact literal-class matching predicate of `Aggregation::aggr_context_class` (Shape 15):
validator `3` (`validated b`) resolves `b` via `LiteralClassOf b k`, validator `5`
(`literalClass k'`) requires `k' = k`, and all other validator modes are rejected. -/
def MatchesLiteralClass {δ : Type} (LiteralClassOf : δ → δ → Prop) (k : δ) :
    ValidatorMode δ → Prop
  | .validated b => LiteralClassOf b k
  | .literalClass k' => k' = k
  | _ => False

/-- Unified semantic meaning of an aggregated claim across all 11 validator modes of
`Aggr.ValidatorMode` (`3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17`).

Wire-level emptiness invariants (`EvalA = ∅` on `3, 4, 5, 14, 15`, `Linked = ∅` on all modes
except `12, 13`, and `A = ∅` on `5`) are included directly so callers recover them from the
meaning predicate without re-parsing the claim. -/
def AggrClaimMeaning {Env : Type u} {α β γ δ ι : Type}
    (sem : ClaimSemantics Env α β γ δ ι)
    (mode : ValidatorMode δ)
    (Ax : β → Prop) (S A : α → Prop)
    (EvalA : γ → Prop) (Linked : ι → Prop) : Prop :=
  match mode with
  | .validated b =>
      (∀ e, ¬ EvalA e) ∧ (∀ l, ¬ Linked l) ∧ BaseExtension sem b Ax S A
  | .assumedBinding b =>
      (∀ e, ¬ EvalA e) ∧ (∀ l, ¬ Linked l) ∧ (sem.BindingValid b → BaseExtension sem b Ax S A)
  | .literalClass k =>
      (∀ x, ¬ A x) ∧ (∀ e, ¬ EvalA e) ∧ (∀ l, ¬ Linked l) ∧
      ∃ cover : List (δ × (α → Prop)),
        (∀ x, S x ↔ ∃ entry ∈ cover, entry.2 x) ∧
        ∀ entry ∈ cover,
          sem.LiteralClassOf entry.1 k ∧
          BaseExtension sem entry.1 Ax entry.2 (fun _ => False)
  | .evalAssumed b =>
      (∀ l, ¬ Linked l) ∧ CondExtension sem b Ax S A EvalA (fun _ => False)
  | .bindingEvalAssumed b =>
      (∀ l, ¬ Linked l) ∧ (sem.BindingValid b → CondExtension sem b Ax S A EvalA (fun _ => False))
  | .linked b =>
      CondExtension sem b Ax S A EvalA Linked
  | .bindingLinked b =>
      sem.BindingValid b → CondExtension sem b Ax S A EvalA Linked
  | .evalDischarged b =>
      (∀ e, ¬ EvalA e) ∧ (∀ l, ¬ Linked l) ∧ BaseExtension sem b Ax S A
  | .bindingEvalDischarged b =>
      (∀ e, ¬ EvalA e) ∧ (∀ l, ¬ Linked l) ∧ (sem.BindingValid b → BaseExtension sem b Ax S A)
  | .evalMode2Partial b =>
      (∀ l, ¬ Linked l) ∧ CondExtension sem b Ax S A EvalA (fun _ => False)
  | .bindingEvalMode2Partial b =>
      (∀ l, ¬ Linked l) ∧ (sem.BindingValid b → CondExtension sem b Ax S A EvalA (fun _ => False))

/-! ### Helper Combinators for `BaseExtension` and `CondExtension` -/

theorem BaseExtension.mono_ax {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {b : δ} {Ax₁ Ax₂ : β → Prop} {S A : α → Prop}
    (hSub : ∀ a, Ax₁ a → Ax₂ a)
    (h : BaseExtension sem b Ax₁ S A) :
    BaseExtension sem b Ax₂ S A :=
  fun X₀ hM hAx hA => h X₀ hM (fun a ha => hAx a (hSub a ha)) hA

theorem CondExtension.mono_ax {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {b : δ} {Ax₁ Ax₂ : β → Prop} {S A : α → Prop}
    {EvalA : γ → Prop} {Linked : ι → Prop}
    (hSub : ∀ a, Ax₁ a → Ax₂ a)
    (h : CondExtension sem b Ax₁ S A EvalA Linked) :
    CondExtension sem b Ax₂ S A EvalA Linked :=
  fun X₀ hM hAx hA hE hL => h X₀ hM (fun a ha => hAx a (hSub a ha)) hA hE hL

theorem BaseExtension.of_cond_empty {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {b : δ} {Ax : β → Prop} {S A : α → Prop}
    (h : CondExtension sem b Ax S A (fun _ => False) (fun _ => False)) :
    BaseExtension sem b Ax S A :=
  fun X₀ hM hAx hA => h X₀ hM hAx hA (fun _ he => he.elim) (fun _ hl => hl.elim)

theorem baseExtension_iff_condExtension_empty {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {b : δ} {Ax : β → Prop} {S A : α → Prop} :
    BaseExtension sem b Ax S A ↔
      CondExtension sem b Ax S A (fun _ => False) (fun _ => False) :=
  ⟨fun h X₀ hM hAx hA _ _ => h X₀ hM hAx hA, BaseExtension.of_cond_empty⟩

theorem BaseExtension.pair_compose {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {b : δ} {SL AL SR AR Sout Aout : α → Prop} {AxL AxR AxOut : β → Prop}
    (hSubj : ∀ x, Sout x → SL x ∨ SR x)
    (hAL : ∀ x, AL x → Aout x)
    (hAR : ∀ x, AR x → Aout x ∨ SL x)
    (hAxL : ∀ a, AxL a → AxOut a)
    (hAxR : ∀ a, AxR a → AxOut a)
    (hL : BaseExtension sem b AxL SL AL)
    (hR : BaseExtension sem b AxR SR AR) :
    BaseExtension sem b AxOut Sout Aout := by
  intro X₀ hM₀ hAxOut hAout
  obtain ⟨X₁, hExt01, hM₁, _, hSL⟩ :=
    hL X₀ hM₀ (fun a ha => hAxOut a (hAxL a ha)) (fun x hx => hAout x (hAL x hx))
  have hAxR1 : sem.AxiomsAdmitted b X₁ AxR :=
    fun a ha => sem.axiomAdmitted_mono_ext hExt01 (hAxOut a (hAxR a ha))
  have hAR1 : sem.EnvContains b X₁ AR := by
    intro x hx
    rcases hAR x hx with hOut | hLeft
    · exact sem.contains_mono_ext hExt01 (hAout x hOut)
    · exact hSL x hLeft
  obtain ⟨X₂, hExt12, hM₂, hCon₂, hSR⟩ := hR X₁ hM₁ hAxR1 hAR1
  refine ⟨X₂, sem.envExt_trans hExt01 hExt12, hM₂, hCon₂, fun x hx => ?_⟩
  rcases hSubj x hx with hLeft | hRight
  · exact sem.contains_mono_ext hExt12 (hSL x hLeft)
  · exact hSR x hRight

theorem CondExtension.pair_compose {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {b : δ} {SL AL SR AR Sout Aout : α → Prop} {AxL AxR AxOut : β → Prop}
    {EvalA : γ → Prop} {Linked : ι → Prop}
    (hSubj : ∀ x, Sout x → SL x ∨ SR x)
    (hAL : ∀ x, AL x → Aout x)
    (hAR : ∀ x, AR x → Aout x ∨ SL x)
    (hAxL : ∀ a, AxL a → AxOut a)
    (hAxR : ∀ a, AxR a → AxOut a)
    (hL : CondExtension sem b AxL SL AL EvalA Linked)
    (hR : CondExtension sem b AxR SR AR EvalA Linked) :
    CondExtension sem b AxOut Sout Aout EvalA Linked := by
  intro X₀ hM₀ hAxOut hAout hEval₀ hLink₀
  obtain ⟨X₁, hExt01, hM₁, _, hSL⟩ :=
    hL X₀ hM₀ (fun a ha => hAxOut a (hAxL a ha)) (fun x hx => hAout x (hAL x hx)) hEval₀ hLink₀
  have hAxR1 : sem.AxiomsAdmitted b X₁ AxR :=
    fun a ha => sem.axiomAdmitted_mono_ext hExt01 (hAxOut a (hAxR a ha))
  have hAR1 : sem.EnvContains b X₁ AR := by
    intro x hx
    rcases hAR x hx with hOut | hLeft
    · exact sem.contains_mono_ext hExt01 (hAout x hOut)
    · exact hSL x hLeft
  obtain ⟨X₂, hExt12, hM₂, hCon₂, hSR⟩ :=
    hR X₁ hM₁ hAxR1 hAR1
      (fun e he => sem.evalHolds_mono_ext hExt01 (hEval₀ e he))
      (fun l hl => sem.linkHolds_mono_ext hExt01 (hLink₀ l hl))
  refine ⟨X₂, sem.envExt_trans hExt01 hExt12, hM₂, hCon₂, fun x hx => ?_⟩
  rcases hSubj x hx with hLeft | hRight
  · exact sem.contains_mono_ext hExt12 (hSL x hLeft)
  · exact hSR x hRight

/-! ### Core Composition, Discharge, and Monotonicity Theorems -/

/-- **Axiom Monotonicity:** widening the admitted user axiom set preserves `AggrClaimMeaning`
across all 11 validator modes. -/
theorem aggrClaimMeaning_axioms_mono {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {mode : ValidatorMode δ}
    {Ax₁ Ax₂ : β → Prop} {S A : α → Prop}
    {EvalA : γ → Prop} {Linked : ι → Prop}
    (hSub : ∀ a, Ax₁ a → Ax₂ a)
    (hM : AggrClaimMeaning sem mode Ax₁ S A EvalA Linked) :
    AggrClaimMeaning sem mode Ax₂ S A EvalA Linked := by
  cases mode with
  | validated b =>
      exact ⟨hM.1, hM.2.1, hM.2.2.mono_ax hSub⟩
  | assumedBinding b =>
      exact ⟨hM.1, hM.2.1, fun hb => (hM.2.2 hb).mono_ax hSub⟩
  | literalClass k =>
      obtain ⟨hA, hE, hL, cover, hCov, hEntries⟩ := hM
      exact ⟨hA, hE, hL, cover, hCov, fun entry he =>
        ⟨(hEntries entry he).1, (hEntries entry he).2.mono_ax hSub⟩⟩
  | evalAssumed b =>
      exact ⟨hM.1, hM.2.mono_ax hSub⟩
  | bindingEvalAssumed b =>
      exact ⟨hM.1, fun hb => (hM.2 hb).mono_ax hSub⟩
  | linked b =>
      exact hM.mono_ax hSub
  | bindingLinked b =>
      exact fun hb => (hM hb).mono_ax hSub
  | evalDischarged b =>
      exact ⟨hM.1, hM.2.1, hM.2.2.mono_ax hSub⟩
  | bindingEvalDischarged b =>
      exact ⟨hM.1, hM.2.1, fun hb => (hM.2.2 hb).mono_ax hSub⟩
  | evalMode2Partial b =>
      exact ⟨hM.1, hM.2.mono_ax hSub⟩
  | bindingEvalMode2Partial b =>
      exact ⟨hM.1, fun hb => (hM.2 hb).mono_ax hSub⟩

/-- **Unidirectional Pair Composition (Subset Form):** composes two `AggrClaimMeaning` proofs
across `Sout = SL ∪ SR`, `AL ⊆ Aout`, `AR ⊆ Aout ∪ SL`, `Aout ⊆ AL ∪ AR`, `AxL ⊆ AxOut`,
and `AxR ⊆ AxOut`. Overlapping subjects `SL ∩ SR ≠ ∅` and `S ∩ A ≠ ∅` are both permitted. -/
theorem aggrClaimMeaning_pair_compose_of_subsets {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {mode : ValidatorMode δ}
    {SL AL SR AR Sout Aout : α → Prop} {AxL AxR AxOut : β → Prop}
    {EvalA : γ → Prop} {Linked : ι → Prop}
    (hSubj : ∀ x, Sout x ↔ SL x ∨ SR x)
    (hAL : ∀ x, AL x → Aout x)
    (hAR : ∀ x, AR x → Aout x ∨ SL x)
    (hAoutSub : ∀ x, Aout x → AL x ∨ AR x)
    (hAxL : ∀ a, AxL a → AxOut a)
    (hAxR : ∀ a, AxR a → AxOut a)
    (hL : AggrClaimMeaning sem mode AxL SL AL EvalA Linked)
    (hR : AggrClaimMeaning sem mode AxR SR AR EvalA Linked) :
    AggrClaimMeaning sem mode AxOut Sout Aout EvalA Linked := by
  have hSubjFwd : ∀ x, Sout x → SL x ∨ SR x := fun x hx => (hSubj x).mp hx
  cases mode with
  | validated b =>
      exact ⟨hL.1, hL.2.1, hL.2.2.pair_compose hSubjFwd hAL hAR hAxL hAxR hR.2.2⟩
  | assumedBinding b =>
      exact ⟨hL.1, hL.2.1, fun hb => (hL.2.2 hb).pair_compose hSubjFwd hAL hAR hAxL hAxR (hR.2.2 hb)⟩
  | literalClass k =>
      obtain ⟨hALe, hE, hLk, coverL, hCovL, hEntL⟩ := hL
      obtain ⟨hARe, _, _, coverR, hCovR, hEntR⟩ := hR
      refine ⟨fun x hx => (hAoutSub x hx).elim (hALe x) (hARe x), hE, hLk, coverL ++ coverR, ?_, ?_⟩
      · intro x
        constructor
        · intro hx
          rcases (hSubj x).mp hx with hxL | hxR
          · obtain ⟨e, he, hmem⟩ := (hCovL x).mp hxL
            exact ⟨e, List.mem_append_left coverR he, hmem⟩
          · obtain ⟨e, he, hmem⟩ := (hCovR x).mp hxR
            exact ⟨e, List.mem_append_right coverL he, hmem⟩
        · rintro ⟨e, he, hmem⟩
          rcases List.mem_append.mp he with heL | heR
          · exact (hSubj x).mpr (.inl ((hCovL x).mpr ⟨e, heL, hmem⟩))
          · exact (hSubj x).mpr (.inr ((hCovR x).mpr ⟨e, heR, hmem⟩))
      · intro e he
        rcases List.mem_append.mp he with heL | heR
        · exact ⟨(hEntL e heL).1, (hEntL e heL).2.mono_ax hAxL⟩
        · exact ⟨(hEntR e heR).1, (hEntR e heR).2.mono_ax hAxR⟩
  | evalAssumed b =>
      exact ⟨hL.1, hL.2.pair_compose hSubjFwd hAL hAR hAxL hAxR hR.2⟩
  | bindingEvalAssumed b =>
      exact ⟨hL.1, fun hb => (hL.2 hb).pair_compose hSubjFwd hAL hAR hAxL hAxR (hR.2 hb)⟩
  | linked b =>
      exact hL.pair_compose hSubjFwd hAL hAR hAxL hAxR hR
  | bindingLinked b =>
      exact fun hb => (hL hb).pair_compose hSubjFwd hAL hAR hAxL hAxR (hR hb)
  | evalDischarged b =>
      exact ⟨hL.1, hL.2.1, hL.2.2.pair_compose hSubjFwd hAL hAR hAxL hAxR hR.2.2⟩
  | bindingEvalDischarged b =>
      exact ⟨hL.1, hL.2.1, fun hb => (hL.2.2 hb).pair_compose hSubjFwd hAL hAR hAxL hAxR (hR.2.2 hb)⟩
  | evalMode2Partial b =>
      exact ⟨hL.1, hL.2.pair_compose hSubjFwd hAL hAR hAxL hAxR hR.2⟩
  | bindingEvalMode2Partial b =>
      exact ⟨hL.1, fun hb => (hL.2 hb).pair_compose hSubjFwd hAL hAR hAxL hAxR (hR.2 hb)⟩

/-- **Unidirectional Pair Composition (`Aggr.JoinRel` + `Aggr.AxiomMergeRel`):** covers both flat
`aggr_pair` (Shapes `2–5`) and structural `aggr_pair_structural` (Shapes `6–9`), permitting
overlapping subjects `SL ∩ SR ≠ ∅` and requiring no `WellFounded` dependency relation. -/
theorem aggrClaimMeaning_pair_compose {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {mode : ValidatorMode δ}
    {SL AL SR AR Sout Aout : α → Prop} {AxL AxR AxOut : β → Prop}
    {EvalA : γ → Prop} {Linked : ι → Prop}
    (hJoin : JoinRel SL AL SR AR Sout Aout)
    (hAx : AxiomMergeRel AxL AxR AxOut)
    (hL : AggrClaimMeaning sem mode AxL SL AL EvalA Linked)
    (hR : AggrClaimMeaning sem mode AxR SR AR EvalA Linked) :
    AggrClaimMeaning sem mode AxOut Sout Aout EvalA Linked :=
  aggrClaimMeaning_pair_compose_of_subsets
    hJoin.subjects_iff
    hJoin.left_preserved
    (fun x hx => (Classical.em (Aout x)).elim Or.inl (fun hn => Or.inr (hJoin.discharge_right x hx hn)))
    hJoin.assumptions_sub
    (fun _ ha => hAx.left_sub ha)
    (fun _ ha => hAx.right_sub ha)
    hL hR

/-- Specialization of `aggrClaimMeaning_pair_compose` to `Aggr.StructuralJoinRel` (Shapes `6–9`). -/
theorem aggrClaimMeaning_pair_structural_compose {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {mode : ValidatorMode δ}
    {SL AL SR AR Sout Aout : α → Prop} {AxL AxR AxOut : β → Prop}
    {EvalA : γ → Prop} {Linked : ι → Prop}
    (hJoin : StructuralJoinRel SL AL SR AR Sout Aout)
    (hAx : AxiomMergeRel AxL AxR AxOut)
    (hL : AggrClaimMeaning sem mode AxL SL AL EvalA Linked)
    (hR : AggrClaimMeaning sem mode AxR SR AR EvalA Linked) :
    AggrClaimMeaning sem mode AxOut Sout Aout EvalA Linked :=
  aggrClaimMeaning_pair_compose hJoin.toJoinRel hAx hL hR

/-- **Binding Discharge (`aggr_discharge_binding`, Shapes `13–14`, validator `4 → 3`):**
discharges an assumed role binding using `sem.BindingValid b`. -/
theorem aggrClaimMeaning_discharge_binding {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {b : δ} {Ax : β → Prop} {S A : α → Prop}
    {EvalA : γ → Prop} {Linked : ι → Prop}
    (hM : AggrClaimMeaning sem (.assumedBinding b) Ax S A EvalA Linked)
    (hBind : sem.BindingValid b) :
    AggrClaimMeaning sem (.validated b) Ax S A EvalA Linked :=
  ⟨hM.1, hM.2.1, hM.2.2 hBind⟩

private theorem literalClass_cover_of_matching {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {mode : ValidatorMode δ} {k : δ} {Ax : β → Prop} {S A : α → Prop}
    {EvalA : γ → Prop} {Linked : ι → Prop}
    (hCls : MatchesLiteralClass sem.LiteralClassOf k mode)
    (hA : ∀ x, ¬ A x)
    (hM : AggrClaimMeaning sem mode Ax S A EvalA Linked) :
    ∃ cover : List (δ × (α → Prop)),
      (∀ x, S x ↔ ∃ entry ∈ cover, entry.2 x) ∧
      ∀ entry ∈ cover,
        sem.LiteralClassOf entry.1 k ∧
        BaseExtension sem entry.1 Ax entry.2 (fun _ => False) := by
  cases mode with
  | validated b =>
      refine ⟨[(b, S)], ?_, ?_⟩
      · intro x
        simp only [List.mem_singleton, exists_eq_left]
      · intro entry he
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨hCls, fun X₀ hMod hAx _ =>
          hM.2.2 X₀ hMod hAx (fun x hx => False.elim (hA x hx))⟩
  | literalClass k' =>
      cases hCls
      exact hM.2.2.2
  | assumedBinding _ | evalAssumed _ | bindingEvalAssumed _ | linked _ | bindingLinked _
  | evalDischarged _ | bindingEvalDischarged _ | evalMode2Partial _ | bindingEvalMode2Partial _ =>
      exact False.elim hCls

/-- **Cross-Binding Join (`aggr_cross_binding`, Shape `15`, validators `{3, 5} → 5`):**
combines two assumption-free claims matching the same 13-role literal class `k` by concatenating
their finite per-binding covers and merging user axioms via `AxiomMergeRel`. -/
theorem aggrClaimMeaning_crossBinding {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {modeL modeR : ValidatorMode δ} {k : δ}
    {SL AL SR AR Sout : α → Prop} {AxL AxR AxOut : β → Prop}
    {EvalAL EvalAR : γ → Prop} {LinkedL LinkedR : ι → Prop}
    (hClsL : MatchesLiteralClass sem.LiteralClassOf k modeL)
    (hClsR : MatchesLiteralClass sem.LiteralClassOf k modeR)
    (hSubj : ∀ x, Sout x ↔ SL x ∨ SR x)
    (hAx : AxiomMergeRel AxL AxR AxOut)
    (hAL : ∀ x, ¬ AL x) (hAR : ∀ x, ¬ AR x)
    (hL : AggrClaimMeaning sem modeL AxL SL AL EvalAL LinkedL)
    (hR : AggrClaimMeaning sem modeR AxR SR AR EvalAR LinkedR) :
    AggrClaimMeaning sem (.literalClass k) AxOut Sout (fun _ => False)
      (fun _ => False) (fun _ => False) := by
  obtain ⟨coverL, hCovL, hEntL⟩ := literalClass_cover_of_matching hClsL hAL hL
  obtain ⟨coverR, hCovR, hEntR⟩ := literalClass_cover_of_matching hClsR hAR hR
  refine ⟨fun _ h => h, fun _ h => h, fun _ h => h, coverL ++ coverR, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      rcases (hSubj x).mp hx with hxL | hxR
      · obtain ⟨e, he, hmem⟩ := (hCovL x).mp hxL
        exact ⟨e, List.mem_append_left coverR he, hmem⟩
      · obtain ⟨e, he, hmem⟩ := (hCovR x).mp hxR
        exact ⟨e, List.mem_append_right coverL he, hmem⟩
    · rintro ⟨e, he, hmem⟩
      rcases List.mem_append.mp he with heL | heR
      · exact (hSubj x).mpr (.inl ((hCovL x).mpr ⟨e, heL, hmem⟩))
      · exact (hSubj x).mpr (.inr ((hCovR x).mpr ⟨e, heR, hmem⟩))
  · intro e he
    rcases List.mem_append.mp he with heL | heR
    · exact ⟨(hEntL e heL).1, (hEntL e heL).2.mono_ax (fun _ ha => hAx.left_sub ha)⟩
    · exact ⟨(hEntR e heR).1, (hEntR e heR).2.mono_ax (fun _ ha => hAx.right_sub ha)⟩

/-- **Shape 18 Mode 2 Partial Eval Discharge (`10/16 → 16`, `11/17 → 17`):**
discharges one `EvalAssumption` leaf `e₀` via an unconditional `@Eq` proof relative to `Ax₁`,
preserving `Linked = ∅` and merging axioms via `AxiomMergeRel`. -/
theorem aggrClaimMeaning_discharge_eval_step {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {mode outMode : ValidatorMode δ}
    {S A : α → Prop} {Ax₀ Ax₁ AxOut : β → Prop}
    {EvalBefore EvalAfter : γ → Prop} {Linked : ι → Prop} {e₀ : γ}
    (hTrans : mode.toMode2Partial = some outMode)
    (hRem : EvalRemoveRel EvalBefore EvalAfter e₀)
    (hAx : AxiomMergeRel Ax₀ Ax₁ AxOut)
    (hC : AggrClaimMeaning sem mode Ax₀ S A EvalBefore Linked)
    (hE : ∀ X₀, sem.Model mode.bindingOf X₀ →
      sem.AxiomsAdmitted mode.bindingOf X₀ Ax₁ → sem.EvalHolds mode.bindingOf X₀ e₀) :
    AggrClaimMeaning sem outMode AxOut S A EvalAfter (fun _ => False) := by
  have step : ∀ {b : δ},
      CondExtension sem b Ax₀ S A EvalBefore (fun _ => False) →
      (∀ X₀, sem.Model b X₀ → sem.AxiomsAdmitted b X₀ Ax₁ → sem.EvalHolds b X₀ e₀) →
      CondExtension sem b AxOut S A EvalAfter (fun _ => False) := by
    intro b hCond hEv X₀ hM₀ hAxOut hA hEvalAfter hLk
    refine hCond X₀ hM₀ (fun a ha => hAxOut a (hAx.left_sub ha)) hA ?_ hLk
    intro e he
    rcases (hRem.before_iff e).mp he with rfl | hmem
    · exact hEv X₀ hM₀ (fun a ha => hAxOut a (hAx.right_sub ha))
    · exact hEvalAfter e hmem
  cases mode <;> simp only [ValidatorMode.toMode2Partial, Option.some.injEq, reduceCtorEq] at hTrans
  · subst hTrans; exact ⟨fun _ h => h, step hC.2 hE⟩
  · subst hTrans; exact ⟨fun _ h => h, fun hb => step (hC.2 hb) hE⟩
  · subst hTrans; exact ⟨fun _ h => h, step hC.2 hE⟩
  · subst hTrans; exact ⟨fun _ h => h, fun hb => step (hC.2 hb) hE⟩

/-- **Shape 18 Mode 2 Final Eval Discharge (`10/16 → 14`, `11/17 → 15`):**
discharges the last `EvalAssumption` leaf `e₀`, transitioning to `evalDischarged` (`14`) or
`bindingEvalDischarged` (`15`) with `EvalA = ∅` and `Linked = ∅`. -/
theorem aggrClaimMeaning_discharge_eval_all {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {mode outMode : ValidatorMode δ}
    {S A : α → Prop} {Ax₀ Ax₁ AxOut : β → Prop}
    {EvalBefore : γ → Prop} {Linked : ι → Prop} {e₀ : γ}
    (hTrans : mode.dischargeAllEvals = some outMode)
    (hRem : EvalRemoveRel EvalBefore (fun _ => False) e₀)
    (hAx : AxiomMergeRel Ax₀ Ax₁ AxOut)
    (hC : AggrClaimMeaning sem mode Ax₀ S A EvalBefore Linked)
    (hE : ∀ X₀, sem.Model mode.bindingOf X₀ →
      sem.AxiomsAdmitted mode.bindingOf X₀ Ax₁ → sem.EvalHolds mode.bindingOf X₀ e₀) :
    AggrClaimMeaning sem outMode AxOut S A (fun _ => False) (fun _ => False) := by
  have finish : ∀ {b : δ},
      CondExtension sem b Ax₀ S A EvalBefore (fun _ => False) →
      (∀ X₀, sem.Model b X₀ → sem.AxiomsAdmitted b X₀ Ax₁ → sem.EvalHolds b X₀ e₀) →
      BaseExtension sem b AxOut S A := by
    intro b hCond hEv X₀ hM₀ hAxOut hA
    refine hCond X₀ hM₀ (fun a ha => hAxOut a (hAx.left_sub ha)) hA ?_ (fun _ h => h.elim)
    intro e he
    rcases (hRem.before_iff e).mp he with rfl | hmem
    · exact hEv X₀ hM₀ (fun a ha => hAxOut a (hAx.right_sub ha))
    · exact hmem.elim
  cases mode <;> simp only [ValidatorMode.dischargeAllEvals, Option.some.injEq, reduceCtorEq] at hTrans
  · subst hTrans; exact ⟨fun _ h => h, fun _ h => h, finish hC.2 hE⟩
  · subst hTrans; exact ⟨fun _ h => h, fun _ h => h, fun hb => finish (hC.2 hb) hE⟩
  · subst hTrans; exact ⟨fun _ h => h, fun _ h => h, finish hC.2 hE⟩
  · subst hTrans; exact ⟨fun _ h => h, fun _ h => h, fun hb => finish (hC.2 hb) hE⟩

/-- **Shape 18 Mode 3a Linked Eval Discharge (`10/12 → 12`, `11/13 → 13`):**
discharges `e₀` via a Shape 17 dynamically linked circuit entry recorded into `LinkedAfter`. -/
theorem aggrClaimMeaning_discharge_eval_via_link {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {mode outMode : ValidatorMode δ}
    {S A : α → Prop} {Ax : β → Prop}
    {EvalBefore EvalAfter : γ → Prop} {LinkedBefore LinkedAfter : ι → Prop}
    {e₀ : γ} {entry : ι}
    (hTrans : mode.toLinkedMode = some outMode)
    (hRem : EvalRemoveRel EvalBefore EvalAfter e₀)
    (hMerge : LinkedMergeRel LinkedBefore entry LinkedAfter)
    (hC : AggrClaimMeaning sem mode Ax S A EvalBefore LinkedBefore)
    (hCovers : ∀ X₀, sem.Model mode.bindingOf X₀ →
      sem.LinkHolds mode.bindingOf X₀ entry → sem.EvalHolds mode.bindingOf X₀ e₀) :
    AggrClaimMeaning sem outMode Ax S A EvalAfter LinkedAfter := by
  have stepUnlinked : ∀ {b : δ},
      CondExtension sem b Ax S A EvalBefore (fun _ => False) →
      (∀ X₀, sem.Model b X₀ → sem.LinkHolds b X₀ entry → sem.EvalHolds b X₀ e₀) →
      CondExtension sem b Ax S A EvalAfter LinkedAfter := by
    intro b hCond hCov X₀ hM₀ hAx hA hEvalAfter hLinkAfter
    refine hCond X₀ hM₀ hAx hA ?_ (fun _ h => h.elim)
    intro e he
    rcases (hRem.before_iff e).mp he with rfl | hmem
    · exact hCov X₀ hM₀ (hLinkAfter entry hMerge.entry_mem)
    · exact hEvalAfter e hmem
  have stepLinked : ∀ {b : δ},
      CondExtension sem b Ax S A EvalBefore LinkedBefore →
      (∀ X₀, sem.Model b X₀ → sem.LinkHolds b X₀ entry → sem.EvalHolds b X₀ e₀) →
      CondExtension sem b Ax S A EvalAfter LinkedAfter := by
    intro b hCond hCov X₀ hM₀ hAx hA hEvalAfter hLinkAfter
    refine hCond X₀ hM₀ hAx hA ?_ (fun l hl => hLinkAfter l (hMerge.prev_sub hl))
    intro e he
    rcases (hRem.before_iff e).mp he with rfl | hmem
    · exact hCov X₀ hM₀ (hLinkAfter entry hMerge.entry_mem)
    · exact hEvalAfter e hmem
  cases mode <;> simp only [ValidatorMode.toLinkedMode, Option.some.injEq, reduceCtorEq] at hTrans
  · subst hTrans; exact stepUnlinked hC.2 hCovers
  · subst hTrans; exact fun hb => stepUnlinked (hC.2 hb) hCovers
  · subst hTrans; exact stepLinked hC hCovers
  · subst hTrans; exact fun hb => stepLinked (hC hb) hCovers

/-- **Unconditional Specialization (`v = 3`, `Ax = ∅`, `A = ∅`):**
yields a consistent model environment `X` containing every subject in `S`. -/
theorem aggrClaimMeaning_unconditional_check {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {b : δ} {S A : α → Prop} {Ax : β → Prop}
    {EvalA : γ → Prop} {Linked : ι → Prop}
    (hAx : ∀ a, ¬ Ax a) (hA : ∀ x, ¬ A x)
    (hM : AggrClaimMeaning sem (.validated b) Ax S A EvalA Linked) :
    ∃ X : Env, sem.Model b X ∧ sem.Consistent X ∧ sem.EnvContains b X S := by
  obtain ⟨X₀, hM₀⟩ := sem.hasBaseEnv b
  obtain ⟨X, _, hMX, hCon, hCont⟩ :=
    hM.2.2 X₀ hM₀ (fun a ha => False.elim (hAx a ha)) (fun x hx => False.elim (hA x hx))
  exact ⟨X, hMX, hCon, hCont⟩

/-- **Unconditional Specialization for Mode 2 Fully Discharged Roots (`v = 14`, `Ax = ∅`, `A = ∅`).** -/
theorem aggrClaimMeaning_unconditional_evalDischarged {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {b : δ} {S A : α → Prop} {Ax : β → Prop}
    {EvalA : γ → Prop} {Linked : ι → Prop}
    (hAx : ∀ a, ¬ Ax a) (hA : ∀ x, ¬ A x)
    (hM : AggrClaimMeaning sem (.evalDischarged b) Ax S A EvalA Linked) :
    ∃ X : Env, sem.Model b X ∧ sem.Consistent X ∧ sem.EnvContains b X S := by
  obtain ⟨X₀, hM₀⟩ := sem.hasBaseEnv b
  obtain ⟨X, _, hMX, hCon, hCont⟩ :=
    hM.2.2 X₀ hM₀ (fun a ha => False.elim (hAx a ha)) (fun x hx => False.elim (hA x hx))
  exact ⟨X, hMX, hCon, hCont⟩

/-- **Unconditional Specialization for Cross-Binding Roots (`v = 5`, `Ax = ∅`):**
yields a finite cover of `S` where each subset `Sᵢ` admits its own consistent model `Xᵢ` under
some binding `bᵢ` in literal class `k`. -/
theorem aggrClaimMeaning_unconditional_literalClass {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {k : δ} {S A : α → Prop} {Ax : β → Prop}
    {EvalA : γ → Prop} {Linked : ι → Prop}
    (hAx : ∀ a, ¬ Ax a)
    (hM : AggrClaimMeaning sem (.literalClass k) Ax S A EvalA Linked) :
    ∃ cover : List (δ × (α → Prop)),
      (∀ x, S x ↔ ∃ entry ∈ cover, entry.2 x) ∧
      ∀ entry ∈ cover,
        sem.LiteralClassOf entry.1 k ∧
        ∃ X : Env, sem.Model entry.1 X ∧ sem.Consistent X ∧ sem.EnvContains entry.1 X entry.2 := by
  obtain ⟨_, _, _, cover, hCov, hEnt⟩ := hM
  refine ⟨cover, hCov, fun entry he => ?_⟩
  obtain ⟨hCls, hExt⟩ := hEnt entry he
  obtain ⟨X₀, hM₀⟩ := sem.hasBaseEnv entry.1
  obtain ⟨X, _, hMX, hCon, hCont⟩ :=
    hExt X₀ hM₀ (fun a ha => False.elim (hAx a ha)) (fun _ h => h.elim)
  exact ⟨hCls, X, hMX, hCon, hCont⟩

/-- Every validator-`3` claim with `S ∩ A ≠ ∅` remains conditionally well-defined: in particular,
if every `Model` is consistent then `(S, S)` holds unconditionally by reflexivity of `EnvExt`. -/
theorem aggrClaimMeaning_self_overlap_sound {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    (hModelCon : ∀ b X, sem.Model b X → sem.Consistent X)
    (b : δ) (Ax : β → Prop) (S : α → Prop) :
    AggrClaimMeaning sem (.validated b) Ax S S (fun _ => False) (fun _ => False) :=
  ⟨fun _ h => h, fun _ h => h, fun X₀ hM₀ _ hS =>
    ⟨X₀, sem.envExt_refl X₀, hM₀, hModelCon b X₀ hM₀, hS⟩⟩

/-- **Cyclic Pair Composition:** pairing `(S = {y}, A = {x})` on the left with
`(S = {x}, A = {y})` on the right yields a sound conditional claim with `S = {x, y}` and
retained assumption `A = {x}` (so `x ∈ S ∩ A`), without discharging the cycle to `A = ∅`. -/
theorem aggrClaimMeaning_cyclic_pair_sound {Env : Type u} {α β γ δ ι : Type}
    {sem : ClaimSemantics Env α β γ δ ι}
    {b : δ} {Ax : β → Prop} {x y : α}
    (hL : AggrClaimMeaning sem (.validated b) Ax (fun z => z = y) (fun z => z = x)
      (fun _ => False) (fun _ => False))
    (hR : AggrClaimMeaning sem (.validated b) Ax (fun z => z = x) (fun z => z = y)
      (fun _ => False) (fun _ => False)) :
    AggrClaimMeaning sem (.validated b) Ax (fun z => z = x ∨ z = y) (fun z => z = x)
      (fun _ => False) (fun _ => False) := by
  refine aggrClaimMeaning_pair_compose_of_subsets ?_ ?_ ?_ ?_ ?_ ?_ hL hR
  · intro z; exact ⟨fun h => h.symm, fun h => h.symm⟩
  · intro _ hz; exact hz
  · intro _ hz; exact Or.inr hz
  · intro _ hz; exact Or.inl hz
  · intro _ ha; exact ha
  · intro _ ha; exact ha

/-! ## 2. 80-Byte `allowed` Blob Injectivity & Single-Backend Non-Mixing -/

/-- Decoded parameters of the 80-byte allowed-identity blob read by `MultiStark::ix_aggr`:
`ixvmVkDigest (32B) ‖ verifyIdx (8B LE) ‖ selfVkDigest (32B) ‖ aggrIdx (8B LE)`. -/
structure AllowedParams where
  /-- 32-byte BLAKE3 digest of the allowed `kind = 0` IxVM verifying key. -/
  ixvmVkDigest : AddressV05
  /-- Entrypoint index of `verify_claim` in the allowed IxVM system (`u64` LE). -/
  verifyIdx : UInt64
  /-- 32-byte BLAKE3 digest of the allowed `kind = 1` recursive aggregator verifying key. -/
  selfVkDigest : AddressV05
  /-- Entrypoint index of `ix_aggr` in the recursive aggregator system (`u64` LE). -/
  aggrIdx : UInt64
  deriving BEq, DecidableEq, Repr

/-- Well-formedness of `AllowedParams`: both embedded BLAKE3 VK digests are 32 bytes long. -/
def AllowedParams.WellFormed (p : AllowedParams) : Prop :=
  p.ixvmVkDigest.hash.size = 32 ∧ p.selfVkDigest.hash.size = 32

/-- Canonical 80-byte allowed-identity blob encoding, reusing `_root_.Aggr.allowedOfDigests`
verbatim: `ixvmVkDigest (32B) ‖ verifyIdx (8B LE) ‖ selfVkDigest (32B) ‖ aggrIdx (8B LE)`. -/
def encodeAllowed (p : AllowedParams) : ByteArray :=
  _root_.Aggr.allowedOfDigests p.ixvmVkDigest.hash p.verifyIdx.toNat
    p.selfVkDigest.hash p.aggrIdx.toNat

/-- Decode 8 little-endian bytes starting at offset `off` in `b` into a `UInt64`. -/
def readU64LE (b : ByteArray) (off : Nat) : UInt64 :=
  let byte (i : Nat) : Nat := (b.data.getD (off + i) 0).toNat
  UInt64.ofNat
    (byte 0 +
      2 ^ 8 * byte 1 +
      2 ^ 16 * byte 2 +
      2 ^ 24 * byte 3 +
      2 ^ 32 * byte 4 +
      2 ^ 40 * byte 5 +
      2 ^ 48 * byte 6 +
      2 ^ 56 * byte 7)

/-- Decode the 80-byte allowed-identity blob matching `MultiStark::ix_aggr`, returning `none`
when `b.size ≠ 80`. -/
def decodeAllowed (b : ByteArray) : Option AllowedParams :=
  if b.size == 80 then
    some
      { ixvmVkDigest := ⟨b.extract 0 32⟩
        verifyIdx := readU64LE b 32
        selfVkDigest := ⟨b.extract 40 72⟩
        aggrIdx := readU64LE b 72 }
  else
    none

private theorem u64le_size (n : Nat) : (_root_.MultiStark.u64le n).size = 8 := by
  simp [_root_.MultiStark.u64le]

private theorem u64le_getElem (n : Nat) (i : Nat) (hi : i < 8) :
    (_root_.MultiStark.u64le n)[i]'(by rw [u64le_size]; exact hi) =
      UInt8.ofNat ((n / 2 ^ (8 * i)) % 256) := by
  simp [_root_.MultiStark.u64le, Nat.shiftRight_eq_div_pow]

private theorem array_getD_eq_getElem {α : Type} (a : Array α) (d : α) (i : Nat)
    (hi : i < a.size) : a.getD i d = a[i] := by
  simp [Array.getD, hi]

private theorem byteArray_data_size (b : ByteArray) : b.data.size = b.size := rfl

private theorem byteArray_ext_data {a b : ByteArray} (h : a.data = b.data) : a = b := by
  cases a; cases b; cases h; rfl

private theorem uint8_ofNat_toNat_mod (n : Nat) :
    (UInt8.ofNat (n % 256)).toNat = n % 256 := by
  simp only [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
  omega

private theorem u64le_reconstruct (n : Nat) (hn : n < 2 ^ 64) :
    (n / 2 ^ 0) % 256 +
      2 ^ 8 * ((n / 2 ^ 8) % 256) +
      2 ^ 16 * ((n / 2 ^ 16) % 256) +
      2 ^ 24 * ((n / 2 ^ 24) % 256) +
      2 ^ 32 * ((n / 2 ^ 32) % 256) +
      2 ^ 40 * ((n / 2 ^ 40) % 256) +
      2 ^ 48 * ((n / 2 ^ 48) % 256) +
      2 ^ 56 * ((n / 2 ^ 56) % 256) = n := by
  omega

private theorem u64le_injective {m n : Nat} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64)
    (h : _root_.MultiStark.u64le m = _root_.MultiStark.u64le n) : m = n := by
  have hbyte : ∀ i : Nat, i < 8 → (m / 2 ^ (8 * i)) % 256 = (n / 2 ^ (8 * i)) % 256 := by
    intro i hi
    have hgi : (_root_.MultiStark.u64le m)[i]'(by rw [u64le_size]; exact hi) =
        (_root_.MultiStark.u64le n)[i]'(by rw [u64le_size]; exact hi) := by
      simp [h]
    rw [u64le_getElem m i hi, u64le_getElem n i hi] at hgi
    have hnat := congrArg UInt8.toNat hgi
    rwa [uint8_ofNat_toNat_mod, uint8_ofNat_toNat_mod] at hnat
  have h0 : (m / 2 ^ 0) % 256 = (n / 2 ^ 0) % 256 := hbyte 0 (by omega)
  have h1 : (m / 2 ^ 8) % 256 = (n / 2 ^ 8) % 256 := hbyte 1 (by omega)
  have h2 : (m / 2 ^ 16) % 256 = (n / 2 ^ 16) % 256 := hbyte 2 (by omega)
  have h3 : (m / 2 ^ 24) % 256 = (n / 2 ^ 24) % 256 := hbyte 3 (by omega)
  have h4 : (m / 2 ^ 32) % 256 = (n / 2 ^ 32) % 256 := hbyte 4 (by omega)
  have h5 : (m / 2 ^ 40) % 256 = (n / 2 ^ 40) % 256 := hbyte 5 (by omega)
  have h6 : (m / 2 ^ 48) % 256 = (n / 2 ^ 48) % 256 := hbyte 6 (by omega)
  have h7 : (m / 2 ^ 56) % 256 = (n / 2 ^ 56) % 256 := hbyte 7 (by omega)
  rw [← u64le_reconstruct m hm, ← u64le_reconstruct n hn, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem allowedOfDigests_size_eq {ixvm self : ByteArray}
    (hix : ixvm.size = 32) (hself : self.size = 32) (vIdx aIdx : Nat) :
    (_root_.Aggr.allowedOfDigests ixvm vIdx self aIdx).size = 80 := by
  change (ixvm.data ++ _root_.MultiStark.u64le vIdx ++
    self.data ++ _root_.MultiStark.u64le aIdx).size = 80
  change ixvm.data.size = 32 at hix
  change self.data.size = 32 at hself
  simp [Array.size_append, u64le_size, hix, hself]

/-- Any well-formed `_root_.Aggr.allowedOfDigests` blob has exact length `80`. -/
theorem allowedOfDigests_size {ixvm self : ByteArray}
    (hix : ixvm.size = 32) (hself : self.size = 32) (vIdx aIdx : Nat) :
    (_root_.Aggr.allowedOfDigests ixvm vIdx self aIdx).size = 80 :=
  allowedOfDigests_size_eq hix hself vIdx aIdx

private theorem allowedOfDigests_byte {ixvm self : ByteArray}
    (hix : ixvm.size = 32) (hself : self.size = 32) (vIdx aIdx : Nat) :
    (∀ i (hi : i < 32),
      (_root_.Aggr.allowedOfDigests ixvm vIdx self aIdx).data[i]'(by
        rw [byteArray_data_size, allowedOfDigests_size_eq hix hself]; omega) =
        ixvm.data[i]'(by rw [byteArray_data_size, hix]; exact hi)) ∧
    (∀ i (hi : i < 8),
      (_root_.Aggr.allowedOfDigests ixvm vIdx self aIdx).data[32 + i]'(by
        rw [byteArray_data_size, allowedOfDigests_size_eq hix hself]; omega) =
        (_root_.MultiStark.u64le vIdx)[i]'(by rw [u64le_size]; exact hi)) ∧
    (∀ i (hi : i < 32),
      (_root_.Aggr.allowedOfDigests ixvm vIdx self aIdx).data[40 + i]'(by
        rw [byteArray_data_size, allowedOfDigests_size_eq hix hself]; omega) =
        self.data[i]'(by rw [byteArray_data_size, hself]; exact hi)) ∧
    (∀ i (hi : i < 8),
      (_root_.Aggr.allowedOfDigests ixvm vIdx self aIdx).data[72 + i]'(by
        rw [byteArray_data_size, allowedOfDigests_size_eq hix hself]; omega) =
        (_root_.MultiStark.u64le aIdx)[i]'(by rw [u64le_size]; exact hi)) := by
  change ixvm.data.size = 32 at hix
  change self.data.size = 32 at hself
  have hv : (_root_.MultiStark.u64le vIdx).size = 8 := u64le_size vIdx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold _root_.Aggr.allowedOfDigests
    dsimp only
    rw [Array.getElem_append_left (by simp [hix, hv, hself]; omega),
      Array.getElem_append_left (by simp [hix, hv]; omega),
      Array.getElem_append_left (by omega)]
  · intro i hi
    unfold _root_.Aggr.allowedOfDigests
    dsimp only
    rw [Array.getElem_append_left (by simp [hix, hv, hself]; omega),
      Array.getElem_append_left (by simp [hix, hv]; omega),
      Array.getElem_append_right (by omega)]
    simp [hix]
  · intro i hi
    unfold _root_.Aggr.allowedOfDigests
    dsimp only
    rw [Array.getElem_append_left (by simp [hix, hv, hself]; omega),
      Array.getElem_append_right (by simp [hix, hv])]
    simp [hix, hv]
  · intro i hi
    unfold _root_.Aggr.allowedOfDigests
    dsimp only
    rw [Array.getElem_append_right (by simp [hix, hv, hself])]
    simp [hix, hv, hself]

/-- Extracting bytes `0..32` of `_root_.Aggr.allowedOfDigests` recovers `ixvm`. -/
theorem allowedOfDigests_extract_ixvm {ixvm self : ByteArray}
    (hix : ixvm.size = 32) (hself : self.size = 32) (vIdx aIdx : Nat) :
    (_root_.Aggr.allowedOfDigests ixvm vIdx self aIdx).extract 0 32 = ixvm := by
  have hb := allowedOfDigests_byte hix hself vIdx aIdx
  have hs := allowedOfDigests_size_eq hix hself vIdx aIdx
  apply ByteArray.ext
  apply Array.ext
  · change ((_root_.Aggr.allowedOfDigests ixvm vIdx self aIdx).extract 0 32).size = ixvm.size
    rw [ByteArray.size_extract, hs, hix]
    rfl
  · intro i hi1 hi2
    have hi32 : i < 32 := by change i < ixvm.size at hi2; omega
    have hget : ((_root_.Aggr.allowedOfDigests ixvm vIdx self aIdx).extract 0 32)[i]'hi1 =
        (_root_.Aggr.allowedOfDigests ixvm vIdx self aIdx)[0 + i]'(by omega) :=
      ByteArray.getElem_extract ..
    simp only [Nat.zero_add] at hget
    exact hget.trans (hb.1 i hi32)

/-- Extracting bytes `40..72` of `_root_.Aggr.allowedOfDigests` recovers `self`. -/
theorem allowedOfDigests_extract_self {ixvm self : ByteArray}
    (hix : ixvm.size = 32) (hself : self.size = 32) (vIdx aIdx : Nat) :
    (_root_.Aggr.allowedOfDigests ixvm vIdx self aIdx).extract 40 72 = self := by
  have hb := allowedOfDigests_byte hix hself vIdx aIdx
  have hs := allowedOfDigests_size_eq hix hself vIdx aIdx
  apply ByteArray.ext
  apply Array.ext
  · change ((_root_.Aggr.allowedOfDigests ixvm vIdx self aIdx).extract 40 72).size = self.size
    rw [ByteArray.size_extract, hs, hself]
    rfl
  · intro i hi1 hi2
    have hi32 : i < 32 := by change i < self.size at hi2; omega
    have hget : ((_root_.Aggr.allowedOfDigests ixvm vIdx self aIdx).extract 40 72)[i]'hi1 =
        (_root_.Aggr.allowedOfDigests ixvm vIdx self aIdx)[40 + i]'(by omega) :=
      ByteArray.getElem_extract ..
    exact hget.trans (hb.2.2.1 i hi32)

/-- `_root_.Aggr.allowedOfDigests` is injective on all four fields when both digests have length
`32` and both entrypoint indices fit in `u64` (`< 2 ^ 64`). -/
theorem allowedOfDigests_injective {ix1 self1 ix2 self2 : ByteArray}
    {v1 a1 v2 a2 : Nat}
    (hix1 : ix1.size = 32) (hself1 : self1.size = 32)
    (hix2 : ix2.size = 32) (hself2 : self2.size = 32)
    (hv1 : v1 < 2 ^ 64) (ha1 : a1 < 2 ^ 64)
    (hv2 : v2 < 2 ^ 64) (ha2 : a2 < 2 ^ 64)
    (h : _root_.Aggr.allowedOfDigests ix1 v1 self1 a1 =
         _root_.Aggr.allowedOfDigests ix2 v2 self2 a2) :
    ix1 = ix2 ∧ v1 = v2 ∧ self1 = self2 ∧ a1 = a2 := by
  have hb1 := allowedOfDigests_byte hix1 hself1 v1 a1
  have hb2 := allowedOfDigests_byte hix2 hself2 v2 a2
  have hs1 := allowedOfDigests_size_eq hix1 hself1 v1 a1
  have hs2 := allowedOfDigests_size_eq hix2 hself2 v2 a2
  have hixEq : ix1 = ix2 := by
    have he := congrArg (fun b => b.extract 0 32) h
    rwa [allowedOfDigests_extract_ixvm hix1 hself1, allowedOfDigests_extract_ixvm hix2 hself2] at he
  have hselfEq : self1 = self2 := by
    have he := congrArg (fun b => b.extract 40 72) h
    rwa [allowedOfDigests_extract_self hix1 hself1, allowedOfDigests_extract_self hix2 hself2] at he
  have hvEq : v1 = v2 := by
    apply u64le_injective hv1 hv2
    apply Array.ext
    · rw [u64le_size, u64le_size]
    · intro i hi1 _
      have hi8 : i < 8 := by rw [u64le_size] at hi1; exact hi1
      have hdata : (_root_.Aggr.allowedOfDigests ix1 v1 self1 a1).data[32 + i]'(by
          rw [byteArray_data_size, hs1]; omega) =
        (_root_.Aggr.allowedOfDigests ix2 v2 self2 a2).data[32 + i]'(by
          rw [byteArray_data_size, hs2]; omega) := by
        simp [h]
      rw [← hb1.2.1 i hi8, ← hb2.2.1 i hi8]
      exact hdata
  have haEq : a1 = a2 := by
    apply u64le_injective ha1 ha2
    apply Array.ext
    · rw [u64le_size, u64le_size]
    · intro i hi1 _
      have hi8 : i < 8 := by rw [u64le_size] at hi1; exact hi1
      have hdata : (_root_.Aggr.allowedOfDigests ix1 v1 self1 a1).data[72 + i]'(by
          rw [byteArray_data_size, hs1]; omega) =
        (_root_.Aggr.allowedOfDigests ix2 v2 self2 a2).data[72 + i]'(by
          rw [byteArray_data_size, hs2]; omega) := by
        simp [h]
      rw [← hb1.2.2.2 i hi8, ← hb2.2.2.2 i hi8]
      exact hdata
  exact ⟨hixEq, hvEq, hselfEq, haEq⟩

/-- Every well-formed `encodeAllowed p` has exact length `80`. -/
theorem encodeAllowed_size {p : AllowedParams} (hp : p.WellFormed) :
    (encodeAllowed p).size = 80 :=
  allowedOfDigests_size hp.1 hp.2 _ _

/-- Extracting bytes `0..32` of `encodeAllowed p` recovers `p.ixvmVkDigest.hash`. -/
theorem encodeAllowed_extract_ixvmVkDigest {p : AllowedParams} (hp : p.WellFormed) :
    (encodeAllowed p).extract 0 32 = p.ixvmVkDigest.hash :=
  allowedOfDigests_extract_ixvm hp.1 hp.2 _ _

/-- Extracting bytes `40..72` of `encodeAllowed p` recovers `p.selfVkDigest.hash`. -/
theorem encodeAllowed_extract_selfVkDigest {p : AllowedParams} (hp : p.WellFormed) :
    (encodeAllowed p).extract 40 72 = p.selfVkDigest.hash :=
  allowedOfDigests_extract_self hp.1 hp.2 _ _

/-- `encodeAllowed` is injective on all well-formed `AllowedParams`. -/
theorem encodeAllowed_injective {p q : AllowedParams}
    (hp : p.WellFormed) (hq : q.WellFormed)
    (h : encodeAllowed p = encodeAllowed q) : p = q := by
  obtain ⟨hix, hv, hself, ha⟩ := allowedOfDigests_injective
    hp.1 hp.2 hq.1 hq.2 p.verifyIdx.toNat_lt p.aggrIdx.toNat_lt
    q.verifyIdx.toNat_lt q.aggrIdx.toNat_lt h
  cases p with
  | mk ix1 v1 s1 a1 =>
    cases q with
    | mk ix2 v2 s2 a2 =>
      cases ix1; cases ix2; cases s1; cases s2
      dsimp only at hix hv hself ha
      subst hix; subst hself
      have hv' : v1 = v2 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hv)
      have ha' : a1 = a2 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ha)
      subst hv'; subst ha'
      rfl

private theorem readU64LE_eq_of_bytes (b : ByteArray) (off : Nat) (x : UInt64)
    (hb : ∀ i (hi : i < 8), (b.data.getD (off + i) 0) =
      (_root_.MultiStark.u64le x.toNat)[i]'(by rw [u64le_size]; exact hi)) :
    readU64LE b off = x := by
  have hbyte : ∀ i (hi : i < 8), (b.data.getD (off + i) 0).toNat = (x.toNat / 2 ^ (8 * i)) % 256 := by
    intro i hi
    rw [hb i hi, u64le_getElem x.toNat i hi, uint8_ofNat_toNat_mod]
  unfold readU64LE
  dsimp only
  rw [hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
    hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega),
    u64le_reconstruct x.toNat x.toNat_lt]
  exact UInt64.ofNat_toNat

/-- Left inverse: `decodeAllowed` recovers every well-formed `AllowedParams` from `encodeAllowed`. -/
theorem decodeAllowed_encodeAllowed {p : AllowedParams} (hp : p.WellFormed) :
    decodeAllowed (encodeAllowed p) = some p := by
  have hs := encodeAllowed_size hp
  have hb := allowedOfDigests_byte hp.1 hp.2 p.verifyIdx.toNat p.aggrIdx.toNat
  unfold decodeAllowed
  simp only [hs, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
  have hix : (⟨(encodeAllowed p).extract 0 32⟩ : AddressV05) = p.ixvmVkDigest := by
    rw [encodeAllowed_extract_ixvmVkDigest hp]
  have hself : (⟨(encodeAllowed p).extract 40 72⟩ : AddressV05) = p.selfVkDigest := by
    rw [encodeAllowed_extract_selfVkDigest hp]
  have hv : readU64LE (encodeAllowed p) 32 = p.verifyIdx := by
    apply readU64LE_eq_of_bytes
    intro i hi
    rw [array_getD_eq_getElem _ _ _ (by change 32 + i < (encodeAllowed p).size; omega)]
    exact hb.2.1 i hi
  have ha : readU64LE (encodeAllowed p) 72 = p.aggrIdx := by
    apply readU64LE_eq_of_bytes
    intro i hi
    rw [array_getD_eq_getElem _ _ _ (by change 72 + i < (encodeAllowed p).size; omega)]
    exact hb.2.2.2 i hi
  cases p
  dsimp only at hix hself hv ha
  rw [hix, hself, hv, ha]

private theorem u64le_readU64LE_byte (b : ByteArray) (off : Nat) (hoff : off + 8 ≤ b.size)
    (i : Nat) (hi : i < 8) :
    (_root_.MultiStark.u64le (readU64LE b off).toNat)[i]'(by rw [u64le_size]; exact hi) =
      b.data[off + i]'(by change off + i < b.size; omega) := by
  rw [u64le_getElem _ i hi]
  unfold readU64LE
  dsimp only
  have h0lt := (b.data.getD (off + 0) 0).toNat_lt
  have h1lt := (b.data.getD (off + 1) 0).toNat_lt
  have h2lt := (b.data.getD (off + 2) 0).toNat_lt
  have h3lt := (b.data.getD (off + 3) 0).toNat_lt
  have h4lt := (b.data.getD (off + 4) 0).toNat_lt
  have h5lt := (b.data.getD (off + 5) 0).toNat_lt
  have h6lt := (b.data.getD (off + 6) 0).toNat_lt
  have h7lt := (b.data.getD (off + 7) 0).toNat_lt
  have hget : ∀ k (hk : k < 8), (b.data.getD (off + k) 0) =
      b.data[off + k]'(by rw [byteArray_data_size]; omega) :=
    fun k hk => array_getD_eq_getElem _ _ _ (by rw [byteArray_data_size]; omega)
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  rw [show (b.data[off + i]'(by rw [byteArray_data_size]; omega)) =
      b.data.getD (off + i) 0 from (hget i hi).symm]
  simp only [UInt8.ofNat, UInt8.toNat, UInt64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Right inverse: every accepted 80-byte blob decoded by `decodeAllowed` is well-formed and
round-trips byte-for-byte through `encodeAllowed`. -/
theorem encodeAllowed_decodeAllowed {b : ByteArray} {p : AllowedParams}
    (h : decodeAllowed b = some p) :
    encodeAllowed p = b ∧ p.WellFormed := by
  unfold decodeAllowed at h
  split at h
  · next hsz =>
    have h80 : b.size = 80 := beq_iff_eq.mp hsz
    simp only [Option.some.injEq] at h
    subst h
    have hix : (b.extract 0 32).size = 32 := by rw [ByteArray.size_extract, h80]; rfl
    have hself : (b.extract 40 72).size = 32 := by rw [ByteArray.size_extract, h80]; rfl
    have hwf : AllowedParams.WellFormed
        ⟨⟨b.extract 0 32⟩, readU64LE b 32, ⟨b.extract 40 72⟩, readU64LE b 72⟩ := ⟨hix, hself⟩
    refine ⟨?_, hwf⟩
    have hb := allowedOfDigests_byte hix hself (readU64LE b 32).toNat (readU64LE b 72).toNat
    apply byteArray_ext_data
    apply Array.ext
    · change (encodeAllowed _).size = b.size
      rw [encodeAllowed_size hwf, h80]
    · intro k hk1 _
      have hk80 : k < 80 := by
        have hs := encodeAllowed_size hwf
        change k < (encodeAllowed _).size at hk1
        omega
      by_cases h1 : k < 32
      · have heq := hb.1 k h1
        change (encodeAllowed _).data[k]'hk1 = (b.extract 0 32).data[k]'_ at heq
        rw [heq]
        have hg : (b.extract 0 32)[k]'(by omega) = b[0 + k]'(by omega) :=
          ByteArray.getElem_extract ..
        simp [Nat.zero_add] at hg
        exact hg
      · by_cases h2 : k < 40
        · have hk' : k = 32 + (k - 32) := by omega
          have heq := hb.2.1 (k - 32) (by omega)
          have hru := u64le_readU64LE_byte b 32 (by omega) (k - 32) (by omega)
          have hcomb := heq.trans hru
          simpa [encodeAllowed, hk'.symm] using hcomb
        · by_cases h3 : k < 72
          · have hk' : k = 40 + (k - 40) := by omega
            have heq := hb.2.2.1 (k - 40) (by omega)
            have hg : (b.extract 40 72)[k - 40]'(by omega) = b[40 + (k - 40)]'(by omega) :=
              ByteArray.getElem_extract ..
            have hcomb : (encodeAllowed _).data[40 + (k - 40)]'(by
                rw [byteArray_data_size, encodeAllowed_size hwf]; omega) =
                b.data[40 + (k - 40)]'(by rw [byteArray_data_size, h80]; omega) :=
              heq.trans hg
            simpa only [← hk'] using hcomb
          · have hk' : k = 72 + (k - 72) := by omega
            have heq := hb.2.2.2 (k - 72) (by omega)
            have hru := u64le_readU64LE_byte b 72 (by omega) (k - 72) (by omega)
            have hcomb := heq.trans hru
            simpa [encodeAllowed, hk'.symm] using hcomb
  · cases h

/-- A concrete two-distinct-preimage collision on `Blake3.Pure.hash`. -/
def IsBlake3Collision (b₁ b₂ : ByteArray) : Prop :=
  b₁ ≠ b₂ ∧ Blake3.Pure.hash b₁ = Blake3.Pure.hash b₂

/-- `IsBlake3Collision` is equivalent to distinct preimages with equal `AddressV05.blake3Pure`. -/
theorem isBlake3Collision_iff_address {b₁ b₂ : ByteArray} :
    IsBlake3Collision b₁ b₂ ↔ b₁ ≠ b₂ ∧ AddressV05.blake3Pure b₁ = AddressV05.blake3Pure b₂ := by
  constructor
  · rintro ⟨hne, heq⟩
    exact ⟨hne, by simp [AddressV05.blake3Pure, heq]⟩
  · rintro ⟨hne, heq⟩
    refine ⟨hne, Subtype.ext ?_⟩
    exact congrArg AddressV05.hash heq

/-- Finite aggregation derivation tree recording each `kind = 0` leaf's pinned IxVM verifying-key
digest and each `kind = 1` `ix_aggr` node's public `allowedDigest`, witness `allowedBlob`, and
verified children (matching `MultiStark::ix_aggr`, `Aggregation::aggr_load_sys`, and
`Aggregation::aggr_child_check_env_digest`). -/
inductive AllowedAggrTree where
  /-- A `kind = 0` IxVM leaf (including Shape 10 `aggr_range_leaf` / Shape 12 `aggr_range_root`
  leaf-system loads) verified under `leafVkDigest`. -/
  | leaf (leafVkDigest : AddressV05)
  /-- A `kind = 1` recursive `ix_aggr` node parameterized by public `allowedDigest`, reading
  witness `allowedBlob` and verifying `children`. -/
  | node (allowedDigest : AddressV05) (allowedBlob : ByteArray) (children : List AllowedAggrTree)
  deriving Repr

mutual
  /-- Collect every `kind = 0` leaf verifying-key digest occurring in `t` (left-to-right). -/
  def AllowedAggrTree.leafVkDigests : AllowedAggrTree → List AddressV05
    | .leaf vk => [vk]
    | .node _ _ children => AllowedAggrTree.leafVkDigestsList children

  /-- Helper collecting `leafVkDigests` across a list of child trees. -/
  def AllowedAggrTree.leafVkDigestsList : List AllowedAggrTree → List AddressV05
    | [] => []
    | c :: cs => c.leafVkDigests ++ AllowedAggrTree.leafVkDigestsList cs

  /-- Collect every witness `allowedBlob` carried by a `kind = 1` node in `t`. -/
  def AllowedAggrTree.allowedBlobs : AllowedAggrTree → List ByteArray
    | .leaf _ => []
    | .node _ blob children => blob :: AllowedAggrTree.allowedBlobsList children

  /-- Helper collecting `allowedBlobs` across a list of child trees. -/
  def AllowedAggrTree.allowedBlobsList : List AllowedAggrTree → List ByteArray
    | [] => []
    | c :: cs => c.allowedBlobs ++ AllowedAggrTree.allowedBlobsList cs

  /-- Node-level `allowedDigest` and `leafVkDigest` validity enforced by `MultiStark::ix_aggr`:
  every `kind = 1` node holds a valid 80-byte `allowedBlob` hashing to `allowedDigest`, every
  `kind = 0` child is pinned to the decoded `ixvmVkDigest`, and every `kind = 1` child shares
  `allowedDigest` and is recursively valid. -/
  def AllowedAggrTree.Valid : AllowedAggrTree → Prop
    | .leaf _ => True
    | .node allowedDigest allowedBlob children =>
        ∃ params : AllowedParams,
          decodeAllowed allowedBlob = some params ∧
          AddressV05.blake3Pure allowedBlob = allowedDigest ∧
          AllowedAggrTree.ValidChildren allowedDigest params.ixvmVkDigest children

  /-- Validity of a child list under parent digest `allowedDigest` and pinned `ixvmVkDigest`. -/
  def AllowedAggrTree.ValidChildren (allowedDigest ixvmVkDigest : AddressV05) :
      List AllowedAggrTree → Prop
    | [] => True
    | .leaf vk :: rest =>
        vk = ixvmVkDigest ∧ AllowedAggrTree.ValidChildren allowedDigest ixvmVkDigest rest
    | .node childDigest childBlob grandchildren :: rest =>
        childDigest = allowedDigest ∧
        (AllowedAggrTree.node childDigest childBlob grandchildren).Valid ∧
        AllowedAggrTree.ValidChildren allowedDigest ixvmVkDigest rest

  /-- Explicit, total, computable extractor returning the first `kind = 1` node witness blob
  `allowedBlob` in `t` that differs from `expectedBlob` while sharing the exact same
  `Blake3.Pure.hash` digest, or `none` if no such node exists. -/
  def findAllowedCollision (expectedBlob : ByteArray) :
      AllowedAggrTree → Option (ByteArray × ByteArray)
    | .leaf _ => none
    | .node _ allowedBlob children =>
        if allowedBlob ≠ expectedBlob ∧
            (Blake3.Pure.hash allowedBlob).val = (Blake3.Pure.hash expectedBlob).val then
          some (expectedBlob, allowedBlob)
        else
          findAllowedCollisionList expectedBlob children

  /-- Helper running `findAllowedCollision` left-to-right across a list of child trees. -/
  def findAllowedCollisionList (expectedBlob : ByteArray) :
      List AllowedAggrTree → Option (ByteArray × ByteArray)
    | [] => none
    | c :: cs =>
        match findAllowedCollision expectedBlob c with
        | some pair => some pair
        | none => findAllowedCollisionList expectedBlob cs
end

/-- `AllowedAggrTree.ValidChildren` written as a universal quantification over list members. -/
theorem validChildren_iff_forall (allowedDigest ixvmVkDigest : AddressV05)
    (children : List AllowedAggrTree) :
    AllowedAggrTree.ValidChildren allowedDigest ixvmVkDigest children ↔
      ∀ c ∈ children,
        match c with
        | .leaf vk => vk = ixvmVkDigest
        | .node childDigest _ _ => childDigest = allowedDigest ∧ c.Valid := by
  induction children with
  | nil => simp [AllowedAggrTree.ValidChildren]
  | cons c cs ih =>
    cases c with
    | leaf vk =>
      simp only [AllowedAggrTree.ValidChildren, ih, List.mem_cons, forall_eq_or_imp]
    | node d b gs =>
      simp only [AllowedAggrTree.ValidChildren, ih, List.mem_cons, forall_eq_or_imp, and_assoc]

mutual
  /-- **Extractor Soundness (unconditional):** whenever `findAllowedCollision expectedBlob t`
  returns `some (b₁, b₂)`, `(b₁, b₂)` is a concrete `Blake3.Pure.hash` collision with
  `b₁ = expectedBlob` and `b₂ ∈ t.allowedBlobs`. -/
  theorem findAllowedCollision_sound {expectedBlob b₁ b₂ : ByteArray} :
      ∀ (t : AllowedAggrTree),
        findAllowedCollision expectedBlob t = some (b₁, b₂) →
        IsBlake3Collision b₁ b₂ ∧ b₁ = expectedBlob ∧ b₂ ∈ t.allowedBlobs
    | .leaf _, h => by simp [findAllowedCollision] at h
    | .node _ blob children, h => by
      unfold findAllowedCollision at h
      split at h
      · next hcol =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨⟨hcol.1.symm, Subtype.ext hcol.2.symm⟩, rfl,
          by simp [AllowedAggrTree.allowedBlobs]⟩
      · have ih := findAllowedCollisionList_sound children h
        exact ⟨ih.1, ih.2.1, List.mem_cons_of_mem blob ih.2.2⟩

  private theorem findAllowedCollisionList_sound {expectedBlob b₁ b₂ : ByteArray} :
      ∀ (cs : List AllowedAggrTree),
        findAllowedCollisionList expectedBlob cs = some (b₁, b₂) →
        IsBlake3Collision b₁ b₂ ∧ b₁ = expectedBlob ∧ b₂ ∈ AllowedAggrTree.allowedBlobsList cs
    | [], h => by simp [findAllowedCollisionList] at h
    | c :: cs, h => by
      unfold findAllowedCollisionList at h
      cases hc : findAllowedCollision expectedBlob c with
      | some pair =>
        rw [hc] at h
        simp only [Option.some.injEq] at h
        subst h
        have ih := findAllowedCollision_sound c hc
        exact ⟨ih.1, ih.2.1, List.mem_append_left _ ih.2.2⟩
      | none =>
        rw [hc] at h
        have ih := findAllowedCollisionList_sound cs h
        exact ⟨ih.1, ih.2.1, List.mem_append_right _ ih.2.2⟩
end

mutual
  private theorem findAllowedCollision_none_uniform_node
      {rootAllowed : AllowedParams} (hRootWf : rootAllowed.WellFormed) :
      ∀ (d : AddressV05) (blob : ByteArray) (children : List AllowedAggrTree),
        d = AddressV05.blake3Pure (encodeAllowed rootAllowed) →
        (AllowedAggrTree.node d blob children).Valid →
        findAllowedCollision (encodeAllowed rootAllowed) (.node d blob children) = none →
        (∀ b ∈ (AllowedAggrTree.node d blob children).allowedBlobs,
          b = encodeAllowed rootAllowed) ∧
        (∀ vk ∈ (AllowedAggrTree.node d blob children).leafVkDigests,
          vk = rootAllowed.ixvmVkDigest)
    | d, blob, children, hd, hValid, hNone => by
      subst hd
      obtain ⟨params, hDec, hHash, hKids⟩ := hValid
      unfold findAllowedCollision at hNone
      have hHashEq : (Blake3.Pure.hash blob).val =
          (Blake3.Pure.hash (encodeAllowed rootAllowed)).val :=
        congrArg AddressV05.hash hHash
      split at hNone
      · cases hNone
      · next hnot =>
        have hBlobEq : blob = encodeAllowed rootAllowed :=
          Classical.byContradiction fun hne => hnot ⟨hne, hHashEq⟩
        have hParamsEq : params = rootAllowed := by
          rw [hBlobEq, decodeAllowed_encodeAllowed hRootWf] at hDec
          exact (Option.some.inj hDec).symm
        rw [hParamsEq] at hKids
        obtain ⟨hKidsBlobs, hKidsVks⟩ :=
          findAllowedCollision_none_uniform_list hRootWf children hKids hNone
        refine ⟨?_, hKidsVks⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hrest
        · exact hBlobEq
        · exact hKidsBlobs b hrest

  private theorem findAllowedCollision_none_uniform_list
      {rootAllowed : AllowedParams} (hRootWf : rootAllowed.WellFormed) :
      ∀ (cs : List AllowedAggrTree),
        AllowedAggrTree.ValidChildren
          (AddressV05.blake3Pure (encodeAllowed rootAllowed)) rootAllowed.ixvmVkDigest cs →
        findAllowedCollisionList (encodeAllowed rootAllowed) cs = none →
        (∀ b ∈ AllowedAggrTree.allowedBlobsList cs, b = encodeAllowed rootAllowed) ∧
        (∀ vk ∈ AllowedAggrTree.leafVkDigestsList cs, vk = rootAllowed.ixvmVkDigest)
    | [], _, _ => by
      simp [AllowedAggrTree.allowedBlobsList, AllowedAggrTree.leafVkDigestsList]
    | .leaf vk :: rest, hValid, hNone => by
      obtain ⟨hvk, hRestValid⟩ := hValid
      unfold findAllowedCollisionList at hNone
      simp only [findAllowedCollision] at hNone
      obtain ⟨hRB, hRV⟩ := findAllowedCollision_none_uniform_list hRootWf rest hRestValid hNone
      refine ⟨?_, ?_⟩
      · intro b hb
        simpa [AllowedAggrTree.allowedBlobsList, AllowedAggrTree.allowedBlobs] using hRB b hb
      · intro x hx
        simp only [AllowedAggrTree.leafVkDigestsList, AllowedAggrTree.leafVkDigests,
          List.singleton_append, List.mem_cons] at hx
        rcases hx with rfl | hrest
        · exact hvk
        · exact hRV x hrest
    | .node d blob gs :: rest, hValid, hNone => by
      obtain ⟨hd, hNodeValid, hRestValid⟩ := hValid
      unfold findAllowedCollisionList at hNone
      cases hc : findAllowedCollision (encodeAllowed rootAllowed) (.node d blob gs) with
      | some _ => rw [hc] at hNone; cases hNone
      | none =>
        rw [hc] at hNone
        obtain ⟨hNB, hNV⟩ :=
          findAllowedCollision_none_uniform_node hRootWf d blob gs hd hNodeValid hc
        obtain ⟨hRB, hRV⟩ := findAllowedCollision_none_uniform_list hRootWf rest hRestValid hNone
        refine ⟨?_, ?_⟩
        · intro b hb
          rcases List.mem_append.mp hb with hb1 | hb2
          · exact hNB b hb1
          · exact hRB b hb2
        · intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact hNV x hx1
          · exact hRV x hx2
end

/-- Explicit outcome predicate for `aggr_no_mixed_backends_of_allowed`, stated directly against
the computable extractor `findAllowedCollision` (with no unconstrained existential). -/
def AllowedNonMixingOutcome (rootAllowed : AllowedParams) (t : AllowedAggrTree) : Prop :=
  match findAllowedCollision (encodeAllowed rootAllowed) t with
  | none =>
      (∀ b ∈ t.allowedBlobs, b = encodeAllowed rootAllowed) ∧
      (∀ vk ∈ t.leafVkDigests, vk = rootAllowed.ixvmVkDigest)
  | some (b₁, b₂) =>
      IsBlake3Collision b₁ b₂ ∧
      b₁ = encodeAllowed rootAllowed ∧
      b₂ ∈ t.allowedBlobs

/-- **Single-Backend Non-Mixing Theorem (`aggr_no_mixed_backends_of_allowed`):**
In any valid aggregation derivation tree rooted at `rootDigest = blake3(encodeAllowed rootAllowed)`,
either `findAllowedCollision (encodeAllowed rootAllowed) t = none` — in which case every
`kind = 1` node carries the exact 80-byte blob `encodeAllowed rootAllowed` and every `kind = 0`
leaf is pinned to `rootAllowed.ixvmVkDigest` (so no tree mixes distinct leaf-backend verifying
keys such as IxVM-A and IxVM-C) — or `findAllowedCollision` outputs a concrete two-distinct-preimage
`Blake3.Pure.hash` collision `(b₁, b₂)` with `b₁ = encodeAllowed rootAllowed` and `b₂` appearing
in `t.allowedBlobs`. -/
theorem aggr_no_mixed_backends_of_allowed
    {rootAllowed : AllowedParams} (hRootWf : rootAllowed.WellFormed)
    {rootDigest : AddressV05} {rootBlob : ByteArray} {children : List AllowedAggrTree}
    (hRootDigest : rootDigest = AddressV05.blake3Pure (encodeAllowed rootAllowed))
    (hValid : (AllowedAggrTree.node rootDigest rootBlob children).Valid) :
    AllowedNonMixingOutcome rootAllowed (.node rootDigest rootBlob children) := by
  unfold AllowedNonMixingOutcome
  cases hfind : findAllowedCollision (encodeAllowed rootAllowed)
      (.node rootDigest rootBlob children) with
  | none =>
      exact findAllowedCollision_none_uniform_node hRootWf rootDigest rootBlob children
        hRootDigest hValid hfind
  | some pair =>
      exact findAllowedCollision_sound (.node rootDigest rootBlob children) hfind

/-- If a valid aggregation tree rooted at `encodeAllowed rootAllowed` contains two leaves with
distinct verifying-key digests `vk₁ ≠ vk₂` (e.g., an IxVM-A leaf and an IxVM-C leaf), then
`findAllowedCollision` explicitly returns a concrete `Blake3.Pure.hash` collision pair. -/
theorem aggr_no_mixed_backends_of_distinct_leaves
    {rootAllowed : AllowedParams} (hRootWf : rootAllowed.WellFormed)
    {rootDigest : AddressV05} {rootBlob : ByteArray} {children : List AllowedAggrTree}
    (hRootDigest : rootDigest = AddressV05.blake3Pure (encodeAllowed rootAllowed))
    (hValid : (AllowedAggrTree.node rootDigest rootBlob children).Valid)
    {vk₁ vk₂ : AddressV05}
    (hMem₁ : vk₁ ∈ (AllowedAggrTree.node rootDigest rootBlob children).leafVkDigests)
    (hMem₂ : vk₂ ∈ (AllowedAggrTree.node rootDigest rootBlob children).leafVkDigests)
    (hNe : vk₁ ≠ vk₂) :
    match findAllowedCollision (encodeAllowed rootAllowed)
        (.node rootDigest rootBlob children) with
    | none => False
    | some (b₁, b₂) =>
        IsBlake3Collision b₁ b₂ ∧
        b₁ = encodeAllowed rootAllowed ∧
        b₂ ∈ (AllowedAggrTree.node rootDigest rootBlob children).allowedBlobs := by
  have hout := aggr_no_mixed_backends_of_allowed hRootWf hRootDigest hValid
  unfold AllowedNonMixingOutcome at hout
  cases hfind : findAllowedCollision (encodeAllowed rootAllowed)
      (.node rootDigest rootBlob children) with
  | none =>
      rw [hfind] at hout
      exact hNe ((hout.2 vk₁ hMem₁).trans (hout.2 vk₂ hMem₂).symm)
  | some pair =>
      rw [hfind] at hout
      exact hout

/-! ## 3. Non-Vacuity Witnesses (`Finset Nat` & Concrete `AllowedAggrTree`) -/

/-- Non-trivial `ClaimSemantics` instantiation on `Finset Nat`:
- Binding `0` constrains environments to elements `< 10`;
- Binding `1` constrains environments to elements in `[10, 20)`;
- `Consistent X` forbids the distinguished sentinel `99`;
- Bindings `0` and `1` share literal class `0`. -/
def finsetClaimSemantics : ClaimSemantics (Finset Nat) Nat Nat Nat Nat Nat where
  Model b X := ∀ x ∈ X, (b = 0 → x < 10) ∧ (b = 1 → 10 ≤ x ∧ x < 20) ∧ x ≠ 99
  Consistent X := 99 ∉ X
  EnvExt X Y := X ⊆ Y
  AxiomAdmitted _ X a := a ∈ X
  Contains _ X x := x ∈ X
  BindingValid b := b = 0 ∨ b = 1
  LiteralClassOf b k := k = 0 ∧ (b = 0 ∨ b = 1)
  EvalHolds _ X e := e ∈ X
  LinkHolds _ X l := l ∈ X
  hasBaseEnv _ := ⟨∅, fun _ hx => absurd hx (Finset.notMem_empty _)⟩
  envExt_refl _ := Finset.Subset.refl _
  envExt_trans h1 h2 := Finset.Subset.trans h1 h2
  axiomAdmitted_mono_ext hSub ha := hSub ha
  contains_mono_ext hSub hx := hSub hx
  evalHolds_mono_ext hSub he := hSub he
  linkHolds_mono_ext hSub hl := hSub hl

/-- Non-vacuity witness exercising binding discharge (`4 → 3`), overlapping pair composition
(`SL = {1, 2}`, `SR = {2, 3}`, `AR = {1}`), and `aggrClaimMeaning_unconditional_check`. -/
theorem finsetClaimSemantics_pair_and_discharge_witness :
    ∃ X : Finset Nat,
      finsetClaimSemantics.Model 0 X ∧
      finsetClaimSemantics.Consistent X ∧
      finsetClaimSemantics.EnvContains 0 X (fun x => (x = 1 ∨ x = 2) ∨ (x = 2 ∨ x = 3)) := by
  have hL4 : AggrClaimMeaning finsetClaimSemantics (.assumedBinding 0)
      (fun _ => False) (fun x => x = 1 ∨ x = 2) (fun _ => False)
      (fun _ => False) (fun _ => False) := by
    refine ⟨fun _ h => h, fun _ h => h, fun _ X₀ hM₀ _ _ => ?_⟩
    refine ⟨insert 1 (insert 2 X₀), ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    · intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx₀
      · omega
      · omega
      · exact hM₀ x hx₀
    · simp only [finsetClaimSemantics, Finset.mem_insert, not_or]
      exact ⟨by omega, by omega, fun h99 => (hM₀ 99 h99).2.2 rfl⟩
    · intro x hx
      simp only [finsetClaimSemantics, Finset.mem_insert]
      rcases hx with rfl | rfl <;> simp
  have hL3 := aggrClaimMeaning_discharge_binding hL4 (Or.inl rfl)
  have hR3 : AggrClaimMeaning finsetClaimSemantics (.validated 0)
      (fun _ => False) (fun x => x = 2 ∨ x = 3) (fun x => x = 1)
      (fun _ => False) (fun _ => False) := by
    refine ⟨fun _ h => h, fun _ h => h, fun X₀ hM₀ _ _ => ?_⟩
    refine ⟨insert 2 (insert 3 X₀), ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    · intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx₀
      · omega
      · omega
      · exact hM₀ x hx₀
    · simp only [finsetClaimSemantics, Finset.mem_insert, not_or]
      exact ⟨by omega, by omega, fun h99 => (hM₀ 99 h99).2.2 rfl⟩
    · intro x hx
      simp only [finsetClaimSemantics, Finset.mem_insert]
      rcases hx with rfl | rfl <;> simp
  have hJoin : JoinRel
      (fun x : Nat => x = 1 ∨ x = 2) (fun _ => False)
      (fun x : Nat => x = 2 ∨ x = 3) (fun x => x = 1)
      (fun x : Nat => (x = 1 ∨ x = 2) ∨ (x = 2 ∨ x = 3)) (fun _ => False) :=
    { subjects_iff := fun _ => Iff.rfl
      left_preserved := fun _ h => h
      discharge_right := fun _ hx _ => Or.inl hx
      assumptions_sub := fun _ h => h.elim }
  have hOut := aggrClaimMeaning_pair_compose hJoin AxiomMergeRel.of_empty_left hL3 hR3
  exact aggrClaimMeaning_unconditional_check (fun _ h => h) (fun _ h => h) hOut

/-- Cross-binding non-vacuity and separation witness: `{1, 10}` holds at validator `5` under
literal class `0` (via cover `[(0, {1}), (1, {10})]`), even though neither binding `0` nor
binding `1` alone can hold both `1` and `10`. -/
theorem finsetClaimSemantics_crossBinding_no_shared_binding :
    AggrClaimMeaning finsetClaimSemantics (.literalClass 0)
      (fun _ => False) (fun x => x = 1 ∨ x = 10) (fun _ => False)
      (fun _ => False) (fun _ => False) ∧
    (¬ BaseExtension finsetClaimSemantics 0 (fun _ => False)
      (fun x => x = 1 ∨ x = 10) (fun _ => False)) ∧
    (¬ BaseExtension finsetClaimSemantics 1 (fun _ => False)
      (fun x => x = 1 ∨ x = 10) (fun _ => False)) := by
  have h0 : AggrClaimMeaning finsetClaimSemantics (.validated 0)
      (fun _ => False) (fun x => x = 1) (fun _ => False)
      (fun _ => False) (fun _ => False) := by
    refine ⟨fun _ h => h, fun _ h => h, fun X₀ hM₀ _ _ =>
      ⟨insert 1 X₀, fun _ hx => Finset.mem_insert_of_mem hx, fun x hx => ?_, ?_, fun x hx => ?_⟩⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx₀
      · omega
      · exact hM₀ x hx₀
    · simp only [finsetClaimSemantics, Finset.mem_insert, not_or]
      exact ⟨by omega, fun h99 => (hM₀ 99 h99).2.2 rfl⟩
    · subst hx; exact Finset.mem_insert_self 1 X₀
  have h1 : AggrClaimMeaning finsetClaimSemantics (.validated 1)
      (fun _ => False) (fun x => x = 10) (fun _ => False)
      (fun _ => False) (fun _ => False) := by
    refine ⟨fun _ h => h, fun _ h => h, fun X₀ hM₀ _ _ =>
      ⟨insert 10 X₀, fun _ hx => Finset.mem_insert_of_mem hx, fun x hx => ?_, ?_, fun x hx => ?_⟩⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx₀
      · omega
      · exact hM₀ x hx₀
    · simp only [finsetClaimSemantics, Finset.mem_insert, not_or]
      exact ⟨by omega, fun h99 => (hM₀ 99 h99).2.2 rfl⟩
    · subst hx; exact Finset.mem_insert_self 10 X₀
  refine ⟨aggrClaimMeaning_crossBinding (modeL := .validated 0) (modeR := .validated 1)
      ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
      (fun _ => Iff.rfl) AxiomMergeRel.of_empty_left (fun _ h => h) (fun _ h => h) h0 h1,
    ?_, ?_⟩
  · intro hBad
    obtain ⟨X, _, hMX, _, hCont⟩ :=
      hBad ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => h.elim) (fun _ h => h.elim)
    have h10 := (hMX 10 (hCont 10 (Or.inr rfl))).1 rfl
    omega
  · intro hBad
    obtain ⟨X, _, hMX, _, hCont⟩ :=
      hBad ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => h.elim) (fun _ h => h.elim)
    have h1lt := (hMX 1 (hCont 1 (Or.inl rfl))).2.1 rfl
    omega

/-- Concrete non-vacuity witness for `aggr_no_mixed_backends_of_allowed` on a 2-level tree. -/
theorem allowedNonMixing_nonVacuity_witness :
    let p : AllowedParams :=
      { ixvmVkDigest := ⟨⟨Array.replicate 32 1⟩⟩
        verifyIdx := 7
        selfVkDigest := ⟨⟨Array.replicate 32 2⟩⟩
        aggrIdx := 13 }
    let blob := encodeAllowed p
    let dig := AddressV05.blake3Pure blob
    let t := AllowedAggrTree.node dig blob
      [.leaf p.ixvmVkDigest, AllowedAggrTree.node dig blob [.leaf p.ixvmVkDigest]]
    p.WellFormed ∧
    blob.size = 80 ∧
    t.Valid ∧
    findAllowedCollision blob t = none ∧
    AllowedNonMixingOutcome p t := by
  intro p blob dig t
  have hwf : p.WellFormed := ⟨by simp [p, ByteArray.size], by simp [p, ByteArray.size]⟩
  have hdec : decodeAllowed blob = some p := decodeAllowed_encodeAllowed hwf
  have hvalid : t.Valid :=
    ⟨p, hdec, rfl, rfl, ⟨rfl, ⟨p, hdec, rfl, rfl, trivial⟩, trivial⟩⟩
  have hfind : findAllowedCollision blob t = none := by
    simp [t, findAllowedCollision, findAllowedCollisionList]
  exact ⟨hwf, encodeAllowed_size hwf, hvalid, hfind,
    aggr_no_mixed_backends_of_allowed hwf rfl hvalid⟩

end Ix.Cert.Aggr
