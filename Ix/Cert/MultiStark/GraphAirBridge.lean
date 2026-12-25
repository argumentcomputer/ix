import Aiur.MultiStarkBridge
import Aiur.Optimized.Observed
import Aiur.Optimized.Vectorize.Plan
import CryptixProofs.CertiFRI.Exec.Stark.Meaning
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensor
import Ix.Cert.MultiStark.LookupsPlain
import Ix.Cert.MultiStark.FieldModel

/-! # Graph-to-AIR & Batch LogUp Bridge (`Cryptix.CertiFRI.Stark` → `Aiur.MultiStarkBridge`)

Closes the remaining seam between `CertiFri`'s concrete STARK soundness theorems
(`¬ ConstraintFail ∧ BatchLookupsBalancedTensor`) and `Aiur.MultiStarkBridge.LoweredSystemSatisfied`
without duplicate Schwartz–Zippel:

1. **Executable `LookupsPlain` / `PlainOk` Soundness:**
   - `checkCertiFriLookupsPlain_sound`: `checkCertiFriLookupsPlain c = true → c.LookupsPlain`.
   - `checkCertiFriPlainOk_sound`: `checkCertiFriPlainOk c = true → c.PlainOk`.
   - `checkCertiFriSystemLookupsPlain_sound`: checks an entire `Cryptix.CertiFRI.Stark.System`.
2. **Selector Structure & `LookupsPlain` Proof for `Aiur.MultiStarkSpec.lowerFullSystem`:**
   - Every lookup expression emitted by `lowerFullSystem` is `SelectorFree` (uses no row
     selectors, no stage-2 columns, no public values).
   - Every constraint emitted by `lowerFullSystem` is `SelectorGated` (invariance of vanishing
     under any nonzero trace-domain scaling of `isFirstRow`, `isLastRow`, `isTransition`).
   - Compiling any `CompiledCircuit` via `compileToCertiFriCircuit` produces a `Cryptix.CertiFRI.Stark.Circuit`
     passing `checkCertiFriPlainOk`, `checkCertiFriLookupsPlain`, `Circuit.PlainOk`,
     `Circuit.LookupsPlain`, and `Circuit.ZerosPlain`.
3. **Exact Graph-to-AIR Evaluation & `Balanced` → Trimmed Ledger Bridge:**
   - `fpPoly_map_eq_iff_trimZeros`: for any injective ring hom `embed : F →+* K`, two argument
     lists have the same CertiFRI fingerprint polynomial iff their `Aiur.Tiling.trimZeros` agree!
   - `trimmed_ledger_zero_of_balanced`: `Cryptix.CertiFRI.Stark.Model.Balanced` directly implies
     `Finsupp.mapDomain Aiur.Tiling.trimZeros ledger = 0` — zero duplicate Schwartz–Zippel!
   - `circuitAirSatisfied_of_not_constraintFail`: `¬ ConstraintFail` on a compiled
     `lowerFullSystem` circuit directly implies `Aiur.MultiStarkBridge.CircuitAirSatisfied`!
   - `loweredSystemSatisfied_of_certifri_stark`: combines `¬ ConstraintFail` and
     `Cryptix.CertiFRI.Stark.Model.Balanced (allItems ...)` (`BatchLookupsBalancedTensor`) directly into
     `Aiur.MultiStarkBridge.LoweredSystemSatisfied`!
4. **Observed `ObsFn` Companion of `lowerFullSystem_checkDepthPlan_eval_segmented_goldilocks`:**
   - `lowerFullSystem_checkDepthPlan_obs_segmented_goldilocks`: delivers `prepared.ObsFn` +
     `CallsInROM` directly from `LoweredSystemSatisfied`, eliminating raw `(hinsp, hbal)`
     hypotheses in `Ix.Cert.Aggr.EndToEnd`.

Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`,
strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Cert.MultiStark

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger trimZeros)
open Aiur.Tiling.Bridge (checkChipEnables encode)
open Aiur.Tiling.Grouped (allChips circuitNames)
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open Polynomial

/-! ## 1. Soundness of Executable `checkCertiFriLookupsPlain` / `checkCertiFriPlainOk` -/

theorem certiFriNodeIsPlain_iff_plain {F : Type} (n : Cryptix.CertiFRI.Stark.Node F) :
    certiFriNodeIsPlain n = true ↔ n.Plain := by
  cases n with
  | var col =>
    simp only [certiFriNodeIsPlain, Cryptix.CertiFRI.Stark.Node.Plain, bne_iff_ne, ne_eq]
  | pub _ =>
    simp [certiFriNodeIsPlain, Cryptix.CertiFRI.Stark.Node.Plain]
  | const _ | isFirstRow | isLastRow | isTransition | add _ _ | sub _ _ | mul _ _ | neg _ =>
    simp [certiFriNodeIsPlain, Cryptix.CertiFRI.Stark.Node.Plain]

/-- Soundness of the Mathlib-free executable `checkCertiFriLookupsPlain` checker against
`Cryptix.CertiFRI.Stark.Circuit.LookupsPlain`. -/
theorem checkCertiFriLookupsPlain_sound {F : Type} {c : Cryptix.CertiFRI.Stark.Circuit F}
    (h : checkCertiFriLookupsPlain c = true) : c.LookupsPlain := by
  obtain ⟨k, _, hnodes, hlookups⟩ := checkCertiFriLookupsPlain_implies h
  exact ⟨k, fun i hi node hget => (certiFriNodeIsPlain_iff_plain node).mp (hnodes i hi node hget),
    hlookups⟩

/-- Soundness of the Mathlib-free executable `checkCertiFriPlainOk` checker against
`Cryptix.CertiFRI.Stark.Circuit.PlainOk`. -/
theorem checkCertiFriPlainOk_sound {F : Type} {c : Cryptix.CertiFRI.Stark.Circuit F}
    (h : checkCertiFriPlainOk c = true) : c.PlainOk := by
  obtain ⟨k, _, hnodes, hzeros, hlookups⟩ := checkCertiFriPlainOk_implies h
  exact ⟨k, fun i hi node hget => (certiFriNodeIsPlain_iff_plain node).mp (hnodes i hi node hget),
    hzeros, hlookups⟩

/-- Soundness of `checkCertiFriSystemLookupsPlain` across every circuit of a `Cryptix.CertiFRI.Stark.System`. -/
theorem checkCertiFriSystemLookupsPlain_sound {F D : Type} {sys : Cryptix.CertiFRI.Stark.System F D}
    (h : checkCertiFriSystemLookupsPlain sys = true) :
    ∀ c ∈ sys.circuits, c.LookupsPlain := by
  intro c hc
  exact checkCertiFriLookupsPlain_sound (Array.all_eq_true_iff_forall_mem.mp h c hc)

/-! ## 2. `SelectorFree` & `SelectorGated` Structure for `Aiur.MultiStarkSpec.AirExpr` -/

section SelectorStructure

/-- An `AirExpr F` containing no row selectors (`isFirstRow`, `isLastRow`, `isTransition`). -/
inductive _root_.Aiur.MultiStarkSpec.AirExpr.SelectorFree {F : Type} : AirExpr F → Prop where
  | const (c : F) : SelectorFree (.const c)
  | main (i : Nat) : SelectorFree (.main i)
  | mainNext (i : Nat) : SelectorFree (.mainNext i)
  | preprocessed (i : Nat) : SelectorFree (.preprocessed i)
  | add {a b : AirExpr F} : SelectorFree a → SelectorFree b → SelectorFree (.add a b)
  | sub {a b : AirExpr F} : SelectorFree a → SelectorFree b → SelectorFree (.sub a b)
  | mul {a b : AirExpr F} : SelectorFree a → SelectorFree b → SelectorFree (.mul a b)
  | neg {a : AirExpr F} : SelectorFree a → SelectorFree (.neg a)

/-- An `AirExpr F` whose vanishing on any row is invariant under arbitrary nonzero scaling
of the three trace-domain selectors (`isFirstRow`, `isLastRow`, `isTransition`). -/
inductive _root_.Aiur.MultiStarkSpec.AirExpr.SelectorGated {F : Type} : AirExpr F → Prop where
  | free {e : AirExpr F} : e.SelectorFree → SelectorGated e
  | first : SelectorGated .isFirstRow
  | last : SelectorGated .isLastRow
  | trans : SelectorGated .isTransition
  | mul {a b : AirExpr F} : SelectorGated a → SelectorGated b → SelectorGated (.mul a b)
  | neg {a : AirExpr F} : SelectorGated a → SelectorGated (.neg a)

theorem _root_.Aiur.MultiStarkSpec.AirExpr.SelectorFree.fold {F : Type} [Ring F] [DecidableEq F] {e : AirExpr F}
    (h : e.SelectorFree) : e.fold.SelectorFree := by
  induction h with
  | const c => exact .const c
  | main i => exact .main i
  | mainNext i => exact .mainNext i
  | preprocessed i => exact .preprocessed i
  | @add a b _ _ iha ihb =>
    unfold AirExpr.fold
    cases ha : a.fold <;> cases hb : b.fold <;> simp only [ha, hb] at iha ihb ⊢
    all_goals try exact .const _
    all_goals try (split_ifs; exact ihb; exact .add iha ihb)
    all_goals try (split_ifs; exact iha; exact .add iha ihb)
    all_goals exact .add iha ihb
  | @sub a b _ _ iha ihb =>
    unfold AirExpr.fold
    dsimp only
    split_ifs
    · exact .const 0
    · cases ha : a.fold <;> cases hb : b.fold <;> simp only [ha, hb] at iha ihb ⊢
      all_goals try exact .const _
      all_goals try (split_ifs; exact iha; exact .sub iha ihb)
      all_goals try (split_ifs; (cases ihb; assumption); exact .sub iha ihb)
      all_goals try (split_ifs; exact .neg ihb; exact .sub iha ihb)
      all_goals exact .sub iha ihb
  | @mul a b _ _ iha ihb =>
    unfold AirExpr.fold
    cases ha : a.fold <;> cases hb : b.fold <;> simp only [ha, hb] at iha ihb ⊢
    all_goals try exact .const _
    all_goals try (split_ifs; exact .const 0; exact ihb; exact .mul iha ihb)
    all_goals try (split_ifs; exact .const 0; exact iha; exact .mul iha ihb)
    all_goals exact .mul iha ihb
  | @neg a _ iha =>
    unfold AirExpr.fold
    cases ha : a.fold <;> simp only [ha] at iha ⊢
    · exact .const _
    case neg inner =>
      cases iha
      assumption
    all_goals exact .neg iha

theorem _root_.Aiur.MultiStarkSpec.AirExpr.SelectorGated.of_neg {F : Type} {e : AirExpr F}
    (h : (AirExpr.neg e).SelectorGated) : e.SelectorGated := by
  cases h with
  | free hf => cases hf with | neg hfe => exact .free hfe
  | neg hg => exact hg

theorem _root_.Aiur.MultiStarkSpec.AirExpr.SelectorGated.fold {F : Type} [Ring F] [DecidableEq F] {e : AirExpr F}
    (h : e.SelectorGated) : e.fold.SelectorGated := by
  induction h with
  | free hf => exact .free hf.fold
  | first => exact .first
  | last => exact .last
  | trans => exact .trans
  | @mul a b _ _ iha ihb =>
    unfold AirExpr.fold
    cases ha : a.fold <;> cases hb : b.fold <;> simp only [ha, hb] at iha ihb ⊢
    all_goals try exact .free (.const _)
    all_goals try (split_ifs; exact .free (.const 0); exact ihb; exact .mul iha ihb)
    all_goals try (split_ifs; exact .free (.const 0); exact iha; exact .mul iha ihb)
    all_goals exact .mul iha ihb
  | @neg a _ iha =>
    unfold AirExpr.fold
    cases ha : a.fold <;> simp only [ha] at iha ⊢
    · exact .free (.const _)
    case neg inner => exact iha.of_neg
    all_goals exact .neg iha

/-- `lowerPoly` always emits `SelectorFree` expressions. -/
theorem lowerPoly_selectorFree {F : Type} (p : Circuit.ArithExpr F) :
    (lowerPoly p).SelectorFree := by
  induction p with
  | const x => exact .const x
  | var i => exact .main i
  | add _ _ iha ihb => exact .add iha ihb
  | sub _ _ iha ihb => exact .sub iha ihb
  | mul _ _ iha ihb => exact .mul iha ihb

/-- `lowerPoly` of a lane-shifted arithmetic expression (`Vectorize.shiftExpr`) is `SelectorFree`. -/
theorem shiftExpr_selectorFree {F : Type} (off : Nat) (p : Circuit.ArithExpr F) :
    (lowerPoly (Vectorize.shiftExpr off p)).SelectorFree :=
  lowerPoly_selectorFree (Vectorize.shiftExpr off p)

/-- A `CircuitInput F` is selector-structured when every constraint is `SelectorGated`
and every lookup multiplicity and argument is `SelectorFree`. -/
def _root_.Aiur.MultiStarkSpec.CircuitInput.WellStructured {F : Type} (inp : CircuitInput F) : Prop :=
  (∀ e ∈ inp.constraints, e.SelectorGated) ∧
  (∀ l ∈ inp.lookups, l.multiplicity.SelectorFree ∧ ∀ a ∈ l.args, a.SelectorFree)

/-- A `CompiledCircuit F` is selector-structured when every constraint is `SelectorGated`
and every lookup multiplicity and argument is `SelectorFree`. -/
def _root_.Aiur.MultiStarkSpec.CompiledCircuit.WellStructured {F : Type} (c : CompiledCircuit F) : Prop :=
  (∀ e ∈ c.constraints, e.SelectorGated) ∧
  (∀ l ∈ c.lookups, l.multiplicity.SelectorFree ∧ ∀ a ∈ l.args, a.SelectorFree)

theorem compileRetune_wellStructured {F : Type} [Ring F] [DecidableEq F]
    {inp : CircuitInput F} (h : inp.WellStructured) (logBlowup extDegree : Nat) :
    (compileRetune logBlowup extDegree inp).WellStructured := by
  obtain ⟨hc, hl⟩ := h
  constructor
  · intro e he
    have hcons : (compileRetune logBlowup extDegree inp).constraints =
        ((inp.constraints.map AirExpr.fold).filter fun x => x != .const 0).dedup := by
      unfold compileRetune retune compileCircuit
      split <;> rfl
    rw [hcons, List.mem_dedup, List.mem_filter] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he.1
    exact (hc e₀ he₀).fold
  · intro l hmem
    have hperm : (compileRetune logBlowup extDegree inp).lookups.Perm inp.lookups := by
      simpa [compileRetune, compileCircuit] using
        (retune_lookups_perm (compileCircuit inp extDegree) (2 ^ logBlowup) extDegree).1
    exact hl l (hperm.subset hmem)

theorem lowerRomAccess_selectorFree {F : Type} [Field F] (cell : MemoryLookup F) :
    (lowerRomAccess cell).multiplicity.SelectorFree ∧
      ∀ a ∈ (lowerRomAccess cell).args, a.SelectorFree := by
  unfold lowerRomAccess AirLookup.push
  refine ⟨lowerPoly_selectorFree _, ?_⟩
  intro a ha
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ha
  rcases ha with (rfl | rfl | rfl) | ⟨w, _, rfl⟩
  · exact .const _
  · exact .const _
  · exact lowerPoly_selectorFree _
  · exact lowerPoly_selectorFree _

theorem lowerSingleChip_wellStructured {F : Type} [Field F]
    (callableId : String → Nat) (chip : Circuit.Chip F) (activationCol : Nat) :
    (lowerSingleChip callableId chip activationCol).WellStructured := by
  unfold lowerSingleChip
  constructor
  · intro e he
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨p, _, rfl⟩ | rfl
    · exact .free (lowerPoly_selectorFree p)
    · exact .free (.mul (.sub (.const _) (.main _)) (.main _))
  · intro l hl
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hl
    rcases hl with (rfl | ⟨s, _, rfl⟩) | ⟨cell, _, rfl⟩
    · refine ⟨.neg (.main _), fun a ha => ?_⟩
      simp only [AirLookup.pull, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at ha
      rcases ha with ((rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
      · exact .const _
      · exact .const _
      · exact .main _
      · exact lowerPoly_selectorFree _
    · refine ⟨lowerPoly_selectorFree _, fun a ha => ?_⟩
      simp only [AirLookup.push, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at ha
      rcases ha with ((rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
      · exact .const _
      · exact .const _
      · exact lowerPoly_selectorFree _
      · exact .main _
    · exact lowerRomAccess_selectorFree cell

theorem lowerVectorizedChip_wellStructured {F : Type} [Field F]
    (callableId : String → Nat) (chip : Circuit.Chip F) (activationCol K : Nat) :
    (Vectorize.lowerVectorizedChip callableId chip activationCol K).WellStructured := by
  unfold Vectorize.lowerVectorizedChip
  split_ifs
  · exact lowerSingleChip_wellStructured callableId chip activationCol
  · constructor
    · intro e he
      simp only [List.mem_append, List.mem_flatMap, List.mem_map] at he
      rcases he with ⟨_, _, p, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact .free (shiftExpr_selectorFree _ p)
      · exact .free (.mul (.sub (.const _) (.main _)) (.main _))
    · intro l hl
      simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hl
      rcases hl with (⟨_, _, rfl⟩ | ⟨_, _, s, _, rfl⟩) | ⟨_, _, cell, _, rfl⟩
      · refine ⟨.neg (.main _), fun a ha => ?_⟩
        simp only [AirLookup.pull, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at ha
        rcases ha with ((rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
        · exact .const _
        · exact .const _
        · exact .main _
        · exact shiftExpr_selectorFree _ _
      · refine ⟨shiftExpr_selectorFree _ _, fun a ha => ?_⟩
        simp only [AirLookup.push, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at ha
        rcases ha with ((rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
        · exact .const _
        · exact .const _
        · exact shiftExpr_selectorFree _ _
        · exact .main _
      · exact lowerRomAccess_selectorFree (Vectorize.shiftMemory _ cell)

theorem lowerGroupLayout_wellStructured {F : Type} [Field F] [DecidableEq F]
    (g : Grouping.Layout F) :
    (lowerGroupLayout g).WellStructured := by
  unfold lowerGroupLayout
  constructor
  · intro e he
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨p, _, rfl⟩ | rfl
    · exact .free (lowerPoly_selectorFree p)
    · exact .free (.mul (.sub (.const _) (lowerPoly_selectorFree _)) (.main _))
  · intro l hl
    simp only [List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨s, _, rfl⟩
    · refine ⟨.neg (.main _), fun a ha => ?_⟩
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
      exact lowerPoly_selectorFree p
    · refine ⟨lowerPoly_selectorFree _, fun a ha => ?_⟩
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
      exact lowerPoly_selectorFree p

private theorem lowerFixedTables_foldl_wellStructured {F : Type} [Field F] (height : Nat) :
    ∀ (ms : List (FixedMapMeta × Nat))
      (acc : Nat × List (Nat × Nat × Nat) × List (AirLookup F) × List (AirExpr F)),
      (∀ e ∈ acc.2.2.2, e.SelectorGated) →
      (∀ l ∈ acc.2.2.1, l.multiplicity.SelectorFree ∧ ∀ a ∈ l.args, a.SelectorFree) →
      let res := ms.foldl (fun (width, cols, lookups, constraints) (m, colIdx) =>
        let (width1, cols1, inOff) :=
          match cols.find? (fun (tid, _, _) => tid == m.inputTableId) with
          | some (_, start, _) => (width, cols, start)
          | none => (width + m.inputWidth, cols ++ [(m.inputTableId, width, m.inputWidth)], width)
        let (width2, cols2, outOff) :=
          match cols1.find? (fun (tid, _, _) => tid == m.outputTableId) with
          | some (_, start, _) => (width1, cols1, start)
          | none => (width1 + m.outputWidth, cols1 ++ [(m.outputTableId, width1, m.outputWidth)], width1)
        let prefixArgs : List (AirExpr F) :=
          [.const (callTag : F), .const (m.callableId : F)]
        let (args, constraints') :=
          if height == 0 then
            (prefixArgs ++ List.replicate (m.inputWidth + m.outputWidth) (.const (0 : F)),
              constraints ++ [.main colIdx])
          else
            let inArgs := (List.range m.inputWidth).map fun k => AirExpr.preprocessed (inOff + k)
            let outArgs := (List.range m.outputWidth).map fun k => AirExpr.preprocessed (outOff + k)
            (prefixArgs ++ inArgs ++ outArgs, constraints)
        (width2, cols2, lookups ++ [AirLookup.pull (.main colIdx) args], constraints')) acc
      (∀ e ∈ res.2.2.2, e.SelectorGated) ∧
      (∀ l ∈ res.2.2.1, l.multiplicity.SelectorFree ∧ ∀ a ∈ l.args, a.SelectorFree)
  | [], _, hc, hl => ⟨hc, hl⟩
  | (m, colIdx) :: ms, (width, cols, lookups, constraints), hc, hl => by
    simp only [List.foldl_cons]
    refine lowerFixedTables_foldl_wellStructured height ms _ ?_ ?_
    · intro e he
      dsimp only at he
      split_ifs at he
      · simp only [List.mem_append, List.mem_singleton] at he
        rcases he with h | rfl
        · exact hc e h
        · exact .free (.main colIdx)
      · exact hc e he
    · intro l hmem
      dsimp only at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h | rfl
      · exact hl l h
      · refine ⟨.neg (.main colIdx), fun a ha => ?_⟩
        dsimp only [AirLookup.pull] at ha
        split_ifs at ha
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_replicate] at ha
          rcases ha with (rfl | rfl) | ⟨_, rfl⟩ <;> exact .const _
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map] at ha
          rcases ha with ((rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
          · exact .const _
          · exact .const _
          · exact .preprocessed _
          · exact .preprocessed _

theorem lowerFixedTables_wellStructured {F : Type} [Field F]
    (maps : List FixedMapMeta) (logBlowup : Nat) :
    ∀ inp ∈ lowerFixedTables (F := F) maps logBlowup, inp.WellStructured := by
  intro inp hinp
  unfold lowerFixedTables at hinp
  obtain ⟨⟨inputName, realHeight, groupMaps⟩, _, rfl⟩ := List.mem_map.mp hinp
  exact lowerFixedTables_foldl_wellStructured (nextPow2 realHeight) groupMaps.zipIdx
    (1, [], [], []) (fun _ h => nomatch h) (fun _ h => nomatch h)

theorem lowerScalarRomCircuit_wellStructured {F : Type} [Field F]
    (payloadWidth : Nat) (segmented : Bool) :
    (lowerScalarRomCircuit (F := F) payloadWidth segmented).WellStructured := by
  unfold lowerScalarRomCircuit
  have hbaseC : ∀ e ∈ ([
      AirExpr.mul (.main 1) (.sub (.main 1) (.const (1 : F))),
      .mul (.main 0) (.sub (.const (1 : F)) (.main 1)),
      .mul (.mul .isTransition (.mainNext 1)) (.sub (.main 1) (.const (1 : F))),
      .mul (.mul .isTransition (.mainNext 1)) (.sub (.sub (.mainNext 2) (.main 2)) (.const (1 : F)))
    ] : List (AirExpr F)), e.SelectorGated := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact .free (.mul (.main 1) (.sub (.main 1) (.const 1)))
    · exact .free (.mul (.main 0) (.sub (.const 1) (.main 1)))
    · exact .mul (.mul .trans (.free (.mainNext 1))) (.free (.sub (.main 1) (.const 1)))
    · exact .mul (.mul .trans (.free (.mainNext 1)))
        (.free (.sub (.sub (.mainNext 2) (.main 2)) (.const 1)))
  have hbaseL : ∀ l ∈ ([AirLookup.pull (.main (F := F) 0)
      ([.const (romTag : F), .const (payloadWidth : F), .main 2] ++
        (List.range payloadWidth).map fun k => AirExpr.main (3 + k))] : List (AirLookup F)),
      l.multiplicity.SelectorFree ∧ ∀ a ∈ l.args, a.SelectorFree := by
    intro l hl
    simp only [List.mem_singleton] at hl; subst hl
    refine ⟨.neg (.main 0), fun a ha => ?_⟩
    simp only [AirLookup.pull, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at ha
    rcases ha with (rfl | rfl | rfl) | ⟨_, _, rfl⟩
    · exact .const _
    · exact .const _
    · exact .main _
    · exact .main _
  cases segmented
  · constructor
    · intro e he
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at he
      rcases he with h | rfl
      · exact hbaseC e h
      · exact .mul .first (.free (.main 2))
    · intro l hl
      simpa using hbaseL l hl
  · constructor
    · intro e he; simpa using hbaseC e he
    · intro l hl
      simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with h | rfl | rfl
      · exact hbaseL l (List.mem_singleton.mpr h)
      · refine ⟨.main 1, fun a ha => ?_⟩
        simp only [AirLookup.push, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact .const _
        · exact .const _
        · exact .main 2
      · refine ⟨.neg (.main 1), fun a ha => ?_⟩
        simp only [AirLookup.pull, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact .const _
        · exact .const _
        · exact .add (.main 2) (.const 1)

private theorem foldl_add_main_selectorFree {F : Type} (payloadWidth : Nat) :
    ∀ (xs : List Nat) (acc : AirExpr F), acc.SelectorFree →
      (xs.foldl (fun a i => AirExpr.add a (.main (vecActiveCol payloadWidth (i + 1)))) acc).SelectorFree
  | [], _, hacc => hacc
  | _ :: xs, _, hacc =>
    foldl_add_main_selectorFree payloadWidth xs _ (.add hacc (.main _))

theorem lowerKLaneRomCircuit_wellStructured {F : Type} [Field F]
    (payloadWidth lanes : Nat) (segmented : Bool) :
    (lowerKLaneRomCircuit (F := F) payloadWidth lanes segmented).WellStructured := by
  unfold lowerKLaneRomCircuit
  by_cases h1 : lanes ≤ 1
  · simp only [h1, ↓reduceIte]
    exact lowerScalarRomCircuit_wellStructured payloadWidth segmented
  · simp only [h1, ↓reduceIte]
    have hbaseC : ∀ e ∈ (
        ((List.range lanes).flatMap fun lane =>
          [AirExpr.mul (.main (vecActiveCol payloadWidth lane))
              (.sub (.main (vecActiveCol payloadWidth lane)) (.const (1 : F))),
           .mul (.main (vecCountCol payloadWidth lane))
              (.sub (.const (1 : F)) (.main (vecActiveCol payloadWidth lane)))]) ++
        ((List.range (lanes - 1)).map fun lane =>
          AirExpr.mul (.main (vecActiveCol payloadWidth (lane + 1)))
            (.sub (.const (1 : F)) (.main (vecActiveCol payloadWidth lane)))) ++
        [.mul (.mul .isTransition (.mainNext (vecActiveCol payloadWidth 0)))
            (.sub (.main (vecActiveCol payloadWidth (lanes - 1))) (.const (1 : F))),
         .mul (.mul .isTransition (.mainNext (vecActiveCol payloadWidth 0)))
            (.sub (.sub (.mainNext 0) (.main 0)) (.const (lanes : F)))] : List (AirExpr F)),
        e.SelectorGated := by
      intro e he
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at he
      rcases he with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩) | (rfl | rfl)
      · exact .free (.mul (.main _) (.sub (.main _) (.const _)))
      · exact .free (.mul (.main _) (.sub (.const _) (.main _)))
      · exact .free (.mul (.main _) (.sub (.const _) (.main _)))
      · exact .mul (.mul .trans (.free (.mainNext _))) (.free (.sub (.main _) (.const _)))
      · exact .mul (.mul .trans (.free (.mainNext _)))
          (.free (.sub (.sub (.mainNext _) (.main _)) (.const _)))
    have hromL : ∀ l ∈ ((List.range lanes).map fun (lane : Nat) =>
        let laneAddr : AirExpr F :=
          if lane == 0 then .main 0 else .add (.main 0) (.const (lane : F))
        AirLookup.pull (.main (vecCountCol payloadWidth lane))
          ([.const (romTag : F), .const (payloadWidth : F), laneAddr] ++
            (List.range payloadWidth).map fun k => AirExpr.main (vecPayloadCol payloadWidth lane k))),
        l.multiplicity.SelectorFree ∧ ∀ a ∈ l.args, a.SelectorFree := by
      intro l hl
      obtain ⟨lane, _, rfl⟩ := List.mem_map.mp hl
      refine ⟨.neg (.main _), fun a ha => ?_⟩
      simp only [AirLookup.pull, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at ha
      rcases ha with (rfl | rfl | rfl) | ⟨_, _, rfl⟩
      · exact .const _
      · exact .const _
      · split_ifs
        · exact .main 0
        · exact .add (.main 0) (.const _)
      · exact .main _
    cases segmented
    · constructor
      · intro e he
        dsimp only at he
        simp only [Bool.false_eq_true, ↓reduceIte] at he
        rw [List.mem_append, List.mem_singleton] at he
        rcases he with h | rfl
        · exact hbaseC e h
        · exact .mul .first (.free (.main 0))
      · intro l hl
        dsimp only at hl
        simp only [Bool.false_eq_true, ↓reduceIte] at hl
        exact hromL l hl
    · constructor
      · intro e he
        dsimp only at he
        simp only [↓reduceIte] at he
        exact hbaseC e he
      · intro l hl
        dsimp only at hl
        simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with h | rfl | rfl
        · exact hromL l h
        · refine ⟨.main _, fun a ha => ?_⟩
          simp only [AirLookup.push, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl
          · exact .const _
          · exact .const _
          · exact .main 0
        · refine ⟨.neg (.main _), fun a ha => ?_⟩
          simp only [AirLookup.pull, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl
          · exact .const _
          · exact .const _
          · exact .add (.main 0) (foldl_add_main_selectorFree payloadWidth _ _ (.main _))

theorem lowerRomCircuitsWithLayout_wellStructured {F : Type} [Field F]
    (widths : List Nat) (segmented : Bool) (layout : RomLayout) :
    ∀ inp ∈ lowerRomCircuitsWithLayout (F := F) widths segmented layout, inp.WellStructured := by
  cases layout with
  | scalar =>
    intro inp hinp
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hinp
    exact lowerScalarRomCircuit_wellStructured w segmented
  | vectorized =>
    intro inp hinp
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hinp
    exact lowerKLaneRomCircuit_wellStructured w (romLanes w) segmented

private theorem lowerPlanFunctionsOrdered_foldl_wellStructured {F : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id) :
    ∀ (chips : List (Circuit.Chip F)) (acc : List String × List (CircuitInput F)),
      (∀ inp ∈ acc.2, inp.WellStructured) →
      ∀ inp ∈ (chips.foldl (fun (emittedGroups, out) chip =>
        match plan.groups.find? fun p => p.checked.layout.members.any (·.name == chip.name) with
        | some p =>
            let gname := p.checked.layout.name
            if emittedGroups.contains gname then (emittedGroups, out)
            else (gname :: emittedGroups, out ++ [lowerGroupLayout p.checked.layout])
        | none =>
            (emittedGroups, out ++ [lowerSingleChip callableId (Activation.compile chip) chip.numVars]))
        acc).2, inp.WellStructured
  | [], _, hacc => hacc
  | chip :: chips, (emitted, out), hacc => by
    simp only [List.foldl_cons]
    refine lowerPlanFunctionsOrdered_foldl_wellStructured callableId plan chips _ ?_
    cases plan.groups.find? (fun p => p.checked.layout.members.any (·.name == chip.name)) with
    | some p =>
      dsimp only
      split_ifs
      · exact hacc
      · intro inp hinp
        simp only [List.mem_append, List.mem_singleton] at hinp
        rcases hinp with h | rfl
        · exact hacc inp h
        · exact lowerGroupLayout_wellStructured p.checked.layout
    | none =>
      intro inp hinp
      simp only [List.mem_append, List.mem_singleton] at hinp
      rcases hinp with h | rfl
      · exact hacc inp h
      · exact lowerSingleChip_wellStructured callableId (Activation.compile chip) chip.numVars

theorem lowerPlanFunctionsOrdered_wellStructured {F : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id) :
    ∀ inp ∈ lowerPlanFunctionsOrdered callableId plan, inp.WellStructured :=
  lowerPlanFunctionsOrdered_foldl_wellStructured callableId plan source.chips ([], [])
    (fun _ h => nomatch h)

/-- **Every circuit emitted by `lowerFullSystem` is selector-structured:**
every constraint is `SelectorGated` and every lookup multiplicity & argument is `SelectorFree`. -/
theorem lowerFullSystem_wellStructured {F : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat := goldilocksExtDegree)
    (romLayout : RomLayout := .vectorized) :
    ∀ c ∈ lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout,
      c.WellStructured := by
  intro c hc
  rw [lowerFullSystem_eq_map callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout] at hc
  obtain ⟨inp, hinp, rfl⟩ := List.mem_map.mp hc
  refine compileRetune_wellStructured ?_ logBlowup extDegree
  simp only [List.mem_append] at hinp
  rcases hinp with (hfn | htbl) | hrom
  · exact lowerPlanFunctionsOrdered_wellStructured callableId plan inp hfn
  · exact lowerFixedTables_wellStructured fixedMaps logBlowup inp htbl
  · exact lowerRomCircuitsWithLayout_wellStructured romWidths segmented romLayout inp hrom

private theorem lowerVectorizedPlanFunctionsOrdered_foldl_wellStructured {F : Type} [Field F]
    [DecidableEq F] {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : Vectorize.VectorizedPlan source id) :
    ∀ (chips : List (Circuit.Chip F)) (acc : List String × List (CircuitInput F)),
      (∀ inp ∈ acc.2, inp.WellStructured) →
      ∀ inp ∈ (chips.foldl (fun (emittedGroups, out) chip =>
        match vplan.base.groups.find? fun p => p.checked.layout.members.any (·.name == chip.name) with
        | some p =>
            let gname := p.checked.layout.name
            if emittedGroups.contains gname then (emittedGroups, out)
            else (gname :: emittedGroups, out ++ [lowerGroupLayout p.checked.layout])
        | none =>
            let k := vplan.lanesOf chip.name
            (emittedGroups,
              out ++ [Vectorize.lowerVectorizedChip callableId (Activation.compile chip) chip.numVars k]))
        acc).2, inp.WellStructured
  | [], _, hacc => hacc
  | chip :: chips, (emitted, out), hacc => by
    simp only [List.foldl_cons]
    refine lowerVectorizedPlanFunctionsOrdered_foldl_wellStructured callableId vplan chips _ ?_
    cases vplan.base.groups.find? (fun p => p.checked.layout.members.any (·.name == chip.name)) with
    | some p =>
      dsimp only
      split_ifs
      · exact hacc
      · intro inp hinp
        simp only [List.mem_append, List.mem_singleton] at hinp
        rcases hinp with h | rfl
        · exact hacc inp h
        · exact lowerGroupLayout_wellStructured p.checked.layout
    | none =>
      intro inp hinp
      simp only [List.mem_append, List.mem_singleton] at hinp
      rcases hinp with h | rfl
      · exact hacc inp h
      · exact lowerVectorizedChip_wellStructured callableId (Activation.compile chip) chip.numVars
          (vplan.lanesOf chip.name)

theorem lowerVectorizedPlanFunctionsOrdered_wellStructured {F : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : Vectorize.VectorizedPlan source id) :
    ∀ inp ∈ Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan, inp.WellStructured :=
  lowerVectorizedPlanFunctionsOrdered_foldl_wellStructured callableId vplan source.chips ([], [])
    (fun _ h => nomatch h)

/-- **Every circuit emitted by `lowerVectorizedFullSystem` is selector-structured:**
every constraint is `SelectorGated` and every lookup multiplicity & argument is `SelectorFree`. -/
theorem lowerVectorizedFullSystem_wellStructured {F : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : Vectorize.VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat := goldilocksExtDegree)
    (romLayout : RomLayout := .vectorized) :
    ∀ c ∈ Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup
      segmented extDegree romLayout,
      c.WellStructured := by
  intro c hc
  unfold Vectorize.lowerVectorizedFullSystem at hc
  dsimp only at hc
  obtain ⟨inp, hinp, rfl⟩ := List.mem_map.mp hc
  change (compileRetune logBlowup extDegree inp).WellStructured
  refine compileRetune_wellStructured ?_ logBlowup extDegree
  simp only [List.mem_append] at hinp
  rcases hinp with (hfn | htbl) | hrom
  · exact lowerVectorizedPlanFunctionsOrdered_wellStructured callableId vplan inp hfn
  · exact lowerFixedTables_wellStructured fixedMaps logBlowup inp htbl
  · exact lowerRomCircuitsWithLayout_wellStructured romWidths segmented romLayout inp hrom

/-- Map constants of an `AirExpr G` along `f : G → L` (e.g. base-to-extension embedding). -/
def _root_.Aiur.MultiStarkSpec.AirExpr.map {G L : Type} (f : G → L) : AirExpr G → AirExpr L
  | .const c => .const (f c)
  | .main i => .main i
  | .mainNext i => .mainNext i
  | .preprocessed i => .preprocessed i
  | .isFirstRow => .isFirstRow
  | .isLastRow => .isLastRow
  | .isTransition => .isTransition
  | .add a b => .add (a.map f) (b.map f)
  | .sub a b => .sub (a.map f) (b.map f)
  | .mul a b => .mul (a.map f) (b.map f)
  | .neg a => .neg (a.map f)

/-- Direct evaluation of a `SelectorFree` `AirExpr` over `embed : G →+* L`, ignoring selectors. -/
theorem _root_.Aiur.MultiStarkSpec.AirExpr.SelectorFree.eval_map_eq {G L : Type} [Ring G] [Ring L] (embed : G →+* L)
    (mainRow nextRow prepRow : Nat → G) (sF sL sT : L) (bF bL bT : G) :
    ∀ {e : AirExpr G}, e.SelectorFree →
      (e.map embed).eval (embed ∘ mainRow) (embed ∘ nextRow) (embed ∘ prepRow) sF sL sT =
        embed (e.eval mainRow nextRow prepRow bF bL bT)
  | _, .const _ => rfl
  | _, .main _ => rfl
  | _, .mainNext _ => rfl
  | _, .preprocessed _ => rfl
  | _, .add ha hb => by
    simp only [AirExpr.map, AirExpr.eval, map_add,
      ha.eval_map_eq embed mainRow nextRow prepRow sF sL sT bF bL bT,
      hb.eval_map_eq embed mainRow nextRow prepRow sF sL sT bF bL bT]
  | _, .sub ha hb => by
    simp only [AirExpr.map, AirExpr.eval, map_sub,
      ha.eval_map_eq embed mainRow nextRow prepRow sF sL sT bF bL bT,
      hb.eval_map_eq embed mainRow nextRow prepRow sF sL sT bF bL bT]
  | _, .mul ha hb => by
    simp only [AirExpr.map, AirExpr.eval, map_mul,
      ha.eval_map_eq embed mainRow nextRow prepRow sF sL sT bF bL bT,
      hb.eval_map_eq embed mainRow nextRow prepRow sF sL sT bF bL bT]
  | _, .neg ha => by
    simp only [AirExpr.map, AirExpr.eval, map_neg,
      ha.eval_map_eq embed mainRow nextRow prepRow sF sL sT bF bL bT]

/-- **Selector-Scaling Invariance (`AirExpr.SelectorGated.eval_map_zero_iff`):**
For any `SelectorGated` expression `e`, any ring hom `embed : G →+* L` between fields,
and any trace-domain selector values `(sF, sL, sT)` that vanish on the exact same rows as the
`0/1` indicators `(r = 0, r + 1 = n, r + 1 < n)`, `e.map embed` vanishes under `(sF, sL, sT)`
iff `e` vanishes under `CircuitTrace.evalExpr`! -/
theorem _root_.Aiur.MultiStarkSpec.AirExpr.SelectorGated.eval_map_zero_iff {G L : Type} [Field G] [Field L]
    (embed : G →+* L) (mainRow nextRow prepRow : Nat → G)
    {r n : Nat} {sF sL sT : L}
    (hsF : sF = 0 ↔ r ≠ 0)
    (hsL : sL = 0 ↔ r + 1 ≠ n)
    (hsT : sT = 0 ↔ ¬ (r + 1 < n)) :
    ∀ {e : AirExpr G}, e.SelectorGated →
      ((e.map embed).eval (embed ∘ mainRow) (embed ∘ nextRow) (embed ∘ prepRow) sF sL sT = 0 ↔
        e.eval mainRow nextRow prepRow
          (if r = 0 then 1 else 0) (if r + 1 = n then 1 else 0) (if r + 1 < n then 1 else 0) = 0)
  | _, .free hf => by
    rw [hf.eval_map_eq embed mainRow nextRow prepRow sF sL sT
      (if r = 0 then 1 else 0) (if r + 1 = n then 1 else 0) (if r + 1 < n then 1 else 0)]
    exact map_eq_zero_iff embed embed.injective
  | _, .first => by
    simp only [AirExpr.map, AirExpr.eval, hsF]
    split_ifs <;> simp [*]
  | _, .last => by
    simp only [AirExpr.map, AirExpr.eval, hsL]
    split_ifs <;> simp [*]
  | _, .trans => by
    simp only [AirExpr.map, AirExpr.eval, hsT]
    split_ifs <;> simp [*]
  | _, .mul ha hb => by
    simp only [AirExpr.map, AirExpr.eval, mul_eq_zero]
    rw [ha.eval_map_zero_iff embed mainRow nextRow prepRow hsF hsL hsT,
      hb.eval_map_zero_iff embed mainRow nextRow prepRow hsF hsL hsT]
  | _, .neg ha => by
    simp only [AirExpr.map, AirExpr.eval, neg_eq_zero]
    exact ha.eval_map_zero_iff embed mainRow nextRow prepRow hsF hsL hsT

end SelectorStructure

/-! ## 3. Graph Compiler (`CompiledCircuit` → `Cryptix.CertiFRI.Stark.Circuit`) & `sweep` Exactness -/

section GraphCompiler

/-- Emit an `AirExpr G` into a `Cryptix.CertiFRI.Stark.Node F` array, returning the extended array
and the node id of the root. Every emitted node is strictly `Cryptix.CertiFRI.Stark.Node.Plain`. -/
def emitAirExpr {F G : Type} (ofBase : G → F) (nodes : Array (Cryptix.CertiFRI.Stark.Node F)) :
    AirExpr G → Array (Cryptix.CertiFRI.Stark.Node F) × Nat
  | .const c => (nodes.push (.const (ofBase c)), nodes.size)
  | .main col => (nodes.push (.var ⟨.main, false, col⟩), nodes.size)
  | .mainNext col => (nodes.push (.var ⟨.main, true, col⟩), nodes.size)
  | .preprocessed col => (nodes.push (.var ⟨.preprocessed, false, col⟩), nodes.size)
  | .isFirstRow => (nodes.push .isFirstRow, nodes.size)
  | .isLastRow => (nodes.push .isLastRow, nodes.size)
  | .isTransition => (nodes.push .isTransition, nodes.size)
  | .add a b =>
    let (n1, ia) := emitAirExpr ofBase nodes a
    let (n2, ib) := emitAirExpr ofBase n1 b
    (n2.push (.add ia ib), n2.size)
  | .sub a b =>
    let (n1, ia) := emitAirExpr ofBase nodes a
    let (n2, ib) := emitAirExpr ofBase n1 b
    (n2.push (.sub ia ib), n2.size)
  | .mul a b =>
    let (n1, ia) := emitAirExpr ofBase nodes a
    let (n2, ib) := emitAirExpr ofBase n1 b
    (n2.push (.mul ia ib), n2.size)
  | .neg a =>
    let (n1, ia) := emitAirExpr ofBase nodes a
    (n1.push (.neg ia), n1.size)

/-- Emit a list of `AirExpr G` sequentially, preserving earlier node ids. -/
def emitAirExprList {F G : Type} (ofBase : G → F) (nodes : Array (Cryptix.CertiFRI.Stark.Node F)) :
    List (AirExpr G) → Array (Cryptix.CertiFRI.Stark.Node F) × Array Nat
  | [] => (nodes, #[])
  | e :: es =>
    let (n1, id) := emitAirExpr ofBase nodes e
    let (n2, ids) := emitAirExprList ofBase n1 es
    (n2, #[id] ++ ids)

/-- Emit all `AirLookup G`s into the lookup prefix of the graph. -/
def emitAirLookups {F G : Type} (ofBase : G → F) (nodes : Array (Cryptix.CertiFRI.Stark.Node F)) :
    List (AirLookup G) → Array (Cryptix.CertiFRI.Stark.Node F) × Array Cryptix.CertiFRI.Stark.Lookup
  | [] => (nodes, #[])
  | l :: ls =>
    let (n1, multId) := emitAirExpr ofBase nodes l.multiplicity
    let (n2, argIds) := emitAirExprList ofBase n1 l.args
    let (n3, rest) := emitAirLookups ofBase n2 ls
    (n3, #[⟨multId, argIds⟩] ++ rest)

/-- Compile an `Aiur.MultiStarkSpec.CompiledCircuit G` into an executable `Cryptix.CertiFRI.Stark.Circuit F`,
emitting all lookup expressions first (forming the plain lookup prefix) and all constraint
expressions next (as `graph.zeros`). -/
def compileToCertiFriCircuit {F G : Type} (ofBase : G → F) (c : CompiledCircuit G) :
    Cryptix.CertiFRI.Stark.Circuit F :=
  let (n1, lookups) := emitAirLookups ofBase #[] c.lookups
  let (n2, zeros) := emitAirExprList ofBase n1 c.constraints
  { graph := { nodes := n2, zeros := zeros, lookups := lookups }
    mainWidth := c.mainWidth
    preprocessedWidth := c.preprocessed.width
    preprocessedHeight := c.preprocessed.height
    stage2Width := c.stage2Width
    lookupGroupSize := c.lookupGroupSize
    constraintCount := c.constraintCount
    maxConstraintDegree := c.maxConstraintDegree }

/-- Prefix relation between node arrays: `a` is an initial segment of `b`. -/
def ArrayPrefix {α : Type} (a b : Array α) : Prop :=
  ∃ ext : Array α, b = a ++ ext

theorem ArrayPrefix.refl {α : Type} (a : Array α) : ArrayPrefix a a :=
  ⟨#[], by simp⟩

theorem ArrayPrefix.trans {α : Type} {a b c : Array α}
    (h1 : ArrayPrefix a b) (h2 : ArrayPrefix b c) : ArrayPrefix a c := by
  obtain ⟨e1, rfl⟩ := h1
  obtain ⟨e2, rfl⟩ := h2
  exact ⟨e1 ++ e2, by simp [Array.append_assoc]⟩

theorem ArrayPrefix.push {α : Type} (a : Array α) (x : α) : ArrayPrefix a (a.push x) :=
  ⟨#[x], by simp⟩

theorem ArrayPrefix.size_le {α : Type} {a b : Array α} (h : ArrayPrefix a b) :
    a.size ≤ b.size := by
  obtain ⟨ext, rfl⟩ := h
  simp

private theorem sweep_append {F R : Type} [CommRing R] (ι : F → R)
    (nodes ext : Array (Cryptix.CertiFRI.Stark.Node F)) (v : RowValues R) :
    sweep ι (nodes ++ ext) v =
      ext.foldl (fun buf node => buf.push (nodeVal ι v buf node)) (sweep ι nodes v) := by
  unfold sweep
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_append, List.foldl_append]

private theorem getD_foldl_push_lt {α β : Type} (g : Array β → α → β) (d : β) :
    ∀ (l : List α) (buf : Array β) {i : Nat}, i < buf.size →
      (l.foldl (fun b x => b.push (g b x)) buf).getD i d = buf.getD i d
  | [], _, _, _ => rfl
  | x :: l, buf, i, hi => by
    rw [List.foldl_cons, getD_foldl_push_lt g d l (buf.push (g buf x))
      (by rw [Array.size_push]; omega)]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]

theorem getD_sweep_prefix {F R : Type} [CommRing R] (ι : F → R)
    {a b : Array (Cryptix.CertiFRI.Stark.Node F)} (h : ArrayPrefix a b) (v : RowValues R)
    {i : Nat} (hi : i < a.size) :
    (sweep ι b v).getD i 0 = (sweep ι a v).getD i 0 := by
  obtain ⟨ext, rfl⟩ := h
  rw [sweep_append, ← Array.foldl_toList]
  exact getD_foldl_push_lt _ 0 ext.toList (sweep ι a v) (by rw [size_sweep]; exact hi)

theorem getD_sweep_push_size {F R : Type} [CommRing R] (ι : F → R)
    (a : Array (Cryptix.CertiFRI.Stark.Node F)) (node : Cryptix.CertiFRI.Stark.Node F) (v : RowValues R) :
    (sweep ι (a.push node) v).getD a.size 0 = nodeVal ι v (sweep ι a v) node := by
  have hpush : a.push node = a ++ #[node] := by simp
  rw [hpush, sweep_append]
  change ((sweep ι a v).push (nodeVal ι v (sweep ι a v) node)).getD a.size 0 = _
  simp only [Array.getD_eq_getD_getElem?, ← size_sweep ι a v, Array.getElem?_push_size,
    Option.getD_some]

private theorem allPlain_push {F : Type} {a : Array (Cryptix.CertiFRI.Stark.Node F)}
    {node : Cryptix.CertiFRI.Stark.Node F}
    (ha : ∀ i < a.size, ∀ n, a[i]? = some n → certiFriNodeIsPlain n = true)
    (hn : certiFriNodeIsPlain node = true) :
    ∀ i < (a.push node).size, ∀ n, (a.push node)[i]? = some n → certiFriNodeIsPlain n = true := by
  intro i hi n hget
  rw [Array.size_push] at hi
  by_cases hlt : i < a.size
  · rw [Array.getElem?_push_lt hlt] at hget
    exact ha i hlt n (by simpa [Array.getElem?_eq_getElem hlt] using hget)
  · have heq : i = a.size := by omega
    subst heq
    rw [Array.getElem?_push_size, Option.some.injEq] at hget
    subst hget
    exact hn

theorem emitAirExpr_spec {F G : Type} (ofBase : G → F) :
    ∀ (e : AirExpr G) (nodes : Array (Cryptix.CertiFRI.Stark.Node F)),
      (∀ i < nodes.size, ∀ n, nodes[i]? = some n → certiFriNodeIsPlain n = true) →
      let res := emitAirExpr ofBase nodes e
      ArrayPrefix nodes res.1 ∧
      res.2 < res.1.size ∧
      (∀ i < res.1.size, ∀ n, res.1[i]? = some n → certiFriNodeIsPlain n = true)
  | .const c, nodes, hplain =>
    ⟨ArrayPrefix.push nodes _, by simp [emitAirExpr], allPlain_push hplain rfl⟩
  | .main col, nodes, hplain =>
    ⟨ArrayPrefix.push nodes _, by simp [emitAirExpr], allPlain_push hplain rfl⟩
  | .mainNext col, nodes, hplain =>
    ⟨ArrayPrefix.push nodes _, by simp [emitAirExpr], allPlain_push hplain rfl⟩
  | .preprocessed col, nodes, hplain =>
    ⟨ArrayPrefix.push nodes _, by simp [emitAirExpr], allPlain_push hplain rfl⟩
  | .isFirstRow, nodes, hplain =>
    ⟨ArrayPrefix.push nodes _, by simp [emitAirExpr], allPlain_push hplain rfl⟩
  | .isLastRow, nodes, hplain =>
    ⟨ArrayPrefix.push nodes _, by simp [emitAirExpr], allPlain_push hplain rfl⟩
  | .isTransition, nodes, hplain =>
    ⟨ArrayPrefix.push nodes _, by simp [emitAirExpr], allPlain_push hplain rfl⟩
  | .add a b, nodes, hplain => by
    have ha := emitAirExpr_spec ofBase a nodes hplain
    have hb := emitAirExpr_spec ofBase b (emitAirExpr ofBase nodes a).1 ha.2.2
    refine ⟨(ha.1.trans hb.1).trans (ArrayPrefix.push _ _), by simp [emitAirExpr],
      allPlain_push hb.2.2 rfl⟩
  | .sub a b, nodes, hplain => by
    have ha := emitAirExpr_spec ofBase a nodes hplain
    have hb := emitAirExpr_spec ofBase b (emitAirExpr ofBase nodes a).1 ha.2.2
    refine ⟨(ha.1.trans hb.1).trans (ArrayPrefix.push _ _), by simp [emitAirExpr],
      allPlain_push hb.2.2 rfl⟩
  | .mul a b, nodes, hplain => by
    have ha := emitAirExpr_spec ofBase a nodes hplain
    have hb := emitAirExpr_spec ofBase b (emitAirExpr ofBase nodes a).1 ha.2.2
    refine ⟨(ha.1.trans hb.1).trans (ArrayPrefix.push _ _), by simp [emitAirExpr],
      allPlain_push hb.2.2 rfl⟩
  | .neg a, nodes, hplain => by
    have ha := emitAirExpr_spec ofBase a nodes hplain
    refine ⟨ha.1.trans (ArrayPrefix.push _ _), by simp [emitAirExpr],
      allPlain_push ha.2.2 rfl⟩

theorem emitAirExprList_spec {F G : Type} (ofBase : G → F) :
    ∀ (es : List (AirExpr G)) (nodes : Array (Cryptix.CertiFRI.Stark.Node F)),
      (∀ i < nodes.size, ∀ n, nodes[i]? = some n → certiFriNodeIsPlain n = true) →
      let res := emitAirExprList ofBase nodes es
      ArrayPrefix nodes res.1 ∧
      res.2.size = es.length ∧
      (∀ id ∈ res.2, id < res.1.size) ∧
      (∀ i < res.1.size, ∀ n, res.1[i]? = some n → certiFriNodeIsPlain n = true)
  | [], nodes, hplain =>
    ⟨ArrayPrefix.refl nodes, rfl, fun _ h => by simp [emitAirExprList] at h, hplain⟩
  | e :: es, nodes, hplain => by
    have he := emitAirExpr_spec ofBase e nodes hplain
    have hrest := emitAirExprList_spec ofBase es (emitAirExpr ofBase nodes e).1 he.2.2
    refine ⟨he.1.trans hrest.1, ?_, ?_, hrest.2.2.2⟩
    · simp [emitAirExprList, hrest.2.1]; omega
    · intro id hid
      simp only [emitAirExprList, Array.mem_append, List.mem_toArray, List.mem_singleton] at hid
      rcases hid with rfl | hmem
      · exact Nat.lt_of_lt_of_le he.2.1 hrest.1.size_le
      · exact hrest.2.2.1 id hmem

theorem emitAirLookups_spec {F G : Type} (ofBase : G → F) :
    ∀ (ls : List (AirLookup G)) (nodes : Array (Cryptix.CertiFRI.Stark.Node F)),
      (∀ i < nodes.size, ∀ n, nodes[i]? = some n → certiFriNodeIsPlain n = true) →
      let res := emitAirLookups ofBase nodes ls
      ArrayPrefix nodes res.1 ∧
      res.2.size = ls.length ∧
      (∀ lk ∈ res.2, lk.multiplicity < res.1.size ∧ ∀ a ∈ lk.args, a < res.1.size) ∧
      (∀ i < res.1.size, ∀ n, res.1[i]? = some n → certiFriNodeIsPlain n = true)
  | [], nodes, hplain =>
    ⟨ArrayPrefix.refl nodes, rfl, fun _ h => by simp [emitAirLookups] at h, hplain⟩
  | l :: ls, nodes, hplain => by
    have hm := emitAirExpr_spec ofBase l.multiplicity nodes hplain
    have ha := emitAirExprList_spec ofBase l.args (emitAirExpr ofBase nodes l.multiplicity).1 hm.2.2
    have hr := emitAirLookups_spec ofBase ls
      (emitAirExprList ofBase (emitAirExpr ofBase nodes l.multiplicity).1 l.args).1 ha.2.2.2
    refine ⟨(hm.1.trans ha.1).trans hr.1, ?_, ?_, hr.2.2.2⟩
    · simp [emitAirLookups, hr.2.1]; omega
    · intro lk hlk
      simp only [emitAirLookups, Array.mem_append, List.mem_toArray, List.mem_singleton] at hlk
      rcases hlk with rfl | hmem
      · refine ⟨Nat.lt_of_lt_of_le hm.2.1 (ha.1.trans hr.1).size_le, fun a ha' => ?_⟩
        exact Nat.lt_of_lt_of_le (ha.2.2.1 a ha') hr.1.size_le
      · exact hr.2.2.1 lk hmem

/-- Every `CompiledCircuit` compiled to `Cryptix.CertiFRI.Stark.Circuit` passes the executable
`checkCertiFriPlainOk` and `checkCertiFriLookupsPlain` checkers! -/
theorem compileToCertiFriCircuit_checkPlainOk {F G : Type} (ofBase : G → F)
    (c : CompiledCircuit G) :
    checkCertiFriPlainOk (compileToCertiFriCircuit ofBase c) = true := by
  have hl := emitAirLookups_spec ofBase c.lookups #[] (fun _ h => absurd h (Nat.not_lt_zero _))
  have hz := emitAirExprList_spec ofBase c.constraints (emitAirLookups ofBase #[] c.lookups).1 hl.2.2.2
  have hk : certiFriPlainPrefixLen (compileToCertiFriCircuit ofBase c).graph.nodes =
      (compileToCertiFriCircuit ofBase c).graph.nodes.size :=
    certiFriPlainPrefixLen_eq_size_of_all _ hz.2.2.2
  unfold checkCertiFriPlainOk
  rw [hk, Bool.and_eq_true]
  constructor
  · rw [Array.all_eq_true_iff_forall_mem]
    intro z hmem
    exact decide_eq_true (hz.2.2.1 z hmem)
  · rw [Array.all_eq_true_iff_forall_mem]
    intro lk hmem
    obtain ⟨hm, hargs⟩ := hl.2.2.1 lk hmem
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨Nat.lt_of_lt_of_le hm hz.1.size_le, ?_⟩
    rw [Array.all_eq_true_iff_forall_mem]
    intro a ha
    exact decide_eq_true (Nat.lt_of_lt_of_le (hargs a ha) hz.1.size_le)

theorem compileToCertiFriCircuit_checkLookupsPlain {F G : Type} (ofBase : G → F)
    (c : CompiledCircuit G) :
    checkCertiFriLookupsPlain (compileToCertiFriCircuit ofBase c) = true := by
  have h := compileToCertiFriCircuit_checkPlainOk ofBase c
  unfold checkCertiFriPlainOk at h
  rw [Bool.and_eq_true] at h
  exact h.2

/-- **Every circuit emitted by `Aiur.MultiStarkSpec.lowerFullSystem` compiles to a
`Cryptix.CertiFRI.Stark.Circuit` satisfying `checkCertiFriPlainOk`, `checkCertiFriLookupsPlain`,
`Circuit.PlainOk`, `Circuit.LookupsPlain`, and `Circuit.ZerosPlain`!** -/
theorem lowerFullSystem_certiFri_plainOk {F G : Type} [Field G] [DecidableEq G]
    (ofBase : G → F) {source : Circuit.System G} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat := goldilocksExtDegree)
    (romLayout : RomLayout := .vectorized) :
    ∀ c ∈ (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout).map
      (compileToCertiFriCircuit ofBase),
      checkCertiFriPlainOk c = true ∧ checkCertiFriLookupsPlain c = true ∧
      c.PlainOk ∧ c.LookupsPlain ∧ c.ZerosPlain := by
  intro c hc
  obtain ⟨cc, _, rfl⟩ := List.mem_map.mp hc
  have hpo := compileToCertiFriCircuit_checkPlainOk ofBase cc
  have hlp := compileToCertiFriCircuit_checkLookupsPlain ofBase cc
  have hPO := checkCertiFriPlainOk_sound hpo
  exact ⟨hpo, hlp, hPO, hPO.lookupsPlain, hPO.zerosPlain⟩

theorem emitAirExpr_prefix_id {F G : Type} (ofBase : G → F) :
    ∀ (e : AirExpr G) (nodes : Array (Cryptix.CertiFRI.Stark.Node F)),
      ArrayPrefix nodes (emitAirExpr ofBase nodes e).1 ∧
      (emitAirExpr ofBase nodes e).2 < (emitAirExpr ofBase nodes e).1.size
  | .const _, nodes => ⟨ArrayPrefix.push nodes _, by simp [emitAirExpr]⟩
  | .main _, nodes => ⟨ArrayPrefix.push nodes _, by simp [emitAirExpr]⟩
  | .mainNext _, nodes => ⟨ArrayPrefix.push nodes _, by simp [emitAirExpr]⟩
  | .preprocessed _, nodes => ⟨ArrayPrefix.push nodes _, by simp [emitAirExpr]⟩
  | .isFirstRow, nodes => ⟨ArrayPrefix.push nodes _, by simp [emitAirExpr]⟩
  | .isLastRow, nodes => ⟨ArrayPrefix.push nodes _, by simp [emitAirExpr]⟩
  | .isTransition, nodes => ⟨ArrayPrefix.push nodes _, by simp [emitAirExpr]⟩
  | .add a b, nodes => by
    have ha := emitAirExpr_prefix_id ofBase a nodes
    have hb := emitAirExpr_prefix_id ofBase b (emitAirExpr ofBase nodes a).1
    exact ⟨(ha.1.trans hb.1).trans (ArrayPrefix.push _ _), by simp [emitAirExpr]⟩
  | .sub a b, nodes => by
    have ha := emitAirExpr_prefix_id ofBase a nodes
    have hb := emitAirExpr_prefix_id ofBase b (emitAirExpr ofBase nodes a).1
    exact ⟨(ha.1.trans hb.1).trans (ArrayPrefix.push _ _), by simp [emitAirExpr]⟩
  | .mul a b, nodes => by
    have ha := emitAirExpr_prefix_id ofBase a nodes
    have hb := emitAirExpr_prefix_id ofBase b (emitAirExpr ofBase nodes a).1
    exact ⟨(ha.1.trans hb.1).trans (ArrayPrefix.push _ _), by simp [emitAirExpr]⟩
  | .neg a, nodes => by
    have ha := emitAirExpr_prefix_id ofBase a nodes
    exact ⟨ha.1.trans (ArrayPrefix.push _ _), by simp [emitAirExpr]⟩

theorem emitAirExprList_prefix_ids {F G : Type} (ofBase : G → F) :
    ∀ (es : List (AirExpr G)) (nodes : Array (Cryptix.CertiFRI.Stark.Node F)),
      ArrayPrefix nodes (emitAirExprList ofBase nodes es).1 ∧
      (∀ id ∈ (emitAirExprList ofBase nodes es).2, id < (emitAirExprList ofBase nodes es).1.size)
  | [], nodes => ⟨ArrayPrefix.refl nodes, fun _ h => by simp [emitAirExprList] at h⟩
  | e :: es, nodes => by
    have he := emitAirExpr_prefix_id ofBase e nodes
    have hrest := emitAirExprList_prefix_ids ofBase es (emitAirExpr ofBase nodes e).1
    refine ⟨he.1.trans hrest.1, fun id hid => ?_⟩
    simp only [emitAirExprList, Array.mem_append, List.mem_toArray, List.mem_singleton] at hid
    rcases hid with rfl | hm
    · exact Nat.lt_of_lt_of_le he.2 hrest.1.size_le
    · exact hrest.2 id hm

/-- **Exact `sweep` evaluation for `emitAirExpr`:**
Evaluating `Cryptix.CertiFRI.Stark.Model.sweep` on the nodes emitted by `emitAirExpr ofBase nodes e`
yields the exact `AirExpr.eval` of `e.map embed` on `v`! -/
theorem sweep_emitAirExpr {F G R : Type} [CommRing G] [CommRing R] (ofBase : G → F) (ι : F → R)
    (embed : G →+* R) (hι : ∀ x : G, ι (ofBase x) = embed x) (v : RowValues R) :
    ∀ (e : AirExpr G) (nodes : Array (Cryptix.CertiFRI.Stark.Node F)),
      (sweep ι (emitAirExpr ofBase nodes e).1 v).getD (emitAirExpr ofBase nodes e).2 0 =
        (e.map embed).eval (fun j => v.main.getD j 0) (fun j => v.mainNext.getD j 0)
          (fun j => v.preprocessed.getD j 0) v.isFirstRow v.isLastRow v.isTransition
  | .const c, nodes => by
    simp only [emitAirExpr, getD_sweep_push_size, nodeVal, AirExpr.map, AirExpr.eval, hι]
  | .main col, nodes => by
    simp only [emitAirExpr, getD_sweep_push_size, nodeVal, varVal, AirExpr.map, AirExpr.eval]
  | .mainNext col, nodes => by
    simp only [emitAirExpr, getD_sweep_push_size, nodeVal, varVal, AirExpr.map, AirExpr.eval]
  | .preprocessed col, nodes => by
    simp only [emitAirExpr, getD_sweep_push_size, nodeVal, varVal, AirExpr.map, AirExpr.eval]
  | .isFirstRow, nodes => by
    simp only [emitAirExpr, getD_sweep_push_size, nodeVal, AirExpr.map, AirExpr.eval]
  | .isLastRow, nodes => by
    simp only [emitAirExpr, getD_sweep_push_size, nodeVal, AirExpr.map, AirExpr.eval]
  | .isTransition, nodes => by
    simp only [emitAirExpr, getD_sweep_push_size, nodeVal, AirExpr.map, AirExpr.eval]
  | .add a b, nodes => by
    have ha := emitAirExpr_prefix_id ofBase a nodes
    have hb := emitAirExpr_prefix_id ofBase b (emitAirExpr ofBase nodes a).1
    simp only [emitAirExpr, getD_sweep_push_size, nodeVal, AirExpr.map, AirExpr.eval]
    rw [getD_sweep_prefix ι hb.1 v ha.2, sweep_emitAirExpr ofBase ι embed hι v a nodes,
      sweep_emitAirExpr ofBase ι embed hι v b (emitAirExpr ofBase nodes a).1]
  | .sub a b, nodes => by
    have ha := emitAirExpr_prefix_id ofBase a nodes
    have hb := emitAirExpr_prefix_id ofBase b (emitAirExpr ofBase nodes a).1
    simp only [emitAirExpr, getD_sweep_push_size, nodeVal, AirExpr.map, AirExpr.eval]
    rw [getD_sweep_prefix ι hb.1 v ha.2, sweep_emitAirExpr ofBase ι embed hι v a nodes,
      sweep_emitAirExpr ofBase ι embed hι v b (emitAirExpr ofBase nodes a).1]
  | .mul a b, nodes => by
    have ha := emitAirExpr_prefix_id ofBase a nodes
    have hb := emitAirExpr_prefix_id ofBase b (emitAirExpr ofBase nodes a).1
    simp only [emitAirExpr, getD_sweep_push_size, nodeVal, AirExpr.map, AirExpr.eval]
    rw [getD_sweep_prefix ι hb.1 v ha.2, sweep_emitAirExpr ofBase ι embed hι v a nodes,
      sweep_emitAirExpr ofBase ι embed hι v b (emitAirExpr ofBase nodes a).1]
  | .neg a, nodes => by
    simp only [emitAirExpr, getD_sweep_push_size, nodeVal, AirExpr.map, AirExpr.eval]
    rw [sweep_emitAirExpr ofBase ι embed hι v a nodes]

/-- Exact `sweep` evaluation for every expression in `emitAirExprList`. -/
theorem sweep_emitAirExprList {F G R : Type} [CommRing G] [CommRing R] (ofBase : G → F) (ι : F → R)
    (embed : G →+* R) (hι : ∀ x : G, ι (ofBase x) = embed x) (v : RowValues R) :
    ∀ (es : List (AirExpr G)) (nodes : Array (Cryptix.CertiFRI.Stark.Node F)),
      (emitAirExprList ofBase nodes es).2.toList.map
          (fun id => (sweep ι (emitAirExprList ofBase nodes es).1 v).getD id 0) =
        es.map fun e => (e.map embed).eval (fun j => v.main.getD j 0) (fun j => v.mainNext.getD j 0)
          (fun j => v.preprocessed.getD j 0) v.isFirstRow v.isLastRow v.isTransition
  | [], nodes => by simp [emitAirExprList]
  | e :: es, nodes => by
    have he := emitAirExpr_prefix_id ofBase e nodes
    have hrest := emitAirExprList_prefix_ids ofBase es (emitAirExpr ofBase nodes e).1
    simp only [emitAirExprList, Array.toList_append, List.cons_append, List.nil_append,
      List.map_cons, List.cons.injEq]
    refine ⟨?_, sweep_emitAirExprList ofBase ι embed hι v es (emitAirExpr ofBase nodes e).1⟩
    rw [getD_sweep_prefix ι hrest.1 v he.2, sweep_emitAirExpr ofBase ι embed hι v e nodes]

theorem emitAirLookups_prefix {F G : Type} (ofBase : G → F) :
    ∀ (ls : List (AirLookup G)) (nodes : Array (Cryptix.CertiFRI.Stark.Node F)),
      ArrayPrefix nodes (emitAirLookups ofBase nodes ls).1 ∧
      ∀ lk ∈ (emitAirLookups ofBase nodes ls).2,
        lk.multiplicity < (emitAirLookups ofBase nodes ls).1.size ∧
        ∀ a ∈ lk.args, a < (emitAirLookups ofBase nodes ls).1.size
  | [], nodes => ⟨ArrayPrefix.refl nodes, fun _ h => by simp [emitAirLookups] at h⟩
  | l :: ls, nodes => by
    have hm := emitAirExpr_prefix_id ofBase l.multiplicity nodes
    have ha := emitAirExprList_prefix_ids ofBase l.args (emitAirExpr ofBase nodes l.multiplicity).1
    have hr := emitAirLookups_prefix ofBase ls
      (emitAirExprList ofBase (emitAirExpr ofBase nodes l.multiplicity).1 l.args).1
    refine ⟨(hm.1.trans ha.1).trans hr.1, fun lk hlk => ?_⟩
    simp only [emitAirLookups, Array.mem_append, List.mem_toArray, List.mem_singleton] at hlk
    rcases hlk with rfl | hmem
    · refine ⟨Nat.lt_of_lt_of_le hm.2 (ha.1.trans hr.1).size_le, fun a ha' => ?_⟩
      exact Nat.lt_of_lt_of_le (ha.2 a ha') hr.1.size_le
    · exact hr.2 lk hmem

/-- Exact `sweep` evaluation for every lookup in `emitAirLookups`. -/
theorem sweep_emitAirLookups {F G R : Type} [CommRing G] [CommRing R] (ofBase : G → F) (ι : F → R)
    (embed : G →+* R) (hι : ∀ x : G, ι (ofBase x) = embed x) (v : RowValues R) :
    ∀ (ls : List (AirLookup G)) (nodes : Array (Cryptix.CertiFRI.Stark.Node F)),
      (emitAirLookups ofBase nodes ls).2.toList.map
          (fun lk => ((sweep ι (emitAirLookups ofBase nodes ls).1 v).getD lk.multiplicity 0,
            lk.args.toList.map fun a => (sweep ι (emitAirLookups ofBase nodes ls).1 v).getD a 0)) =
        ls.map fun l =>
          ((l.multiplicity.map embed).eval (fun j => v.main.getD j 0) (fun j => v.mainNext.getD j 0)
              (fun j => v.preprocessed.getD j 0) v.isFirstRow v.isLastRow v.isTransition,
           l.args.map fun a => (a.map embed).eval (fun j => v.main.getD j 0) (fun j => v.mainNext.getD j 0)
              (fun j => v.preprocessed.getD j 0) v.isFirstRow v.isLastRow v.isTransition)
  | [], nodes => by simp [emitAirLookups]
  | l :: ls, nodes => by
    have hm := emitAirExpr_prefix_id ofBase l.multiplicity nodes
    have ha := emitAirExprList_prefix_ids ofBase l.args (emitAirExpr ofBase nodes l.multiplicity).1
    have hr := emitAirLookups_prefix ofBase ls
      (emitAirExprList ofBase (emitAirExpr ofBase nodes l.multiplicity).1 l.args).1
    simp only [emitAirLookups, Array.toList_append, List.cons_append, List.nil_append,
      List.map_cons, List.cons.injEq]
    refine ⟨?_, sweep_emitAirLookups ofBase ι embed hι v ls
      (emitAirExprList ofBase (emitAirExpr ofBase nodes l.multiplicity).1 l.args).1⟩
    refine Prod.ext ?_ ?_
    · rw [getD_sweep_prefix ι (ha.1.trans hr.1) v hm.2,
        sweep_emitAirExpr ofBase ι embed hι v l.multiplicity nodes]
    · have hcongr : (emitAirExprList ofBase (emitAirExpr ofBase nodes l.multiplicity).1 l.args).2.toList.map
          (fun a => (sweep ι (emitAirLookups ofBase
            (emitAirExprList ofBase (emitAirExpr ofBase nodes l.multiplicity).1 l.args).1 ls).1 v).getD a 0) =
          (emitAirExprList ofBase (emitAirExpr ofBase nodes l.multiplicity).1 l.args).2.toList.map
          (fun a => (sweep ι (emitAirExprList ofBase (emitAirExpr ofBase nodes l.multiplicity).1 l.args).1 v).getD a 0) := by
        apply List.map_congr_left
        intro a ha'
        exact getD_sweep_prefix ι hr.1 v (ha.2 a (Array.mem_toList_iff.mp ha'))
      rw [hcongr]
      exact sweep_emitAirExprList ofBase ι embed hι v l.args (emitAirExpr ofBase nodes l.multiplicity).1

/-- Exact `sweep` evaluation of all `zeros` on a compiled `Cryptix.CertiFRI.Stark.Circuit`. -/
theorem sweep_compileToCertiFriCircuit_zeros {F G R : Type} [CommRing G] [CommRing R] (ofBase : G → F)
    (ι : F → R) (embed : G →+* R) (hι : ∀ x : G, ι (ofBase x) = embed x)
    (c : CompiledCircuit G) (v : RowValues R) :
    (compileToCertiFriCircuit ofBase c).graph.zeros.toList.map
        (fun z => (sweep ι (compileToCertiFriCircuit ofBase c).graph.nodes v).getD z 0) =
      c.constraints.map fun e => (e.map embed).eval (fun j => v.main.getD j 0)
        (fun j => v.mainNext.getD j 0) (fun j => v.preprocessed.getD j 0)
        v.isFirstRow v.isLastRow v.isTransition :=
  sweep_emitAirExprList ofBase ι embed hι v c.constraints (emitAirLookups ofBase #[] c.lookups).1

/-- Exact `sweep` evaluation of all `lookups` on a compiled `Cryptix.CertiFRI.Stark.Circuit`. -/
theorem sweep_compileToCertiFriCircuit_lookups {F G R : Type} [CommRing G] [CommRing R] (ofBase : G → F)
    (ι : F → R) (embed : G →+* R) (hι : ∀ x : G, ι (ofBase x) = embed x)
    (c : CompiledCircuit G) (v : RowValues R) :
    (compileToCertiFriCircuit ofBase c).graph.lookups.toList.map
        (fun lk => ((sweep ι (compileToCertiFriCircuit ofBase c).graph.nodes v).getD lk.multiplicity 0,
          lk.args.toList.map fun a => (sweep ι (compileToCertiFriCircuit ofBase c).graph.nodes v).getD a 0)) =
      c.lookups.map fun l =>
        ((l.multiplicity.map embed).eval (fun j => v.main.getD j 0) (fun j => v.mainNext.getD j 0)
            (fun j => v.preprocessed.getD j 0) v.isFirstRow v.isLastRow v.isTransition,
         l.args.map fun a => (a.map embed).eval (fun j => v.main.getD j 0) (fun j => v.mainNext.getD j 0)
            (fun j => v.preprocessed.getD j 0) v.isFirstRow v.isLastRow v.isTransition) := by
  have hl := emitAirLookups_prefix ofBase c.lookups #[]
  have hz := emitAirExprList_prefix_ids ofBase c.constraints (emitAirLookups ofBase #[] c.lookups).1
  have hcongr : (compileToCertiFriCircuit ofBase c).graph.lookups.toList.map
      (fun lk => ((sweep ι (compileToCertiFriCircuit ofBase c).graph.nodes v).getD lk.multiplicity 0,
        lk.args.toList.map fun a => (sweep ι (compileToCertiFriCircuit ofBase c).graph.nodes v).getD a 0)) =
      (emitAirLookups ofBase #[] c.lookups).2.toList.map
      (fun lk => ((sweep ι (emitAirLookups ofBase #[] c.lookups).1 v).getD lk.multiplicity 0,
        lk.args.toList.map fun a => (sweep ι (emitAirLookups ofBase #[] c.lookups).1 v).getD a 0)) := by
    apply List.map_congr_left
    intro lk hlk
    obtain ⟨hm, hargs⟩ := hl.2 lk (Array.mem_toList_iff.mp hlk)
    refine Prod.ext (getD_sweep_prefix ι hz.1 v hm) ?_
    apply List.map_congr_left
    intro a ha
    exact getD_sweep_prefix ι hz.1 v (hargs a (Array.mem_toList_iff.mp ha))
  rw [hcongr]
  exact sweep_emitAirLookups ofBase ι embed hι v c.lookups #[]

end GraphCompiler

/-! ## 4. `Cryptix.CertiFRI.Stark.Model.Balanced` → Trimmed Ledger Vanishing (Zero Duplicate Schwartz–Zippel!) -/

section BalanceBridge

/-- Helper: `fpPoly (a :: l) = 0 ↔ a = 0 ∧ fpPoly l = 0`. -/
private theorem fpPoly_cons_eq_zero {L : Type} [Field L] (a : L) (l : List L) :
    fpPoly (a :: l) = 0 ↔ a = 0 ∧ fpPoly l = 0 := by
  have hdef : fpPoly (a :: l) = fpPoly l * X + C a := rfl
  rw [hdef]
  constructor
  · intro h
    have h0 : (fpPoly l * X + C a).coeff 0 = 0 := by rw [h]; rfl
    simp only [coeff_add, coeff_mul_X_zero, zero_add, coeff_C_zero] at h0
    refine ⟨h0, ?_⟩
    rw [h0, map_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right X_ne_zero
  · rintro ⟨rfl, hl⟩
    simp [hl]

/-- `fpPoly (xs.map embed) = 0 ↔ trimZeros xs = []` for any ring hom between fields. -/
theorem fpPoly_map_eq_zero_iff_trimZeros {G L : Type} [Field G] [Field L] [DecidableEq G]
    (embed : G →+* L) :
    ∀ xs : List G, fpPoly (xs.map embed) = 0 ↔ trimZeros xs = []
  | [] => by simp [fpPoly, trimZeros]
  | a :: xs => by
    rw [List.map_cons, fpPoly_cons_eq_zero, map_eq_zero_iff embed embed.injective,
      fpPoly_map_eq_zero_iff_trimZeros embed xs, trimZeros]
    split_ifs with h
    · exact ⟨fun _ => rfl, fun _ => h⟩
    · exact ⟨fun h' => absurd h' h, fun hc => nomatch hc⟩

/-- **Exact Fingerprint-Polynomial ↔ `trimZeros` Equivalence (`fpPoly_map_eq_iff_trimZeros`):**
Two base-field argument vectors have the exact same CertiFRI fingerprint polynomial in `L[X]`
iff they have the exact same `Aiur.Tiling.trimZeros`! -/
theorem fpPoly_map_eq_iff_trimZeros {G L : Type} [Field G] [Field L] [DecidableEq G]
    (embed : G →+* L) :
    ∀ xs ys : List G, fpPoly (xs.map embed) = fpPoly (ys.map embed) ↔ trimZeros xs = trimZeros ys
  | [], ys => by
    rw [List.map_nil, show fpPoly ([] : List L) = 0 from rfl, eq_comm,
      fpPoly_map_eq_zero_iff_trimZeros embed ys, trimZeros, eq_comm]
  | xs, [] => by
    rw [List.map_nil, show fpPoly ([] : List L) = 0 from rfl,
      fpPoly_map_eq_zero_iff_trimZeros embed xs, trimZeros]
  | a :: xs, b :: ys => by
    have hdef1 : fpPoly ((a :: xs).map embed) = fpPoly (xs.map embed) * X + C (embed a) := rfl
    have hdef2 : fpPoly ((b :: ys).map embed) = fpPoly (ys.map embed) * X + C (embed b) := rfl
    have hpoly : fpPoly ((a :: xs).map embed) = fpPoly ((b :: ys).map embed) ↔
        a = b ∧ trimZeros xs = trimZeros ys := by
      rw [hdef1, hdef2]
      constructor
      · intro h
        have h0 := congrArg (fun p : L[X] => p.coeff 0) h
        simp only [coeff_add, coeff_mul_X_zero, zero_add, coeff_C_zero] at h0
        have hab : a = b := embed.injective h0
        refine ⟨hab, ?_⟩
        rw [hab] at h
        have hmul : fpPoly (xs.map embed) * X = fpPoly (ys.map embed) * X := add_right_cancel h
        have hsub : (fpPoly (xs.map embed) - fpPoly (ys.map embed)) * X = 0 := by
          rw [sub_mul, hmul, sub_self]
        have heq : fpPoly (xs.map embed) = fpPoly (ys.map embed) :=
          sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right X_ne_zero)
        exact (fpPoly_map_eq_iff_trimZeros embed xs ys).mp heq
      · rintro ⟨rfl, htail⟩
        rw [(fpPoly_map_eq_iff_trimZeros embed xs ys).mpr htail]
    rw [hpoly]
    simp only [trimZeros]
    split_ifs with h1 h2 h3
    · exact ⟨fun _ => rfl, fun _ => ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩⟩
    · refine ⟨fun ⟨hab, ht⟩ => absurd ⟨hab ▸ h1.1, ht ▸ h1.2⟩ h2, fun hc => nomatch hc⟩
    · refine ⟨fun ⟨hab, ht⟩ => absurd ⟨hab.symm ▸ h3.1, ht.symm ▸ h3.2⟩ h1, fun hc => nomatch hc⟩
    · simp only [List.cons.injEq]

/-- Convert a list of `(multiplicity, args)` base-field items into an `Aiur.Tiling.Ledger G`. -/
noncomputable def itemsLedger {G : Type} [Field G] (items : List (G × List G)) : Ledger G :=
  (items.map fun it => Finsupp.single it.2 it.1).sum

theorem itemsLedger_append {G : Type} [Field G] (l₁ l₂ : List (G × List G)) :
    itemsLedger (l₁ ++ l₂) = itemsLedger l₁ + itemsLedger l₂ := by
  simp [itemsLedger, List.map_append, List.sum_append]

private theorem mapDomain_trimZeros_itemsLedger_apply {G : Type} [Field G] [DecidableEq G]
    (items : List (G × List G)) (k : List G) :
    Finsupp.mapDomain trimZeros (itemsLedger items) k =
      ((items.filter fun it => decide (trimZeros it.2 = k)).map Prod.fst).sum := by
  induction items with
  | nil => simp [itemsLedger]
  | cons it rest ih =>
    simp only [itemsLedger, List.map_cons, List.sum_cons, Finsupp.mapDomain_add, Finsupp.add_apply,
      Finsupp.mapDomain_single, Finsupp.single_apply, List.filter_cons]
    have hih : Finsupp.mapDomain trimZeros (itemsLedger rest) k =
        ((rest.filter fun it => decide (trimZeros it.2 = k)).map Prod.fst).sum := ih
    rw [show Finsupp.mapDomain trimZeros (rest.map fun it => Finsupp.single it.2 it.1).sum k =
        Finsupp.mapDomain trimZeros (itemsLedger rest) k from rfl, hih]
    by_cases hk : trimZeros it.2 = k
    · simp [hk]
    · simp [hk, Ne.symm hk]

/-- **Core LogUp Balance Transfer (`trimmed_ledger_zero_of_balanced`):**
Whenever `Cryptix.CertiFRI.Stark.Model.Balanced` holds on the `embed`-mapped lookup item list
(as delivered by CertiFRI's `BatchLookupsBalancedTensor`!), the trimmed `Aiur.Tiling.Ledger`
vanishes identically (`Finsupp.mapDomain trimZeros (itemsLedger items) = 0`) —
with **ZERO duplicate Schwartz–Zippel**! -/
theorem trimmed_ledger_zero_of_balanced {G L : Type} [Field G] [Field L] [DecidableEq G]
    (embed : G →+* L) (items : List (G × List G))
    (hbal : Balanced (items.map fun it => (embed it.1, it.2.map embed))) :
    Finsupp.mapDomain trimZeros (itemsLedger items) = 0 := by
  classical
  ext k
  rw [Finsupp.zero_apply, mapDomain_trimZeros_itemsLedger_apply]
  by_cases htrim : trimZeros k = k
  · have hfp := hbal (fpPoly (k.map embed))
    have hfilt :
        ((items.map fun it => (embed it.1, it.2.map embed)).filter
          fun p => decide (fpPoly p.2 = fpPoly (k.map embed))).map Prod.fst =
        ((items.filter fun it => decide (trimZeros it.2 = k)).map Prod.fst).map embed := by
      rw [List.filter_map, List.map_map, List.map_map]
      congr 1
      apply List.filter_congr
      intro it _
      simp only [Function.comp_apply, decide_eq_decide]
      rw [fpPoly_map_eq_iff_trimZeros embed it.2 k, htrim]
    have hsum : embed (((items.filter fun it => decide (trimZeros it.2 = k)).map Prod.fst).sum) = 0 := by
      rw [map_list_sum embed, ← hfilt]
      simpa using hfp
    exact (map_eq_zero_iff embed embed.injective).mp hsum
  · -- No `it` can satisfy `trimZeros it.2 = k` if `k` itself is not trimmed!
    have hempty : (items.filter fun it => decide (trimZeros it.2 = k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro it _ hdec
      have heq : trimZeros it.2 = k := of_decide_eq_true hdec
      have hidem : trimZeros (trimZeros it.2) = trimZeros it.2 := by
        clear hdec heq htrim hbal
        induction it.2 with
        | nil => rfl
        | cons a l ih =>
          simp only [trimZeros]
          split_ifs with h1
          · rfl
          · simp only [trimZeros, ih, h1, ↓reduceIte]
      exact htrim (heq ▸ hidem)
    rw [hempty]
    rfl

end BalanceBridge

/-! ## 5. Graph-to-AIR Bridge: `¬ ConstraintFail ∧ BatchLookupsBalancedTensor → LoweredSystemSatisfied` -/

section GraphToAirBridge

/-- Trace-domain row extraction hypothesis: each active circuit `ci` at position `pos` has its
decoded `CertiFri` main & preprocessed column polynomials equal on the trace domain `g^r` to
`embed` of the base-field `CircuitTrace G`. -/
structure ExtractedCircuitTraces {F EF D G L : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field G] [Field L] [DecidableEq L] [Inhabited D] [DecidableEq D]
    (M : StarkModel F EF L) (sys : Cryptix.CertiFRI.Stark.System F D) (θ : ℝ)
    (com : Compiled.Committed L D) (embed : G →+* L)
    (active : Array Bool) (logDegrees : Array ℕ) (stage1 : D)
    (compiled : List (CompiledCircuit G)) (traces : List (CircuitTrace G)) : Prop where
  len_eq : compiled.length = traces.length
  sys_len : sys.circuits.size = compiled.length
  active_len : active.size = compiled.length
  inactive_zero : ∀ ci (hci : ci < compiled.length),
    active.getD ci false = false → (traces[ci]'(len_eq ▸ hci)).height = 0
  active_height : ∀ p ∈ (activeIndices active).zipIdx,
    ∃ (hp : p.1 < compiled.length),
      (traces[p.1]'(len_eq ▸ hp)).height = 2 ^ logDegrees.getD p.2 0 ∧
      logDegrees.getD p.2 0 ≤ TwoAdicOps.twoAdicity (F := F) ∧
      (∀ r < 2 ^ logDegrees.getD p.2 0, ∀ j : Nat,
        (plainRow M sys θ com active logDegrees stage1 p.2 p.1 r).main.getD j 0 =
          embed ((traces[p.1]'(len_eq ▸ hp)).mainRow r j) ∧
        (plainRow M sys θ com active logDegrees stage1 p.2 p.1 r).mainNext.getD j 0 =
          embed ((traces[p.1]'(len_eq ▸ hp)).nextRow r j) ∧
        (plainRow M sys θ com active logDegrees stage1 p.2 p.1 r).preprocessed.getD j 0 =
          embed ((traces[p.1]'(len_eq ▸ hp)).prepRow r j))

private theorem selector_vanishing_on_domain {L : Type} [Field L] {n : ℕ} {g : L}
    (hg : IsPrimitiveRoot g n) (hn0 : (n : L) ≠ 0) {r : ℕ} (hr : r < n) :
    (∑ i ∈ Finset.range n, (g ^ r) ^ i = 0 ↔ r ≠ 0) ∧
    (g * ∑ i ∈ Finset.range n, (g * g ^ r) ^ i = 0 ↔ r + 1 ≠ n) ∧
    (g ^ r - g⁻¹ = 0 ↔ ¬ (r + 1 < n)) := by
  have hgne : g ≠ 0 := hg.ne_zero (by intro h0; subst h0; exact hn0 (by simp))
  refine ⟨?_, ?_, ?_⟩
  · rw [selector_first_pow hg hr]
    split_ifs with h
    · exact ⟨fun hc => absurd hc hn0, fun hne => absurd h hne⟩
    · exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [selector_last_pow hg hr]
    split_ifs with h
    · exact ⟨fun hc => absurd hc (mul_ne_zero hn0 hgne), fun hne => absurd h hne⟩
    · exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [sub_eq_zero]
    constructor
    · intro heq hlt
      have h1 : g ^ (r + 1) = 1 := by
        rw [pow_succ, heq, inv_mul_cancel₀ hgne]
      exact hg.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero r) hlt h1
    · intro hnlt
      have heq : r + 1 = n := by omega
      have h1 : g ^ r * g = 1 := by rw [← pow_succ, heq, hg.pow_eq_one]
      exact eq_inv_of_mul_eq_one_left h1

/-- **Per-Circuit AIR Satisfaction from `¬ ConstraintFail` (`circuitAirSatisfied_of_not_constraintFail`):**
If `¬ ConstraintFail` holds on a `Cryptix.CertiFRI.Stark.System` whose circuits are compiled from
`compiled : List (CompiledCircuit G)` (with `WellStructured` constraints), then EVERY circuit
satisfies `Aiur.MultiStarkBridge.CircuitAirSatisfied`! -/
theorem circuitAirSatisfied_of_not_constraintFail
    {F EF D G L : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field G] [DecidableEq G] [Field L] [DecidableEq L] [Inhabited D] [DecidableEq D]
    (M : StarkModel F EF L) (ofBase : G → F) (embed : G →+* L)
    (hι : ∀ x : G, M.base.toModel (ofBase x) = embed x)
    (h2ne : (2 : L) ≠ 0)
    (sys : Cryptix.CertiFRI.Stark.System F D) (θ : ℝ) (com : Compiled.Committed L D)
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D}
    {β γ acc0 : L} {accs : Array L}
    (compiled : List (CompiledCircuit G)) (traces : List (CircuitTrace G))
    (hsys : sys.circuits = (compiled.map (compileToCertiFriCircuit ofBase)).toArray)
    (hws : ∀ c ∈ compiled, c.WellStructured)
    (hext : ExtractedCircuitTraces M sys θ com embed active logDegrees stage1 compiled traces)
    (hnoFail : ¬ ConstraintFail M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs) :
    List.Forall₂ CircuitAirSatisfied compiled traces := by
  rw [List.forall₂_iff_get]
  refine ⟨hext.len_eq, fun ci hci₁ hci₂ => ?_⟩
  simp only [List.get_eq_getElem]
  by_cases hact : active.getD ci false = false
  · intro r hr
    have h0 := hext.inactive_zero ci hci₁ hact
    omega
  · have hmemAct : ci ∈ activeIndices active := by
      unfold activeIndices
      rw [List.mem_filter]
      refine ⟨List.mem_range.mpr (by rw [hext.active_len]; exact hci₁), ?_⟩
      cases hval : active.getD ci false
      · exact absurd hval hact
      · rfl
    obtain ⟨pos, hpos, hciEq⟩ := List.mem_iff_getElem.mp hmemAct
    have hp : (ci, pos) ∈ (activeIndices active).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hpos, hciEq]
    obtain ⟨hp', hht, hldLe, hrows⟩ := hext.active_height (ci, pos) hp
    have hcEq : sys.circuits.getD ci default = compileToCertiFriCircuit ofBase compiled[ci] := by
      rw [hsys, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
        List.getElem?_eq_getElem hci₁]
      rfl
    have hpo : (sys.circuits.getD ci default).PlainOk := by
      rw [hcEq]
      exact checkCertiFriPlainOk_sound (compileToCertiFriCircuit_checkPlainOk ofBase compiled[ci])
    intro r hr
    rw [hht] at hr
    intro e he
    -- Every zero vanishes on `plainRow` via `zeros_of_not_constraintFail`
    have hallZeros : ∀ z ∈ (compileToCertiFriCircuit ofBase compiled[ci]).graph.zeros,
        (sweep M.base.toModel (compileToCertiFriCircuit ofBase compiled[ci]).graph.nodes
          (plainRow M sys θ com active logDegrees stage1 pos ci r)).getD z 0 = 0 := by
      intro z hz
      have hres := zeros_of_not_constraintFail hnoFail hp hpo.zerosPlain hr (hcEq ▸ hz)
      simpa [hcEq] using hres
    have hmapZero : (e.map embed).eval
        (fun j => (plainRow M sys θ com active logDegrees stage1 pos ci r).main.getD j 0)
        (fun j => (plainRow M sys θ com active logDegrees stage1 pos ci r).mainNext.getD j 0)
        (fun j => (plainRow M sys θ com active logDegrees stage1 pos ci r).preprocessed.getD j 0)
        (plainRow M sys θ com active logDegrees stage1 pos ci r).isFirstRow
        (plainRow M sys θ com active logDegrees stage1 pos ci r).isLastRow
        (plainRow M sys θ com active logDegrees stage1 pos ci r).isTransition = 0 := by
      have hsw := sweep_compileToCertiFriCircuit_zeros ofBase M.base.toModel embed hι compiled[ci]
        (plainRow M sys θ com active logDegrees stage1 pos ci r)
      have hmemVal : (e.map embed).eval
          (fun j => (plainRow M sys θ com active logDegrees stage1 pos ci r).main.getD j 0)
          (fun j => (plainRow M sys θ com active logDegrees stage1 pos ci r).mainNext.getD j 0)
          (fun j => (plainRow M sys θ com active logDegrees stage1 pos ci r).preprocessed.getD j 0)
          (plainRow M sys θ com active logDegrees stage1 pos ci r).isFirstRow
          (plainRow M sys θ com active logDegrees stage1 pos ci r).isLastRow
          (plainRow M sys θ com active logDegrees stage1 pos ci r).isTransition ∈
          (compileToCertiFriCircuit ofBase compiled[ci]).graph.zeros.toList.map
            (fun z => (sweep M.base.toModel (compileToCertiFriCircuit ofBase compiled[ci]).graph.nodes
              (plainRow M sys θ com active logDegrees stage1 pos ci r)).getD z 0) := by
        rw [hsw]
        exact List.mem_map.mpr ⟨e, he, rfl⟩
      obtain ⟨z, hz, hzeq⟩ := List.mem_map.mp hmemVal
      rw [← hzeq]
      exact hallZeros z (Array.mem_toList_iff.mp hz)
    have hmainEq : (fun j => (plainRow M sys θ com active logDegrees stage1 pos ci r).main.getD j 0) =
        embed ∘ traces[ci].mainRow r := funext fun j => (hrows r hr j).1
    have hnextEq : (fun j => (plainRow M sys θ com active logDegrees stage1 pos ci r).mainNext.getD j 0) =
        embed ∘ traces[ci].nextRow r := funext fun j => (hrows r hr j).2.1
    have hprepEq : (fun j => (plainRow M sys θ com active logDegrees stage1 pos ci r).preprocessed.getD j 0) =
        embed ∘ traces[ci].prepRow r := funext fun j => (hrows r hr j).2.2
    rw [hmainEq, hnextEq, hprepEq] at hmapZero
    have hg : IsPrimitiveRoot (M.gen (logDegrees.getD pos 0)) (2 ^ logDegrees.getD pos 0) :=
      M.generator (logDegrees.getD pos 0) hldLe
    have hn0 : ((2 ^ logDegrees.getD pos 0 : ℕ) : L) ≠ 0 := by
      push_cast; exact pow_ne_zero _ h2ne
    obtain ⟨hsF, hsL, hsT⟩ := selector_vanishing_on_domain hg hn0 hr
    have hsg : e.SelectorGated := (hws compiled[ci] (List.getElem_mem hci₁)).1 e he
    have htr := (hsg.eval_map_zero_iff embed (traces[ci].mainRow r) (traces[ci].nextRow r)
      (traces[ci].prepRow r) hsF hsL hsT).mp hmapZero
    unfold CircuitTrace.evalExpr
    simpa [hht] using htr

/-- **Exact Circuit Lookup Item Equivalence (`circuitItems_eq_compiled_items`):**
For a `WellStructured` circuit whose decoded trace matches `tr`, `Cryptix.CertiFRI.Stark.Model.circuitItems`
equals the `embed`-mapped lookup items of `c.lookups` across rows `0 .. tr.height - 1`. -/
def compiledCircuitItems {G : Type} [Ring G] (c : CompiledCircuit G) (tr : CircuitTrace G) :
    List (G × List G) :=
  (List.range tr.height).flatMap fun r =>
    c.lookups.map fun l => (tr.evalExpr r l.multiplicity, l.args.map (tr.evalExpr r))

private theorem list_sum_flatMap {α M : Type*} [AddCommMonoid M] (f : α → List M) :
    ∀ l : List α, (l.flatMap f).sum = (l.map fun x => (f x).sum).sum
  | [] => rfl
  | x :: xs => by simp [List.flatMap_cons, List.sum_append, list_sum_flatMap f xs]

theorem itemsLedger_compiledCircuitItems {G : Type} [Field G] (c : CompiledCircuit G)
    (tr : CircuitTrace G) :
    itemsLedger (compiledCircuitItems c tr) = circuitLedger c tr := by
  unfold itemsLedger compiledCircuitItems circuitLedger circuitRowLedger airLookupLedger
  rw [List.map_flatMap, list_sum_flatMap]
  congr 1
  apply List.map_congr_left
  intro r _
  simp [List.map_map, Function.comp_def]

theorem circuitItems_eq_compiledCircuitItems
    {F EF D G L : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field G] [DecidableEq G] [Field L] [DecidableEq L] [Inhabited D] [DecidableEq D]
    (M : StarkModel F EF L) (ofBase : G → F) (embed : G →+* L)
    (hι : ∀ x : G, M.base.toModel (ofBase x) = embed x)
    (sys : Cryptix.CertiFRI.Stark.System F D) (θ : ℝ) (com : Compiled.Committed L D)
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 : D}
    (c : CompiledCircuit G) (tr : CircuitTrace G) (pos ci : ℕ)
    (hcEq : sys.circuits.getD ci default = compileToCertiFriCircuit ofBase c)
    (hws : c.WellStructured)
    (hht : tr.height = 2 ^ logDegrees.getD pos 0)
    (hrows : ∀ r < 2 ^ logDegrees.getD pos 0, ∀ j : Nat,
      (plainRow M sys θ com active logDegrees stage1 pos ci r).main.getD j 0 = embed (tr.mainRow r j) ∧
      (plainRow M sys θ com active logDegrees stage1 pos ci r).mainNext.getD j 0 = embed (tr.nextRow r j) ∧
      (plainRow M sys θ com active logDegrees stage1 pos ci r).preprocessed.getD j 0 = embed (tr.prepRow r j)) :
    circuitItems M.base.toModel (sys.circuits.getD ci default)
        (fun r => plainRow M sys θ com active logDegrees stage1 pos ci r)
        (2 ^ logDegrees.getD pos 0) =
      (compiledCircuitItems c tr).map fun it => (embed it.1, it.2.map embed) := by
  rw [circuitItems, compiledCircuitItems, hht, List.map_flatMap]
  apply List.flatMap_congr
  intro r hr
  have hr' : r < 2 ^ logDegrees.getD pos 0 := List.mem_range.mp hr
  rw [hcEq, sweep_compileToCertiFriCircuit_lookups ofBase M.base.toModel embed hι c,
    List.map_map]
  apply List.map_congr_left
  intro l hl
  obtain ⟨hmSF, hargsSF⟩ := hws.2 l hl
  have hmainEq : (fun j => (plainRow M sys θ com active logDegrees stage1 pos ci r).main.getD j 0) =
      embed ∘ tr.mainRow r := funext fun j => (hrows r hr' j).1
  have hnextEq : (fun j => (plainRow M sys θ com active logDegrees stage1 pos ci r).mainNext.getD j 0) =
      embed ∘ tr.nextRow r := funext fun j => (hrows r hr' j).2.1
  have hprepEq : (fun j => (plainRow M sys θ com active logDegrees stage1 pos ci r).preprocessed.getD j 0) =
      embed ∘ tr.prepRow r := funext fun j => (hrows r hr' j).2.2
  rw [hmainEq, hnextEq, hprepEq]
  refine Prod.ext ?_ ?_
  · exact hmSF.eval_map_eq embed (tr.mainRow r) (tr.nextRow r) (tr.prepRow r) _ _ _ _ _ _
  · dsimp only [Function.comp_apply]
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    exact (hargsSF a ha).eval_map_eq embed (tr.mainRow r) (tr.nextRow r) (tr.prepRow r) _ _ _ _ _ _

/-- **Main Single-Shard Graph-to-AIR Bridge (`loweredSystemSatisfied_of_certifri_stark`):**
Connects `Cryptix.CertiFRI.Stark`'s `¬ ConstraintFail` + `Balanced (allItems ...)` (`BatchLookupsBalancedTensor`)
directly to `Aiur.MultiStarkBridge.LoweredSystemSatisfied` on `Aiur.MultiStarkSpec.lowerFullSystem` —
completely discharging `hinsp` and `hbal` with **ZERO duplicate Schwartz–Zippel**! -/
theorem loweredSystemSatisfied_of_certifri_stark
    {F EF D G L : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field G] [DecidableEq G] [Field L] [DecidableEq L] [Inhabited D] [DecidableEq D]
    (M : StarkModel F EF L) (ofBase : G → F) (embed : G →+* L)
    (hι : ∀ x : G, M.base.toModel (ofBase x) = embed x)
    (h2ne : (2 : L) ≠ 0)
    {source : Circuit.System G} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message G) (boundaryLedger : Ledger G)
    (sys : Cryptix.CertiFRI.Stark.System F D) (θ : ℝ) (com : Compiled.Committed L D)
    (pre : Cryptix.CertiFRI.Stark.BatchPreamble F D) (hdr : Cryptix.CertiFRI.Stark.ShardHeader F D)
    {stage2 quot : D} {β γ acc0 : L} {accs : Array L}
    (traces : List (CircuitTrace G))
    (hsys : sys.circuits = ((lowerFullSystem callableId plan fixedMaps romWidths
      logBlowup segmented extDegree romLayout).map (compileToCertiFriCircuit ofBase)).toArray)
    (hpreHdr : pre.headers = #[hdr])
    (hclaims : hdr.claims = #[((encode callableId root).map ofBase).toArray])
    (hmsgs : ∃ baseMsgs : List (G × List G),
      pre.messages.toList.map (fun m => (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) =
        baseMsgs.map (fun p => (embed p.1, p.2.map embed)) ∧
      itemsLedger baseMsgs = boundaryLedger)
    (hext : ExtractedCircuitTraces M sys θ com embed hdr.active hdr.logDegrees hdr.stage1Commit
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout)
      traces)
    (hnoFail : ¬ ConstraintFail M sys θ com hdr.active hdr.logDegrees hdr.stage1Commit stage2 quot
      β γ acc0 accs)
    (hbal : Balanced (allItems M sys θ com pre))
    (hfixed : FixedTablesValid source callableId
      (lowerFixedTables (F := G) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (henables : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (hboundaryOk : ∀ t, boundaryLedger t ≠ 0 → t.head? = some (memsegTag : G)) :
    LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup segmented extDegree
      romLayout root boundaryLedger traces := by
  set compiled := lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
    extDegree romLayout
  have hws : ∀ c ∈ compiled, c.WellStructured :=
    lowerFullSystem_wellStructured callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout
  have hairOk : List.Forall₂ CircuitAirSatisfied compiled traces :=
    circuitAirSatisfied_of_not_constraintFail M ofBase embed hι h2ne sys θ com
      compiled traces hsys hws hext hnoFail
  -- Now transfer `Balanced (allItems M sys θ com pre)` directly to `logupBalanced`!
  obtain ⟨baseMsgs, hmsgsMap, hmsgsLedger⟩ := hmsgs
  let activeItems : List (G × List G) :=
    (activeIndices hdr.active).zipIdx.flatMap fun p =>
      if hp : p.1 < compiled.length then
        compiledCircuitItems compiled[p.1] (traces[p.1]'(hext.len_eq ▸ hp))
      else []
  let allBaseItems : List (G × List G) :=
    ((1 : G), encode callableId root) :: activeItems ++ baseMsgs
  have hallEq : allItems M sys θ com pre =
      allBaseItems.map fun it => (embed it.1, it.2.map embed) := by
    unfold allItems headerItems
    rw [hpreHdr, List.toList_toArray, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hclaims, List.toList_toArray, List.map_cons, List.map_nil, hmsgsMap]
    simp only [allBaseItems, List.cons_append, List.map_cons, List.map_append, map_one,
      List.map_map]
    congr 1
    · refine Prod.ext rfl ?_
      simp [Function.comp_def, hι]
    · congr 1
      rw [List.map_flatMap]
      apply List.flatMap_congr
      intro p hp
      obtain ⟨hpLt, hht, _, hrows⟩ := hext.active_height p hp
      simp only [hpLt, ↓reduceDIte]
      have hcEq : sys.circuits.getD p.1 default = compileToCertiFriCircuit ofBase compiled[p.1] := by
        rw [hsys, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
          List.getElem?_eq_getElem hpLt]
        rfl
      have hpo : (sys.circuits.getD p.1 default).LookupsPlain := by
        rw [hcEq]
        exact checkCertiFriLookupsPlain_sound
          (compileToCertiFriCircuit_checkLookupsPlain ofBase compiled[p.1])
      have hcongr : circuitItems M.base.toModel (sys.circuits.getD p.1 default)
          (fun r => pointRow (sys.circuits.getD p.1 default) (2 ^ hdr.logDegrees.getD p.2 0)
            (M.gen (hdr.logDegrees.getD p.2 0))
            (shardCols M sys θ com hdr.active hdr.logDegrees hdr.stage1Commit default default p.2 p.1)
            #[] (M.gen (hdr.logDegrees.getD p.2 0) ^ r))
          (2 ^ hdr.logDegrees.getD p.2 0) =
        circuitItems M.base.toModel (sys.circuits.getD p.1 default)
          (fun r => plainRow M sys θ com hdr.active hdr.logDegrees hdr.stage1Commit p.2 p.1 r)
          (2 ^ hdr.logDegrees.getD p.2 0) := by
        obtain ⟨k, hnodes, hlookups⟩ := hpo
        rw [circuitItems, circuitItems]
        refine List.flatMap_congr fun r _ => List.map_congr_left fun lk hlk => ?_
        obtain ⟨hm, hargs⟩ := hlookups lk (Array.mem_toList_iff.mp hlk)
        have hagree : RowAgree
            (pointRow (sys.circuits.getD p.1 default) (2 ^ hdr.logDegrees.getD p.2 0)
              (M.gen (hdr.logDegrees.getD p.2 0))
              (shardCols M sys θ com hdr.active hdr.logDegrees hdr.stage1Commit default default p.2 p.1)
              #[] (M.gen (hdr.logDegrees.getD p.2 0) ^ r))
            (plainRow M sys θ com hdr.active hdr.logDegrees hdr.stage1Commit p.2 p.1 r) :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [getD_sweep_congr_of_plain _ _ k hnodes hagree hm]
        refine congrArg _ (List.map_congr_left fun a ha => ?_)
        exact getD_sweep_congr_of_plain _ _ k hnodes hagree (hargs a (Array.mem_toList_iff.mp ha))
      rw [hcongr]
      exact circuitItems_eq_compiledCircuitItems M ofBase embed hι sys θ com
        compiled[p.1] (traces[p.1]'(hext.len_eq ▸ hpLt)) p.2 p.1 hcEq
        (hws compiled[p.1] (List.getElem_mem hpLt)) hht hrows
  have htrim0 : Finsupp.mapDomain trimZeros (itemsLedger allBaseItems) = 0 :=
    trimmed_ledger_zero_of_balanced embed allBaseItems (hallEq ▸ hbal)
  -- Show `itemsLedger activeItems = (List.zipWith circuitLedger compiled traces).sum`
  have hactiveLedger : itemsLedger activeItems = (List.zipWith circuitLedger compiled traces).sum := by
    have hzip : (List.zipWith circuitLedger compiled traces).sum =
        ((List.range compiled.length).map fun ci =>
          if hci : ci < compiled.length then
            circuitLedger compiled[ci] (traces[ci]'(hext.len_eq ▸ hci))
          else 0).sum := by
      congr 1
      apply List.ext_getElem
      · simp [hext.len_eq]
      · intro i hi1 hi2
        simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
        have hlt : i < compiled.length := by simpa [hext.len_eq] using hi1
        simp [hlt]
    have hactSum : itemsLedger activeItems =
        ((activeIndices hdr.active).map fun ci =>
          if hci : ci < compiled.length then
            circuitLedger compiled[ci] (traces[ci]'(hext.len_eq ▸ hci))
          else 0).sum := by
      unfold itemsLedger activeItems
      rw [List.map_flatMap, list_sum_flatMap]
      have hfst : ∀ (xs : List ℕ) (n : ℕ),
          ((xs.zipIdx n).map fun p =>
            ((if hp : p.1 < compiled.length then
              compiledCircuitItems compiled[p.1] (traces[p.1]'(hext.len_eq ▸ hp))
            else []).map fun it => Finsupp.single it.2 it.1).sum) =
          xs.map fun ci =>
            if hci : ci < compiled.length then
              circuitLedger compiled[ci] (traces[ci]'(hext.len_eq ▸ hci))
            else 0 := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro n
          simp only [List.zipIdx_cons, List.map_cons, List.cons.injEq]
          refine ⟨?_, ih (n + 1)⟩
          split_ifs with hlt
          · exact itemsLedger_compiledCircuitItems compiled[x] (traces[x]'(hext.len_eq ▸ hlt))
          · rfl
      rw [hfst (activeIndices hdr.active) 0]
    rw [hactSum, hzip]
    unfold activeIndices
    rw [hext.active_len]
    -- Filter of `List.range compiled.length` drops only inactive circuits, whose trace height is 0!
    have hfilt : ∀ l : List ℕ, (∀ ci ∈ l, ci < compiled.length) →
        ((l.filter fun ci => hdr.active.getD ci false).map fun ci =>
          if hci : ci < compiled.length then
            circuitLedger compiled[ci] (traces[ci]'(hext.len_eq ▸ hci))
          else 0).sum =
        (l.map fun ci =>
          if hci : ci < compiled.length then
            circuitLedger compiled[ci] (traces[ci]'(hext.len_eq ▸ hci))
          else 0).sum := by
      intro l hl
      induction l with
      | nil => rfl
      | cons ci rest ih =>
        have hci : ci < compiled.length := hl ci List.mem_cons_self
        have hrest := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases hval : hdr.active.getD ci false with
        | true =>
          simp only [Array.getD_eq_getD_getElem?] at hrest ⊢
          simp [hrest]
        | false =>
          have h0 := hext.inactive_zero ci hci hval
          have hled0 : circuitLedger compiled[ci] (traces[ci]'(hext.len_eq ▸ hci)) = 0 := by
            simp [circuitLedger, h0]
          simp only [Array.getD_eq_getD_getElem?] at hrest ⊢
          simp [hci, hled0, hrest]
    exact hfilt (List.range compiled.length) (fun _ h => List.mem_range.mp h)
  have hallLedger : itemsLedger allBaseItems =
      (List.zipWith circuitLedger compiled traces).sum +
        Finsupp.single (encode callableId root) 1 + boundaryLedger := by
    simp only [allBaseItems, List.cons_append, itemsLedger, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append]
    rw [show (activeItems.map fun it => Finsupp.single it.2 it.1).sum = itemsLedger activeItems from rfl,
      show (baseMsgs.map fun it => Finsupp.single it.2 it.1).sum = itemsLedger baseMsgs from rfl,
      hactiveLedger, hmsgsLedger]
    abel
  rw [hallLedger] at htrim0
  exact ⟨hairOk, hfixed, henables, hboundaryOk, htrim0⟩

end GraphToAirBridge

/-! ## 6. Observed `ObsFn` Companion of `lowerFullSystem_checkDepthPlan_eval_segmented_goldilocks` -/

section ObservedSegmented

/-- **End-to-End Lowered Multi-STARK → Observed Source Evaluation (`ObsFn` + `CallsInROM`):**
Exact observed companion of `Aiur.MultiStarkBridge.lowerFullSystem_checkDepthPlan_eval_segmented_goldilocks`,
consuming `LoweredSystemSatisfied` directly (with ZERO raw `hinsp` / `hbal` / `hmemseg` hypotheses!)
and yielding `prepared.ObsFn external args value heap calls ∧ Represents ∧ CallsInROM`. -/
theorem lowerFullSystem_checkDepthPlan_obs_segmented_goldilocks
    {program : Aiur.Modules.Program Fp}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {external : String}
    {entry : Aiur.Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {args : List (SourceValue Fp)} {result : Value Fp}
    {wires : List (WireValue Fp)} {output : WireValue Fp}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message Fp}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (CircuitTrace Fp))
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf) traces)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 <
        Aiur.Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check (Depth.system cfg physical.system) (allChips plan)
      callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap calls,
      prepared.ObsFn external args value heap calls ∧
      Represents (compiled.traceROM rom) heap value result ∧
      Aiur.Generic.SourceSemantics.CallsInROM (compiled.traceROM rom) calls := by
  obtain ⟨certified, bits, activated⟩ := Physical.Prepared.checkDepthPlan_sound certOK
  set rom := extractWidthROM romWidths romLayout
    (romTracesOf callableId plan fixedMaps logBlowup traces)
  have hp16 : 16 < Aiur.Library.U32.Goldilocks.modulus := by
    norm_num [Aiur.Library.U32.Goldilocks.modulus]
  have h63lt : 2 ^ 63 < Aiur.Library.U32.Goldilocks.modulus := by
    norm_num [Aiur.Library.U32.Goldilocks.modulus]
  have hromValid : rom.Valid :=
    extractWidthROM_valid_segmented_zmod hp16 callableId idOk plan fixedMaps romWidths hndRom
      (fun w hw => lt_trans (hromWidths w hw) h63lt) logBlowup extDegree romLayout root ivlsOf
      hdisj traces hsat hromCnt
  have hctx : (Depth.system cfg physical.system).checkContext (Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := Circuit.System.checkContext_iff.mp hctxEmpty
    exact Circuit.System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨wrows, hlen, hchecked⟩ :=
    lowerFullSystem_satisfied_implies_checkMemo callableId idOk plan activated names fixedMaps
      romWidths logBlowup true extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf)
      traces hsat goldilocks_smallCast_63 goldilocks_sixteen_lt_63 hbudget hromWidths hmemWidth
      hshaped hctx
  exact ⟨hromValid,
    prepared.depth_grouped_activated_heap_sound_goldilocks_observed compiled physical certified bits
      plan activated selected hromValid signed rooted outside (hlen.trans hrowsBound) hchecked
      arguments decoded⟩

end ObservedSegmented

end Ix.Cert.MultiStark


