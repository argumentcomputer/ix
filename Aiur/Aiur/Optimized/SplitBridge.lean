import Aiur.Optimized.Split
import Aiur.Optimized.Physical
import Aiur.Optimized.Depth.EndToEnd
import Aiur.Optimized.Depth.Grouped
import Aiur.Optimized.Depth.Completeness
import Aiur.Optimized.ExactCompleteness

/-!
# Bridge Composing Certified Chip Splitting (`Optimized.Split`) with `Physical.Prepared`, `Depth`, and `Modules.Prepared`

## Pipeline status and plug-in seam

`Aiur.Optimized.Split` (`C3`, fast-path / cold-path chip splitting) is an **optional
pre-`Depth` certified pass currently unwired in the default `Trace.Export` pipeline**:
`Trace.exportPreparedPlan` exports `Depth.system cfg physical.system` directly without
inserting `Split`.

This module formally certifies the full plug-in seam if `Optimized.Split` is enabled
between `Physical.Prepared` (type erasure + deduplication) and `Optimized.Depth`
(memo-cycle soundness) / `Modules.Prepared` (independent source semantics):

1. **Finite & Bounded-Height Derivations over `SplitSystem`**:
   * `SplitSystem.LocalRule`, `SplitSystem.Derives`, `SplitSystem.DerivesBounded`,
     `SplitSystem.localRule_iff`, `SplitSystem.derives_iff`, `SplitSystem.derivesBounded_iff`.
   * `SplitSystem.checkMemo_graph`, `SplitSystem.checkMemo_sound`.
2. **Composition with `Physical.Prepared` and `Modules.Prepared`**:
   * `split_physical_derives_iff`: bidirectional finite derivation equivalence between the
     typed `artifact.system` and a certified `SplitSystem` of `physical.system`.
   * `split_physical_native_heap_sound` & `split_physical_native_heap_sound_bounded`:
     soundness from `sys.Derives` / `sys.DerivesBounded` over `physical.system` to
     `Generic.SourceSemantics.EvalFn` and call-depth-bounded `Generic.OpenSource.EvalFnBounded`.
   * `split_physical_memo_acyclic_sound` & `split_modules_memo_acyclic_sound`:
     acyclic memo-checker soundness over a certified `SplitSystem` of `physical.system`
     to `Generic.SourceSemantics.EvalFn` and `Modules.Prepared.EvalFn`.
3. **Composition with `Optimized.Depth` (`Depth.acyclic` and Structural Depth)**:
   * `SplitSystem.depthEntries`, `SplitSystem.depthCheckMemo`: compiles every physical
     chip of a `SplitSystem` through `Depth.compileChip` using projected per-branch call
     slots (`projectChipPlan`), preserving narrow fast-path width (dead cold sends emit
     zero gap limbs and zero range checks).
   * `split_depth_checkMemo_lift` & `split_depth_checkMemo_project` &
     `split_depth_checkMemo_iff`: exact bidirectional row-for-row lifting/projection between
     `sys.depthCheckMemo cfg` and `(Depth.system cfg sys.source).checkMemo` with identical
     LogUp ledger and identical row count.
   * `split_depth_acyclic`: directly discharges memo-graph acyclicity via `Depth.acyclic`.
   * `split_depth_checkMemo_sound`, `split_depth_checkMemo_sound_bounded`,
     `split_depth_checkMemo_sound_goldilocks`:
     unconditional (no acyclicity hypothesis) soundness from `sys.depthCheckMemo cfg` over a
     `SplitSystem` of `physical.system` to `Derives physical.system` and independent
     `Modules.Prepared.EvalFn` / `Modules.Prepared.EvalFnBounded`.
   * `split_structural_depth_checkMemo_sound`: the same under deployed structural
     `Physical.Prepared.DepthCertified` (with exempt SCCs).
4. **Forward Completeness (`ptrEqFree`-free)**:
   * `split_physical_derives_complete_exact`: lifts `ModulesArtifact.physical_heap_complete_exact`
     to `sys.Derives`.
   * `split_physical_checkMemo_complete_exact` & `split_physical_run_complete_exact`: lifts
     `ModulesArtifact.physical_heap_complete_exact` / `physical_checkMemo_complete_exact`
     through `Split.split_system_memo_complete` to `sys.checkMemo`.
   * `split_physical_depth_checkMemo_complete`: lifts `Physical.Prepared.depth_checkMemo_complete`
     through `split_depth_checkMemo_project` to `sys.depthCheckMemo`.

All theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Aiur.Optimized.Split

open Aiur Aiur.Circuit Aiur.Optimized

/-! ## 1. Finite Derivations, Bounded-Height Derivations, and Memo Graphs over `SplitSystem` -/

section SplitDerivations

variable {F : Type} [Field F] [DecidableEq F]

/-- Local step rule of a `SplitSystem`: either an unsplit chip's local rule or a
split entry's `fast`/`cold` branch serving logical channel `e.orig.name`. -/
def SplitSystem.LocalRule (sys : SplitSystem F) (rom : WireROM F)
    (conclusion : Message F) (premises : List (Message F)) : Prop :=
  (∃ c ∈ sys.unsplit, c.LocalRule rom conclusion premises) ∨
    ∃ e ∈ sys.splits,
      LogicalRule e.orig.name e.fast rom conclusion premises ∨
      LogicalRule e.orig.name e.cold rom conclusion premises

/-- A certified `SplitSystem` has the exact same local step rules as `sys.source`. -/
theorem SplitSystem.localRule_iff {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    (rom : WireROM F) (conclusion : Message F) (premises : List (Message F)) :
    sys.LocalRule rom conclusion premises ↔
      ∃ c, sys.source.findChip? c.name = some c ∧ c.LocalRule rom conclusion premises := by
  have hvalid' := hvalid
  simp only [SplitSystem.checkValid, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hvalid'
  constructor
  · rintro (⟨c, hc, hrule⟩ | ⟨e, he, hrule⟩)
    · exact ⟨c, hvalid'.1.1.2 c hc, hrule⟩
    · have hev := hvalid'.1.2 e he
      exact ⟨e.orig, hev.1, (split_chip_sound_with hev.2 rom conclusion premises).mp hrule⟩
  · rintro ⟨c, hfind, hrule⟩
    have hcMem : c ∈ sys.source.chips := List.mem_of_find?_eq_some hfind
    rcases hvalid'.2 c hcMem with ⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩
    · exact Or.inl ⟨u, hu, hrule⟩
    · have hev := hvalid'.1.2 e he
      exact Or.inr ⟨e, he, (split_chip_sound_with hev.2 rom conclusion premises).mpr hrule⟩

/-- Finite derivation tree over a `SplitSystem`. -/
inductive SplitSystem.Derives (sys : SplitSystem F) (rom : WireROM F) : Message F → Prop
  | node {root premises} (rule : sys.LocalRule rom root premises)
      (children : ∀ message ∈ premises, sys.Derives rom message) :
      sys.Derives rom root
  | table {message} (member : sys.source.MapClaim message) :
      sys.Derives rom message

/-- Height-bounded finite derivation over a `SplitSystem`. -/
inductive SplitSystem.DerivesBounded (sys : SplitSystem F) (rom : WireROM F) :
    Nat → Message F → Prop
  | node {bound root premises} (rule : sys.LocalRule rom root premises)
      (children : ∀ message ∈ premises, sys.DerivesBounded rom bound message) :
      sys.DerivesBounded rom (bound + 1) root
  | table {bound message} (member : sys.source.MapClaim message) :
      sys.DerivesBounded rom bound message

theorem SplitSystem.DerivesBounded.toDerives {sys : SplitSystem F} {rom : WireROM F}
    {bound : Nat} {root : Message F} (h : sys.DerivesBounded rom bound root) :
    sys.Derives rom root := by
  induction h with
  | node rule _ ih => exact .node rule ih
  | table member => exact .table member

theorem SplitSystem.DerivesBounded.mono {sys : SplitSystem F} {rom : WireROM F}
    {b₁ b₂ : Nat} {root : Message F} (hle : b₁ ≤ b₂)
    (h : sys.DerivesBounded rom b₁ root) : sys.DerivesBounded rom b₂ root := by
  induction h generalizing b₂ with
  | table member => exact .table member
  | @node b r ps rule _ ih =>
      obtain ⟨k, rfl⟩ : ∃ k, b₂ = k + 1 := ⟨b₂ - 1, by omega⟩
      exact .node rule fun m hm => ih m hm (by omega)

theorem SplitSystem.derives_sound {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    {rom : WireROM F} {root : Message F} (derived : sys.Derives rom root) :
    Circuit.Derives sys.source rom root := by
  induction derived with
  | node rule _ ih =>
      obtain ⟨c, hc, row, chipEq, valid, rootEq, premisesEq⟩ :=
        (sys.localRule_iff hvalid _ _ _).mp rule
      have found : sys.source.findChip? row.chip = some c := by simpa [chipEq] using hc
      obtain ⟨children⟩ := (derivations_nonempty_iff (messages := c.premises row)).mpr
        (by simpa only [premisesEq] using ih)
      rw [← rootEq]
      exact ⟨.node c row found valid children⟩
  | table member => exact ⟨.table member⟩

theorem SplitSystem.derives_complete {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    {rom : WireROM F} {root : Message F} (derived : Circuit.Derives sys.source rom root) :
    sys.Derives rom root := by
  obtain ⟨tree⟩ := derived
  induction tree using Derivation.rec
    (motive_2 := fun messages _ => ∀ message ∈ messages, sys.Derives rom message) with
  | node c row found valid _ ih =>
      apply SplitSystem.Derives.node _ ih
      apply (sys.localRule_iff hvalid _ _ _).mpr
      have name := System.findChip_name found
      exact ⟨c, by simpa [name] using found, row, name.symm, valid, rfl, rfl⟩
  | table member => exact .table member
  | nil => rename_i _ h; cases h
  | cons _ _ head tail =>
      rename_i message member
      rcases List.mem_cons.mp member with rfl | member
      · exact head
      · exact tail message member

theorem SplitSystem.derives_iff {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    {rom : WireROM F} {root : Message F} :
    sys.Derives rom root ↔ Circuit.Derives sys.source rom root :=
  ⟨sys.derives_sound hvalid, sys.derives_complete hvalid⟩

theorem SplitSystem.derivesBounded_sound {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    {rom : WireROM F} {bound : Nat} {root : Message F}
    (derived : sys.DerivesBounded rom bound root) :
    Circuit.DerivesBounded sys.source rom bound root := by
  induction derived with
  | node rule _ ih =>
      obtain ⟨c, hc, row, chipEq, valid, rootEq, premisesEq⟩ :=
        (sys.localRule_iff hvalid _ _ _).mp rule
      have found : sys.source.findChip? row.chip = some c := by simpa [chipEq] using hc
      obtain ⟨children, hchild⟩ := (derivations_bounded_iff (messages := c.premises row)).mpr
        (by simpa only [premisesEq] using ih)
      rw [← rootEq]
      exact ⟨.node c row found valid children, Nat.add_le_add_right hchild 1⟩
  | table member => exact ⟨.table member, Nat.zero_le _⟩

theorem SplitSystem.derivesBounded_complete {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    {rom : WireROM F} {bound : Nat} {root : Message F}
    (derived : Circuit.DerivesBounded sys.source rom bound root) :
    sys.DerivesBounded rom bound root := by
  obtain ⟨tree, hbound⟩ := derived
  have lift : ∀ {m : Message F} (t : Derivation sys.source rom m),
      sys.DerivesBounded rom t.height m := by
    intro m t
    induction t using Derivation.rec
      (motive_2 := fun messages ts => ∀ msg ∈ messages, sys.DerivesBounded rom ts.height msg) with
    | node c row found valid _ ih =>
        apply SplitSystem.DerivesBounded.node _ ih
        apply (sys.localRule_iff hvalid _ _ _).mpr
        have name := System.findChip_name found
        exact ⟨c, by simpa [name] using found, row, name.symm, valid, rfl, rfl⟩
    | table member => exact .table member
    | nil => rename_i _ h; cases h
    | cons _ _ head tail =>
        rename_i msg member
        rcases List.mem_cons.mp member with rfl | member
        · exact head.mono (Nat.le_max_left _ _)
        · exact (tail msg member).mono (Nat.le_max_right _ _)
  exact (lift tree).mono hbound

theorem SplitSystem.derivesBounded_iff {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    {rom : WireROM F} {bound : Nat} {root : Message F} :
    sys.DerivesBounded rom bound root ↔ Circuit.DerivesBounded sys.source rom bound root :=
  ⟨sys.derivesBounded_sound hvalid, sys.derivesBounded_complete hvalid⟩

/-- Memo-checker acceptance over a certified `SplitSystem` produces a `MemoDerivation`
over `sys.source` with at most `rows.length` row nodes. -/
theorem SplitSystem.checkMemo_graph {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    {rom : WireROM F} {root : Message F} {rows : List (WeightedRow F)}
    (checked : sys.checkMemo rom root rows = .ok ()) :
    ∃ graph : MemoDerivation sys.source rom root, graph.rows.card ≤ rows.length := by
  obtain ⟨hlifted, hlen⟩ := split_system_memo_sound hvalid checked
  obtain ⟨graph, hcard⟩ := System.checkMemo_graph hlifted
  exact ⟨graph, hlen ▸ hcard⟩

/-- Memo-checker acceptance over a certified `SplitSystem` yields `MemoDerives` over `sys.source`. -/
theorem SplitSystem.checkMemo_sound {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    {rom : WireROM F} {root : Message F} {rows : List (WeightedRow F)}
    (checked : sys.checkMemo rom root rows = .ok ()) :
    MemoDerives sys.source rom root :=
  System.checkMemo_sound (split_system_memo_sound hvalid checked).1

end SplitDerivations

/-! ## 2. Composition with `Physical.Prepared` and `Modules.Prepared` -/

section PhysicalComposition

variable {F : Type} [Field F] [DecidableEq F]

/-- Bidirectional finite-derivation equivalence between the typed `artifact.system`
and a certified `SplitSystem` of `physical.system`. -/
theorem split_physical_derives_iff {artifact : Artifact F}
    (physical : Physical.Prepared artifact)
    {sys : SplitSystem F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {rom : WidthROM F} {root : Message F}
    (entry : root.channel ∈ artifact.entries)
    (signed : Erasure.Signed artifact.system root) :
    Circuit.Derives artifact.system (Erasure.typedROM artifact.system rom) root ↔
      sys.Derives (Erasure.rawROM rom) (Erasure.message artifact.system root) := by
  rw [physical.derives_iff entry signed, sys.derives_iff hvalid, hsrc]

/-- Soundness from a finite derivation over a certified `SplitSystem` of `physical.system`
to independent generic source evaluation `Generic.SourceSemantics.EvalFn`. -/
theorem split_physical_native_heap_sound {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {sys : SplitSystem F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {name : String} (entry : name ∈ entries)
    {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.system ⟨name, wires, output⟩)
    (derived : sys.Derives (Erasure.rawROM rom)
      (Erasure.message compiled.system ⟨name, wires, output⟩))
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some result) :
    ∃ value heap, Generic.SourceSemantics.EvalFn source.world name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.system rom).decode specialized.program.enums)
        heap value result :=
  physical.native_heap_sound compiled entry valid signed
    (hsrc ▸ sys.derives_sound hvalid derived) arguments decoded

/-- Height-bounded soundness from `sys.DerivesBounded` over a certified `SplitSystem` of
`physical.system` to call-depth-bounded `Generic.OpenSource.EvalFnBounded`. -/
theorem split_physical_native_heap_sound_bounded {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {sys : SplitSystem F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {name : String} (entry : name ∈ entries)
    {rom : WidthROM F} (valid : rom.Valid) {bound : Nat}
    {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.system ⟨name, wires, output⟩)
    (derived : sys.DerivesBounded (Erasure.rawROM rom) bound
      (Erasure.message compiled.system ⟨name, wires, output⟩))
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some result) :
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded source.world
        (bound * (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth)
        name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.system rom).decode specialized.program.enums)
        heap value result :=
  physical.native_heap_sound_bounded compiled entry valid signed
    (hsrc ▸ sys.derivesBounded_sound hvalid derived) arguments decoded

/-- Acyclic memo-checker soundness over a certified `SplitSystem` of `physical.system`
to independent generic source evaluation `Generic.SourceSemantics.EvalFn`. -/
theorem split_physical_memo_acyclic_sound {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {sys : SplitSystem F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {name : String} (entry : name ∈ entries)
    {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F}
    {rows : List (WeightedRow F)}
    (signed : Erasure.Signed compiled.system ⟨name, wires, output⟩)
    (checked : sys.checkMemo (Erasure.rawROM rom)
      (Erasure.message compiled.system ⟨name, wires, output⟩) rows = .ok ())
    (acyclic : (Classical.choice (sys.checkMemo_sound hvalid checked)).Acyclic)
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some result) :
    ∃ value heap, Generic.SourceSemantics.EvalFn source.world name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.system rom).decode specialized.program.enums)
        heap value result :=
  physical.native_heap_sound compiled entry valid signed
    (hsrc ▸ (Classical.choice (sys.checkMemo_sound hvalid checked)).derives_of_acyclic acyclic)
    arguments decoded

/-- Module-level soundness from `sys.Derives` over a certified `SplitSystem` of `physical.system`
to `Modules.Prepared.EvalFn`. -/
theorem split_modules_derives_heap_sound {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {sys : SplitSystem F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (derived : sys.Derives (Erasure.rawROM rom)
      (Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩))
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents
        ((Erasure.typedROM compiled.circuit.system rom).decode compiled.specialized.program.enums)
        heap value result :=
  compiled.physical_heap_sound physical selected valid signed
    (hsrc ▸ sys.derives_sound hvalid derived) arguments decoded

/-- Module-level call-depth-bounded soundness from `sys.DerivesBounded` over a certified
`SplitSystem` of `physical.system` to `Modules.Prepared.EvalFnBounded`. -/
theorem split_modules_derives_heap_sound_bounded {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {sys : SplitSystem F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM F} (valid : rom.Valid) {bound : Nat}
    {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (derived : sys.DerivesBounded (Erasure.rawROM rom) bound
      (Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩))
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap,
      prepared.EvalFnBounded
        (bound * (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
      Represents
        ((Erasure.typedROM compiled.circuit.system rom).decode compiled.specialized.program.enums)
        heap value result := by
  obtain ⟨value, heap, evaluated, related⟩ :=
    split_physical_native_heap_sound_bounded compiled.circuit physical hsrc hvalid
      (Modules.Prepared.entry_mem selected) valid signed derived arguments decoded
  exact ⟨value, heap, ⟨entry, selected, evaluated⟩, related⟩

/-- Module-level acyclic memo-checker soundness over a certified `SplitSystem` of
`physical.system` to `Modules.Prepared.EvalFn`. -/
theorem split_modules_memo_acyclic_sound {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {sys : SplitSystem F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F}
    {rows : List (WeightedRow F)}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (checked : sys.checkMemo (Erasure.rawROM rom)
      (Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) rows = .ok ())
    (acyclic : (Classical.choice (sys.checkMemo_sound hvalid checked)).Acyclic)
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents
        ((Erasure.typedROM compiled.circuit.system rom).decode compiled.specialized.program.enums)
        heap value result :=
  compiled.physical_heap_sound physical selected valid signed
    (hsrc ▸ (Classical.choice (sys.checkMemo_sound hvalid checked)).derives_of_acyclic acyclic)
    arguments decoded

end PhysicalComposition

/-! ## 3. Running `Optimized.Depth` over a Certified `SplitSystem` -/

section DepthOverSplit

variable {F : Type} [Field F] [DecidableEq F]

/-- Branch specialization substitution for a `SplitChipEntry`'s fast branch. -/
def SplitChipEntry.fastSpec (e : SplitChipEntry F) : Var → ArithExpr F :=
  branchSpecSubst e.witness.fastSel e.witness.coldSel (deadZeroVars e.witness.fast.deadZeroSteps)

/-- Branch specialization substitution for a `SplitChipEntry`'s cold branch. -/
def SplitChipEntry.coldSpec (e : SplitChipEntry F) : Var → ArithExpr F :=
  branchSpecSubst e.witness.coldSel e.witness.fastSel (deadZeroVars e.witness.cold.deadZeroSteps)

/-- Project `orig`'s `Depth.SlotKind` list onto a split branch by filtering out sends
certified dead on that branch (`checkSendDead`). -/
def projectSlots (w : BranchWitness F) (spec : Var → ArithExpr F) :
    List (Send F) → List Depth.SlotKind → List Depth.SlotKind
  | [], _ => []
  | _, [] => []
  | so :: restO, k :: restK =>
      if checkSendDead w spec so then
        projectSlots w spec restO restK
      else
        k :: projectSlots w spec restO restK

/-- Project a source `Depth.ChipPlan` onto a split branch: recursive flag is shared
across the logical channel while dead sends' depth slots are dropped. -/
def projectChipPlan (w : BranchWitness F) (spec : Var → ArithExpr F)
    (origSends : List (Send F)) (plan : Depth.ChipPlan) : Depth.ChipPlan :=
  { recursive := plan.recursive
    slots := projectSlots w spec origSends plan.slots }

/-- Projected `Depth.ChipPlan` for `e.fast`. -/
def SplitChipEntry.fastDepthPlan (cfg : Depth.Config) (e : SplitChipEntry F) : Depth.ChipPlan :=
  projectChipPlan e.witness.fast e.fastSpec e.orig.sends (cfg.plan e.orig.name)

/-- Projected `Depth.ChipPlan` for `e.cold`. -/
def SplitChipEntry.coldDepthPlan (cfg : Depth.Config) (e : SplitChipEntry F) : Depth.ChipPlan :=
  projectChipPlan e.witness.cold e.coldSpec e.orig.sends (cfg.plan e.orig.name)

/-- Depth-compiled `(logicalChannel, physicalChip)` entries of a `SplitSystem`. -/
def SplitSystem.depthEntries (cfg : Depth.Config) (sys : SplitSystem F) :
    List (String × Chip F) :=
  sys.unsplit.map (fun c => (c.name, Depth.compileChip cfg.limbs (cfg.plan c.name) c)) ++
    sys.splits.flatMap (fun e =>
      [ (e.orig.name, Depth.compileChip cfg.limbs (e.fastDepthPlan cfg) e.fast),
        (e.orig.name, Depth.compileChip cfg.limbs (e.coldDepthPlan cfg) e.cold) ])

/-- All depth-compiled physical chips of a `SplitSystem`. -/
def SplitSystem.depthChips (cfg : Depth.Config) (sys : SplitSystem F) : List (Chip F) :=
  (sys.depthEntries cfg).map Prod.snd

/-- Look up a depth-compiled physical chip and its logical channel by physical chip name. -/
def SplitSystem.findDepthPhysical? (cfg : Depth.Config) (sys : SplitSystem F)
    (chipName : String) : Option (String × Chip F) :=
  (sys.depthEntries cfg).find? (fun p => p.2.name == chipName)

/-- Inspect one physical row of a depth-compiled `SplitSystem`. -/
def SplitSystem.inspectDepthRow (cfg : Depth.Config) (sys : SplitSystem F)
    (rom : WireROM F) (row : Row F) : Except WitnessError (RuleClaims (Message F)) := do
  let some (channel, chip) := sys.findDepthPhysical? cfg row.chip | throw (.unknownChip row.chip)
  let (_, prems) ← chip.checkRow rom row
  return (logicalReceive channel chip row, prems)

/-- Inspect weighted rows of a depth-compiled `SplitSystem`. -/
def SplitSystem.inspectDepthWeightedRows (cfg : Depth.Config) (sys : SplitSystem F)
    (rom : WireROM F) (rows : List (WeightedRow F)) :
    Except WitnessError (List (RuleClaims (Message F) × Int)) :=
  rows.mapM fun weighted => do
    let claims ← sys.inspectDepthRow cfg rom weighted.row
    return (claims, weighted.multiplicity)

/-- Weighted/memoized LogUp trace checker for running `Depth` over a `SplitSystem`. -/
def SplitSystem.depthCheckMemo (cfg : Depth.Config) (sys : SplitSystem F)
    (rom : WireROM F) (entry : Message F) (rows : List (WeightedRow F)) :
    Except WitnessError Unit := do
  (Depth.system cfg sys.source).checkContext rom entry
  checkChips [] (sys.depthChips cfg)
  let rules ← sys.inspectDepthWeightedRows cfg rom rows
  let ledger := Balance.accumulator
    (fun claim => decide ((Depth.system cfg sys.source).MapClaim claim)) entry rules
  if ledger.isZero then pure () else throw .unbalancedMessages

/-- Lift slot-column values from a depth-compiled branch assignment `ab` back to the
corresponding slot columns of the depth-compiled original chip. -/
def liftSlotAssignment (limbs : List Nat) (w : BranchWitness F) (spec : Var → ArithExpr F)
    (ab : Var → F) :
    Nat → Nat → List (Send F) → List Depth.SlotKind → Var → F
  | _, _, [], _, _ => 0
  | _, _, _, [], _ => 0
  | colO, colB, so :: restO, k :: restK, v =>
      let kw := k.width limbs
      if checkSendDead w spec so then
        liftSlotAssignment limbs w spec ab (colO + kw) colB restO restK v
      else if colO ≤ v ∧ v < colO + kw then
        ab (colB + (v - colO))
      else
        liftSlotAssignment limbs w spec ab (colO + kw) (colB + kw) restO restK v

/-- Lift a full depth-compiled branch assignment `ab` into an assignment for
`Depth.compileChip limbs origPlan orig`. -/
def liftDepthAssignment (limbs : List Nat) (orig branch : Chip F)
    (w : BranchWitness F) (spec : Var → ArithExpr F)
    (origPlan : Depth.ChipPlan) (ab : Var → F) (v : Var) : F :=
  if v < orig.numVars then
    liftAssignment w ab v
  else if origPlan.recursive && v = orig.numVars then
    ab branch.numVars
  else
    liftSlotAssignment limbs w spec ab
      (origPlan.base orig) ((projectChipPlan w spec orig.sends origPlan).base branch)
      orig.sends origPlan.slots v

/-- Lift a depth-compiled branch row into a row of `Depth.compileChip limbs origPlan orig`. -/
def liftDepthRow (limbs : List Nat) (orig branch : Chip F)
    (w : BranchWitness F) (spec : Var → ArithExpr F)
    (origPlan : Depth.ChipPlan) (row : Row F) : Row F :=
  let compiledO := Depth.compileChip limbs origPlan orig
  Row.ofAssignment orig.name compiledO.numVars
    (liftDepthAssignment limbs orig branch w spec origPlan row.assignment)

/-- Lift a physical row of a depth-compiled `SplitSystem` back to `Depth.system cfg sys.source`. -/
def SplitSystem.liftDepthRowToSource (cfg : Depth.Config) (sys : SplitSystem F)
    (row : Row F) : Row F :=
  if sys.unsplit.any (fun c => c.name == row.chip) then row
  else
    match sys.splits.find? (fun e => e.fast.name == row.chip || e.cold.name == row.chip) with
    | none => row
    | some e =>
        if e.fast.name == row.chip then
          liftDepthRow cfg.limbs e.orig e.fast e.witness.fast e.fastSpec (cfg.plan e.orig.name) row
        else
          liftDepthRow cfg.limbs e.orig e.cold e.witness.cold e.coldSpec (cfg.plan e.orig.name) row

def SplitSystem.liftDepthWeightedRowsToSource (cfg : Depth.Config) (sys : SplitSystem F)
    (rows : List (WeightedRow F)) : List (WeightedRow F) :=
  rows.map fun w => ⟨sys.liftDepthRowToSource cfg w.row, w.multiplicity⟩

/-- Project slot-column values from a depth-compiled original chip assignment `ao` onto
the corresponding live slot columns of a split branch. -/
def projSlotAssignment (limbs : List Nat) (w : BranchWitness F) (spec : Var → ArithExpr F)
    (ao : Var → F) :
    Nat → Nat → List (Send F) → List Depth.SlotKind → Var → F
  | _, _, [], _, _ => 0
  | _, _, _, [], _ => 0
  | colO, colB, so :: restO, k :: restK, v =>
      let kw := k.width limbs
      if checkSendDead w spec so then
        projSlotAssignment limbs w spec ao (colO + kw) colB restO restK v
      else if colB ≤ v ∧ v < colB + kw then
        ao (colO + (v - colB))
      else
        projSlotAssignment limbs w spec ao (colO + kw) (colB + kw) restO restK v

/-- Project a full depth-compiled original assignment `ao` into an assignment for
`Depth.compileChip limbs (projectChipPlan w spec orig.sends origPlan) branch`. -/
def projDepthAssignment (limbs : List Nat) (orig branch : Chip F)
    (w : BranchWitness F) (spec : Var → ArithExpr F)
    (origPlan : Depth.ChipPlan) (ao : Var → F) (v : Var) : F :=
  if v < branch.numVars then
    projAssignment w ao v
  else if origPlan.recursive && v = branch.numVars then
    ao orig.numVars
  else
    projSlotAssignment limbs w spec ao
      (origPlan.base orig) ((projectChipPlan w spec orig.sends origPlan).base branch)
      orig.sends origPlan.slots v

/-- Project a depth-compiled original row onto a depth-compiled branch row. -/
def projectDepthRow (limbs : List Nat) (orig branch : Chip F)
    (w : BranchWitness F) (spec : Var → ArithExpr F)
    (origPlan : Depth.ChipPlan) (row : Row F) : Row F :=
  let compiledB := Depth.compileChip limbs (projectChipPlan w spec orig.sends origPlan) branch
  Row.ofAssignment branch.name compiledB.numVars
    (projDepthAssignment limbs orig branch w spec origPlan row.assignment)

/-- Route a row of `Depth.system cfg sys.source` into its depth-compiled split row. -/
def SplitSystem.splitDepthRowFromSource (cfg : Depth.Config) (sys : SplitSystem F)
    (row : Row F) : Row F :=
  match sys.splits.find? (fun e => e.orig.name == row.chip) with
  | none => row
  | some e =>
      if e.witness.fastSel.denote row.assignment = 1 then
        projectDepthRow cfg.limbs e.orig e.fast e.witness.fast e.fastSpec (cfg.plan e.orig.name) row
      else
        projectDepthRow cfg.limbs e.orig e.cold e.witness.cold e.coldSpec (cfg.plan e.orig.name) row

def SplitSystem.splitDepthWeightedRowsFromSource (cfg : Depth.Config) (sys : SplitSystem F)
    (rows : List (WeightedRow F)) : List (WeightedRow F) :=
  rows.map fun w => ⟨sys.splitDepthRowFromSource cfg w.row, w.multiplicity⟩

/-! ### Private structural helpers for depth-row lifting and projection -/

private theorem find?_eq_some_of_nodup_map' {α : Type} (key : α → String)
    {xs : List α} (hnodup : (xs.map key).Nodup) {x : α} (hmem : x ∈ xs) :
    xs.find? (fun y => key y == key x) = some x := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hmem with rfl | htail
      · simp
      · have hne : key y ≠ key x := fun heq =>
          hnodup.1 (List.mem_map.mpr ⟨x, htail, heq.symm⟩)
        have hbeq : (key y == key x) = false := beq_false_of_ne hne
        simp only [List.find?_cons, hbeq]
        exact ih hnodup.2 htail

private theorem checkVarWire_sound' {origNumVars : Nat} {w : BranchWitness F}
    {wo wb : WireValue Var} (h : checkVarWire origNumVars w wo wb = true) (ab : Var → F) :
    wo.map (liftAssignment w ab) = wb.map ab := by
  simp only [checkVarWire, Bool.and_eq_true, beq_iff_eq] at h
  rcases wo with ⟨tyO, wso⟩
  rcases wb with ⟨tyB, wsb⟩
  dsimp only at h
  obtain ⟨rfl, hzip⟩ := h
  obtain ⟨hlen, hitem⟩ := zipAll_spec hzip
  simp only [WireValue.map, WireValue.mk.injEq, true_and]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp only [List.getElem_map]
    have hi := hitem i (by simpa using hi1) (by simpa using hi2)
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    have hliftEq : w.lift.getD (wso[i]'(by simpa using hi1)) (.const 0) =
        .var (wsb[i]'(by simpa using hi2)) := (Polynomial.beq_eq _ _).mp hi.1
    unfold liftAssignment listSubst
    rw [hliftEq]
    rfl

private theorem checkVarWire_complete' {origNumVars : Nat} {w : BranchWitness F}
    {wo wb : WireValue Var} (h : checkVarWire origNumVars w wo wb = true)
    (hlt : ∀ v ∈ wo.words, v < origNumVars) (ao : Var → F) :
    wb.map (projAssignment w ao) = wo.map ao := by
  simp only [checkVarWire, Bool.and_eq_true, beq_iff_eq] at h
  rcases wo with ⟨tyO, wso⟩
  rcases wb with ⟨tyB, wsb⟩
  dsimp only at h
  obtain ⟨rfl, hzip⟩ := h
  obtain ⟨hlen, hitem⟩ := zipAll_spec hzip
  simp only [WireValue.map, WireValue.mk.injEq, true_and]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    have hiO : i < wso.length := by simpa using hi2
    have hiB : i < wsb.length := by simpa using hi1
    simp only [List.getElem_map]
    have hi := hitem i hiO hiB
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    have hltO : wso[i] < origNumVars := hlt wso[i] (List.getElem_mem hiO)
    have hprojGet : w.proj.getD wsb[i] origNumVars = wso[i] := hi.2
    have hprojLt : wsb[i] < w.proj.length := by
      by_contra hge
      have hnone : w.proj[wsb[i]]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
      rw [List.getD_eq_getElem?_getD, hnone, Option.getD_none] at hprojGet
      exact Nat.ne_of_gt hltO hprojGet
    have hproj0 : w.proj.getD wsb[i] 0 = wso[i] := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hprojLt] using hprojGet
    unfold projAssignment
    rw [hproj0]

private theorem checkPolyWire_sound' {w : BranchWitness F} {spec : Var → ArithExpr F}
    {wo wb : WireValue (ArithExpr F)} (h : checkPolyWire w spec wo wb = true) (ab : Var → F) :
    wo.map (ArithExpr.denote (liftAssignment w ab)) = wb.map (ArithExpr.denote ab) := by
  simp only [checkPolyWire, Bool.and_eq_true, beq_iff_eq] at h
  rcases wo with ⟨tyO, wso⟩
  rcases wb with ⟨tyB, wsb⟩
  dsimp only at h
  obtain ⟨rfl, hzip⟩ := h
  obtain ⟨hlen, hitem⟩ := zipAll_spec hzip
  simp only [WireValue.map, WireValue.mk.injEq, true_and]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp only [List.getElem_map]
    have hi := hitem i (by simpa using hi1) (by simpa using hi2)
    simp only [Bool.and_eq_true] at hi
    have heq := evalIdent_denote hi.1 ab
    rwa [Polynomial.denote_subst] at heq

private theorem checkPolyWire_complete' {w : BranchWitness F} {spec : Var → ArithExpr F}
    {wo wb : WireValue (ArithExpr F)} {ao : Var → F}
    (h : checkPolyWire w spec wo wb = true)
    (hspec : ∀ e : ArithExpr F, (Polynomial.subst spec e).denote ao = e.denote ao) :
    wb.map (ArithExpr.denote (projAssignment w ao)) = wo.map (ArithExpr.denote ao) := by
  simp only [checkPolyWire, Bool.and_eq_true, beq_iff_eq] at h
  rcases wo with ⟨tyO, wso⟩
  rcases wb with ⟨tyB, wsb⟩
  dsimp only at h
  obtain ⟨rfl, hzip⟩ := h
  obtain ⟨hlen, hitem⟩ := zipAll_spec hzip
  simp only [WireValue.map, WireValue.mk.injEq, true_and]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp only [List.getElem_map]
    have hi := hitem i (by simpa using hi2) (by simpa using hi1)
    simp only [Bool.and_eq_true] at hi
    have heq := evalIdent_denote hi.2 ao
    rw [Polynomial.denote_subst, hspec] at heq
    exact heq

omit [DecidableEq F] in
private theorem arithExpr_denote_congr_inBounds {n : Nat} {a b : Var → F}
    (hagree : ∀ id < n, a id = b id) :
    ∀ {e : ArithExpr F}, e.inBounds n = true → e.denote a = e.denote b
  | .const _, _ => rfl
  | .var id, h => by
      have hid : id < n := by
        simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using h
      exact hagree id hid
  | .add x y, h => by
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at h
      simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
        arithExpr_denote_congr_inBounds hagree h.1, arithExpr_denote_congr_inBounds hagree h.2]
  | .sub x y, h => by
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at h
      simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
        arithExpr_denote_congr_inBounds hagree h.1, arithExpr_denote_congr_inBounds hagree h.2]
  | .mul x y, h => by
      simp only [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, Bool.and_eq_true] at h
      simp only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote,
        arithExpr_denote_congr_inBounds hagree h.1, arithExpr_denote_congr_inBounds hagree h.2]

omit [DecidableEq F] in
private theorem send_congr_inBounds {n : Nat} {a b : Var → F}
    (hagree : ∀ id < n, a id = b id) {s : Send F} (hs : s.inBounds n = true) :
    s.enable.denote a = s.enable.denote b ∧ s.message a = s.message b := by
  simp only [Send.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  refine ⟨arithExpr_denote_congr_inBounds hagree hs.1.2, ?_⟩
  simp only [Send.message]
  congr 1
  · apply List.map_congr_left
    intro w hw
    apply WireValue.map_congr
    intro e he
    exact arithExpr_denote_congr_inBounds hagree (hs.2 e (List.mem_flatMap.mpr ⟨w, hw, he⟩))
  · apply WireValue.map_congr
    intro v hv
    exact hagree v (hs.1.1 v hv)

private theorem checkSendMatch_sound' {origNumVars : Nat} {w : BranchWitness F}
    {spec : Var → ArithExpr F} {so sb : Send F}
    (hm : checkSendMatch origNumVars w spec so sb = true) (ab : Var → F) :
    so.channel = sb.channel ∧
      so.enable.denote (liftAssignment w ab) = sb.enable.denote ab ∧
      so.message (liftAssignment w ab) = sb.message ab := by
  simp only [checkSendMatch, Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨hch, henL⟩, _⟩, hargs⟩, hres⟩ := hm
  refine ⟨hch, ?_, ?_⟩
  · have h := evalIdent_denote henL ab
    rwa [Polynomial.denote_subst] at h
  · simp only [Send.message, hch]
    congr 1
    · obtain ⟨hlen, hitem⟩ := zipAll_spec hargs
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        simp only [List.getElem_map]
        exact checkPolyWire_sound' (hitem i (by simpa using hi1) (by simpa using hi2)) ab
    · exact checkVarWire_sound' hres ab

private theorem checkSendMatch_complete' {origNumVars : Nat} {w : BranchWitness F}
    {spec : Var → ArithExpr F} {so sb : Send F} {ao : Var → F}
    (hm : checkSendMatch origNumVars w spec so sb = true)
    (hlt : ∀ v ∈ so.result.words, v < origNumVars)
    (hspec : ∀ e : ArithExpr F, (Polynomial.subst spec e).denote ao = e.denote ao) :
    sb.channel = so.channel ∧
      sb.enable.denote (projAssignment w ao) = so.enable.denote ao ∧
      sb.message (projAssignment w ao) = so.message ao := by
  simp only [checkSendMatch, Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨hch, _⟩, henP⟩, hargs⟩, hres⟩ := hm
  refine ⟨hch.symm, ?_, ?_⟩
  · have h := evalIdent_denote henP ao
    rw [Polynomial.denote_subst, hspec] at h
    exact h
  · simp only [Send.message, hch]
    congr 1
    · obtain ⟨hlen, hitem⟩ := zipAll_spec hargs
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        simp only [List.getElem_map]
        exact checkPolyWire_complete' (hitem i (by simpa using hi2) (by simpa using hi1)) hspec
    · exact checkVarWire_complete' hres hlt ao

omit [DecidableEq F] in
private theorem gapExpr_congr_shift (a b : Var → F) :
    ∀ (limbs : List Nat) (colO colB : Nat),
      (∀ offset < limbs.length, a (colO + offset) = b (colB + offset)) →
      Scalar.Circuit.ArithExpr.denote a (Depth.gapExpr limbs colO) =
        Scalar.Circuit.ArithExpr.denote b (Depth.gapExpr limbs colB)
  | [], _, _, _ => rfl
  | w :: ws, colO, colB, h => by
      simp only [Depth.gapExpr, Scalar.Circuit.ArithExpr.denote]
      have h0 : a colO = b colB := by simpa using h 0 (by simp)
      have htail := gapExpr_congr_shift a b ws (colO + 1) (colB + 1) fun offset ho => by
        have := h (offset + 1) (by simp; omega)
        simpa only [Nat.add_assoc, Nat.add_comm 1 offset] using this
      rw [h0, htail]

private theorem limbChecks_filterMap_disabled (a : Var → F) (enable : ArithExpr F)
    (hoff : enable.denote a ≠ 1) :
    ∀ (limbs : List Nat) (col : Nat),
      (Depth.limbChecks limbs col enable).filterMap (Depth.enabled a) = []
  | [], _ => rfl
  | w :: ws, col => by
      simp only [Depth.limbChecks, List.filterMap_cons, Depth.enabled, Depth.rangeSend_enable,
        hoff, ↓reduceIte]
      exact limbChecks_filterMap_disabled a enable hoff ws (col + 1)

private theorem limbChecks_filterMap_congr (a b : Var → F) (enO enB : ArithExpr F)
    (hen : enO.denote a = enB.denote b) :
    ∀ (limbs : List Nat) (colO colB : Nat),
      (∀ offset < limbs.length, a (colO + offset) = b (colB + offset)) →
      (Depth.limbChecks limbs colO enO).filterMap (Depth.enabled a) =
        (Depth.limbChecks limbs colB enB).filterMap (Depth.enabled b)
  | [], _, _, _ => rfl
  | w :: ws, colO, colB, h => by
      have h0 : a colO = b colB := by simpa using h 0 (by simp)
      have htail := limbChecks_filterMap_congr a b enO enB hen ws (colO + 1) (colB + 1)
        fun offset ho => by
          have := h (offset + 1) (by simp; omega)
          simpa only [Nat.add_assoc, Nat.add_comm 1 offset] using this
      simp only [Depth.limbChecks, List.filterMap_cons, Depth.enabled, Depth.rangeSend_enable,
        Depth.rangeSend_message, hen, h0, htail]

private theorem projectSlots_length_and_intra {origNumVars : Nat} {w : BranchWitness F}
    {spec : Var → ArithExpr F} :
    ∀ {sendsO sendsB : List (Send F)} {slotsO : List Depth.SlotKind},
      checkSendsAlign origNumVars w spec sendsO sendsB = true →
      slotsO.length = sendsO.length →
      (projectSlots w spec sendsO slotsO).length = sendsB.length ∧
        ∀ p ∈ sendsB.zip (projectSlots w spec sendsO slotsO),
          ∃ so, (so, p.2) ∈ sendsO.zip slotsO
  | [], sendsB, slotsO, halign, hlen => by
      cases sendsB with
      | nil =>
          cases slotsO with
          | nil => exact ⟨rfl, fun _ hp => by cases hp⟩
          | cons _ _ => simp at hlen
      | cons _ _ => simp [checkSendsAlign] at halign
  | so :: restO, sendsB, slotsO, halign, hlen => by
      cases slotsO with
      | nil => simp at hlen
      | cons k restK =>
          have hlen' : restK.length = restO.length := by simpa using hlen
          cases sendsB with
          | nil =>
              simp only [checkSendsAlign, Bool.and_eq_true] at halign
              simp only [projectSlots, halign.1, ↓reduceIte]
              obtain ⟨hl, hi⟩ := projectSlots_length_and_intra halign.2 hlen'
              exact ⟨hl, fun p hp => by
                obtain ⟨s, hs⟩ := hi p hp
                exact ⟨s, List.mem_cons_of_mem _ hs⟩⟩
          | cons sb restB =>
              simp only [checkSendsAlign] at halign
              by_cases hdead : checkSendDead w spec so = true
              · simp only [hdead, ↓reduceIte] at halign
                simp only [projectSlots, hdead, ↓reduceIte]
                obtain ⟨hl, hi⟩ := projectSlots_length_and_intra halign hlen'
                exact ⟨hl, fun p hp => by
                  obtain ⟨s, hs⟩ := hi p hp
                  exact ⟨s, List.mem_cons_of_mem _ hs⟩⟩
              · have hdeadF : checkSendDead w spec so = false := Bool.eq_false_iff.mpr hdead
                simp only [hdeadF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at halign
                simp only [projectSlots, hdeadF, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨hl, hi⟩ := projectSlots_length_and_intra halign.2 hlen'
                refine ⟨by simp [hl], fun p hp => ?_⟩
                simp only [List.zip_cons_cons, List.mem_cons] at hp
                rcases hp with rfl | hp
                · exact ⟨so, List.mem_cons_self⟩
                · obtain ⟨s, hs⟩ := hi p hp
                  exact ⟨s, List.mem_cons_of_mem _ hs⟩

/-- Generalized send-alignment lemma covering both lifting (`ao` from `ab`) and
projection (`ab` from `ao`) of `Depth.mainSends` and `Depth.rangeSends`. -/
private theorem aligned_depth_sends_eq {orig branch : Chip F}
    {w : BranchWitness F} {spec : Var → ArithExpr F}
    {limbs : List Nat} {ao ab : Var → F}
    (hdeadOff : ∀ so, checkSendDead w spec so = true → so.inBounds orig.numVars = true →
      so.enable.denote ao ≠ 1)
    (hmatch : ∀ so sb, checkSendMatch orig.numVars w spec so sb = true →
      so.inBounds orig.numVars = true → sb.inBounds branch.numVars = true →
      so.enable.denote ao = sb.enable.denote ab ∧ so.message ao = sb.message ab) :
    ∀ {sendsO sendsB : List (Send F)} {slotsO : List Depth.SlotKind} (colO colB : Nat),
      checkSendsAlign orig.numVars w spec sendsO sendsB = true →
      slotsO.length = sendsO.length →
      (∀ s ∈ sendsO, s.inBounds orig.numVars = true) →
      (∀ s ∈ sendsB, s.inBounds branch.numVars = true) →
      (∀ p ∈ sendsO.zip slotsO, (p.2 = .exact ∨ p.2 = .gap) → ao orig.numVars = ab branch.numVars) →
      ((∀ v, colO ≤ v → ao v = liftSlotAssignment limbs w spec ab colO colB sendsO slotsO v) ∨
       (∀ v, colB ≤ v → ab v = projSlotAssignment limbs w spec ao colO colB sendsO slotsO v)) →
      (Depth.mainSends limbs (.var orig.numVars) colO (sendsO.zip slotsO)).filterMap
          (Depth.enabled ao) =
        (Depth.mainSends limbs (.var branch.numVars) colB
          (sendsB.zip (projectSlots w spec sendsO slotsO))).filterMap (Depth.enabled ab) ∧
      (Depth.rangeSends limbs colO (sendsO.zip slotsO)).filterMap (Depth.enabled ao) =
        (Depth.rangeSends limbs colB
          (sendsB.zip (projectSlots w spec sendsO slotsO))).filterMap (Depth.enabled ab)
  | [], sendsB, slotsO, _, _, halign, hlen, _, _, _, _ => by
      cases sendsB with
      | nil =>
          cases slotsO with
          | nil => simp [Depth.mainSends, Depth.rangeSends, projectSlots]
          | cons _ _ => simp at hlen
      | cons _ _ => simp [checkSendsAlign] at halign
  | so :: restO, sendsB, slotsO, colO, colB, halign, hlen, hboundsO, hboundsB, hdepth, hslots => by
      cases slotsO with
      | nil => simp at hlen
      | cons k restK =>
          have hlen' : restK.length = restO.length := by simpa using hlen
          have hsoIn : so.inBounds orig.numVars = true := hboundsO so List.mem_cons_self
          have hrestInO : ∀ s ∈ restO, s.inBounds orig.numVars = true :=
            fun s hs => hboundsO s (List.mem_cons_of_mem _ hs)
          have hdepthTail : ∀ p ∈ restO.zip restK,
              (p.2 = .exact ∨ p.2 = .gap) → ao orig.numVars = ab branch.numVars :=
            fun p hp hi => hdepth p (List.mem_cons_of_mem _ hp) hi
          by_cases hdead : checkSendDead w spec so = true
          · have halignRest : checkSendsAlign orig.numVars w spec restO sendsB = true := by
              cases sendsB with
              | nil => exact (Bool.and_eq_true _ _ |>.mp halign).2
              | cons _ _ => simpa [checkSendsAlign, hdead] using halign
            have hslotsTail := hslots.imp
              (fun hL v (hv : colO + k.width limbs ≤ v) => by
                simpa [liftSlotAssignment, hdead] using hL v (Nat.le_trans (Nat.le_add_right _ _) hv))
              (fun hR v (hv : colB ≤ v) => by
                simpa [projSlotAssignment, hdead] using hR v hv)
            have ih := aligned_depth_sends_eq hdeadOff hmatch (colO + k.width limbs) colB
              halignRest hlen' hrestInO hboundsB hdepthTail hslotsTail
            have hoff := hdeadOff so hdead hsoIn
            simp only [List.zip_cons_cons, Depth.mainSends, Depth.rangeSends, projectSlots,
              hdead, ↓reduceIte, List.filterMap_cons, List.filterMap_append]
            refine ⟨by simp only [Depth.enabled, Depth.extend_enable, hoff, ↓reduceIte]; exact ih.1, ?_⟩
            have hrangeNil : (if k = .gap then Depth.limbChecks limbs colO so.enable else []).filterMap
                (Depth.enabled ao) = [] := by
              split_ifs
              · exact limbChecks_filterMap_disabled ao so.enable hoff limbs colO
              · rfl
            rw [hrangeNil, List.nil_append]; exact ih.2
          · have hdeadF : checkSendDead w spec so = false := Bool.eq_false_iff.mpr hdead
            cases sendsB with
            | nil => simp only [checkSendsAlign, hdeadF, Bool.false_and] at halign; cases halign
            | cons sb restB =>
                simp only [checkSendsAlign, hdeadF, Bool.false_eq_true, ↓reduceIte,
                  Bool.and_eq_true] at halign
                have hsbIn : sb.inBounds branch.numVars = true := hboundsB sb List.mem_cons_self
                have hrestInB : ∀ s ∈ restB, s.inBounds branch.numVars = true :=
                  fun s hs => hboundsB s (List.mem_cons_of_mem _ hs)
                have hslotsTail := hslots.imp
                  (fun hL v (hv : colO + k.width limbs ≤ v) => by
                    have hnot : ¬ (colO ≤ v ∧ v < colO + k.width limbs) := fun h => by omega
                    simpa [liftSlotAssignment, hdeadF, hnot] using hL v (Nat.le_trans (Nat.le_add_right _ _) hv))
                  (fun hR v (hv : colB + k.width limbs ≤ v) => by
                    have hnot : ¬ (colB ≤ v ∧ v < colB + k.width limbs) := fun h => by omega
                    simpa [projSlotAssignment, hdeadF, hnot] using hR v (Nat.le_trans (Nat.le_add_right _ _) hv))
                have ih := aligned_depth_sends_eq hdeadOff hmatch
                  (colO + k.width limbs) (colB + k.width limbs)
                  halign.2 hlen' hrestInO hrestInB hdepthTail hslotsTail
                obtain ⟨henEq, hmsgEq⟩ := hmatch so sb halign.1 hsoIn hsbIn
                have hslotShift : ∀ offset < k.width limbs,
                    ao (colO + offset) = ab (colB + offset) := by
                  intro offset hoff
                  rcases hslots with hL | hR
                  · have hin : colO ≤ colO + offset ∧ colO + offset < colO + k.width limbs := by omega
                    simpa [liftSlotAssignment, hdeadF, hin] using hL (colO + offset) (Nat.le_add_right _ _)
                  · have hin : colB ≤ colB + offset ∧ colB + offset < colB + k.width limbs := by omega
                    symm
                    simpa [projSlotAssignment, hdeadF, hin] using hR (colB + offset) (Nat.le_add_right _ _)
                simp only [List.zip_cons_cons, Depth.mainSends, Depth.rangeSends, projectSlots,
                  hdeadF, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, List.filterMap_append]
                constructor
                · have hhead :
                      Depth.enabled ao (Depth.Send.extend so (Depth.extra limbs (.var orig.numVars) k colO)) =
                      Depth.enabled ab (Depth.Send.extend sb (Depth.extra limbs (.var branch.numVars) k colB)) := by
                    unfold Depth.enabled
                    rw [Depth.extend_enable, Depth.extend_enable, henEq]
                    by_cases hon : sb.enable.denote ab = 1
                    · simp only [hon, ↓reduceIte, Option.some.injEq]
                      have hch : so.channel = sb.channel := by
                        simpa [Send.message] using congrArg Message.channel hmsgEq
                      cases k with
                      | plain => exact hmsgEq
                      | exact =>
                          have hd := hdepth (so, .exact) List.mem_cons_self (Or.inl rfl)
                          simp only [Depth.extra, Depth.extend_message, hmsgEq,
                            ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
                          rw [hch, hd]
                      | gap =>
                          have hd := hdepth (so, .gap) List.mem_cons_self (Or.inr rfl)
                          have hgap := gapExpr_congr_shift ao ab limbs colO colB hslotShift
                          simp only [Depth.extra, Depth.extend_message, hmsgEq,
                            ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
                          rw [hch, hd, hgap]
                      | external =>
                          have h0 : ao colO = ab colB := by
                            simpa using hslotShift 0 (by simp [Depth.SlotKind.width])
                          simp only [Depth.extra, Depth.extend_message, hmsgEq,
                            ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
                          rw [hch, h0]
                    · simp [hon]
                  rw [hhead, ih.1]
                · have hrange :
                      (if k = .gap then Depth.limbChecks limbs colO so.enable else []).filterMap
                          (Depth.enabled ao) =
                      (if k = .gap then Depth.limbChecks limbs colB sb.enable else []).filterMap
                          (Depth.enabled ab) := by
                    cases k with
                    | gap =>
                        simpa using limbChecks_filterMap_congr ao ab so.enable sb.enable
                          henEq limbs colO colB hslotShift
                    | plain | exact | external => rfl
                  rw [hrange, ih.2]

omit [DecidableEq F] in
/-- Well-formedness of any `Depth.compileChip limbs plan chip` given `chip.wellFormed` and
intra-SCC recursiveness. -/
private theorem compileChip_wellFormed_of_intra (limbs : List Nat) (plan : Depth.ChipPlan)
    (chip : Chip F) (hformed : chip.wellFormed = true)
    (hintra : ∀ p ∈ chip.sends.zip plan.slots,
      p.2 = .exact ∨ p.2 = .gap → plan.recursive = true) :
    (Depth.compileChip limbs plan chip).wellFormed = true := by
  let pairs := chip.sends.zip plan.slots
  let bound := Depth.nextColumn limbs (plan.base chip) pairs
  have hbase : plan.base chip ≤ bound := Depth.nextColumn_ge limbs _ _
  have hgrow : chip.numVars ≤ bound := le_trans (by unfold Depth.ChipPlan.base; split <;> omega) hbase
  simp only [Chip.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hformed
  obtain ⟨⟨⟨⟨hinputs, houtput⟩, hconstraints⟩, hsends⟩, hmemory⟩ := hformed
  have hsendMono : ∀ {s : Send F} {a b : Nat}, a ≤ b → s.inBounds a = true → s.inBounds b = true := by
    intro s a b hab hs
    simp only [Send.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs ⊢
    exact ⟨⟨fun x hx => lt_of_lt_of_le (hs.1.1 x hx) hab,
      Scalar.Circuit.ArithExpr.inBounds_mono hab hs.1.2⟩,
      fun e he => Scalar.Circuit.ArithExpr.inBounds_mono hab (hs.2 e he)⟩
  have hgapIn : ∀ (ls : List Nat) (col : Nat), col + ls.length ≤ bound →
      (Depth.gapExpr (F := F) ls col).inBounds bound = true := by
    intro ls
    induction ls with
    | nil => intro _ _; rfl
    | cons _ rest ih =>
        intro col hc
        have h1 : col < bound := by simp at hc; omega
        have h2 := ih (col + 1) (by simp at hc; omega)
        simp [Depth.gapExpr, Scalar.Circuit.ArithExpr.inBounds, h1, h2]
  have hlimbIn : ∀ (ls : List Nat) (col : Nat) (en : ArithExpr F),
      col + ls.length ≤ bound → en.inBounds bound = true →
      ∀ s ∈ Depth.limbChecks ls col en, s.inBounds bound = true := by
    intro ls
    induction ls with
    | nil => intro _ _ _ _ _ hs; cases hs
    | cons _ rest ih =>
        intro col en hc hen s hs
        simp only [Depth.limbChecks, List.mem_cons] at hs
        rcases hs with rfl | hs
        · have h1 : col < bound := by simp at hc; omega
          simp [Depth.rangeSend, Send.inBounds, Depth.unitWire, hen,
            Scalar.Circuit.ArithExpr.inBounds, h1]
        · exact ih (col + 1) en (by simp at hc; omega) hen s hs
  have hsendsIn : ∀ (col : Nat) (ps : List (Send F × Depth.SlotKind)),
      Depth.nextColumn limbs col ps ≤ bound →
      (∀ p ∈ ps, p.1.inBounds bound = true) →
      (∀ p ∈ ps, p.2 = .exact ∨ p.2 = .gap → chip.numVars < bound) →
      (∀ s ∈ Depth.mainSends limbs (.var chip.numVars) col ps, s.inBounds bound = true) ∧
      (∀ s ∈ Depth.rangeSends limbs col ps, s.inBounds bound = true) := by
    intro col ps
    induction ps generalizing col with
    | nil => intro _ _ _; simp [Depth.mainSends, Depth.rangeSends]
    | cons p rest ih =>
        rcases p with ⟨send, kind⟩
        intro hnext hps hdep
        have htail := ih (col + kind.width limbs) (by simpa [Depth.nextColumn] using hnext)
          (fun q hq => hps q (List.mem_cons_of_mem _ hq))
          (fun q hq hk => hdep q (List.mem_cons_of_mem _ hq) hk)
        have hhere : col + kind.width limbs ≤ bound :=
          le_trans (Depth.nextColumn_ge limbs _ rest) (by simpa [Depth.nextColumn] using hnext)
        have hsend : send.inBounds bound = true := hps (send, kind) List.mem_cons_self
        have hExtIn : ∀ {e : ArithExpr F}, e.inBounds bound = true →
            (Depth.Send.extend send (some e)).inBounds bound = true := by
          intro e he
          simp only [Depth.Send.extend, Send.inBounds, Bool.and_eq_true, List.all_eq_true,
            List.flatMap_append, List.mem_append] at hsend ⊢
          refine ⟨hsend.1, fun x hx => ?_⟩
          rcases hx with hx | hx
          · exact hsend.2 x hx
          · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_singleton] at hx
            subst hx; exact he
        constructor
        · intro s hs
          simp only [Depth.mainSends, List.mem_cons] at hs
          rcases hs with rfl | hs
          · cases kind with
            | plain => exact hsend
            | exact =>
                have hlt := hdep (send, .exact) List.mem_cons_self (Or.inl rfl)
                exact hExtIn (by simp [Scalar.Circuit.ArithExpr.inBounds, hlt])
            | gap =>
                have hlt := hdep (send, .gap) List.mem_cons_self (Or.inr rfl)
                simp only [Depth.SlotKind.width] at hhere
                have hg := hgapIn limbs col hhere
                exact hExtIn (by simp [Scalar.Circuit.ArithExpr.inBounds, hlt, hg])
            | external =>
                simp only [Depth.SlotKind.width] at hhere
                exact hExtIn (by simp [Scalar.Circuit.ArithExpr.inBounds, show col < bound by omega])
          · exact htail.1 s hs
        · intro s hs
          simp only [Depth.rangeSends, List.mem_append] at hs
          rcases hs with hs | hs
          · split_ifs at hs with hgap
            · subst hgap
              simp only [Depth.SlotKind.width] at hhere
              have hen : send.enable.inBounds bound = true := by
                simp only [Send.inBounds, Bool.and_eq_true] at hsend
                exact hsend.1.2
              exact hlimbIn limbs col send.enable hhere hen s hs
            · cases hs
          · exact htail.2 s hs
  have hdepPairs : ∀ p ∈ pairs, p.2 = .exact ∨ p.2 = .gap → chip.numVars < bound := by
    intro p hp hk
    have hrec : plan.recursive = true := hintra p hp hk
    have : plan.base chip = chip.numVars + 1 := by simp [Depth.ChipPlan.base, hrec]
    omega
  have hsendsAll := hsendsIn (plan.base chip) pairs le_rfl
    (fun p hp => hsendMono hgrow (hsends p.1 (List.of_mem_zip hp).1)) hdepPairs
  simp only [Depth.compileChip, Chip.wellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_append]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    refine decide_eq_true ?_
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
    split at ha
    · rename_i hrec
      rcases List.mem_append.mp ha with ha | ha
      · exact lt_of_lt_of_le (hinputs x (List.mem_flatMap.mpr ⟨a, ha, hxa⟩)) hgrow
      · have : plan.base chip = chip.numVars + 1 := by simp [Depth.ChipPlan.base, hrec]
        simp only [List.mem_singleton] at ha
        subst ha
        simp only [List.mem_singleton] at hxa
        subst hxa
        exact lt_of_lt_of_le (by omega : chip.numVars < plan.base chip) hbase
    · exact lt_of_lt_of_le (hinputs x (List.mem_flatMap.mpr ⟨a, ha, hxa⟩)) hgrow
  · exact fun x hx => Scalar.Circuit.ArithExpr.inBounds_mono hgrow (houtput x hx)
  · exact fun x hx => Scalar.Circuit.ArithExpr.inBounds_mono hgrow (hconstraints x hx)
  · rintro s (hs | hs)
    · exact hsendsAll.1 s hs
    · exact hsendsAll.2 s hs
  · intro m hm
    have hm' := hmemory m hm
    simp only [MemoryLookup.inBounds, Bool.and_eq_true, List.all_eq_true] at hm' ⊢
    exact ⟨⟨Scalar.Circuit.ArithExpr.inBounds_mono hgrow hm'.1.1,
      Scalar.Circuit.ArithExpr.inBounds_mono hgrow hm'.1.2⟩,
      fun x hx => Scalar.Circuit.ArithExpr.inBounds_mono hgrow (hm'.2 x hx)⟩

omit [DecidableEq F] in
private theorem compileChip_conclusion_aligned {orig branch : Chip F}
    {limbs : List Nat} {origPlan branchPlan : Depth.ChipPlan} {ao ab : Var → F}
    (hrecEq : branchPlan.recursive = origPlan.recursive)
    (hconc : orig.conclusion ao = logicalConclusion orig.name branch ab)
    (hdepth : origPlan.recursive = true → ao orig.numVars = ab branch.numVars) :
    (Depth.compileChip limbs origPlan orig).conclusion ao =
      logicalConclusion orig.name (Depth.compileChip limbs branchPlan branch) ab := by
  unfold logicalConclusion
  unfold Depth.compileChip Chip.conclusion
  dsimp only
  by_cases hrec : origPlan.recursive = true
  · have hrecB : branchPlan.recursive = true := hrecEq.trans hrec
    simp only [hrec, hrecB, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
    have hargs : orig.inputs.map (WireValue.map ao) = branch.inputs.map (WireValue.map ab) := by
      simpa [Chip.conclusion, logicalConclusion] using congrArg Message.args hconc
    have hout : orig.output.map (ArithExpr.denote ao) = branch.output.map (ArithExpr.denote ab) := by
      simpa [Chip.conclusion, logicalConclusion] using congrArg Message.result hconc
    rw [hargs, hout]
    simp only [WireValue.map, List.map_cons, List.map_nil, hdepth hrec]
  · have hrecF : origPlan.recursive = false := Bool.eq_false_iff.mpr hrec
    have hrecBF : branchPlan.recursive = false := hrecEq.trans hrecF
    simpa [hrecF, hrecBF, Chip.conclusion, logicalConclusion] using hconc

/-- Row-level depth-lifting soundness for one split branch: any valid row of
`Depth.compileChip limbs branchPlan branch` lifts to a valid row of
`Depth.compileChip limbs origPlan orig` with identical logical receive and premises. -/
theorem checkBranch_liftDepthRow {orig branch : Chip F} {activeSel inactiveSel : ArithExpr F}
    {w : BranchWitness F} (hbranch : checkBranch orig branch activeSel inactiveSel w = true)
    {limbs : List Nat} {origPlan : Depth.ChipPlan}
    (hlenO : origPlan.slots.length = orig.sends.length)
    (hintra : ∀ p ∈ orig.sends.zip origPlan.slots,
      p.2 = .exact ∨ p.2 = .gap → origPlan.recursive = true)
    (rom : WireROM F) (row : Row F)
    (hval : (Depth.compileChip limbs
      (projectChipPlan w (branchSpecSubst activeSel inactiveSel (deadZeroVars w.deadZeroSteps))
        orig.sends origPlan) branch).ValidRow rom row) :
    let spec := branchSpecSubst activeSel inactiveSel (deadZeroVars w.deadZeroSteps)
    let branchPlan := projectChipPlan w spec orig.sends origPlan
    let compiledO := Depth.compileChip limbs origPlan orig
    let compiledB := Depth.compileChip limbs branchPlan branch
    let lifted := liftDepthRow limbs orig branch w spec origPlan row
    lifted.chip = orig.name ∧
      compiledO.ValidRow rom lifted ∧
      compiledO.receive lifted = logicalReceive orig.name compiledB row ∧
      compiledO.premises lifted = compiledB.premises row := by
  set spec := branchSpecSubst activeSel inactiveSel (deadZeroVars w.deadZeroSteps)
  set branchPlan := projectChipPlan w spec orig.sends origPlan
  set compiledO := Depth.compileChip limbs origPlan orig
  set compiledB := Depth.compileChip limbs branchPlan branch
  have hbranch' := hbranch
  simp only [checkBranch, Bool.and_eq_true] at hbranch'
  have horigWf : orig.wellFormed = true := hbranch'.1.1.1.1.1.1.1.1.1.1.1.1
  have hbranchWf : branch.wellFormed = true := hbranch'.1.1.1.1.1.1.1.1.1.1.1.2
  have halign : checkSendsAlign orig.numVars w spec orig.sends branch.sends = true := hbranch'.1.2
  have hcompiledOWf : compiledO.wellFormed = true :=
    compileChip_wellFormed_of_intra limbs origPlan orig horigWf hintra
  have hvalBranch : branch.ValidAssignment rom row.assignment :=
    (Depth.compileChip_valid limbs branchPlan branch rom row.assignment).mp ⟨hval.2.2.1, hval.2.2.2⟩
  obtain ⟨hvalLift, hconcLift, _⟩ := checkBranch_sound hbranch rom row.assignment hvalBranch
  set ao := liftDepthAssignment limbs orig branch w spec origPlan row.assignment
  have hagree : ∀ id < orig.numVars, ao id = liftAssignment w row.assignment id := by
    intro id hid; simp [ao, liftDepthAssignment, hid]
  have hagreeOrig := orig.agree (a := ao) (b := liftAssignment w row.assignment)
    (fun id hm => hagree id (orig.wellFormed_variables horigWf id hm)) rom
  have hvalAo : compiledO.ValidAssignment rom ao :=
    (Depth.compileChip_valid limbs origPlan orig rom ao).mpr (hagreeOrig.1.mpr hvalLift)
  have hdepthEq : origPlan.recursive = true → ao orig.numVars = row.assignment branch.numVars := by
    intro hrec; simp [ao, liftDepthAssignment, hrec]
  have hslots : ∀ v, origPlan.base orig ≤ v →
      ao v = liftSlotAssignment limbs w spec row.assignment
        (origPlan.base orig) (branchPlan.base branch) orig.sends origPlan.slots v := by
    intro v hv
    unfold Depth.ChipPlan.base at hv
    by_cases hrec : origPlan.recursive = true
    · simp only [hrec, ↓reduceIte] at hv
      simp [ao, liftDepthAssignment, show ¬ v < orig.numVars by omega, hrec,
        show v ≠ orig.numVars by omega, branchPlan]
    · have hrecF : origPlan.recursive = false := Bool.eq_false_iff.mpr hrec
      simp only [hrecF, Bool.false_eq_true, ↓reduceIte] at hv
      simp [ao, liftDepthAssignment, show ¬ v < orig.numVars by omega, hrecF, branchPlan]
  have hsendsInO : ∀ s ∈ orig.sends, s.inBounds orig.numVars = true := by
    simp only [Chip.wellFormed, Bool.and_eq_true, List.all_eq_true] at horigWf; exact horigWf.1.2
  have hsendsInB : ∀ s ∈ branch.sends, s.inBounds branch.numVars = true := by
    simp only [Chip.wellFormed, Bool.and_eq_true, List.all_eq_true] at hbranchWf; exact hbranchWf.1.2
  obtain ⟨hmain, hrange⟩ := aligned_depth_sends_eq
    (ao := ao) (ab := row.assignment)
    (fun so hdead hsoIn => by
      have hc := (send_congr_inBounds hagree hsoIn).1
      have h0 := isZeroExpr_denote (Bool.and_eq_true _ _ |>.mp hdead).1 row.assignment
      rw [Polynomial.denote_subst] at h0
      have h0' : so.enable.denote (liftAssignment w row.assignment) = 0 := h0
      rw [hc, h0']; exact zero_ne_one)
    (fun so sb hm hsoIn _ => by
      have hc := send_congr_inBounds hagree hsoIn
      obtain ⟨_, he, hmsg⟩ := checkSendMatch_sound' hm row.assignment
      exact ⟨hc.1.trans he, hc.2.trans hmsg⟩)
    (origPlan.base orig) (branchPlan.base branch) halign hlenO hsendsInO hsendsInB
    (fun p hp hk => hdepthEq (hintra p hp hk)) (Or.inl hslots)
  have hfin := compiledO.finiteAssignment hcompiledOWf ao rom
  refine ⟨rfl, ⟨hcompiledOWf, Row.ofAssignment_length _ _ _, hfin.1.mp hvalAo⟩, ?_, ?_⟩
  · change compiledO.receive (Row.ofAssignment compiledO.name compiledO.numVars ao) = _
    rw [← hfin.2.1]
    exact compileChip_conclusion_aligned rfl (hagreeOrig.2.1.trans hconcLift) hdepthEq
  · change compiledO.premises (Row.ofAssignment compiledO.name compiledO.numVars ao) = _
    rw [← hfin.2.2]
    change compiledO.requirements ao = compiledB.premises row
    rw [Depth.compileChip_premises]
    simp only [compiledO, Depth.compileChip, Chip.requirements, List.filterMap_append]
    exact congrArg₂ (· ++ ·) hmain hrange

/-- Row-level depth-projection completeness for one split branch: any valid active row
of `Depth.compileChip limbs origPlan orig` projects to a valid row of
`Depth.compileChip limbs branchPlan branch` with identical logical receive and premises. -/
theorem checkBranch_projectDepthRow {orig branch : Chip F} {activeSel inactiveSel : ArithExpr F}
    {w : BranchWitness F} (hbranch : checkBranch orig branch activeSel inactiveSel w = true)
    {limbs : List Nat} {origPlan : Depth.ChipPlan}
    (hlenO : origPlan.slots.length = orig.sends.length)
    (hintra : ∀ p ∈ orig.sends.zip origPlan.slots,
      p.2 = .exact ∨ p.2 = .gap → origPlan.recursive = true)
    (rom : WireROM F) (row : Row F)
    (hval : (Depth.compileChip limbs origPlan orig).ValidRow rom row)
    (hact : activeSel.denote row.assignment = 1)
    (hinact : inactiveSel.denote row.assignment = 0) :
    let spec := branchSpecSubst activeSel inactiveSel (deadZeroVars w.deadZeroSteps)
    let branchPlan := projectChipPlan w spec orig.sends origPlan
    let compiledO := Depth.compileChip limbs origPlan orig
    let compiledB := Depth.compileChip limbs branchPlan branch
    let projected := projectDepthRow limbs orig branch w spec origPlan row
    projected.chip = branch.name ∧
      compiledB.ValidRow rom projected ∧
      logicalReceive orig.name compiledB projected = compiledO.receive row ∧
      compiledB.premises projected = compiledO.premises row := by
  set spec := branchSpecSubst activeSel inactiveSel (deadZeroVars w.deadZeroSteps)
  set branchPlan := projectChipPlan w spec orig.sends origPlan
  set compiledO := Depth.compileChip limbs origPlan orig
  set compiledB := Depth.compileChip limbs branchPlan branch
  have hbranch' := hbranch
  simp only [checkBranch, Bool.and_eq_true] at hbranch'
  have horigWf : orig.wellFormed = true := hbranch'.1.1.1.1.1.1.1.1.1.1.1.1
  have hbranchWf : branch.wellFormed = true := hbranch'.1.1.1.1.1.1.1.1.1.1.1.2
  have hdead : checkDeadZeroSteps orig.constraints inactiveSel w.deadZeroSteps = true :=
    hbranch'.1.1.1.1.1.1.2
  have halign : checkSendsAlign orig.numVars w spec orig.sends branch.sends = true := hbranch'.1.2
  have hintraB : ∀ p ∈ branch.sends.zip branchPlan.slots,
      p.2 = .exact ∨ p.2 = .gap → branchPlan.recursive = true := by
    intro p hp hk
    obtain ⟨so, hso⟩ := (projectSlots_length_and_intra halign hlenO).2 p hp
    exact hintra (so, p.2) hso hk
  have hcompiledBWf : compiledB.wellFormed = true :=
    compileChip_wellFormed_of_intra limbs branchPlan branch hbranchWf hintraB
  have hvalOrig : orig.ValidAssignment rom row.assignment :=
    (Depth.compileChip_valid limbs origPlan orig rom row.assignment).mp ⟨hval.2.2.1, hval.2.2.2⟩
  have hspec := branchSpecSubst_denote hvalOrig.1 hact hinact hdead
  obtain ⟨hvalProj, hconcProj, _⟩ :=
    checkBranch_complete hbranch rom row.assignment hvalOrig hact hinact
  set ab := projDepthAssignment limbs orig branch w spec origPlan row.assignment
  have hagreeB : ∀ id < branch.numVars, ab id = projAssignment w row.assignment id := by
    intro id hid; simp [ab, projDepthAssignment, hid]
  have hagreeBranch := branch.agree (a := ab) (b := projAssignment w row.assignment)
    (fun id hm => hagreeB id (branch.wellFormed_variables hbranchWf id hm)) rom
  have hvalAb : compiledB.ValidAssignment rom ab :=
    (Depth.compileChip_valid limbs branchPlan branch rom ab).mpr (hagreeBranch.1.mpr hvalProj)
  have hdepthEq : origPlan.recursive = true → row.assignment orig.numVars = ab branch.numVars := by
    intro hrec; simp [ab, projDepthAssignment, hrec]
  have hslots : ∀ v, branchPlan.base branch ≤ v →
      ab v = projSlotAssignment limbs w spec row.assignment
        (origPlan.base orig) (branchPlan.base branch) orig.sends origPlan.slots v := by
    intro v hv
    unfold Depth.ChipPlan.base at hv
    by_cases hrec : origPlan.recursive = true
    · have hrecB : branchPlan.recursive = true := hrec
      simp only [hrecB, ↓reduceIte] at hv
      simp [ab, projDepthAssignment, show ¬ v < branch.numVars by omega, hrec,
        show v ≠ branch.numVars by omega, branchPlan]
    · have hrecF : origPlan.recursive = false := Bool.eq_false_iff.mpr hrec
      have hrecBF : branchPlan.recursive = false := hrecF
      simp only [hrecBF, Bool.false_eq_true, ↓reduceIte] at hv
      simp [ab, projDepthAssignment, show ¬ v < branch.numVars by omega, hrecF, branchPlan]
  have hsendsInO : ∀ s ∈ orig.sends, s.inBounds orig.numVars = true := by
    simp only [Chip.wellFormed, Bool.and_eq_true, List.all_eq_true] at horigWf; exact horigWf.1.2
  have hsendsInB : ∀ s ∈ branch.sends, s.inBounds branch.numVars = true := by
    simp only [Chip.wellFormed, Bool.and_eq_true, List.all_eq_true] at hbranchWf; exact hbranchWf.1.2
  obtain ⟨hmain, hrange⟩ := aligned_depth_sends_eq
    (ao := row.assignment) (ab := ab)
    (fun so hdead _ => by
      have h0 := isZeroExpr_denote (Bool.and_eq_true _ _ |>.mp hdead).2 row.assignment
      rw [hspec] at h0; rw [h0]; exact zero_ne_one)
    (fun so sb hm hsoIn hsbIn => by
      have hsoResLt : ∀ v ∈ so.result.words, v < orig.numVars := by
        simp only [Send.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsoIn
        exact hsoIn.1.1
      have hsbCongr := send_congr_inBounds hagreeB hsbIn
      obtain ⟨_, he, hmsg⟩ := checkSendMatch_complete' hm hsoResLt hspec
      exact ⟨(hsbCongr.1.trans he).symm, (hsbCongr.2.trans hmsg).symm⟩)
    (origPlan.base orig) (branchPlan.base branch) halign hlenO hsendsInO hsendsInB
    (fun p hp hk => hdepthEq (hintra p hp hk)) (Or.inr hslots)
  have hfin := compiledB.finiteAssignment hcompiledBWf ab rom
  refine ⟨rfl, ⟨hcompiledBWf, Row.ofAssignment_length _ _ _, hfin.1.mp hvalAb⟩, ?_, ?_⟩
  · have hlog : logicalReceive orig.name compiledB
        (projectDepthRow limbs orig branch w spec origPlan row) =
        logicalConclusion orig.name compiledB ab := by
      have hrecEq : compiledB.receive (projectDepthRow limbs orig branch w spec origPlan row) =
          compiledB.conclusion ab := hfin.2.1.symm
      simp only [logicalReceive, logicalConclusion, hrecEq]
    rw [hlog]
    have hconcB : orig.conclusion row.assignment = logicalConclusion orig.name branch ab := by
      have h1 : logicalConclusion orig.name branch ab =
          logicalConclusion orig.name branch (projAssignment w row.assignment) := by
        simp only [logicalConclusion, hagreeBranch.2.1]
      exact (h1.trans hconcProj).symm
    exact (compileChip_conclusion_aligned rfl hconcB hdepthEq).symm
  · change compiledB.premises (Row.ofAssignment compiledB.name compiledB.numVars ab) = _
    rw [← hfin.2.2]
    rw [Depth.compileChip_premises]
    simp only [compiledB, Depth.compileChip, Chip.requirements, List.filterMap_append]
    exact (congrArg₂ (· ++ ·) hmain hrange).symm

/-! ### System-level depth-split lifting and projection -/

private theorem SplitSystem.depthEntries_names (cfg : Depth.Config) (sys : SplitSystem F) :
    (sys.depthEntries cfg).map (fun p => p.2.name) =
      sys.physicalEntries.map (fun p => p.2.name) := by
  simp only [SplitSystem.depthEntries, SplitSystem.physicalEntries, List.map_append, List.map_map]
  congr 1
  have hsplits : ∀ (xs : List (SplitChipEntry F)),
      (xs.flatMap fun e =>
        [ (e.orig.name, Depth.compileChip cfg.limbs (e.fastDepthPlan cfg) e.fast),
          (e.orig.name, Depth.compileChip cfg.limbs (e.coldDepthPlan cfg) e.cold) ]).map
        (fun p => p.2.name) =
      (xs.flatMap fun e => [(e.orig.name, e.fast), (e.orig.name, e.cold)]).map
        (fun p => p.2.name) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons e es ih =>
        simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, ih]
        rfl
  exact hsplits sys.splits

private theorem SplitSystem.depthEntries_nodup {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    (cfg : Depth.Config) :
    ((sys.depthEntries cfg).map (fun p => p.2.name)).Nodup := by
  rw [sys.depthEntries_names cfg]
  simp only [SplitSystem.checkValid, Bool.and_eq_true] at hvalid
  have hphys := hvalid.1.1.1.2
  cases hchk : checkChips [] sys.physicalChips with
  | error _ => simp [hchk] at hphys
  | ok u =>
      cases u
      have hnd := (checkChips_iff.mp hchk).1
      simpa [SplitSystem.physicalChips, List.map_map, Function.comp_def] using hnd

private theorem SplitSystem.findDepthPhysical_eq_of_mem {sys : SplitSystem F}
    (hvalid : sys.checkValid = true) (cfg : Depth.Config) {ch : String} {c : Chip F}
    (hmem : (ch, c) ∈ sys.depthEntries cfg) :
    sys.findDepthPhysical? cfg c.name = some (ch, c) := by
  unfold SplitSystem.findDepthPhysical?
  exact find?_eq_some_of_nodup_map' (fun p => p.2.name) (sys.depthEntries_nodup hvalid cfg) hmem

private theorem SplitSystem.checkChips_depth {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    {cfg : Depth.Config} (facts : Depth.LiftFacts cfg sys.source) :
    checkChips [] (sys.depthChips cfg) = .ok () := by
  apply checkChips_iff.mpr
  refine ⟨?_, ?_, by simp⟩
  · simpa [SplitSystem.depthChips, List.map_map, Function.comp_def] using
      sys.depthEntries_nodup hvalid cfg
  · intro chip hmem
    obtain ⟨⟨ch, c⟩, hentry, rfl⟩ := List.mem_map.mp hmem
    have hvalid' := hvalid
    simp only [SplitSystem.checkValid, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hvalid'
    simp only [SplitSystem.depthEntries, List.mem_append] at hentry
    rcases hentry with hun | hsp
    · obtain ⟨u, huMem, heq⟩ := List.mem_map.mp hun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hsrcMem : u ∈ sys.source.chips := List.mem_of_find?_eq_some (hvalid'.1.1.2 u huMem)
      exact facts.compileChip_wellFormed hsrcMem
    · obtain ⟨e, heMem, hfc⟩ := List.mem_flatMap.mp hsp
      have heValid := hvalid'.1.2 e heMem
      have hsrcMem : e.orig ∈ sys.source.chips := List.mem_of_find?_eq_some heValid.1
      have hlenO : (cfg.plan e.orig.name).slots.length = e.orig.sends.length :=
        facts.length e.orig hsrcMem
      have hintraO : ∀ p ∈ e.orig.sends.zip (cfg.plan e.orig.name).slots,
          p.2 = .exact ∨ p.2 = .gap → (cfg.plan e.orig.name).recursive = true :=
        fun p hp hk => (facts.slotIntra e.orig hsrcMem p hp hk).1
      have hsplitChk := heValid.2
      simp only [checkSplitWith, Bool.and_eq_true] at hsplitChk
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hfc
      rcases hfc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hbf := hsplitChk.1.2
        simp only [checkBranch, Bool.and_eq_true] at hbf
        refine compileChip_wellFormed_of_intra cfg.limbs (e.fastDepthPlan cfg) e.fast
          hbf.1.1.1.1.1.1.1.1.1.1.1.2 ?_
        intro p hp hk
        obtain ⟨so, hso⟩ := (projectSlots_length_and_intra hbf.1.2 hlenO).2 p hp
        exact hintraO (so, p.2) hso hk
      · have hbc := hsplitChk.2
        simp only [checkBranch, Bool.and_eq_true] at hbc
        refine compileChip_wellFormed_of_intra cfg.limbs (e.coldDepthPlan cfg) e.cold
          hbc.1.1.1.1.1.1.1.1.1.1.1.2 ?_
        intro p hp hk
        obtain ⟨so, hso⟩ := (projectSlots_length_and_intra hbc.1.2 hlenO).2 p hp
        exact hintraO (so, p.2) hso hk

theorem SplitSystem.inspectDepthRow_iff {cfg : Depth.Config} {sys : SplitSystem F}
    {rom : WireROM F} {row : Row F} {claims : RuleClaims (Message F)} :
    sys.inspectDepthRow cfg rom row = .ok claims ↔
      ∃ channel chip, sys.findDepthPhysical? cfg row.chip = some (channel, chip) ∧
        chip.ValidRow rom row ∧ claims = (logicalReceive channel chip row, chip.premises row) := by
  unfold SplitSystem.inspectDepthRow
  cases hfind : sys.findDepthPhysical? cfg row.chip with
  | none => simp
  | some p =>
      rcases p with ⟨channel, chip⟩
      simp only [bind, Except.bind]
      cases hchk : chip.checkRow rom row with
      | error e =>
          simp only [reduceCtorEq, false_iff, not_exists, not_and]
          intro ch c h1 hval
          have ⟨hch, hc⟩ := Prod.mk.inj (Option.some.inj h1)
          subst hch hc
          have hok := Chip.checkRow_iff.mpr ⟨hval, rfl⟩
          rw [hok] at hchk
          cases hchk
      | ok res =>
          obtain ⟨hval, rfl⟩ := Chip.checkRow_iff.mp hchk
          simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq]
          constructor
          · intro heq
            exact ⟨channel, chip, ⟨rfl, rfl⟩, hval, heq.symm⟩
          · rintro ⟨ch, c, ⟨rfl, rfl⟩, _, heq⟩
            exact heq.symm

/-- Row-level soundness for running `Depth` over a certified `SplitSystem`: any accepted
depth-split row lifts to an accepted row of `Depth.system cfg sys.source` with identical claims. -/
theorem SplitSystem.inspectDepthRow_liftRow {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    {cfg : Depth.Config} (facts : Depth.LiftFacts cfg sys.source)
    {rom : WireROM F} {row : Row F} {claims : RuleClaims (Message F)}
    (hinsp : sys.inspectDepthRow cfg rom row = .ok claims) :
    (Depth.system cfg sys.source).inspectRow rom (sys.liftDepthRowToSource cfg row) = .ok claims := by
  obtain ⟨channel, chip, hfind, hval, rfl⟩ := SplitSystem.inspectDepthRow_iff.mp hinsp
  have hmem := List.mem_of_find?_eq_some hfind
  have hchipName : chip.name = row.chip := by
    have hs := List.find?_some (p := fun (p : String × Chip F) => p.2.name == row.chip) hfind
    exact beq_iff_eq.mp hs
  have hnd : (sys.physicalEntries.map (fun p => p.2.name)).Nodup := by
    rw [← sys.depthEntries_names cfg]
    exact sys.depthEntries_nodup hvalid cfg
  have hvalid' := hvalid
  simp only [SplitSystem.checkValid, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hvalid'
  unfold SplitSystem.depthEntries at hmem
  rcases List.mem_append.mp hmem with hun | hsp
  · obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcEq
    have hcName : c.name = row.chip := by simpa [Depth.compileChip] using hchipName
    have hhas : sys.unsplit.any (fun u => u.name == row.chip) = true :=
      List.any_eq_true.mpr ⟨c, hcMem, beq_iff_eq.mpr hcName⟩
    have hlift : sys.liftDepthRowToSource cfg row = row := by
      unfold SplitSystem.liftDepthRowToSource
      simp [hhas]
    rw [hlift]
    apply System.inspectRow_iff.mpr
    refine ⟨Depth.compileChip cfg.limbs (cfg.plan c.name) c, ?_, hval, ?_⟩
    · rw [Depth.findChip_system, ← hcName, hvalid'.1.1.2 c hcMem]
      rfl
    · rfl
  · obtain ⟨e, heMem, hfc⟩ := List.mem_flatMap.mp hsp
    have hndApp : ((sys.unsplit.map (fun c => c.name)) ++
        (sys.splits.flatMap fun s => [s.fast.name, s.cold.name])).Nodup := by
      have h1 : (sys.splits.flatMap fun s => [(s.orig.name, s.fast), (s.orig.name, s.cold)]).map
          (fun p => p.2.name) = sys.splits.flatMap (fun s => [s.fast.name, s.cold.name]) := by
        induction sys.splits with
        | nil => rfl
        | cons s ss ih => simp [ih]
      simpa [SplitSystem.physicalEntries, List.map_append, List.map_map, Function.comp_def, h1]
        using hnd
    have heHit : e.fast.name = row.chip ∨ e.cold.name = row.chip := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hfc
      rcases hfc with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inl (by simpa [Depth.compileChip] using hchipName)
      · exact Or.inr (by simpa [Depth.compileChip] using hchipName)
    have hnotUnsplit : sys.unsplit.any (fun u => u.name == row.chip) = false := by
      by_contra htrue
      have htrue' : sys.unsplit.any (fun u => u.name == row.chip) = true := by
        cases h0 : sys.unsplit.any (fun u => u.name == row.chip) <;> simp_all
      obtain ⟨u, huMem, huName⟩ := List.any_eq_true.mp htrue'
      have hdisj := List.disjoint_of_nodup_append hndApp
      have hL : row.chip ∈ sys.unsplit.map (fun c => c.name) :=
        List.mem_map.mpr ⟨u, huMem, beq_iff_eq.mp huName⟩
      have hR : row.chip ∈ sys.splits.flatMap (fun s => [s.fast.name, s.cold.name]) :=
        List.mem_flatMap.mpr ⟨e, heMem, by rcases heHit with h1 | h1 <;> simp [h1]⟩
      exact hdisj hL hR
    have hndSplits : (sys.splits.flatMap fun s => [s.fast.name, s.cold.name]).Nodup :=
      (List.nodup_append.mp hndApp).2.1
    have hfindSplit :
        sys.splits.find? (fun e' => e'.fast.name == row.chip || e'.cold.name == row.chip) = some e := by
      cases hfs : sys.splits.find? (fun e' => e'.fast.name == row.chip || e'.cold.name == row.chip) with
      | none =>
          have hnot := List.find?_eq_none.mp hfs e heMem
          rcases heHit with h1 | h1 <;> simp [h1] at hnot
      | some e' =>
          have he'Mem := List.mem_of_find?_eq_some hfs
          have hp' := List.find?_some hfs
          simp only [Bool.or_eq_true, beq_iff_eq] at hp'
          suffices e' = e by rw [this]
          have huniq : ∀ (xs : List (SplitChipEntry F)),
              (xs.flatMap fun s => [s.fast.name, s.cold.name]).Nodup →
              ∀ a ∈ xs, ∀ b ∈ xs,
                (a.fast.name = row.chip ∨ a.cold.name = row.chip) →
                (b.fast.name = row.chip ∨ b.cold.name = row.chip) → a = b := by
            intro xs
            induction xs with
            | nil => intro _ _ ha; cases ha
            | cons x xs ih =>
                intro hndX a ha b hb hax hbx
                simp only [List.flatMap_cons, List.nodup_append] at hndX
                rcases List.mem_cons.mp ha with rfl | ha' <;>
                  rcases List.mem_cons.mp hb with rfl | hb'
                · rfl
                · exfalso
                  have hL : row.chip ∈ [a.fast.name, a.cold.name] := by
                    rcases hax with h1 | h1 <;> simp [h1]
                  have hR : row.chip ∈ xs.flatMap (fun s => [s.fast.name, s.cold.name]) :=
                    List.mem_flatMap.mpr ⟨b, hb', by rcases hbx with h1 | h1 <;> simp [h1]⟩
                  exact hndX.2.2 row.chip hL row.chip hR rfl
                · exfalso
                  have hL : row.chip ∈ [b.fast.name, b.cold.name] := by
                    rcases hbx with h1 | h1 <;> simp [h1]
                  have hR : row.chip ∈ xs.flatMap (fun s => [s.fast.name, s.cold.name]) :=
                    List.mem_flatMap.mpr ⟨a, ha', by rcases hax with h1 | h1 <;> simp [h1]⟩
                  exact hndX.2.2 row.chip hL row.chip hR rfl
                · exact ih hndX.2.1 a ha' b hb' hax hbx
          exact huniq sys.splits hndSplits e' he'Mem e heMem hp' heHit
    have heValid := hvalid'.1.2 e heMem
    have horigFind : sys.source.findChip? e.orig.name = some e.orig := heValid.1
    have horigMem : e.orig ∈ sys.source.chips := List.mem_of_find?_eq_some horigFind
    have hlenO := facts.length e.orig horigMem
    have hintraO : ∀ p ∈ e.orig.sends.zip (cfg.plan e.orig.name).slots,
        p.2 = .exact ∨ p.2 = .gap → (cfg.plan e.orig.name).recursive = true :=
      fun p hp hk => (facts.slotIntra e.orig horigMem p hp hk).1
    have hsplitChk := heValid.2
    simp only [checkSplitWith, Bool.and_eq_true] at hsplitChk
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hfc
    rcases hfc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hfName : e.fast.name = row.chip := by simpa [Depth.compileChip] using hchipName
      have hlift : sys.liftDepthRowToSource cfg row =
          liftDepthRow cfg.limbs e.orig e.fast e.witness.fast e.fastSpec (cfg.plan e.orig.name) row := by
        unfold SplitSystem.liftDepthRowToSource
        simp [hnotUnsplit, hfindSplit, hfName]
      rw [hlift]
      obtain ⟨_, hval', hrec', hprem'⟩ :=
        checkBranch_liftDepthRow hsplitChk.1.2 hlenO hintraO rom row hval
      apply System.inspectRow_iff.mpr
      refine ⟨Depth.compileChip cfg.limbs (cfg.plan e.orig.name) e.orig, ?_, hval', ?_⟩
      · rw [Depth.findChip_system]
        change (sys.source.findChip? e.orig.name).map _ = _
        rw [horigFind]
        rfl
      · exact Prod.ext hrec'.symm hprem'.symm
    · have hcName : e.cold.name = row.chip := by simpa [Depth.compileChip] using hchipName
      have hneFC : e.fast.name ≠ e.cold.name := by
        have hpair : ∀ (xs : List (SplitChipEntry F)),
            (xs.flatMap fun s => [s.fast.name, s.cold.name]).Nodup →
            ∀ s ∈ xs, s.fast.name ≠ s.cold.name := by
          intro xs
          induction xs with
          | nil => intro _ _ hs; cases hs
          | cons x xs ih =>
              intro hndX s hs
              simp only [List.flatMap_cons, List.nodup_append] at hndX
              rcases List.mem_cons.mp hs with rfl | htail
              · simp at hndX
                exact hndX.1
              · exact ih hndX.2.1 s htail
        exact hpair sys.splits hndSplits e heMem
      have hlift : sys.liftDepthRowToSource cfg row =
          liftDepthRow cfg.limbs e.orig e.cold e.witness.cold e.coldSpec (cfg.plan e.orig.name) row := by
        unfold SplitSystem.liftDepthRowToSource
        have hfb : (e.fast.name == row.chip) = false := beq_false_of_ne (by rw [← hcName]; exact hneFC)
        simp [hnotUnsplit, hfindSplit, hfb]
      rw [hlift]
      obtain ⟨_, hval', hrec', hprem'⟩ :=
        checkBranch_liftDepthRow hsplitChk.2 hlenO hintraO rom row hval
      apply System.inspectRow_iff.mpr
      refine ⟨Depth.compileChip cfg.limbs (cfg.plan e.orig.name) e.orig, ?_, hval', ?_⟩
      · rw [Depth.findChip_system]
        change (sys.source.findChip? e.orig.name).map _ = _
        rw [horigFind]
        rfl
      · exact Prod.ext hrec'.symm hprem'.symm

/-- Row-level completeness for running `Depth` over a certified `SplitSystem`: any accepted
row of `Depth.system cfg sys.source` splits to an accepted depth-split row with identical claims. -/
theorem SplitSystem.inspectDepthRow_splitRow {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    {cfg : Depth.Config} (facts : Depth.LiftFacts cfg sys.source)
    {rom : WireROM F} {row : Row F} {claims : RuleClaims (Message F)}
    (hinsp : (Depth.system cfg sys.source).inspectRow rom row = .ok claims) :
    sys.inspectDepthRow cfg rom (sys.splitDepthRowFromSource cfg row) = .ok claims := by
  obtain ⟨compiledChip, hfind, hval, rfl⟩ := System.inspectRow_iff.mp hinsp
  obtain ⟨origChip, hfindOrig, rfl⟩ := Depth.found_compiled hfind
  have hmemOrig := List.mem_of_find?_eq_some hfindOrig
  have horigName : origChip.name = row.chip := System.findChip_name hfindOrig
  have hvalid' := hvalid
  simp only [SplitSystem.checkValid, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hvalid'
  unfold SplitSystem.splitDepthRowFromSource
  cases hsp : sys.splits.find? (fun e => e.orig.name == row.chip) with
  | none =>
      rcases hvalid'.2 origChip hmemOrig with ⟨u, huMem, rfl⟩ | ⟨e, heMem, rfl⟩
      · have hphys := sys.findDepthPhysical_eq_of_mem hvalid cfg
          (List.mem_append_left _ (List.mem_map.mpr ⟨u, huMem, rfl⟩))
        apply SplitSystem.inspectDepthRow_iff.mpr
        refine ⟨u.name, Depth.compileChip cfg.limbs (cfg.plan u.name) u, ?_, hval, rfl⟩
        simpa [Depth.compileChip, horigName] using hphys
      · exfalso
        have hnot := List.find?_eq_none.mp hsp e heMem
        simp [horigName] at hnot
  | some e =>
      have heMem := List.mem_of_find?_eq_some hsp
      have heName : e.orig.name = row.chip := by
        have hs := List.find?_some (p := fun (e : SplitChipEntry F) => e.orig.name == row.chip) hsp
        exact beq_iff_eq.mp hs
      have heValid := hvalid'.1.2 e heMem
      have heOrigEq : e.orig = origChip := by
        have h1 := heValid.1
        rw [heName, hfindOrig] at h1
        exact (Option.some.inj h1).symm
      subst heOrigEq
      have hlenO := facts.length e.orig hmemOrig
      have hintraO : ∀ p ∈ e.orig.sends.zip (cfg.plan e.orig.name).slots,
          p.2 = .exact ∨ p.2 = .gap → (cfg.plan e.orig.name).recursive = true :=
        fun p hp hk => (facts.slotIntra e.orig hmemOrig p hp hk).1
      have hsplitChk := heValid.2
      simp only [checkSplitWith, Bool.and_eq_true] at hsplitChk
      have hp1 := checkParentActive_sound hsplitChk.1.1.1 hval.2.2.1
      have hpart := checkSelectorPartition_active hsplitChk.1.1.2 hval.2.2.1 hp1
      dsimp only
      split_ifs with hfast
      · have hcold0 : e.witness.coldSel.denote row.assignment = 0 := by
          rcases hpart with ⟨_, hc0⟩ | ⟨hf0, _⟩
          · exact hc0
          · rw [hf0] at hfast; exact absurd hfast zero_ne_one
        obtain ⟨_, hval', hrec', hprem'⟩ :=
          checkBranch_projectDepthRow hsplitChk.1.2 hlenO hintraO rom row hval hfast hcold0
        have hphys := sys.findDepthPhysical_eq_of_mem hvalid cfg
          (show (e.orig.name, Depth.compileChip cfg.limbs (e.fastDepthPlan cfg) e.fast) ∈
              sys.depthEntries cfg from
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, heMem, by simp⟩))
        apply SplitSystem.inspectDepthRow_iff.mpr
        refine ⟨e.orig.name, Depth.compileChip cfg.limbs (e.fastDepthPlan cfg) e.fast, ?_, hval', ?_⟩
        · simpa [Depth.compileChip, projectDepthRow, Row.ofAssignment] using hphys
        · exact Prod.ext hrec'.symm hprem'.symm
      · rcases hpart with ⟨hf1, _⟩ | ⟨hf0, hc1⟩
        · exact absurd hf1 hfast
        · obtain ⟨_, hval', hrec', hprem'⟩ :=
            checkBranch_projectDepthRow hsplitChk.2 hlenO hintraO rom row hval hc1 hf0
          have hphys := sys.findDepthPhysical_eq_of_mem hvalid cfg
            (show (e.orig.name, Depth.compileChip cfg.limbs (e.coldDepthPlan cfg) e.cold) ∈
                sys.depthEntries cfg from
              List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, heMem, by simp⟩))
          apply SplitSystem.inspectDepthRow_iff.mpr
          refine ⟨e.orig.name, Depth.compileChip cfg.limbs (e.coldDepthPlan cfg) e.cold, ?_, hval', ?_⟩
          · simpa [Depth.compileChip, projectDepthRow, Row.ofAssignment] using hphys
          · exact Prod.ext hrec'.symm hprem'.symm

omit [Field F] [DecidableEq F] in
private theorem mapM_weightedRow_transport {α : Type}
    (inspect₁ inspect₂ : Row F → Except WitnessError α) (transform : Row F → Row F)
    (hstep : ∀ row claims, inspect₁ row = .ok claims → inspect₂ (transform row) = .ok claims)
    {rows : List (WeightedRow F)} {rules : List (α × Int)}
    (hinsp : rows.mapM (fun w => do let c ← inspect₁ w.row; return (c, w.multiplicity)) = .ok rules) :
    (rows.map fun w => (⟨transform w.row, w.multiplicity⟩ : WeightedRow F)).mapM
      (fun w => do let c ← inspect₂ w.row; return (c, w.multiplicity)) = .ok rules := by
  induction rows generalizing rules with
  | nil => simpa using hinsp
  | cons w rest ih =>
      simp only [List.mapM_cons] at hinsp
      obtain ⟨pair, hhead, htail⟩ := except_bind_ok.mp hinsp
      obtain ⟨claim, hc, hp⟩ := except_bind_ok.mp hhead
      obtain rfl := except_pure_ok.mp hp
      obtain ⟨restClaims, hrest, hret⟩ := except_bind_ok.mp htail
      obtain rfl := except_pure_ok.mp hret
      simp only [List.map_cons, List.mapM_cons]
      have hhead' : (do let c ← inspect₂ (transform w.row); return (c, w.multiplicity)) =
          .ok (claim, w.multiplicity) := by
        rw [hstep w.row claim hc]; rfl
      rw [hhead', ih hrest]; rfl

theorem SplitSystem.inspectDepthWeightedRows_lift {sys : SplitSystem F}
    (hvalid : sys.checkValid = true) {cfg : Depth.Config} (facts : Depth.LiftFacts cfg sys.source)
    {rom : WireROM F} {rows : List (WeightedRow F)}
    {rules : List (RuleClaims (Message F) × Int)}
    (hinsp : sys.inspectDepthWeightedRows cfg rom rows = .ok rules) :
    (Depth.system cfg sys.source).inspectWeightedRows rom
        (sys.liftDepthWeightedRowsToSource cfg rows) = .ok rules :=
  mapM_weightedRow_transport (sys.inspectDepthRow cfg rom)
    ((Depth.system cfg sys.source).inspectRow rom) (sys.liftDepthRowToSource cfg)
    (fun _ _ hc => sys.inspectDepthRow_liftRow hvalid facts hc) hinsp

theorem SplitSystem.inspectDepthWeightedRows_split {sys : SplitSystem F}
    (hvalid : sys.checkValid = true) {cfg : Depth.Config} (facts : Depth.LiftFacts cfg sys.source)
    {rom : WireROM F} {rows : List (WeightedRow F)}
    {rules : List (RuleClaims (Message F) × Int)}
    (hinsp : (Depth.system cfg sys.source).inspectWeightedRows rom rows = .ok rules) :
    sys.inspectDepthWeightedRows cfg rom (sys.splitDepthWeightedRowsFromSource cfg rows) =
      .ok rules :=
  mapM_weightedRow_transport ((Depth.system cfg sys.source).inspectRow rom)
    (sys.inspectDepthRow cfg rom) (sys.splitDepthRowFromSource cfg)
    (fun _ _ hc => sys.inspectDepthRow_splitRow hvalid facts hc) hinsp

/-- **Depth-over-Split Soundness Lifting (`split_depth_checkMemo_lift`)**:
any accepted weighted LogUp trace of `Depth` over a certified `SplitSystem` lifts row-for-row
to an accepted trace of `Depth.system cfg sys.source` with identical row count and ledger. -/
theorem split_depth_checkMemo_lift {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    {cfg : Depth.Config} (facts : Depth.LiftFacts cfg sys.source)
    {rom : WireROM F} {root : Message F} {rows : List (WeightedRow F)}
    (hcheck : sys.depthCheckMemo cfg rom root rows = .ok ()) :
    (Depth.system cfg sys.source).checkMemo rom root
        (sys.liftDepthWeightedRowsToSource cfg rows) = .ok () ∧
      (sys.liftDepthWeightedRowsToSource cfg rows).length = rows.length := by
  unfold SplitSystem.depthCheckMemo at hcheck
  obtain ⟨⟨⟩, hctx, h1⟩ := except_bind_ok.mp hcheck
  obtain ⟨⟨⟩, _, h2⟩ := except_bind_ok.mp h1
  obtain ⟨rules, hinsp, hbal⟩ := except_bind_ok.mp h2
  refine ⟨?_, by simp [SplitSystem.liftDepthWeightedRowsToSource]⟩
  unfold System.checkMemo
  rw [hctx, sys.inspectDepthWeightedRows_lift hvalid facts hinsp]
  exact hbal

/-- **Depth-over-Split Prover Completeness (`split_depth_checkMemo_project`)**:
any accepted weighted LogUp trace of `Depth.system cfg sys.source` splits row-for-row into
an accepted trace of `Depth` over the certified `SplitSystem` with identical row count and ledger. -/
theorem split_depth_checkMemo_project {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    {cfg : Depth.Config} (facts : Depth.LiftFacts cfg sys.source)
    {rom : WireROM F} {root : Message F} {rows : List (WeightedRow F)}
    (hcheck : (Depth.system cfg sys.source).checkMemo rom root rows = .ok ()) :
    sys.depthCheckMemo cfg rom root (sys.splitDepthWeightedRowsFromSource cfg rows) = .ok () ∧
      (sys.splitDepthWeightedRowsFromSource cfg rows).length = rows.length := by
  unfold System.checkMemo at hcheck
  obtain ⟨⟨⟩, hctx, h1⟩ := except_bind_ok.mp hcheck
  obtain ⟨rules, hinsp, hbal⟩ := except_bind_ok.mp h1
  refine ⟨?_, by simp [SplitSystem.splitDepthWeightedRowsFromSource]⟩
  unfold SplitSystem.depthCheckMemo
  rw [hctx, sys.checkChips_depth hvalid facts,
    sys.inspectDepthWeightedRows_split hvalid facts hinsp]
  exact hbal

/-- Bidirectional existential trace equivalence between `Depth` over a certified `SplitSystem`
and `Depth.system cfg sys.source`. -/
theorem split_depth_checkMemo_iff {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    {cfg : Depth.Config} (facts : Depth.LiftFacts cfg sys.source)
    {rom : WireROM F} {root : Message F} :
    (∃ rows, sys.depthCheckMemo cfg rom root rows = .ok ()) ↔
      (∃ rows, (Depth.system cfg sys.source).checkMemo rom root rows = .ok ()) :=
  ⟨fun ⟨_, h⟩ => ⟨_, (split_depth_checkMemo_lift hvalid facts h).1⟩,
   fun ⟨_, h⟩ => ⟨_, (split_depth_checkMemo_project hvalid facts h).1⟩⟩

/-- **Composition with `Depth.acyclic`**: an accepted memo trace of `Depth` over a certified
`SplitSystem` with row bound `N` and field characteristic condition yields an **acyclic**
memo graph over `Depth.system cfg sys.source` with at most `rows.length` row nodes. -/
theorem split_depth_acyclic {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    {cfg : Depth.Config} (certified : Depth.Certified cfg sys.source)
    {rom : WireROM F} {root : Message F} {rows : List (WeightedRow F)}
    {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : sys.depthCheckMemo cfg rom root rows = .ok ()) :
    ∃ graph : MemoDerivation (Depth.system cfg sys.source) rom root,
      graph.rows.card ≤ rows.length ∧ graph.Acyclic := by
  obtain ⟨hlifted, hlen⟩ := split_depth_checkMemo_lift hvalid certified.liftFacts checked
  obtain ⟨graph, hcard⟩ := System.checkMemo_graph hlifted
  have hcard' : graph.rows.card ≤ rows.length := hlen ▸ hcard
  exact ⟨graph, hcard', Depth.acyclic certified.facts graph (hcard'.trans bound) characteristic⟩

/-- Accepted memo trace of `Depth` over a certified `SplitSystem` yields a finite derivation
of the erased root in `sys.source` (and equivalently `sys.Derives`). -/
theorem split_depth_derives_of_checkMemo {sys : SplitSystem F} (hvalid : sys.checkValid = true)
    {cfg : Depth.Config} (certified : Depth.Certified cfg sys.source)
    {rom : WireROM F} {root : Message F} {rows : List (WeightedRow F)}
    {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : sys.depthCheckMemo cfg rom root rows = .ok ())
    (outside : root.channel ∉ cfg.names) :
    Circuit.Derives sys.source rom (Depth.erase cfg root) := by
  obtain ⟨graph, _, hacyc⟩ := split_depth_acyclic hvalid certified bound characteristic checked
  exact Depth.derives_erase certified.facts (graph.derives_of_acyclic hacyc) outside

/-- Height-bounded counterpart of `split_depth_derives_of_checkMemo`: the erased derivation
has height at most `rows.length`. -/
theorem split_depth_derivesBounded_of_checkMemo {sys : SplitSystem F}
    (hvalid : sys.checkValid = true)
    {cfg : Depth.Config} (certified : Depth.Certified cfg sys.source)
    {rom : WireROM F} {root : Message F} {rows : List (WeightedRow F)}
    {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : sys.depthCheckMemo cfg rom root rows = .ok ())
    (outside : root.channel ∉ cfg.names) :
    Circuit.DerivesBounded sys.source rom rows.length (Depth.erase cfg root) := by
  obtain ⟨graph, hcard, hacyc⟩ := split_depth_acyclic hvalid certified bound characteristic checked
  exact Depth.derives_erase_bounded certified.facts
    ((graph.derives_bounded_of_acyclic hacyc).mono hcard) outside

/-- Generic-artifact soundness from `Depth` over a certified `SplitSystem` of `physical.system`
to independent `Generic.SourceSemantics.EvalFn` (acyclicity discharged by `Depth.acyclic`). -/
theorem split_physical_depth_checkMemo_sound {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {sys : SplitSystem F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {cfg : Depth.Config} (certified : Depth.Certified cfg physical.system)
    {name : String} (entry : name ∈ entries)
    {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.system ⟨name, wires, output⟩)
    {root : Message F}
    (rooted : Depth.erase cfg root = Erasure.message compiled.system ⟨name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (WeightedRow F)} {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : sys.depthCheckMemo cfg (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some result) :
    ∃ value heap, Generic.SourceSemantics.EvalFn source.world name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.system rom).decode specialized.program.enums)
        heap value result := by
  have hcertSys : Depth.Certified cfg sys.source := hsrc ▸ certified
  have hder : Circuit.Derives physical.system (Erasure.rawROM rom)
      (Erasure.message compiled.system ⟨name, wires, output⟩) := by
    have h := split_depth_derives_of_checkMemo hvalid hcertSys bound characteristic checked outside
    rw [hsrc, rooted] at h
    exact h
  exact physical.native_heap_sound compiled entry valid signed hder arguments decoded

/-- Call-depth-bounded generic-artifact soundness from `Depth` over a certified `SplitSystem`
of `physical.system`. -/
theorem split_physical_depth_checkMemo_sound_bounded {source : Generic.Source F}
    {entries : List String} {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {sys : SplitSystem F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {cfg : Depth.Config} (certified : Depth.Certified cfg physical.system)
    {name : String} (entry : name ∈ entries)
    {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.system ⟨name, wires, output⟩)
    {root : Message F}
    (rooted : Depth.erase cfg root = Erasure.message compiled.system ⟨name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (WeightedRow F)} {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : sys.depthCheckMemo cfg (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires (entryValues args))
    (decoded : output.decode specialized.program.enums = some result) :
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded source.world
        (rows.length * (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth)
        name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.system rom).decode specialized.program.enums)
        heap value result := by
  have hcertSys : Depth.Certified cfg sys.source := hsrc ▸ certified
  have hder : Circuit.DerivesBounded physical.system (Erasure.rawROM rom) rows.length
      (Erasure.message compiled.system ⟨name, wires, output⟩) := by
    have h := split_depth_derivesBounded_of_checkMemo hvalid hcertSys bound characteristic checked
      outside
    rw [hsrc, rooted] at h
    exact h
  exact physical.native_heap_sound_bounded compiled entry valid signed hder arguments decoded

/-- **Headline Unconditional Split + Depth Soundness (`split_depth_checkMemo_sound`)**:
running `Depth` over a certified `SplitSystem` of `physical.system`, together with the row
bound and characteristic condition, yields a finite derivation over `physical.system` (via
`Depth.acyclic`) and hence independent modular source evaluation `Modules.Prepared.EvalFn`. -/
theorem split_depth_checkMemo_sound {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {sys : SplitSystem F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {cfg : Depth.Config} (certified : Depth.Certified cfg physical.system)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message F}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (WeightedRow F)} {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : sys.depthCheckMemo cfg (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents
        ((Erasure.typedROM compiled.circuit.system rom).decode compiled.specialized.program.enums)
        heap value result := by
  obtain ⟨value, heap, evaluated, related⟩ :=
    split_physical_depth_checkMemo_sound compiled.circuit physical hsrc hvalid certified
      (Modules.Prepared.entry_mem selected) valid signed rooted outside bound characteristic
      checked arguments decoded
  exact ⟨value, heap, ⟨entry, selected, evaluated⟩, related⟩

/-- Call-depth-bounded counterpart of `split_depth_checkMemo_sound`, yielding
`Modules.Prepared.EvalFnBounded`. -/
theorem split_depth_checkMemo_sound_bounded {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {sys : SplitSystem F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {cfg : Depth.Config} (certified : Depth.Certified cfg physical.system)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message F}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (WeightedRow F)} {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : sys.depthCheckMemo cfg (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap,
      prepared.EvalFnBounded
        (rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
      Represents
        ((Erasure.typedROM compiled.circuit.system rom).decode compiled.specialized.program.enums)
        heap value result := by
  obtain ⟨value, heap, evaluated, related⟩ :=
    split_physical_depth_checkMemo_sound_bounded compiled.circuit physical hsrc hvalid certified
      (Modules.Prepared.entry_mem selected) valid signed rooted outside bound characteristic
      checked arguments decoded
  exact ⟨value, heap, ⟨entry, selected, evaluated⟩, related⟩

/-- Goldilocks specialization of `split_depth_checkMemo_sound` with `rows.length ≤ 2 ^ 39`
and `cfg.bits ≤ 24` (characteristic condition discharged by `Depth.goldilocks_bound`). -/
theorem split_depth_checkMemo_sound_goldilocks
    {program : Modules.Program Library.U32.Goldilocks.F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {sys : SplitSystem Library.U32.Goldilocks.F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {cfg : Depth.Config} (certified : Depth.Certified cfg physical.system) (bits : cfg.bits ≤ 24)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Library.U32.Goldilocks.F)} {result : Value Library.U32.Goldilocks.F}
    {wires : List (WireValue Library.U32.Goldilocks.F)} {output : WireValue Library.U32.Goldilocks.F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Library.U32.Goldilocks.F}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (WeightedRow Library.U32.Goldilocks.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : sys.depthCheckMemo cfg (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents
        ((Erasure.typedROM compiled.circuit.system rom).decode compiled.specialized.program.enums)
        heap value result :=
  split_depth_checkMemo_sound compiled physical hsrc hvalid certified selected valid signed
    rooted outside bound (Depth.goldilocks_bound bits) checked arguments decoded

/-- Deployed structural-depth counterpart (`Physical.Prepared.DepthCertified`, allowing
exempt structurally-terminating SCCs) for `Depth` over a certified `SplitSystem`. -/
theorem split_structural_depth_checkMemo_sound {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {sys : SplitSystem F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {cfg : Depth.Config}
    (certified : Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    {external : String} {entry : Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Value F}
    {wires : List (WireValue F)} {output : WireValue F}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message F}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (WeightedRow F)} {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ 24 → (n : F) ≠ 0)
    (checked : sys.depthCheckMemo cfg (Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents
        ((Erasure.typedROM compiled.circuit.system rom).decode compiled.specialized.program.enums)
        heap value result := by
  obtain ⟨circuits, measures, functions⟩ := certified
  have hfacts : Depth.LiftFacts cfg sys.source :=
    hsrc ▸ Depth.Structural.certify_liftFacts circuits
  obtain ⟨hlifted, hlen⟩ := split_depth_checkMemo_lift hvalid hfacts checked
  have hlifted' : (Depth.system cfg physical.system).checkMemo (Erasure.rawROM rom) root
      (sys.liftDepthWeightedRowsToSource cfg rows) = .ok () := hsrc ▸ hlifted
  obtain ⟨graph, hcard⟩ := System.checkMemo_graph hlifted'
  have hcard' : graph.rows.card ≤ rows.length := hlen ▸ hcard
  obtain ⟨erased, _⟩ := Depth.Structural.erase_graph circuits graph outside
  have hmem := Modules.Prepared.entry_mem selected
  have free := physical.entry_publicArguments_valid compiled.circuit.valid
    (claim := ⟨entry.resolved.name, wires, output⟩) hmem
    (compiled.circuit.inlined.valid.2.2 entry.resolved.name hmem).2 signed rooted erased
  have hder := physical.structural_memo_sound_valid compiled.circuit.valid circuits functions bits
    valid (claim := ⟨entry.resolved.name, wires, output⟩) hmem signed free rooted outside
    graph (hcard'.trans bound) characteristic
  exact compiled.physical_heap_sound physical selected valid signed hder arguments decoded

end DepthOverSplit

/-! ## 4. Forward Completeness (`ptrEqFree`-Free) -/

section ForwardCompleteness

variable {F : Type} [Field F] [DecidableEq F]

/-- Unpack `Physical.Prepared.checkMemo` acceptance to `prepared.system.checkMemo`. -/
theorem physical_system_checkMemo_of_checkMemo {artifact : Artifact F}
    {physical : Physical.Prepared artifact} {rom : WidthROM F} {root : Message F}
    {rows : List (WeightedRow F)}
    (h : physical.checkMemo rom root rows = .ok ()) :
    physical.system.checkMemo (Erasure.rawROM rom) (Erasure.message artifact.system root) rows =
      .ok () := by
  unfold Physical.Prepared.checkMemo at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases hfind : artifact.system.findChip? root.channel with
    | none => simp [hfind] at h
    | some original =>
        simp only [hfind] at h
        split at h
        · cases hcm : physical.system.checkMemo (Erasure.rawROM rom)
              (Erasure.message artifact.system root) rows with
          | error _ => simp [hcm, Except.mapError] at h
          | ok u => cases u; rfl
        · cases h
  · cases h

/-- `ptrEqFree`-free finite-derivation completeness over a certified `SplitSystem` of
`physical.system`, lifting `ModulesArtifact.physical_heap_complete_exact`. -/
theorem split_physical_derives_complete_exact {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {sys : SplitSystem F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : prepared.ExactEvalFn name args value heap)
    (encode : Nat → F)
    (distinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j) :
    ∃ entry, prepared.find? name = some entry ∧
      let wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
      ∃ wires output,
        DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
        output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
        wrom.Valid ∧
        Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
        sys.Derives (Circuit.Erasure.rawROM wrom)
          (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) ∧
        HeapCells
          (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
            compiled.specialized.program.enums)
          encode heap ∧
        Represents
          (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
            compiled.specialized.program.enums)
          heap value (value.mapAddress encode) := by
  obtain ⟨entry, selected, wires, output, hargs, hdec, hwvalid, hsigned, hphys, hcells, hrep⟩ :=
    compiled.physical_heap_complete_exact physical evaluated encode distinct
  exact ⟨entry, selected, wires, output, hargs, hdec, hwvalid, hsigned,
    sys.derives_complete hvalid (hsrc.symm ▸ hphys), hcells, hrep⟩

/-- **Headline Forward Completeness (`split_physical_checkMemo_complete_exact`)**:
lifts `ModulesArtifact.physical_heap_complete_exact` / `physical_checkMemo_complete_exact`
through `Split.split_system_memo_complete` to an accepted weighted trace of a certified
`SplitSystem` over `physical.system`, with zero `ptrEqFree` restriction. -/
theorem split_physical_checkMemo_complete_exact [Fintype F] {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {sys : SplitSystem F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : prepared.ExactEvalFn name args value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ entry, prepared.find? name = some entry ∧
      ∃ encode : Nat → F,
        let wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
        ∃ wires output rows,
          DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
          output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
          wrom.Valid ∧
          Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
          sys.checkMemo (Circuit.Erasure.rawROM wrom)
            (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
            rows = .ok () ∧
          HeapCells
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            encode heap ∧
          Represents
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            heap value (value.mapAddress encode) := by
  obtain ⟨entry, selected, encode, wires, output, rows, hargs, hdec, hwvalid, hsigned, hphys,
    hcells, hrep⟩ := compiled.physical_checkMemo_complete_exact physical evaluated capacity
  have hsys : sys.source.checkMemo
      (Circuit.Erasure.rawROM (WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums))
      (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
      rows = .ok () := hsrc ▸ physical_system_checkMemo_of_checkMemo hphys
  exact ⟨entry, selected, encode, wires, output, sys.splitWeightedRowsFromSource rows,
    hargs, hdec, hwvalid, hsigned, (split_system_memo_complete hvalid hsys).1, hcells, hrep⟩

/-- `ptrEqFree`-free executable-run completeness from `Modules.Prepared.run` to
`SplitSystem.checkMemo` over `physical.system`. -/
theorem split_physical_run_complete_exact [Fintype F] {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {sys : SplitSystem F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {name : String} {args : List (SourceValue F)} {fuel : Nat}
    {value : SourceValue F} {heap : Heap F}
    {hints : prepared.environment.source.HintProvider}
    (executed : prepared.run name args fuel hints = .ok (value, heap))
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ entry, prepared.find? name = some entry ∧
      ∃ encode : Nat → F,
        let wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
        ∃ wires output rows,
          DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
          output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
          wrom.Valid ∧
          Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
          sys.checkMemo (Circuit.Erasure.rawROM wrom)
            (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
            rows = .ok () ∧
          HeapCells
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            encode heap ∧
          Represents
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            heap value (value.mapAddress encode) :=
  split_physical_checkMemo_complete_exact compiled physical hsrc hvalid
    (Modules.Prepared.run_exact_spec executed) capacity

/-- Forward completeness for `Depth` over a certified `SplitSystem` of `physical.system`,
lifting `Physical.Prepared.depth_checkMemo_complete` through `split_depth_checkMemo_project`. -/
theorem split_physical_depth_checkMemo_complete {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {sys : SplitSystem F} (hsrc : sys.source = physical.system)
    (hvalid : sys.checkValid = true)
    {cfg : Depth.Config}
    (certified : Physical.Prepared.DepthCertified compiled physical cfg)
    (heap : Heap F) (encode : Nat → F)
    (distinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j)
    {name : String} (entry : name ∈ entries)
    {wires : List (WireValue F)} {output : WireValue F}
    {bound : Nat} (hbound : bound ≤ 2 ^ cfg.bits)
    (hexcl : Depth.ExactExclusive cfg physical.system
      (Erasure.rawROM (WidthROM.ofHeapEncode heap encode compiled.system.enums)))
    (derived : DerivesBounded compiled.system
      ((ROM.ofHeap heap encode).encode compiled.system.enums) bound ⟨name, wires, output⟩) :
    ∃ (liftedRoot : Message F) (rows : List (WeightedRow F)),
      Depth.erase cfg liftedRoot = Erasure.message compiled.system ⟨name, wires, output⟩ ∧
      (cfg.recursive name = false →
        liftedRoot = Erasure.message compiled.system ⟨name, wires, output⟩) ∧
      liftedRoot.channel ∉ cfg.names ∧
      sys.depthCheckMemo cfg
        (Erasure.rawROM (WidthROM.ofHeapEncode heap encode compiled.system.enums))
        liftedRoot rows = .ok () := by
  obtain ⟨liftedRoot, rows, herase, hplain, hout, hcheck⟩ :=
    physical.depth_checkMemo_complete compiled certified heap encode distinct entry hbound hexcl
      derived
  have hfacts : Depth.LiftFacts cfg sys.source :=
    hsrc ▸ Depth.Structural.certify_liftFacts certified.1
  have hcheck' : (Depth.system cfg sys.source).checkMemo
      (Erasure.rawROM (WidthROM.ofHeapEncode heap encode compiled.system.enums))
      liftedRoot rows = .ok () := hsrc.symm ▸ hcheck
  exact ⟨liftedRoot, sys.splitDepthWeightedRowsFromSource cfg rows, herase, hplain, hout,
    (split_depth_checkMemo_project hvalid hfacts hcheck').1⟩

end ForwardCompleteness

/-! ## 5. Axiom Audit Pins -/

section AxiomAudit

/-- info: 'Aiur.Optimized.Split.SplitSystem.derives_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SplitSystem.derives_iff

/-- info: 'Aiur.Optimized.Split.SplitSystem.derivesBounded_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SplitSystem.derivesBounded_iff

/-- info: 'Aiur.Optimized.Split.split_physical_derives_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_physical_derives_iff

/-- info: 'Aiur.Optimized.Split.split_physical_native_heap_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_physical_native_heap_sound

/-- info: 'Aiur.Optimized.Split.split_physical_native_heap_sound_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_physical_native_heap_sound_bounded

/-- info: 'Aiur.Optimized.Split.split_physical_memo_acyclic_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_physical_memo_acyclic_sound

/-- info: 'Aiur.Optimized.Split.split_modules_derives_heap_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_modules_derives_heap_sound

/-- info: 'Aiur.Optimized.Split.split_modules_derives_heap_sound_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_modules_derives_heap_sound_bounded

/-- info: 'Aiur.Optimized.Split.split_modules_memo_acyclic_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_modules_memo_acyclic_sound

/-- info: 'Aiur.Optimized.Split.split_depth_checkMemo_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_depth_checkMemo_lift

/-- info: 'Aiur.Optimized.Split.split_depth_checkMemo_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_depth_checkMemo_project

/-- info: 'Aiur.Optimized.Split.split_depth_checkMemo_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_depth_checkMemo_iff

/-- info: 'Aiur.Optimized.Split.split_depth_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_depth_acyclic

/-- info: 'Aiur.Optimized.Split.split_depth_checkMemo_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_depth_checkMemo_sound

/-- info: 'Aiur.Optimized.Split.split_depth_checkMemo_sound_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_depth_checkMemo_sound_bounded

/-- info: 'Aiur.Optimized.Split.split_depth_checkMemo_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_depth_checkMemo_sound_goldilocks

/-- info: 'Aiur.Optimized.Split.split_structural_depth_checkMemo_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_structural_depth_checkMemo_sound

/-- info: 'Aiur.Optimized.Split.split_physical_derives_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_physical_derives_complete_exact

/-- info: 'Aiur.Optimized.Split.split_physical_checkMemo_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_physical_checkMemo_complete_exact

/-- info: 'Aiur.Optimized.Split.split_physical_run_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_physical_run_complete_exact

/-- info: 'Aiur.Optimized.Split.split_physical_depth_checkMemo_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_physical_depth_checkMemo_complete

end AxiomAudit

end Aiur.Optimized.Split
