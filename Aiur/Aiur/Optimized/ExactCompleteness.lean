import Aiur.Generic.ExactCompleteness
import Aiur.Inlining.ExactCompleteness
import Aiur.Generic.NativeCircuit
import Aiur.CheckerCorrectness
import Aiur.Modules.Correctness
import Aiur.Memory.WidthBridge
import Aiur.Optimized.DegreeBudget
import Aiur.Library.U32.Goldilocks

/-!
# End-to-End Exact Completeness (Zero `ptrEqFree`, Concrete ROM + `HeapCells` + `Represents`, `Physical.Prepared` & `Grouping.Plan`)

This module closes Square 6 findings `S6-01`, `S6-02`, `S6-03`, `S6-06`, and the
`S7-04` overlap across the full compilation stack:

1. **`Aiur.Generic`** (`Specialized` & `Compiled`): `ptrEqFree`-free completeness
   theorems from `SourceSemantics.ExactEvalFn` and `Source.run` to `Circuit.Derives`,
   `System.check`, and `System.checkMemo`, discharging `system.WellFormed` internally
   via `Circuit.compile_wellFormed` (`S6-06`) and exposing the concrete encoded ROM
   `rom := (ROM.ofHeap heap encode).encode enums` together with `HeapCells` and
   `Represents` (`S6-03`).
2. **`Aiur.Modules`** (`Compiled`): `ptrEqFree`-free, `WellFormed`-free completeness
   for `check`, `checkMemo`, `run`, and `runMemo` with concrete ROM, `HeapCells`,
   and `Represents`.
3. **`Aiur.Optimized`** (`GenericArtifact`, `ModulesArtifact`, `DegreeBudget`):
   `ptrEqFree`-free completeness through deduplication (`Artifact`), type-erased
   physical merging (`Physical.Prepared` over `WidthROM.ofHeapEncode`), certified
   chip grouping (`Grouping.Plan`), and quotient-aware degree budgeting
   (`DegreeBudget.compileQuotientAware`).
4. **Non-vacuity witness** (`sq6_ptrEq_physical_complete_nonvacuous`): a concrete
   Goldilocks `Modules.Program` that stores a field value on the heap, runs
   `.builtin .ptrEq` (`ptrEqFree = false`), asserts equality to `1`, returns the
   pointer `.ptr .field`, compiles through `Modules.prepare`, `compileOptimized`,
   and `Physical.prepare`, executes via `prepared.run`, and yields a verified
   `physical.checkMemo` witness with `wrom.Valid`, `HeapCells`, and `Represents`.
-/

/-! ## 1. Generic Specialized & Compiled Exact Completeness -/

namespace Aiur.Generic

variable {F : Type} [Field F] [DecidableEq F]
variable {s : Source F} {entries : List String}

/-- `ptrEqFree`-free heap completeness for a specialized program, exposing the
concrete encoded ROM together with `HeapCells` and `Represents`. -/
theorem Specialized.heap_complete_exact (q : Specialized s entries)
    {name : String} (selected : name ∈ entries) {system : Aiur.Circuit.System F}
    (compiled : Aiur.Circuit.compile q.program = .ok system)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : SourceSemantics.ExactEvalFn s.world name args [] value heap)
    (encode : Nat → F)
    (distinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j) :
    let rom := (ROM.ofHeap heap encode).encode q.program.enums
    ∃ wires output,
      DecodesValues system.enums wires (entryValues args) ∧
      output.decode system.enums = some (value.mapAddress encode) ∧
      Aiur.Circuit.Message.WellFormed system.enums ⟨name, wires, output⟩ ∧
      Aiur.Circuit.Message.PublicArguments system.enums ⟨name, wires, output⟩ ∧
      rom.Valid ∧
      Aiur.Circuit.Derives system rom ⟨name, wires, output⟩ ∧
      HeapCells (rom.decode q.program.enums) encode heap ∧
      Represents (rom.decode q.program.enums) heap value (value.mapAddress encode) := by
  have root := q.valid.2.2.2.2.2.2.2 name selected
  exact compiler_heap_complete_represents compiled root.2.2
    (q.native_core_complete_exact root.1 evaluated) encode distinct

/-- `ptrEqFree`-free executable-run completeness for a specialized program over a
finite field with sufficient address capacity. -/
theorem Specialized.run_complete_exact [Fintype F] (q : Specialized s entries)
    {name : String} (selected : name ∈ entries) {system : Aiur.Circuit.System F}
    (compiled : Aiur.Circuit.compile q.program = .ok system)
    {args : List (SourceValue F)} {fuel : Nat} {value : SourceValue F} {heap : Heap F}
    {hints : s.HintProvider}
    (executed : s.run name args fuel hints = .ok (value, heap))
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode q.program.enums
      ∃ wires output,
        DecodesValues system.enums wires (entryValues args) ∧
        output.decode system.enums = some (value.mapAddress encode) ∧
        Aiur.Circuit.Message.WellFormed system.enums ⟨name, wires, output⟩ ∧
        Aiur.Circuit.Message.PublicArguments system.enums ⟨name, wires, output⟩ ∧
        rom.Valid ∧
        Aiur.Circuit.Derives system rom ⟨name, wires, output⟩ ∧
        HeapCells (rom.decode q.program.enums) encode heap ∧
        Represents (rom.decode q.program.enums) heap value (value.mapAddress encode) := by
  obtain ⟨encode, distinct⟩ := heap_address_embedding heap capacity
  exact ⟨encode, q.heap_complete_exact selected compiled (Source.run_spec_exact executed).2 encode distinct⟩

/-- `ptrEqFree`-free integer-checker heap completeness for a specialized program,
discharging `system.WellFormed` internally via `Circuit.compile_wellFormed`. -/
theorem Specialized.checker_heap_complete_exact [Fintype F] (q : Specialized s entries)
    {name : String} (selected : name ∈ entries) {system : Aiur.Circuit.System F}
    (compiled : Aiur.Circuit.compile q.program = .ok system)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : SourceSemantics.ExactEvalFn s.world name args [] value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode q.program.enums
      ∃ wires output rows,
        DecodesValues system.enums wires (entryValues args) ∧
        output.decode system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        system.check rom ⟨name, wires, output⟩ rows = .ok () ∧
        HeapCells (rom.decode q.program.enums) encode heap ∧
        Represents (rom.decode q.program.enums) heap value (value.mapAddress encode) := by
  have root := q.valid.2.2.2.2.2.2.2 name selected
  exact Aiur.checker_heap_complete_represents compiled root.2.2
    (q.native_core_complete_exact root.1 evaluated) capacity

/-- `ptrEqFree`-free memoized-checker heap completeness for a specialized program,
discharging `system.WellFormed` internally via `Circuit.compile_wellFormed`. -/
theorem Specialized.checkerMemo_heap_complete_exact [Fintype F] (q : Specialized s entries)
    {name : String} (selected : name ∈ entries) {system : Aiur.Circuit.System F}
    (compiled : Aiur.Circuit.compile q.program = .ok system)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : SourceSemantics.ExactEvalFn s.world name args [] value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode q.program.enums
      ∃ wires output rows,
        DecodesValues system.enums wires (entryValues args) ∧
        output.decode system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        system.checkMemo rom ⟨name, wires, output⟩ rows = .ok () ∧
        HeapCells (rom.decode q.program.enums) encode heap ∧
        Represents (rom.decode q.program.enums) heap value (value.mapAddress encode) := by
  have root := q.valid.2.2.2.2.2.2.2 name selected
  exact Aiur.checkerMemo_heap_complete_represents compiled root.2.2
    (q.native_core_complete_exact root.1 evaluated) capacity

/-- `ptrEqFree`-free integer-checker run completeness for a specialized program. -/
theorem Specialized.checker_run_complete_exact [Fintype F] (q : Specialized s entries)
    {name : String} (selected : name ∈ entries) {system : Aiur.Circuit.System F}
    (compiled : Aiur.Circuit.compile q.program = .ok system)
    {args : List (SourceValue F)} {fuel : Nat} {value : SourceValue F} {heap : Heap F}
    {hints : s.HintProvider}
    (executed : s.run name args fuel hints = .ok (value, heap))
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode q.program.enums
      ∃ wires output rows,
        DecodesValues system.enums wires (entryValues args) ∧
        output.decode system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        system.check rom ⟨name, wires, output⟩ rows = .ok () ∧
        HeapCells (rom.decode q.program.enums) encode heap ∧
        Represents (rom.decode q.program.enums) heap value (value.mapAddress encode) :=
  q.checker_heap_complete_exact selected compiled (Source.run_spec_exact executed).2 capacity

/-- `ptrEqFree`-free memoized-checker run completeness for a specialized program. -/
theorem Specialized.checkerMemo_run_complete_exact [Fintype F] (q : Specialized s entries)
    {name : String} (selected : name ∈ entries) {system : Aiur.Circuit.System F}
    (compiled : Aiur.Circuit.compile q.program = .ok system)
    {args : List (SourceValue F)} {fuel : Nat} {value : SourceValue F} {heap : Heap F}
    {hints : s.HintProvider}
    (executed : s.run name args fuel hints = .ok (value, heap))
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode q.program.enums
      ∃ wires output rows,
        DecodesValues system.enums wires (entryValues args) ∧
        output.decode system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        system.checkMemo rom ⟨name, wires, output⟩ rows = .ok () ∧
        HeapCells (rom.decode q.program.enums) encode heap ∧
        Represents (rom.decode q.program.enums) heap value (value.mapAddress encode) :=
  q.checkerMemo_heap_complete_exact selected compiled (Source.run_spec_exact executed).2 capacity

/-- Exact-address completeness from the native generic source through specialization
and mandatory inlining to `Aiur.ExactEvalFn`, with zero `ptrEqFree` restriction. -/
theorem Compiled.native_exact_complete {q : Specialized s entries} (c : Compiled q)
    {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : SourceSemantics.ExactEvalFn s.world name args [] value heap) :
    Aiur.ExactEvalFn c.program name args [] value heap :=
  c.inlined.entry_exact_complete selected
    (q.native_core_complete_exact (q.valid.2.2.2.2.2.2.2 name selected).1 evaluated)

/-- `ptrEqFree`-free heap completeness for a reference-compiled generic program,
exposing the concrete encoded ROM together with `HeapCells` and `Represents`. -/
theorem Compiled.heap_complete_exact {q : Specialized s entries} (c : Compiled q)
    {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : SourceSemantics.ExactEvalFn s.world name args [] value heap)
    (encode : Nat → F)
    (distinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j) :
    let rom := (ROM.ofHeap heap encode).encode q.program.enums
    ∃ wires output,
      DecodesValues c.system.enums wires (entryValues args) ∧
      output.decode c.system.enums = some (value.mapAddress encode) ∧
      Aiur.Circuit.Message.WellFormed c.system.enums ⟨name, wires, output⟩ ∧
      Aiur.Circuit.Message.PublicArguments c.system.enums ⟨name, wires, output⟩ ∧
      rom.Valid ∧
      Aiur.Circuit.Derives c.system rom ⟨name, wires, output⟩ ∧
      HeapCells (rom.decode q.program.enums) encode heap ∧
      Represents (rom.decode q.program.enums) heap value (value.mapAddress encode) :=
  compiler_heap_complete_represents c.compiled (c.inlined.valid.2.2 name selected).2
    (c.native_exact_complete selected evaluated) encode distinct

/-- `ptrEqFree`-free integer-checker completeness for a reference-compiled generic
program, discharging `c.system.WellFormed` internally. -/
theorem Compiled.checker_heap_complete_exact [Fintype F] {q : Specialized s entries} (c : Compiled q)
    {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : SourceSemantics.ExactEvalFn s.world name args [] value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode q.program.enums
      ∃ wires output rows,
        DecodesValues c.system.enums wires (entryValues args) ∧
        output.decode c.system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        c.system.check rom ⟨name, wires, output⟩ rows = .ok () ∧
        HeapCells (rom.decode q.program.enums) encode heap ∧
        Represents (rom.decode q.program.enums) heap value (value.mapAddress encode) :=
  Aiur.checker_heap_complete_represents c.compiled (c.inlined.valid.2.2 name selected).2
    (c.native_exact_complete selected evaluated) capacity

/-- `ptrEqFree`-free memoized-checker completeness for a reference-compiled generic
program, discharging `c.system.WellFormed` internally. -/
theorem Compiled.checkerMemo_heap_complete_exact [Fintype F] {q : Specialized s entries} (c : Compiled q)
    {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : SourceSemantics.ExactEvalFn s.world name args [] value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode q.program.enums
      ∃ wires output rows,
        DecodesValues c.system.enums wires (entryValues args) ∧
        output.decode c.system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        c.system.checkMemo rom ⟨name, wires, output⟩ rows = .ok () ∧
        HeapCells (rom.decode q.program.enums) encode heap ∧
        Represents (rom.decode q.program.enums) heap value (value.mapAddress encode) :=
  Aiur.checkerMemo_heap_complete_represents c.compiled (c.inlined.valid.2.2 name selected).2
    (c.native_exact_complete selected evaluated) capacity

end Aiur.Generic

/-! ## 2. Modules Compiled Exact Completeness -/

namespace Aiur.Modules

variable {F : Type} [Field F] [DecidableEq F] {program : Program F}

/-- `ptrEqFree`-free, `WellFormed`-free integer-checker completeness for a
reference-compiled module program, exposing the concrete ROM, `HeapCells`, and
`Represents`. -/
theorem Compiled.check_complete_exact [Fintype F] {p : Prepared program} (c : Compiled p)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : p.ExactEvalFn name args value heap) (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode c.specialized.program.enums
      ∃ wires output rows,
        DecodesValues c.circuit.system.enums wires (entryValues args) ∧
        output.decode c.circuit.system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        c.check rom name wires output rows = .ok () ∧
        HeapCells (rom.decode c.specialized.program.enums) encode heap ∧
        Represents (rom.decode c.specialized.program.enums) heap value (value.mapAddress encode) := by
  obtain ⟨entry, selected, evaluated⟩ := evaluated
  obtain ⟨encode, wires, output, rows, arguments, decoded, valid, checked, cells, represents⟩ :=
    c.circuit.checker_heap_complete_exact (Prepared.entry_mem selected) evaluated capacity
  refine ⟨encode, wires, output, rows, arguments, decoded, valid, ?_, cells, represents⟩
  simp only [Compiled.check, selected]
  exact c.circuit.check_iff.mpr ⟨Prepared.entry_mem selected, checked⟩

/-- `ptrEqFree`-free, `WellFormed`-free memoized-checker completeness for a
reference-compiled module program. -/
theorem Compiled.checkMemo_complete_exact [Fintype F] {p : Prepared program} (c : Compiled p)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : p.ExactEvalFn name args value heap) (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode c.specialized.program.enums
      ∃ wires output rows,
        DecodesValues c.circuit.system.enums wires (entryValues args) ∧
        output.decode c.circuit.system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        c.checkMemo rom name wires output rows = .ok () ∧
        HeapCells (rom.decode c.specialized.program.enums) encode heap ∧
        Represents (rom.decode c.specialized.program.enums) heap value (value.mapAddress encode) := by
  obtain ⟨entry, selected, evaluated⟩ := evaluated
  obtain ⟨encode, wires, output, rows, arguments, decoded, valid, checked, cells, represents⟩ :=
    c.circuit.checkerMemo_heap_complete_exact (Prepared.entry_mem selected) evaluated capacity
  refine ⟨encode, wires, output, rows, arguments, decoded, valid, ?_, cells, represents⟩
  simp only [Compiled.checkMemo, selected]
  exact c.circuit.checkMemo_iff.mpr ⟨Prepared.entry_mem selected, checked⟩

/-- `ptrEqFree`-free, `WellFormed`-free executable-run completeness for `Compiled.check`. -/
theorem Compiled.run_complete_exact [Fintype F] {p : Prepared program} (c : Compiled p)
    {name : String} {args : List (SourceValue F)} {fuel : Nat}
    {value : SourceValue F} {heap : Heap F} {hints : p.environment.source.HintProvider}
    (executed : p.run name args fuel hints = .ok (value, heap))
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode c.specialized.program.enums
      ∃ wires output rows,
        DecodesValues c.circuit.system.enums wires (entryValues args) ∧
        output.decode c.circuit.system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        c.check rom name wires output rows = .ok () ∧
        HeapCells (rom.decode c.specialized.program.enums) encode heap ∧
        Represents (rom.decode c.specialized.program.enums) heap value (value.mapAddress encode) :=
  c.check_complete_exact (Prepared.run_exact_spec executed) capacity

/-- `ptrEqFree`-free, `WellFormed`-free executable-run completeness for `Compiled.checkMemo`. -/
theorem Compiled.runMemo_complete_exact [Fintype F] {p : Prepared program} (c : Compiled p)
    {name : String} {args : List (SourceValue F)} {fuel : Nat}
    {value : SourceValue F} {heap : Heap F} {hints : p.environment.source.HintProvider}
    (executed : p.run name args fuel hints = .ok (value, heap))
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode c.specialized.program.enums
      ∃ wires output rows,
        DecodesValues c.circuit.system.enums wires (entryValues args) ∧
        output.decode c.circuit.system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        c.checkMemo rom name wires output rows = .ok () ∧
        HeapCells (rom.decode c.specialized.program.enums) encode heap ∧
        Represents (rom.decode c.specialized.program.enums) heap value (value.mapAddress encode) :=
  c.checkMemo_complete_exact (Prepared.run_exact_spec executed) capacity

end Aiur.Modules

/-! ## 3. Optimized `GenericArtifact`, `ModulesArtifact`, `Physical.Prepared`, `Grouping.Plan`, and `DegreeBudget` -/

namespace Aiur.Optimized

variable {F : Type} [Field F] [DecidableEq F]
  {source : Generic.Source F} {entries : List String}

/-- Enum declarations are preserved through inlining, optimized compilation, and deduplication. -/
theorem GenericArtifact.enums_eq {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) :
    compiled.system.enums = specialized.program.enums := by
  have h1 : compiled.system.enums = compiled.artifact.unmerged.enums :=
    compiled.artifact.deduplication.2.2.2.2.2.1
  have h2 : compiled.artifact.unmerged.enums = compiled.inlined.program.enums := by
    rw [compiled.valid.unmerged]
  exact h1.trans h2

/-- Exact-address completeness from the native generic source to the inlined core
program of an optimized `GenericArtifact`, with zero `ptrEqFree` restriction. -/
theorem GenericArtifact.native_exact_complete {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : Generic.SourceSemantics.ExactEvalFn source.world name args [] value heap) :
    Aiur.ExactEvalFn compiled.inlined.program name args [] value heap :=
  compiled.inlined.entry_exact_complete selected
    (specialized.native_core_complete_exact (specialized.valid.2.2.2.2.2.2.2 name selected).1 evaluated)

/-- `ptrEqFree`-free heap completeness for `GenericArtifact`, exposing the concrete
encoded ROM, `HeapCells`, and `Represents`. -/
theorem GenericArtifact.heap_complete_exact {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : Generic.SourceSemantics.ExactEvalFn source.world name args [] value heap)
    (encode : Nat → F)
    (distinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j) :
    let rom := (ROM.ofHeap heap encode).encode specialized.program.enums
    ∃ wires output,
      DecodesValues compiled.system.enums wires (entryValues args) ∧
      output.decode compiled.system.enums = some (value.mapAddress encode) ∧
      Circuit.Message.WellFormed compiled.system.enums ⟨name, wires, output⟩ ∧
      Circuit.Message.PublicArguments compiled.system.enums ⟨name, wires, output⟩ ∧
      rom.Valid ∧
      Circuit.Derives compiled.system rom ⟨name, wires, output⟩ ∧
      HeapCells (rom.decode specialized.program.enums) encode heap ∧
      Represents (rom.decode specialized.program.enums) heap value (value.mapAddress encode) := by
  have model := compiled.valid.semanticModel
  have originalEnums : compiled.artifact.unmerged.enums = compiled.inlined.program.enums := by
    rw [compiled.valid.unmerged]
  obtain ⟨wires, output, arguments, decoded, formed, free, valid, derived, cells, represents⟩ :=
    model.heap_complete_represents compiled.valid.typechecked compiled.valid.tags originalEnums
      (compiled.inlined.valid.2.2 name selected).2
      (compiled.native_exact_complete selected evaluated) encode distinct
  have sameEnums : compiled.system.enums = compiled.artifact.unmerged.enums :=
    compiled.artifact.deduplication.2.2.2.2.2.1
  have dedupDerived :=
    (compiled.artifact.dedup_derives_iff (by simpa only [compiled.valid.entries_eq] using selected)).mp derived
  refine ⟨wires, output, ?_, ?_, ?_, ?_, valid, dedupDerived, cells, represents⟩
  · simpa only [sameEnums] using arguments
  · simpa only [sameEnums] using decoded
  · simpa only [sameEnums] using formed
  · simpa only [sameEnums] using free

/-- `ptrEqFree`-free integer-checker completeness for `GenericArtifact`. -/
theorem GenericArtifact.checker_heap_complete_exact [Fintype F]
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : Generic.SourceSemantics.ExactEvalFn source.world name args [] value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode specialized.program.enums
      ∃ wires output rows,
        DecodesValues compiled.system.enums wires (entryValues args) ∧
        output.decode compiled.system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        compiled.system.check rom ⟨name, wires, output⟩ rows = .ok () ∧
        HeapCells (rom.decode specialized.program.enums) encode heap ∧
        Represents (rom.decode specialized.program.enums) heap value (value.mapAddress encode) := by
  obtain ⟨encode, distinct⟩ := heap_address_embedding heap capacity
  obtain ⟨wires, output, arguments, decoded, formed, free, valid, derived, cells, represents⟩ :=
    compiled.heap_complete_exact selected evaluated encode distinct
  have context := Circuit.System.checkContext_iff.mpr
    ⟨formed, free, valid, compiled.artifact.wellFormed⟩
  obtain ⟨rows, checked⟩ := (compiled.system.check_derives_iff context).mpr derived
  exact ⟨encode, wires, output, rows, arguments, decoded, valid, checked, cells, represents⟩

/-- `ptrEqFree`-free memoized-checker completeness for `GenericArtifact`. -/
theorem GenericArtifact.checkerMemo_heap_complete_exact [Fintype F]
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : Generic.SourceSemantics.ExactEvalFn source.world name args [] value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode specialized.program.enums
      ∃ wires output rows,
        DecodesValues compiled.system.enums wires (entryValues args) ∧
        output.decode compiled.system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        compiled.system.checkMemo rom ⟨name, wires, output⟩ rows = .ok () ∧
        HeapCells (rom.decode specialized.program.enums) encode heap ∧
        Represents (rom.decode specialized.program.enums) heap value (value.mapAddress encode) := by
  obtain ⟨encode, distinct⟩ := heap_address_embedding heap capacity
  obtain ⟨wires, output, arguments, decoded, formed, free, valid, derived, cells, represents⟩ :=
    compiled.heap_complete_exact selected evaluated encode distinct
  have context := Circuit.System.checkContext_iff.mpr
    ⟨formed, free, valid, compiled.artifact.wellFormed⟩
  obtain ⟨rows, checked⟩ := (compiled.system.checkMemo_derives_iff context).mpr derived.memo
  exact ⟨encode, wires, output, rows, arguments, decoded, valid, checked, cells, represents⟩

/-- `ptrEqFree`-free forward completeness through type erasure and physical merging
(`Physical.Prepared`) over `WidthROM.ofHeapEncode`, preserving `Erasure.Signed`,
`HeapCells`, and `Represents`. -/
theorem GenericArtifact.physical_heap_complete_exact
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) (physical : Physical.Prepared compiled.artifact)
    {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : Generic.SourceSemantics.ExactEvalFn source.world name args [] value heap)
    (encode : Nat → F)
    (distinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j) :
    let wrom := WidthROM.ofHeapEncode heap encode specialized.program.enums
    ∃ wires output,
      DecodesValues compiled.system.enums wires (entryValues args) ∧
      output.decode compiled.system.enums = some (value.mapAddress encode) ∧
      wrom.Valid ∧
      Circuit.Erasure.Signed compiled.system ⟨name, wires, output⟩ ∧
      Circuit.Derives physical.system (Circuit.Erasure.rawROM wrom)
        (Circuit.Erasure.message compiled.system ⟨name, wires, output⟩) ∧
      HeapCells
        (((ROM.ofHeap heap encode).encode specialized.program.enums).decode specialized.program.enums)
        encode heap ∧
      Represents
        (((ROM.ofHeap heap encode).encode specialized.program.enums).decode specialized.program.enums)
        heap value (value.mapAddress encode) := by
  obtain ⟨wires, output, arguments, decoded, _, _, _, derived, cells, represents⟩ :=
    compiled.heap_complete_exact selected evaluated encode distinct
  have hEnums : compiled.artifact.system.enums = specialized.program.enums := compiled.enums_eq
  have hEntry : name ∈ compiled.artifact.entries := by
    simpa only [compiled.valid.entries_eq] using selected
  have derived' :
      Circuit.Derives compiled.artifact.system
        ((ROM.ofHeap heap encode).encode compiled.artifact.system.enums) ⟨name, wires, output⟩ := by
    simpa only [GenericArtifact.system, hEnums] using derived
  obtain ⟨hSigned, hPhys, _⟩ := physical.derives_of_ofHeap heap encode hEntry derived'
  refine ⟨wires, output, arguments, decoded,
    WidthROM.ofHeapEncode_valid heap encode specialized.program.enums distinct,
    hSigned, ?_, cells, represents⟩
  simpa only [GenericArtifact.system, hEnums] using hPhys

/-- `ptrEqFree`-free completeness for `Physical.Prepared.checkMemo` over
`WidthROM.ofHeapEncode`. -/
theorem GenericArtifact.physical_checkMemo_complete_exact [Fintype F]
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) (physical : Physical.Prepared compiled.artifact)
    {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : Generic.SourceSemantics.ExactEvalFn source.world name args [] value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let wrom := WidthROM.ofHeapEncode heap encode specialized.program.enums
      ∃ wires output rows,
        DecodesValues compiled.system.enums wires (entryValues args) ∧
        output.decode compiled.system.enums = some (value.mapAddress encode) ∧
        wrom.Valid ∧
        Circuit.Erasure.Signed compiled.system ⟨name, wires, output⟩ ∧
        physical.checkMemo wrom ⟨name, wires, output⟩ rows = .ok () ∧
        HeapCells
          (((ROM.ofHeap heap encode).encode specialized.program.enums).decode specialized.program.enums)
          encode heap ∧
        Represents
          (((ROM.ofHeap heap encode).encode specialized.program.enums).decode specialized.program.enums)
          heap value (value.mapAddress encode) := by
  obtain ⟨encode, distinct⟩ := heap_address_embedding heap capacity
  obtain ⟨wires, output, arguments, decoded, _, _, _, derived, cells, represents⟩ :=
    compiled.heap_complete_exact selected evaluated encode distinct
  have hEnums : compiled.artifact.system.enums = specialized.program.enums := compiled.enums_eq
  have hEntry : name ∈ compiled.artifact.entries := by
    simpa only [compiled.valid.entries_eq] using selected
  have derived' :
      Circuit.Derives compiled.artifact.system
        ((ROM.ofHeap heap encode).encode compiled.artifact.system.enums) ⟨name, wires, output⟩ := by
    simpa only [GenericArtifact.system, hEnums] using derived
  obtain ⟨hSigned, _, _⟩ := physical.derives_of_ofHeap heap encode hEntry derived'
  obtain ⟨rows, hCheck⟩ := Physical.Prepared.checkMemo_of_ofHeap_of_valid
    compiled.valid physical heap encode distinct selected derived'
  refine ⟨encode, wires, output, rows, arguments, decoded,
    WidthROM.ofHeapEncode_valid heap encode specialized.program.enums distinct,
    hSigned, ?_, cells, represents⟩
  simpa only [GenericArtifact.system, hEnums] using hCheck

/-- `ptrEqFree`-free forward completeness for any certified chip-grouping plan
`plan : Grouping.Plan physical.system id`. -/
theorem GenericArtifact.grouped_heap_complete_exact
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) (physical : Physical.Prepared compiled.artifact)
    {id : String → Except String Nat} (plan : Grouping.Plan physical.system id)
    {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : Generic.SourceSemantics.ExactEvalFn source.world name args [] value heap)
    (encode : Nat → F)
    (distinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j) :
    let wrom := WidthROM.ofHeapEncode heap encode specialized.program.enums
    ∃ wires output,
      DecodesValues compiled.system.enums wires (entryValues args) ∧
      output.decode compiled.system.enums = some (value.mapAddress encode) ∧
      wrom.Valid ∧
      Circuit.Erasure.Signed compiled.system ⟨name, wires, output⟩ ∧
      plan.Derives (Circuit.Erasure.rawROM wrom)
        (Circuit.Erasure.message compiled.system ⟨name, wires, output⟩) ∧
      HeapCells
        (((ROM.ofHeap heap encode).encode specialized.program.enums).decode specialized.program.enums)
        encode heap ∧
      Represents
        (((ROM.ofHeap heap encode).encode specialized.program.enums).decode specialized.program.enums)
        heap value (value.mapAddress encode) := by
  obtain ⟨wires, output, arguments, decoded, wvalid, hSigned, hPhys, cells, represents⟩ :=
    compiled.physical_heap_complete_exact physical selected evaluated encode distinct
  exact ⟨wires, output, arguments, decoded, wvalid, hSigned,
    plan.derives_complete hPhys, cells, represents⟩

/-! ### `ModulesArtifact` exact completeness -/

/-- `ptrEqFree`-free integer-checker completeness for `ModulesArtifact`, exposing
the concrete encoded ROM, `HeapCells`, and `Represents`. -/
theorem ModulesArtifact.check_complete_exact [Fintype F] {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : prepared.ExactEvalFn name args value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode compiled.specialized.program.enums
      ∃ wires output rows,
        DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
        output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        compiled.check rom name wires output rows = .ok () ∧
        HeapCells (rom.decode compiled.specialized.program.enums) encode heap ∧
        Represents (rom.decode compiled.specialized.program.enums) heap value (value.mapAddress encode) := by
  obtain ⟨entry, selected, evaluated⟩ := evaluated
  obtain ⟨encode, wires, output, rows, arguments, decoded, valid, checked, cells, represents⟩ :=
    compiled.circuit.checker_heap_complete_exact (Modules.Prepared.entry_mem selected) evaluated capacity
  refine ⟨encode, wires, output, rows, arguments, decoded, valid, ?_, cells, represents⟩
  simp only [ModulesArtifact.check, selected]
  exact Artifact.check_iff.mpr ⟨by
    simpa only [compiled.circuit.valid.entries_eq] using Modules.Prepared.entry_mem selected, checked⟩

/-- `ptrEqFree`-free memoized-checker completeness for `ModulesArtifact`. -/
theorem ModulesArtifact.checkMemo_complete_exact [Fintype F] {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : prepared.ExactEvalFn name args value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode compiled.specialized.program.enums
      ∃ wires output rows,
        DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
        output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        compiled.checkMemo rom name wires output rows = .ok () ∧
        HeapCells (rom.decode compiled.specialized.program.enums) encode heap ∧
        Represents (rom.decode compiled.specialized.program.enums) heap value (value.mapAddress encode) := by
  obtain ⟨entry, selected, evaluated⟩ := evaluated
  obtain ⟨encode, wires, output, rows, arguments, decoded, valid, checked, cells, represents⟩ :=
    compiled.circuit.checkerMemo_heap_complete_exact (Modules.Prepared.entry_mem selected) evaluated capacity
  refine ⟨encode, wires, output, rows, arguments, decoded, valid, ?_, cells, represents⟩
  simp only [ModulesArtifact.checkMemo, selected]
  exact Artifact.checkMemo_iff.mpr ⟨by
    simpa only [compiled.circuit.valid.entries_eq] using Modules.Prepared.entry_mem selected, checked⟩

/-- `ptrEqFree`-free executable-run completeness for `ModulesArtifact.check`. -/
theorem ModulesArtifact.run_complete_exact [Fintype F] {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    {name : String} {args : List (SourceValue F)} {fuel : Nat}
    {value : SourceValue F} {heap : Heap F} {hints : prepared.environment.source.HintProvider}
    (executed : prepared.run name args fuel hints = .ok (value, heap))
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode compiled.specialized.program.enums
      ∃ wires output rows,
        DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
        output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        compiled.check rom name wires output rows = .ok () ∧
        HeapCells (rom.decode compiled.specialized.program.enums) encode heap ∧
        Represents (rom.decode compiled.specialized.program.enums) heap value (value.mapAddress encode) :=
  compiled.check_complete_exact (Modules.Prepared.run_exact_spec executed) capacity

/-- `ptrEqFree`-free executable-run completeness for `ModulesArtifact.checkMemo`. -/
theorem ModulesArtifact.runMemo_complete_exact [Fintype F] {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    {name : String} {args : List (SourceValue F)} {fuel : Nat}
    {value : SourceValue F} {heap : Heap F} {hints : prepared.environment.source.HintProvider}
    (executed : prepared.run name args fuel hints = .ok (value, heap))
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode compiled.specialized.program.enums
      ∃ wires output rows,
        DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
        output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        compiled.checkMemo rom name wires output rows = .ok () ∧
        HeapCells (rom.decode compiled.specialized.program.enums) encode heap ∧
        Represents (rom.decode compiled.specialized.program.enums) heap value (value.mapAddress encode) :=
  compiled.checkMemo_complete_exact (Modules.Prepared.run_exact_spec executed) capacity

/-- `ptrEqFree`-free physical-derivation completeness for `ModulesArtifact` over
`Physical.Prepared` and `WidthROM.ofHeapEncode`. -/
theorem ModulesArtifact.physical_heap_complete_exact {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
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
        Circuit.Derives physical.system (Circuit.Erasure.rawROM wrom)
          (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) ∧
        HeapCells
          (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
            compiled.specialized.program.enums)
          encode heap ∧
        Represents
          (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
            compiled.specialized.program.enums)
          heap value (value.mapAddress encode) := by
  obtain ⟨entry, selected, evaluated⟩ := evaluated
  exact ⟨entry, selected,
    compiled.circuit.physical_heap_complete_exact physical (Modules.Prepared.entry_mem selected)
      evaluated encode distinct⟩

/-- `ptrEqFree`-free physical memo-checker completeness for `ModulesArtifact`. -/
theorem ModulesArtifact.physical_checkMemo_complete_exact [Fintype F] {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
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
          physical.checkMemo wrom ⟨entry.resolved.name, wires, output⟩ rows = .ok () ∧
          HeapCells
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            encode heap ∧
          Represents
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            heap value (value.mapAddress encode) := by
  obtain ⟨entry, selected, evaluated⟩ := evaluated
  exact ⟨entry, selected,
    compiled.circuit.physical_checkMemo_complete_exact physical (Modules.Prepared.entry_mem selected)
      evaluated capacity⟩

/-- `ptrEqFree`-free executable-run completeness all the way to `Physical.Prepared.checkMemo`
over `WidthROM.ofHeapEncode`, preserving `HeapCells` and `Represents`. -/
theorem ModulesArtifact.physical_run_complete_exact [Fintype F] {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {name : String} {args : List (SourceValue F)} {fuel : Nat}
    {value : SourceValue F} {heap : Heap F} {hints : prepared.environment.source.HintProvider}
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
          physical.checkMemo wrom ⟨entry.resolved.name, wires, output⟩ rows = .ok () ∧
          HeapCells
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            encode heap ∧
          Represents
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            heap value (value.mapAddress encode) :=
  compiled.physical_checkMemo_complete_exact physical (Modules.Prepared.run_exact_spec executed) capacity

/-- `ptrEqFree`-free grouped-plan completeness for `ModulesArtifact`. -/
theorem ModulesArtifact.grouped_heap_complete_exact {program : Modules.Program F}
    {prepared : Modules.Prepared program} (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {id : String → Except String Nat} (plan : Grouping.Plan physical.system id)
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
        plan.Derives (Circuit.Erasure.rawROM wrom)
          (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) ∧
        HeapCells
          (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
            compiled.specialized.program.enums)
          encode heap ∧
        Represents
          (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
            compiled.specialized.program.enums)
          heap value (value.mapAddress encode) := by
  obtain ⟨entry, selected, evaluated⟩ := evaluated
  exact ⟨entry, selected,
    compiled.circuit.grouped_heap_complete_exact physical plan (Modules.Prepared.entry_mem selected)
      evaluated encode distinct⟩

/-! ### `DegreeBudget` exact completeness (`S7-04`) -/

namespace DegreeBudget

/-- `ptrEqFree`-free unit-checker completeness for `compileQuotientAware`, exposing
the concrete encoded ROM, `HeapCells`, and `Represents`. -/
theorem compileQuotientAware_check_complete_exact {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {prog : Modules.Program F} {prepared : Modules.Prepared prog}
    {logBlowup extDegree : Nat} {base : Config} {isZk : Bool}
    {res : BudgetedArtifact prepared logBlowup isZk}
    (_hcomp : compileQuotientAware prepared logBlowup base extDegree isZk = .ok res)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : prepared.ExactEvalFn name args value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode res.artifact.specialized.program.enums
      ∃ wires output rows,
        DecodesValues res.artifact.circuit.system.enums wires (entryValues args) ∧
        output.decode res.artifact.circuit.system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        res.artifact.check rom name wires output rows = .ok () ∧
        HeapCells (rom.decode res.artifact.specialized.program.enums) encode heap ∧
        Represents (rom.decode res.artifact.specialized.program.enums) heap value (value.mapAddress encode) :=
  res.artifact.check_complete_exact evaluated capacity

/-- `ptrEqFree`-free memo-checker completeness for `compileQuotientAware`. -/
theorem compileQuotientAware_checkMemo_complete_exact {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {prog : Modules.Program F} {prepared : Modules.Prepared prog}
    {logBlowup extDegree : Nat} {base : Config} {isZk : Bool}
    {res : BudgetedArtifact prepared logBlowup isZk}
    (_hcomp : compileQuotientAware prepared logBlowup base extDegree isZk = .ok res)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : prepared.ExactEvalFn name args value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode res.artifact.specialized.program.enums
      ∃ wires output rows,
        DecodesValues res.artifact.circuit.system.enums wires (entryValues args) ∧
        output.decode res.artifact.circuit.system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        res.artifact.checkMemo rom name wires output rows = .ok () ∧
        HeapCells (rom.decode res.artifact.specialized.program.enums) encode heap ∧
        Represents (rom.decode res.artifact.specialized.program.enums) heap value (value.mapAddress encode) :=
  res.artifact.checkMemo_complete_exact evaluated capacity

/-- `ptrEqFree`-free executable-run completeness for `compileQuotientAware`. -/
theorem compileQuotientAware_run_complete_exact {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {prog : Modules.Program F} {prepared : Modules.Prepared prog}
    {logBlowup extDegree : Nat} {base : Config} {isZk : Bool}
    {res : BudgetedArtifact prepared logBlowup isZk}
    (_hcomp : compileQuotientAware prepared logBlowup base extDegree isZk = .ok res)
    {name : String} {args : List (SourceValue F)} {fuel : Nat}
    {value : SourceValue F} {heap : Heap F} {hints : prepared.environment.source.HintProvider}
    (executed : prepared.run name args fuel hints = .ok (value, heap))
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ encode : Nat → F,
      let rom := (ROM.ofHeap heap encode).encode res.artifact.specialized.program.enums
      ∃ wires output rows,
        DecodesValues res.artifact.circuit.system.enums wires (entryValues args) ∧
        output.decode res.artifact.circuit.system.enums = some (value.mapAddress encode) ∧
        rom.Valid ∧
        res.artifact.check rom name wires output rows = .ok () ∧
        HeapCells (rom.decode res.artifact.specialized.program.enums) encode heap ∧
        Represents (rom.decode res.artifact.specialized.program.enums) heap value (value.mapAddress encode) :=
  res.artifact.run_complete_exact executed capacity

/-- `ptrEqFree`-free end-to-end physical + grouped + `checkMemo` completeness for
`compileQuotientAware` over `WidthROM.ofHeapEncode`, preserving `HeapCells` and
`Represents`. -/
theorem compileQuotientAware_physical_complete_exact {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {prog : Modules.Program F} {prepared : Modules.Prepared prog}
    {logBlowup extDegree : Nat} {base : Config} {isZk : Bool}
    {res : BudgetedArtifact prepared logBlowup isZk}
    (_hcomp : compileQuotientAware prepared logBlowup base extDegree isZk = .ok res)
    (physical : Physical.Prepared res.artifact.circuit.artifact)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : prepared.ExactEvalFn name args value heap)
    (capacity : heap.length ≤ Fintype.card F) :
    ∃ entry, prepared.find? name = some entry ∧
      ∃ encode : Nat → F,
        let wrom := WidthROM.ofHeapEncode heap encode res.artifact.specialized.program.enums
        ∃ wires output rows,
          DecodesValues res.artifact.circuit.system.enums wires (entryValues args) ∧
          output.decode res.artifact.circuit.system.enums = some (value.mapAddress encode) ∧
          wrom.Valid ∧
          Circuit.Erasure.Signed res.artifact.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
          Circuit.Derives physical.system (Circuit.Erasure.rawROM wrom)
            (Circuit.Erasure.message res.artifact.circuit.system ⟨entry.resolved.name, wires, output⟩) ∧
          physical.checkMemo wrom ⟨entry.resolved.name, wires, output⟩ rows = .ok () ∧
          (∀ (id : String → Except String Nat) (plan : Grouping.Plan physical.system id),
            plan.Derives (Circuit.Erasure.rawROM wrom)
              (Circuit.Erasure.message res.artifact.circuit.system ⟨entry.resolved.name, wires, output⟩)) ∧
          HeapCells
            (((ROM.ofHeap heap encode).encode res.artifact.specialized.program.enums).decode
              res.artifact.specialized.program.enums)
            encode heap ∧
          Represents
            (((ROM.ofHeap heap encode).encode res.artifact.specialized.program.enums).decode
              res.artifact.specialized.program.enums)
            heap value (value.mapAddress encode) := by
  obtain ⟨entry, selected, evaluated⟩ := evaluated
  obtain ⟨encode, distinct⟩ := heap_address_embedding heap capacity
  have hEntryMem := Modules.Prepared.entry_mem selected
  obtain ⟨wires, output, arguments, decoded, _, _, _, derived, cells, represents⟩ :=
    res.artifact.circuit.heap_complete_exact hEntryMem evaluated encode distinct
  have hEnums : res.artifact.circuit.artifact.system.enums = res.artifact.specialized.program.enums :=
    res.artifact.circuit.enums_eq
  have hArtEntry : entry.resolved.name ∈ res.artifact.circuit.artifact.entries := by
    simpa only [res.artifact.circuit.valid.entries_eq] using hEntryMem
  have derived' :
      Circuit.Derives res.artifact.circuit.artifact.system
        ((ROM.ofHeap heap encode).encode res.artifact.circuit.artifact.system.enums)
        ⟨entry.resolved.name, wires, output⟩ := by
    simpa only [GenericArtifact.system, hEnums] using derived
  obtain ⟨hSigned, hPhys, hPlan⟩ := physical.derives_of_ofHeap heap encode hArtEntry derived'
  obtain ⟨rows, hCheck⟩ := Physical.Prepared.checkMemo_of_ofHeap_of_valid
    res.artifact.circuit.valid physical heap encode distinct hEntryMem derived'
  refine ⟨entry, selected, encode, wires, output, rows, arguments, decoded,
    WidthROM.ofHeapEncode_valid heap encode res.artifact.specialized.program.enums distinct,
    hSigned, ?_, ?_, ?_, cells, represents⟩
  · simpa only [GenericArtifact.system, hEnums] using hPhys
  · simpa only [GenericArtifact.system, hEnums] using hCheck
  · intro id plan
    simpa only [GenericArtifact.system, hEnums] using hPlan id plan

end DegreeBudget

/-! ## 4. Non-Vacuity Witness (`ptrEqFree = false` + Pointer Return + `Physical.Prepared`) -/

section NonVacuityWitness

private abbrev WitnessF := Library.U32.Goldilocks.F

/-- Minimal optimizer config retaining the certified compiler + identity layout +
identity deduplication path so all certificates verify directly in the kernel
without `native_decide`. -/
private def sq6WitnessConfig : Config := {
  maxDegree := 3
  shareAuxiliaries := false
  eliminateSelectors := false
  propagateScopes := false
  simplifyConstraints := false
  propagateValues := false
  mergeLookups := false
  deduplicate := false
}

/-- Concrete generic function allocating `42` on the heap, checking
`.builtin .ptrEq [.var "p", .var "p"]` against `1`, and returning `.var "p"`
(a pointer-bearing `.ptr .field` return value). -/
private def sq6PtrEqGenericFn : Generic.Function WitnessF := {
  name := "A::f"
  params := []
  result := .ptr .field
  body :=
    .letValue (.bind "p") (.store (.literal 42))
      (.letValue (.bind "eq") (.builtin .ptrEq [.var "p", .var "p"])
        (.letValue .wildcard (.builtin (.assertEq {}) [.var "eq", .literal 1])
          (.var "p")))
}

/-- Concrete Goldilocks module program containing `A::f`. -/
def sq6PtrEqProgram : Modules.Program WitnessF := {
  signatures := []
  modules := [{
    name := "A"
    body := .definitions {
      program := {
        functions := [{
          name := "f"
          params := []
          result := .ptr .field
          body := sq6PtrEqGenericFn.body
        }]
      }
    }
  }]
}

/-- Linked generic program for `sq6PtrEqProgram`. -/
def sq6PtrEqGenericProgram : Generic.Program WitnessF :=
  { functions := [sq6PtrEqGenericFn] }

/-- Lowered core function matching `sq6PtrEqGenericFn`. -/
private def sq6PtrEqCoreFn : Aiur.Function WitnessF := {
  name := "A::f"
  params := []
  result := .ptr .field
  body :=
    .letValue (.bind "p") (.store (.literal 42))
      (.letValue (.bind "eq")
        (.letValue (.tuple [.bind "$ptrEqLeft", .bind "$ptrEqRight"])
          (.tuple [.var "p", .var "p"])
          (.ptrEq (.var "$ptrEqLeft") (.var "$ptrEqRight")))
        (.letValue .wildcard
          (.letValue (.tuple [.bind "$assertLeft", .bind "$assertRight"])
            (.tuple [.var "eq", .literal 1])
            (.assertEq {} (.var "$assertLeft") (.var "$assertRight")))
          (.var "p")))
}

/-- Lowered core program for `sq6PtrEqGenericProgram`. -/
private def sq6PtrEqCoreProgram : Aiur.Program WitnessF :=
  { functions := [sq6PtrEqCoreFn] }

/-- Checked generic source for `sq6PtrEqGenericProgram`. -/
def sq6PtrEqSource : Generic.Source WitnessF := {
  program := sq6PtrEqGenericProgram
  tables := { functions := [] }
  tablesChecked := by
    simp [typecheck, checkDeclarations, duplicateName, findDuplicate, checkTables,
      Except.mapError, pure, Except.pure, bind, Except.bind]
}

private theorem sq6_ofSymbol : Generic.Instance.ofSymbol "A::f" = .ok ⟨"A::f", []⟩ := by
  simp [Generic.Instance.ofSymbol]

private theorem sq6_typecheck_core : typecheck sq6PtrEqCoreProgram = .ok () := by
  simp [typecheck, sq6PtrEqCoreProgram, sq6PtrEqCoreFn, checkDeclarations, duplicateName,
    findDuplicate, checkTables, checkFunction, inferType, inferTypes, checkPattern,
    patternTypes, patternTypesList, requireType, Ty.checkNames, Declarations.layout,
    Declarations.expand, Ty.layoutWith, Ty.pointerFree, Layout.pointerFree,
    Except.mapError, pure, Except.pure, bind, Except.bind]

private theorem sq6_prep_expr :
    Generic.Preparation.expression sq6PtrEqGenericProgram 1 [] sq6PtrEqGenericFn.body =
      .ok sq6PtrEqGenericFn.body := by
  simp [sq6PtrEqGenericProgram, sq6PtrEqGenericFn, Generic.Preparation.expression,
    Generic.Preparation.pattern, Generic.Builtin.subst, pure, Except.pure, bind, Except.bind]

private theorem sq6_ctrl_fn :
    Generic.ControlLower.function sq6PtrEqGenericFn.body [] = .ok sq6PtrEqGenericFn.body := by
  simp [sq6PtrEqGenericFn, Generic.ControlLower.function, Generic.ControlLower.hasControl,
    pure, Except.pure]

private theorem sq6_lower_safe : sq6PtrEqGenericFn.body.lowerSafe [] := by
  simp [sq6PtrEqGenericFn, Generic.Expr.lowerSafe, Generic.PatternLowering.LetSafe,
    Generic.Pattern.toCore?]

private theorem sq6_lower_body : sq6PtrEqGenericFn.body.lower [] = sq6PtrEqCoreFn.body := by
  simp [sq6PtrEqGenericFn, sq6PtrEqCoreFn, Generic.Expr.lower, Generic.PatternLowering.lowerLet,
    Generic.Pattern.toCore?, Generic.BuiltinLowering.expression]

private theorem sq6_compilerFunction :
    sq6PtrEqSource.compilerFunction? "A::f" = some sq6PtrEqCoreFn := by
  unfold Generic.Source.compilerFunction?
  rw [sq6_ofSymbol]
  have hfind : sq6PtrEqGenericProgram.findFunction? "A::f" = some sq6PtrEqGenericFn := by
    simp [sq6PtrEqGenericProgram, sq6PtrEqGenericFn, Generic.Program.findFunction?]
  have harg : Generic.arguments ([] : List String) [] = .ok [] := rfl
  have hfn : Generic.Preparation.function sq6PtrEqGenericProgram ⟨"A::f", []⟩ = .ok sq6PtrEqCoreFn := by
    unfold Generic.Preparation.function
    rw [hfind]
    have hparams : sq6PtrEqGenericFn.typeParams = [] := rfl
    have hconsts : sq6PtrEqGenericProgram.consts.length + 1 = 1 := rfl
    have hfparams : sq6PtrEqGenericFn.params = [] := rfl
    have hres : sq6PtrEqGenericFn.result = .ptr .field := rfl
    simp only [hparams, harg, hconsts, hfparams, bind, Except.bind, List.map_nil]
    rw [sq6_prep_expr]
    dsimp only
    rw [sq6_ctrl_fn]
    dsimp only
    rw [decide_eq_true sq6_lower_safe]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, sq6_lower_body, hres,
      Generic.Instance.symbol, Generic.Ty.subst, Generic.Ty.toCore, sq6PtrEqCoreFn,
      pure, Except.pure, List.isEmpty_nil]
  change (Except.ok ⟨"A::f", []⟩ >>= Generic.Preparation.function sq6PtrEqGenericProgram).toOption =
    some sq6PtrEqCoreFn
  simp only [bind, Except.bind, hfn, Except.toOption]

private theorem sq6_source_checkEntry : sq6PtrEqSource.checkEntry "A::f" = .ok () := by
  unfold Generic.Source.checkEntry
  have hfind : sq6PtrEqGenericProgram.findFunction? "A::f" = some sq6PtrEqGenericFn := by
    simp [sq6PtrEqGenericProgram, sq6PtrEqGenericFn, Generic.Program.findFunction?]
  have hcol : Generic.collectEnums sq6PtrEqGenericProgram [] 1024 [] [] = .ok [] := rfl
  simp only [sq6PtrEqSource]
  rw [hfind]
  have hisInline : sq6PtrEqGenericFn.isInline = false := rfl
  have htparams : sq6PtrEqGenericFn.typeParams = [] := rfl
  have hparams : sq6PtrEqGenericFn.params = [] := rfl
  have hres : sq6PtrEqGenericFn.result = .ptr .field := rfl
  simp only [hisInline, htparams, hparams, hres, Bool.false_eq_true, ↓reduceIte,
    List.isEmpty_nil, Bool.not_true, List.map_nil, List.flatMap_nil,
    bind, Except.bind, pure, Except.pure]
  rw [hcol]
  simp [Aiur.checkEntry, Aiur.Program.findSignature?, Aiur.Program.findFunction?,
    Aiur.checkEntryTypes, Except.mapError, pure, Except.pure]

private theorem sq6_core_checkEntry : Aiur.checkEntry sq6PtrEqCoreProgram "A::f" = .ok () := by
  simp [Aiur.checkEntry, Aiur.Program.findSignature?, Aiur.Program.findFunction?,
    Aiur.checkEntryTypes, sq6PtrEqCoreProgram, sq6PtrEqCoreFn]

private theorem sq6_sourceFunction :
    sq6PtrEqSource.program.sourceFunction? "A::f" =
      some ⟨[], [], sq6PtrEqGenericFn.body⟩ := by
  unfold Generic.Program.sourceFunction?
  rw [sq6_ofSymbol]
  have harg : Generic.arguments ([] : List String) [] = .ok [] := rfl
  have hfind : sq6PtrEqGenericProgram.findFunction? "A::f" = some sq6PtrEqGenericFn := by
    simp [sq6PtrEqGenericProgram, sq6PtrEqGenericFn, Generic.Program.findFunction?]
  simp only [sq6PtrEqSource, Except.toOption, bind, Option.bind, hfind, sq6PtrEqGenericFn, harg,
    List.map_nil, pure]

private theorem sq6_core_enums : sq6PtrEqCoreProgram.enums = [] := rfl
private theorem sq6_core_fn_names : sq6PtrEqCoreProgram.functions.map (·.name) = ["A::f"] := rfl
private theorem sq6_core_map_names : sq6PtrEqCoreProgram.maps.map (·.name) = [] := rfl

private theorem sq6_checkLowerTypes :
    (sq6PtrEqGenericFn.body.checkLowerTypes sq6PtrEqCoreProgram [] []).isSome = true := by
  have hp :
      Generic.Pattern.lowerBindingTypes ([] : Declarations) ([] : Generic.SourceSemantics.Types)
        (.bind "p" : Generic.Pattern WitnessF) (.ptr .field) = some [("p", .ptr .field)] := by
    simp [Generic.Pattern.lowerBindingTypes, Generic.Consts.dependencies,
      Generic.PatternLowering.planTree, pure, StateT.pure,
      Generic.PatternLowering.PlanTree.bindTypes]
  have heq :
      Generic.Pattern.lowerBindingTypes ([] : Declarations) ([] : Generic.SourceSemantics.Types)
        (.bind "eq" : Generic.Pattern WitnessF) .field = some [("eq", .field)] := by
    simp [Generic.Pattern.lowerBindingTypes, Generic.Consts.dependencies,
      Generic.PatternLowering.planTree, pure, StateT.pure,
      Generic.PatternLowering.PlanTree.bindTypes]
  have hw :
      Generic.Pattern.lowerBindingTypes ([] : Declarations) ([] : Generic.SourceSemantics.Types)
        (.wildcard : Generic.Pattern WitnessF) (.tuple []) = some [] := by
    simp [Generic.Pattern.lowerBindingTypes, Generic.Consts.dependencies,
      Generic.PatternLowering.planTree, pure, StateT.pure,
      Generic.PatternLowering.PlanTree.bindTypes]
  have h1 :
      sq6PtrEqGenericFn.body.checkLowerTypes sq6PtrEqCoreProgram [] [] = some (.ptr .field) := by
    simp only [sq6PtrEqGenericFn,
      Generic.Expr.checkLowerTypes, Generic.Expr.lower, Generic.PatternLowering.lowerLet,
      Generic.Pattern.toCore?, Generic.BuiltinLowering.expression, hp, heq, hw,
      Generic.Engine.inScope,
      sq6_core_enums, sq6_core_fn_names, sq6_core_map_names,
      Aiur.inferType, Aiur.inferTypes, Aiur.checkPattern, Aiur.patternTypes, Aiur.patternTypesList,
      Aiur.findDuplicate, Aiur.requireType, Aiur.Ty.pointerFree, Aiur.Layout.pointerFree,
      Aiur.Declarations.layout, Aiur.Declarations.expand, Aiur.Ty.checkNames, Aiur.Ty.layoutWith,
      List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, List.find?, List.append_nil,
      List.cons_append, List.nil_append, List.not_mem_nil, List.mem_cons, or_false,
      List.length_cons, List.length_nil, List.all_cons, List.all_nil,
      Option.map_some, Except.toOption, id_eq,
      bind, Option.bind, Except.bind, pure, Except.pure,
      beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, Bool.not_true, Bool.and_self,
      ↓reduceIte,
      show ("eq" == "p") = false from rfl,
      show ("$ptrEqLeft" == "$ptrEqRight") = false from rfl,
      show ("$assertLeft" == "$assertRight") = false from rfl,
      show "$ptrEqRight" ≠ "$ptrEqLeft" from by decide,
      show "$assertRight" ≠ "$assertLeft" from by decide]
  rw [h1]
  rfl

/-- Concrete specialized artifact for `sq6PtrEqSource`. -/
def sq6PtrEqSpecialized : Generic.Specialized sq6PtrEqSource ["A::f"] where
  program := sq6PtrEqCoreProgram
  valid := by
    refine ⟨sq6_typecheck_core, rfl, rfl, ?_, by simp [sq6PtrEqCoreProgram],
      by simp [Generic.closedEnums, sq6PtrEqCoreProgram], ?_, ?_⟩
    · intro n hn
      simp only [Generic.callableNames, sq6PtrEqCoreProgram, sq6PtrEqCoreFn,
        List.map_cons, List.map_nil, List.append_nil, List.mem_singleton] at hn
      subst hn
      rw [sq6_compilerFunction]
      simp [sq6PtrEqCoreProgram, sq6PtrEqCoreFn, Aiur.Program.findFunction?]
    · intro f hf
      simp only [sq6PtrEqCoreProgram, List.mem_singleton] at hf
      subst hf
      refine ⟨by simp [sq6PtrEqCoreFn], ?_⟩
      simp [Generic.Engine.inScope, Generic.callableNames,
        sq6PtrEqCoreProgram, sq6PtrEqCoreFn]
    · intro n hn
      simp only [List.mem_singleton] at hn
      subst hn
      exact ⟨by simp [Generic.callableNames, sq6PtrEqCoreProgram, sq6PtrEqCoreFn],
        sq6_source_checkEntry, sq6_core_checkEntry⟩
  sourceClosed := by
    intro n hn
    simp only [Generic.callableNames, sq6PtrEqCoreProgram, sq6PtrEqCoreFn,
      List.map_cons, List.map_nil, List.append_nil, List.mem_singleton] at hn
    subst hn
    rw [sq6_sourceFunction]
    simp [Generic.SourceSemantics.inScope, sq6PtrEqGenericFn]
  loweringReady := by
    intro n hn
    simp only [Generic.callableNames, sq6PtrEqCoreProgram, sq6PtrEqCoreFn,
      List.map_cons, List.map_nil, List.append_nil, List.mem_singleton] at hn
    subst hn
    rw [sq6_sourceFunction, sq6_compilerFunction]
    rfl
  typedLowering := by
    intro n hn
    simp only [Generic.callableNames, sq6PtrEqCoreProgram, sq6PtrEqCoreFn,
      List.map_cons, List.map_nil, List.append_nil, List.mem_singleton] at hn
    subst hn
    rw [sq6_sourceFunction]
    have hlen : sq6PtrEqGenericProgram.consts.length + 1 = 1 := rfl
    simp only [Option.all_some, sq6PtrEqSource, hlen, List.map_nil]
    rw [sq6_prep_expr]
    dsimp only
    rw [sq6_ctrl_fn]
    exact sq6_checkLowerTypes

/-- The concrete specialized program uses `ptr_eq`, so `ptrEqFree = false` and
legacy `ptrEqFree`-gated completeness theorems cannot apply to it. -/
theorem sq6_ptrEq_ptrEqFree_false : sq6PtrEqSpecialized.program.ptrEqFree = false := by
  simp [sq6PtrEqSpecialized, sq6PtrEqCoreProgram, sq6PtrEqCoreFn,
    Aiur.Program.ptrEqFree, Aiur.Expr.ptrEqFree]

private def sq6PtrEqTree : Inlining.Tree WitnessF :=
  .letValue (.bind "p") (.store (.literal 42))
    (.letValue (.bind "eq")
      (.letValue (.tuple [.bind "$ptrEqLeft", .bind "$ptrEqRight"])
        (.tuple [.var "p", .var "p"])
        (.ptrEq (.var "$ptrEqLeft") (.var "$ptrEqRight")))
      (.letValue .wildcard
        (.letValue (.tuple [.bind "$assertLeft", .bind "$assertRight"])
          (.tuple [.var "eq", .literal 1])
          (.assertEq {} (.var "$assertLeft") (.var "$assertRight")))
        (.var "p")))

private theorem sq6_inlineNames_eq : sq6PtrEqSpecialized.inlineNames = [] := by
  unfold Generic.Specialized.inlineNames
  simp [sq6PtrEqSpecialized, sq6PtrEqCoreProgram, sq6PtrEqCoreFn, sq6_ofSymbol,
    sq6PtrEqSource, sq6PtrEqGenericProgram, sq6PtrEqGenericFn, Generic.Program.findFunction?]

private theorem sq6_tree_checkTypes :
    sq6PtrEqTree.checkTypes sq6PtrEqCoreProgram [] = some (.ptr .field) := by
  simp only [sq6PtrEqTree, Inlining.Tree.checkTypes, Inlining.Tree.target,
    sq6_core_enums, Aiur.inferType, Aiur.inferTypes, Aiur.checkPattern,
    Aiur.patternTypes, Aiur.patternTypesList, Aiur.findDuplicate, Aiur.requireType,
    Aiur.Ty.pointerFree, Aiur.Layout.pointerFree, Aiur.Declarations.layout,
    Aiur.Declarations.expand, Aiur.Ty.checkNames, Aiur.Ty.layoutWith,
    List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, List.find?, List.append_nil,
    List.cons_append, List.nil_append, List.not_mem_nil, List.mem_cons, or_false,
    List.length_cons, List.length_nil,
    Option.map_some, Except.toOption,
    bind, Option.bind, Except.bind, pure, Except.pure,
    beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
    show ("eq" == "p") = false from rfl,
    show ("$ptrEqLeft" == "$ptrEqRight") = false from rfl,
    show ("$assertLeft" == "$assertRight") = false from rfl,
    show "$ptrEqRight" ≠ "$ptrEqLeft" from by decide,
    show "$assertRight" ≠ "$assertLeft" from by decide]

private def sq6PtrEqInlined :
    Inlining.Prepared sq6PtrEqSpecialized.program sq6PtrEqSpecialized.inlineNames ["A::f"] where
  bodies := [("A::f", sq6PtrEqTree)]
  checked := sq6_typecheck_core
  valid := by
    have hprog :
        Inlining.Bodies.program [("A::f", sq6PtrEqTree)] sq6PtrEqSpecialized.program
          sq6PtrEqSpecialized.inlineNames = sq6PtrEqCoreProgram := by
      rw [sq6_inlineNames_eq]
      simp [Inlining.Bodies.program, Inlining.Bodies.function, Inlining.Bodies.body,
        sq6PtrEqSpecialized, sq6PtrEqCoreProgram, sq6PtrEqCoreFn, sq6PtrEqTree,
        Inlining.Tree.target]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hprog] using sq6_typecheck_core
    · intro f hf
      simp only [sq6PtrEqSpecialized, sq6PtrEqCoreProgram, List.mem_singleton] at hf
      subst hf
      have hbody : Inlining.Bodies.body [("A::f", sq6PtrEqTree)] sq6PtrEqCoreFn.name = sq6PtrEqTree := by
        simp [Inlining.Bodies.body, sq6PtrEqCoreFn]
      rw [hbody, hprog]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [sq6PtrEqTree, sq6PtrEqCoreFn, Inlining.Tree.source]
      · simp [sq6PtrEqTree, Inlining.Tree.Safe]
      · exact sq6_tree_checkTypes
      · simp [sq6PtrEqTree, sq6PtrEqCoreProgram, Inlining.Tree.target, Generic.Engine.inScope,
          Generic.callableNames, sq6PtrEqCoreFn]
    · intro n hn
      simp only [List.mem_singleton] at hn
      subst hn
      rw [hprog]
      refine ⟨?_, sq6_core_checkEntry⟩
      rw [sq6_inlineNames_eq]
      simp

private def sq6WitnessLogical : ScopedChip WitnessF := {
  name := "A::f"
  inputs := []
  output := { type := .ptr .field, words := [0] }
  roles := #[.output, .auxiliary 0, .selector, .selector, .auxiliary 2]
  aliases := #[none, none, none, none, none]
  scopes := #[
    { activation := .const 1, path := [] },
    { activation := .var 2, path := [(0, 0)] },
    { activation := .var 3, path := [(0, 1)] }]
  equations := #[
    { scope := 0, polynomial := .mul (.var 2) (.sub (.var 2) (.const 1)) },
    { scope := 0, polynomial := .mul (.var 3) (.sub (.var 3) (.const 1)) },
    { scope := 0, polynomial := .mul (.var 3) (.add (.const 0) (.var 2)) },
    { scope := 0, polynomial := .sub (.add (.add (.const 0) (.var 2)) (.var 3)) (.const 1) },
    { scope := 1, polynomial := .sub (.var 1) (.var 1) },
    { scope := 2, polynomial := .sub (.add (.const 0) (.mul (.sub (.var 1) (.var 1)) (.var 4))) (.const 1) },
    { scope := 0, polynomial := .sub (.var 2) (.const 1) },
    { scope := 0, polynomial := .sub (.var 0) (.var 1) },
    { scope := 0, polynomial := .sub (.var 0) (.var 0) },
    { scope := 0, polynomial := .sub (.var 0) (.var 0) },
    { scope := 0, polynomial := .sub (.var 0) (.var 0) }]
  calls := #[]
  cells := #[{ scope := 0, address := .var 1, value := { type := .field, words := [.const 42] } }]
  choices := #[{ parent := 0, children := [1, 2] }]
}

private def sq6WitnessLayout : ColumnLayout := {
  columnOf := #[some 0, some 1, some 2, some 3, some 4]
  occupants := #[[0], [1], [2], [3], [4]]
}

private def sq6WitnessChip : Circuit.Chip WitnessF :=
  emitChip sq6WitnessLogical sq6WitnessLayout

private def sq6WitnessSystem : Circuit.System WitnessF :=
  ⟨[sq6WitnessChip], [], [], []⟩

private theorem sq6_compiler_fn_ok :
    Compiler.function sq6PtrEqCoreProgram sq6WitnessConfig sq6PtrEqCoreFn true =
      .ok sq6WitnessLogical := by
  unfold Compiler.function
  simp [sq6PtrEqCoreProgram, sq6PtrEqCoreFn, sq6WitnessConfig, sq6WitnessLogical,
    Compiler.freshValue, Compiler.getLayout, Compiler.fresh, Compiler.equation,
    Compiler.getScope, Compiler.validateParameters, Compiler.lower, Compiler.lowerArgs,
    Compiler.pattern, Compiler.patternList, Compiler.equalValue, Compiler.failure,
    Compiler.choice, Compiler.choiceState, Compiler.choiceAliases, Compiler.choiceEquations,
    Compiler.choiceChildren, Compiler.choicePrefix, Compiler.choiceSelectors,
    Compiler.destination, Compiler.splitValues,
    Declarations.layout, Declarations.expand, Ty.checkNames, Ty.layoutWith, Layout.width,
    Ty.pointerFree, Layout.pointerFree, WireValue.field, WireValue.tuple, WireValue.map,
    List.range_succ, bind, Except.bind, pure, Except.pure, StateT.bind, StateT.pure,
    StateT.run, StateT.lift, get, set, modify, modifyGet, getThe,
    MonadState.get, MonadState.modifyGet,
    MonadStateOf.get, MonadStateOf.set, MonadStateOf.modifyGet,
    StateT.get, StateT.set, StateT.modifyGet, liftM, monadLift, MonadLift.monadLift,
    Except.mapError]

private theorem sq6_alloc_cert : Allocation.Certificate sq6WitnessLogical sq6WitnessLayout := by
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro choice hc
    simp only [sq6WitnessLogical, List.mem_singleton] at hc
    subst hc
    refine ⟨Or.inr ⟨⟨0, .sub (.add (.add (.const 0) (.var 2)) (.var 3)) (.const 1)⟩,
        by simp [sq6WitnessLogical], rfl, rfl⟩, Or.inl ?_⟩
    intro ⟨i, hi⟩
    match i with
    | 0 =>
      refine ⟨Or.inr ⟨⟨0, .mul (.var 2) (.sub (.var 2) (.const 1))⟩,
        by simp [sq6WitnessLogical], rfl, rfl⟩, Or.inl rfl⟩
    | 1 =>
      refine ⟨Or.inr ⟨⟨0, .mul (.var 3) (.sub (.var 3) (.const 1))⟩,
        by simp [sq6WitnessLogical], rfl, rfl⟩,
        Or.inr (Or.inr ⟨⟨0, .mul (.var 3) (.add (.const 0) (.var 2))⟩,
          by simp [sq6WitnessLogical], rfl, rfl⟩)⟩
  · decide
  · decide
  · have hlt : ∀ i ∈ Allocation.usedIds sq6WitnessLogical, i < 5 := by decide
    intro i hi j hj hcol
    have hi' := hlt i hi
    have hj' := hlt j hj
    have h1 : sq6WitnessLayout.column i = i := by
      match i, hi' with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    have h2 : sq6WitnessLayout.column j = j := by
      match j, hj' with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    rw [h1, h2] at hcol
    exact Or.inl hcol

private theorem sq6_chip_wellFormed : sq6WitnessChip.wellFormed = true := by
  decide

private theorem sq6_chip_degreeBound :
    sq6WitnessChip.stats.maxConstraintDegree ≤ 3 ∧
    sq6WitnessChip.stats.maxLookupDegree ≤ 2 ∧
    sq6WitnessChip.maxLookupGuardDegree ≤ 1 := by
  decide

private def sq6CheckedLayout : CheckedLayout sq6WitnessLogical where
  logical := sq6WitnessLogical
  layout := sq6WitnessLayout
  chip := sq6WitnessChip
  equivalent := realizes_emit
    ⟨fun _ a h => ⟨a, h, rfl, rfl⟩, fun _ a h => ⟨a, h, rfl, rfl⟩⟩
    sq6_alloc_cert sq6_chip_wellFormed
  name_eq := rfl
  inputTypes := rfl
  outputType := rfl

private theorem sq6_dedup_cert :
    Dedup.Certificate sq6WitnessSystem sq6WitnessSystem [] ["A::f"] := by
  have hchk : Circuit.checkChips [] [sq6WitnessChip] = .ok () := by
    simp [Circuit.checkChips, sq6_chip_wellFormed, bind, Except.bind, pure, Except.pure]
  have hname : sq6WitnessChip.name = "A::f" := rfl
  have hren : sq6WitnessChip.rename (Dedup.rename []) = sq6WitnessChip := by
    simp [sq6WitnessChip, emitChip, sq6WitnessLogical, Circuit.Chip.rename, Dedup.rename]
  have hrename_id : ∀ s, Dedup.rename [] s = s := fun s => by simp [Dedup.rename]
  refine ⟨by simp, ?_, ?_, rfl, by simp [sq6WitnessSystem, Circuit.System.mapClaims],
    rfl, hchk, hchk, by simp [Dedup.rename]⟩
  · intro c hc
    simp only [sq6WitnessSystem, List.mem_singleton] at hc; subst hc
    simp only [sq6WitnessSystem, Circuit.System.findChip?, List.find?, hrename_id, hname,
      beq_self_eq_true, hren]
  · intro c hc
    simp only [sq6WitnessSystem, List.mem_singleton] at hc; subst hc
    simp only [sq6WitnessSystem, Circuit.System.findChip?, List.find?, hname, beq_self_eq_true,
      Option.isSome_some]

private def sq6WitnessArtifact : Artifact WitnessF where
  config := sq6WitnessConfig
  entries := ["A::f"]
  layouts := [sq6CheckedLayout.toLaidOutChip]
  system := sq6WitnessSystem
  representatives := []
  unmerged := sq6WitnessSystem
  deduplication := sq6_dedup_cert
  degreeBound := by
    intro chip hmem
    simp only [sq6WitnessSystem, List.mem_singleton] at hmem
    subst hmem
    exact sq6_chip_degreeBound

/-- Concrete optimized `GenericArtifact` for `sq6PtrEqSpecialized`. -/
def sq6PtrEqGenericArtifact : GenericArtifact sq6PtrEqSpecialized where
  inlined := sq6PtrEqInlined
  artifact := sq6WitnessArtifact
  config := sq6WitnessConfig
  valid := by
    have hinl : sq6PtrEqInlined.program = sq6PtrEqCoreProgram := by
      change Inlining.Bodies.program [("A::f", sq6PtrEqTree)] sq6PtrEqSpecialized.program
        sq6PtrEqSpecialized.inlineNames = sq6PtrEqCoreProgram
      rw [sq6_inlineNames_eq]
      simp [Inlining.Bodies.program, Inlining.Bodies.function, Inlining.Bodies.body,
        sq6PtrEqSpecialized, sq6PtrEqCoreProgram, sq6PtrEqCoreFn, sq6PtrEqTree,
        Inlining.Tree.target]
    rw [hinl]
    refine ⟨sq6_typecheck_core, rfl, rfl, ?_, ?_, rfl⟩
    · intro n hn
      simp only [List.mem_singleton] at hn; subst hn
      simp [sq6PtrEqCoreProgram, sq6PtrEqCoreFn, Aiur.Program.findFunction?]
    · refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact ⟨sq6WitnessConfig, sq6WitnessLogical, sq6CheckedLayout,
        Nat.le_refl 3, Nat.le_refl 3, sq6_compiler_fn_ok, rfl⟩

private theorem sq6_erasure_compat : Circuit.Erasure.Compatible sq6WitnessSystem := by
  have hmemList : sq6WitnessChip.memory =
      [{ address := .var 1
         value := { type := .field, words := [.const 42] }
         enable := .const 1 }] := by
    simp [sq6WitnessChip, emitChip, sq6WitnessLogical, sq6WitnessLayout,
      ColumnLayout.expression, ColumnLayout.column, ScopedChip.activation,
      WireValue.map, Polynomial.subst, Polynomial.simplify]
  refine ⟨by simp [sq6WitnessSystem, sq6WitnessChip, emitChip, sq6WitnessLogical], ?_⟩
  intro c hc lookup hmem
  simp only [sq6WitnessSystem, List.mem_singleton] at hc; subst hc
  rw [hmemList] at hmem
  simp only [List.mem_singleton] at hmem; subst hmem
  simp [sq6WitnessSystem, Declarations.layout, Declarations.expand, Ty.checkNames, Ty.layoutWith,
    Layout.width, Except.toOption, bind, Except.bind, pure, Except.pure]

private theorem sq6_phys_dedup_cert :
    Dedup.Certificate (Circuit.Erasure.system sq6WitnessSystem)
      (Circuit.Erasure.system sq6WitnessSystem) [] ["A::f"] := by
  let ec := Circuit.Erasure.chip sq6WitnessSystem sq6WitnessChip
  have hwf : ec.wellFormed = true := by decide
  have hchk : Circuit.checkChips [] (Circuit.Erasure.system sq6WitnessSystem).chips = .ok () := by
    change Circuit.checkChips [] [ec] = .ok ()
    unfold Circuit.checkChips
    simp only [Bool.false_eq_true, ↓reduceIte, hwf, Bool.not_true,
      bind, Except.bind, pure, Except.pure]
    rfl
  have hname : ec.name = "A::f" := rfl
  have hren : ec.rename (Dedup.rename []) = ec := by
    simp [ec, Circuit.Erasure.chip, Circuit.Chip.rename, sq6WitnessChip, emitChip,
      sq6WitnessLogical, Dedup.rename]
  have hrename_id : ∀ s, Dedup.rename [] s = s := fun s => by simp [Dedup.rename]
  have hchips : (Circuit.Erasure.system sq6WitnessSystem).chips = [ec] := rfl
  refine ⟨by simp, ?_, ?_, rfl,
    by simp [Circuit.Erasure.system, sq6WitnessSystem, Circuit.System.mapClaims],
    rfl, hchk, hchk, by simp [Dedup.rename]⟩
  · intro c hc
    rw [hchips] at hc
    simp only [List.mem_singleton] at hc; subst hc
    rw [Circuit.System.findChip?, hchips, hrename_id, hren]
    simp only [List.find?, hname, beq_self_eq_true]
  · intro c hc
    rw [hchips] at hc
    simp only [List.mem_singleton] at hc; subst hc
    rw [Circuit.System.findChip?, hchips]
    simp only [List.find?, hname, beq_self_eq_true, Option.isSome_some]

private theorem sq6_mapShaped : Physical.MapShaped sq6WitnessSystem := by
  decide

private theorem sq6_phys_faithful :
    ∀ chip ∈ (Circuit.Erasure.system sq6WitnessSystem).chips,
      ((Circuit.Erasure.system sq6WitnessSystem).findChip? chip.name).map
        (Circuit.Chip.rename (Dedup.rename [])) = some chip := by
  let ec := Circuit.Erasure.chip sq6WitnessSystem sq6WitnessChip
  have hchips : (Circuit.Erasure.system sq6WitnessSystem).chips = [ec] := rfl
  have hname : ec.name = "A::f" := rfl
  have hren : ec.rename (Dedup.rename []) = ec := by
    simp [ec, Circuit.Erasure.chip, Circuit.Chip.rename, sq6WitnessChip, emitChip,
      sq6WitnessLogical, Dedup.rename]
  intro chip hmem
  rw [hchips] at hmem
  simp only [List.mem_singleton] at hmem; subst hmem
  rw [Circuit.System.findChip?, hchips]
  simp only [List.find?, hname, beq_self_eq_true, Option.map_some, hren]

/-- Concrete `Physical.Prepared` certificate for `sq6PtrEqGenericArtifact.artifact`. -/
def sq6PtrEqPhysical : Physical.Prepared sq6PtrEqGenericArtifact.artifact where
  compatible := sq6_erasure_compat
  merged := { toResult := Dedup.identity (Circuit.Erasure.system sq6WitnessSystem)
              certificate := sq6_phys_dedup_cert }
  faithful := sq6_phys_faithful
  mapShaped := sq6_mapShaped

/-- `Physical.prepare` literally succeeds on `sq6PtrEqGenericArtifact.artifact`
and returns `sq6PtrEqPhysical`. -/
theorem sq6_ptrEq_physical_prepare_ok :
    Physical.prepare sq6PtrEqGenericArtifact.artifact = .ok sq6PtrEqPhysical := by
  unfold Physical.prepare
  have hcomp : Circuit.Erasure.Compatible sq6WitnessSystem := sq6_erasure_compat
  have hdedup :
      Dedup.certify (Circuit.Erasure.system sq6WitnessSystem) ["A::f"]
        (Dedup.identity (Circuit.Erasure.system sq6WitnessSystem)) =
      .ok sq6PtrEqPhysical.merged := by
    unfold Dedup.certify
    split_ifs with h
    · rfl
    · exact absurd sq6_phys_dedup_cert h
  have hfaith :
      (Dedup.identity (Circuit.Erasure.system sq6WitnessSystem)).system.chips.all (fun chip =>
        decide (((Circuit.Erasure.buildChipMap
          (Circuit.Erasure.system sq6WitnessSystem).chips)[chip.name]?).map
          (Circuit.Chip.rename (Dedup.rename
            (Dedup.identity (Circuit.Erasure.system sq6WitnessSystem)).representatives)) =
          some chip)) = true := by
    apply List.all_eq_true.mpr
    intro chip hmem
    rw [Circuit.Erasure.buildChipMap_getElem?]
    exact decide_eq_true (sq6_phys_faithful chip hmem)
  have hmap : Physical.MapShaped sq6WitnessSystem := sq6_mapShaped
  simp only [sq6PtrEqGenericArtifact, sq6WitnessArtifact, sq6WitnessConfig,
    Bool.false_eq_true, ↓reduceIte, hcomp, ↓reduceDIte, hdedup, bind, Except.bind,
    hmap, pure, Except.pure, sq6PtrEqPhysical]
  split_ifs with h
  · rfl
  · exact absurd hfaith h

private theorem sq6_world_prepare :
    sq6PtrEqSource.world.prepare "A::f" [] = .ok ([], [], sq6PtrEqGenericFn.body) := by
  unfold Generic.Source.world Generic.sourceWorld
  simp only
  rw [sq6_sourceFunction]
  simp [Generic.SourceFunction.prepare]

/-- Concrete execution of `sq6PtrEqSource.run` returns the heap pointer
`.ptr .field 0` with final heap `[.field 42]`. -/
theorem sq6_ptrEq_source_run_ok :
    sq6PtrEqSource.run "A::f" [] 6 = .ok (.ptr .field 0, [.field 42]) := by
  unfold Generic.Source.run
  rw [sq6_source_checkEntry]
  simp only [bind, Except.bind]
  rw [sq6_world_prepare]
  simp only [Except.mapError]
  unfold Generic.SourceSemantics.evalFunctionWith Generic.SourceSemantics.finishFunction
    Generic.SourceSemantics.catchExit
  have hev :
      (Generic.SourceSemantics.evalOutcomeWith sq6PtrEqSource.world
        Generic.SourceSemantics.unavailable [] [] 6 sq6PtrEqGenericFn.body).run [] =
      .ok (.ok (.ptr .field 0), [.field 42]) := by
    simp only [sq6PtrEqGenericFn, Generic.SourceSemantics.evalOutcomeWith,
      Generic.SourceSemantics.World.matchPattern,
      Generic.SourceSemantics.matchPatternWith,
      Generic.Builtin.applyWithHeap, Generic.Builtin.apply,
      evalPtrEq, evalAssertEq, Value.pointerFree,
      List.mapM_cons, List.mapM_nil, List.find?, Value.type,
      get, set, getThe, MonadState.get, MonadStateOf.get, MonadStateOf.set,
      ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure,
      ExceptT.lift, StateT.bind, StateT.pure, StateT.lift, StateT.map, StateT.get, StateT.set,
      Functor.map, pure, Except.pure, bind, Except.bind,
      liftM, monadLift, MonadLift.monadLift,
      beq_self_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
      show ¬ ((0 : Nat) ≥ 1) from by decide,
      show ("eq" == "p") = false from rfl,
      Bool.and_self, List.nil_append, List.cons_append, List.length_nil, List.length_singleton]
  simp only [ExceptT.run, ExceptT.mk, StateT.bind, StateT.pure,
    bind, Except.bind, pure] at hev ⊢
  rw [hev]
  rfl

/-- **Unconditional Anti-Vacuity Witness on Goldilocks (`sq6_ptrEq_physical_complete_nonvacuous`)**:
1. `sq6PtrEqSpecialized.program.ptrEqFree = false`, proving every legacy
   `ptrEqFree`-gated completeness theorem is blocked on this program.
2. `Physical.prepare sq6PtrEqGenericArtifact.artifact = .ok sq6PtrEqPhysical` and
   `sq6PtrEqSource.run "A::f" [] 6 = .ok (.ptr .field 0, [.field 42])`.
3. `GenericArtifact.physical_checkMemo_complete_exact` succeeds unconditionally,
   producing `encode`, `wires`, `output`, `wrom`, `rows` with `wrom.Valid`,
   `Circuit.Erasure.Signed`, `sq6PtrEqPhysical.checkMemo wrom ⟨"A::f", wires, output⟩ rows = .ok ()`,
   `HeapCells`, and `Represents` for the pointer-bearing return value `.ptr .field 0`. -/
theorem sq6_ptrEq_physical_complete_nonvacuous :
    sq6PtrEqSpecialized.program.ptrEqFree = false ∧
    Physical.prepare sq6PtrEqGenericArtifact.artifact = .ok sq6PtrEqPhysical ∧
    sq6PtrEqSource.run "A::f" [] 6 = .ok (.ptr .field 0, [.field 42]) ∧
    ∃ (encode : Nat → WitnessF)
      (wires : List (WireValue WitnessF))
      (output : WireValue WitnessF)
      (rows : List (Circuit.WeightedRow WitnessF)),
      let wrom := WidthROM.ofHeapEncode [(.field 42 : SourceValue WitnessF)]
        encode sq6PtrEqSpecialized.program.enums
      let decodedRom :=
        ((ROM.ofHeap [(.field 42 : SourceValue WitnessF)] encode).encode
          sq6PtrEqSpecialized.program.enums).decode sq6PtrEqSpecialized.program.enums
      DecodesValues sq6PtrEqGenericArtifact.system.enums wires [] ∧
      output.decode sq6PtrEqGenericArtifact.system.enums = some (.ptr .field (encode 0)) ∧
      wrom.Valid ∧
      Circuit.Erasure.Signed sq6PtrEqGenericArtifact.system ⟨"A::f", wires, output⟩ ∧
      sq6PtrEqPhysical.checkMemo wrom ⟨"A::f", wires, output⟩ rows = .ok () ∧
      HeapCells decodedRom encode [.field 42] ∧
      Represents decodedRom [.field 42] (.ptr .field 0) (.ptr .field (encode 0)) := by
  have hCap : ([(.field 42 : SourceValue WitnessF)]).length ≤ Fintype.card WitnessF := by
    simp [WitnessF, Library.U32.Goldilocks.F, Library.U32.Goldilocks.modulus]
  have hEval : Generic.SourceSemantics.ExactEvalFn sq6PtrEqSource.world "A::f" [] []
      (.ptr .field 0) [.field 42] :=
    (Generic.Source.run_spec_exact sq6_ptrEq_source_run_ok).2
  obtain ⟨encode, wires, output, rows, hArgs, hOut, hValid, hSigned, hCheck, hCells, hRep⟩ :=
    sq6PtrEqGenericArtifact.physical_checkMemo_complete_exact sq6PtrEqPhysical
      (by simp) hEval hCap
  simp only [Value.mapAddress] at hOut hRep
  exact ⟨sq6_ptrEq_ptrEqFree_false, sq6_ptrEq_physical_prepare_ok, sq6_ptrEq_source_run_ok,
    encode, wires, output, rows, hArgs, hOut, hValid, hSigned, hCheck, hCells, hRep⟩

private theorem sq6_splitPath_Af : Modules.splitPath "A::f" = ["A", "f"] := by
  unfold Modules.splitPath
  dsimp only [Id.run, ForIn.forIn]
  repeat (rw [Lean.Loop.forIn_eq_of_monadTail]; simp)
  rfl

/-- Concrete `Modules.Assembly` for `sq6PtrEqProgram`. -/
def sq6PtrEqAssembly : Modules.Assembly sq6PtrEqProgram where
  instances := [.mk "A" []]
  fragments := {
    values := [{
      key := .mk "A" []
      decl := {
        name := "A"
        body := .definitions {
          program := {
            functions := [{
              name := "f"
              params := []
              result := .ptr .field
              body := sq6PtrEqGenericFn.body
            }]
          }
        }
      }
      definitions := {
        program := {
          functions := [{
            name := "f"
            params := []
            result := .ptr .field
            body := sq6PtrEqGenericFn.body
          }]
        }
      }
      found := rfl
      body := rfl
      arity := rfl
      names := {
        lookup := fun _ _ => .error "unused"
        valid := fun _ _ _ h => by cases h
      }
      program := sq6PtrEqGenericProgram
      relocated := by
        simp [Modules.rewrite, Modules.rename, Modules.reexpr, Modules.repattern,
          Modules.retype, Generic.Builtin.mapTypesM, Generic.Pattern.bindingNames,
          Modules.Ref.symbol, sq6PtrEqGenericProgram, sq6PtrEqGenericFn,
          pure, Except.pure, bind, Except.bind]
    }]
    covers := rfl
  }
  program := sq6PtrEqGenericProgram
  assembled := by
    simp [Modules.combine, Modules.append, sq6PtrEqGenericProgram]

/-- Concrete `Modules.Selection` resolving `"A::f"` via `NameDenotes.qualified`. -/
def sq6PtrEqSelection
    (hclosed : sq6PtrEqAssembly.instances.contains (.mk "A" []) = true) :
    Modules.Selection sq6PtrEqProgram sq6PtrEqAssembly.instances where
  external := "A::f"
  resolved := {
    target := .mk "A" []
    name := "A::f"
    denotes := by
      have hsym : (Modules.Ref.mk "A" []).symbol = "A" := by
        simp [Modules.Ref.symbol]
      have hren : Modules.rename (Modules.Ref.mk "A" []).symbol "f" = "A::f" := by
        simp [Modules.rename, hsym]
      have hq : Modules.NameDenotes sq6PtrEqProgram (.mk "" []) [] "A::f"
          (.mk "A" []) (Modules.rename (Modules.Ref.mk "A" []).symbol "f") :=
        .qualified (ref := .mk "A" []) (member := "f")
          (by simpa [hsym] using sq6_splitPath_Af)
          (.definitions (decl := {
            name := "A"
            body := .definitions {
              program := {
                functions := [{
                  name := "f"
                  params := []
                  result := .ptr .field
                  body := sq6PtrEqGenericFn.body
                }]
              }
            }
          }) (definitions := {
            program := {
              functions := [{
                name := "f"
                params := []
                result := .ptr .field
                body := sq6PtrEqGenericFn.body
              }]
            }
          }) rfl rfl .nil rfl)
      rwa [hren] at hq
    closed := hclosed
  }

/-- Module-level anti-vacuity corollary exercising `ModulesArtifact.physical_run_complete_exact`
directly on `sq6PtrEqProgram` given the two kernel-opaque upstream facts
(`Generic.prepare` calls `private def finishExpr` in `Aiur.Generic.Elaborate`, and
`Modules.Ref`'s derived `BEq` is `opaque` in `Aiur.Modules.AST`; the executable `#guard`
check below verifies the full `Modules.prepare` + `compileOptimized` + `Physical.prepare` +
`prepared.run` pipeline directly). -/
theorem sq6_ptrEq_modules_physical_complete_nonvacuous
    (hprep : Generic.prepare sq6PtrEqAssembly.program = .ok sq6PtrEqSource)
    (hclosed : sq6PtrEqAssembly.instances.contains (.mk "A" []) = true) :
    let prepared : Modules.Prepared sq6PtrEqProgram :=
      ⟨⟨sq6PtrEqAssembly, sq6PtrEqSource, hprep⟩, [sq6PtrEqSelection hclosed]⟩
    let compiled : ModulesArtifact prepared :=
      ⟨sq6PtrEqSpecialized, sq6PtrEqGenericArtifact⟩
    let physical : Physical.Prepared compiled.circuit.artifact := sq6PtrEqPhysical
    compiled.specialized.program.ptrEqFree = false ∧
    Physical.prepare compiled.circuit.artifact = .ok physical ∧
    prepared.run "A::f" [] 6 = .ok (.ptr .field 0, [.field 42]) ∧
    ∃ (encode : Nat → WitnessF)
      (wires : List (WireValue WitnessF))
      (output : WireValue WitnessF)
      (rows : List (Circuit.WeightedRow WitnessF)),
      let wrom := WidthROM.ofHeapEncode [(.field 42 : SourceValue WitnessF)]
        encode compiled.specialized.program.enums
      let decodedRom :=
        ((ROM.ofHeap [(.field 42 : SourceValue WitnessF)] encode).encode
          compiled.specialized.program.enums).decode compiled.specialized.program.enums
      DecodesValues compiled.circuit.system.enums wires [] ∧
      output.decode compiled.circuit.system.enums = some (.ptr .field (encode 0)) ∧
      wrom.Valid ∧
      Circuit.Erasure.Signed compiled.circuit.system ⟨"A::f", wires, output⟩ ∧
      physical.checkMemo wrom ⟨"A::f", wires, output⟩ rows = .ok () ∧
      HeapCells decodedRom encode [.field 42] ∧
      Represents decodedRom [.field 42] (.ptr .field 0) (.ptr .field (encode 0)) := by
  intro prepared compiled physical
  have hRun : prepared.run "A::f" [] 6 = .ok (.ptr .field 0, [.field 42]) := by
    simp only [prepared, Modules.Prepared.run, Modules.Prepared.find?, List.find?,
      sq6PtrEqSelection]
    exact sq6_ptrEq_source_run_ok
  have hCap : ([(.field 42 : SourceValue WitnessF)]).length ≤ Fintype.card WitnessF := by
    simp [WitnessF, Library.U32.Goldilocks.F, Library.U32.Goldilocks.modulus]
  obtain ⟨entry, hFind, encode, wires, output, rows,
    hArgs, hOut, hValid, hSigned, hCheck, hCells, hRep⟩ :=
    compiled.physical_run_complete_exact physical hRun hCap
  have hEntryEq : entry = sq6PtrEqSelection hclosed := by
    simp only [prepared, Modules.Prepared.find?, List.find?, sq6PtrEqSelection,
      beq_self_eq_true, Option.some.injEq] at hFind
    exact hFind.symm
  subst hEntryEq
  simp only [Value.mapAddress] at hOut hRep
  exact ⟨sq6_ptrEq_ptrEqFree_false, sq6_ptrEq_physical_prepare_ok, hRun,
    encode, wires, output, rows, hArgs, hOut, hValid, hSigned, hCheck, hCells, hRep⟩

-- Executable compile-time smoke checks confirming the end-to-end runtime pipeline
-- (Modules.prepare + compileOptimized + Physical.prepare + ptrEqFree=false + prepared.run)
-- succeeds with both default deduplicating config `{}` and `sq6WitnessConfig`.
#guard (match Modules.prepare sq6PtrEqProgram ["A::f"] with
  | .error _ => false
  | .ok prepared =>
    match prepared.compileOptimized {} with
    | .error _ => false
    | .ok compiled =>
      match Physical.prepare compiled.circuit.artifact with
      | .error _ => false
      | .ok _ =>
        !compiled.specialized.program.ptrEqFree &&
        match prepared.run "A::f" [] 20 with
        | .ok res => decide (res = (.ptr .field 0, [.field 42]))
        | .error _ => false)

end NonVacuityWitness

end Aiur.Optimized

/-! ## 5. Axiom Pins -/

section AxiomAudit

/-- info: 'Aiur.Generic.Specialized.checker_run_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Generic.Specialized.checker_run_complete_exact

/-- info: 'Aiur.Generic.Compiled.checker_heap_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Generic.Compiled.checker_heap_complete_exact

/-- info: 'Aiur.Modules.Compiled.run_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Modules.Compiled.run_complete_exact

/-- info: 'Aiur.Optimized.GenericArtifact.physical_checkMemo_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.GenericArtifact.physical_checkMemo_complete_exact

/-- info: 'Aiur.Optimized.GenericArtifact.grouped_heap_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.GenericArtifact.grouped_heap_complete_exact

/-- info: 'Aiur.Optimized.ModulesArtifact.physical_run_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.ModulesArtifact.physical_run_complete_exact

/-- info: 'Aiur.Optimized.ModulesArtifact.grouped_heap_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.ModulesArtifact.grouped_heap_complete_exact

/-- info: 'Aiur.Optimized.DegreeBudget.compileQuotientAware_physical_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.DegreeBudget.compileQuotientAware_physical_complete_exact

/-- info: 'Aiur.Optimized.sq6_ptrEq_physical_complete_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.sq6_ptrEq_physical_complete_nonvacuous

/-- info: 'Aiur.Optimized.sq6_ptrEq_modules_physical_complete_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Optimized.sq6_ptrEq_modules_physical_complete_nonvacuous

end AxiomAudit
