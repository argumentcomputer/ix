import Ix.Cert.ProgramBridge.Cert
import Aiur.Optimized.Observed
import Aiur.Generic.Observe

set_option autoImplicit false

/-! # Source- and circuit-level soundness of one entry of a Goldilocks Aiur program

For a checked source `source`, an entry `entry` and an encoding `argsOf : Pub → List SourceValue`
of the entry's public input:

* `SourceSoundOf source entry argsOf P`: every observed derivation of `entry (argsOf p)` from the
  empty heap gives `P calls p`.
* `CircuitSoundOf source entry argsOf P`: the circuit statement. For every compilation of the
  source specialized for `[entry]`, every certified depth configuration with gap words of at most
  24 bits, every grouping plan with well-formed activation, every valid ROM of at most `2 ^ 39`
  entries and every set of at most `2 ^ 39` rows the grouped memo checker accepts for a root
  that erases to a signed message of `entry` whose arguments decode to `argsOf p`, some observed
  derivation of `entry (argsOf p)` exists whose calls the trace's memory carries, and it gives
  `P calls p`.

`IxVM.Refinement.CircuitSound` is `CircuitSoundOf IxVM_A.source IxVM_A.entry (fun d => [digestValue
d])` (`circuitSound_iff`). `circuitSoundOf_of_sourceSoundOf` proves the circuit statement from the
source statement through the observed headline
`Physical.Prepared.depth_grouped_activated_native_heap_sound_goldilocks_observed`;
`circuitSoundOf_true` is its instance at the trivial `P`, which holds for every program.
-/

namespace Ix.Cert.ProgramBridge

open Aiur
open Aiur.Generic.SourceSemantics (Call ObsFn CallsInROM)
open Ix.Cert.MultiStark (Fp)

/-- **Source-level soundness of `entry` for `P`.** -/
def SourceSoundOf (source : Aiur.Generic.Source Fp) (entry : String) {Pub : Type}
    (argsOf : Pub → List (SourceValue Fp)) (P : List (Call Fp) → Pub → Prop) : Prop :=
  ∀ (p : Pub) (value : SourceValue Fp) (heap : Heap Fp) (calls : List (Call Fp)),
    ObsFn source.world entry (argsOf p) [] value heap calls → P calls p

/-- **Circuit-level soundness of `entry` for `P`** (see the module docstring). -/
def CircuitSoundOf (source : Aiur.Generic.Source Fp) (entry : String) {Pub : Type}
    (argsOf : Pub → List (SourceValue Fp)) (P : List (Call Fp) → Pub → Prop) : Prop :=
  ∀ {id : String → Except String Nat}
    {specialized : Aiur.Generic.Specialized source [entry]}
    (compiled : Aiur.Optimized.GenericArtifact specialized)
    (physical : Aiur.Optimized.Physical.Prepared compiled.artifact)
    {cfg : Aiur.Optimized.Depth.Config},
    Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg → cfg.bits ≤ 24 →
    ∀ (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id),
    plan.WellFormedActivation →
    ∀ {rom : Aiur.WidthROM Fp}, rom.Valid → rom.entries.length ≤ 2 ^ 39 →
    ∀ (p : Pub) {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
      {result : Aiur.Value Fp},
      Aiur.Circuit.Erasure.Signed compiled.system
          { channel := entry, args := wires, result := output } →
    ∀ {root : Aiur.Circuit.Message Fp},
      Aiur.Optimized.Depth.erase cfg root =
          Aiur.Circuit.Erasure.message compiled.system
            { channel := entry, args := wires, result := output } →
      root.channel ∉ cfg.names →
    ∀ {rows : List (Aiur.Circuit.WeightedRow Fp)}, rows.length ≤ 2 ^ 39 →
      plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok () →
      Aiur.DecodesValues specialized.program.enums wires (Aiur.entryValues (argsOf p)) →
      Aiur.WireValue.decode specialized.program.enums output = some result →
      ∃ (value : SourceValue Fp) (heap : Heap Fp) (calls : List (Call Fp)),
        ObsFn source.world entry (argsOf p) [] value heap calls ∧
          CallsInROM (compiled.traceROM rom) calls ∧ P calls p

/-- **The circuit statement follows from the source statement**, through the observed
headline over the depth pass. -/
theorem circuitSoundOf_of_sourceSoundOf {source : Aiur.Generic.Source Fp} {entry : String}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {P : List (Call Fp) → Pub → Prop}
    (sound : SourceSoundOf source entry argsOf P) : CircuitSoundOf source entry argsOf P := by
  intro id specialized compiled physical cfg certified bits plan activated rom valid _ p wires
    output result signed root rooted outside rows bound checked arguments decoded
  obtain ⟨value, heap, calls, observed, -, carried⟩ :=
    physical.depth_grouped_activated_native_heap_sound_goldilocks_observed compiled certified bits
      plan activated (List.mem_singleton.mpr rfl) valid signed rooted outside bound checked
      arguments decoded
  exact ⟨value, heap, calls, observed, carried, sound p value heap calls observed⟩

/-- **The circuit statement for the trivial `P` holds for every program.** -/
theorem circuitSoundOf_true (source : Aiur.Generic.Source Fp) (entry : String) {Pub : Type}
    (argsOf : Pub → List (SourceValue Fp)) :
    CircuitSoundOf source entry argsOf (fun _ _ => True) :=
  circuitSoundOf_of_sourceSoundOf fun _ _ _ _ _ => trivial

end Ix.Cert.ProgramBridge
