import Ix.Cert.ProgramBridge.Cert
import Ix.Cert.IxVMBridge.RootCheckCommon

set_option autoImplicit false

/-! # The runnable root-message checks of an entry with field-tuple arguments and unit result

An entry whose parameters are tuples of fields of widths `widths` (for `[Field; 8]` parameters,
`widths = [8, …]`) and whose result is `()` has as public input a list of word lists of those
lengths (`TuplePub widths`). For such an input `p`:

* `tupleArgs p` are the source arguments, one tuple of fields per parameter;
* `tupleWires p` are the wire arguments, one field tuple per parameter;
* `tupleWords p` are the words of the arguments, in order: the claim words after the channel
  and the entry index (the result `()` has no words).

`rootChecksOfB cert widths callableId idx` checks the root message of the entry on the zero
input `zeroPub widths`, as `Ix.Cert.IxVMBridge.rootChecksB` does for `verify_claim`.
`Ix.Cert.ProgramBridge.RootFacts` proves that it gives the root-message facts on every input.
This module holds definitions only, so a runner can evaluate the checks compiled.
-/

namespace Ix.Cert.ProgramBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.Tiling.Grouped (allChips)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.IxVMBridge (fieldTupleTy unitWireFp shapedCheckFast)

/-- The public inputs of an entry with field-tuple parameters of widths `widths`. -/
abbrev TuplePub (widths : List ℕ) : Type := {ws : List (List Fp) // ws.map List.length = widths}

/-- The source arguments on `p`: one tuple of fields per parameter. -/
def tupleArgs {widths : List ℕ} (p : TuplePub widths) : List (SourceValue Fp) :=
  p.1.map fun ws => .tuple (ws.map .field)

/-- The wire arguments on `p`: one field tuple per parameter. -/
def tupleWires {widths : List ℕ} (p : TuplePub widths) : List (WireValue Fp) :=
  p.1.map fun ws => ⟨fieldTupleTy ws.length, ws⟩

/-- The words of the arguments on `p`, parameter by parameter. -/
def tupleWords {widths : List ℕ} (p : TuplePub widths) : List Fp :=
  p.1.flatMap id

/-- The zero input. -/
def zeroPub (widths : List ℕ) : TuplePub widths :=
  ⟨widths.map fun n => List.replicate n 0, by simp [Function.comp_def]⟩

/-- The source message of `entry` on `p`, with the unit result. -/
def entryMessageOf (entry : String) {widths : List ℕ} (p : TuplePub widths) : Message Fp :=
  ⟨entry, tupleWires p, unitWireFp⟩

/-- The root message of `entry` on `p`: its message in the compiled system. -/
def rootMessageOf {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    {widths : List ℕ} (p : TuplePub widths) : Message Fp :=
  Erasure.message cert.compiled.system (entryMessageOf entry p)

/-- **The checks of the root message of `entry` at the zero input, as one runnable test**:
`entry` is not a recursive chip or a range name of the depth pass, the entry message has the
signature of its compiled chip, the shape and context checks accept the root, and the entry has
callable number `idx`. -/
def rootChecksOfB {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (widths : List ℕ) (callableId : String → Nat) (idx : ℕ) : Bool :=
  !cert.cfg.recursive entry &&
    !cert.cfg.names.contains entry &&
    (match cert.compiled.system.findChip? entry with
      | some target =>
        decide (Erasure.messageShape (entryMessageOf entry (zeroPub widths)) =
          Erasure.signature target)
      | none => true) &&
    shapedCheckFast (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan) callableId
      (rootMessageOf cert (zeroPub widths)) (2 ^ 63) &&
    (match (Depth.system cert.cfg cert.prepared.system).checkContext
        (Erasure.rawROM ⟨[]⟩) (rootMessageOf cert (zeroPub widths)) with
      | .ok () => true
      | .error _ => false) &&
    callableId entry == idx

/-- **Every function of `names` is retained** by the certificate's compilation: not inlined, and
a function of the inlined program (`GenericArtifact.Retained`). -/
def retainedOkB {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (names : List String)
    (cert : CompiledCertOf source entry id) : Bool :=
  names.all fun f =>
    !cert.specialized.inlineNames.contains f &&
      (cert.compiled.inlined.program.findFunction? f).isSome

end Ix.Cert.ProgramBridge
