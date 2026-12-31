import Ix.Cert.IxVMBridge.RootCheckCommon
import Ix.Cert.MultiStark.IxVMKey

set_option autoImplicit false

/-! # The runnable root-message checks of `verify_claim`

The root message of `verify_claim(d)` and the checks `rootChecksB` on a certified compilation of
`IxVM_A.source`, evaluated at the zero digest. This module holds definitions only, so a runner can
evaluate the checks on the real compilation; `Ix.Cert.IxVMBridge.RootFacts` proves that they give
the root-message facts for every digest (`rootChecksB_spec`, `rootFacts_of_checks`).
-/

namespace Ix.Cert.IxVMBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.Tiling.Grouped (allChips)

/-- The argument of `verify_claim(d)`: the tuple of the sixteen words of `d`. -/
def digestWire (d : (Fin 16 → IxVM_A.F)) : WireValue IxVM_A.F := ⟨fieldTupleTy 16, List.ofFn d⟩

/-- The source message of `verify_claim(d)`. -/
def entryMessage (d : (Fin 16 → IxVM_A.F)) : Message IxVM_A.F := ⟨IxVM_A.entry, [digestWire d], unitWireFp⟩

/-- The root message of `verify_claim(d)`: its message in the compiled system. -/
def rootMessage {id : String → Except String Nat} (cert : IxVM_A.CompiledCert id) (d : (Fin 16 → IxVM_A.F)) :
    Message IxVM_A.F :=
  Erasure.message cert.compiled.system (entryMessage d)

/-- **The checks of the root message, as one runnable test.** -/
def rootChecksB {id : String → Except String Nat} (cert : IxVM_A.CompiledCert id)
    (callableId : String → Nat) (idx : ℕ) : Bool :=
  !cert.cfg.recursive IxVM_A.entry &&
    !cert.cfg.names.contains IxVM_A.entry &&
    (match cert.compiled.system.findChip? IxVM_A.entry with
      | some target =>
        decide (Erasure.messageShape (entryMessage zeroDigest) = Erasure.signature target)
      | none => true) &&
    shapedCheckFast (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan) callableId
      (rootMessage cert zeroDigest) (2 ^ 63) &&
    (match (Depth.system cert.cfg cert.prepared.system).checkContext
        (Erasure.rawROM ⟨[]⟩) (rootMessage cert zeroDigest) with
      | .ok () => true
      | .error _ => false) &&
    callableId IxVM_A.entry == idx

end Ix.Cert.IxVMBridge
