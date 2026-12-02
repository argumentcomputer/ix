import Ix.Cert.MultiStark.IxVMKey

set_option autoImplicit false

/-! # The runnable root-message checks of `verify_claim`

The root message of `verify_claim(d)` and the checks `rootChecksB` on a certified compilation of
`IxVM.source`, evaluated at the zero digest. This module holds definitions only, so a runner can
evaluate the checks on the real compilation; `Ix.Cert.IxVMBridge.RootFacts` proves that they give
the root-message facts for every digest (`rootChecksB_spec`, `rootFacts_of_checks`).
-/

namespace Ix.Cert.IxVMBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.Tiling.Bridge (Shaped)
open Aiur.Tiling.Grouped (allChips)

/-- The type of a tuple of `n` fields. -/
abbrev fieldTupleTy (n : ℕ) : Ty := .tuple (List.replicate n .field)

/-- The argument of `verify_claim(d)`: the tuple of the eight words of `d`. -/
def digestWire (d : (Fin 8 → IxVM.F)) : WireValue IxVM.F := ⟨fieldTupleTy 8, List.ofFn d⟩

/-- The output of `verify_claim`: the unit tuple. -/
def unitWireFp : WireValue IxVM.F := ⟨fieldTupleTy 0, []⟩

/-- The source message of `verify_claim(d)`. -/
def entryMessage (d : (Fin 8 → IxVM.F)) : Message IxVM.F := ⟨IxVM.entry, [digestWire d], unitWireFp⟩

/-- The root message of `verify_claim(d)`: its message in the compiled system. -/
def rootMessage {id : String → Except String Nat} (cert : IxVM.CompiledCert id) (d : (Fin 8 → IxVM.F)) :
    Message IxVM.F :=
  Erasure.message cert.compiled.system (entryMessage d)

/-- The zero digest. -/
def zeroDigest : Fin 8 → IxVM.F := fun _ => 0

/-- **The checks of the root message, as one runnable test.** -/
def rootChecksB {id : String → Except String Nat} (cert : IxVM.CompiledCert id)
    (callableId : String → Nat) (idx : ℕ) : Bool :=
  !cert.cfg.recursive IxVM.entry &&
    !cert.cfg.names.contains IxVM.entry &&
    (match cert.compiled.system.findChip? IxVM.entry with
      | some target =>
        decide (Erasure.messageShape (entryMessage zeroDigest) = Erasure.signature target)
      | none => true) &&
    Shaped.check (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan) callableId
      (rootMessage cert zeroDigest) (2 ^ 63) &&
    (match (Depth.system cert.cfg cert.prepared.system).checkContext
        (Erasure.rawROM ⟨[]⟩) (rootMessage cert zeroDigest) with
      | .ok () => true
      | .error _ => false) &&
    callableId IxVM.entry == idx

end Ix.Cert.IxVMBridge
