import IxCC.Rt.Rc.Gen.Proof.ReleaseInvariant
import IxCC.Rt.Rc.Proof.AllocBump

namespace IxCC.Rt.Rc.Gen

variable {nc : Bool}
open IxCC.Rt.Rc.Procs
open Lir
open IxCC.Rt.Proof

/-- Physical allocator control words and arena permissions augment the idle
ownership invariant. These are actual memory facts, not promises that the
allocator succeeds. The same external field tokens remain owned throughout
reservation; publication consumes them in the next interface. -/
structure AllocatorReady (cmax : Nat) (heap : Own.Heap nc) (addresses : AddressMap) (mem : X86.Memory)
    (external : Nat → Nat) (context base bump limit : Word) (slots : List Slot)
    (lists : Nat → List Word) : Prop where
  idle : ReleaseInvariant cmax heap addresses mem external none [] context base bump limit slots lists
  context_lower : 40 ≤ context.toNat
  context_before : context.toNat+8*(maxClass+1) ≤ base.toNat
  bump_aligned : bump.toNat % 8 = 0
  bump_word : WordAt mem (bumpAddress context) bump
  limit_word : WordAt mem (limitAddress context) limit
  bump_writable : ∀ j < 8, mem.writable (bumpAddress context+UInt64.ofNat j) = true
  arena_access : ∀ address : Word, base.toNat ≤ address.toNat → address.toNat < limit.toNat →
    mem.readable address = true ∧ mem.writable address = true

end IxCC.Rt.Rc.Gen
