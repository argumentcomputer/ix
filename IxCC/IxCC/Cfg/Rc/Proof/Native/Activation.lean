import IxCC.Cfg.Rc.Proof.JoinStep
import IxCC.Own.Plain.Proof.Owned.Joins
import IxCC.Own.Plain.Proof.Owned.Inversion
import IxCC.Cfg.Rc.Proof.Native.Pipeline
import IxCC.Cfg.Rc.Proof.Native.Split
import IxCC.Cfg.Rc.Proof.Physical.Bridge.CtorAdmission
import IxCC.Cfg.Rc.Proof.Physical.Bridge.RawSlots
import IxCC.Cfg.Rc.Proof.Physical.ConsumedMarkers
import IxCC.Cfg.Rc.Proof.Physical.FusedLexical

/-! The combined source/native activation invariant for the physical induction over the
**Own** code (heap stage 2). It holds the ownership checker's typing context
(`Own.Plain.OwnedState`: which variables are owned, borrowed or immediate, with their tokens as a
multiset of roots), the checker's verdict on the actual Own code, a cursor on that code, the
original RC Cfg position, the full native frame and the fused comparison receipt. The source
side runs the code's erasure (`eraseCode`), so an `inc` or `dec` is a source stutter. No field
assumes simulation, target execution, or a final result. -/
set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native.Spec

variable {nc : Bool}
open IxCC.Rt.Rc
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Rt.Rc.Procs
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-- Heap facts shared by the current activation and suspended callers. Fixed
extent comes from actual initialization; recycling does not change it. -/
structure HeapState (P : Program) (pairs : List (Nat × Cfg.Fun))
    (H : Own.Heap nc) (addresses : AddressMap) (mem : X86.Memory)
    (external : Nat → Nat) (roots : List Own.RVal)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) : Prop where
  ready : Gen.AllocatorReady maxClass H addresses mem (Own.Rc.holdRoots external roots)
    context base bump limit slots lists
  ordered : Own.Rc.HeapOk H
  compatible : HeapCtorOk (tablesOf P pairs) H
  extent : limit.toNat - base.toNat ≤ regionBytes

/-- Reference-count-equal root lists hold the same external owners. -/
theorem holdRoots_sameRefs {external : Nat → Nat} {a b : List Own.RVal}
    (h : Own.Plain.SameRefs a b) : Own.Rc.holdRoots external a = Own.Rc.holdRoots external b := by
  funext l
  simp only [Own.Rc.holdRoots, h l]

end IxCC.Cfg.Rc.Native.Spec
