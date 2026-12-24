import IxCC.Recheck.Rc.Bytes
import IxCC.Recheck.Rc.Linked
import IxCC.Recheck.Rc.Proof.Parts
import IxCC.Recheck.Rc.Proof.SourceSound
import IxCC.Recheck.Proof.Back
import IxCC.Rt.Proof.Roots
import IxCC.Cfg.Rc.Proof.Auto
import IxCC.Cfg.Rc.Proof.Physical.NumericInputs
import IxCC.Cfg.Rc.Proof.Native.Public
import IxCC.Cfg.Rc.Proof.Physical.PublicInit
import IxCC.Cfg.Rc.Proof.Inline
import IxCC.Cfg.Rc.Proof.Native.Pipeline
import IxCC.Cfg.Rc.Proof.Physical.Bridge.DynamicTag
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarRaw
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarSwitch
import IxCC.Cfg.Rc.Proof.Physical.CaseLayout
import IxCC.Cfg.Rc.Proof.Physical.NativeMarkers
import IxCC.Cfg.Rc.Proof.Physical.Placement
import IxCC.Cfg.Rc.Proof.Physical.PrefixHeap
import IxCC.Cfg.Rc.Proof.Physical.PublicEval
import IxCC.Cfg.Rc.Proof.Physical.ReservedHeader
import IxCC.Cfg.Rc.Proof.Physical.ReuseWrappers
import IxCC.Cfg.Rc.Proof.Physical.TailResult
import IxCC.Rt.Rc.Gen.Proof.IncrementCaller
import IxCC.Rt.Rc.Gen.Proof.ReserveBump
import IxCC.Rt.Rc.Gen.Proof.ReserveFree
import IxCC.Rt.Rc.Proof.NoNatCell

/-! Root entries of a plain-RC artifact: the loaded Lir program's and the linked object's. -/
set_option autoImplicit false
namespace IxCC.Recheck.RcReplay
open IxCC.Cfg.Rc.Native.Spec

/-- Root `r`'s entry of the loaded program. -/
def entryOf (a : Artifact) (r fn : Nat) : Rt.Entry := { fn, params := cfgParams a.front.cfg.base fn, ty := a.front.tys r }

/-- Root `r` of the linked object. -/
def rootOf (a : Artifact) (r fn : Nat) (sym : String) : X86.Linked.Root :=
  { symbol := sym, params := cfgParams a.front.cfg.base fn, ty := a.front.tys r }

/-- The stacked program's block count, which scales the clock. -/
abbrev Artifact.blocks (a : Artifact) : Nat := a.backend.stacked.program.blocks.size

end IxCC.Recheck.RcReplay
