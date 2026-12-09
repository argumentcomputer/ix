import IxCC.Cfg.Rc.Proof.Native.HeapInit
import IxCC.Cfg.Rc.Proof.Native.Split

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Public.Spec
open Native.Spec IxCC.Rt.Rc.Procs

theorem cxInit_split : Rt.Procs.cxInit.splitCriticalEdges = Rt.Procs.cxInit := by rfl

end IxCC.Cfg.Rc.Public.Spec
