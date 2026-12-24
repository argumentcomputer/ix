import IxCC.Recheck.Rc.Types
import IxCC.Recheck.Rc.View
import IxCC.Recheck.Rc.Replay
import IxCC.Rt.Proof.Lang
import IxCC.Rt.Rc.Proof.Readback.View
import IxCC.Sem.View
import IxCC.Fir.Proof.Retained
import IxCC.Cfg.Rc.Proof.Retained
import IxCC.Cfg.Rc.Proof.Language
import IxCC.Cfg.Rc.Proof.Native.ReturnedObservation
import IxCC.Cfg.Rc.Proof.Simulation
import IxCC.Cfg.Rc.Proof.Ordered
import IxCC.Cfg.Rc.Proof.Fuel
import IxCC.Cfg.Rc.Proof.Owned.Admission
import IxCC.Cfg.Rc.Proof.Physical.Admission
import IxCC.Cfg.Rc.Proof.Physical.CheckedPrefix
import IxCC.Cfg.Rc.Proof.Physical.BindLayout
import IxCC.Cfg.Rc.Proof.Physical.CallResume
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarAdmission
import IxCC.Cfg.Rc.Proof.Physical.PublicInit
import IxCC.Rt.Proof.Roots
import IxCC.Recheck.Proof.Middle
import IxCC.Own.Plain.Proof.Certificate
import IxCC.Own.Plain.Proof.Sink
import IxCC.Own.Plain.Proof.FirOpt

set_option autoImplicit false
namespace IxCC.Recheck.RcReplay

def Front.source (f : Front) : Sem.Viewed Lam.Erase.Proof.CheckedProgram :=
  ⟨⟨f.src, f.checked⟩, f.view⟩

def Front.loaded (f : Front) (model : Rt.Model) : Rt.Loaded :=
  Rt.Loaded.ofLowered f.cfg.base f.lowered f.tys model

end IxCC.Recheck.RcReplay
