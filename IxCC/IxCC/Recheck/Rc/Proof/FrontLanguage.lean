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
import IxCC.Cfg.Rc.Proof.Deep.AbstractSim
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
