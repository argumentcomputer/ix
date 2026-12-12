import IxCC.Recheck.Rc.Replay
import IxCC.Cfg.Rc.Proof.PublicApi
import IxCC.Recheck.Proof.Parts

set_option autoImplicit false
namespace IxCC.Recheck.RcReplay

/-- The provenance selected by the actual RC replay, retaining its Phase 3
policy when the user has not supplied an explicit note. -/
def finalConfig (cfg : Config) (f : Front) : Config :=
  { cfg with provenance := some (cfg.provenance.getD
    (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 1)) }

end IxCC.Recheck.RcReplay
