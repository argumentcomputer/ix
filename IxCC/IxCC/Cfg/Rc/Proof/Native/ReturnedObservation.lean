import IxCC.Cfg.Rc.Proof.Native.Outcome
import IxCC.Rt.Rc.Proof.Readback.View

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt.Rc.Procs

variable {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
  {origin : Own.Heap} {originAddresses : AddressMap} {external : Nat → Nat}
  {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}

/-- Result typing and constructor provenance come from the retained source
value relation and the actual accepted tree view. Heap layout, acyclicity,
fuel sufficiency and represented result are supplied by the returned state. -/
theorem Returned.observe
    (returned : Returned P pairs lp origin originAddresses external context base limit regionBytes logical)
    {A : Anf.Program} {signature : Rt.Sig} {type : Rt.FoTy} {anfValue : Anf.Val}
    {source target : Sem.Obs} (related : Fir.Proof.VR A anfValue logical)
    (observed : Fir.obsV logical = some source)
    (viewed : Readback.treeView A.ctors signature type source = some target) :
    Rt.readback signature (regionBytes / 8) returned.memory type returned.word = some target :=
  Readback.viewed_readback_region related observed viewed
    returned.state.ready.idle.live (fun l r m b h => (returned.state.compatible l r m b h).1.scanned)
    returned.state.ready.idle.partition
    returned.state.ordered returned.state.extent returned.den returned.represented

end IxCC.Cfg.Rc.Native.Spec
