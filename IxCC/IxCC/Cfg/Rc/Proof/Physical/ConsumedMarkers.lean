import IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedOperands
import IxCC.Cfg.Rc.Proof.Native.Pipeline
import IxCC.Cfg.Rc.Proof.Native.Split
import IxCC.Cfg.Rc.Proof.Physical.Bridge.FailureTransport
import IxCC.Cfg.Rc.Proof.Physical.NativeMarkers
import IxCC.Cfg.Rc.Proof.Physical.Placement
import IxCC.Cfg.Rc.Proof.State
import IxCC.Own.Plain.Proof.Bindings
import IxCC.Own.Plain.Proof.StackScope
import IxCC.Rt.Rc.Gen.Proof.IncrementCaller

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native
open Spec IxCC.Cfg.Rc.Proof.Physical.Bridge

/-- A runtime entry already present in the raw program survives the public
release-function append. -/
theorem raw_public_runtime {layout : Layout} {funcs : List Lir.Func} {main index : Nat}
    {function : Lir.Func}
    (lookup : (rawProgram layout funcs main).funcs[index]? = some function) :
    (Public.Spec.rawPublicProgram layout funcs main).funcs[index]? = some function := by
  have bound := (Array.getElem?_eq_some_iff.mp lookup).1
  simp only [Public.Spec.rawPublicProgram, Array.getElem?_push]
  rw [ite_eq_right (Nat.ne_of_lt bound)]
  exact lookup

/-- Convert a proved terminal resource execution to the finite failure form
used by cursor composition. The resource kind is retained in the witness. -/
theorem reaches_resource_fails {lp : Lir.Program} {state : Lir.State} {clock : Nat}
    {resource : Sem.Resource}
    (failed : Sem.Reaches (Lir.semStep lp) state clock (.resource resource)) :
    Sem.Fails (Lir.semStep lp) state := by
  obtain ⟨cost, terminal, trace, _, final⟩ :=
    (Sem.Reaches.iff_final (by simp : (Sem.Result.resource resource :
      Sem.Result (List Lir.Word × X86.Memory)) ≠ .timeout)).mp failed
  refine ⟨cost, terminal, resource, trace, ?_⟩
  generalize outcome : Lir.semStep lp terminal = result at final
  cases final
  rfl

end IxCC.Cfg.Rc.Native
