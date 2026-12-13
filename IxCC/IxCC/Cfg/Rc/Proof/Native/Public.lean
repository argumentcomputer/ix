import IxCC.Cfg.Rc.Proof.Native.Pipeline

/-! Bind the public release entry to the actual accepted native program. This
module only exposes the existing executable assembly; it assumes no physical
simulation and does not alter admission or the release ABI. -/
set_option autoImplicit false
namespace IxCC.Cfg.Rc.Public.Spec
open Native.Spec

def assemble (original : Rt.Lowered) (l : Native.Layout) : Lowered :=
  { runtime := { original with program :=
      { original.program with funcs := original.program.funcs.push (dropWrapper l.decProc) } }
    drop := original.program.funcs.size }

theorem assemble_drop (original : Rt.Lowered) (l : Native.Layout) :
    (assemble original l).runtime.program.funcs[(assemble original l).drop]? =
      some (dropWrapper l.decProc) := by
  simp [assemble]

theorem assemble_existing (original : Rt.Lowered) (l : Native.Layout) {f : Nat}
    (hf : f < original.program.funcs.size) :
    (assemble original l).runtime.program.funcs[f]? = original.program.funcs[f]? := by
  simpa only [assemble, Array.getElem?_eq_getElem hf] using
    (Array.getElem?_push_lt (x := dropWrapper l.decProc) hf)

end IxCC.Cfg.Rc.Public.Spec
