import IxCC.Cfg.Rc.Proof.Native.Public
import IxCC.Lir.Proof.Split
import IxCC.Cfg.Rc.Proof.Inline
import IxCC.Src.Proof.NatMap

/-! Actual raw runtime procedures must be related through inline RC expansion
and the native compiler's whole-program critical-edge split. The public release
wrapper sits past `sourceCount` and has no edges; its append therefore commutes
with both `inlineProgram` and `splitCriticalEdges`. -/
set_option autoImplicit false
namespace IxCC.Cfg.Rc.Public.Spec
open Native.Spec

def labels (p : Lir.Program) (g : Nat) : Lir.Label → Lir.Label → Prop :=
  match p.funcs[g]? with
  | some F => Lir.splitRel F
  | none => Eq

theorem program_split (p : Lir.Program) :
    Lir.ProgSim p p.splitCriticalEdges (labels p) where
  main := rfl
  funcs := by
    intro g F hf
    refine ⟨F.splitCriticalEdges, ?_, ?_⟩
    · simp [Lir.Program.splitCriticalEdges_eq, hf]
    · simpa [labels, hf] using Lir.split_sim F

theorem drop_split (callee : Nat) :
    (dropWrapper callee).splitCriticalEdges = dropWrapper callee := by
  rfl

def rawPublicProgram (l : Native.Layout) (funcs : List Lir.Func) (main : Nat) : Lir.Program :=
  let p := rawProgram l funcs main
  { p with funcs := p.funcs.push (dropWrapper l.decProc) }

end IxCC.Cfg.Rc.Public.Spec
