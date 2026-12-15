import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarInstr
import IxCC.Cfg.Rc.Proof.Physical.Admission
import IxCC.Cfg.Rc.Proof.CallStep

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar
open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native.Spec

theorem pure_unreserved (limit x : Nat) {rhs : Own.Rhs} (pureRhs : PureRhs rhs) :
    reserved limit (.bind x rhs) = false := by
  match rhs, pureRhs with
  | .fir (.arg _), _ | .fir (.prim ..), _ | .alloc .., _ => rfl
  | .fir (.call ..), impossible | .fir (.ctor ..), impossible | .fir (.proj ..), impossible
  | .proj .., impossible => exact False.elim impossible

theorem pure_nonReuse (limit x : Nat) {rhs : Own.Rhs} (pureRhs : PureRhs rhs) :
    isReuseOp limit (.bind x rhs) = false := by
  match rhs, pureRhs with
  | .fir (.arg _), _ | .fir (.prim ..), _ | .alloc .., _ => rfl
  | .fir (.call ..), impossible | .fir (.ctor ..), impossible | .fir (.proj ..), impossible
  | .proj .., impossible => exact False.elim impossible

theorem pure_nonEnsureUniq (limit x : Nat) {rhs : Own.Rhs} (pureRhs : PureRhs rhs) :
    isEnsureUniqOp limit (.bind x rhs) = false := by
  match rhs, pureRhs with
  | .fir (.arg _), _ | .fir (.prim ..), _ | .alloc .., _ => rfl
  | .fir (.call ..), impossible | .fir (.ctor ..), impossible | .fir (.proj ..), impossible
  | .proj .., impossible => exact False.elim impossible

/-! Today's statements: the `N` siblings with today's gate (`checkScopedProgramN false`). -/

end IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar
