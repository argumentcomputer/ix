import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarPrimitives
import IxCC.Own.Plain.Proof.RhsShape

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar
open IxCC IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower
open IxCC.Rt.Rc.Procs
open IxCC.Lir (Word)
open IxCC.Src (NatMap)

/-- The RHS cases whose native execution leaves physical memory unchanged.
A copy can carry a dynamic address; this predicate is about the operation. -/
def PureRhs : Own.Rhs → Prop
  | .fir (.arg _) | .fir (.prim ..) => True
  | .alloc c _ _ => c.fieldless = true
  | _ => False

theorem pure_effect {T : Tables} {rhs : Own.Rhs} (pureRhs : PureRhs rhs)
    {ρ : Own.Env} {H H' : Own.Heap} {value : Own.RVal} {n : Nat}
    (bounded : Own.Plain.EnvBounded n ρ)
    (effect : Own.evalRhs .rc (ownTables T) ρ H rhs = .ok (value, H')) :
    H' = H ∧ Own.Plain.Bounded n value := by
  match rhs, pureRhs with
  | .fir (.arg a), _ =>
    obtain ⟨same, evaluated⟩ := evalRhs_arg (T := ownTables T) effect
    exact ⟨same, bounded.arg evaluated⟩
  | .fir (.prim op args), _ =>
    obtain ⟨same, values, _, result⟩ := evalRhs_prim effect
    exact ⟨same, Own.Plain.prim_bounded _ n result⟩
  | .alloc c args kind, fieldless =>
    change c.fieldless = true at fieldless
    have oldEffect : Own.evalRhs .immortal (ownTables T) ρ H (.alloc c args kind) =
        .ok (value, H') := by simpa only [Own.evalRhs, fieldless, ↓reduceIte] using effect
    obtain ⟨values, _, _, ⟨_, rfl, rfl⟩ | ⟨notFieldless, _⟩⟩ := evalRhs_alloc oldEffect
    · exact ⟨rfl, trivial⟩
    · simp [fieldless] at notFieldless

  | .fir (.call ..), impossible | .fir (.ctor ..), impossible | .fir (.proj ..), impossible
  | .proj .., impossible => exact False.elim impossible

/-- No register of the function is raw: no primitive binding takes the raw path. -/
theorem rawPrim_of_noRaw {T : Tables} {f : Fir.FunId} (noRaw : ∀ y, T.rawVar f y = false)
    (x : Nat) (op : Lam.Prim) (as : List Fir.Arg) : rawPrim T f x op as = false := by
  unfold rawPrim
  split
  · simp only [noRaw, Bool.false_or, List.any_eq_false]
    intro a _
    split <;> simp
  · rfl

end IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar
