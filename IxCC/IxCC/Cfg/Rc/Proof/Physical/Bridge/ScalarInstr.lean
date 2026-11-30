import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarPrimitives
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarPure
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
  cases op with
  | word w _ => cases w <;> simp [rawPrim, noRaw, hasRawVar_false noRaw]
  | natBeq | natBle | natBlt => exact hasRawVar_false noRaw as
  | _ => rfl

/-- **A pure binding off the raw path simulates it** (its lowering is the tagged one, and every
other register below the supply keeps its word). -/
theorem instr_sim {T : Tables} (hT : BoolsOk T) {f : Fir.FunId}
    {lp : Lir.Program} {ctx : Word}
    {D : Nat → Prop} {sup : Nat} {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hpow : lp.funcs[T.natPow]? = some Procs.natPow) (hgcd : lp.funcs[T.natGcd]? = some Procs.natGcd)
    {st st' : St} {x : Nat} {r : Own.Rhs} (pureRhs : PureRhs r)
    (taggedX : T.rawVar f x = false) (notRawPrim : ∀ op as, r = .fir (.prim op as) → rawPrim T f x op as = false)
    (hrun : (instr f T (.bind x r)).run st = .ok (true, st')) (hC : Ext C st') (hl : Labels st) (ho : Open st)
    (hsup : sup ≤ st.fresh) (hx : x < sup) (hlive : ∀ y ∈ Cfg.Check.rhsVars r, ¬ D y) :
    RhsSim T lp ctx D sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length x r := by
  match r, pureRhs, notRawPrim, hrun, hlive with
  | .fir (.arg a), _, _, hrun, hlive =>
    rcases withOperandsAt_run hrun with ⟨las, hops, _, hk⟩ | ⟨_, impossible, _⟩
    · rw [show operandsAt f [T.rawVar f x] [a] = operands f [a] from
        operandsAt_tagged (by simp [taggedX])] at hops
      obtain ⟨la, rfl, hop⟩ := operands_one hops
      simp only [assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hk
      subst hk
      exact arg_sim hF hH hC ho hx hop (liveArgs_of hlive a (by simp))
    · cases impossible
  | .fir (.prim op args), _, notRawPrim, hrun, hlive =>
    rw [instr_prim_tagged (notRawPrim op args rfl)] at hrun
    rcases withOperands_run hrun with ⟨las, hops, _, hk⟩ | ⟨_, impossible, _⟩
    · exact primitive_sim hT hF hH hpow hgcd hk hC hl ho hsup hx hops (liveArgs_of hlive)
    · cases impossible
  | .alloc c args kind, fieldless, _, hrun, hlive =>
    rcases withOperands_run hrun with ⟨las, hops, _, hk⟩ | ⟨_, impossible, _⟩
    · exact fieldless_alloc_sim hF hH fieldless hk hC hl ho hsup hx hops (liveArgs_of hlive)
    · cases impossible

  | .fir (.call ..), impossible, _, _, _ | .fir (.ctor ..), impossible, _, _, _
  | .fir (.proj ..), impossible, _, _, _ | .proj .., impossible, _, _, _ => exact False.elim impossible



end IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar
