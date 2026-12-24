import IxCC.Cfg.Rc.Proof.Physical.Bridge.CtorInvariant
import IxCC.Rt.Proof.Ops
import IxCC.Cfg.Rc.Proof.Markers
import IxCC.Cfg.Rc.Proof.Native.Pipeline
import IxCC.Cfg.Rc.Proof.Physical.Placement
import IxCC.Rt.Rc.Gen.Proof.AllocatorReady

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Proof.Physical.Bridge

variable {nc : Bool}
open IxCC IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc IxCC.Cfg.Rc.Native
open IxCC.Rt.Proof

theorem valueCtorOk_of_valRel {tables : Rt.Lower.Tables} {words : List Lir.Word}
    {value : Own.RVal} {word : Lir.Word} (related : ValRel tables words value word) :
    ValueCtorOk tables value := by
  cases value <;> simp only [ValueCtorOk]
  exact related.2

/-- Primitive booleans use the already checked lowering table. The result's
table compatibility comes from actual source evaluation, not a fresh premise. -/
theorem bool_ctor_compatible {P : Cfg.Program} {t e : Lir.Word}
    (lowering : (Rt.Lower.tables P).bools = some (t, e)) {b : Bool} {value : Own.RVal}
    (effect : (match (if b then P.known.boolTrue else P.known.boolFalse) with
      | some c => Sem.Result.ofOption (Own.ctor0Of (ownTables (Rt.Lower.tables P)) c)
      | none => .stuck) = .ok value) : ValueCtorOk (Rt.Lower.tables P) value :=
  valueCtorOk_of_valRel (bool_rel (P := []) (tables_boolsOk P) lowering effect)

end IxCC.Cfg.Rc.Proof.Physical.Bridge
