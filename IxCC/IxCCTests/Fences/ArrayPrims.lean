import IxCC.Sem.ValModel
import IxCC.Anf.Proof.Defun.Narrow
import IxCC.Anf.Proof.Defun.ValModel
import IxCC.Anf.Proof.Convert.ValModel
import IxCC.Fir.Proof.Lowering
import IxCC.Anf.Props
import IxCC.Lam.Props
import IxCC.Fir.Proof.ArrFree
import IxCC.Own.Proof.Immortal
import IxCC.Own.Plain.Proof.Owned.PrimStep
import IxCC.Cfg.Proof.Sim
import IxCC.Fir.Proof.Shape
import IxCC.Own.Plain.Proof.Arrays
import IxCC.Own.Plain.Proof.Owned.Array
import IxCC.Own.Plain.Proof.Admission

/-! Required axiom fences for the array primitives on the certified pipeline
(`plans/ONE-PIPELINE.md`, lane `prims-core`): the operations' meaning over a value model
(`IxCC.Src.ArrOp`, `IxCC/Src/ArrayOp.lean`), their outcomes, and the one parametricity theorem
every pass uses (`IxCC/Sem/ValModel.lean`). Expected messages are preserved verbatim. -/

/-- info: 'IxCC.Sem.Forall2.replicate' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Sem.Forall2.replicate

/-- info: 'IxCC.Sem.Forall2.set' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Sem.Forall2.set

/-- info: 'IxCC.Sem.Forall2.dropLast' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Sem.Forall2.dropLast

/-- info: 'IxCC.Sem.Forall2.get_none' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Sem.Forall2.get_none

/-- info: 'IxCC.Sem.Forall2.extractList' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Sem.Forall2.extractList

/-- info: 'IxCC.Sem.Forall2.copySliceList' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Sem.Forall2.copySliceList

/-- info: 'IxCC.Sem.SimUpTo.of_refines' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Sem.SimUpTo.of_refines

/-- info: 'IxCC.Src.ArrOp.eval_arity' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.eval_arity

/-- info: 'IxCC.Src.ArrOp.eval_ne_timeout' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.eval_ne_timeout

/-- info: 'IxCC.Src.ArrOp.eval_ne_resource' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.eval_ne_resource

/-- info: 'IxCC.Src.ArrOp.eval_cases' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.eval_cases

/-- info: 'IxCC.Src.ArrOp.eval_trap' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.eval_trap

/-- info: 'IxCC.Src.ArrOp.eval_pure' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.eval_pure

/-- info: 'IxCC.Src.ArrOp.eval_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.eval_refines

/-- info: 'IxCC.Src.ArrOp.sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.sim

/-- info: 'IxCC.Src.ArrOp.parametric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.parametric

/-- info: 'IxCC.Src.ArrOp.neverResource' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.neverResource

/-! The two representation primitives of `Nat` (`ArrOp.toLimbs`, `ArrOp.ofLimbs`): parametric
(their elements are literals, which a value relation reads as equal literals), and in a lawful
model `ofLimbs` inverts `toLimbs` (`NatRep.LimbsBijection`). -/

/-- info: 'IxCC.Src.ArrOp.forall2_map_nat' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.forall2_map_nat

/-- info: 'IxCC.Src.ArrOp.limbVals_rel' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.limbVals_rel

/-- info: 'IxCC.Src.ArrOp.limbVals_map_nat' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.limbVals_map_nat

/-- info: 'IxCC.Src.ArrOp.eval_toLimbs' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.eval_toLimbs

/-- info: 'IxCC.Src.ArrOp.eval_ofLimbs_limbsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.eval_ofLimbs_limbsOf

/-! The array value encoding below erasure (decision D1: a constructor value under the reserved
key `Key.CtorKey.arr`): every Anf relation of the `Base` shape, closure conversion's relation and
Lam-to-Anf conversion's relation respect the value models (`Sem.ModelRel`), and the
closure-narrowing proof's array scrutinee case. -/

/-- info: 'IxCC.Anf.Rel.Pw.toForall2' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Anf.Rel.Pw.toForall2

/-- info: 'IxCC.Anf.Rel.Pw.ofForall2' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Anf.Rel.Pw.ofForall2

/-- info: 'IxCC.Anf.Rel.Base.modelRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Anf.Rel.Base.modelRel

/-- info: 'IxCC.Anf.Defun.Narrow.Proof.evalAlts_allClo_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Anf.Defun.Narrow.Proof.evalAlts_allClo_arr

/-- info: 'IxCC.Anf.Defun.Proof.DVs.toForall2' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Anf.Defun.Proof.DVs.toForall2

/-- info: 'IxCC.Anf.Defun.Proof.DVs.ofForall2' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Anf.Defun.Proof.DVs.ofForall2

/-- info: 'IxCC.Anf.Defun.Proof.dv_modelRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Anf.Defun.Proof.dv_modelRel

/-- info: 'IxCC.Anf.Convert.Proof.VRs.toForall2' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Anf.Convert.Proof.VRs.toForall2

/-- info: 'IxCC.Anf.Convert.Proof.VRs.ofForall2' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Anf.Convert.Proof.VRs.ofForall2

/-- info: 'IxCC.Anf.Convert.Proof.CloR.lam_clos' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Anf.Convert.Proof.CloR.lam_clos

/-- info: 'IxCC.Anf.Convert.Proof.vr_modelRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Anf.Convert.Proof.vr_modelRel

/-! The Anf → Fir lowering declines array primitives (`fir.arrays`); the immortal route that
lowering feeds is to be retired (design D9), so array primitives reach only the RC route. -/

/-- info: 'IxCC.Fir.Proof.exp_prim_arr' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.exp_prim_arr

/-! The Lam and Anf evaluators give the array primitives their meaning (`Src.ArrOp.eval` at the
level's value model) in `primResult`. -/

/-- info: 'IxCC.Lam.Prim.isArr_eq_true' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Lam.Prim.isArr_eq_true

/-- info: 'IxCC.Lam.Prim.mayTrap_of_not_arr' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Lam.Prim.mayTrap_of_not_arr

/-- info: 'IxCC.Lam.arrResult_of_not_arr' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Lam.arrResult_of_not_arr

/-- info: 'IxCC.Lam.primResult_arr' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Lam.primResult_arr

/-- info: 'IxCC.Anf.arrResult_of_not_arr' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Anf.arrResult_of_not_arr

/-- info: 'IxCC.Anf.primResult_arr' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Anf.primResult_arr

/-! Fir's evaluator gives the array primitives their meaning over `Fir.model` (an array is a
constructor value under `Fir.arrInfo n`); a lowered body binds none (`Code.arrFree`). -/

/-- info: 'IxCC.Fir.arrResult_of_not_arr' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Fir.arrResult_of_not_arr

/-- info: 'IxCC.Fir.primResult_arr' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Fir.primResult_arr

/-- info: 'IxCC.Fir.Rhs.isArrPrim_eq_true' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Fir.Rhs.isArrPrim_eq_true

/-- info: 'IxCC.Fir.Proof.projections_arrFree' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.projections_arrFree

/-- info: 'IxCC.Fir.Proof.exp_arrFree' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.exp_arrFree

/-- info: 'IxCC.Fir.Proof.exps_arrFree' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.exps_arrFree

/-- info: 'IxCC.Fir.Proof.opt_arrFree' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.opt_arrFree

/-! Own's code evaluator gives an array-primitive binding its meaning (`arrStep`: the operation
over pending values `pmodel`, then the result placed on the heap); the immortal lock-step
relation covers it (`arrStep_lock`). -/

/-- info: 'IxCC.Own.Rhs.isArrPrim_eq_true' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Own.Rhs.isArrPrim_eq_true

/-- info: 'IxCC.Own.eval_bindArr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.eval_bindArr

/-- info: 'IxCC.Own.Proof.PDen.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.PDen.ext

/-- info: 'IxCC.Own.Proof.PDens.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.PDens.ext

/-- info: 'IxCC.Own.Proof.pdens_of_forall2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.pdens_of_forall2

/-- info: 'IxCC.Own.Proof.forall2_of_pdens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.forall2_of_pdens

/-- info: 'IxCC.Own.Proof.forall2_val_of_dens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.forall2_val_of_dens

/-- info: 'IxCC.Own.Proof.modelRel_pden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.modelRel_pden

/-- info: 'IxCC.Own.Proof.place_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.place_den

/-- info: 'IxCC.Own.Proof.placeList_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.placeList_den

/-- info: 'IxCC.Own.Proof.arrStep_lock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.arrStep_lock

/-- info: 'IxCC.Own.Proof.isArrPrim_immRhs' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Own.Proof.isArrPrim_immRhs

/-- info: 'IxCC.Own.Proof.immCode_arrFree' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Own.Proof.immCode_arrFree

/-- info: 'IxCC.Own.Proof.immAlts_arrFree' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Own.Proof.immAlts_arrFree

/-- info: 'IxCC.Own.Proof.immOpt_arrFree' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Own.Proof.immOpt_arrFree

/-! The ownership checker takes a primitive under its signature (`primSig`); the decline of array
primitives (`own.arrays`) is gone (`arr_step`). -/

/-- info: 'IxCC.Own.Plain.bindStep_prim' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Own.Plain.bindStep_prim


/-! Cfg's instructions run `Own.evalRhs`, which has no array case: the immortal-route
simulation carries `Code.arrFree` of every body and join body. -/

/-- info: 'IxCC.Cfg.Proof.JArr.lookup' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Cfg.Proof.JArr.lookup

/-- info: 'IxCC.Cfg.Proof.JArr.after' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Cfg.Proof.JArr.after

/-! The shape certificate's array rules (`Fir.Shape.ArrOk`, the statement module's) are sound in a
model whose arrays the reader reads back, and so at Fir's model and reader (`Fir.Shape.arrEnc`). -/

/-- info: 'IxCC.Fir.Proof.Shape.valsOk_cons_inv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.Shape.valsOk_cons_inv

/-- info: 'IxCC.Fir.Proof.Shape.valsOk_nil_inv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.Shape.valsOk_nil_inv

/-- info: 'IxCC.Fir.Proof.Shape.valOk_arr_inv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.Shape.valOk_arr_inv

/-- info: 'IxCC.Fir.Proof.Shape.mem_extractList' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.Shape.mem_extractList

/-- info: 'IxCC.Fir.Proof.Shape.mem_copySliceList' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.Shape.mem_copySliceList

/-- info: 'IxCC.Fir.Proof.Shape.eval_ok_arr' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.Shape.eval_ok_arr

/-- info: 'IxCC.Fir.Proof.Shape.arrOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.Shape.arrOk_sound

/-- info: 'IxCC.Fir.Proof.Shape.arrOkSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.Shape.arrOkSound

/-- info: 'IxCC.Fir.Proof.Shape.model_asArr_arr' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.Shape.model_asArr_arr

/-- info: 'IxCC.Fir.Proof.Shape.arrOkSound_fir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.Shape.arrOkSound_fir

/-- info: 'IxCC.Fir.Proof.Shape.primResult_arrOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.Shape.primResult_arrOk

/-! The array rules are a rule of `RhsOk` (`RhsOk.arr`), decided by `arrOk` (`arrShape`). -/

/-- info: 'IxCC.Fir.Proof.Shape.arrShape_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.Shape.arrShape_ok

/-- info: 'IxCC.Fir.Proof.Shape.arrOk_rhsOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.Shape.arrOk_rhsOk

/-- info: 'IxCC.Fir.Proof.Shape.primRhsOk_of_not_arr' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.Shape.primRhsOk_of_not_arr

/-! The reference-counted meaning of the array primitives (`Own.Plain.evalArr`, milestone 2-RC):
where a computed value comes from, the run's pieces, its outcomes and the heap shape it keeps;
the signatures (`arrSig`, `primSig`). -/

/-- info: 'IxCC.Own.Plain.arrSig_arity' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Own.Plain.arrSig_arity

/-- info: 'IxCC.Own.Plain.arrSig_no_imm' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Own.Plain.arrSig_no_imm

/-- info: 'IxCC.Own.Plain.arrSig_consume_release' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Own.Plain.arrSig_consume_release

/-- info: 'IxCC.Own.Plain.primSig_of_not_arr' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Own.Plain.primSig_of_not_arr

/-- info: 'IxCC.Own.Plain.evalRhs_of_not_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.evalRhs_of_not_arr

/-- info: 'IxCC.Own.Plain.evalRhs_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.evalRhs_arr

/-- info: 'IxCC.Own.Plain.eval_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.eval_origin

/-- info: 'IxCC.Own.Plain.eval_arr_vals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.eval_arr_vals

/-- info: 'IxCC.Own.Plain.evalArr_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.evalArr_val

/-- info: 'IxCC.Own.Plain.evalArr_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.evalArr_arr

/-- info: 'IxCC.Own.Plain.evalArr_of_trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.evalArr_of_trap

/-- info: 'IxCC.Own.Plain.evalArr_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.evalArr_outcome

/-- info: 'IxCC.Own.Plain.evalArr_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.evalArr_shape

/-- info: 'IxCC.Own.Plain.primSig_arr' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Own.Plain.primSig_arr

/-! The ownership checker takes an array primitive under its signature (`bindStep`, `primSig`):
the step against the source (`arr_step`) and its parts. -/

/-- info: 'IxCC.Own.Plain.bindStep_prim_scalar' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Own.Plain.bindStep_prim_scalar

/-- info: 'IxCC.Own.Plain.takeConsumed_vals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.takeConsumed_vals

/-- info: 'IxCC.Own.Plain.incList_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.incList_held

/-- info: 'IxCC.Own.Plain.inPlace_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.inPlace_spec

/-- info: 'IxCC.Own.Plain.release_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.release_step

/-- info: 'IxCC.Own.Plain.arr_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.arr_step

/-- info: 'IxCC.Own.Plain.rhs_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.rhs_step

/-- info: 'IxCC.Own.Plain.rhs_step_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.rhs_step_scalar

/-! The scope checks take array primitives (`rhsIn`, `rhsInSet`); the canonical producer gives
them no ownership transfer yet, so the canonical route's checks decline array programs
(`programArrFree`). -/

/-- info: 'IxCC.Own.Plain.programArrFree_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.programArrFree_body

/-- info: 'IxCC.Own.Plain.checkPlainMap_arrFree' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkPlainMap_arrFree

/-- info: 'IxCC.Own.Plain.checkContractPlainMap_arrFree' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkContractPlainMap_arrFree

/-- info: 'IxCC.Own.Plain.programArrFree_normalizeProgramContracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.programArrFree_normalizeProgramContracts
