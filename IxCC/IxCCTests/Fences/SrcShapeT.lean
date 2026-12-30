import IxCC.Shape.Src.CheckT

/-! Required axiom fences for the shape discipline with arrays (lane S2 of the IxMP swarm, E4):
`IxCC.Shape.Src.JudgmentT` (the parallel judgment, its embedding of the old one, the empty
recursors, and the never-stuck progress proof `allOkT`, `run_okT`, `neverStuck_of_shape_viewT`),
`IxCC.Shape.Src.SynthT` (synthesis that reads a word as its tower entry, `synthT_sound`) and
`IxCC.Shape.Src.CheckT` (the decision `certOkT`, `sigOkT_of_certT`, `neverStuck_of_checkT` and the
root corollaries). `IxCCCorrect.GroundShapeT`'s theorem is fenced in its own module. Each is within
`propext`, `Classical.choice`, `Quot.sound`. -/

/-- info: 'IxCC.SrcShape.wordArgsT_of_wordArgs' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.wordArgsT_of_wordArgs

/-- info: 'IxCC.SrcShape.ValOk.toT' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ValOk.toT

/-- info: 'IxCC.SrcShape.SlotOk.toT' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.SlotOk.toT

/-- info: 'IxCC.SrcShape.EnvOk.toT' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.EnvOk.toT

/-- info: 'IxCC.SrcShape.ValsOk.toT' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ValsOk.toT

/-- info: 'IxCC.SrcShape.ConstOk.toT' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ConstOk.toT

/-- info: 'IxCC.SrcShape.ResOkT.timeout' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ResOkT.timeout

/-- info: 'IxCC.SrcShape.ResOkT.trap' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ResOkT.trap

/-- info: 'IxCC.SrcShape.ResOkT.bind' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ResOkT.bind

/-- info: 'IxCC.SrcShape.EnvOkT.get' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.EnvOkT.get

/-- info: 'IxCC.SrcShape.EnvOkT.getD' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.EnvOkT.getD

/-- info: 'IxCC.SrcShape.EnvOkT.length' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.EnvOkT.length

/-- info: 'IxCC.SrcShape.EnvOkT.append' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.EnvOkT.append

/-- info: 'IxCC.SrcShape.EnvOkT.reverse' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.EnvOkT.reverse

/-- info: 'IxCC.SrcShape.EnvOkT.cons_inv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.EnvOkT.cons_inv

/-- info: 'IxCC.SrcShape.EnvOkT.nil_inv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.EnvOkT.nil_inv

/-- info: 'IxCC.SrcShape.slotOkT_irrNone' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.slotOkT_irrNone

/-- info: 'IxCC.SrcShape.envOkT_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.envOkT_fields

/-- info: 'IxCC.SrcShape.envOkT_fields_lt' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.envOkT_fields_lt

/-- info: 'IxCC.SrcShape.EnvOkT.take' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.EnvOkT.take

/-- info: 'IxCC.SrcShape.EnvOkT.drop' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.EnvOkT.drop

/-- info: 'IxCC.SrcShape.ValsOkT.toEnv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ValsOkT.toEnv

/-- info: 'IxCC.SrcShape.ValsOkT.get' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ValsOkT.get

/-- info: 'IxCC.SrcShape.EnvOkT.all_replicate' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.EnvOkT.all_replicate

/-- info: 'IxCC.SrcShape.envOkT_lits' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.envOkT_lits

/-- info: 'IxCC.SrcShape.ValsOkT.nil_inv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ValsOkT.nil_inv

/-- info: 'IxCC.SrcShape.ValsOkT.one_inv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ValsOkT.one_inv

/-- info: 'IxCC.SrcShape.ValsOkT.two_inv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ValsOkT.two_inv

/-- info: 'IxCC.SrcShape.ValsOkT.three_inv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ValsOkT.three_inv

/-- info: 'IxCC.SrcShape.ValOkT.nat_inv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ValOkT.nat_inv

/-- info: 'IxCC.SrcShape.ValOkT.enum_inv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ValOkT.enum_inv

/-- info: 'IxCC.SrcShape.ValOkT.data_inv_all' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ValOkT.data_inv_all

/-- info: 'IxCC.SrcShape.ValOkT.data_inv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ValOkT.data_inv

/-- info: 'IxCC.SrcShape.ValOkT.inter_inv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ValOkT.inter_inv

/-- info: 'IxCC.SrcShape.ValOkT.natLt_inv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ValOkT.natLt_inv

/-- info: 'IxCC.SrcShape.ValOkT.word_inv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ValOkT.word_inv

/-- info: 'IxCC.SrcShape.ValOkT.arr_inv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.ValOkT.arr_inv

/-- info: 'IxCC.SrcShape.selectRuleT_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.selectRuleT_data

/-- info: 'IxCC.SrcShape.selectRuleT_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.selectRuleT_ok

/-- info: 'IxCC.SrcShape.HeadOkT.arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.HeadOkT.arity

/-- info: 'IxCC.SrcShape.fire_recr_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.fire_recr_empty

/-- info: 'IxCC.SrcShape.fire_cases_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.fire_cases_empty

/-- info: 'IxCC.SrcShape.wordValueT_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.wordValueT_ok

/-- info: 'IxCC.SrcShape.mkList_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.mkList_ok

/-- info: 'IxCC.SrcShape.mkArray_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.mkArray_ok

/-- info: 'IxCC.SrcShape.asList_of_listEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.asList_of_listEntry

/-- info: 'IxCC.SrcShape.arrayValueT_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.arrayValueT_ok

/-- info: 'IxCC.SrcShape.natRepValueT_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.natRepValueT_ok

/-- info: 'IxCC.SrcShape.forceAllT_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.forceAllT_nat

/-- info: 'IxCC.SrcShape.forceAllT_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.forceAllT_ok

/-- info: 'IxCC.SrcShape.ResOkT.forceAll_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.ResOkT.forceAll_bind

/-- info: 'IxCC.SrcShape.applyAllT_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.applyAllT_ok

/-- info: 'IxCC.SrcShape.fire_arrayT_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.fire_arrayT_ok

/-- info: 'IxCC.SrcShape.evalConst_headT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.evalConst_headT

/-- info: 'IxCC.SrcShape.allOkT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.allOkT

/-- info: 'IxCC.SrcShape.run_okT_vals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.run_okT_vals

/-- info: 'IxCC.SrcShape.run_okT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.run_okT

/-- info: 'IxCC.SrcShape.neverStuck_of_shape_viewT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.neverStuck_of_shape_viewT

/-- info: 'IxCC.SrcShape.neverStuck_checkedT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.neverStuck_checkedT

/-- info: 'IxCC.SrcShape.view_nat_okT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.view_nat_okT

/-- info: 'IxCC.SrcShape.view_enum_okT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.view_enum_okT

/-- info: 'IxCC.SrcShape.hasShape_partsT' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.hasShape_partsT

/-- info: 'IxCC.SrcShape.synthT_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.synthT_sound

/-- info: 'IxCC.SrcShape.chkT_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.chkT_sound

/-- info: 'IxCC.SrcShape.rulesOkT_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.rulesOkT_sound

/-- info: 'IxCC.SrcShape.recrOkAtT_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.recrOkAtT_sound

/-- info: 'IxCC.SrcShape.recrSubOkAtT_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.recrSubOkAtT_sound

/-- info: 'IxCC.SrcShape.arrKnown_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.arrKnown_of

/-- info: 'IxCC.SrcShape.listEntry_of' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.listEntry_of

/-- info: 'IxCC.SrcShape.arrayOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.arrayOk_sound

/-- info: 'IxCC.SrcShape.natRepOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.natRepOk_sound

/-- info: 'IxCC.SrcShape.arityShapeOk_sound' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.arityShapeOk_sound

/-- info: 'IxCC.SrcShape.isEmptyKind_sound' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.isEmptyKind_sound

/-- info: 'IxCC.SrcShape.entryOkT_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.entryOkT_sound

/-- info: 'IxCC.SrcShape.certOkT_of_certOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.certOkT_of_certOk

/-- info: 'IxCC.SrcShape.valOkT_single' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.SrcShape.valOkT_single

/-- info: 'IxCC.SrcShape.wordEntryOk_rangeT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.wordEntryOk_rangeT

/-- info: 'IxCC.SrcShape.sigOkT_of_certT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.sigOkT_of_certT

/-- info: 'IxCC.SrcShape.neverStuck_of_checkT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.neverStuck_of_checkT

/-- info: 'IxCC.SrcShape.neverStuck_of_checkT_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.neverStuck_of_checkT_nat

/-- info: 'IxCC.SrcShape.rc_neverStuck_of_checkT_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.rc_neverStuck_of_checkT_nat

/-- info: 'IxCC.SrcShape.neverStuck_of_checkT_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.neverStuck_of_checkT_enum

/-- info: 'IxCC.SrcShape.rc_neverStuck_of_checkT_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.rc_neverStuck_of_checkT_enum

/-- info: 'IxCC.SrcShape.neverStuck_checked_of_certT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.SrcShape.neverStuck_checked_of_certT
