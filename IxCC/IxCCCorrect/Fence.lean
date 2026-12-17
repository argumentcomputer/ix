import IxCCCorrect.GroundExtRes
import IxCCCorrect.GroundArrayExt
import IxCCCorrect.ExtRead
import IxCCCorrect.ExtShape
import IxCCCorrect.GroundExtDirect
import IxCCCorrect.GroundObject
import IxCCCorrect.GroundObjectT
import IxCCCorrect.Claim
import IxCCCorrect.Tiers
import IxCCCorrect.AdmitsKernel
import IxCCCorrect.Routes
import IxCCCorrect.ReadClosure
import IxCCCorrect.RefsLit
import IxCCCorrect.Today
import IxCCCorrect.Progress
import IxCCCorrect.Shape
import IxCCCorrect.Shape1
import IxCCCorrect.Shape1Check
import IxCCCorrect.Compile
import IxCCCorrect.CompileCertified
import IxCCCorrect.CompileAdmitted
import IxCCCorrect.GroundRoot
import IxCCCorrect.GroundCheck
import IxCCCorrect.Compose
import IxCCCorrect.ComposeExe
import IxCCCorrect.GroundShape
import IxCCCorrect.ComposeExit
import IxCCCorrect.UniqueIota
import IxCCCorrect.UniqueNat
import IxCCCorrect.CanonLaw
import IxCCCorrect.UniqueEnum
import IxCCCorrect.SpineIota
import IxCCCorrect.Unique
import IxCCCorrect.Trailer
import IxCCCorrect.VerifySoundShipped
import IxCCCorrect.CliCompile
import IxCCCorrect.ShapedT
import IxCCCorrect.VerifySoundStdin
import IxCCCorrect.VerifySoundStdinA
import IxCCCorrect.Ep1Bridge
import IxCCCorrect.GroundExtDirectW
import IxCCCorrect.GroundExtDirectArtW
import IxCCCorrect.GroundArrayLT
import IxCCCorrect.ScalarNoTrap
import IxCCCorrect.TrapFreeB
import IxCCCorrect.Ep1Bridge.Shipped
import IxCCCorrect.CellsNatLibEqns
import IxCCCorrect.CellsEndToEnd
import IxCCCorrect.CellsShipped
import IxCCCorrect.CellsGroundedSound
import IxCCCorrect.CellsGroundedBytesSound
import IxCCCorrect.CellsExtDirect
import IxCCCorrect.CellsExtDirectW

/-! # The target statements' axiom fence: every theorem `IxCCCorrect` proves uses at most the
three standard axioms. Building the library checks it (`#guard_msgs`), in the required check
`ixcc-grounding`; `check-build-graph` counts and digests its assertions apart from the shared
aggregate's and the grounding library's (`nix/ci-coverage.json`, `correct_*`). The tiers, the
routes and the progress targets are definitions and have no fence. -/

/-! ## `IxCCCorrect.Claim` -/

/-- info: 'IxCC.Correct.ArgTy.natCount_replicate_nat' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.ArgTy.natCount_replicate_nat

/-! ## `IxCCCorrect.Tiers` -/

/-- info: 'IxCC.Correct.keyOf_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.keyOf_def

/-- info: 'IxCC.Correct.keyOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.keyOf_eq

/-- info: 'IxCC.Correct.argTerms_replicate' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.argTerms_replicate

/-! `Admits` decodes at the claim's limits (`Recheck.decodeEnvAt`): the wire decoder at its own
caps at the default limits, and caps within the ceilings at any limits. -/

/-- info: 'IxCC.Recheck.decodeEnvAt_defaultLimits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.decodeEnvAt_defaultLimits

/-- info: 'IxCC.Recheck.decodeCaps_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Recheck.decodeCaps_le

/-! ## `IxCCCorrect.AdmitsKernel` -/

/-- info: 'IxCC.Correct.installDecls_of_checkDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.installDecls_of_checkDecls

/-- info: 'IxCC.Correct.readCore_of_tiered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.readCore_of_tiered

/-- info: 'IxCC.Correct.readPrepared_of_acceptPrepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.readPrepared_of_acceptPrepared

/-- info: 'IxCC.Correct.readEnv_of_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.readEnv_of_accept

/-- info: 'IxCC.Correct.acceptedEnv_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.acceptedEnv_model

/-- info: 'IxCC.Correct.accepted_hasModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.accepted_hasModel

/-- info: 'IxCC.Correct.admits_of_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.admits_of_accept

/-! ## `IxCCCorrect.Routes` -/

/-- info: 'IxCC.Correct.CertifyingRoute.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.CertifyingRoute.holds

/-- info: 'IxCC.Correct.CertifiedRoute.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.CertifiedRoute.holds

/-! ## `IxCCCorrect.Today` -/

/-- info: 'IxCC.Correct.LoadedFile.toLoaded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.LoadedFile.toLoaded

/-- info: 'IxCC.Correct.verifyProgramRc_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifyProgramRc_target

/-- info: 'IxCC.Correct.correctToday_of_verifyExeBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctToday_of_verifyExeBytes

/-- info: 'IxCC.Correct.correctToday_of_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctToday_of_accepts

/-! ## `IxCCCorrect.Progress` -/

/-- info: 'IxCC.Correct.FunctionalProgress.safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.FunctionalProgress.safety

/-- info: 'IxCC.Correct.SafetyProgress.given' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.SafetyProgress.given

/-! ## `IxCCCorrect.Shape` -/

/-- info: 'IxCC.Correct.Shape.arity_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.arity_cases

/-- info: 'IxCC.Correct.Shape.headArity_prim' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.headArity_prim

/-- info: 'IxCC.Correct.Shape.eval2_nat' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.eval2_nat

/-- info: 'IxCC.Correct.Shape.evalLits_of_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.evalLits_of_length

/-- info: 'IxCC.Correct.Shape.litArgs_map_lit' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.litArgs_map_lit

/-- info: 'IxCC.Correct.Shape.primValue_lits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.primValue_lits

/-- info: 'IxCC.Correct.Shape.eval_app_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.eval_app_strict

/-- info: 'IxCC.Correct.Shape.eval_app_byName' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.eval_app_byName

/-- info: 'IxCC.Correct.Shape.eval_letE_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.eval_letE_rel

/-- info: 'IxCC.Correct.Shape.apply_clo_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.apply_clo_never

/-- info: 'IxCC.Correct.Shape.ValOk.nat_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.ValOk.nat_inv

/-- info: 'IxCC.Correct.Shape.EnvOk.get' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.EnvOk.get

/-- info: 'IxCC.Correct.Shape.forceAll_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.forceAll_nat

/-- info: 'IxCC.Correct.Shape.allOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.allOk

/-- info: 'IxCC.Correct.Shape.applyAll_nats' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.applyAll_nats

/-- info: 'IxCC.Correct.Shape.run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.run_ok

/-- info: 'IxCC.Correct.Shape.view_lit_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.view_lit_ne_none

/-- info: 'IxCC.Correct.Shape.neverWrong_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.neverWrong_of_shape

/-- info: 'IxCC.Correct.Shape.recheck_sound_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.recheck_sound_of_shape

/-- info: 'IxCC.Correct.Shape.synth_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.synth_sound

/-- info: 'IxCC.Correct.Shape.mem_of_sigOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.mem_of_sigOf

/-- info: 'IxCC.Correct.Shape.entryOk_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.entryOk_sound

/-- info: 'IxCC.Correct.Shape.sigOk_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.sigOk_of_check

/-- info: 'IxCC.Correct.Shape.neverWrong_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape.neverWrong_of_check

/-! ## `IxCCCorrect.Shape1` -/

/-- info: 'IxCC.Correct.Shape1.eval2_bool' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.eval2_bool

/-- info: 'IxCC.Correct.Shape1.getElem?_two_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.getElem?_two_add

/-- info: 'IxCC.Correct.Shape1.evalConst_unfolds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.evalConst_unfolds

/-- info: 'IxCC.Correct.Shape1.evalConst_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.evalConst_head

/-- info: 'IxCC.Correct.Shape1.headArity_ctor' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.headArity_ctor

/-- info: 'IxCC.Correct.Shape1.fire_cases_ord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.fire_cases_ord

/-- info: 'IxCC.Correct.Shape1.fire_recr_ord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.fire_recr_ord

/-- info: 'IxCC.Correct.Shape1.EnvOk.get' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.EnvOk.get

/-- info: 'IxCC.Correct.Shape1.EnvOk.getD' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.EnvOk.getD

/-- info: 'IxCC.Correct.Shape1.EnvOk.length' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.EnvOk.length

/-- info: 'IxCC.Correct.Shape1.EnvOk.append' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.EnvOk.append

/-- info: 'IxCC.Correct.Shape1.EnvOk.reverse' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.EnvOk.reverse

/-- info: 'IxCC.Correct.Shape1.EnvOk.take' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.EnvOk.take

/-- info: 'IxCC.Correct.Shape1.EnvOk.all_replicate' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.EnvOk.all_replicate

/-- info: 'IxCC.Correct.Shape1.envOk_lits' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.envOk_lits

/-- info: 'IxCC.Correct.Shape1.ValOk.nat_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.ValOk.nat_inv

/-- info: 'IxCC.Correct.Shape1.ValOk.enum_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.ValOk.enum_inv

/-- info: 'IxCC.Correct.Shape1.selectRule_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.selectRule_ok

/-- info: 'IxCC.Correct.Shape1.HeadOk.arity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.HeadOk.arity

/-- info: 'IxCC.Correct.Shape1.forceAll_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.forceAll_nat

/-- info: 'IxCC.Correct.Shape1.applyAll_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.applyAll_ok

/-- info: 'IxCC.Correct.Shape1.allOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.allOk

/-- info: 'IxCC.Correct.Shape1.run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.run_ok

/-- info: 'IxCC.Correct.Shape1.eraseVal_enum_levels' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.eraseVal_enum_levels

/-- info: 'IxCC.Correct.Shape1.view_nat_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.view_nat_ok

/-- info: 'IxCC.Correct.Shape1.view_enum_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.view_enum_ok

/-- info: 'IxCC.Correct.Shape1.neverWrong_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.neverWrong_of_shape

/-- info: 'IxCC.Correct.Shape1.recheck_sound_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.recheck_sound_of_shape

/-! ## `IxCCCorrect.Shape1Check` -/

/-- info: 'IxCC.Correct.Shape1.mem_of_lookupEnum' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.mem_of_lookupEnum

/-- info: 'IxCC.Correct.Shape1.mem_instsOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.mem_instsOf

/-- info: 'IxCC.Correct.Shape1.mem_appRes' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.mem_appRes

/-- info: 'IxCC.Correct.Shape1.synth_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.synth_sound

/-- info: 'IxCC.Correct.Shape1.fldsOf_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.fldsOf_sound

/-- info: 'IxCC.Correct.Shape1.isOrdinary_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.isOrdinary_sound

/-- info: 'IxCC.Correct.Shape1.predOk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.predOk_sound

/-- info: 'IxCC.Correct.Shape1.casesOk_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.casesOk_sound

/-- info: 'IxCC.Correct.Shape1.rulesOk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.rulesOk_sound

/-- info: 'IxCC.Correct.Shape1.recrOk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.recrOk_sound

/-- info: 'IxCC.Correct.Shape1.enumOk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.enumOk_sound

/-- info: 'IxCC.Correct.Shape1.entryOk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.entryOk_sound

/-- info: 'IxCC.Correct.Shape1.sigOk_of_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.sigOk_of_cert

/-- info: 'IxCC.Correct.Shape1.neverWrong_of_cert_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.neverWrong_of_cert_nat

/-- info: 'IxCC.Correct.Shape1.neverWrong_of_cert_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Shape1.neverWrong_of_cert_enum

/-! ## `IxCCCorrect.Compile` -/

/-- info: 'IxCC.Correct.extract_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.extract_all

/-- info: 'IxCC.Correct.execImage_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.execImage_checked

/-- info: 'IxCC.Correct.machine_of_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.machine_of_build

/-- info: 'IxCC.Correct.plain_file_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.plain_file_sound

/-- info: 'IxCC.Correct.plain_file_sound_rc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.plain_file_sound_rc

/-- info: 'IxCC.Correct.machine_file_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.machine_file_sound

/-- info: 'IxCC.Correct.machine_file_sound_rc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.machine_file_sound_rc

/-- info: 'IxCC.Correct.executable_today' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.executable_today

/-- info: 'IxCC.Correct.compiledAs_of_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compiledAs_of_stages

/-- info: 'IxCC.Correct.compile_today' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compile_today

/-- info: 'IxCC.Correct.compile_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compile_route

/-- info: 'IxCC.Correct.compile_admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compile_admits

/-- info: 'IxCC.Correct.binds_packaged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.binds_packaged

/-- info: 'IxCC.Correct.compileWith_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compileWith_refines

/-- info: 'IxCC.Correct.compileWith_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compileWith_route

/-! ## `IxCCCorrect.CompileCertified` -/

/-- info: 'IxCC.Correct.except_bind_ok' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Correct.except_bind_ok

/-- info: 'IxCC.Correct.except_mapError_ok' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Correct.except_mapError_ok

/-- info: 'IxCC.Correct.compileCertified_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compileCertified_parts

/-- info: 'IxCC.Correct.compileCertified_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compileCertified_refines

/-- info: 'IxCC.Correct.compileCertified_today' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compileCertified_today

/-- info: 'IxCC.Correct.shapeZero_checks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.shapeZero_checks

/-- info: 'IxCC.Correct.shapeRc_checks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.shapeRc_checks

/-- info: 'IxCC.Correct.shapeZero_notWrong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.shapeZero_notWrong

/-- info: 'IxCC.Correct.shapeRc_notWrong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.shapeRc_notWrong

/-- info: 'IxCC.Correct.runShaped_of_shapeZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.runShaped_of_shapeZero

/-- info: 'IxCC.Correct.rcRunShaped_of_shapeRc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.rcRunShaped_of_shapeRc

/-- info: 'IxCC.Correct.outcome_noWrong' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.outcome_noWrong

/-- info: 'IxCC.Correct.executable_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.executable_sound

/-- info: 'IxCC.Correct.compileCertified_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compileCertified_sound

/-- info: 'IxCC.Correct.compileCertified_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compileCertified_route

/-- info: 'IxCC.Correct.compileCertified_seedClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compileCertified_seedClosure

/-- info: 'IxCC.Correct.compileShaped_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compileShaped_sound

/-- info: 'IxCC.Correct.compileShaped_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compileShaped_route

/-- info: 'IxCC.Correct.compileCertifiedGrounded_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compileCertifiedGrounded_sound

/-- info: 'IxCC.Correct.correctTodayShippedNoWrongAt_of_verifyExeBytesShaped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctTodayShippedNoWrongAt_of_verifyExeBytesShaped

/-- info: 'IxCC.Correct.correctTodayShippedNoWrong_of_verifyExeBytesShaped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctTodayShippedNoWrong_of_verifyExeBytesShaped

/-- info: 'IxCC.Correct.machine_shippedNoWrong_of_verifyExeBytesShaped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.machine_shippedNoWrong_of_verifyExeBytesShaped

/-- info: 'IxCC.Correct.correctGroundedShipped_of_verifyExeBytesGrounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctGroundedShipped_of_verifyExeBytesGrounded

/-- info: 'IxCC.Correct.correctGroundedShippedA_of_verifyExeBytesGroundedT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctGroundedShippedA_of_verifyExeBytesGroundedT

/-- info: 'IxCC.Correct.groundShapeCheckSrcA_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundShapeCheckSrcA_sound

/-- info: 'IxCC.Correct.GroundOkRAL.toS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundOkRAL.toS

/-! ## `IxCCCorrect.CompileAdmitted` -/

/-- info: 'IxCC.Correct.seedClosure_of_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.seedClosure_of_obligation

/-- info: 'IxCC.Correct.compileCertified_eq_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compileCertified_eq_admitted

/-- info: 'IxCC.Correct.compileAdmittedCertified_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compileAdmittedCertified_sound

/-- info: 'IxCC.Correct.compileAdmittedCertified_of_compileCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compileAdmittedCertified_of_compileCertified

/-! ## `IxCCCorrect.GroundRoot` -/

/-- info: 'IxCC.Correct.foArgs_nats' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.foArgs_nats

/-- info: 'IxCC.Correct.denotesList_lits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.denotesList_lits

/-- info: 'IxCC.Correct.rootCanon_coreWK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.rootCanon_coreWK

/-- info: 'IxCC.Correct.Grounded.canon_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Grounded.canon_sound

/-- info: 'IxCC.Correct.Grounded.app_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Grounded.app_denotes

/-- info: 'IxCC.Correct.Grounded.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Grounded.same

/-- info: 'IxCC.Correct.rootCanon_faithWK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.rootCanon_faithWK

/-- info: 'IxCC.Grounding.allPK_of_checkWPL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.allPK_of_checkWPL

/-- info: 'IxCC.Grounding.rootSound_faithWK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_faithWK

/-- info: 'IxCC.Grounding.rootSound_678AGpWPL_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AGpWPL_of_check

/-- info: 'IxCC.Grounding.rootSoundExtR_678AGWPL_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSoundExtR_678AGWPL_of_check

/-- info: 'IxCC.Correct.rootCanon_faithWK_byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.rootCanon_faithWK_byte

/-! ## `IxCCCorrect.GroundCheck` -/

/-- info: 'IxCC.Correct.viewTag_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.viewTag_some

/-- info: 'IxCC.Correct.ctorsListed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.ctorsListed_sound

/-- info: 'IxCC.Correct.resultOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.resultOk_sound

/-- info: 'IxCC.Correct.groundOkB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundOkB_sound

/-- info: 'IxCC.Correct.GroundOk.result_not_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundOk.result_not_word

/-- info: 'IxCC.Correct.GroundOk.result_not_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundOk.result_not_data

/-- info: 'IxCC.Correct.groundCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheck_sound

/-! ## `IxCCCorrect.Compose` -/

/-- info: 'IxCC.Correct.admits_of_ingressHints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.admits_of_ingressHints

/-- info: 'IxCC.Correct.obsOf_lit' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.obsOf_lit

/-- info: 'IxCC.Correct.obsOf_con' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.obsOf_con

/-- info: 'IxCC.Correct.viewNat_viewOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.viewNat_viewOf

/-- info: 'IxCC.Correct.viewNat_treeViewOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.viewNat_treeViewOf

/-- info: 'IxCC.Correct.srcRun_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.srcRun_ok

/-- info: 'IxCC.Correct.canonResult_of_canonValue' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.canonResult_of_canonValue

/-- info: 'IxCC.Correct.returnsCanon_of_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.returnsCanon_of_at

/-- info: 'IxCC.Correct.agrees_of_srcPlainEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.agrees_of_srcPlainEval

/-- info: 'IxCC.Correct.recheck_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.recheck_agrees

/-- info: 'IxCC.Correct.rc_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.rc_agrees

/-- info: 'IxCC.Correct.groundCheckRecheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckRecheck_sound

/-- info: 'IxCC.Correct.groundCheckRc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckRc_sound

/-! ## `IxCCCorrect.ComposeExe` -/

/-- info: 'IxCC.Correct.written_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.written_append

/-- info: 'IxCC.Correct.written_prefix' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.written_prefix

/-- info: 'IxCC.Correct.stdout_started' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.stdout_started

/-- info: 'IxCC.Correct.accepted_prefix' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Correct.accepted_prefix

/-- info: 'IxCC.Correct.writeSeq_written_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.writeSeq_written_other

/-- info: 'IxCC.Correct.writeSeq_written_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.writeSeq_written_prefix

/-- info: 'IxCC.Correct.stdout_reportsMsg' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.stdout_reportsMsg

/-- info: 'IxCC.Correct.stdout_printsResult' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.stdout_printsResult

/-- info: 'IxCC.Correct.stdout_plainRefused' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.stdout_plainRefused

/-- info: 'IxCC.Correct.stdout_of_outcome' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.stdout_of_outcome

/-- info: 'IxCC.Correct.parseArg_of_parseArgBytes' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.parseArg_of_parseArgBytes

/-- info: 'IxCC.Correct.mapM_parseArg_of_parseArgsList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.mapM_parseArg_of_parseArgsList

/-- info: 'IxCC.Correct.abi_parse_of_parseArgsList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.abi_parse_of_parseArgsList

/-- info: 'IxCC.Correct.answer_lt_of_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.answer_lt_of_agrees

/-- info: 'IxCC.Correct.render_eq_of_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.render_eq_of_obs

/-- info: 'IxCC.Correct.tier1Stdout_of_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.tier1Stdout_of_outcome

/-- info: 'IxCC.Correct.recheck_arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.recheck_arity

/-- info: 'IxCC.Correct.plain_exe_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.plain_exe_agrees

/-- info: 'IxCC.Correct.plain_exe_tier1Stdout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.plain_exe_tier1Stdout

/-- info: 'IxCC.Correct.rc_plain_exe_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.rc_plain_exe_agrees

/-- info: 'IxCC.Correct.rc_plain_exe_tier1Stdout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.rc_plain_exe_tier1Stdout

/-! ## `IxCCCorrect.GroundShape` -/

/-- info: 'IxCC.Correct.returnsCanon_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.returnsCanon_of_shape

/-- info: 'IxCC.Correct.neverWrong_of_groundShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.neverWrong_of_groundShape

/-- info: 'IxCC.Correct.groundShapeCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundShapeCheck_sound

/-- info: 'IxCC.Correct.groundShapeCheckP_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundShapeCheckP_sound

/-- info: 'IxCC.Correct.recheck_agrees_shaped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.recheck_agrees_shaped

/-- info: 'IxCC.Correct.plain_exe_tier1Stdout_shaped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.plain_exe_tier1Stdout_shaped

/-- info: 'IxCC.Correct.GroundOk.target_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundOk.target_key

/-- info: 'IxCC.Correct.tier1Check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.tier1Check_sound

/-! ## `IxCCCorrect.ComposeExit` -/

/-- info: 'IxCC.Correct.getLast?_append_of_ne_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.getLast?_append_of_ne_nil

/-- info: 'IxCC.Correct.exitStatus_cons_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.exitStatus_cons_cons

/-- info: 'IxCC.Correct.exitStatus_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.exitStatus_append

/-- info: 'IxCC.Correct.writeSeq_prefix_exit' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.writeSeq_prefix_exit

/-- info: 'IxCC.Correct.writeSeq_written_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.writeSeq_written_full

/-- info: 'IxCC.Correct.message_status_ne_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Correct.message_status_ne_zero

/-- info: 'IxCC.Correct.writeFailed_ne_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Correct.writeFailed_ne_zero

/-- info: 'IxCC.Correct.reportsMsg_prefix_exit' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.reportsMsg_prefix_exit

/-- info: 'IxCC.Correct.cons_prefix_exit' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.cons_prefix_exit

/-- info: 'IxCC.Correct.nil_prefix_exit' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.nil_prefix_exit

/-- info: 'IxCC.Correct.exit_of_outcome' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.exit_of_outcome

/-- info: 'IxCC.Correct.tier1Exit_of_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.tier1Exit_of_outcome

/-- info: 'IxCC.Correct.plain_exe_tier1Core_shaped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.plain_exe_tier1Core_shaped

/-- info: 'IxCC.Correct.tier1Check_sound_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.tier1Check_sound_core

/-! ## `IxCCCorrect.UniqueIota` -/

/-- info: 'IxCC.Correct.lamDoms_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.lamDoms_sound

/-- info: 'IxCC.Correct.boolRecStored_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.boolRecStored_of_check

/-- info: 'IxCC.Correct.bool_true_ne_false_iota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.bool_true_ne_false_iota

/-- info: 'IxCC.Correct.numeralBasisI_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.numeralBasisI_of_check

/-- info: 'IxCC.Correct.sameDenotation_lit_unique_iota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.sameDenotation_lit_unique_iota

/-- info: 'IxCC.Correct.agrees_unique_iota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.agrees_unique_iota

/-! ## `IxCCCorrect.UniqueNat` -/

/-- info: 'IxCC.Correct.natRecStored_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.natRecStored_of_check

/-- info: 'IxCC.Correct.natRec_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.natRec_sep

/-- info: 'IxCC.Correct.litSet_inj_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.litSet_inj_rec

/-- info: 'IxCC.Correct.numeralBasisN_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.numeralBasisN_of_check

/-- info: 'IxCC.Correct.sameDenotation_lit_unique_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.sameDenotation_lit_unique_rec

/-- info: 'IxCC.Correct.agrees_unique_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.agrees_unique_rec

/-! ## `IxCCCorrect.CanonLaw` -/

/-- info: 'IxCC.Correct.selRetype1_eq_of_not_defn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.selRetype1_eq_of_not_defn

/-- info: 'IxCC.Correct.ctorCanon_selRetype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.ctorCanon_selRetype

/-! ## `IxCCCorrect.UniqueEnum` -/

/-- info: 'IxCC.Correct.minorDoms_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.minorDoms_length

/-- info: 'IxCC.Correct.piDoms_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.piDoms_sound

/-- info: 'IxCC.Correct.enumRecStored_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.enumRecStored_of_check

/-- info: 'IxCC.Correct.fits_minors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.fits_minors

/-- info: 'IxCC.Correct.enum_ctor_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.enum_ctor_ne

/-- info: 'IxCC.Correct.agrees_unique_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.agrees_unique_enum

/-! ## `IxCCCorrect.SpineIota` -/

/-- info: 'IxCC.Correct.spineOk_lamTele' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.spineOk_lamTele

/-- info: 'IxCC.Correct.paramsBlindIota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.paramsBlindIota

/-! ## `IxCCCorrect.Unique` -/

/-- info: 'IxCC.Correct.accepted_has_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.accepted_has_model

/-- info: 'IxCC.Correct.numeralBasis_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.numeralBasis_of_check

/-- info: 'IxCC.Correct.sameDenotation_lit_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.sameDenotation_lit_unique

/-- info: 'IxCC.Correct.agrees_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.agrees_unique

/-! ### The install pass's closure (`IxCCCorrect.ReadClosure`) -/

/-- info: 'IxCC.Correct.Closure.heldIn_of_find' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.heldIn_of_find

/-- info: 'IxCC.Correct.Closure.find_of_heldIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.find_of_heldIn

/-- info: 'IxCC.Correct.Closure.refsIn_of_constsResolve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.refsIn_of_constsResolve

/-- info: 'IxCC.Correct.Closure.find_isSome_of_suffix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.find_isSome_of_suffix

/-- info: 'IxCC.Correct.Closure.constsResolve_of_suffix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.constsResolve_of_suffix

/-- info: 'IxCC.Correct.Closure.ConstResolves.of_find' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.ConstResolves.of_find

/-- info: 'IxCC.Correct.Closure.ConstResolves.of_suffix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.ConstResolves.of_suffix

/-- info: 'IxCC.Correct.Closure.constResolves_of_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.constResolves_of_B

/-- info: 'IxCC.Correct.Closure.resolves_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.resolves_empty

/-- info: 'IxCC.Correct.Closure.Resolves.extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.Resolves.extend

/-- info: 'IxCC.Correct.Closure.Resolves.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.Resolves.push

/-- info: 'IxCC.Correct.Closure.constsResolveFC_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.constsResolveFC_canon

/-- info: 'IxCC.Correct.Closure.constsResolve_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.constsResolve_push

/-- info: 'IxCC.Correct.Closure.annotConstantValC_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.annotConstantValC_resolves

/-- info: 'IxCC.Correct.Closure.annotValC_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.annotValC_resolves

/-- info: 'IxCC.Correct.Closure.annotValueC_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.annotValueC_resolves

/-- info: 'IxCC.Correct.Closure.checkConstantValC_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkConstantValC_resolves

/-- info: 'IxCC.Correct.Closure.checkDefnValC_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkDefnValC_resolves

/-- info: 'IxCC.Correct.Closure.checkThmValC_pushes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkThmValC_pushes

/-- info: 'IxCC.Correct.Closure.checkOpaqueValC_pushes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkOpaqueValC_pushes

/-- info: 'IxCC.Correct.Closure.constResolves_push_header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.constResolves_push_header

/-- info: 'IxCC.Correct.Closure.Resolves.push_axiom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.Resolves.push_axiom

/-- info: 'IxCC.Correct.Closure.Resolves.push_thm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.Resolves.push_thm

/-- info: 'IxCC.Correct.Closure.Resolves.push_defn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.Resolves.push_defn

/-- info: 'IxCC.Correct.Closure.checkDefnValC_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkDefnValC_keeps

/-- info: 'IxCC.Correct.Closure.installBasisDeclF_pushes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.installBasisDeclF_pushes

/-- info: 'IxCC.Correct.Closure.foldl_cons_rev' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.foldl_cons_rev

/-- info: 'IxCC.Correct.Closure.basisFold_pushes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.basisFold_pushes

/-- info: 'IxCC.Correct.Closure.basis_resolvesB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.basis_resolvesB

/-- info: 'IxCC.Correct.Closure.basisFold_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.basisFold_keeps

/-- info: 'IxCC.Correct.Closure.checkBasisDeclC_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkBasisDeclC_keeps

/-- info: 'IxCC.Correct.Closure.checkDeclC_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkDeclC_keeps

/-- info: 'IxCC.Correct.Closure.checkDeclStepC_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkDeclStepC_keeps

/-- info: 'IxCC.Correct.Closure.canon_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.canon_push

/-- info: 'IxCC.Correct.Closure.constsResolveF_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.constsResolveF_canon

/-- info: 'IxCC.Correct.Closure.find_isSome_push_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.find_isSome_push_same

/-- info: 'IxCC.Correct.Closure.constsResolve_push_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.constsResolve_push_same

/-- info: 'IxCC.Correct.Closure.checkConstantValF_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkConstantValF_resolves

/-- info: 'IxCC.Correct.Closure.checkSumTeleF_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkSumTeleF_resolves

/-- info: 'IxCC.Correct.Closure.checkSumIndF_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkSumIndF_resolves

/-- info: 'IxCC.Correct.Closure.normCtorValF_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.normCtorValF_resolves

/-- info: 'IxCC.Correct.Closure.checkSumCtorF_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkSumCtorF_resolves

/-- info: 'IxCC.Correct.Closure.checkSumCtorsF_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkSumCtorsF_resolves

/-- info: 'IxCC.Correct.Closure.consSumCtors_consts' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.consSumCtors_consts

/-- info: 'IxCC.Correct.Closure.consSumCtorsF_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.consSumCtorsF_keeps

/-- info: 'IxCC.Correct.Closure.checkNativeRulesF_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkNativeRulesF_resolves

/-- info: 'IxCC.Correct.Closure.checkNativeRecF_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkNativeRecF_resolves

/-- info: 'IxCC.Correct.Closure.sumRules_rhs_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.sumRules_rhs_mem

/-- info: 'IxCC.Correct.Closure.checkStructProjTableF_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkStructProjTableF_keeps

/-- info: 'IxCC.Correct.Closure.checkNativeTableF_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkNativeTableF_keeps

/-- info: 'IxCC.Correct.Closure.checkNativePassS_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkNativePassS_keeps

/-- info: 'IxCC.Correct.Closure.checkNativeTailS_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkNativeTailS_keeps

/-- info: 'IxCC.Correct.Closure.checkNativeS_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.checkNativeS_keeps

/-- info: 'IxCC.Correct.Closure.nativeKeeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.nativeKeeps

/-- info: 'IxCC.Correct.Closure.annotStepC_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.annotStepC_resolves

/-- info: 'IxCC.Correct.Closure.installRun_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.installRun_resolves

/-- info: 'IxCC.Correct.Closure.installDecls_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.installDecls_resolves

/-- info: 'IxCC.Correct.Closure.stepResolves_of_routes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.stepResolves_of_routes

/-- info: 'IxCC.Correct.Closure.installDecls_resolves_of_modeled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.installDecls_resolves_of_modeled

/-- info: 'IxCC.Correct.Closure.except_bind_ok' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Correct.Closure.except_bind_ok

/-- info: 'IxCC.Correct.Closure.except_mapError_ok' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Correct.Closure.except_mapError_ok

/-- info: 'IxCC.Correct.Closure.readCore_installs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.readCore_installs

/-- info: 'IxCC.Correct.Closure.readEnv_installs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.readEnv_installs

/-- info: 'IxCC.Correct.Closure.readEnv_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.readEnv_resolves

/-- info: 'IxCC.Correct.Closure.findProj_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.findProj_inv

/-- info: 'IxCC.Correct.Closure.closedTerms_of_resolves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.closedTerms_of_resolves

/-- info: 'IxCC.Correct.Closure.readEnv_closedTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.readEnv_closedTerms

/-! ### Literal-aware references (`IxCCCorrect.RefsLit`) -/

/-- info: 'IxCC.Correct.Lit.refsIn_of_refsInL' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Correct.Lit.refsIn_of_refsInL

/-- info: 'IxCC.Correct.Lit.refsInL_natLit' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Correct.Lit.refsInL_natLit

/-- info: 'IxCC.Correct.Lit.refsInL_strLit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Lit.refsInL_strLit

/-- info: 'IxCC.Correct.Lit.refsInL_instantiateLevelParams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Lit.refsInL_instantiateLevelParams

/-- info: 'IxCC.Correct.Lit.refsInL_getAppArgs' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.Lit.refsInL_getAppArgs

/-- info: 'IxCC.Correct.Closure.refsInL_of_constsResolve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Closure.refsInL_of_constsResolve

/-! ## `IxCCCorrect.VerifySoundStdin` & `IxCCCorrect.VerifySoundStdinA` -/

/-- info: 'IxCC.Correct.verifySoundStdin_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundStdin_sound

/-- info: 'IxCC.Correct.verifySoundStdin_tier1Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundStdin_tier1Of

/-- info: 'IxCC.Correct.verifySoundStdinA_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundStdinA_sound

/-- info: 'IxCC.Correct.verifySoundStdinA_tier1Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundStdinA_tier1Of

/-! ## `IxCCCorrect.Ep1Bridge` (the EP1 bridge, Route D; `docs/ep1-bridge.md`) -/

/-- info: 'IxCC.Correct.Ep1Bridge.denotes_monoL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.denotes_monoL

/-- info: 'IxCC.Correct.Ep1Bridge.denotesList_monoL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.denotesList_monoL

/-- info: 'IxCC.Correct.Ep1Bridge.fits_monoL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.fits_monoL

/-- info: 'IxCC.Correct.Ep1Bridge.gradedBy_monoL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.gradedBy_monoL

/-- info: 'IxCC.Correct.Ep1Bridge.find?_name' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.find?_name

/-- info: 'IxCC.Correct.Ep1Bridge.denotes_pi_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.denotes_pi_inv

/-- info: 'IxCC.Correct.Ep1Bridge.holds_of_stored_impl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.holds_of_stored_impl

/-- info: 'IxCC.Correct.Ep1Bridge.pt_mem_eq_of_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.pt_mem_eq_of_same

/-- info: 'IxCC.Correct.Ep1Bridge.holds_of_verifier_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.holds_of_verifier_true

/-- info: 'IxCC.Correct.Ep1Bridge.verifierRecords_of_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.verifierRecords_of_B

/-- info: 'IxCC.Correct.Ep1Bridge.holds_of_stored_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.holds_of_stored_true

/-- info: 'IxCC.Correct.Ep1Bridge.subReading_of_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.subReading_of_B

/-- info: 'IxCC.Correct.Ep1Bridge.find?_self_of_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.find?_self_of_nodup

/-- info: 'IxCC.Correct.Ep1Bridge.find?_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.find?_agree

/-- info: 'IxCC.Correct.Ep1Bridge.findProj?_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.findProj?_agree

/-- info: 'IxCC.Correct.Ep1Bridge.natKeys_of_subReading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.natKeys_of_subReading

/-- info: 'IxCC.Correct.Ep1Bridge.transfers_of_subReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.transfers_of_subReading

/-- info: 'IxCC.Correct.Ep1Bridge.agrees_true_of_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.agrees_true_of_render

/-- info: 'IxCC.Correct.Ep1Bridge.tier1_true_of_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.tier1_true_of_exit

/-- info: 'IxCC.Correct.Ep1Bridge.parse_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.parse_one

/-- info: 'IxCC.Correct.Ep1Bridge.endToEnd_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.endToEnd_of

/-- info: 'IxCC.Correct.Ep1Bridge.natArg_of_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.natArg_of_basis

/-- info: 'IxCC.Correct.Ep1Bridge.endToEnd_nat_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.endToEnd_nat_of

/-- info: 'IxCC.Correct.Ep1Bridge.endToEnd_nat_of_decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.endToEnd_nat_of_decided

/-- info: 'IxCC.Correct.Ep1Bridge.reading_eq_of_admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.reading_eq_of_admits

/-- info: 'IxCC.Correct.Ep1Bridge.answer_true_of_render' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.answer_true_of_render

/-- info: 'IxCC.Correct.Ep1Bridge.refsInL_bytesList' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.refsInL_bytesList

/-- info: 'IxCC.Correct.Ep1Bridge.refsInL_bytesTerm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.refsInL_bytesTerm

/-- info: 'IxCC.Correct.Ep1Bridge.endToEnd_bytes_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.endToEnd_bytes_of

/-- info: 'IxCC.Correct.Ep1Bridge.bytesHeld_of_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.bytesHeld_of_B

/-- info: 'IxCC.Correct.Ep1Bridge.hasModel_of_subReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.hasModel_of_subReading

/-- info: 'IxCC.Correct.Ep1Bridge.bytesArg_of_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.bytesArg_of_stored

/-- info: 'IxCC.Correct.Ep1Bridge.endToEnd_bytes_of_verifySoundStdin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.endToEnd_bytes_of_verifySoundStdin

/-- info: 'IxCC.Correct.Ep1Bridge.endToEnd_bytes_of_verifySoundStdinA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.endToEnd_bytes_of_verifySoundStdinA

/-- info: 'IxCC.Correct.Ep1Bridge.endToEnd_bytes_of_decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.endToEnd_bytes_of_decided

/-! ## Shipped `--stdin` (`verifyExeBytesGroundedBytes`) `LayoutIs ∧ Tier1Stdin ∧ Tier2` -/

/-- info: 'IxCC.Correct.layoutIs_trailer_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.layoutIs_trailer_bytes

/-- info: 'IxCC.Correct.sysAllowedStdin_of_byteExeOutcomeT' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Correct.sysAllowedStdin_of_byteExeOutcomeT

/-- info: 'IxCC.Correct.groundShapeCheckStdinA_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundShapeCheckStdinA_sound

/-- info: 'IxCC.Correct.correctGroundedShipped_of_verifyExeBytesGroundedBytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctGroundedShipped_of_verifyExeBytesGroundedBytes

/-! ## `IxCC.Check` -/

/-- info: 'IxCC.Exe.Cert.verifyExeBytesCertified_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyExeBytesCertified_run

/-- info: 'IxCC.Exe.Cert.exeKind_beq_eq_decide' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Exe.Cert.exeKind_beq_eq_decide

/-- info: 'IxCC.Check.run_params' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Check.run_params

/-- info: 'IxCC.Check.run_grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Check.run_grounded

/-- info: 'IxCC.Check.run_shaped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Check.run_shaped

/-- info: 'IxCC.Check.run_replayOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Check.run_replayOnly

/-- info: 'IxCC.Check.run_enforced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Check.run_enforced

/-- info: 'IxCC.Exe.Cert.verifyExeBytesCertified_enforced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyExeBytesCertified_enforced

/-! ## `IxCCCorrect.CliCompile` -/

/-- info: 'IxCC.Exe.Cert.verifyExeBytesCertified_grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyExeBytesCertified_grounded

/-- info: 'IxCC.Exe.Cert.verifyExeBytesCertified_grounded_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyExeBytesCertified_grounded_route

/-- info: 'IxCC.Shape.Codec.decode_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Shape.Codec.decode_encode

/-- info: 'IxCC.Exe.Cert.verifyExeBytesCertified_enforced_grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyExeBytesCertified_enforced_grounded

/-- info: 'IxCC.Correct.Embedded.shipped_of_grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Embedded.shipped_of_grounded

/-- info: 'IxCC.Correct.shipped_of_verifyExeBytesCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.shipped_of_verifyExeBytesCertified

/-- info: 'IxCC.Correct.CorrectTodayShippedNoWrongAt.neverUnspecified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.CorrectTodayShippedNoWrongAt.neverUnspecified

/-- info: 'IxCC.Correct.CorrectTodayShippedNoStuckAt.neverUnspecified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.CorrectTodayShippedNoStuckAt.neverUnspecified

/-- info: 'IxCC.Correct.compileCore_embedded_grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compileCore_embedded_grounded

/-- info: 'IxCC.Correct.compileCore_default_grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.compileCore_default_grounded

/-- info: 'IxCC.Correct.buildExecutable_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.buildExecutable_plain

/-! ## `IxCCCorrect.ShapedT` -/

/-- info: 'IxCC.Exe.Cert.verifyExeBytesCertified_shaped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyExeBytesCertified_shaped

/-- info: 'IxCC.Exe.Cert.verifyExeBytesCertified_shaped_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyExeBytesCertified_shaped_route

/-- info: 'IxCC.Correct.correctTodayShippedNoStuckAt_of_verifyExeBytesShapedT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctTodayShippedNoStuckAt_of_verifyExeBytesShapedT

/-- info: 'IxCC.Correct.shipped_of_verifyExeBytesCertified_shaped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.shipped_of_verifyExeBytesCertified_shaped

/-- info: 'IxCC.Correct.shipped_of_verifyExeBytesCertified_shaped_trapFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.shipped_of_verifyExeBytesCertified_shaped_trapFree

/-- info: 'IxCC.Correct.shipped_of_verifyExeBytesCertified_shaped_trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.shipped_of_verifyExeBytesCertified_shaped_trap


/-- info: 'IxCC.Correct.extResCanon_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.extResCanon_of_check

/-- info: 'IxCC.Correct.groundCheckExtRes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckExtRes_sound

/-- info: 'IxCC.Correct.checkGroundReplayExt_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayExt_object_sound

/-- info: 'IxCC.Correct.checkArtifactGroundedExt_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedExt_object_sound

/-- info: 'IxCC.Correct.checkArtifactGroundedExt_object_sound_rc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedExt_object_sound_rc

/-- info: 'IxCC.Correct.checkArtifactGroundedExt_ground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedExt_ground

/-- info: 'IxCC.Correct.checkArtifactGroundedExt_rc_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedExt_rc_object_sound

/-- info: 'IxCC.Correct.checkArtifactGroundedExt_rcOpt_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedExt_rcOpt_object_sound

/-! ## `IxCCCorrect.GroundArrayExt` -/

/-- info: 'IxCC.Correct.checkGroundReplayAExt_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayAExt_object_sound

/-- info: 'IxCC.Correct.checkArtifactGroundedAExt_rcOpt_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedAExt_rcOpt_object_sound

/-- info: 'IxCC.Correct.checkArtifactGroundedAExt_rc_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedAExt_rc_object_sound

/-! ## `IxCCCorrect.GroundObject` -/

/-- info: 'IxCC.Correct.checkArtifactGrounded_rcOpt_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGrounded_rcOpt_object_sound

/-- info: 'IxCC.Correct.checkArtifactGrounded_rc_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGrounded_rc_object_sound

/-- info: 'IxCC.Correct.checkArtifactGrounded_opt_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGrounded_opt_object_sound

/-- info: 'IxCC.Correct.checkArtifactGrounded_zero_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGrounded_zero_object_sound

/-- info: 'IxCC.Correct.checkGroundReplay_zero_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplay_zero_object_sound

/-- info: 'IxCC.Correct.checkGroundReplay_rc_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplay_rc_object_sound

/-! ## `IxCCCorrect.GroundObjectT` -/

/-- info: 'IxCC.Correct.checkArtifactGroundedT_rcOpt_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedT_rcOpt_object_sound

/-- info: 'IxCC.Correct.checkArtifactGroundedT_rc_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedT_rc_object_sound

/-- info: 'IxCC.Correct.checkArtifactGroundedT_opt_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedT_opt_object_sound

/-- info: 'IxCC.Correct.checkArtifactGroundedT_zero_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedT_zero_object_sound

/-- info: 'IxCC.Correct.checkGroundReplayT_zero_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayT_zero_object_sound

/-- info: 'IxCC.Correct.checkGroundReplayT_rc_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayT_rc_object_sound

/-! ## `IxCCCorrect.ExtRead` -/

/-- info: 'IxCC.Correct.groundCheckExtResR_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckExtResR_ok

/-- info: 'IxCC.Correct.groundCheckAExtResR_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckAExtResR_ok

/-- info: 'IxCC.Correct.ExtRead.kreadExt_of_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.ExtRead.kreadExt_of_view

/-! ## `IxCCCorrect.ExtShape` -/

/-- info: 'IxCC.Correct.ExtShape.foValExtRPB_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.ExtShape.foValExtRPB_exists

/-- info: 'IxCC.Correct.ExtShape.dataRes_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.ExtShape.dataRes_reads

/-! ## `IxCCCorrect.GroundExtDirect` -/

/-- info: 'IxCC.Correct.checkGroundReplayExt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayExt_direct

/-- info: 'IxCC.Correct.checkArtifactGroundedExt_rc_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedExt_rc_direct

/-- info: 'IxCC.Correct.checkArtifactGroundedExt_rcOpt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedExt_rcOpt_direct

/-- info: 'IxCC.Correct.checkGroundReplayAExt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayAExt_direct

/-- info: 'IxCC.Correct.checkArtifactGroundedAExt_rc_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedAExt_rc_direct

/-- info: 'IxCC.Correct.checkArtifactGroundedAExt_rcOpt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedAExt_rcOpt_direct

/-! ## `IxCCCorrect.GroundExtResW`, `IxCCCorrect.GroundExtDirectW` (word parameters) -/

/-- info: 'IxCC.Correct.groundCheckExtResW_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckExtResW_sound

/-- info: 'IxCC.Correct.checkGroundReplayExtW_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayExtW_direct

/-! ## `IxCCCorrect.GroundExtDirectArtW` (word parameters, artifact routes) -/

/-- info: 'IxCC.Correct.checkArtifactGroundedExtW_rc_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedExtW_rc_direct

/-- info: 'IxCC.Correct.checkArtifactGroundedExtW_rcOpt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedExtW_rcOpt_direct
/-- info: 'IxCC.Correct.GroundedNatAL.noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundedNatAL.noTrap

/-- info: 'IxCC.Correct.groundShapeCheckSrcAT_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundShapeCheckSrcAT_sound

/-- info: 'IxCC.Correct.groundShapeCheckSrcAT_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundShapeCheckSrcAT_noTrap

/-- info: 'IxCC.Correct.checkShapeZero_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkShapeZero_noTrap

/-- info: 'IxCC.Correct.checkShapeRc_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkShapeRc_noTrap

/-- info: 'IxCC.Correct.groundShapeCheckSrcATB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundShapeCheckSrcATB_sound

/-- info: 'IxCC.Correct.verifyExeBytesGroundedAT_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifyExeBytesGroundedAT_noTrap

/-- info: 'IxCC.Correct.groundShapeCheckStdinAT_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundShapeCheckStdinAT_noTrap

/-- info: 'IxCC.Correct.groundShapeCheckStdinATB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundShapeCheckStdinATB_sound

/-- info: 'IxCC.Correct.trapFreeStdin_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.trapFreeStdin_noTrap

/-- info: 'IxCC.Correct.GroundedNatALExt.noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundedNatALExt.noTrap

/-- info: 'IxCC.Correct.groundCheckAExtRes_soundW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckAExtRes_soundW

/-- info: 'IxCC.Correct.groundCheckAExtResT_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckAExtResT_noTrap

/-- info: 'IxCC.Correct.trapFreeAExt_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.trapFreeAExt_noTrap

/-- info: 'IxCC.Correct.checkArtifactGroundedAExt_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedAExt_noTrap

/-- info: 'IxCC.Correct.srcRun_trap_of_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.srcRun_trap_of_run

/-- info: 'IxCC.Exe.Cert.verifyExeBytesGroundedAT_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.verifyExeBytesGroundedAT_T

/-- info: 'IxCC.Correct.neverTraps_of_verifyExeBytesGrounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.neverTraps_of_verifyExeBytesGrounded

/-- info: 'IxCC.Correct.neverTraps_of_verifyExeBytesGroundedAT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.neverTraps_of_verifyExeBytesGroundedAT

/-- info: 'IxCC.Correct.neverTraps_of_verifyExeBytesGroundedBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.neverTraps_of_verifyExeBytesGroundedBytes

/-- info: 'IxCC.Correct.Ep1Bridge.verify_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.verify_sound

/-- info: 'IxCC.Correct.Ep1Bridge.indexedSubReadingB_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.indexedSubReadingB_eq

/-- info: 'IxCC.Correct.Ep1Bridge.verifyClosures_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.verifyClosures_sound

/-- info: 'IxCC.Correct.natLibEqns_of_front_ground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.natLibEqns_of_front_ground

/-- info: 'IxCC.Correct.natLibEqns_of_shapeT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.natLibEqns_of_shapeT

/-- info: 'IxCC.Correct.natLibEqns_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.natLibEqns_of_shape

/-- info: 'IxCC.Correct.cells_endToEnd_showsBig_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.cells_endToEnd_showsBig_of_shape

/-- info: 'IxCC.Correct.cells_opt_endToEnd_showsBig_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.cells_opt_endToEnd_showsBig_of_shape

/-- info: 'IxCC.Correct.cells_endToEnd_showsBig_of_shapeT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.cells_endToEnd_showsBig_of_shapeT

/-- info: 'IxCC.Correct.cells_opt_endToEnd_showsBig_of_shapeT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.cells_opt_endToEnd_showsBig_of_shapeT

/-- info: 'IxCC.Correct.cells_opt_endToEnd_agrees_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.cells_opt_endToEnd_agrees_of_shape

/-- info: 'IxCC.Correct.cells_opt_endToEnd_agrees_of_shapeT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.cells_opt_endToEnd_agrees_of_shapeT

/-- info: 'IxCC.Correct.verifyCellsOptExeBytes_core_sound_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifyCellsOptExeBytes_core_sound_of_shape

/-- info: 'IxCC.Correct.verifyCellsOptExeBytes_core_sound_of_shapeT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifyCellsOptExeBytes_core_sound_of_shapeT

/-- info: 'IxCC.Correct.verifyCellsOptTrailedExeBytes_sound_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifyCellsOptTrailedExeBytes_sound_of_shape

/-- info: 'IxCC.Correct.verifyCellsOptTrailedExeBytes_sound_of_shapeT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifyCellsOptTrailedExeBytes_sound_of_shapeT

/-- info: 'IxCC.Correct.cells_shipped_tier1_of_trailer_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.cells_shipped_tier1_of_trailer_transfer

/-- info: 'IxCC.Correct.cells_shipped_tier2_of_trailer_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.cells_shipped_tier2_of_trailer_kept

/-- info: 'IxCC.Correct.cellsGrounded_core_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.cellsGrounded_core_sound

/-- info: 'IxCC.Correct.cellsGrounded_shipped_sound_of_trailer_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.cellsGrounded_shipped_sound_of_trailer_kept

/-- info: 'IxCC.Exe.Cells.verifyCellsTrailedExeBytes_trailer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cells.verifyCellsTrailedExeBytes_trailer_sound

/-- info: 'IxCC.Exe.Cells.verifyCellsOptTrailedExeBytes_trailer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cells.verifyCellsOptTrailedExeBytes_trailer_sound

/-- info: 'IxCC.Correct.verifyCellsTrailedExeBytes_shipped_sound_of_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifyCellsTrailedExeBytes_shipped_sound_of_shape

/-- info: 'IxCC.Correct.verifyCellsOptTrailedExeBytes_shipped_sound_of_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifyCellsOptTrailedExeBytes_shipped_sound_of_shape

/-- info: 'IxCC.Correct.verifyCellsOptTrailedExeBytes_shipped_sound_of_shapeT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifyCellsOptTrailedExeBytes_shipped_sound_of_shapeT

/-- info: 'IxCC.Correct.cellsGrounded_shipped_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.cellsGrounded_shipped_sound

/-- info: 'IxCC.Correct.cellsGrounded_shipped_sound_shapeT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.cellsGrounded_shipped_sound_shapeT

/-- info: 'IxCC.Correct.groundNatEntriesT_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundNatEntriesT_noTrap

/-- info: 'IxCC.Correct.groundNatEntriesTB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundNatEntriesTB_sound

/-- info: 'IxCC.Correct.cells_shipped_tier1_of_trailer_transferS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.cells_shipped_tier1_of_trailer_transferS

/-- info: 'IxCC.Correct.cellsGrounded_shipped_sound_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.cellsGrounded_shipped_sound_unconditional

/-- info: 'IxCC.Correct.verifyCellsExeBytesGroundedBytes_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifyCellsExeBytesGroundedBytes_noTrap

/-- info: 'IxCC.Correct.correctCellsGroundedShippedStdin_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctCellsGroundedShippedStdin_reading

/-- info: 'IxCC.Correct.correctCellsGroundedShippedStdin_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctCellsGroundedShippedStdin_unconditional

/-- info: 'IxCC.Correct.Ep1Bridge.verifyCells_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.verifyCells_sound

/-- info: 'IxCC.Correct.Ep1Bridge.verifyUnified_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Ep1Bridge.verifyUnified_sound

/-- info: 'IxCC.Correct.checkGroundReplayCellsExt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayCellsExt_direct

/-- info: 'IxCC.Correct.checkGroundReplayCellsExt_opt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayCellsExt_opt_direct

/-- info: 'IxCC.Correct.checkGroundReplayCellsAExt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayCellsAExt_direct

/-- info: 'IxCC.Correct.checkGroundReplayCellsAExt_opt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayCellsAExt_opt_direct

/-- info: 'IxCC.Correct.checkGroundReplayCellsAStr_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayCellsAStr_direct

/-- info: 'IxCC.Correct.checkGroundReplayCellsAStr_opt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayCellsAStr_opt_direct

/-- info: 'IxCC.Correct.checkGroundReplayCellsExtW_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayCellsExtW_direct

/-- info: 'IxCC.Correct.checkGroundReplayCellsExtW_opt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayCellsExtW_opt_direct
