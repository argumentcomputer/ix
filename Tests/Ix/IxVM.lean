module

public import Ix.Meta
public import Tests.Ix.IxVM.Harness
public import Tests.Ix.IxVMFixtures

/-! # Kernel verdicts on compiled Lean constants

Every constant here is well-typed, and the IxVM program must accept a `Check`
claim on it: a transitive check of its closure (`run_check_transitive`, which
walks the block-level reference graph without an assumption tree). The
constants are the primitive reductions of `IxVMPrim`, the performance shapes of
`IxVMPerf`, the inductive shapes of `IxVMInd` (`Tests.Ix.IxVMFixtures`), the
compiler's mutual and auxiliary shapes (`Tests.Ix.Compile.Mutual`), the string
reductions (`Tests.Ix.Kernel.StringReduction`) and closures from `Init`.
Each pins a regression that once rejected it; the comments in
`Tests.Ix.IxVMFixtures` name them. Every one is in Lean's logic: a claim on an
unsafe or partial constant (`IxVMInd.UnsafeSquash`, an `_unsafe_rec`
companion) is refused at its seed (`ixvm-claim-safety`).

The claims assume their role binding (validator 4), as an aggregate's claims
do; `validatingCheckEntries` validate the roles their proofs use (validator
3), one per cost class, and the binding claim validates every role of the
default table once.

The FFT pins are exact rounded costs, not budgets. They use unpadded row
counts and the current backend's grouped circuit widths, quotient degrees,
and fixed-table heights. Both regressions and improvements require an
explicit pin update; no proving or witness-matrix allocation is needed.
-/

public section

namespace Tests.Ix.IxVM

open IxVM.ClaimHarness

private def nameOfString (str : String) : Lean.Name :=
  str.splitOn "." |>.foldl (init := .anonymous) fun acc s =>
    match s.toNat? with
    | some n => .mkNum acc n
    | none => .mkStr acc s

/-- The constants whose claims assume their binding. -/
def kernelCheckEntries : List (String × Nat) := [
  ("HEq", 178_272_087),
  ("HEq.rec", 182_132_818),
  ("Eq.rec", 180_871_475),
  ("Nat", 178_085_435),
  ("Nat.add", 212_675_019),
  ("Nat.add_comm", 323_889_409),
  ("Nat.decEq", 373_412_010),
  ("Nat.decLe", 696_229_664),
  ("Nat.sub_le_of_le_add", 1_450_032_316),
  ("Nat.shiftRight_succ", 288_563_382),
  ("Trans.mk", 185_575_851),
  ("Array.append_assoc", 6_936_722_588),
  ("Vector.append", 7_091_038_035),
  ("IxVMPrim.nat_add_lit", 206_296_929),
  ("IxVMPrim.nat_sub_lit", 206_304_593),
  ("IxVMPrim.nat_mul_lit", 190_344_016),
  ("IxVMPrim.nat_mul_big", 189_620_477),
  ("IxVMPrim.nat_div_lit", 192_498_757),
  ("IxVMPrim.nat_mod_lit", 192_671_363),
  ("IxVMPrim.nat_succ_lit", 188_708_361),
  ("IxVMPrim.nat_pred_lit", 190_238_182),
  ("IxVMPrim.nat_gcd_lit", 190_612_314),
  ("IxVMPrim.nat_land_lit", 189_307_934),
  ("IxVMPrim.nat_lor_lit", 189_958_510),
  ("IxVMPrim.nat_xor_lit", 190_540_253),
  ("IxVMPrim.nat_shl_lit", 190_661_772),
  ("IxVMPrim.nat_shr_lit", 190_729_867),
  ("IxVMPrim.nat_pow_big", 237_492_671),
  ("IxVMPrim.nat_beq_lit", 190_642_585),
  ("IxVMPrim.nat_ble_lit", 191_300_285),
  ("IxVMPrim.nat_cases_big", 205_019_772),
  ("IxVMPrim.nat_dec_le", 233_736_324),
  ("IxVMPrim.nat_dec_lt", 239_975_363),
  ("IxVMPrim.nat_dec_eq", 216_930_162),
  ("IxVMPrim.str_size_lit", 1_781_120_373),
  ("IxVMPrim.bv_to_nat_lit", 1_525_944_813),
  ("IxVMInd.Even", 207_545_559),
  ("IxVMInd.Odd", 207_545_559),
  ("IxVMInd.Even.rec", 221_973_147),
  ("IxVMInd.Odd.rec", 221_973_147),
  ("IxVMInd.IdxTeleN.rec", 207_736_633),
  ("IxVMInd.IdxTeleB.rec", 207_736_633),
  ("IxVMInd.SoloA.rec", 202_282_910),
  ("IxVMInd.SoloB.rec", 202_282_910),
  ("IxVMInd.Tree", 182_248_070),
  ("IxVMInd.Tree.rec", 192_659_129),
  ("IxVMInd.DedupM", 185_156_194),
  ("IxVMInd.DedupM.rec", 199_989_786),
  ("IxVMInd.DepthM", 183_511_962),
  ("IxVMInd.DepthM.rec", 194_729_612),
  ("String.Internal.append", 1_790_823_121),
  ("Lean.Syntax.rec", 243_574_641),
  ("IxVMInd.AuxTie", 195_590_487),
  ("IxVMInd.AuxTie.rec", 233_366_818),
  ("IxVMInd.HiddenIdx", 179_014_215),
  ("IxVMInd.HiddenIdx.rec", 182_103_388),
  ("IxVMInd.NestParIdx.rec", 203_057_358),
  ("IxVMInd.NestListIdx.rec", 202_641_481),
  ("IxVMInd.NestRefl.rec", 198_516_898),
  ("IxVMInd.NestReflOpt.rec", 196_635_610),
  ("IxVMInd.thmMajorUse", 472_161_130),
  ("IxVMInd.partialKRec", 192_392_942),
  ("IxVMInd.deepRebase", 231_502_798),
  ("String.Slice.Pattern.Model.NoPrefixPatternModel.rec", 1_805_452_764),
  ("Lean.Widget.TaggedText.rec", 220_493_455),
  ("Lean.Doc.Part.rec", 291_071_635),
  ("Lean.Doc.Block.rec", 483_480_755),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup1.A", 186_518_708),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup1.A.rec", 223_279_858),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup1.A.rec_1", 223_279_858),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup1.A.rec_2", 223_279_858),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup2.A.rec_1", 202_002_525),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedupMixed.M", 185_111_652),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedupMixed.M.rec", 212_963_172),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedupMixed.M.rec_1", 212_963_172),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedupMixed.M.rec_2", 212_963_172),
  ("strOfListFoldSize", 197_310_670),
  ("strOfListFoldSizeAscii", 197_296_671),
  ("IxVMPrim.lazy_ble_offset", 209_291_366),
  ("IxVMPrim.lazy_unit_cast", 318_882_331),
  ("IxVMPrim.sizeof_unit", 200_363_046),
  ("IxVMPerf.let_continuations", 356_531_837),
  ("IxVMPerf.mul_row", 302_245_761),
  ("IxVMPerf.context_tower", 605_995_326),
  ("IxVMPerf.mul_wide", 233_451_016)]

/-- Claims that validate the roles their proofs use (validator 3), one per
cost class: no operation, structural operations, `div`/`mod`/shifts, and
`gcd`/`land`/`lor`/`xor`. -/
def validatingCheckEntries : List (String × Nat) := [
  ("IxVMPrim.nat_succ_lit", 193_994_337),
  ("IxVMPrim.nat_mul_lit", 256_510_632),
  ("IxVMPrim.nat_div_lit", 1_525_420_457),
  ("IxVMPrim.nat_land_lit", 4_626_815_208)]

/-- Constants of `Tests.Ix.Kernel.EntryCaseDefs`, loaded at run time (some of
its blocks are declared through Lean's kernel, which the fixtures module
cannot export), with claims that assume their binding. -/
def entryCheckEntries : List (String × Nat) := [
  ("Tests.Ix.Kernel.EntryCaseDefs.BD1.rec", 197_104_126),
  ("Tests.Ix.Kernel.EntryCaseDefs.BD2.rec", 196_461_534),
  ("Tests.Ix.Kernel.EntryCaseDefs.EA.rec", 216_133_782)]

/-- A `Check` claim on `name` over `ixonEnv`. -/
def kernelCheckCase (ixonEnv : Ixon.Env) (name : Lean.Name) (assumeBinding : Bool) :
    Builder := fun _ => do
  let some target := ixonEnv.getAddr? (Ix.Name.fromLeanName name)
    | throw s!"{name} is not in the Ixon environment"
  let ctx ← Ix.ClaimContext.ofEnv ixonEnv assumeBinding
  let label := if assumeBinding then s!"check {name}"
    else s!"check {name}, validating its binding"
  Case.ofClaim label ixonEnv (.check ctx target none)

/-! ## Shard pipeline

`ix prove` checks a large environment in shards: `CheckEnv` claims over owned
block groups whose assumptions are the thin frontier of references leaving the
group (`buildShardCheckEnvWitness`, the witness `Ix.Shard.Check` builds). The
shard here is the `String`/`Char` subsystem of the closure of
`ByteArray.utf8DecodeChar?_utf8EncodeChar_append`: owned constants in the
dozens, a closure in the thousands, a frontier in the hundreds. -/

/-- Group key for shard partitioning: projection wrappers group with their
block, everything else is its own group, so an owned set is walk-closed at
both block and wrapper granularity. -/
private def shardGroupOf (a : Address) (ci : Ixon.ConstantInfo) : Address :=
  match ci with
  | .iPrj p | .cPrj p | .rPrj p | .dPrj p => p.block
  | _ => a

/-- Root namespace component of an Ixon name (`String.utf8ByteSize` →
`"String"`). -/
private partial def ixNameRoot : Ix.Name → Option String
  | .str (.anonymous _) s _ => some s
  | .str p _ _ => ixNameRoot p
  | .num p _ _ => ixNameRoot p
  | .anonymous _ => none

/-- The shard case. The target missing from the environment fails rather than
skips, so that a toolchain bump that renames it cannot turn the case into a
pass; so does a partition that selects nothing to own. -/
def shardCase (env : Lean.Environment) : IO Builder := do
  let base : Lean.Name :=
    .str (.str .anonymous "ByteArray") "utf8DecodeChar?_utf8EncodeChar_append"
  unless env.constants.contains base do
    throw (IO.userError s!"{base} is not in the environment")
  let ixonEnv ← loadIxonEnv base env
  let mut groups : Std.HashMap Address (Array Address) := {}
  let mut ownedGroups : Std.HashSet Address := {}
  for (a, lc) in ixonEnv.consts do
    if let some c := lc.get? then
      let k := shardGroupOf a c.info
      groups := groups.insert k ((groups.getD k #[]).push a)
      if let some n := ixonEnv.addrToName[a]? then
        if ixNameRoot n == some "String" || ixNameRoot n == some "Char" then
          ownedGroups := ownedGroups.insert k
  let mut owned : Array Address := #[]
  for k in ownedGroups.toArray do owned := owned ++ groups.getD k #[]
  if owned.isEmpty then
    throw (IO.userError "the shard partition selected no owned constants")
  return fun _ => do
    let (_, witness) ← buildShardCheckEnvWitness ixonEnv owned
    return { label := s!"shard CheckEnv of {owned.size} String/Char constants of {base}'s closure",
             accept := true, expectedFftCost := some 75_286_613_015, witness := witness }

/-- The verdict suite: every listed constant accepted, the binding claim of the
default table, and a shard of the shard pipeline. A listed constant missing
from the environment (a toolchain bump that renamed it) is a failure, not a
skip. -/
def kernelChecks (env : Lean.Environment) : IO UInt32 := do
  let names := (kernelCheckEntries ++ validatingCheckEntries).map (nameOfString ∘ Prod.fst)
  let missing := names.filter (!env.constants.contains ·)
  unless missing.isEmpty do
    IO.eprintln s!"[ixvm-kernel-checks] not in the environment: {missing}"
    return 1
  let started ← IO.monoMsNow
  let ixonEnv ← loadSharedIxonEnv names.toArray env
  IO.println s!"[ixvm-kernel-checks] compiled the closures in {(← IO.monoMsNow) - started} ms"
  let assumed := kernelCheckEntries.map fun (n, cost) => fun u => do
    let c ← kernelCheckCase ixonEnv (nameOfString n) true u
    return { c with expectedFftCost := some cost }
  let validating := validatingCheckEntries.map fun (n, cost) => fun u => do
    let c ← kernelCheckCase ixonEnv (nameOfString n) false u
    return { c with expectedFftCost := some cost }
  let binding : Builder := fun _ => do
    let ctx ← Ix.ClaimContext.ofEnv ixonEnv
    let c ← Case.ofClaim "binding claim for the default table" ixonEnv (.binding ctx.spec ctx.binding)
    return { c with expectedFftCost := some 253_202_264_338 }
  let shard ← shardCase env
  let fenv ← getCompileEnv #[`Tests.Ix.Kernel.EntryCaseDefs]
  let fixEnv ← loadSharedIxonEnv (entryCheckEntries.map (nameOfString ∘ Prod.fst)).toArray fenv
  let entry := entryCheckEntries.map fun (n, cost) => fun u => do
    let c ← kernelCheckCase fixEnv (nameOfString n) true u
    return { c with expectedFftCost := some cost }
  runCases "ixvm-kernel-checks" (assumed ++ validating ++ entry ++ [binding, shard]).toArray

end Tests.Ix.IxVM

end
