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
  ("HEq", 179_696_120),
  ("HEq.rec", 183_679_141),
  ("Eq.rec", 182_384_399),
  ("Nat", 179_494_373),
  ("Nat.add", 215_037_943),
  ("Nat.add_comm", 329_729_705),
  ("Nat.decEq", 379_559_628),
  ("Nat.decLe", 712_212_634),
  ("Nat.sub_le_of_le_add", 1_485_996_127),
  ("Nat.shiftRight_succ", 293_391_824),
  ("Trans.mk", 187_163_884),
  ("Array.append_assoc", 7_809_325_913),
  ("Vector.append", 7_970_293_885),
  ("IxVMPrim.nat_add_lit", 208_457_368),
  ("IxVMPrim.nat_sub_lit", 208_464_346),
  ("IxVMPrim.nat_mul_lit", 192_083_384),
  ("IxVMPrim.nat_mul_big", 191_342_074),
  ("IxVMPrim.nat_div_lit", 194_295_334),
  ("IxVMPrim.nat_mod_lit", 194_478_657),
  ("IxVMPrim.nat_succ_lit", 190_400_418),
  ("IxVMPrim.nat_pred_lit", 191_973_448),
  ("IxVMPrim.nat_gcd_lit", 192_352_691),
  ("IxVMPrim.nat_land_lit", 191_035_374),
  ("IxVMPrim.nat_lor_lit", 191_688_360),
  ("IxVMPrim.nat_xor_lit", 192_289_679),
  ("IxVMPrim.nat_shl_lit", 192_404_426),
  ("IxVMPrim.nat_shr_lit", 192_475_677),
  ("IxVMPrim.nat_pow_big", 239_810_640),
  ("IxVMPrim.nat_beq_lit", 192_388_510),
  ("IxVMPrim.nat_ble_lit", 193_065_884),
  ("IxVMPrim.nat_cases_big", 207_195_816),
  ("IxVMPrim.nat_dec_le", 236_677_643),
  ("IxVMPrim.nat_dec_lt", 243_134_730),
  ("IxVMPrim.nat_dec_eq", 219_425_104),
  ("IxVMPrim.str_size_lit", 1_826_866_185),
  ("IxVMPrim.bv_to_nat_lit", 1_564_996_416),
  ("IxVMInd.Even", 323_520_135),
  ("IxVMInd.Odd", 323_520_135),
  ("IxVMInd.Even.rec", 323_927_469),
  ("IxVMInd.Odd.rec", 323_927_469),
  ("IxVMInd.IdxTeleN.rec", 317_053_946),
  ("IxVMInd.IdxTeleB.rec", 317_053_946),
  ("IxVMInd.SoloA.rec", 276_955_145),
  ("IxVMInd.SoloB.rec", 276_955_145),
  ("IxVMInd.Tree", 405_938_713),
  ("IxVMInd.Tree.rec", 406_301_962),
  ("IxVMInd.DedupM", 481_109_948),
  ("IxVMInd.DedupM.rec", 481_488_960),
  ("IxVMInd.DepthM", 490_411_820),
  ("IxVMInd.DepthM.rec", 490_735_801),
  ("String.Internal.append", 1_836_804_169),
  ("Lean.Syntax.rec", 833_934_274),
  ("IxVMInd.AuxTie", 804_554_457),
  ("IxVMInd.AuxTie.rec", 805_220_529),
  ("IxVMInd.HiddenIdx", 180_446_955),
  ("IxVMInd.HiddenIdx.rec", 183_636_078),
  ("IxVMInd.NestParIdx.rec", 601_793_254),
  ("IxVMInd.NestListIdx.rec", 563_706_047),
  ("IxVMInd.NestRefl.rec", 444_064_797),
  ("IxVMInd.NestReflOpt.rec", 393_845_113),
  ("IxVMInd.thmMajorUse", 481_534_864),
  ("IxVMInd.partialKRec", 194_224_287),
  ("IxVMInd.deepRebase", 234_282_999),
  ("String.Slice.Pattern.Model.NoPrefixPatternModel.rec", 1_851_927_853),
  ("Lean.Widget.TaggedText.rec", 968_703_369),
  ("Lean.Doc.Part.rec", 9_118_036_426),
  ("Lean.Doc.Block.rec", 7_711_259_932),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup1.A", 788_272_370),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup1.A.rec", 788_968_796),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup1.A.rec_1", 788_964_480),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup1.A.rec_2", 788_964_480),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup2.A.rec_1", 486_947_919),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedupMixed.M", 701_095_355),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedupMixed.M.rec", 701_634_589),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedupMixed.M.rec_1", 701_634_589),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedupMixed.M.rec_2", 701_634_589),
  ("strOfListFoldSize", 199_190_351),
  ("strOfListFoldSizeAscii", 199_176_352),
  ("IxVMPrim.lazy_ble_offset", 211_573_613),
  ("IxVMPrim.lazy_unit_cast", 324_161_089),
  ("IxVMPrim.sizeof_unit", 202_367_731),
  ("IxVMPerf.let_continuations", 354_998_087),
  ("IxVMPerf.mul_row", 305_266_057),
  ("IxVMPerf.context_tower", 615_108_175),
  ("IxVMPerf.mul_wide", 235_863_756)]

/-- Claims that validate the roles their proofs use (validator 3), one per
cost class: no operation, structural operations, `div`/`mod`/shifts, and
`gcd`/`land`/`lor`/`xor`. -/
def validatingCheckEntries : List (String × Nat) := [
  ("IxVMPrim.nat_succ_lit", 195_852_848),
  ("IxVMPrim.nat_mul_lit", 260_252_071),
  ("IxVMPrim.nat_div_lit", 1_565_448_911),
  ("IxVMPrim.nat_land_lit", 4_761_401_251)]

/-- Constants of `Tests.Ix.Kernel.EntryCaseDefs`, loaded at run time (some of
its blocks are declared through Lean's kernel, which the fixtures module
cannot export), with claims that assume their binding. -/
def entryCheckEntries : List (String × Nat) := [
  ("Tests.Ix.Kernel.EntryCaseDefs.BD1.rec", 424_261_183),
  ("Tests.Ix.Kernel.EntryCaseDefs.BD2.rec", 425_371_158),
  ("Tests.Ix.Kernel.EntryCaseDefs.EA.rec", 595_701_314)]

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
             accept := true, expectedFftCost := some 78_307_582_176, witness := witness }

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
    return { c with expectedFftCost := some 261_845_140_585 }
  let shard ← shardCase env
  let fenv ← getCompileEnv #[`Tests.Ix.Kernel.EntryCaseDefs]
  let fixEnv ← loadSharedIxonEnv (entryCheckEntries.map (nameOfString ∘ Prod.fst)).toArray fenv
  let entry := entryCheckEntries.map fun (n, cost) => fun u => do
    let c ← kernelCheckCase fixEnv (nameOfString n) true u
    return { c with expectedFftCost := some cost }
  runCases "ixvm-kernel-checks" (assumed ++ validating ++ entry ++ [binding, shard]).toArray

end Tests.Ix.IxVM

end
