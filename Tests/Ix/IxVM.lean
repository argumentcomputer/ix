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
  ("HEq", 179_694_771),
  ("HEq.rec", 183_680_008),
  ("Eq.rec", 182_384_979),
  ("Nat", 179_493_094),
  ("Nat.add", 215_041_189),
  ("Nat.add_comm", 329_734_944),
  ("Nat.decEq", 379_560_013),
  ("Nat.decLe", 712_224_485),
  ("Nat.sub_le_of_le_add", 1_486_011_552),
  ("Nat.shiftRight_succ", 293_396_066),
  ("Trans.mk", 187_174_614),
  ("Array.append_assoc", 7_809_452_762),
  ("Vector.append", 7_970_426_552),
  ("IxVMPrim.nat_add_lit", 208_459_704),
  ("IxVMPrim.nat_sub_lit", 208_466_683),
  ("IxVMPrim.nat_mul_lit", 192_082_938),
  ("IxVMPrim.nat_mul_big", 191_341_629),
  ("IxVMPrim.nat_div_lit", 194_295_159),
  ("IxVMPrim.nat_mod_lit", 194_478_482),
  ("IxVMPrim.nat_succ_lit", 190_401_428),
  ("IxVMPrim.nat_pred_lit", 191_974_472),
  ("IxVMPrim.nat_gcd_lit", 192_353_053),
  ("IxVMPrim.nat_land_lit", 191_026_108),
  ("IxVMPrim.nat_lor_lit", 191_687_858),
  ("IxVMPrim.nat_xor_lit", 192_289_177),
  ("IxVMPrim.nat_shl_lit", 192_401_428),
  ("IxVMPrim.nat_shr_lit", 192_472_679),
  ("IxVMPrim.nat_pow_big", 239_821_965),
  ("IxVMPrim.nat_beq_lit", 192_388_049),
  ("IxVMPrim.nat_ble_lit", 193_065_423),
  ("IxVMPrim.nat_cases_big", 207_198_316),
  ("IxVMPrim.nat_dec_le", 236_680_350),
  ("IxVMPrim.nat_dec_lt", 243_138_503),
  ("IxVMPrim.nat_dec_eq", 219_426_284),
  ("IxVMPrim.str_size_lit", 1_826_893_095),
  ("IxVMPrim.bv_to_nat_lit", 1_565_022_903),
  ("IxVMInd.Even", 323_535_090),
  ("IxVMInd.Odd", 323_535_090),
  ("IxVMInd.Even.rec", 323_942_424),
  ("IxVMInd.Odd.rec", 323_942_424),
  ("IxVMInd.IdxTeleN.rec", 317_069_175),
  ("IxVMInd.IdxTeleB.rec", 317_069_175),
  ("IxVMInd.SoloA.rec", 276_969_327),
  ("IxVMInd.SoloB.rec", 276_969_327),
  ("IxVMInd.Tree", 405_959_006),
  ("IxVMInd.Tree.rec", 406_322_255),
  ("IxVMInd.DedupM", 481_135_363),
  ("IxVMInd.DedupM.rec", 481_514_374),
  ("IxVMInd.DepthM", 490_437_905),
  ("IxVMInd.DepthM.rec", 490_761_886),
  ("String.Internal.append", 1_836_834_082),
  ("Lean.Syntax.rec", 833_968_285),
  ("IxVMInd.AuxTie", 804_596_569),
  ("IxVMInd.AuxTie.rec", 805_262_641),
  ("IxVMInd.HiddenIdx", 180_446_703),
  ("IxVMInd.HiddenIdx.rec", 183_637_862),
  ("IxVMInd.NestParIdx.rec", 601_822_292),
  ("IxVMInd.NestListIdx.rec", 563_733_065),
  ("IxVMInd.NestRefl.rec", 444_084_936),
  ("IxVMInd.NestReflOpt.rec", 393_865_323),
  ("IxVMInd.thmMajorUse", 481_554_591),
  ("IxVMInd.partialKRec", 194_226_641),
  ("IxVMInd.deepRebase", 234_286_985),
  ("String.Slice.Pattern.Model.NoPrefixPatternModel.rec", 1_851_958_131),
  ("Lean.Widget.TaggedText.rec", 968_747_363),
  ("Lean.Doc.Part.rec", 9_118_315_195),
  ("Lean.Doc.Block.rec", 7_711_473_642),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup1.A", 788_305_669),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup1.A.rec", 789_002_095),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup1.A.rec_1", 788_997_779),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup1.A.rec_2", 788_997_779),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup2.A.rec_1", 486_972_584),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedupMixed.M", 701_124_667),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedupMixed.M.rec", 701_663_901),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedupMixed.M.rec_1", 701_663_901),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedupMixed.M.rec_2", 701_663_901),
  ("strOfListFoldSize", 199_188_081),
  ("strOfListFoldSizeAscii", 199_174_082),
  ("IxVMPrim.lazy_ble_offset", 211_575_592),
  ("IxVMPrim.lazy_unit_cast", 324_160_874),
  ("IxVMPrim.sizeof_unit", 202_372_026),
  ("IxVMPerf.let_continuations", 354_996_655),
  ("IxVMPerf.mul_row", 305_265_611),
  ("IxVMPerf.context_tower", 615_107_789),
  ("IxVMPerf.mul_wide", 235_862_366)]

/-- Claims that validate the roles their proofs use (validator 3), one per
cost class: no operation, structural operations, `div`/`mod`/shifts, and
`gcd`/`land`/`lor`/`xor`. -/
def validatingCheckEntries : List (String × Nat) := [
  ("IxVMPrim.nat_succ_lit", 195_836_190),
  ("IxVMPrim.nat_mul_lit", 260_191_209),
  ("IxVMPrim.nat_div_lit", 1_565_052_266),
  ("IxVMPrim.nat_land_lit", 4_760_063_844)]

/-- Constants of `Tests.Ix.Kernel.EntryCaseDefs`, loaded at run time (some of
its blocks are declared through Lean's kernel, which the fixtures module
cannot export), with claims that assume their binding. -/
def entryCheckEntries : List (String × Nat) := [
  ("Tests.Ix.Kernel.EntryCaseDefs.BD1.rec", 424_281_323),
  ("Tests.Ix.Kernel.EntryCaseDefs.BD2.rec", 425_391_855),
  ("Tests.Ix.Kernel.EntryCaseDefs.EA.rec", 595_733_310)]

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
             accept := true, expectedFftCost := some 78_299_636_195, witness := witness }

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
    return { c with expectedFftCost := some 261_830_753_298 }
  let shard ← shardCase env
  let fenv ← getCompileEnv #[`Tests.Ix.Kernel.EntryCaseDefs]
  let fixEnv ← loadSharedIxonEnv (entryCheckEntries.map (nameOfString ∘ Prod.fst)).toArray fenv
  let entry := entryCheckEntries.map fun (n, cost) => fun u => do
    let c ← kernelCheckCase fixEnv (nameOfString n) true u
    return { c with expectedFftCost := some cost }
  runCases "ixvm-kernel-checks" (assumed ++ validating ++ entry ++ [binding, shard]).toArray

end Tests.Ix.IxVM

end
