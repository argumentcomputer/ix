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
  ("HEq", 178_285_904),
  ("HEq.rec", 182_154_978),
  ("Eq.rec", 180_889_652),
  ("Nat", 178_098_150),
  ("Nat.add", 212_709_263),
  ("Nat.add_comm", 323_995_457),
  ("Nat.decEq", 373_505_819),
  ("Nat.decLe", 696_516_843),
  ("Nat.sub_le_of_le_add", 1_450_503_020),
  ("Nat.shiftRight_succ", 288_659_572),
  ("Trans.mk", 185_595_418),
  ("Array.append_assoc", 7_640_999_701),
  ("Vector.append", 7_796_707_560),
  ("IxVMPrim.nat_add_lit", 206_347_702),
  ("IxVMPrim.nat_sub_lit", 206_354_979),
  ("IxVMPrim.nat_mul_lit", 190_364_068),
  ("IxVMPrim.nat_mul_big", 189_640_373),
  ("IxVMPrim.nat_div_lit", 192_520_269),
  ("IxVMPrim.nat_mod_lit", 192_692_875),
  ("IxVMPrim.nat_succ_lit", 188_728_994),
  ("IxVMPrim.nat_pred_lit", 190_258_144),
  ("IxVMPrim.nat_gcd_lit", 190_634_348),
  ("IxVMPrim.nat_land_lit", 189_327_862),
  ("IxVMPrim.nat_lor_lit", 189_978_562),
  ("IxVMPrim.nat_xor_lit", 190_560_304),
  ("IxVMPrim.nat_shl_lit", 190_683_897),
  ("IxVMPrim.nat_shr_lit", 190_752_993),
  ("IxVMPrim.nat_pow_big", 237_570_243),
  ("IxVMPrim.nat_beq_lit", 190_665_049),
  ("IxVMPrim.nat_ble_lit", 191_322_902),
  ("IxVMPrim.nat_cases_big", 205_056_283),
  ("IxVMPrim.nat_dec_le", 233_791_075),
  ("IxVMPrim.nat_dec_lt", 240_045_247),
  ("IxVMPrim.nat_dec_eq", 216_977_373),
  ("IxVMPrim.str_size_lit", 1_781_875_246),
  ("IxVMPrim.bv_to_nat_lit", 1_526_529_418),
  ("IxVMInd.Even", 317_948_032),
  ("IxVMInd.Odd", 317_948_032),
  ("IxVMInd.Even.rec", 318_352_663),
  ("IxVMInd.Odd.rec", 318_352_663),
  ("IxVMInd.IdxTeleN.rec", 311_834_255),
  ("IxVMInd.IdxTeleB.rec", 311_834_255),
  ("IxVMInd.SoloA.rec", 272_694_450),
  ("IxVMInd.SoloB.rec", 272_694_450),
  ("IxVMInd.Tree", 397_618_910),
  ("IxVMInd.Tree.rec", 397_979_184),
  ("IxVMInd.DedupM", 470_503_912),
  ("IxVMInd.DedupM.rec", 470_879_176),
  ("IxVMInd.DepthM", 480_715_212),
  ("IxVMInd.DepthM.rec", 481_036_382),
  ("String.Internal.append", 1_791_586_967),
  ("Lean.Syntax.rec", 813_809_184),
  ("IxVMInd.AuxTie", 785_812_173),
  ("IxVMInd.AuxTie.rec", 786_471_363),
  ("IxVMInd.HiddenIdx", 179_026_268),
  ("IxVMInd.HiddenIdx.rec", 182_121_909),
  ("IxVMInd.NestParIdx.rec", 587_994_447),
  ("IxVMInd.NestListIdx.rec", 551_187_715),
  ("IxVMInd.NestRefl.rec", 434_743_637),
  ("IxVMInd.NestReflOpt.rec", 385_734_711),
  ("IxVMInd.thmMajorUse", 472_376_489),
  ("IxVMInd.partialKRec", 192_418_025),
  ("IxVMInd.deepRebase", 231_563_207),
  ("String.Slice.Pattern.Model.NoPrefixPatternModel.rec", 1_806_261_758),
  ("Lean.Widget.TaggedText.rec", 945_454_464),
  ("Lean.Doc.Part.rec", 8_953_195_522),
  ("Lean.Doc.Block.rec", 7_580_425_894),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup1.A", 771_051_587),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup1.A.rec", 771_742_604),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup1.A.rec_1", 771_738_288),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup1.A.rec_2", 771_738_288),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedup2.A.rec_1", 476_441_763),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedupMixed.M", 685_125_240),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedupMixed.M.rec", 685_660_276),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedupMixed.M.rec_1", 685_660_276),
  ("_private.Tests.Ix.Compile.Mutual.0.Tests.Ix.Compile.Mutual.AuxDedupMixed.M.rec_2", 685_660_276),
  ("strOfListFoldSize", 197_334_031),
  ("strOfListFoldSizeAscii", 197_320_032),
  ("IxVMPrim.lazy_ble_offset", 209_342_060),
  ("IxVMPrim.lazy_unit_cast", 319_007_328),
  ("IxVMPrim.sizeof_unit", 200_403_139),
  ("IxVMPerf.let_continuations", 356_538_745),
  ("IxVMPerf.mul_row", 302_269_612),
  ("IxVMPerf.context_tower", 606_017_152),
  ("IxVMPerf.mul_wide", 233_843_374)]

/-- Claims that validate the roles their proofs use (validator 3), one per
cost class: no operation, structural operations, `div`/`mod`/shifts, and
`gcd`/`land`/`lor`/`xor`. -/
def validatingCheckEntries : List (String × Nat) := [
  ("IxVMPrim.nat_succ_lit", 194_029_553),
  ("IxVMPrim.nat_mul_lit", 256_592_525),
  ("IxVMPrim.nat_div_lit", 1_526_056_623),
  ("IxVMPrim.nat_land_lit", 4_628_420_019)]

/-- Constants of `Tests.Ix.Kernel.EntryCaseDefs`, loaded at run time (some of
its blocks are declared through Lean's kernel, which the fixtures module
cannot export), with claims that assume their binding. -/
def entryCheckEntries : List (String × Nat) := [
  ("Tests.Ix.Kernel.EntryCaseDefs.BD1.rec", 415_648_319),
  ("Tests.Ix.Kernel.EntryCaseDefs.BD2.rec", 416_609_773),
  ("Tests.Ix.Kernel.EntryCaseDefs.EA.rec", 581_974_461)]

/-- A `Check` claim on `name` over `ixonEnv`. -/
def kernelCheckCase (ixonEnv : Ixon.Env) (name : Lean.Name) (assumeBinding : Bool) :
    Builder := fun form => do
  let some target := ixonEnv.getAddr? (Ix.Name.fromLeanName name)
    | throw s!"{name} is not in the Ixon environment"
  let ctx ← Ix.ClaimContext.ofEnv ixonEnv assumeBinding
  let label := if assumeBinding then s!"check {name}"
    else s!"check {name}, validating its binding"
  Case.ofClaim (form := form) label ixonEnv (.check ctx target none)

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
  return fun form => do
    let (_, witness) ← buildShardCheckEnvWitness ixonEnv owned (form := form)
    return { label := s!"shard CheckEnv of {owned.size} String/Char constants of {base}'s closure",
             accept := true, expectedFftCost := some 76_127_213_712, witness := witness }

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
  let binding : Builder := fun form => do
    let ctx ← Ix.ClaimContext.ofEnv ixonEnv
    let c ← Case.ofClaim (form := form) "binding claim for the default table" ixonEnv (.binding ctx.spec ctx.binding)
    return { c with expectedFftCost := some 254_137_404_352 }
  let shard ← shardCase env
  let fenv ← getCompileEnv #[`Tests.Ix.Kernel.EntryCaseDefs]
  let fixEnv ← loadSharedIxonEnv (entryCheckEntries.map (nameOfString ∘ Prod.fst)).toArray fenv
  let entry := entryCheckEntries.map fun (n, cost) => fun u => do
    let c ← kernelCheckCase fixEnv (nameOfString n) true u
    return { c with expectedFftCost := some cost }
  runCases "ixvm-kernel-checks" (assumed ++ validating ++ entry ++ [binding, shard]).toArray

end Tests.Ix.IxVM

end
