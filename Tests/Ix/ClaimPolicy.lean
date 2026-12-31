import LSpec
import Ix.Cli.ClaimPolicy
import Ix.Cli.FormalKeys
import Ix.Cli.FormalAiur
import Ix.Cli.FormalAggregate
import Ix.Cli.ProveCmd
import Ix.Cli.VerifyCmd
import Ix.Cli.AggregateCmd
import Ix.Cli.CompressCmd
import Ix.Cli.CatalogAggregate
import Ix.Cli.CheckCmd
import Ix.Cli.ProveBindingCmd
import Ix.Cli.RefineCmd
import Ix.Cli.CodegenCmd
import Ix.Cli.StarkShrinker
import IxCK.Kernel.Ixon.Prelude
import Ix.Aiur.Parameters
import Ix.Cert.MultiStark.V7PureVerifier

/-! # The claims `ix verify` and `ix compress` refuse by default

`Ix.Cli.ClaimPolicy.refusal` over hand-made claims: an unconditional typing claim
is admitted; one under a role binding other than the default role table that the
kernel does not admit, or with user axioms, an assumed binding or assumed leaves,
is refused unless its flag allows it, or a binding proof or a whole partition
discharges the condition. A claim naming another specification set than this
build's is refused under every flag. A claim of another kind than `check` and
`checkEnv` is refused unless its own flag accepts it (`eval` included), and a
catalog under every flag.

`Ix.Cli.ClaimPolicy.statement`: each kind's report names the kind, the subject,
the theorem that covers a typing claim or that none does, and the conditions,
each with what discharges it or the flag that accepted it.

`Ix.Cli.TableAdmission.standing` over a temporary cache: the default table
needs no admission and reads no environment; a literal class, another
specification set, a missing environment, a build with no admission run and a
table the run refuses are not admitted; a table the run admits is recorded, and
the record answers the next claim without reading an environment or running
the admission again. -/

namespace Tests.ClaimPolicy

open LSpec Ix.Cli.ClaimPolicy Ix.Cli.TableAdmission

set_option compiler.extract_closed false

private def addr (s : String) : Address := Address.blake3 s.toUTF8

/-- This build's specification digest. -/
private def mkSpec (_ : Unit) : Address := Ix.SpecDigest.specDigest.toOption.getD default

private def mkCtx (_ : Unit) : Ix.ClaimContext :=
  { spec := mkSpec (), binding := Ix.Kernel.Reader.defaultTableAddress.toOption.getD default,
    axioms := none }

/-- Whether `pol` admits `claim`. -/
def admits (pol : Policy) (claim : Ix.Claim) (bindingDischarged assumptionsDischarged : Bool := false)
    (tableAdmitted : Bool := false) : Bool :=
  match refusal pol claim bindingDischarged assumptionsDischarged tableAdmitted with
  | .ok none => true
  | _ => false

/-- Whether `pol` refuses `claim` saying `text`. -/
def refusesSaying (pol : Policy) (claim : Ix.Claim) (text : String)
    (tableAdmitted : Bool := false) : Bool :=
  match refusal pol claim (tableAdmitted := tableAdmitted) with
  | .ok (some why) => (why.splitOn text).length > 1
  | _ => false

/-- Every flag. -/
private def everyFlag : Policy :=
  { eval := true, customBinding := true, axioms := true, assumedBinding := true, assumptions := true,
    reveal := true, contains := true, binding := true }

/-- `everyFlag` without `except`'s kind flag. -/
private def allBut (except : String) : Policy :=
  { everyFlag with
    eval := except != "eval", reveal := except != "reveal", contains := except != "contains",
    binding := except != "binding" }

/-- A claim of each kind requiring explicit opt-in, with its kind and its flag. -/
private def mkUntyped (_ : Unit) : List (String × (Unit → Ix.Claim) × Policy) := [
  ("eval", fun () => .eval (mkCtx ()) (addr "in") (addr "out") none, { eval := true }),
  ("reveal", fun () => .reveal (addr "comm") (.axio none none none) none, { reveal := true }),
  ("contains", fun () => .contains (addr "tree") (addr "const"), { contains := true }),
  ("binding", fun () => .binding (mkSpec ()) (addr "binding"), { binding := true })]

/-- Refusals by kind and by specification set. -/
def kindTests : LSpec.Spec := do
  -- Shapes 0 and 1 forward the child digest. Neither wrap changes the
  -- claim bytes that reach the aggregate admission gate.
  itBool "a forwarded binding is still refused by the aggregate claim policy"
    (match refusalDynamicBytes {} (Ix.Claim.ser (.binding (mkSpec ()) (addr "binding"))) with
     | .ok (some why) => (why.splitOn "--allow-binding-claim").length > 1
     | _ => false)
  itBool "an internal range is not a root claim after forwarding"
    (let range : ByteArray := (⟨Array.replicate 73 0⟩ : ByteArray).set! 0 82
     let range := range.set! 41 1
     !(Ix.Claim.de range).isOk && !(refusalDynamicBytes {} range).isOk)
  itBool "the CLI shard DAG gate rejects mutually assuming shards"
    (let a := addr "shard A"
     let b := addr "shard B"
     let owned := #[#[a], #[b]]
     let oneEdge : Std.HashMap Address (Array Address) := ({} : Std.HashMap Address (Array Address)).insert a #[b]
     Ix.Shard.shardPartitionDagOk 2 owned oneEdge &&
       !Ix.Shard.shardPartitionDagOk 2 owned (oneEdge.insert b #[a]))
  let mkCatalog (_ : Unit) : Ix.Claim := .catalog (addr "members")
  let mkOtherSpec := fun () => addr "another specification set"
  for (kind, mkClaim, flag) in mkUntyped () do
    itBool s!"a {kind} claim is refused by default, naming --allow-{kind}-claim"
      (refusesSaying {} (mkClaim ()) s!"--allow-{kind}-claim")
    itBool s!"  accepted under --allow-{kind}-claim" (admits flag (mkClaim ()))
    itBool s!"  and refused under every other flag" (!admits (allBut kind) (mkClaim ()))
  itBool "a catalog is refused by default, naming --ixc" (refusesSaying {} (mkCatalog ()) "--ixc")
  itBool "  and under every flag" (!admits everyFlag (mkCatalog ()))
  itBool "a typing claim under another specification set is refused"
    (refusesSaying {} (.checkEnv { mkCtx () with spec := mkOtherSpec () } (addr "root") none)
      "specification set")
  itBool "  under every flag" (!admits everyFlag (.check { mkCtx () with spec := mkOtherSpec () } (addr "c") none))
  itBool "  and under a table the kernel admits"
    (!admits everyFlag (.checkEnv { mkCtx () with spec := mkOtherSpec (), binding := addr "table" }
      (addr "root") none) (tableAdmitted := true))
  itBool "  and as an evaluation" (!admits everyFlag (.eval { mkCtx () with spec := mkOtherSpec () }
    (addr "in") (addr "out") none))
  itBool "a binding claim under another specification set is refused under its flag"
    (!admits { binding := true } (.binding (mkOtherSpec ()) (addr "binding")))
  itBool "the kind flags accept no conditional typing claim"
    (!admits { reveal := true, contains := true, binding := true }
      (.checkEnv { mkCtx () with axioms := some (addr "axioms") } (addr "root") none))

/-- Whether `claim`'s statement says every one of `texts`. -/
private def statementSays (claim : Ix.Claim) (texts : List String)
    (bindingDischarged assumptionsDischarged tableAdmitted : Bool := false)
    (route : Route := .direct) : Bool :=
  match statement claim bindingDischarged assumptionsDischarged tableAdmitted route with
  | .ok s => texts.all fun t => (s.splitOn t).length > 1
  | .error _ => false

/-- The verifier's report of each kind. -/
def statementTests : LSpec.Spec := do
  it "an unconditional check-env names its kind, subject and conditions" do
    let ctx := mkCtx ()
    let spec := mkSpec ()
    let defaultTable := ctx.binding
    expect (statementSays (.checkEnv ctx (addr "root") none)
      ["kind: check-env", s!"subject: the constants of the canonical tree with root {addr "root"}",
       "conditions:", s!"specification set: {spec}, this build's",
       s!"role table: {defaultTable}, the default role table", "axioms: the standard three only",
       "role binding: validated lazily by this proof", "typing assumptions: none"])
  itBool "a check names its constant" (statementSays (.check (mkCtx ()) (addr "c") none)
    ["kind: check", s!"subject: the constant {addr "c"}"])
  itBool "  states typing under Ix's rules, not Lean's kernel"
    (statementSays (.check (mkCtx ()) (addr "c") none)
      ["type-checks under Ix's kernel rules", "equality reflection", "not Lean's kernel"]
     && !statementSays (.check (mkCtx ()) (addr "c") none) ["well-typed"])
  itBool "  and names the theorem, which needs a binding proof this run did not verify"
    (statementSays (.check (mkCtx ()) (addr "c") none)
      ["theorem: none; IxVM.Refinement.Endpoint.circuitComposed applies to circuit runs only with \
        an accepted binding claim", "which this run did not verify",
       "has a model in every set theory", "no typing by Lean's kernel",
       "role binding: validated lazily by this proof",
       "established only by a binding proof for it"])
  it "  or states what it gives with a binding proof for its table" do
    let ctx := mkCtx ()
    let defaultTable := ctx.binding
    expect (statementSays (.check ctx (addr "c") none) (bindingDischarged := true)
      [s!"with the binding proof for role table {defaultTable} verified in this run",
       "a BLAKE3 collision, or the table is valid",
       "established by the binding proof verified with it"])
  itBool "  and that no theorem covers a table only the kernel admitted"
    (statementSays (.check { mkCtx () with binding := addr "table" } (addr "c") none)
        (tableAdmitted := true)
      ["the kernel's admission of the table is not such a proof",
       "no theorem connects that admission"])
  itBool "a claim with assumed leaves is covered by no theorem"
    (statementSays (.checkEnv (mkCtx ()) (addr "root") (some (addr "leaves"))) (assumptionsDischarged := true)
      ["theorem: none", "circuitShardedComposed requires a closed, ordered partition", "NoBlockAssumedRef"])
  itBool "an aggregation root states aggregated_root_checkEnv_sound, acyclicity, and relativized R24 PCD"
    (statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .aggregate)
      ["Ix.Cert.Aggr.aggregated_root_checkEnv_sound",
       "Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth",
       "WellFounded Dep", "relativized R24 PCD theorems", "distinct validators 14/15"] &&
     !statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .aggregate)
      ["FixedIxvmKey"] &&
     statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .aggregate true)
      ["Ix.Cert.Aggr.aggregated_root_checkEnv_sound",
       "Ix.Cert.Aggr.FixedIxvmKey",
       "Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123",
       "WellFounded Dep", "relativized R24 PCD theorems"] &&
     !statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .aggregate true)
      ["ix_aggregation_consumer_sound_pcd_depth"] &&
     statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compressed false false true)
      ["Ix.Cert.Aggr.aggregated_root_checkEnv_sound",
       "Ix.Cert.Aggr.FixedIxvmKey",
       "Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123",
       "outer STARK or legacy pairing layer"] &&
     statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compressed true false true)
      ["theorem: none", "WARNING: unpinned --dev-keys outer shrinker key"] &&
     !statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compressed true false true)
      ["FixedIxvmKey"])
  itBool "Mode 2 EvalDischargedClaim (validators 14/15) is distinct from Ix.Claim.de and refused by default"
    (let dc : Ix.DynamicLink.EvalDischargedClaim := { ctx := mkCtx (), kind := .check (addr "c"), assumptions := none }
     let bytes := Ix.DynamicLink.serEvalDischargedClaim dc
     (Ix.Claim.de bytes).isOk == false &&
     (Ix.DynamicLink.deEvalDischargedClaim bytes).toOption == some dc &&
     (match refusalDynamicBytes {} bytes with | .ok (some _) => true | _ => false) &&
     (match refusalDynamicBytes { eval := true } bytes with | .ok none => true | _ => false))
  itBool "Mode 2 partial claims (validators 16/17, F46) are disjoint from 10/11/12/13/14/15 and refused unconditionally"
    (let ec16 : Ix.DynamicLink.EvalAssumedClaim :=
       { ctx := mkCtx (), kind := .checkEnv (addr "root"), assumptions := none, evalAssumptions := addr "ev" }
     let ec17 : Ix.DynamicLink.EvalAssumedClaim :=
       { ctx := { mkCtx () with bindingAssumed := true }, kind := .checkEnv (addr "root"),
         assumptions := none, evalAssumptions := addr "ev" }
     let b16 := Ix.DynamicLink.serEvalMode2PartialClaim ec16
     let b17 := Ix.DynamicLink.serEvalMode2PartialClaim ec17
     let linkedPol : Policy :=
       { everyFlag with
         allowedLinkedCircuits := #[{
           vkDigest := addr "vk", entryIdx := 0, codec := .ixonAddrPair,
           targetConst := addr "t", certConst := addr "c", evalType := addr "ty"
         }] }
     ec16.mode2PartialValidator == 16 && ec17.mode2PartialValidator == 17 &&
     (Ix.DynamicLink.deEvalMode2PartialClaim b16).toOption == some ec16 &&
     (Ix.DynamicLink.deEvalMode2PartialClaim b17).toOption == some ec17 &&
     (Ix.Claim.de b16).isOk == false && (Ix.Claim.de b17).isOk == false &&
     (Ix.DynamicLink.deEvalAssumedClaim b16).isOk == false &&
     (Ix.DynamicLink.deEvalAssumedClaim b17).isOk == false &&
     (Ix.DynamicLink.deLinkedClaim b16).isOk == false &&
     (Ix.DynamicLink.deLinkedClaim b17).isOk == false &&
     (Ix.DynamicLink.deEvalDischargedClaim b16).isOk == false &&
     (Ix.DynamicLink.deEvalDischargedClaim b17).isOk == false &&
     (match refusalDynamicBytes {} b16 with | .ok (some msg) => (msg.splitOn "validator 16").length > 1 | _ => false) &&
     (match refusalDynamicBytes everyFlag b16 with | .ok (some _) => true | _ => false) &&
     (match refusalDynamicBytes linkedPol b16 with | .ok (some _) => true | _ => false) &&
     (match refusalDynamicBytes {} b17 with | .ok (some msg) => (msg.splitOn "validator 17").length > 1 | _ => false) &&
     (match refusalDynamicBytes everyFlag b17 with | .ok (some _) => true | _ => false) &&
     (match refusalDynamicBytes linkedPol b17 with | .ok (some _) => true | _ => false))
  itBool "  and a compressed one notes the outer wrap (or withholds theorem on --dev-keys / --dev-srs)"
    (statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compressed)
      ["Ix.Cert.Aggr.aggregated_root_checkEnv_sound",
       "outer STARK or legacy pairing layer"] &&
     statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compressed true)
      ["theorem: none", "WARNING: unpinned --dev-keys outer shrinker key"] &&
     !statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compressed true)
      ["aggregated_root_checkEnv_sound"] &&
     statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compressed false true)
      ["theorem: none", "development-only --dev-srs setup with known trapdoor"] &&
     !statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compressed false true)
      ["aggregated_root_checkEnv_sound"] &&
     !statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compressed false true)
      ["circuitComposed"])
  itBool "handwritten .aggregate and .compressed false withhold theorems on user axioms, assumptions, assumed binding, literal class, and .check claims"
    (let axClaim := Ix.Claim.checkEnv { mkCtx () with axioms := some (addr "ax") } (addr "root") none
     let asmClaim := Ix.Claim.checkEnv (mkCtx ()) (addr "root") (some (addr "leaves"))
     let assumedClaim := Ix.Claim.checkEnv { mkCtx () with bindingAssumed := true } (addr "root") none
     let litClaim := Ix.Claim.checkEnv { mkCtx () with literalClass := true } (addr "root") none
     let checkClaim := Ix.Claim.check (mkCtx ()) (addr "c") none
     let withholds (c : Ix.Claim) (r : Route) : Bool :=
       statementSays c (route := r) ["theorem: none"] &&
       !statementSays c (route := r) ["aggregated_root_checkEnv_sound"] &&
       !statementSays c (route := r) ["circuitComposed"]
     [Route.aggregate, Route.aggregate true,
      Route.compressed false false, Route.compressed false false true].all fun r =>
       withholds axClaim r && withholds asmClaim r && withholds assumedClaim r &&
       withholds litClaim r && withholds checkClaim r &&
       statementSays checkClaim (route := r) ["CheckEnv"])
  itBool "standard .check claims on compiled aggregation/outer and --dynamic-claim routes emit theorem: none (Check vs CheckEnv)"
    (let has (hay needle : String) : Bool := (hay.splitOn needle).length > 1
     let checkClaim := Ix.Claim.check (mkCtx ()) (addr "c") none
     let checkBytes := Ix.Claim.ser checkClaim
     let routes : List Route := [
       .aggregate,
       .aggregate true,
       .compressed false false,
       .compressed false false true,
       .compiledAggregated false false,
       .compiledAggregated false true,
       .compiledCompressed false false false false,
       .compiledCompressed false true true false
     ]
     routes.all fun r =>
       statementSays checkClaim (route := r) ["theorem: none", "CheckEnv"] &&
       !statementSays checkClaim (route := r) ["aggregated_root_checkEnv_sound"] &&
       !statementSays checkClaim (route := r) ["CompiledIxVMAggrE2E"] &&
       !statementSays checkClaim (route := r) ["CompiledIxVMOuterE2E"] &&
       (match statementDynamicBytes checkBytes (route := r) with
        | .ok s =>
          has s "theorem: none" && has s "CheckEnv" &&
          !has s "aggregated_root_checkEnv_sound" &&
          !has s "CompiledIxVMAggrE2E" && !has s "CompiledIxVMOuterE2E"
        | .error _ => false))
  itBool "Route.isDirect distinguishes direct from aggregated/compressed routes"
    (Route.direct.isDirect && (Route.compiledDirect true).isDirect &&
     (Route.compiledDirect false).isDirect &&
     !Route.aggregate.isDirect && !(Route.aggregate true).isDirect &&
     !(Route.compressed false).isDirect && !(Route.compressed false false true).isDirect &&
     !(Route.compressed true).isDirect && !(Route.compressed false true).isDirect &&
     !(Route.compiledAggregated false).isDirect && !(Route.compiledAggregated true).isDirect &&
     !(Route.compiledCompressed false false).isDirect && !(Route.compiledCompressed true false).isDirect &&
     !(Route.compiledCompressed false true).isDirect && !(Route.compiledCompressed true true).isDirect &&
     !(Route.compiledCompressed false false false true).isDirect)
  itBool "a certified compiled-IxVM aggregate root cites Refine.EndToEnd.CompiledIxVMAggrE2E and MultiStarkAggrPcd"
    (statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledAggregated)
      ["Refine.EndToEnd.CompiledIxVMAggrE2E", "Ix.Cert.Aggr.MultiStarkAggrPcd", "theorem: none", "checkLinked", "witness tree",
       "role binding: not assumed by the root claim"] &&
     !statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledAggregated)
      ["theorem: none", "FixedIxvmKey"])
  itBool "a certified compiled-IxVM --fixed-ixvm-vk aggregate and compressed root cites MultiStarkAggrPcd + FixedIxvmKey"
    (statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledAggregated false true)
      ["Refine.EndToEnd.CompiledIxVMAggrE2E", "Ix.Cert.Aggr.MultiStarkAggrPcd",
       "Ix.Cert.Aggr.FixedIxvmKey", "--fixed-ixvm-vk"] &&
     statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledAggregated false true)
      ["theorem: none"] &&
     statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledCompressed false false true)
      ["Refine.EndToEnd.CompiledIxVMOuterE2E", "Ix.Cert.Aggr.MultiStarkAggrPcd",
       "Ix.Cert.Aggr.FixedIxvmKey", "--fixed-ixvm-vk", "OuterCompact.outerVerify_sound"] &&
     !statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledCompressed false false true)
      ["theorem: none", "outerVerify_zk_sound"] &&
     statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledCompressed false true true)
      ["Refine.EndToEnd.CompiledIxVMOuterE2E", "Ix.Cert.Aggr.MultiStarkAggrPcd",
       "Ix.Cert.Aggr.FixedIxvmKey", "--fixed-ixvm-vk", "outerVerify_zk_sound_bits_123_7",
       "Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7"] &&
     !statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledCompressed false true true)
      ["theorem: none", "outerVerify_sound"])
  itBool "a certified compiled-IxVM transparent compressed root cites CompiledIxVMOuterE2E + CompiledIxVMAggrE2E + outerVerify_sound"
    (statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledCompressed false false)
      ["Refine.EndToEnd.CompiledIxVMOuterE2E", "compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip",
       "Refine.EndToEnd.CompiledIxVMAggrE2E + Ix.Cert.MultiStark.OuterCompact.outerVerify_sound",
       "theorem: none", "checkLinked", "witness tree"] &&
     !statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledCompressed false false)
      ["theorem: none", "outerVerify_zk_sound"])
  itBool "a certified compiled-IxVM --stark-zk compressed root cites CompiledIxVMOuterE2E + outerVerify_zk_sound (not outerVerify_sound)"
    (statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledCompressed false true)
      ["Refine.EndToEnd.CompiledIxVMOuterE2E", "compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip",
       "Refine.EndToEnd.CompiledIxVMAggrE2E + Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7",
       "Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7",
       "outerVerify_zk_sound_bits_123", "outerVerify_zk_sound_pinnedVk_bits_123",
       "hiding Option D2 CertiWHIR v2 F9 05",
       "historical retired Protocol v6-zk OuterCompact"] &&
     !statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledCompressed false true)
      ["theorem: none", "outerVerify_sound"])
  itBool "an uncertified compiled-IxVM aggregate root reports theorem: none with WARNING"
    (statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledAggregated true)
      ["theorem: none", "WARNING", "outside the proved theorem envelope",
       "--allow-uncertified-ixvm"])
  itBool "a certified compiled-IxVM compressed root with --dev-keys outer shrinker key reports theorem: none with WARNING"
    (statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledCompressed false false false true)
      ["theorem: none", "WARNING: unpinned --dev-keys outer shrinker key",
       "outside the proved theorem envelope"] &&
     !statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledCompressed false false false true)
      ["123-bit classical byte-ROM 3-stage"] &&
     statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledCompressed false true true true)
      ["theorem: none", "WARNING: unpinned --dev-keys outer shrinker key"] &&
     statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledCompressed true true false true)
      ["theorem: none", "WARNING: unpinned --dev-keys outer shrinker key", "UNCERTIFIED"])
  itBool "Shape-18 Mode 2 EvalDischargedClaim, Mode 3a LinkedClaim, and Shape-17 DynamicLinkStatement carry honest theorem attribution"
    (let has (hay needle : String) : Bool := (hay.splitOn needle).length > 1
     let dcCheck : Ix.DynamicLink.EvalDischargedClaim :=
       { ctx := mkCtx (), kind := .check (addr "c"), assumptions := none }
     let dcEnv : Ix.DynamicLink.EvalDischargedClaim :=
       { ctx := { mkCtx () with bindingAssumed := true }, kind := .checkEnv (addr "root"), assumptions := none }
     let lcClosed : Ix.DynamicLink.LinkedClaim :=
       { ctx := mkCtx (), kind := .checkEnv (addr "root"), assumptions := none,
         evalAssumptions := none, linkedCircuits := addr "linked" }
     let lcOpen : Ix.DynamicLink.LinkedClaim :=
       { ctx := { mkCtx () with axioms := some (addr "ax") }, kind := .checkEnv (addr "root"),
         assumptions := none, evalAssumptions := none, linkedCircuits := addr "linked" }
     let dlStmt : Ix.DynamicLink.DynamicLinkStatement := {
       circuit := { vkDigest := addr "ext-vk", entryIdx := 3 }
       pubInputs := #[1, 2]
       pubOutputs := #[42]
       bridge? := none
     }
     let okDcCheck := match statementDynamicBytes (Ix.DynamicLink.serEvalDischargedClaim dcCheck) with
       | .ok s =>
         has s "theorem: none" && has s "Shape 18 Mode 2 equality-reflection" &&
         has s "--allow-eval-claim" && !has s "aggregated_root_checkEnv_sound"
       | .error _ => false
     let okDcEnv := match statementDynamicBytes (Ix.DynamicLink.serEvalDischargedClaim dcEnv) with
       | .ok s =>
         has s "theorem: none" && has s "validator 15" && !has s "aggregated_root_checkEnv_sound"
       | .error _ => false
     let okLcClosed := match statementDynamicBytes (Ix.DynamicLink.serLinkedClaim lcClosed) with
       | .ok s =>
         has s "Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound" &&
         has s "Refine.EndToEnd.CompiledIxVMOuterE2E" &&
         has s "theorem: none" &&
         !has s "Ix.Cert.Aggr.aggregated_root_checkEnv_sound ("
       | .error _ => false
     let okLcOpen := match statementDynamicBytes (Ix.DynamicLink.serLinkedClaim lcOpen) with
       | .ok s => has s "theorem: none"
       | .error _ => false
     let okDl := match statementDynamicBytes (Ix.DynamicLink.serDynamicLink dlStmt) with
       | .ok s =>
         has s "kind: dynamic-link" &&
         has s "Ix.Cert.Aggr.aggregated_root_dynamicLink_sound" &&
         has s "Refine.EndToEnd.CompiledIxVMOuterE2E" &&
         has s "theorem: none"
       | .error _ => false
     let okUncertDynamic :=
       (match statementDynamicBytes (Ix.DynamicLink.serLinkedClaim lcClosed)
           (route := .compiledAggregated true false) with
         | .ok s => has s "theorem: none" && !has s "aggregated_root_linked_checkEnv_sound"
         | .error _ => false) &&
       (match statementDynamicBytes (Ix.DynamicLink.serDynamicLink dlStmt)
           (route := .compressed true) with
         | .ok s => has s "theorem: none" && !has s "aggregated_root_dynamicLink_sound"
         | .error _ => false) &&
       (match statementDynamicBytes (Ix.DynamicLink.serLinkedClaim lcClosed)
           (route := .compressed false true) with
         | .ok s => has s "theorem: none" && !has s "aggregated_root_linked_checkEnv_sound"
         | .error _ => false) &&
       (match statementDynamicBytes (Ix.DynamicLink.serDynamicLink dlStmt)
           (route := .compressed false true) with
         | .ok s => has s "theorem: none" && !has s "aggregated_root_dynamicLink_sound"
         | .error _ => false)
     okDcCheck && okDcEnv && okLcClosed && okLcOpen && okDl && okUncertDynamic)
  itBool "allowlisted Mode-3a LinkedClaim with kind := .check emits theorem: none while .checkEnv emits linked check-env theorem"
    (let has (hay needle : String) : Bool := (hay.splitOn needle).length > 1
     let ctx := mkCtx ()
     let entry : Ix.DynamicLink.LinkedCircuitEntry := {
       vkDigest := addr "linked-ext-vk"
       entryIdx := 0
       codec := .ixonAddrPair
       targetConst := addr "target-fn"
       certConst := addr "cert-thm"
       evalType := addr "eval-ty"
       spec := ctx.spec
       binding := ctx.binding
     }
     let linkedRoot := match Ix.AssumptionTree.canonical #[entry.address] with
       | some t => t.root
       | none => addr "fallback"
     let linkedPol : Policy := {
       allowedLinkedCircuits := #[{
         vkDigest := entry.vkDigest
         entryIdx := entry.entryIdx
         codec := .ixonAddrPair
         targetConst := entry.targetConst
         certConst := entry.certConst
         evalType := entry.evalType
       }]
     }
     let lcCheck : Ix.DynamicLink.LinkedClaim := {
       ctx, kind := .check (addr "single-const"), assumptions := none,
       evalAssumptions := none, linkedCircuits := linkedRoot
     }
     let lcEnv : Ix.DynamicLink.LinkedClaim := {
       ctx, kind := .checkEnv (addr "env-root"), assumptions := none,
       evalAssumptions := none, linkedCircuits := linkedRoot
     }
     let checkBytes := Ix.DynamicLink.serLinkedClaim lcCheck
     let envBytes := Ix.DynamicLink.serLinkedClaim lcEnv
     let checkAdmitted :=
       match refusalDynamicBytes linkedPol checkBytes (some #[entry])
           (validatedVkDigests := some #[entry.vkDigest]) with
       | .ok none => true
       | _ => false
     let envAdmitted :=
       match refusalDynamicBytes linkedPol envBytes (some #[entry])
           (validatedVkDigests := some #[entry.vkDigest]) with
       | .ok none => true
       | _ => false
     let checkStmtOk := match statementDynamicBytes checkBytes with
       | .ok s =>
         has s "kind: check" &&
         has s "theorem: none" &&
         has s "CheckEnv" &&
         !has s "aggregated_root_linked_checkEnv_sound" &&
         !has s "CompiledIxVM"
       | .error _ => false
     let envStmtOk := match statementDynamicBytes envBytes with
       | .ok s =>
         has s "kind: check-env" &&
         has s "Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound" &&
         has s "theorem: none"
       | .error _ => false
     checkAdmitted && envAdmitted && checkStmtOk && envStmtOk)
  itBool "an uncertified compiled-IxVM compressed root reports theorem: none with WARNING"
    (statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledCompressed true false)
      ["theorem: none", "WARNING", "outside the proved theorem envelope",
       "OuterCompact.outerVerify_sound"] &&
     statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledCompressed true true)
      ["theorem: none", "WARNING", "outside the proved theorem envelope",
       "outerVerify_zk_sound_bits_123_7", "outerVerify_zk_sound_pinnedVk_bits_123_7"] &&
     !statementSays (.checkEnv (mkCtx ()) (addr "root") none) (route := .compiledCompressed true true)
      ["outerVerify_sound"])
  itBool "compiled-IxVM direct and aggregate routes refuse theorem attribution when bindingAssumed is open"
    (statementSays (.checkEnv { mkCtx () with bindingAssumed := true } (addr "root") none)
        (route := .compiledDirect true) ["theorem: none", "undischarged assumed-binding claim"] &&
     statementSays (.checkEnv { mkCtx () with bindingAssumed := true } (addr "root") none)
        (route := .compiledDirect true) (bindingDischarged := true)
        ["theorem: none", "linked program and translation checks",
         "IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness", "of_checkLinked"] &&
     statementSays (.checkEnv { mkCtx () with bindingAssumed := true } (addr "root") none)
        (route := .compiledAggregated false) ["theorem: none", "bindingAssumed=true"] &&
     statementSays (.checkEnv { mkCtx () with bindingAssumed := true } (addr "root") none)
        (route := .compiledCompressed false false) ["theorem: none", "bindingAssumed=true"])
  itBool "certified compiled-IxVM aggregate root with user axioms, literal class, or open assumptions reports theorem: none"
    (statementSays (.checkEnv { mkCtx () with axioms := some (addr "ax") } (addr "root") none)
        (route := .compiledAggregated) ["theorem: none", "no user axioms"] &&
     statementSays (.checkEnv { mkCtx () with literalClass := true } (addr "root") none)
        (route := .compiledAggregated) ["theorem: none", "no literal class"] &&
     statementSays (.checkEnv (mkCtx ()) (addr "root") (some (addr "leaves")))
        (route := .compiledAggregated) ["theorem: none", "no undischarged typing assumptions"])
  itBool "an eval names its input and output"
    (statementSays (.eval (mkCtx ()) (addr "in") (addr "out") none)
      ["kind: eval", s!"the constant {addr "in"}, evaluating to the constant {addr "out"}"])
  itBool "eval distinguishes two-run handwritten definitional equality from normal form"
    (statementSays (.eval (mkCtx ()) (addr "in") (addr "out") none)
      ["without a normal-form guarantee",
       "theorem: none", "circuitComposed_eval_sound", "definitional equality", "--allow-eval-claim"])
  itBool "no other kind carries the eval theorem line"
    (!statementSays (.check (mkCtx ()) (addr "c") none) ["circuitComposed_eval_sound"])
  itBool "each open condition names the flag that accepted it"
    (statementSays (.checkEnv
        { mkCtx () with binding := addr "table", axioms := some (addr "ax"), bindingAssumed := true }
        (addr "root") (some (addr "leaves")))
      ["not admitted here (open; accepted under --allow-custom-binding)",
       s!"user axioms {addr "ax"} (open; accepted under --allow-axioms)",
       "(open; accepted under --allow-assumed-binding)",
       s!"the leaves under {addr "leaves"} (open; accepted under --allow-assumptions)"])
  itBool "  and each discharged one what discharges it"
    (statementSays (.checkEnv { mkCtx () with binding := addr "table", bindingAssumed := true }
        (addr "root") (some (addr "leaves"))) (bindingDischarged := true)
        (assumptionsDischarged := true) (tableAdmitted := true)
      [s!"role table: {addr "table"}, admitted by the kernel",
       "discharged by the verified binding proof", "owned by the partition verified with it"])
  itBool "a literal class is open" (statementSays (.checkEnv { mkCtx () with literalClass := true }
    (addr "root") none) ["any with the literal class", "--allow-custom-binding"])
  itBool "a claim that states no typing says so"
    (statementSays (.contains (addr "tree") (addr "const"))
        ["kind: contains", s!"the leaf {addr "const"} of the tree with root {addr "tree"}",
         "none; the claim states no typing"]
      && statementSays (.reveal (addr "comm") (.axio none none none) none)
        ["kind: reveal", s!"the constant committed as {addr "comm"}"])
  itBool "a binding claim names its table and specification set"
    (statementSays (.binding (mkSpec ()) (addr "binding"))
      ["kind: binding", s!"the role table {addr "binding"}", s!"specification set: {mkSpec ()}, this build's"])
  itBool "a catalog names its subjects"
    (statementSays (.catalog (addr "members"))
      ["kind: catalog", s!"root {addr "members"}", "each member's own"])

def unitTests : LSpec.Spec := do
  let mkUnconditional (_ : Unit) : Ix.Claim := .checkEnv (mkCtx ()) (addr "root") none
  let mkAssumed (_ : Unit) : Ix.Claim := .check (mkCtx ()) (addr "const") (some (addr "leaves"))
  let mkAxioms (_ : Unit) : Ix.Claim := .checkEnv { mkCtx () with axioms := some (addr "axioms") } (addr "root") none
  let mkBound (_ : Unit) : Ix.Claim := .checkEnv { mkCtx () with bindingAssumed := true } (addr "root") none
  let mkOther (_ : Unit) : Ix.Claim := .checkEnv { mkCtx () with binding := addr "table" } (addr "root") none
  let mkLiteral (_ : Unit) : Ix.Claim := .checkEnv { mkCtx () with literalClass := true } (addr "root") none
  itBool "an unconditional typing claim is admitted" (admits {} (mkUnconditional ()))
  itBool "a claim with assumed leaves is refused" (!admits {} (mkAssumed ()))
  itBool "  unless --allow-assumptions" (admits { assumptions := true } (mkAssumed ()))
  itBool "  or a whole partition discharges them" (admits {} (mkAssumed ()) false true)
  itBool "an evaluation with assumed leaves is refused"
    (!admits {} (.eval (mkCtx ()) (addr "in") (addr "out") (some (addr "leaves"))))
  itBool "a claim with user axioms is refused" (!admits {} (mkAxioms ()))
  itBool "  even when its assumptions are discharged" (!admits {} (mkAxioms ()) true true)
  itBool "  unless --allow-axioms" (admits { axioms := true } (mkAxioms ()))
  itBool "a claim that assumes its binding is refused" (!admits {} (mkBound ()))
  itBool "  unless a binding proof discharges it" (admits {} (mkBound ()) true)
  itBool "  or --allow-assumed-binding" (admits { assumedBinding := true } (mkBound ()))
  itBool "a claim under another role table is refused" (!admits {} (mkOther ()))
  itBool "  and one under a literal class" (!admits {} (mkLiteral ()))
  itBool "  unless --allow-custom-binding" (admits { customBinding := true } (mkOther ()))
  itBool "  or a verified binding proof for that table"
    (admits {} (mkOther ()) (bindingDischarged := true))
  itBool "  but kernel table admission alone does NOT relax --allow-custom-binding"
    (!admits {} (mkOther ()) (tableAdmitted := true))
  itBool "  and a literal class is refused even with tableAdmitted or bindingDischarged"
    (!admits {} (mkLiteral ()) (tableAdmitted := true)
      && !admits {} (mkLiteral ()) (bindingDischarged := true))
  itBool "  and a binding proof never discharges a literal class's assumed binding"
    (!admits { customBinding := true }
      (.checkEnv { mkCtx () with literalClass := true, bindingAssumed := true } (addr "root") none)
      (bindingDischarged := true))
  itBool "  and a binding proof relaxes no other condition"
    (!admits {} (.checkEnv { mkCtx () with binding := addr "table", axioms := some (addr "axioms") }
      (addr "root") none) (bindingDischarged := true) (tableAdmitted := true))

/-- A standing's shape, for the tests. -/
private def shape : Standing → String
  | .default => "default"
  | .admitted recorded => s!"admitted {recorded}"
  | .unestablished _ => "unestablished"

/-- Whether a standing that is not established says `text`. -/
private def says (s : Standing) (text : String) : Bool :=
  match s with
  | .unestablished why => (why.splitOn text).length > 1
  | _ => false

/-- `standing`'s cases over a temporary cache root. -/
def standingTests : IO Spec := do
  let spec ← IO.ofExcept Ix.SpecDigest.specDigest
  let defaultTable ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
  let table := addr "a custom table"
  let here : Ix.ClaimContext := { spec, binding := table, axioms := none }
  let carrying (a : Address) : Ixon.Env := { roleBinding := some { address := a, bytes := "table".toUTF8 } }
  let unread : IO (List Ixon.Env) := throw (IO.userError "an environment was read")
  let reads ← IO.mkRef 0
  let counted (envs : List Ixon.Env) : IO (List Ixon.Env) := reads.modify (· + 1) *> pure envs
  let checker (answer : Bool) : Option Checker :=
    some { check := fun b _ => (b.address == table) && answer
           explain := fun _ _ => "the test checker refuses" }
  let dir ← IO.FS.createTempDir
  try
    -- Disk caching (`IX_TABLE_ADMISSION_CACHE`) was removed: `standing` always checks live
    -- against supplied environments and never reads or writes disk cache entries.
    let s0 ← standing { here with binding := defaultTable } unread none
    let s1 ← standing { here with literalClass := true } unread none
    let s2 ← standing { here with spec := addr "another specification set" } unread none
    let s3 ← standing here (counted []) (checker true)
    let s4 ← standing here (counted [carrying (addr "another table")]) (checker true)
    let s5 ← standing here (counted [carrying table]) none
    let s6 ← standing here (counted [carrying table]) (checker false)
    let s7 ← standing here (counted [carrying table]) (checker true)
    -- Even if a synthetic file exists at the old cache path, `standing` ignores it and calls checker live
    let oldDir := dir / toString spec
    IO.FS.createDirAll oldDir
    IO.FS.writeFile (oldDir / toString table) "table-admission/2\n"
    let s8 ← standing here (counted [carrying table]) (checker false)
    let readCount ← reads.get
    return do
      itBool "the default table needs no admission and reads no environment" (shape s0 == "default")
      itBool "a literal class is not admitted" (shape s1 == "unestablished")
      itBool "a claim under another specification set is not admitted" (shape s2 == "unestablished")
      itBool "a table no supplied environment carries is not admitted" (shape s3 == "unestablished")
      itBool "  nor one only another table's environment carries" (shape s4 == "unestablished")
      itBool "a build with no admission run admits no table" (shape s5 == "unestablished")
      itBool "a table the kernel refuses is not admitted" (shape s6 == "unestablished")
      itBool "  and the refusal gives the refusing stage" (says s6 "the test checker refuses")
      itBool "live admission succeeds when checker accepts" (shape s7 == "admitted false")
      itBool "disk cache files are completely ignored (IX_TABLE_ADMISSION_CACHE removed)"
        (shape s8 == "unestablished")
      itBool "the environments were read only where the table needed them" (readCount == 6)
  finally
    if ← dir.pathExists then IO.FS.removeDirAll dir

private def failsSaying (act : IO α) (needle : String) : IO Bool := do
  match ← act.toBaseIO with
  | .ok _ => pure false
  | .error e => pure (((toString e).splitOn needle).length > 1)

private def parseOk (cmd : Cli.Cmd) (args : List String) : Bool :=
  match cmd.parse args with
  | .ok _ => true
  | .error _ => false

/-- Unit and fail-closed negative-control tests for compiled-IxVM aggregation
helpers in `FormalKeys`, `FormalAggregate`, and CLI command parsers (`ProveCmd`,
`VerifyCmd`, `AggregateCmd`, `CompressCmd`). -/
def compiledAggrTests : IO Spec := do
  let ixvmKey := "synthetic-compiled-ixvm-vk".toUTF8
  let aggrKey := "synthetic-fixed-aggr-vk".toUTF8
  let pkgDigest := AddressV05.blake3 "synthetic-compiled-ixvm-pkg".toUTF8
  let ixvmKeyDigest := Ix.Cli.FormalKeys.keyDigest ixvmKey
  let ixvmKeyB2m16 := Ix.Cli.FormalKeys.keyDigestB2m16 ixvmKey
  let ixvmKeyHash := (Address.b2m16 ixvmKey).hash
  let wrongHash := (Address.b2m16 "wrong-ixvm-vk".toUTF8).hash
  let zeroHex := String.ofList (List.replicate 64 '0')
  let expectedAllowed := Aggr.allowedOfDigests (Address.b2m16 ixvmKey).hash 0
    (Address.b2m16 aggrKey).hash 0
  let noCommittedCompiled := (← Ix.Cli.FormalKeys.pinned? Ix.Cli.FormalKeys.compiledIxvmProgram).isNone

  -- 1. `FormalKeys.pinnedAllowedForCompiledFixedIxvmAggr`: positive & fail-closed controls
  --     (pass `committedPinOverride? := some none` so synthetic unit tests run identically
  --     both before and after `tools/formal-aiur.keys` commits `ixvm-c`)
  let fixedPkgOk ← match ← (Ix.Cli.FormalKeys.pinnedAllowedForCompiledFixedIxvmAggr
      ixvmKey 0 aggrKey 0 (some ixvmKeyHash)
      (artifactDigest? := some pkgDigest)
      (explicitPkgDigest? := some (toString pkgDigest))
      (committedPinOverride? := some none)).toBaseIO with
    | .ok blob => pure (blob == expectedAllowed)
    | .error _ => pure false
  let fixedVkOk ← match ← (Ix.Cli.FormalKeys.pinnedAllowedForCompiledFixedIxvmAggr
      ixvmKey 0 aggrKey 0 (some ixvmKeyHash)
      (artifactDigest? := none)
      (explicitVkDigest? := some ixvmKeyDigest)
      (explicitEntry? := some 0)
      (committedPinOverride? := some none)).toBaseIO with
    | .ok blob => pure (blob == expectedAllowed)
    | .error _ => pure false
  let fixedNoBakedFail ← failsSaying
    (Ix.Cli.FormalKeys.pinnedAllowedForCompiledFixedIxvmAggr
      ixvmKey 0 aggrKey 0 none
      (artifactDigest? := some pkgDigest)
      (explicitPkgDigest? := some (toString pkgDigest))
      (committedPinOverride? := some none))
    "does not carry FixedIxvmKey"
  let fixedWrongBakedFail ← failsSaying
    (Ix.Cli.FormalKeys.pinnedAllowedForCompiledFixedIxvmAggr
      ixvmKey 0 aggrKey 0 (some wrongHash)
      (artifactDigest? := some pkgDigest)
      (explicitPkgDigest? := some (toString pkgDigest))
      (committedPinOverride? := some none))
    "pins IxVM VK B2M16 digest"
  let fixedWrongEntryFail ← failsSaying
    (Ix.Cli.FormalKeys.pinnedAllowedForCompiledFixedIxvmAggr
      ixvmKey 0 aggrKey 0 (some ixvmKeyHash)
      (artifactDigest? := none)
      (explicitVkDigest? := some ixvmKeyDigest)
      (explicitEntry? := some 1)
      (committedPinOverride? := some none))
    "entry function index 0 does not match pinned 1"
  let fixedWrongVkFail ← failsSaying
    (Ix.Cli.FormalKeys.pinnedAllowedForCompiledFixedIxvmAggr
      ixvmKey 0 aggrKey 0 (some ixvmKeyHash)
      (artifactDigest? := none)
      (explicitVkDigest? := some zeroHex)
      (committedPinOverride? := some none))
    "verifying key digest"

  -- 2. `FormalKeys.pinnedAllowedCompiledIxvm` & `pinnedAllowedForCompiledIxvmAggr` fail-closed controls
  let compiledAggrWrongAggrKeyFail ← failsSaying
    (Ix.Cli.FormalKeys.pinnedAllowedCompiledIxvm pkgDigest ixvmKey 0 aggrKey 0
      (explicitVkDigest? := some ixvmKeyDigest) (explicitEntry? := some 0)
      (committedPinOverride? := some none))
    s!"{Ix.Cli.FormalKeys.aggrV7Program} verifying key is not the pinned one"
  let compiledAggrMissingEntryFail ← failsSaying
    (Ix.Cli.FormalKeys.pinnedAllowedCompiledIxvm pkgDigest ixvmKey 0 aggrKey 0
      (explicitVkDigest? := some ixvmKeyDigest)
      (committedPinOverride? := some none))
    "without a committed `ixvm-c` pin"
  let compiledPureWrongAggrKeyFail ← failsSaying
    (Ix.Cli.FormalKeys.pinnedAllowedForCompiledIxvmAggr ixvmKey 0 aggrKey 0
      (explicitVkDigest? := some ixvmKeyDigest) (explicitEntry? := some 0)
      (committedPinOverride? := some none))
    s!"{Ix.Cli.FormalKeys.aggrV7Program} verifying key is not the pinned one"
  let compiledPureMissingEntryFail ← failsSaying
    (Ix.Cli.FormalKeys.pinnedAllowedForCompiledIxvmAggr ixvmKey 0 aggrKey 0
      (explicitVkDigest? := some ixvmKeyDigest)
      (committedPinOverride? := some none))
    "no explicit --ixvm-compiled-entry"
  let unpinnedRefused ← do
    let a ← failsSaying
      (Ix.Cli.FormalKeys.pinnedAllowedCompiledIxvm pkgDigest ixvmKey 0 aggrKey 0
        (pinVkDigest? := some ixvmKeyDigest)
        (committedPinOverride? := some none))
      "unsigned .ixa.pin.json metadata alone is not a trust anchor"
    let b ← failsSaying
      (Ix.Cli.FormalKeys.pinnedAllowedForCompiledIxvmAggr ixvmKey 0 aggrKey 0
        (pinVkDigest? := some ixvmKeyDigest)
        (committedPinOverride? := some none))
      "unsigned vk_blake3 inside .ixa.pin.json alone is not a trust anchor"
    let c ← failsSaying
      (Ix.Cli.FormalKeys.pinnedAllowedForCompiledFixedIxvmAggr
        ixvmKey 0 aggrKey 0 (some ixvmKeyHash)
        (artifactDigest? := some pkgDigest)
        (pinVkDigest? := some ixvmKeyDigest)
        (committedPinOverride? := some none))
      "unsigned .ixa.pin.json metadata alone is not a trust anchor"
    pure (a && b && c)

  -- 3. `FormalAggregate.VerifyContext.route` mapping
  let dummyId : Ix.Cli.FormalAggregate.Identity := { key := aggrKey, index := 0 }
  let vcHand : Ix.Cli.FormalAggregate.VerifyContext :=
    { aggr := dummyId, allowed := expectedAllowed }
  let vcHandFixed : Ix.Cli.FormalAggregate.VerifyContext :=
    { aggr := dummyId, allowed := expectedAllowed, fixedIxvmVk := true }
  let vcCert : Ix.Cli.FormalAggregate.VerifyContext :=
    { aggr := dummyId, allowed := expectedAllowed, compiledIxvm := true, uncertified := false }
  let vcUncert : Ix.Cli.FormalAggregate.VerifyContext :=
    { aggr := dummyId, allowed := expectedAllowed, compiledIxvm := true, uncertified := true }
  let vcFixed : Ix.Cli.FormalAggregate.VerifyContext :=
    { aggr := dummyId, allowed := expectedAllowed, compiledIxvm := true, uncertified := false,
      fixedIxvmVk := true }
  let vcCertDev : Ix.Cli.FormalAggregate.VerifyContext :=
    { vcCert with devKeysOuter := true }
  let vcHandDev : Ix.Cli.FormalAggregate.VerifyContext :=
    { vcHand with devKeysOuter := true }
  let vcHandFixedDev : Ix.Cli.FormalAggregate.VerifyContext :=
    { vcHandFixed with devKeysOuter := true }
  let routeMappingOk :=
    vcHand.route false == .aggregate &&
    vcHand.route true == .compressed false &&
    vcHandFixed.route false == .aggregate true &&
    vcHandFixed.route true == .compressed false false true &&
    vcHandDev.route false == .aggregate &&
    vcHandDev.route true == .compressed true &&
    vcHandFixedDev.route false == .aggregate true &&
    vcHandFixedDev.route true == .compressed true false true &&
    vcCert.route false == .compiledAggregated false false &&
    vcCert.route true false == .compiledCompressed false false false false &&
    vcCert.route true true == .compiledCompressed false true false false &&
    vcCertDev.route false == .compiledAggregated false false &&
    vcCertDev.route true false == .compiledCompressed false false false true &&
    vcCertDev.route true true == .compiledCompressed false true false true &&
    vcUncert.route false == .compiledAggregated true false &&
    vcUncert.route true false == .compiledCompressed true false false false &&
    vcFixed.route false == .compiledAggregated false true &&
    vcFixed.route true false == .compiledCompressed false false true false &&
    vcFixed.route true true == .compiledCompressed false true true false

  -- 4. CLI flag acceptance across release vs `ix dev` commands (`prove`, `verify`, `aggregate`, `compress`)
  let proveFlagsOk :=
    parseOk Ix.Cli.ProveCmd.proveEnvCmd [
      "--ixvm-compiled", "c.ixa",
      "--ixvm-compiled-pin", "c.ixa.pin.json",
      "--ixvm-compiled-pin-digest", zeroHex,
      "--ixvm-compiled-digest", zeroHex,
      "--ixvm-compiled-vk-digest", zeroHex,
      "--ixvm-compiled-entry", "0",
      "--aggregate", "--aggr-mode", "fixed", "--compress", "--mode", "stark",
      "--ixes", "e.ixes", "e.ixe"
    ] &&
    !parseOk Ix.Cli.ProveCmd.proveEnvCmd ["--allow-uncertified-ixvm", "--ixes", "e.ixes", "e.ixe"]
  let aggrFlagsOk :=
    parseOk aggregateCmd [
      "--ixvm-compiled", "c.ixa",
      "--ixvm-compiled-pin", "c.ixa.pin.json",
      "--ixvm-compiled-pin-digest", zeroHex,
      "--ixvm-compiled-digest", zeroHex,
      "--ixvm-compiled-vk-digest", zeroHex,
      "--ixvm-compiled-entry", "0",
      "--aggr-mode", "fixed",
      "--ixe", "e.ixe", "--ixes", "e.ixes"
    ] &&
    parseOk devAggregateCmd [
      "--ixvm-compiled", "c.ixa", "--allow-uncertified-ixvm",
      "--aggr-mode", "fixed", "--ixe", "e.ixe", "--ixes", "e.ixes"
    ]
  let compressFlagsOk :=
    parseOk compressCmd [
      "--ixvm-compiled", "c.ixa",
      "--ixvm-compiled-pin", "c.ixa.pin.json",
      "--ixvm-compiled-pin-digest", zeroHex,
      "--ixvm-compiled-digest", zeroHex,
      "--ixvm-compiled-vk-digest", zeroHex,
      "--ixvm-compiled-entry", "0",
      "--aggr-mode", "fixed", "--mode", "stark-zk",
      zeroHex
    ] &&
    parseOk devCompressCmd [
      "--ixvm-compiled", "c.ixa", "--allow-uncertified-ixvm",
      "--aggr-mode", "fixed", "--mode", "stark-zk", zeroHex
    ]
  let verifyAggrFlagsOk :=
    parseOk verifyCmd [
      "--aggregate",
      "--aggr-vk", "aggr.vk",
      "--ixvm-vk", "ixvm.vk",
      "--ixvm-compiled-pin", "c.ixa.pin.json",
      "--ixvm-compiled-pin-digest", zeroHex,
      "--ixvm-compiled-vk-digest", zeroHex,
      "--ixvm-compiled-entry", "0",
      zeroHex
    ] &&
    parseOk devVerifyCmd [
      "--aggregate", "--aggr-vk", "aggr.vk", "--ixvm-vk", "ixvm.vk",
      "--allow-uncertified-ixvm", zeroHex
    ]

  -- 5. Fail-closed incompatible flag combinations on `VerifyCmd` & `CompressCmd` & `FormalAggregate`
  let legacyVerifyRefuses (args : List String) : IO Bool := do
    match legacyVerifyCmd.parse args with
    | .ok (_, parsed) => return (← Ix.Cli.VerifyCmd.runLegacyVerifyCmd parsed) != 0
    | .error _ => return false
  let verifyIncompatibleRefused :=
    -- Production `verifyCmd` rejects legacy pairing, bypass, and prover-chosen-key flags
    !parseOk verifyCmd ["--l3-verifier", "b.json", zeroHex] &&
    !parseOk verifyCmd ["--aiur-gl", "g.ixa", zeroHex] &&
    !parseOk verifyCmd ["--aiur-chain", "ch.json", zeroHex] &&
    !parseOk verifyCmd ["--allow-legacy", zeroHex] &&
    !parseOk verifyCmd ["--ixvm-compiled", "c.ixa", "--dynamic-claim", "d.bin", zeroHex] &&
    -- `legacyVerifyCmd` rejects `--ixvm-compiled` combined with legacy pairing flags
    (← legacyVerifyRefuses ["--ixvm-compiled", "c.ixa", "--l3-verifier", "b.json",
                      "--l3-verifier-digest", zeroHex, zeroHex]) &&
    (← legacyVerifyRefuses ["--ixvm-compiled", "c.ixa", "--aggregate", "--aiur-gl", "g.ixa",
                      zeroHex]) &&
    (← legacyVerifyRefuses ["--ixvm-compiled", "c.ixa", "--aggregate", "--aiur-chain", "ch.json",
                      zeroHex]) &&
    parseOk devVerifyCmd ["--ixvm-compiled", "c.ixa", "--dynamic-claim", "d.bin", zeroHex]

  let compressRefusesLegacy ← match Ix.Cli.CompressCmd.legacyCompressBaseCmd.parse [
      "--ixvm-compiled", "c.ixa", "--aiur-gl", "g.ixa", zeroHex] with
    | .ok (_, parsed) =>
      failsSaying (Ix.Cli.CompressCmd.preflight parsed { stark := none }) "cannot be combined"
    | .error _ => pure false
  let compressRefusesNoStark ← match Ix.Cli.CompressCmd.legacyCompressBaseCmd.parse [
      "--ixvm-compiled", "c.ixa", zeroHex] with
    | .ok (_, parsed) =>
      failsSaying (Ix.Cli.CompressCmd.preflight parsed { stark := none }) "ixvm-a"
    | .error _ => pure false

  let parseVerify (args : List String) : IO Cli.Parsed := do
    match verifyCmd.parse args with
    | .ok (_, parsed) => pure parsed
    | .error _ => throw (IO.userError s!"failed to parse verify args {args}")
  let vcAggrVkNeedsIxvmVk ← failsSaying
    (Ix.Cli.FormalAggregate.verifyContext (← parseVerify [
      "--aggregate", "--aggr-vk", "a.vk", "--ixvm-compiled-pin", "p.json", zeroHex]))
    "requires --ixvm-vk"
  let vcAggrVkRejectsIxa ← failsSaying
    (Ix.Cli.FormalAggregate.verifyContext (← parseVerify [
      "--aggregate", "--aggr-vk", "a.vk", "--ixvm-compiled", "c.ixa", zeroHex]))
    "cannot be combined with --ixvm-compiled"
  let vcAggrVkRejectsFixed ← failsSaying
    (Ix.Cli.FormalAggregate.verifyContext (← parseVerify [
      "--aggregate", "--aggr-vk", "a.vk", "--ixvm-vk", "i.vk",
      "--ixvm-compiled-pin", "p.json", "--aggr-mode", "fixed", zeroHex]))
    "cannot be combined with --aggr-mode fixed"
  -- The formal CI environment can already supply an artifact. In that
  -- case the modifier has a source, so require digest validation instead.
  let envSource ← #["IX_IXVM_COMPILED_ARTIFACT", "IX_AIUR_ARTIFACT"].anyM fun name => do
    return ((← IO.getEnv name).getD "") != ""
  let vcModifierRefused ← if envSource then
      failsSaying (Ix.Cli.FormalAggregate.verifyContext (← parseVerify [
        "--aggregate", "--ixvm-compiled-pin", "p.json", "--ixvm-compiled-digest", "bad", zeroHex]))
        "invalid --ixvm-compiled-digest 'bad': expected 64 hex characters"
    else
      failsSaying (Ix.Cli.FormalAggregate.verifyContext (← parseVerify [
        "--aggregate", "--ixvm-compiled-pin", "p.json", zeroHex]))
        "requires --ixvm-compiled"
  let vcUnpinnedRefused ←
    if noCommittedCompiled then
      failsSaying
        (Ix.Cli.FormalAggregate.verifyContext (← parseVerify [
          "--aggregate", "--ixvm-compiled", "c.ixa", zeroHex]))
        "unsigned .ixa.pin.json metadata alone is not a trust anchor"
    else pure true

  -- 6. P0-1: `FormalAggregate.checkAggregatorRowCapHfuel` requires `pinAuthenticated` and `staticHfuelAt2_39Ok` regardless of `row_cap`
  let mkPin (rowCap : Nat) (fuel : Nat) (at239 : Bool) (pinAuth : Bool := true) :
      Ix.Cli.FormalAiur.CompiledIxvmPin := {
    pinPath := "p.pin.json"
    entry := "IxVM::verify_claim"
    packageBlake3 := pkgDigest
    programBlake3 := pkgDigest
    certifiedBuild := true
    certifiedArtifact := true
    paramsEntry := true
    constFold := false
    inlineFuse := false
    fuelEraseMin := fuel
    pinAuthenticated := pinAuth
    certifiedOk := true
    rowCap? := some rowCap
    staticHfuelOk := true
    staticHfuelAt2_39Ok := at239
    vectorized := false
  }
  let pinLow := mkPin (2 ^ 30) (2 ^ 55) false
  let pinHigh := mkPin (2 ^ 30) (2 ^ 61) true
  let pinUnauth := mkPin (2 ^ 30) (2 ^ 61) true false
  let pinMaxValid := mkPin (2 ^ 39) (2 ^ 61) true
  let pinMaxBadHfuel := mkPin (2 ^ 39) (2 ^ 55) false
  let aggrUnauthRefused ← failsSaying
    (discard <| Ix.Cli.FormalAggregate.checkAggregatorRowCapHfuel pinUnauth false false)
    "is unauthenticated"
  let aggrUnauthOptInUncert ← match ← (Ix.Cli.FormalAggregate.checkAggregatorRowCapHfuel pinUnauth true false).toBaseIO with
    | .ok b => pure b
    | .error _ => pure false
  let aggrUnauthOptInDev ← match ← (Ix.Cli.FormalAggregate.checkAggregatorRowCapHfuel pinUnauth false true).toBaseIO with
    | .ok b => pure b
    | .error _ => pure false
  let aggrLowRefused ← failsSaying
    (discard <| Ix.Cli.FormalAggregate.checkAggregatorRowCapHfuel pinLow false)
    "MultiStark::ix_aggr's 2^39 child row limit"
  let aggrLowOptInUncert ← match ← (Ix.Cli.FormalAggregate.checkAggregatorRowCapHfuel pinLow true).toBaseIO with
    | .ok b => pure b
    | .error _ => pure false
  let aggrHighOk ← match ← (Ix.Cli.FormalAggregate.checkAggregatorRowCapHfuel pinHigh false).toBaseIO with
    | .ok b => pure (!b)
    | .error _ => pure false
  let aggrMaxValidOk ← match ← (Ix.Cli.FormalAggregate.checkAggregatorRowCapHfuel pinMaxValid false).toBaseIO with
    | .ok b => pure (!b)
    | .error _ => pure false
  let aggrMaxBadRefused ← failsSaying
    (discard <| Ix.Cli.FormalAggregate.checkAggregatorRowCapHfuel pinMaxBadHfuel false)
    "MultiStark::ix_aggr's 2^39 child row limit"
  let aggrMaxBadOptInUncert ← match ← (Ix.Cli.FormalAggregate.checkAggregatorRowCapHfuel pinMaxBadHfuel true).toBaseIO with
    | .ok b => pure b
    | .error _ => pure false
  let aggrOptNoneRefused ← failsSaying
    (discard <| Ix.Cli.FormalAggregate.checkAggregatorRowCapHfuelOpt none false)
    "missing --ixvm-compiled-pin metadata"
  let aggrOptNoneOptIn ← match ← (Ix.Cli.FormalAggregate.checkAggregatorRowCapHfuelOpt none true).toBaseIO with
    | .ok b => pure b
    | .error _ => pure false
  let aggrOptLowRefused ← failsSaying
    (discard <| Ix.Cli.FormalAggregate.checkAggregatorRowCapHfuelOpt (some pinLow) false)
    "MultiStark::ix_aggr's 2^39 child row limit"
  let aggrOptHighOk ← match ← (Ix.Cli.FormalAggregate.checkAggregatorRowCapHfuelOpt (some pinHigh) false).toBaseIO with
    | .ok b => pure (!b)
    | .error _ => pure false
  let p01Ok :=
    aggrUnauthRefused && aggrUnauthOptInUncert && aggrUnauthOptInDev &&
    aggrLowRefused && aggrLowOptInUncert && aggrHighOk &&
    aggrMaxValidOk && aggrMaxBadRefused && aggrMaxBadOptInUncert &&
    aggrOptNoneRefused && aggrOptNoneOptIn && aggrOptLowRefused && aggrOptHighOk

  -- 7. P1-2 + Wave 5 Track 5A: `CatalogAggregate.catalogTheoremLine` matrix (raw IXAGGR2 + shrunk IXSTARK6 transparent/ZK, handwritten / certified dynamic / certified --fixed-ixvm-vk / uncertified)
  let contains (hay needle : String) : Bool := (hay.splitOn needle).length > 1
  let lineHand := Ix.Cli.CatalogAggregate.catalogTheoremLine vcHand
  let lineHandFixed := Ix.Cli.CatalogAggregate.catalogTheoremLine vcHandFixed
  let lineHandFixedCompact := Ix.Cli.CatalogAggregate.catalogTheoremLine vcHandFixed true false
  let lineHandCompact := Ix.Cli.CatalogAggregate.catalogTheoremLine vcHand true false
  let lineHandZk := Ix.Cli.CatalogAggregate.catalogTheoremLine vcHand true true
  let lineCert := Ix.Cli.CatalogAggregate.catalogTheoremLine vcCert
  let lineCertCompact := Ix.Cli.CatalogAggregate.catalogTheoremLine vcCert true false
  let lineCertZk := Ix.Cli.CatalogAggregate.catalogTheoremLine vcCert true true
  let lineFixed := Ix.Cli.CatalogAggregate.catalogTheoremLine vcFixed
  let lineFixedCompact := Ix.Cli.CatalogAggregate.catalogTheoremLine vcFixed true false
  let lineFixedZk := Ix.Cli.CatalogAggregate.catalogTheoremLine vcFixed true true
  let lineUncert := Ix.Cli.CatalogAggregate.catalogTheoremLine vcUncert
  let lineUncertCompact := Ix.Cli.CatalogAggregate.catalogTheoremLine vcUncert true false
  let lineUncertZk := Ix.Cli.CatalogAggregate.catalogTheoremLine vcUncert true true
  let catalogLineOk :=
    contains lineHand "aggregated_root_catalog_sound" &&
    !contains lineHand "FixedIxvmKey" &&
    contains lineHand "theorem: none" &&
    contains lineHandFixed "aggregated_root_catalog_sound" &&
    contains lineHandFixed "Ix.Cert.Aggr.FixedIxvmKey" &&
    contains lineHandFixed "fixed_ixvm_aggr_parametric_pcd_depth_bits_123" &&
    contains lineHandFixed "theorem: none" &&
    contains lineHandFixedCompact "aggregated_root_catalog_sound" &&
    contains lineHandFixedCompact "Ix.Cert.Aggr.FixedIxvmKey" &&
    contains lineHandFixedCompact "OuterCompact.outerVerify_sound" &&
    contains lineHandCompact "aggregated_root_catalog_sound" &&
    contains lineHandCompact "OuterCompact.outerVerify_sound" &&
    !contains lineHandCompact "outerVerify_zk_sound" &&
    contains lineHandZk "aggregated_root_catalog_sound" &&
    contains lineHandZk "outerVerify_zk_sound_bits_123_7" &&
    contains lineHandZk "Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7" &&
    !contains lineHandZk "outerVerify_sound" &&
    contains lineCert "does not establish full-width v7 acceptance" &&
    contains lineFixed "does not establish full-width v7 acceptance" &&
    contains lineHand "does not establish full-width v7 acceptance" &&
    contains lineCert "Refine.EndToEnd.CompiledIxVMAggrE2E" &&
    contains lineCert "compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip" &&
    contains lineCert "MultiStarkAggrPcd" &&
    !contains lineCert "FixedIxvmKey" &&
    contains lineCert "theorem: none" &&
    !contains lineCert "aggregated_root_catalog_sound" &&
    contains lineFixed "Refine.EndToEnd.CompiledIxVMAggrE2E" &&
    contains lineFixed "compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip" &&
    contains lineFixed "MultiStarkAggrPcd" &&
    contains lineFixed "FixedIxvmKey" &&
    contains lineFixed "theorem: none" &&
    contains lineCertCompact "Refine.EndToEnd.CompiledIxVMOuterE2E" &&
    contains lineCertCompact "compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip" &&
    contains lineCertCompact "OuterCompact.outerVerify_sound" &&
    !contains lineCertCompact "outerVerify_zk_sound" &&
    !contains lineCertCompact "FixedIxvmKey" &&
    contains lineCertCompact "theorem: none" &&
    contains lineFixedCompact "Refine.EndToEnd.CompiledIxVMOuterE2E" &&
    contains lineFixedCompact "compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip" &&
    contains lineFixedCompact "FixedIxvmKey" &&
    contains lineFixedCompact "OuterCompact.outerVerify_sound" &&
    !contains lineFixedCompact "outerVerify_zk_sound" &&
    contains lineFixedCompact "theorem: none" &&
    contains lineCertZk "Refine.EndToEnd.CompiledIxVMOuterE2E" &&
    contains lineCertZk "compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip" &&
    contains lineCertZk "outerVerify_zk_sound_bits_123_7" &&
    contains lineCertZk "Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7" &&
    !contains lineCertZk "outerVerify_sound" &&
    !contains lineCertZk "FixedIxvmKey" &&
    contains lineCertZk "theorem: none" &&
    contains lineFixedZk "Refine.EndToEnd.CompiledIxVMOuterE2E" &&
    contains lineFixedZk "compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip" &&
    contains lineFixedZk "FixedIxvmKey" &&
    contains lineFixedZk "outerVerify_zk_sound_bits_123_7" &&
    contains lineFixedZk "Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7" &&
    !contains lineFixedZk "outerVerify_sound" &&
    contains lineFixedZk "theorem: none" &&
    contains lineUncert "theorem: none" &&
    contains lineUncert "WARNING" &&
    !contains lineUncert "aggregated_root_catalog_sound" &&
    !contains lineUncert "CompiledIxVMAggrE2E" &&
    contains lineUncertCompact "theorem: none" &&
    contains lineUncertCompact "WARNING" &&
    !contains lineUncertCompact "CompiledIxVMOuterE2E" &&
    contains lineUncertZk "theorem: none" &&
    contains lineUncertZk "WARNING" &&
    !contains lineUncertZk "CompiledIxVMOuterE2E" &&
    (let lineCertDev := Ix.Cli.CatalogAggregate.catalogTheoremLine vcCert true false true
     let lineFixedDev := Ix.Cli.CatalogAggregate.catalogTheoremLine vcFixed true true true
     let lineHandDev := Ix.Cli.CatalogAggregate.catalogTheoremLine vcHand true false true
     let lineRawDev := Ix.Cli.CatalogAggregate.catalogTheoremLine vcCertDev false false
     contains lineCertDev "theorem: none" &&
     contains lineCertDev "WARNING: unpinned --dev-keys outer shrinker key" &&
     !contains lineCertDev "CompiledIxVMOuterE2E" &&
     contains lineFixedDev "theorem: none" &&
     contains lineFixedDev "WARNING: unpinned --dev-keys outer shrinker key" &&
     !contains lineFixedDev "CompiledIxVMOuterE2E" &&
     contains lineHandDev "theorem: none" &&
     contains lineHandDev "WARNING: unpinned --dev-keys outer shrinker key" &&
     !contains lineHandDev "aggregated_root_catalog_sound" &&
     contains lineRawDev "Refine.EndToEnd.CompiledIxVMAggrE2E" &&
     contains lineRawDev "theorem: none") &&
    -- Finding 36: single-class literal-class / single-member CheckEnv roots, axiom-bearing
    -- members, open-condition members, and `catalogMemberRoute` shrunk/--dev-keys propagation
    (let catRootClaim := Ix.Claim.catalog (addr "cat-members")
     let singleClassLitRoot := Ix.Claim.checkEnv { mkCtx () with literalClass := true } (addr "r") none
     let singleMemberRoot := Ix.Claim.checkEnv (mkCtx ()) (addr "r") none
     let cleanMember := Ix.Claim.checkEnv (mkCtx ()) (addr "m1") none
     let axiomMember := Ix.Claim.checkEnv { mkCtx () with axioms := some (addr "ax") } (addr "m2") none
     let litMember := Ix.Claim.checkEnv { mkCtx () with literalClass := true } (addr "m3") none
     let assumedMember := Ix.Claim.checkEnv { mkCtx () with bindingAssumed := true } (addr "m4") none
     let custom := Ix.Claim.checkEnv { mkCtx () with binding := addr "custom" } (addr "m5") none
     let noCatalogTheorem (s : String) : Bool :=
       contains s "theorem: none" &&
       !contains s "aggregated_root_catalog_sound" &&
       !contains s "aggr_catalog_VSet" &&
       !contains s "aggr_catalog_vset" &&
       !contains s "CompiledIxVM"
     let ctxs := [(vcHand, false, false), (vcHand, true, false), (vcCert, false, false),
       (vcCert, true, false), (vcCert, true, true), (vcFixed, false, false), (vcFixed, true, true)]
     let singleClassWithheld := ctxs.all fun (vc, comp, zk) =>
       noCatalogTheorem (Ix.Cli.CatalogAggregate.catalogTheoremLine vc comp zk false
         (expected? := some singleClassLitRoot) (memberClaims := #[cleanMember])) &&
       noCatalogTheorem (Ix.Cli.CatalogAggregate.catalogTheoremLine vc comp zk false
         (expected? := some singleMemberRoot) (memberClaims := #[cleanMember]))
     let axiomsWithheld := ctxs.all fun (vc, comp, zk) =>
       noCatalogTheorem (Ix.Cli.CatalogAggregate.catalogTheoremLine vc comp zk false
         (expected? := some catRootClaim) (memberClaims := #[cleanMember, custom])) &&
       noCatalogTheorem (Ix.Cli.CatalogAggregate.catalogTheoremLine vc comp zk false
         (expected? := some catRootClaim) (memberClaims := #[cleanMember, axiomMember])) &&
       noCatalogTheorem (Ix.Cli.CatalogAggregate.catalogTheoremLine vc comp zk false
         (expected? := some catRootClaim) (memberClaims := #[cleanMember, litMember])) &&
       noCatalogTheorem (Ix.Cli.CatalogAggregate.catalogTheoremLine vc comp zk false
         (expected? := some catRootClaim) (memberClaims := #[cleanMember, assumedMember]))
     let cleanCatalogAdmitted :=
       contains (Ix.Cli.CatalogAggregate.catalogTheoremLine vcCert false false false
         (expected? := some catRootClaim) (memberClaims := #[cleanMember]))
         "compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip" &&
       contains (Ix.Cli.CatalogAggregate.catalogTheoremLine vcHand false false false
         (expected? := some catRootClaim) (memberClaims := #[cleanMember]))
         "aggregated_root_catalog_sound"
     let handDevRoute := Ix.Cli.CatalogAggregate.catalogMemberRoute none true false true
     let compDevRoute := Ix.Cli.CatalogAggregate.catalogMemberRoute (some vcCert) true true true
     let compZkRoute := Ix.Cli.CatalogAggregate.catalogMemberRoute (some vcCert) true true false
     let memberRouteOk :=
       handDevRoute == .compressed true false &&
       compDevRoute == .compiledCompressed false true false true &&
       compZkRoute == .compiledCompressed false true false false &&
       statementSays cleanMember (route := handDevRoute)
         ["theorem: none", "WARNING: unpinned --dev-keys outer shrinker key"] &&
       !statementSays cleanMember (route := handDevRoute) ["aggregated_root_checkEnv_sound"] &&
       statementSays cleanMember (route := compDevRoute)
         ["theorem: none", "WARNING: unpinned --dev-keys outer shrinker key"] &&
       !statementSays cleanMember (route := compDevRoute) ["123-bit classical byte-ROM"] &&
       statementSays cleanMember (route := compZkRoute)
         ["CompiledIxVMOuterE2E", "outerVerify_zk_sound_bits_123_7"]
     -- P1-1: CertiWHIR v1 (F9 04 / F9 05) catalog roots must ALWAYS report `theorem: none` with
     -- ZERO attribution to retired v6 `OuterCompact` or `CompiledIxVMOuterE2E` theorems.
     let certiWhirWithheld := ctxs.all fun (vc, _, zk) =>
       let s := Ix.Cli.CatalogAggregate.catalogTheoremLine vc true zk false
         (expected? := some catRootClaim) (memberClaims := #[cleanMember]) (certiWhir := true)
       contains s "theorem: none" &&
       contains s "CertiWHIR v1 (F9 04 / F9 05)" &&
       contains s "PCS proximity" &&
       !contains s "OuterCompact" &&
       !contains s "outerVerify_" &&
       !contains s "CompiledIxVM" &&
       !contains s "aggregated_root_catalog_sound"
     singleClassWithheld && axiomsWithheld && cleanCatalogAdmitted && memberRouteOk && certiWhirWithheld)

  -- 7b. Wave 5: 3-stage Catalog shrunk-STARK `CompressCmd.checkInput` + `admitForCompress`
  let catalogClaim : Ix.Claim := .catalog (addr "catalog-members")
  let dummyCatalogWrapper : Ixon.Proof := { claim := catalogClaim, proof := "IXV7AG0\x00".toUTF8 }
  let checkCatalogStarkOk ← match ← (Ix.Cli.CompressCmd.checkInput dummyCatalogWrapper true).toBaseIO with
    | .ok () => pure true
    | .error _ => pure false
  let checkCatalogNoStarkRefused ← failsSaying
    (Ix.Cli.CompressCmd.checkInput dummyCatalogWrapper false)
    "KZG/SNARK compression requires an aggregate CheckEnv proof"
  let compressParsedStark ← match compressCmd.parse ["--mode", "stark", zeroHex] with
    | .ok (_, parsed) => pure parsed
    | .error _ => throw (IO.userError "failed to parse compress --mode stark")
  let admitCatalogStarkOk ← match ←
      (Ix.Cli.CompressCmd.admitForCompress compressParsedStark catalogClaim true
        (.compiledAggregated false false)).toBaseIO with
    | .ok stmt => pure (contains stmt "kind: catalog" && contains stmt "ix verify --aggregate --ixc")
    | .error _ => pure false
  let admitCatalogNoStarkRefused ← failsSaying
    (discard <| Ix.Cli.CompressCmd.admitForCompress compressParsedStark catalogClaim false .aggregate)
    "KZG/SNARK compression requires an aggregate CheckEnv proof"
  let standaloneAdmitStillRefusesCatalog ← failsSaying
    (discard <| Ix.Cli.ClaimPolicy.admit compressParsedStark catalogClaim (route := .aggregate))
    "verify it with --aggregate --ixc"
  let admitNonCatalogStillEnforced ← failsSaying
    (discard <| Ix.Cli.CompressCmd.admitForCompress compressParsedStark
      (.eval (mkCtx ()) (addr "in") (addr "out") none) true .aggregate)
    "--allow-eval-claim"
  let compressCatalogOk :=
    checkCatalogStarkOk && checkCatalogNoStarkRefused &&
    admitCatalogStarkOk && admitCatalogNoStarkRefused &&
    standaloneAdmitStillRefusesCatalog && admitNonCatalogStillEnforced

  -- 8. P1-5 & Wave 11: `StarkShrinker` header mode/lowering inspection, `parseTiling2PinnedMeta`,
  --    pure-Lean `--dynamic-vk` mode helper, updated notices, and `--outer-vk`/`--outer-meta` CLI flags
  let hdrOk :=
    Ix.Cli.StarkShrinker.aiurEnvelopeIsZk ("IXSTARK6\x00".toUTF8 ++ ⟨#[3, 0, 0, 0, 0, 0, 1]⟩) == some false &&
    Ix.Cli.StarkShrinker.aiurEnvelopeIsZk ("IXSTARK6\x00".toUTF8 ++ ⟨#[3, 0, 0, 0, 0, 0, 2]⟩) == some true &&
    Ix.Cli.StarkShrinker.aiurEnvelopeIsZk ("IXSTARK6\x00".toUTF8 ++ ⟨#[3, 0, 0, 0, 0, 0, 9]⟩) == none &&
    Ix.Cli.StarkShrinker.aiurEnvelopeIsZk ("IXSTARK6\x00".toUTF8 ++ ⟨#[2, 0, 0, 0, 0, 0, 2]⟩) == none &&
    Ix.Cli.StarkShrinker.aiurEnvelopeIsZk ("IXSTARK6\x00".toUTF8) == none &&
    Ix.Cli.StarkShrinker.aiurEnvelopeLowering ("IXSTARK6\x00".toUTF8 ++ ⟨#[3, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1]⟩) == some .leanWideV1 &&
    Ix.Cli.StarkShrinker.aiurEnvelopeLowering ("IXSTARK6\x00".toUTF8 ++ ⟨#[3, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2]⟩) == some .compiledTraceV1 &&
    Ix.Cli.StarkShrinker.aiurEnvelopeLowering ("IXSTARK6\x00".toUTF8 ++ ⟨#[3, 0, 0, 0, 0, 0, 2, 1, 1, 8, 3]⟩) == some .leanTiling2V1 &&
    Ix.Cli.StarkShrinker.aiurEnvelopeLowering ("IXSTARK6\x00".toUTF8 ++ ⟨#[3, 0, 0, 0, 0, 0, 1, 1, 1, 1, 9]⟩) == none &&
    Ix.Cli.StarkShrinker.aiurEnvelopeLowering ("IXSTARK6\x00".toUTF8 ++ ⟨#[3, 0, 0, 0, 0, 0, 1, 1, 1, 1]⟩) == none

  let mkHopPinJson (hex : String) : String :=
    "{\"vk_digest\":\"" ++ hex ++ "\",\"entry_call_channel\":1,\"entry_fn_index\":0,\"tiling2_claim_shape\":null}"
  let sevenHopPinsJson := ",".intercalate (List.replicate 7 (mkHopPinJson zeroHex))
  let eightHopPinsJson := ",".intercalate (List.replicate 8 (mkHopPinJson zeroHex))
  let meta1Hop :=
    "{\"entrypoint\":\"MultiStark::verify_multi_stark_proof\",\"shard_width\":8," ++
    "\"request_template\":[[100,7,0,0,0,0,0,0],[101,7,0,0,0,0,0,0],[102,7,0,0,0,0,0,0]]," ++
    "\"hop_pins\":[]}"
  let metaMissingHopPins :=
    "{\"entrypoint\":\"MultiStark::verify_multi_stark_proof\",\"shard_width\":8," ++
    "\"request_template\":[[100,7,0,0,0,0,0,0],[101,7,0,0,0,0,0,0],[102,7,0,0,0,0,0,0]]}"
  let meta8Hop :=
    "{\"entrypoint\":\"CompressWrap::verify_root\",\"shard_width\":8," ++
    "\"request_template\":[[100,7,0,0,0,0,0,0],[101,7,0,0,0,0,0,0],[102,7,0,0,0,0,0,0]]," ++
    "\"hop_pins\":[" ++ sevenHopPinsJson ++ "]}"
  let meta9Hop :=
    "{\"entrypoint\":\"CompressWrap::verify_root\",\"shard_width\":8," ++
    "\"request_template\":[[100,7,0,0,0,0,0,0]]," ++
    "\"hop_pins\":[" ++ eightHopPinsJson ++ "]}"
  let metaBadMultiEntry :=
    "{\"entrypoint\":\"MultiStark::verify_multi_stark_proof\",\"shard_width\":8," ++
    "\"request_template\":[[100,7,0,0,0,0,0,0]]," ++
    "\"hop_pins\":[" ++ mkHopPinJson zeroHex ++ "]}"
  let tiling2MetaOk :=
    (match Ix.Cli.StarkShrinker.parseTiling2PinnedMeta meta1Hop with
      | .ok m => !m.statementRoot && m.hopPins.isEmpty && m.spec.shardWidth == 8
      | .error _ => false) &&
    (Ix.Cli.StarkShrinker.parseTiling2PinnedMeta metaMissingHopPins).isOk == false &&
    (match Ix.Cli.StarkShrinker.parseTiling2PinnedMeta meta8Hop with
      | .ok m => m.statementRoot && m.hopPins.length == 7 && m.spec.shardWidth == 8
      | .error _ => false) &&
    (Ix.Cli.StarkShrinker.parseTiling2PinnedMeta meta9Hop).isOk == false &&
    (Ix.Cli.StarkShrinker.parseTiling2PinnedMeta metaBadMultiEntry).isOk == false &&
    !parseOk verifyCmd ["--outer-vk", "outer.vk", "--outer-vk-digest", zeroHex, "--outer-meta", "outer.json", zeroHex] &&
    parseOk devVerifyCmd ["--outer-vk", "outer.vk", "--outer-vk-digest", zeroHex, "--outer-meta", "outer.json", zeroHex] &&
    parseOk devVerifyCmd ["--outer-vk", "outer.vk", "--outer-vk-digest", zeroHex, "--outer-meta", "outer.json", "--outer-meta-digest", zeroHex, zeroHex]

  -- 8b. Outer-input pinning (`--outer-meta-digest`), `OuterInputs` FFI cross-check, and `--dev-keys` outer notice
  let sampleMetaBytes := meta1Hop.toUTF8
  let sampleMetaAddrV05 := AddressV05.blake3 sampleMetaBytes
  let sampleMetaAddr := Address.blake3 sampleMetaBytes
  let sampleMetaHex := toString sampleMetaAddrV05
  let outerMetaPinOk :=
    (match Ix.Cli.FormalAggregate.checkOuterInputPin "proof" "outer-meta" "outer-meta-digest"
        sampleMetaBytes none (some sampleMetaHex) false with
      | .ok d => d == sampleMetaAddrV05.hash
      | .error _ => false) &&
    (match Ix.Cli.FormalAggregate.checkOuterInputPin "proof" "outer-meta" "outer-meta-digest"
        sampleMetaBytes none (some zeroHex) false with
      | .error e => contains e "not --outer-meta-digest"
      | .ok _ => false) &&
    (match Ix.Cli.FormalAggregate.checkOuterInputPin "proof" "outer-meta" "outer-meta-digest"
        sampleMetaBytes none (some "not-hex") false with
      | .error e => contains e "--outer-meta-digest"
      | .ok _ => false) &&
    (match Ix.Cli.FormalAggregate.checkOuterInputPin "proof" "outer-meta" "outer-meta-digest"
        sampleMetaBytes (some sampleMetaAddr) none false with
      | .ok d => d == sampleMetaAddr.hash
      | .error _ => false) &&
    (match Ix.Cli.FormalAggregate.checkOuterInputPin "proof" "outer-meta" "outer-meta-digest"
        sampleMetaBytes none none false with
      | .error e => contains e "--outer-meta-digest"
      | .ok _ => false) &&
    (match Ix.Cli.FormalAggregate.checkOuterInputPin "proof" "outer-meta" "outer-meta-digest"
        sampleMetaBytes none none true with
      | .ok d => d.isEmpty
      | .error _ => false)

  let pinnedVk := "pinned-outer-vk-bytes".toUTF8
  let mkOuter (zk : Bool) (key fixed : ByteArray) (profile : String := "balanced")
      (proof : ByteArray := "outer-proof-bytes".toUTF8) : Ix.Cli.StarkShrinker.OuterInputs := {
    zk, profile, key, claims := ByteArray.empty, proof, fixed
  }
  let outerInputsCheckOk :=
    !(Ix.Cli.FormalAggregate.validateOuterInputs "p" .compiledTraceV1 (some false) none
      (mkOuter false pinnedVk "wide-fixed".toUTF8)).isOk &&
    (Ix.Cli.FormalAggregate.validateOuterInputs "p" .leanTiling2V1 (some false) (some pinnedVk)
      (mkOuter false pinnedVk ByteArray.empty) (some "balanced")).isOk &&
    (Ix.Cli.FormalAggregate.validateOuterInputs "p" .leanTiling2V1 (some true) (some pinnedVk)
      (mkOuter true pinnedVk ByteArray.empty) (some "balanced")).isOk &&
    !(Ix.Cli.FormalAggregate.validateOuterInputs "p" .leanTiling2V1 (some false) (some pinnedVk)
      (mkOuter false pinnedVk ByteArray.empty "fast") (some "balanced")).isOk &&
    !(Ix.Cli.FormalAggregate.validateOuterInputs "p" .leanTiling2V1 (some false) (some pinnedVk)
      (mkOuter false pinnedVk ByteArray.empty "balanced" ByteArray.empty) (some "balanced")).isOk &&
    !(Ix.Cli.FormalAggregate.validateOuterInputs "p" .leanTiling2V1 (some false) (some pinnedVk)
      (mkOuter true pinnedVk ByteArray.empty) (some "balanced")).isOk &&
    !(Ix.Cli.FormalAggregate.validateOuterInputs "p" .leanTiling2V1 none (some pinnedVk)
      (mkOuter false pinnedVk ByteArray.empty) (some "balanced")).isOk &&
    !(Ix.Cli.FormalAggregate.validateOuterInputs "p" .leanTiling2V1 (some false) (some pinnedVk)
      (mkOuter false "wrong-vk".toUTF8 ByteArray.empty) (some "balanced")).isOk &&
    !(Ix.Cli.FormalAggregate.validateOuterInputs "p" .leanTiling2V1 (some false) (some pinnedVk)
      (mkOuter false pinnedVk "nonempty-fixed".toUTF8) (some "balanced")).isOk &&
    (Ix.Cli.FormalAggregate.validateOuterInputs "p" .compiledTraceV1 (some false) none
      (mkOuter false pinnedVk "wide-fixed".toUTF8) (some "balanced")).isOk &&
    (Ix.Cli.FormalAggregate.validateOuterInputs "p" .leanWideV1 (some true) none
      (mkOuter true pinnedVk "wide-fixed".toUTF8) (some "balanced")).isOk &&
    !(Ix.Cli.FormalAggregate.validateOuterInputs "p" .compiledTraceV1 (some false) none
      (mkOuter false pinnedVk ByteArray.empty) (some "balanced")).isOk &&
    !(Ix.Cli.FormalAggregate.validateOuterInputs "p" .leanWideV1 (some true) none
      (mkOuter true pinnedVk ByteArray.empty) (some "balanced")).isOk

  let synthShrinkerHex := String.ofList (List.replicate 64 'a')
  let syntheticShrinkerPins : String :=
    String.intercalate "\n" (
      [false, true].flatMap fun zk =>
        ["balanced", "fast", "compact"].map fun prof =>
          s!"shrinker {if zk then "stark-zk" else "stark"} {prof} 1 compiled-trace-v1 {synthShrinkerHex}"
    ) ++ "\n"
  let widePinsOk :=
    (Ix.Cli.StarkShrinker.widePin Ix.Cli.StarkShrinker.pinText false "balanced").isOk == false &&
    [false, true].all fun zk =>
      [("balanced", 58, 28), ("fast", 62, 24), ("compact", 55, 30)].all fun (profile, nq, pow) =>
        match Ix.Cli.StarkShrinker.widePin syntheticShrinkerPins zk profile with
        | .error _ => false
        | .ok pin =>
          let payload := "payload".toUTF8
          let params := [4, 0, 8, 3, nq, 0, pow, 0, 0].foldl
            Ix.Cert.MultiStark.StarkKey.pushU16LE ByteArray.empty
          let header := Ix.Cli.StarkShrinker.magic ++
            (⟨#[3, 0, 6, 0, 3, 0, if zk then 2 else 1, 1, 1, 1, 2]⟩ : ByteArray) ++
            params ++ pin ++ (⟨Array.replicate 65 0⟩ : ByteArray)
          let packet := Ix.Cert.MultiStark.StarkKey.pushU64LE header payload.size ++ payload
          let validate := fun env key =>
            Ix.Cli.StarkShrinker.pinnedWideEntry (fun _ key => some (key, 0)) env key syntheticShrinkerPins
          let changed := pin[0]! ^^^ 1
          (validate packet pin).toOption == some 0 &&
          !(validate packet (pin.set! 0 changed)).isOk &&
          !(validate (packet.set! 38 changed) pin).isOk &&
          !(validate (packet.set! 18 2) pin).isOk &&
          !(validate (packet.set! 134 1) pin).isOk &&
          (Ix.Cli.StarkShrinker.checkPayload packet payload).isOk &&
          !(Ix.Cli.StarkShrinker.checkPayload packet "changed".toUTF8).isOk &&
          !(Ix.Cli.StarkShrinker.checkPayload (packet.set! 135 0) payload).isOk &&
          !(Ix.Cli.StarkShrinker.checkPayload (packet.push 0) payload).isOk
  let fixedMemsegOk :=
    let keyV7Memseg := Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV7Vk {
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 2,
      nodes := #[.const 1, .const 16], zeros := #[], lookups := #[⟨0, #[1]⟩]
    }
    (Ix.Cli.FormalAiur.checkFixedIxvmMemseg
      Ix.Cert.MultiStark.StarkKey.sampleValidV7FullVk).isOk &&
      (match Ix.Cli.FormalAiur.checkFixedIxvmMemseg keyV7Memseg with
      | .ok _ => false
      | .error e => contains e "forbidden MEMSEG") &&
      (match Ix.Cli.FormalAiur.checkFixedIxvmMemseg
          (Ix.Cert.MultiStark.StarkKey.sampleValidV6Vk 128) with
      | .ok _ => false
      | .error e => contains e "Protocol v6")
  let vkArityOk :=
    let mkKey (ambiguous : Bool) := Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV7Vk {
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 4,
      nodes := #[.const 1, .const 7, .const 8, .const 0], zeros := #[],
      lookups := #[⟨0, #[0, 1, 3, 3, 3]⟩, ⟨0, #[0, if ambiguous then 1 else 2, 3, 3, 3, 3]⟩]
    }
    let keyAddr := addr "vk"
    let check (ambiguous : Bool) (i : UInt64) (nout : UInt32) :=
      (checkExternalVkDynamicArities (mkKey ambiguous) keyAddr
        #[{ vkDigest := keyAddr, entryIdx := i, numInputs := 2, numOutputs := nout }]).isOk
    check false 7 1 && check false 8 2 && !check false 7 2 && !check false 9 1 && !check true 7 1
  let pureVkOnlyOk ← match ← (Ix.Cli.ClaimPolicy.validateExternalVkBytesForMode ByteArray.empty true).toBaseIO with
    | .ok _ => pure false
    | .error e =>
      pure (match Ix.Cli.ClaimPolicy.validateExternalVkBytesPure ByteArray.empty with
        | .error pureErr => toString e == pureErr
        | .ok _ => false)

  -- 8c. Wave 16 Finding 2 (Pure Protocol v7 layout-8): External-VK admission & quotientFits
  --     negative controls. Prove ALL 4 adversarial Pure v7 VKs (plus retired v6 layout-7) are
  --     rejected by BOTH pure-Lean `StarkKey.validateV7` AND `validateExternalVkBytesForMode ... true`:
  --     (1) 65-node `isTransition^(2^64)` graph, (2) `main_width == 0`,
  --     (3) `preprocessed_height = 2^31` at `log_blowup = 3`, (4) `zetaBound > ROUND_BUDGET`.
  let mkTransAttack : ByteArray := Id.run do
    let mut nodes : Array Ix.Cert.MultiStark.StarkKey.GraphNode := #[.isTransition]
    for i in [0:64] do
      nodes := nodes.push (.mul i i)
    return Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV7Vk {
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
      nodes, zeros := #[64], lookups := #[]
    }
  let mkMainWidthZeroAttack : ByteArray :=
    Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV7Vk {
      mainWidth := 0, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
      nodes := #[], zeros := #[], lookups := #[]
    }
  let mkPrepHeight31Attack : ByteArray :=
    Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV7Vk {
      mainWidth := 1, preprocessedWidth := 1, preprocessedHeight := 2 ^ 31,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
      nodes := #[], zeros := #[], lookups := #[]
    } 3
  let mkZetaOverflowAttack : ByteArray := Id.run do
    let mut nodes : Array Ix.Cert.MultiStark.StarkKey.GraphNode := #[.var .main .current 0]
    for i in [0:31] do
      nodes := nodes.push (.mul i i)
    -- Node 32 has degree 3 * 2^30 ≤ u32::MAX (passes recomputeDegrees?), while at
    -- log_blowup = 3 (maxLogDeg = 29) 5 * zetaBound = 15 * 2^60 > ROUND_BUDGET (≈ 6 * 2^61).
    nodes := nodes.push (.mul 31 30)
    return Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV7Vk {
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
      nodes, zeros := #[], lookups := #[]
    }
  let vkAttackRejected (bytes : ByteArray) (needle : String) : IO Bool := do
    let pureRej := match Ix.Cert.MultiStark.StarkKey.validateV7 bytes with
      | .error e => contains e needle
      | .ok _ => false
    let modeRej ← failsSaying
      (discard <| Ix.Cli.ClaimPolicy.validateExternalVkBytesForMode bytes true)
      needle
    return pureRej && modeRej
  let vkSelfTestsOk := Ix.Cert.MultiStark.StarkKey.runSelfTests.isOk
  let vkValidSampleOk ← match ← (Ix.Cli.ClaimPolicy.validateExternalVkBytesForMode
      Ix.Cert.MultiStark.StarkKey.sampleValidV7FullVk true).toBaseIO with
    | .ok d => pure (d.hash.size == 64)
    | .error _ => pure false
  let vkV6Rejected ← vkAttackRejected (Ix.Cert.MultiStark.StarkKey.sampleValidV6Vk 128) "Protocol v6"
  let vkAtk1Rejected ← vkAttackRejected mkTransAttack "quotientFits"
  let vkAtk2Rejected ← vkAttackRejected mkMainWidthZeroAttack "main_width == 0"
  let vkAtk3Rejected ← vkAttackRejected mkPrepHeight31Attack "preprocessed_height exceeds"
  let vkAtk4Rejected ← vkAttackRejected mkZetaOverflowAttack "Admissible.pinningOk"
  let externalVkAdmissionOk :=
    vkSelfTestsOk && vkValidSampleOk && vkV6Rejected &&
    vkAtk1Rejected && vkAtk2Rejected && vkAtk3Rejected && vkAtk4Rejected
  let noticesOk :=
    [Ix.Cli.BatchVerifier.outerLeanNotice, Ix.Cli.BatchVerifier.outerZkNotice].all (fun msg =>
      contains msg "checkLinked" && contains msg "witness tree" &&
      contains msg "MultiStarkAggrPcd.outerShrink_relativized_pcd") &&
    contains Ix.Cli.BatchVerifier.outerLeanNotice "strict Lean outer verifier" &&
    contains Ix.Cli.BatchVerifier.outerLeanNotice "OuterCompact.outerVerify_sound" &&
    contains Ix.Cli.BatchVerifier.outerLeanNotice "fixed-root hypothesis" &&
    contains Ix.Cli.BatchVerifier.outerLeanNotice "Refine.EndToEnd.CompiledIxVMOuterE2E" &&
    !contains Ix.Cli.BatchVerifier.outerLeanNotice "outerKeyChecksPinnedVk" &&
    !contains Ix.Cli.BatchVerifier.outerLeanNotice "OuterCompact.outerAcceptsStrict" &&
    !contains Ix.Cli.BatchVerifier.outerLeanNotice "rests on the recursive-composition heuristic" &&
    contains Ix.Cli.BatchVerifier.outerZkNotice "OuterCompact.outerAcceptsStrict" &&
    contains Ix.Cli.BatchVerifier.outerZkNotice "outerVerify_zk_sound_pinnedVk_bits_123_7" &&
    Ix.Cli.BatchVerifier.outerNoticeFor .lean false false == Ix.Cli.BatchVerifier.outerLeanNotice &&
    Ix.Cli.BatchVerifier.outerNoticeFor .lean true false == Ix.Cli.BatchVerifier.outerZkNotice &&
    Ix.Cli.BatchVerifier.outerNoticeFor .lean false true == Ix.Cli.BatchVerifier.outerDevKeysNotice &&
    contains (Ix.Cli.BatchVerifier.outerNoticeFor .lean true true) Ix.Cli.BatchVerifier.zkInProgressNotice &&
    contains (Ix.Cli.BatchVerifier.outerNoticeFor .lean true true) Ix.Cli.BatchVerifier.outerDevKeysNotice &&
    Ix.Cli.BatchVerifier.outerNoticeFor .rust false false == Ix.Cli.BatchVerifier.rustOnlyNotice &&
    contains (Ix.Cli.BatchVerifier.outerNoticeFor .rust true true) Ix.Cli.BatchVerifier.zkInProgressNotice &&
    contains (Ix.Cli.BatchVerifier.outerNoticeFor .rust true true) Ix.Cli.BatchVerifier.rustOnlyNotice &&
    contains Ix.Cli.BatchVerifier.outerDevKeysNotice "WARNING" &&
    contains Ix.Cli.BatchVerifier.outerDevKeysNotice "--dev-keys" &&
    contains Ix.Cli.BatchVerifier.outerDevKeysNotice "non-production" &&
    !contains Ix.Cli.BatchVerifier.outerDevKeysNotice "124" &&
    !contains Ix.Cli.BatchVerifier.outerDevKeysNotice "123.7" &&
    !contains Ix.Cli.BatchVerifier.outerDevKeysNotice "outerVerify_sound" &&
    !contains Ix.Cli.BatchVerifier.outerDevKeysNotice "outerVerify_zk_sound" &&
    !contains Ix.Cli.BatchVerifier.outerDevKeysNotice "CompiledIxVMOuterE2E"

  -- 10. Newly wired CLI flags & `ix dev` `--dev-keys` parity (moved off release commands)
  let devProveClaimCmd := Ix.Cli.Options.withFlags Ix.Cli.ProveCmd.proveClaimCmd Ix.Cli.Options.ixvmDevFlags
  let devProveEnvCmd := Ix.Cli.Options.withFlags Ix.Cli.ProveCmd.proveEnvCmd Ix.Cli.Options.ixvmDevFlags
  let devProveBindingCmd := Ix.Cli.Options.withFlags proveBindingCmd Ix.Cli.Options.ixvmDevFlags
  let extraCliFlagsOk :=
    parseOk devProveClaimCmd [
      "--ixvm-compiled", "c.ixa", "--dev-keys"
    ] &&
    parseOk devProveEnvCmd [
      "--ixvm-compiled", "c.ixa", "--dev-keys", "e.ixe"
    ] &&
    parseOk devAggregateCmd [
      "--ixvm-compiled", "c.ixa", "--dev-keys", "--ixe", "e.ixe", "--ixes", "e.ixes"
    ] &&
    parseOk devCheckVmCmd [
      "--ixvm-compiled", "c.ixa", "--ixvm-compiled-pin", "c.pin",
      "--ixvm-compiled-digest", zeroHex, "--ixvm-compiled-vk-digest", zeroHex,
      "--ixvm-compiled-entry", "0", "--allow-uncertified-ixvm", "--dev-keys"
    ] &&
    parseOk devProveBindingCmd [
      "--ixvm-compiled", "c.ixa", "--ixvm-compiled-pin", "c.pin",
      "--ixvm-compiled-digest", zeroHex, "--ixvm-compiled-vk-digest", zeroHex,
      "--ixvm-compiled-entry", "0", "--allow-uncertified-ixvm", "--dev-keys", "e.ixe"
    ] &&
    parseOk Ix.Cli.RefineCmd.shardRefineCmd [
      "--ixes", "m.ixes", "--out", "o.ixes",
      "--ixvm-compiled", "c.ixa", "--ixvm-compiled-pin", "c.pin",
      "--ixvm-compiled-digest", zeroHex, "--ixvm-compiled-vk-digest", zeroHex,
      "--ixvm-compiled-entry", "0", "e.ixe"
    ] &&
    parseOk codegenCmd [
      "--check", "--ixvm-compiled", "c.ixa", "--ixvm-compiled-pin", "c.pin",
      "--ixvm-compiled-digest", zeroHex, "--ixvm-compiled-vk-digest", zeroHex,
      "--ixvm-compiled-entry", "0", "--allow-uncertified-ixvm", "--dev-keys"
    ]

  -- 11. Wave 6 Track 6E: `--dev-keys` fails closed without `--ixvm-compiled` (or `--compress` on `ix dev prove env`),
  --     and direct `ix dev prove env --ixvm-compiled --dev-keys` clears the `ProveCmd` guard cleanly.
  let runExitsNonZero (cmd : Cli.Cmd) (fn : Cli.Parsed → IO UInt32) (args : List String) : IO Bool := do
    match cmd.parse args with
    | .ok (_, parsed) => return (← fn parsed) != 0
    | .error _ => return false
  let proveDirectDevKeysPassesGuard ← match devProveEnvCmd.parse [
      "--ixvm-compiled", "c.ixa", "--dev-keys", "--plan-only", "e.ixe"] with
    | .ok (_, parsed) =>
      let (out, rc) ← IO.FS.withIsolatedStreams (Ix.Cli.ProveCmd.runProveEnvCmd parsed)
      pure (rc != 0 && (out.splitOn "--ixes").length > 1)
    | .error _ => pure false
  let hasEnvCustomIxvm ← Ix.Cli.FormalAiur.hasExplicitCustomIxvm default
  let formalAiurRunRefusesBareDevKeys ←
    if hasEnvCustomIxvm then pure true
    else match devCheckVmCmd.parse ["--dev-keys"] with
      | .ok (_, parsed) =>
        failsSaying (discard <| Ix.Cli.FormalAiur.run parsed false)
          "--dev-keys requires an explicit custom IxVM artifact"
      | .error _ => pure false
  let ixvmADevKeysRefused ← match devCheckVmCmd.parse ["--backend", "ixvm-a", "--dev-keys"] with
    | .ok (_, parsed) =>
      failsSaying (Ix.Cli.FormalAiur.checkDevKeysIxvmGuard parsed)
        "--dev-keys is not supported with --backend ixvm-a"
    | .error _ => pure false
  let bareDevKeyCmdsOk ←
    if hasEnvCustomIxvm then pure true
    else pure <|
      (← runExitsNonZero devProveClaimCmd Ix.Cli.ProveCmd.runProveClaimCmd ["--dev-keys"]) &&
      (← runExitsNonZero devProveEnvCmd Ix.Cli.ProveCmd.runProveEnvCmd ["--dev-keys", "e.ixe"]) &&
      (← runExitsNonZero devProveBindingCmd Ix.Cli.ProveBindingCmd.runProveBinding ["--dev-keys", "e.ixe"]) &&
      (← runExitsNonZero devCheckVmCmd Ix.Cli.CheckCmd.runCheckVmCmd ["--dev-keys"]) &&
      (← runExitsNonZero devAggregateCmd Ix.Cli.AggregateCmd.runAggregateCmd ["--dev-keys"]) &&
      (← runExitsNonZero codegenCmd Ix.Cli.CodegenCmd.runCodegenCmd ["--check", "--dev-keys"])
  let devKeysFailClosedOk :=
    proveDirectDevKeysPassesGuard &&
    formalAiurRunRefusesBareDevKeys &&
    ixvmADevKeysRefused &&
    bareDevKeyCmdsOk

  -- 12. Default IxVM-C vs `--backend ixvm-a`: mutual exclusion, legacy pairing refusal, and
  --     `extractAggrEmbeddedAllowedWords` cross-backend preamble inspection.
  let ixvmAConflictOk :=
    (← runExitsNonZero verifyCmd Ix.Cli.VerifyCmd.runVerifyCmd ["--backend", "ixvm-a", "--ixvm-compiled", "c.ixa", zeroHex]) &&
    (← runExitsNonZero devVerifyCmd Ix.Cli.VerifyCmd.runDevVerifyCmd ["--backend", "ixvm-a", "--allow-uncertified-ixvm", zeroHex]) &&
    (← runExitsNonZero Ix.Cli.ProveCmd.proveClaimCmd Ix.Cli.ProveCmd.runProveClaimCmd ["--backend", "ixvm-a", "--ixvm-compiled", "c.ixa"]) &&
    (← runExitsNonZero Ix.Cli.CheckCmd.checkVmCmd Ix.Cli.CheckCmd.runCheckVmCmd ["--backend", "ixvm-a", "--ixvm-compiled", "c.ixa"]) &&
    (← runExitsNonZero proveBindingCmd Ix.Cli.ProveBindingCmd.runProveBinding ["--backend", "ixvm-a", "--ixvm-compiled", "c.ixa", "e.ixe"]) &&
    (← runExitsNonZero aggregateCmd Ix.Cli.AggregateCmd.runAggregateCmd ["--backend", "ixvm-a", "--ixvm-compiled", "c.ixa"]) &&
    (← runExitsNonZero compressCmd Ix.Cli.CompressCmd.runCompressCmd ["--backend", "ixvm-a", "--ixvm-compiled", "c.ixa", "--mode", "stark", zeroHex]) &&
    (← runExitsNonZero codegenCmd Ix.Cli.CodegenCmd.runCodegenCmd ["--backend", "ixvm-a", "--ixvm-compiled", "c.ixa", "--check"]) &&
    (← runExitsNonZero Ix.Cli.RefineCmd.shardRefineCmd Ix.Cli.RefineCmd.runShardRefineCmd
      ["--ixes", "m.ixes", "--out", "o.ixes", "--backend", "ixvm-a", "--ixvm-compiled", "c.ixa", "e.ixe"]) &&
    (← match verifyCmd.parse ["--backend", "ixvm-a", "--ixvm-compiled-digest", zeroHex, zeroHex] with
      | .ok (_, parsed) =>
        failsSaying (Ix.Cli.FormalAiur.rejectIxvmACompiledConflict parsed)
          "--backend ixvm-a cannot be combined with"
      | .error _ => pure false)
  let defaultLegacyRefused ← match Ix.Cli.CompressCmd.legacyCompressBaseCmd.parse ["--aiur-gl", "g.ixa", zeroHex] with
    | .ok (_, parsed) =>
      failsSaying (Ix.Cli.CompressCmd.preflight parsed { stark := none }) "ixvm-a"
    | .error _ => pure false
  let u64le (n : Nat) : ByteArray :=
    ⟨(List.range 8).toArray.map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256)⟩
  let allowedWords : Array Nat := (Array.range 16).map (fun i => 11 * (i + 1))
  let claimWords : Array Nat := #[1, 0] ++ allowedWords ++ Array.range 16
  let synthPreamble : ByteArray := Id.run do
    let mut out := u64le 1 ++ u64le 1 ++ ⟨#[1]⟩ ++ u64le 0 ++ u64le 1 ++ ⟨#[10]⟩ ++
      u64le 1 ++ u64le claimWords.size
    for w in claimWords do out := out ++ u64le w
    return out
  let extractAllowedOk :=
    Ix.Cli.FormalAggregate.extractAggrEmbeddedAllowedWords synthPreamble == some allowedWords &&
    (Ix.Cli.FormalAggregate.extractAggrEmbeddedAllowedWords (synthPreamble.extract 0 10)).isNone

  let aggrKeyDigest := Ix.Cli.FormalKeys.keyDigest aggrKey
  let aggrKeyB2m16 := Ix.Cli.FormalKeys.keyDigestB2m16 aggrKey
  let synthIxvmPin : Ix.Cli.FormalKeys.Pin :=
    { program := Ix.Cli.FormalKeys.compiledIxvmProgram, identity := toString pkgDigest,
      key := ixvmKeyDigest, keyB2m16 := some ixvmKeyB2m16, entry := some 0 }
  let synthAggrPin : Ix.Cli.FormalKeys.Pin :=
    { program := Ix.Cli.FormalKeys.compiledAggrProgram, identity := zeroHex,
      key := aggrKeyDigest, keyB2m16 := some aggrKeyB2m16, entry := some 0 }
  let v7ParamsLine := Ix.Cli.FormalKeys.parametersLine
  let aggrCParseOk :=
    (Ix.Cli.FormalKeys.parse s!"{v7ParamsLine}\n{Ix.Cli.FormalKeys.compiledAggrProgram} {zeroHex} {aggrKeyDigest} 0\n").isOk &&
    !(Ix.Cli.FormalKeys.parse s!"{v7ParamsLine}\n{Ix.Cli.FormalKeys.compiledAggrProgram} {zeroHex} {aggrKeyDigest}\n").isOk &&
    !(Ix.Cli.FormalKeys.parse s!"parameters log_blowup 2 num_queries 128\naggregation-c {zeroHex} {aggrKeyDigest} 0\n").isOk &&
    !(Ix.Cli.FormalKeys.parse s!"{v7ParamsLine}\naggregation-c {zeroHex} {aggrKeyDigest} 0\n").isOk &&
    !(Ix.Cli.FormalKeys.parse s!"{v7ParamsLine}\nshrinker stark compact 1 compiled-trace-v1 {zeroHex}\n").isOk
  let aggrCCommittedOk ← match ← (Ix.Cli.FormalKeys.pinnedAllowedForCommittedCompiledFixedIxvmAggr
      aggrKey 0 (some ixvmKeyHash) (some synthIxvmPin) (some (some synthAggrPin))).toBaseIO with
    | .ok blob => pure (blob == expectedAllowed)
    | .error _ => pure false
  let aggrCVkOk ← match ← (Ix.Cli.FormalKeys.pinnedAllowedForCommittedCompiledFixedIxvmAggrVk
      aggrKey 0 (some synthIxvmPin) (some synthAggrPin)).toBaseIO with
    | .ok blob => pure (blob == expectedAllowed)
    | .error _ => pure false
  let aggrCWrongKeyFail ← failsSaying
    (Ix.Cli.FormalKeys.pinnedAllowedForCommittedCompiledFixedIxvmAggr
      "wrong-aggr-vk".toUTF8 0 (some ixvmKeyHash) (some synthIxvmPin) (some (some synthAggrPin)))
    s!"{Ix.Cli.FormalKeys.compiledAggrProgram} verifying key is not the pinned one"
  let aggrCWrongEntryFail ← failsSaying
    (Ix.Cli.FormalKeys.pinnedAllowedForCommittedCompiledFixedIxvmAggrVk
      aggrKey 1 (some synthIxvmPin) (some synthAggrPin))
    s!"{Ix.Cli.FormalKeys.compiledAggrProgram} entry function index is not the pinned one"
  let dynamicAggrConflictFail ← failsSaying
    (Ix.Cli.FormalAiur.fixedIxvmVkEnabled (← parseVerify [
      "--aggregate", "--aggr-mode", "bogus", zeroHex]))
    "invalid --aggr-mode"
  let parsedCodegenDynDigest ← match codegenCmd.parse [
      "--out", "/tmp/unused", "--aggr-artifact", "dyn.ixa", "--aggr-artifact-digest", zeroHex] with
    | .ok (_, parsed) => pure parsed
    | .error _ => throw (IO.userError "failed to parse codegen args")
  let fixedNoBleedOk :=
    (← Ix.Cli.FormalAiur.fixedIxvmExpectedDigest? parsedCodegenDynDigest false).isNone &&
    (← Ix.Cli.FormalAiur.fixedIxvmExpectedDigest? parsedCodegenDynDigest true) == some zeroHex
  let aggrCPinOk :=
    aggrCParseOk && aggrCCommittedOk && aggrCVkOk &&
    aggrCWrongKeyFail && aggrCWrongEntryFail && dynamicAggrConflictFail && fixedNoBleedOk
  let synthIxvmAPin : Ix.Cli.FormalKeys.Pin :=
    { program := Ix.Cli.FormalKeys.ixvmAProgram, identity := toString pkgDigest,
      key := ixvmKeyDigest, keyB2m16 := some ixvmKeyB2m16, entry := some 0 }
  let synthAggrAPin : Ix.Cli.FormalKeys.Pin :=
    { program := Ix.Cli.FormalKeys.ixvmAFixedAggrProgram, identity := zeroHex,
      key := aggrKeyDigest, keyB2m16 := some aggrKeyB2m16, entry := some 0 }
  let aggrAParseOk :=
    (Ix.Cli.FormalKeys.parse s!"{v7ParamsLine}\n{Ix.Cli.FormalKeys.ixvmAFixedAggrProgram} {zeroHex} {aggrKeyDigest} 0\n").isOk &&
    !(Ix.Cli.FormalKeys.parse s!"{v7ParamsLine}\n{Ix.Cli.FormalKeys.ixvmAFixedAggrProgram} {zeroHex} {aggrKeyDigest}\n").isOk &&
    !(Ix.Cli.FormalKeys.parse s!"{v7ParamsLine}\naggregation-a {zeroHex} {aggrKeyDigest} 0\n").isOk
  let aggrACommittedOk ← match ← (Ix.Cli.FormalKeys.pinnedAllowedForFixedIxvmAggr
      aggrKey 0 (some ixvmKeyHash) (some synthIxvmAPin) (some (some synthAggrAPin))).toBaseIO with
    | .ok blob => pure (blob == expectedAllowed)
    | .error _ => pure false
  let aggrAVkOk ← match ← (Ix.Cli.FormalKeys.pinnedAllowedForCommittedFixedIxvmAAggrVk
      aggrKey 0 (some synthIxvmAPin) (some synthAggrAPin)).toBaseIO with
    | .ok blob => pure (blob == expectedAllowed)
    | .error _ => pure false
  let aggrAWrongKeyFail ← failsSaying
    (Ix.Cli.FormalKeys.pinnedAllowedForFixedIxvmAggr
      "wrong-aggr-vk".toUTF8 0 (some ixvmKeyHash) (some synthIxvmAPin) (some (some synthAggrAPin)))
    s!"{Ix.Cli.FormalKeys.ixvmAFixedAggrProgram} verifying key is not the pinned one"
  let aggrAWrongEntryFail ← failsSaying
    (Ix.Cli.FormalKeys.pinnedAllowedForCommittedFixedIxvmAAggrVk
      aggrKey 1 (some synthIxvmAPin) (some synthAggrAPin))
    s!"{Ix.Cli.FormalKeys.ixvmAFixedAggrProgram} entry function index is not the pinned one"
  let aggrANoBakedFail ← failsSaying
    (Ix.Cli.FormalKeys.pinnedAllowedForFixedIxvmAggr
      aggrKey 0 none (some synthIxvmAPin) (some (some synthAggrAPin)))
    "does not carry FixedIxvmKey"
  let aggrAWrongBakedFail ← failsSaying
    (Ix.Cli.FormalKeys.pinnedAllowedForFixedIxvmAggr
      aggrKey 0 (some wrongHash) (some synthIxvmAPin) (some (some synthAggrAPin)))
    "pins IxVM VK B2M16 digest"
  let aggrAPinOk :=
    aggrAParseOk && aggrACommittedOk && aggrAVkOk &&
    aggrAWrongKeyFail && aggrAWrongEntryFail && aggrANoBakedFail && aggrAWrongBakedFail
  let autoBindingDecisionOk :=
    !Ix.Cli.FormalAggregate.shouldAutoAmortizeBinding 0 false false &&
    !Ix.Cli.FormalAggregate.shouldAutoAmortizeBinding 1 false false &&
    !Ix.Cli.FormalAggregate.shouldAutoAmortizeBinding 4 false false &&
    !Ix.Cli.FormalAggregate.shouldAutoAmortizeBinding
      (Ix.Cli.FormalAggregate.autoBindingMinShards - 1) false false &&
    Ix.Cli.FormalAggregate.shouldAutoAmortizeBinding
      Ix.Cli.FormalAggregate.autoBindingMinShards false false &&
    !Ix.Cli.FormalAggregate.shouldAutoAmortizeBinding
      Ix.Cli.FormalAggregate.autoBindingMinShards true false &&
    !Ix.Cli.FormalAggregate.shouldAutoAmortizeBinding
      Ix.Cli.FormalAggregate.autoBindingMinShards false true &&
    !Ix.Cli.FormalAggregate.shouldAutoAmortizeBinding 28 true true &&
    -- IxVM-C: every multi-shard partition amortizes the binding.
    !Ix.Cli.FormalAggregate.shouldAutoAmortizeBinding 1 false false true &&
    Ix.Cli.FormalAggregate.shouldAutoAmortizeBinding
      Ix.Cli.FormalAggregate.autoBindingMinShardsCompiled false false true &&
    Ix.Cli.FormalAggregate.shouldAutoAmortizeBinding 2 false false true &&
    Ix.Cli.FormalAggregate.shouldAutoAmortizeBinding 4 false false true &&
    !Ix.Cli.FormalAggregate.shouldAutoAmortizeBinding 4 true false true &&
    !Ix.Cli.FormalAggregate.shouldAutoAmortizeBinding 4 false true true
  let autoBindingCliOk :=
    parseOk Ix.Cli.ProveCmd.proveEnvCmd ["e.ixe", "--ixes", "m.ixes", "--aggregate", "--no-assume-binding"] &&
    (← runExitsNonZero Ix.Cli.ProveCmd.proveEnvCmd Ix.Cli.ProveCmd.runProveEnvCmd ["e.ixe", "--no-assume-binding"]) &&
    (← runExitsNonZero Ix.Cli.ProveCmd.proveEnvCmd Ix.Cli.ProveCmd.runProveEnvCmd
      ["e.ixe", "--ixes", "m.ixes", "--aggregate",
       "--no-assume-binding", "--binding-proof", "b.proof"])

  return do
    itBool "pinnedAllowedForCompiledFixedIxvmAggr accepts pinned pkg digest with matching baked key"
      fixedPkgOk
    itBool "pinnedAllowedForCompiledFixedIxvmAggr accepts pinned VK digest with matching baked key"
      fixedVkOk
    itBool "pinnedAllowedForCompiledFixedIxvmAggr rejects missing or mismatched baked FixedIxvmKey"
      (fixedNoBakedFail && fixedWrongBakedFail)
    itBool "pinnedAllowedForCompiledFixedIxvmAggr rejects mismatched entry index or VK digest"
      (fixedWrongEntryFail && fixedWrongVkFail)
    itBool "pinnedAllowedCompiledIxvm and pinnedAllowedForCompiledIxvmAggr enforce pinned aggregation key and explicit entry index"
      (compiledAggrWrongAggrKeyFail && compiledAggrMissingEntryFail &&
       compiledPureWrongAggrKeyFail && compiledPureMissingEntryFail)
    itBool "compiled-IxVM aggregation FormalKeys helpers fail closed without authoritative trust anchor"
      unpinnedRefused
    itBool "FormalAggregate.VerifyContext.route maps handwritten, certified, and uncertified compiled routes"
      routeMappingOk
    itBool "prove, aggregate, compress, and verify CLI commands accept compiled-IxVM aggregation flags"
      (proveFlagsOk && aggrFlagsOk && compressFlagsOk && verifyAggrFlagsOk)
    itBool "VerifyCmd and CompressCmd fail closed on incompatible legacy/dynamic compiled-IxVM flag combinations"
      (verifyIncompatibleRefused && compressRefusesLegacy && compressRefusesNoStark)
    itBool "FormalAggregate.verifyContext fails closed on invalid compiled-IxVM flag combinations"
      (vcAggrVkNeedsIxvmVk && vcAggrVkRejectsIxa && vcAggrVkRejectsFixed &&
       vcModifierRefused && vcUnpinnedRefused)
    itBool "FormalAggregate.checkAggregatorRowCapHfuel refuses pins < 2^39 invalid at 2^39 unless --allow-uncertified-ixvm"
      p01Ok
    itBool "CatalogAggregate.catalogTheoremLine cites Track 5A Catalog E2E theorems across raw/shrunk/ZK/fixed-VK routes and withholds for uncertified"
      catalogLineOk
    itBool "CompressCmd admits Catalog roots for --stark/--stark-zk while keeping standalone ClaimPolicy.admit and KZG fail-closed"
      compressCatalogOk
    itBool "StarkShrinker header mode/lowering inspection and 1..=8-hop lean-tiling2-v1 metadata parser work and fail closed"
      (hdrOk && tiling2MetaOk)
    itBool "FormalAggregate.checkOuterInputPin enforces --outer-meta-digest pinning unless store-addressed or --dev-keys"
      outerMetaPinOk
    itBool "wide payload and both key digests must match the original envelope and release pins" widePinsOk
    itBool "fixed IxVM export refuses forbidden MEMSEG lookups" fixedMemsegOk
    itBool "dynamic CALL arity must match the selected entry unambiguously" vkArityOk
    itBool "FormalAggregate.validateOuterInputs cross-checks Rust-returned zk, pinned outer VK, and fixed-trace presence"
      outerInputsCheckOk
    itBool "ClaimPolicy.validateExternalVkBytesForMode pure-Lean mode validates without FFI and outer notices withhold production theorems under --dev-keys"
      (pureVkOnlyOk && noticesOk)
    itBool "StarkKey.validateV7 and pure-Lean external VK mode reject v6, quotientFits (isTransition^2^64), main_width=0, preprocessed_height=2^31, and zetaBound>ROUND_BUDGET"
      externalVkAdmissionOk
    itBool "prove, aggregate, check, prove-binding, shard refine, and codegen accept compiled-IxVM and --dev-keys flags"
      extraCliFlagsOk
    itBool "--dev-keys fails closed without an explicit custom IxVM artifact (and direct prove --ixvm-compiled --dev-keys passes ProveCmd guard)"
      devKeysFailClosedOk
    itBool "--ixvm-a mutual exclusion with --ixvm-compiled*, default IxVM-C legacy pairing refusal, and extractAggrEmbeddedAllowedWords work and fail closed"
      (ixvmAConflictOk && defaultLegacyRefused && extractAllowedOk)
    itBool "aggregation-c pin parsing, committed fixed-IxVM-C key/entry enforcement, and --fixed-ixvm-vk/--dynamic-aggr mutual exclusion work and fail closed"
      aggrCPinOk
    itBool "aggregation-a pin parsing, committed fixed-IxVM-A key/entry/baked-digest enforcement, and pure-VK path work and fail closed"
      aggrAPinOk
    itBool "FormalAggregate.shouldAutoAmortizeBinding and prove --no-assume-binding guard behave and fail closed"
      (autoBindingDecisionOk && autoBindingCliOk)

/-- Unit tests for `IX-7`: pinned literal-support role enforcement on non-default role tables
paired with `--binding-proof`, fail-closed missing-bytes refusal, `--allow-custom-literal-support`
opt-in, and non-default role-table statement notices. -/
def pinnedLiteralSupportTests : IO Spec := do
  let spec ← IO.ofExcept Ix.SpecDigest.specDigest
  let defaultTable ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
  let defaultTbl ← IO.ofExcept Ix.Kernel.Reader.defaultTable
  -- Swap `String.ofList` to a synthetic address while keeping `True` and `True.intro` pinned.
  let movedBound := defaultTbl.bound.map fun (r, a) =>
    if r == .stringOfList then (r, addr "moved-string-of-list") else (r, a)
  let movedTbl : Ix.Kernel.RoleTable := { defaultTbl with bound := movedBound }
  let movedBytes := movedTbl.toBytes
  let movedAddr := Address.admissionHash movedBytes
  let movedEnv : Ixon.Env := { roleBinding := some { address := movedAddr, bytes := movedBytes } }
  let movedCtx : Ix.ClaimContext := { spec, binding := movedAddr, axioms := none }
  let movedClaim : Ix.Claim := .checkEnv movedCtx (addr "root") none
  -- 1. Missing table bytes refuses fail-closed when customLiteralSupport = false
  let missingRefused ← failsSaying
    (checkPinnedLiteralRoles {} defaultTable movedCtx [])
    "requires role-table bytes"
  -- 2. Moved `String.ofList` refuses when customLiteralSupport = false
  let movedRefused ← failsSaying
    (checkPinnedLiteralRoles {} defaultTable movedCtx [movedEnv])
    "moves a pinned literal-support role"
  -- 3. Moved `String.ofList` accepted when customLiteralSupport = true (`True`/`True.intro` stay pinned)
  let movedOptInOk ← match ← (checkPinnedLiteralRoles { customLiteralSupport := true } defaultTable movedCtx [movedEnv]).toBaseIO with
    | .ok () => pure true
    | .error _ => pure false
  -- 4. Moved `True` trust anchor still refused even with customLiteralSupport = true
  let movedTrueBound := defaultTbl.bound.map fun (r, a) =>
    if r == .true then (r, addr "moved-true") else (r, a)
  let movedTrueBytes := ({ defaultTbl with bound := movedTrueBound } : Ix.Kernel.RoleTable).toBytes
  let movedTrueAddr := Address.admissionHash movedTrueBytes
  let movedTrueEnv : Ixon.Env := { roleBinding := some { address := movedTrueAddr, bytes := movedTrueBytes } }
  let movedTrueCtx : Ix.ClaimContext := { spec, binding := movedTrueAddr, axioms := none }
  let trustAnchorRefused ← failsSaying
    (checkPinnedLiteralRoles { customLiteralSupport := true } defaultTable movedTrueCtx [movedTrueEnv])
    "moves a trust-anchor role"
  -- 5. Non-default statement always prints "not the default role table" and any unestablished reason
  let stmtUnest := match statement movedClaim (bindingDischarged := true) (tableAdmitted := false)
      (unestablished? := some "no env supplied") with
    | .ok s => (s.splitOn s!"not the default role table {defaultTable}").length > 1 &&
               (s.splitOn "no env supplied").length > 1
    | .error _ => false
  let verifyFlagOk := parseOk verifyCmd ["--allow-custom-literal-support", toString (addr "p")]
  let compressFlagOk := parseOk compressCmd ["--allow-custom-literal-support", toString (addr "p")]
  -- 6. `--allow-custom-binding` never bypasses pinned literal-support / trust-anchor checks
  --    (`checkPinnedLiteralRolesPure`), while a custom role table that keeps all committed
  --    pinned roles intact is admitted with `--binding-proof` without `--allow-custom-binding`.
  let parseVerifyL1 (args : List String) : IO Cli.Parsed := do
    match verifyCmd.parse args with
    | .ok (_, p) => pure p
    | .error _ => throw (IO.userError "L1 test parse failed")
  let hasSub (hay needle : String) : Bool := (hay.splitOn needle).length > 1
  let (l1MovedRefused, l1ReqRefused, l1PositiveOk) ← do
    let pBypass ← parseVerifyL1 ["--allow-custom-binding", toString (addr "p")]
    let (_, rMoved) ← IO.FS.withIsolatedStreams
      (admit pBypass movedClaim (bindingProof := some movedAddr) (envs := pure [movedEnv])
        (route := .direct) (vcfg := { mode := .lean })).toBaseIO
    let movedBlocked := match rMoved with
      | .error e => hasSub (toString e) "moves a pinned literal-support role"
      | .ok _ => false
    -- Positive control: custom role table changing a non-pinned role (`.natAdd`) keeps all
    -- `Role.pinnedToReference` roles pinned; `--binding-proof` admits it cleanly, while
    -- `--require-theorem` still refuses `.direct` (circuitComposed does not link STARK acceptance).
    let pinnedOkBound := defaultTbl.bound.map fun (r, a) =>
      if r == .natAdd then (r, addr "custom-nat-add") else (r, a)
    let pinnedOkBytes := ({ defaultTbl with bound := pinnedOkBound } : Ix.Kernel.RoleTable).toBytes
    let pinnedOkAddr := Address.admissionHash pinnedOkBytes
    let pinnedOkEnv : Ixon.Env := { roleBinding := some { address := pinnedOkAddr, bytes := pinnedOkBytes } }
    let pinnedOkClaim : Ix.Claim := .checkEnv { spec, binding := pinnedOkAddr, axioms := none } (addr "root") none
    let pCleanReq ← parseVerifyL1 ["--require-theorem", toString (addr "p")]
    let (_, rReq) ← IO.FS.withIsolatedStreams
      (admit pCleanReq pinnedOkClaim (bindingProof := some pinnedOkAddr) (envs := pure [pinnedOkEnv])
        (route := .direct) (vcfg := { mode := .lean })).toBaseIO
    let reqRefused := match rReq with
      | .error e => hasSub (toString e) "--require-theorem requires a proved soundness theorem"
      | .ok _ => false
    let pClean ← parseVerifyL1 [toString (addr "p")]
    let (_, rClean) ← IO.FS.withIsolatedStreams
      (admit pClean pinnedOkClaim (bindingProof := some pinnedOkAddr) (envs := pure [pinnedOkEnv])
        (route := .direct) (vcfg := { mode := .lean })).toBaseIO
    let positiveOk := match rClean with
      | .ok stmt =>
        pinnedOkAddr != defaultTable &&
        hasSub stmt "established by the binding proof verified with it"
      | .error _ => false
    pure (movedBlocked, reqRefused, positiveOk)
  return do
    itBool "IX-7: custom role table without table bytes refuses fail-closed" missingRefused
    itBool "IX-7: moved String.ofList role refuses without --allow-custom-literal-support" movedRefused
    itBool "IX-7: moved String.ofList role accepted with --allow-custom-literal-support" movedOptInOk
    itBool "IX-7: moved True trust-anchor role still refused even with --allow-custom-literal-support" trustAnchorRefused
    itBool "IX-7: non-default accept statement names default table and unestablished reason" stmtUnest
    itBool "IX-7: verify and compress accept --allow-custom-literal-support" (verifyFlagOk && compressFlagOk)
    itBool "L1: --allow-custom-binding with --binding-proof still refuses moved pinned literal-support role" l1MovedRefused
    itBool "L1: --require-theorem refuses .direct while STARK acceptance is unlinked to circuitComposed" l1ReqRefused
    itBool "L1: custom role table preserving pinned roles with --binding-proof admits cleanly" l1PositiveOk

def elabPolicyTests : Spec :=
  let ec : Ixon.ElabClaim := {
    kind := .ixonEnv
    seedPrelude := true
    fullCompiler := false
    sourceAddr := addr "elab-src"
    outputAddr := addr "elab-out"
  }
  let ecFull : Ixon.ElabClaim := { ec with fullCompiler := true }
  let defaultRefused := match refusal {} (.elab ec) with
    | .ok (some msg) => (msg.splitOn "--allow-elab-claim").length > 1
    | _ => false
  let optInAccepted := match refusal { elabClaim := true } (.elab ec) with
    | .ok none => true
    | _ => false
  let fullRefused := match refusal { elabClaim := true } (.elab ecFull) with
    | .ok (some msg) => (msg.splitOn "FLAG_FULL_COMPILER").length > 1
    | _ => false
  let stmtOk := match statement (.elab ec) (route := .compiledFrontend true "frontend-ixon-lite") with
    | .ok s =>
      (s.splitOn "kind: elab").length > 1 &&
      (s.splitOn "theorem: none").length > 1 &&
      (s.splitOn "FrontendLinkGateSound").length > 1
    | .error _ => false
  let flagsOk :=
    !parseOk verifyCmd ["--allow-elab-claim", "--frontend-vk", "vk.bin", toString (addr "p")] &&
    !parseOk verifyCmd ["--elab-proof", "elab.proof", "--frontend-artifact", "fe.ixa", toString (addr "p")] &&
    parseOk devVerifyCmd ["--allow-elab-claim", "--frontend-vk", "vk.bin", toString (addr "p")] &&
    parseOk devVerifyCmd ["--elab-proof", "elab.proof", "--frontend-artifact", "fe.ixa", toString (addr "p")]
  do
    itBool "ElabClaim refused by default without --allow-elab-claim" defaultRefused
    itBool "ElabClaim accepted with --allow-elab-claim when fullCompiler=false" optInAccepted
    itBool "ElabClaim with fullCompiler=true refused even with --allow-elab-claim" fullRefused
    itBool "ElabClaim statement on compiledFrontend cites FrontendLinkGateSound honestly" stmtOk
    itBool "ElabClaim flags confined strictly to devVerifyCmd (rejected by release verifyCmd)" flagsOk

private def pushU64LE (buf : ByteArray) (n : Nat) : ByteArray :=
  Id.run do
    let mut out := buf
    for i in [0:8] do
      out := out.push ((n >>> (8 * i)) &&& 0xFF).toUInt8
    return out

private def encodeMinimalV7ProofBytes (active : Array Bool) (logDegrees : Array Nat)
    (messages : Array (Array Nat × Nat)) (shards : Nat := 1) : ByteArray := Id.run do
  let zeroCap64 : ByteArray := pushU64LE ByteArray.empty 1 ++ ⟨Array.replicate 64 0⟩
  let encHeader (buf : ByteArray) : ByteArray := Id.run do
    let mut b := pushU64LE buf active.size
    for a in active do b := b.push (if a then 1 else 0)
    b := b ++ zeroCap64
    b := pushU64LE b logDegrees.size
    for ld in logDegrees do b := b.push ld.toUInt8
    b := pushU64LE b 0 -- empty claims
    return b
  let encProof (buf : ByteArray) : ByteArray := Id.run do
    let mut b := pushU64LE buf active.size
    for a in active do b := b.push (if a then 1 else 0)
    b := b ++ zeroCap64 ++ zeroCap64 ++ zeroCap64 -- stage1/stage2/quotient commits
    b := pushU64LE b 0 -- intermediateAccumulators
    b := pushU64LE b logDegrees.size
    for ld in logDegrees do b := b.push ld.toUInt8
    -- FriProof: commits, commitPow, inputOpenings, commitOpenings, finalPoly, queryPow
    b := pushU64LE b 0; b := pushU64LE b 0; b := pushU64LE b 0
    b := pushU64LE b 0; b := pushU64LE b 0; b := pushU64LE b 0
    b := pushU64LE b 0 -- quotientOpened
    b := b.push 0      -- preprocessedOpened = none
    b := pushU64LE b 0 -- stage1Opened
    b := pushU64LE b 0 -- stage2Opened
    return b
  let mut buf := pushU64LE ByteArray.empty shards
  for _ in [0:shards] do buf := encHeader buf
  buf := pushU64LE buf messages.size
  for (args, mult) in messages do
    buf := pushU64LE buf args.size
    for a in args do buf := pushU64LE buf a
    buf := pushU64LE buf mult
  buf := pushU64LE buf shards
  for _ in [0:shards] do buf := encProof buf
  buf := pushU64LE buf 0 -- pinned
  return buf

private def encodeSingleCircuitV7ZkVk (c : Ix.Cert.MultiStark.StarkKey.SysCircuit)
    (minLogDegree : Nat)
    (logBlowup : Nat := 3) (numQueries : Nat := 187)
    (maxLogArity : Nat := 4) (logFinalPolyLen : Nat := 8)
    (queryPowBits : Nat := 28) (stage1Pinning : Nat := 1)
    (fixedOuterShape : Nat := 1) (randomizerWidth : Nat := 8) : ByteArray := Id.run do
  let pushU16 (b : ByteArray) (v : Nat) : ByteArray :=
    Ix.Cert.V7.KeyValidate.pushU16LE b v
  let pushU32 (b : ByteArray) (v : Nat) : ByteArray :=
    (((b.push (UInt8.ofNat (v % 256)))
      |>.push (UInt8.ofNat ((v >>> 8) % 256)))
      |>.push (UInt8.ofNat ((v >>> 16) % 256)))
      |>.push (UInt8.ofNat ((v >>> 24) % 256))
  let vkDigest64 := Ix.Cert.MultiStark.StarkKey.computeVkDigestV7 true #[c]
  let mut buf := ByteArray.empty
  buf := pushU16 buf 9                -- layout 9 (Protocol v7-zk)
  buf := pushU16 buf 5                -- extension_degree = 5 (Fp^5)
  buf := pushU16 buf 1                -- fri_batching = Tensor
  buf := buf ++ vkDigest64            -- 64-byte BLAKE2b-512 v7-zk vk_digest_64
  buf := pushU16 buf logBlowup
  buf := pushU16 buf 0                -- cap_height = 0
  buf := pushU16 buf logFinalPolyLen
  buf := pushU16 buf maxLogArity
  buf := pushU16 buf numQueries
  buf := pushU16 buf 0                -- commit_pow = 0
  buf := pushU16 buf queryPowBits
  buf := pushU16 buf stage1Pinning
  buf := pushU16 buf fixedOuterShape
  buf := pushU16 buf randomizerWidth
  buf := pushU16 buf minLogDegree
  buf := pushU16 buf 1                -- circuit_count = 1
  buf := pushU16 buf c.mainWidth
  buf := pushU16 buf c.preprocessedWidth
  buf := pushU32 buf c.preprocessedHeight
  buf := pushU16 buf c.maxConstraintDegree
  buf := buf.push c.lookupGroupSize.toUInt8
  buf := pushU16 buf c.nodes.size
  buf := pushU16 buf c.lookupPrefixLen
  for node in c.nodes do
    match node with
    | .const v =>
      if v.toNat ≤ 0xFFFF then
        buf := pushU16 (buf.push 0) v.toNat
      else
        buf := pushU64LE (buf.push 1) v.toNat
    | .publicInput idx =>
      buf := (buf.push 2).push idx.toUInt8
    | .isFirstRow => buf := buf.push 3
    | .isLastRow => buf := buf.push 4
    | .isTransition => buf := buf.push 5
    | .add a b => buf := pushU16 (pushU16 (buf.push 6) a) b
    | .sub a b => buf := pushU16 (pushU16 (buf.push 7) a) b
    | .mul a b => buf := pushU16 (pushU16 (buf.push 8) a) b
    | .neg a => buf := pushU16 (buf.push 9) a
    | .var .preprocessed .current col => buf := pushU16 (buf.push 10) col
    | .var .preprocessed .next col => buf := pushU16 (buf.push 11) col
    | .var .main .current col => buf := pushU16 (buf.push 12) col
    | .var .main .next col => buf := pushU16 (buf.push 13) col
    | .var .stage2 .current col => buf := pushU16 (buf.push 14) col
    | .var .stage2 .next col => buf := pushU16 (buf.push 15) col
  buf := pushU16 buf c.zeros.size
  for z in c.zeros do
    buf := pushU16 buf z
  buf := pushU16 buf c.lookups.size
  for l in c.lookups do
    buf := pushU16 buf l.multiplicity
    buf := pushU16 buf l.args.size
    for a in l.args do
      buf := pushU16 buf a
  if c.preprocessedHeight > 0 then
    buf := buf.push 1
    buf := pushU16 buf 1
    buf := buf ++ ⟨Array.replicate 64 0x11⟩
    buf := pushU16 buf 0
  else
    buf := buf.push 0
    buf := pushU16 buf Ix.Cert.MultiStark.StarkKey.NO_PREP_INDEX
  return buf

/-- Adversarial & positive-control tests for Pure Protocol `v7` key admission,
`V7PureVerifier` runtime guards, and contractive `CDHZ25` parameter floor. -/
def v7AdversarialTests : Spec :=
  let validVk := Ix.Cert.MultiStark.StarkKey.sampleValidV7FullVk
  let emptyClaimsBytes : ByteArray := pushU64LE ByteArray.empty 0
  let decodedValid? := Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key validVk

  -- 1. Honest positive control + Forged `BatchMessage` injection on a no-ROM VK.
  let honestProofBytes := encodeMinimalV7ProofBytes #[true, true] #[2, 2] #[]
  let forgedMemsegProofBytes :=
    encodeMinimalV7ProofBytes #[true, true] #[2, 2]
      #[(#[16, 1, 0], (0xFFFFFFFF00000001 - 1)), (#[16, 1, 1], 1)]
  let forgedSingleMsgProofBytes :=
    encodeMinimalV7ProofBytes #[true, true] #[2, 2] #[(#[1, 2], 1)]
  let honestPreambleOk := match decodedValid?, Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes honestProofBytes with
    | some k, some pb => Ix.Cert.MultiStark.V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pb
    | _, _ => false
  let forgedMemsegRejected :=
    match decodedValid?, Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes forgedMemsegProofBytes with
    | some k, some pb =>
      !Ix.Cert.MultiStark.V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pb &&
      !Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes validVk emptyClaimsBytes forgedMemsegProofBytes
    | _, _ => false
  let forgedSingleMsgRejected :=
    match decodedValid?, Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes forgedSingleMsgProofBytes with
    | some k, some pb =>
      !Ix.Cert.MultiStark.V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pb &&
      !Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes validVk emptyClaimsBytes forgedSingleMsgProofBytes
    | _, _ => false

  -- 2. Inactive preprocessed circuit (`fixedActiveOk`) + mismatched preprocessed height.
  let inactivePrepProofBytes := encodeMinimalV7ProofBytes #[true, false] #[2] #[]
  let wrongPrepHeightProofBytes := encodeMinimalV7ProofBytes #[true, true] #[2, 3] #[]
  let inactivePrepRejected :=
    match decodedValid?, Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes inactivePrepProofBytes with
    | some k, some pb =>
      !Ix.Cert.MultiStark.V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pb &&
      !Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes validVk emptyClaimsBytes inactivePrepProofBytes
    | _, _ => false
  let wrongPrepHeightRejected :=
    match decodedValid?, Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes wrongPrepHeightProofBytes with
    | some k, some pb =>
      !Ix.Cert.MultiStark.V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pb &&
      !Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes validVk emptyClaimsBytes wrongPrepHeightProofBytes
    | _, _ => false

  -- 3. `isTransition^(2^64)` graph in `decodeV7Key` AND `StarkKey.validateV7`.
  let trans64Vk : ByteArray := Id.run do
    let mut nodes : Array Ix.Cert.MultiStark.StarkKey.GraphNode := #[.isTransition]
    for i in [0:64] do
      nodes := nodes.push (.mul i i)
    return Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV7Vk {
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
      nodes, zeros := #[64], lookups := #[]
    }
  let trans64Rejected :=
    (Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key trans64Vk).isNone &&
    (match Ix.Cert.MultiStark.StarkKey.validateV7 trans64Vk with
      | .error e => (e.splitOn "quotientFits").length > 1
      | .ok _ => false)

  -- 4. `preprocessedHeight > 0 && preprocessedWidth == 0` (plus positive control `preprocessedWidth == 1`).
  let prepZeroWidthVk : ByteArray :=
    Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV7Vk {
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 4,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
      nodes := #[], zeros := #[], lookups := #[]
    }
  let prepValidWidthVk : ByteArray :=
    Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV7Vk {
      mainWidth := 1, preprocessedWidth := 1, preprocessedHeight := 4,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
      nodes := #[], zeros := #[], lookups := #[]
    }
  let prepZeroWidthRejected :=
    (Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key prepZeroWidthVk).isNone &&
    !(Ix.Cert.MultiStark.StarkKey.validateV7 prepZeroWidthVk).isOk &&
    (Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key prepValidWidthVk).isSome &&
    (Ix.Cert.MultiStark.StarkKey.validateV7 prepValidWidthVk).isOk

  -- 5. `V7_ROUND_BUDGET` overflow:
  --    (a) Key-level: 30-node `var^(2^29)` graph passes v6 `ROUND_BUDGET` (L=5) but overflows
  --        `V7_ROUND_BUDGET` (14 * 2^55 > 432_345_563_724_251_136); 29-node `var^(2^28)` passes.
  --    (b) Key-level height cap: `preprocessedHeight = 2^26` exceeds `v7MaxLogDegree 3 false = 25`.
  --    (c) Batch-level:
  --        - `sampleValidV7FullVk`: 1 shard at `logDegrees = #[25, 2]` passes `v7BatchPreambleOk`,
  --          whereas `#[26, 2]` (exceeds `v7MaxLogDegree 3 false = 25`) and 4097 shards (exceeds
  --          `V7_MAX_BATCH_SHARDS = 4096`) are rejected.
  --        - `V7_ROUND_BUDGET` item-len cap: a valid 2000-lookup VK passes on 1 shard (`ld = 24`,
  --          1 claim of length 2000) and fails on 4096 shards (`2 * actualItems * maxLen > V7_ROUND_BUDGET`,
  --          while still `< MAX_BATCH_ROWS = 2^39` and `≤ V7_MAX_BATCH_SHARDS = 4096`).
  let mkSquaringVk (squarings : Nat) : ByteArray := Id.run do
    let mut nodes : Array Ix.Cert.MultiStark.StarkKey.GraphNode := #[.var .main .current 0]
    for i in [0:squarings] do
      nodes := nodes.push (.mul i i)
    return Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV7Vk {
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
      nodes, zeros := #[], lookups := #[]
    }
  let v7BudgetOkVk := mkSquaringVk 28
  let v7BudgetOverflowVk := mkSquaringVk 29
  let prepHeight26Vk : ByteArray :=
    Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV7Vk {
      mainWidth := 1, preprocessedWidth := 1, preprocessedHeight := 2 ^ 26,
      maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
      nodes := #[], zeros := #[], lookups := #[]
    } 3
  let v7KeyBudgetRejected :=
    (Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key v7BudgetOkVk).isSome &&
    (Ix.Cert.MultiStark.StarkKey.validateV7 v7BudgetOkVk).isOk &&
    (Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key v7BudgetOverflowVk).isNone &&
    (match Ix.Cert.MultiStark.StarkKey.validateV7 v7BudgetOverflowVk with
      | .error e => (e.splitOn "Admissible.pinningOk").length > 1
      | .ok _ => false)
  let v7Height26Rejected :=
    (Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key prepHeight26Vk).isNone &&
    (match Ix.Cert.MultiStark.StarkKey.validateV7 prepHeight26Vk with
      | .error e => (e.splitOn "preprocessed_height exceeds").length > 1
      | .ok _ => false)
  let oneMaxShardBytes := encodeMinimalV7ProofBytes #[true, true] #[25, 2] #[] 1
  let overMaxDegShardBytes := encodeMinimalV7ProofBytes #[true, true] #[26, 2] #[] 1
  let v7ShardCapRejected :=
    match decodedValid?,
          Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes oneMaxShardBytes,
          Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes overMaxDegShardBytes with
    | some k, some pbOk, some pbOverDeg =>
      match pbOk.batch.preamble.headers[0]?, pbOk.batch.proofs[0]? with
      | some h0, some p0 =>
        let manyShardsPb := { pbOk with
          batch := {
            preamble := { pbOk.batch.preamble with headers := Array.replicate 4097 h0 }
            proofs := Array.replicate 4097 p0
          }
        }
        Ix.Cert.MultiStark.V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pbOk &&
        !Ix.Cert.MultiStark.V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pbOverDeg &&
        !Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes validVk emptyClaimsBytes overMaxDegShardBytes &&
        !Ix.Cert.MultiStark.V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys manyShardsPb
      | _, _ => false
    | _, _, _ => false
  let highLookupVk : ByteArray :=
    Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV7Vk {
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 4, lookupPrefixLen := 1,
      nodes := #[.const 1], zeros := #[],
      lookups := Array.replicate 2000 { multiplicity := 0, args := #[0] }
    } 3
  let highLookupOneBytes := encodeMinimalV7ProofBytes #[true] #[24] #[] 1
  let v7BatchBudgetRejected :=
    match Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key highLookupVk,
          Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes highLookupOneBytes with
    | some k, some pbBase =>
      match pbBase.batch.preamble.headers[0]?, pbBase.batch.proofs[0]? with
      | some h0, some p0 =>
        let hWithLongClaim := { h0 with claims := #[Array.replicate 2000 0] }
        let pbOk := { pbBase with
          batch := { pbBase.batch with
            preamble := { pbBase.batch.preamble with headers := #[hWithLongClaim] } }
        }
        let pbOverflow := { pbBase with
          batch := {
            preamble := { pbBase.batch.preamble with
              headers := (#[hWithLongClaim] ++ Array.replicate 4095 h0) }
            proofs := Array.replicate 4096 p0
          }
        }
        Ix.Cert.MultiStark.V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pbOk &&
        !Ix.Cert.MultiStark.V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pbOverflow
      | _, _ => false
    | _, _ => false

  -- 6. Harmonized `Aiur.meetsV7ProvedPreset` rejects retired `mla=1, lfp=0` and admits contractive defaults.
  let mlaHarmonizedOk :=
    Aiur.meetsV7ProvedPreset Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters &&
    Aiur.meetsV7ProvedPreset Aiur.defaultV7Ep1CommitmentParameters Aiur.defaultV7InnerLb4FriParameters &&
    !Aiur.meetsV7ProvedPreset { logBlowup := 3, capHeight := 0 } ⟨0, 1, 187, 0, 28⟩ &&
    !Aiur.meetsV7ProvedPreset { logBlowup := 4, capHeight := 0 } ⟨0, 1, 142, 0, 28⟩

  -- 7. Protocol `v7-zk` blinding lower bound (`minLogDegree`): `0` and `11` rejected fail-closed
  --    across ALL 4 Lean validators (`PureVerifierV7`, `StarkKey`, `KeyValidate`, `FormalKeys`),
  --    while `12` (floor at `q = 187, mla = 4, extDeg = 5`) is accepted.
  let zkSampleCircuit : Ix.Cert.MultiStark.StarkKey.SysCircuit := {
    mainWidth := 2, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 3,
    nodes := #[.var .main .current 0, .var .main .current 1, .const 1, .mul 0 1, .sub 3 2],
    zeros := #[4], lookups := #[{ multiplicity := 2, args := #[2, 1] }]
  }
  let zkVk0 := encodeSingleCircuitV7ZkVk zkSampleCircuit 0
  let zkVk11 := encodeSingleCircuitV7ZkVk zkSampleCircuit 11
  let zkVk12 := encodeSingleCircuitV7ZkVk zkSampleCircuit 12
  let zkMinDegPureVerifierOk :=
    (Ix.Cert.MultiStark.V7PureVerifier.decodeV7ZkKey zkVk0).isNone &&
    (Ix.Cert.MultiStark.V7PureVerifier.decodeV7ZkKey zkVk11).isNone &&
    (Ix.Cert.MultiStark.V7PureVerifier.decodeV7ZkKey zkVk12).isSome &&
    (MultiStark.V7.PureVerifierV7.decodeV7ZkKey zkVk0).isNone &&
    (MultiStark.V7.PureVerifierV7.decodeV7ZkKey zkVk11).isNone &&
    (MultiStark.V7.PureVerifierV7.decodeV7ZkKey zkVk12).isSome
  let zkMinDegStarkKeyOk :=
    !(Ix.Cert.MultiStark.StarkKey.validateV7 zkVk0 true).isOk &&
    !(Ix.Cert.MultiStark.StarkKey.validateV7 zkVk11 true).isOk &&
    (Ix.Cert.MultiStark.StarkKey.validateV7 zkVk12 true).isOk &&
    !(Ix.Cert.MultiStark.StarkKey.decodeRawV7 zkVk0 true).isOk &&
    !(Ix.Cert.MultiStark.StarkKey.decodeRawV7 zkVk11 true).isOk &&
    (Ix.Cert.MultiStark.StarkKey.decodeRawV7 zkVk12 true).isOk
  let zkMinDegKeyValidateOk :=
    !(Ix.Cert.V7.KeyValidate.validateV7KeyHeader zkVk0 true).isOk &&
    !(Ix.Cert.V7.KeyValidate.validateV7KeyHeader zkVk11 true).isOk &&
    (Ix.Cert.V7.KeyValidate.validateV7KeyHeader zkVk12 true).isOk
  let zkMinDegFormalKeysOk :=
    !Ix.Cli.FormalKeys.v7ZkMinLogDegreeOk 187 4 0 &&
    !Ix.Cli.FormalKeys.v7ZkMinLogDegreeOk 187 4 11 &&
    Ix.Cli.FormalKeys.v7ZkMinLogDegreeOk 187 4 12

  -- 8. Rectangular item-length budget (`v7BatchPreambleOkWith` `rectItems = shards * max 1 maxShardClaims`):
  --    heterogeneous multi-shard batch where `totalClaims = 2` satisfies `2 * actualItems * maxLen ≤ V7_ROUND_BUDGET`
  --    yet `rectItems = 4089 * 2 + lookupRows` overflows `V7_ROUND_BUDGET` is rejected fail-closed,
  --    while the 1-claim honest positive control (`rectItems = 4089 * 1 + lookupRows`) passes.
  let rectBudgetVk : ByteArray :=
    Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV7Vk {
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 1, lookupGroupSize := 4, lookupPrefixLen := 1,
      nodes := #[.const 1], zeros := #[],
      lookups := Array.replicate 1580 { multiplicity := 0, args := #[0] }
    } 3
  let rectOneBytes := encodeMinimalV7ProofBytes #[true] #[24] #[] 1
  let v7RectBudgetHeterogeneousRejected :=
    match Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key rectBudgetVk,
          Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes rectOneBytes with
    | some k, some pbBase =>
      match pbBase.batch.preamble.headers[0]?, pbBase.batch.proofs[0]? with
      | some h0, some p0 =>
        let limit := MultiStark.V7.PureVerifierV7.V7_ROUND_BUDGET / (2 * 2000)
        let targetRows := (limit - 5000) / 1580
        let fullShards := targetRows / (1 <<< 24)
        let remRows := targetRows % (1 <<< 24)
        let remHeaders : Array _ := Id.run do
          let mut out := #[]
          for bit in [0:24] do
            if ((remRows >>> bit) &&& 1) == 1 then
              out := out.push { h0 with logDegrees := #[bit] }
          return out
        let tailHeaders := Array.replicate (fullShards - 1) h0 ++ remHeaders
        let totalShards := 1 + tailHeaders.size
        let hOneClaim := { h0 with claims := #[Array.replicate 2000 0] }
        let hTwoClaims := { h0 with claims := #[Array.replicate 2000 0, #[0]] }
        let pbRectOk := { pbBase with
          batch := {
            preamble := { pbBase.batch.preamble with headers := #[hOneClaim] ++ tailHeaders }
            proofs := Array.replicate totalShards p0
          }
        }
        let pbRectOverflow := { pbBase with
          batch := {
            preamble := { pbBase.batch.preamble with headers := #[hTwoClaims] ++ tailHeaders }
            proofs := Array.replicate totalShards p0
          }
        }
        Ix.Cert.MultiStark.V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pbRectOk &&
        !Ix.Cert.MultiStark.V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pbRectOverflow
      | _, _ => false
    | _, _ => false

  do
    itBool "V7 honest sampleValidV7FullVk preamble passes v7BatchPreambleOk" honestPreambleOk
    itBool "V7 forged MEMSEG closure BatchMessage on no-ROM VK rejected" forgedMemsegRejected
    itBool "V7 forged arbitrary BatchMessage on no-ROM VK rejected" forgedSingleMsgRejected
    itBool "V7 inactive preprocessed circuit rejected (fixedActiveOk)" inactivePrepRejected
    itBool "V7 mismatched preprocessed circuit height rejected" wrongPrepHeightRejected
    itBool "V7 isTransition^(2^64) graph rejected by decodeV7Key and StarkKey.validateV7" trans64Rejected
    itBool "V7 preprocessedHeight > 0 && preprocessedWidth == 0 rejected (with width=1 control)" prepZeroWidthRejected
    itBool "V7 key-level V7_ROUND_BUDGET overflow rejected by decodeV7Key and StarkKey.validateV7" v7KeyBudgetRejected
    itBool "V7 preprocessedHeight = 2^26 at lb=3 exceeds v7MaxLogDegree=25" v7Height26Rejected
    itBool "V7 shard logDegree > 25 and shards > 4096 rejected (with 1-shard ld=25 control)" v7ShardCapRejected
    itBool "V7 batch-level V7_ROUND_BUDGET item-len overflow rejected (with 1-shard control)" v7BatchBudgetRejected
    itBool "V7 meetsV7ProvedPreset rejects retired mla=1, lfp=0 and admits contractive defaults" mlaHarmonizedOk
    itBool "V7-ZK minLogDegree = 0 and 11 rejected, 12 accepted by PureVerifierV7" zkMinDegPureVerifierOk
    itBool "V7-ZK minLogDegree = 0 and 11 rejected, 12 accepted by StarkKey" zkMinDegStarkKeyOk
    itBool "V7-ZK minLogDegree = 0 and 11 rejected, 12 accepted by KeyValidate" zkMinDegKeyValidateOk
    itBool "V7-ZK minLogDegree = 0 and 11 rejected, 12 accepted by FormalKeys" zkMinDegFormalKeysOk
    itBool "V7 heterogeneous multi-shard rectangular item-len overflow rejected (with 1-claim control)"
      v7RectBudgetHeterogeneousRejected

def suite : IO Spec := do
  let standing ← standingTests
  let compiledAggr ← compiledAggrTests
  let pinnedLiteral ← pinnedLiteralSupportTests
  return do
    unitTests
    kindTests
    statementTests
    elabPolicyTests
    v7AdversarialTests
    standing
    compiledAggr
    pinnedLiteral

end Tests.ClaimPolicy
