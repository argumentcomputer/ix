module
public import Cli
public import Ix.Aggr
public import Ix.Aggr.CatalogPlan
public import Ix.Aggr.Verification
public import Ix.Catalog
public import Ix.Cli.CatalogCmd
public import Ix.Cli.FormalAggregate
public import Ix.Cli.StarkShrinker
public import Ix.Cli.ClaimPolicy
public import Ix.IxVM.ClaimHarness
public import Ix.Store

/-! # Catalog Proof Aggregation & Verification (`Ix.Cli.CatalogAggregate`)

Implements `ix aggregate --ixc` and `ix verify --aggregate --ixc`: joins the aggregate
roots of a `.ixc` catalog's members (which may come from different Lean toolchains and carry
different role bindings) into one `Catalog` root (`Aggr.catalogPlan`), and verifies either
a Pure Protocol `v7` (`F9 00` / `F9 02` / `IXV7AG0`) aggregate root or a bound Option D2
`CertiWHIR v2` (`F9 04` / `F9 05`) envelope wrapping that catalog root (retired Protocol `v6`
`IXAGGR2` / `IXSTARK6\0` envelopes are rejected fail-closed in Ix 0.6.0).

Each member's statement is the unconditional `CheckEnv` claim its own aggregate root states
(`ix aggregate --ixe --ixes --binding-proof`): the canonical claim of the piece
(`ix verify --aggregate --ixe`), or the claim of `<label>.ixes` when present beside the piece. -/

public section

namespace Ix.Cli.CatalogAggregate

open Aggr

/-- A catalog's members as the plan sees them, with each member's constant
count. The catalog must verify (`ix catalog verify`: a fat catalog whose
pieces match the manifest), and each piece must carry its role binding. -/
def catalogMembers (ixc : String) (structuralAbove : Nat) :
    IO (Except String (Array (CatalogMember × Ix.Catalog.Member × Nat))) := do
  try
    discard <| Ix.Cli.CatalogCmd.rsCatalogVerifyFFI ixc false
  catch e => return .error s!"{ixc}: {e}"
  let dir : System.FilePath := ixc
  let manifest ← match Ix.Catalog.de (← IO.FS.readBinFile (dir / "manifest")) with
    | .ok m => pure m
    | .error e => return .error s!"{ixc}: {e}"
  let pieces ← match manifest.storage with
    | .fat ps =>
      if ps.size != manifest.members.size then
        return .error s!"{ixc}: fat profile carries {ps.size} storage rows for \
          {manifest.members.size} members"
      pure ps
    | .chunked _ =>
      return .error s!"{ixc}: chunked catalogs cannot be verified; only fat catalogs verify"
  let mut out : Array (CatalogMember × Ix.Catalog.Member × Nat) := #[]
  for idx in [0:manifest.members.size] do
    let m := manifest.members[idx]!
    let fp := pieces[idx]!
    let piece := dir / s!"{m.label}.ixe"
    let pieceBytes ← IO.FS.readBinFile piece
    if pieceBytes.size.toUInt64 != fp.fileBytes then
      return .error s!"{piece}: {pieceBytes.size} bytes on disk, manifest says {fp.fileBytes}"
    let actualHash := Address.blake3 pieceBytes
    if actualHash != fp.fileHash then
      return .error s!"{piece}: file hash {actualHash} does not match the manifest's {fp.fileHash}"
    let env ← match Ixon.deEnvVerifiedLazy pieceBytes with
      | .ok parts => pure parts.env
      | .error e => return .error s!"{piece}: {e}"
    unless env.assumptions.isEmpty do
      return .error s!"{piece}: thin piece carries {env.assumptions.size} assumptions; \
        fat catalog members must be self-contained"
    let some binding := env.roleBinding
      | return .error s!"{piece}: the piece carries no role binding"
    unless binding.address == m.binding do
      return .error s!"{piece}: role binding {binding.address} is not the manifest's {m.binding}"
    let some table := Ix.Kernel.RoleTable.ofBytes binding.bytes
      | return .error s!"{piece}: not a canonical role binding section"
    let literalClass ← if table.bound.size == Ix.Kernel.Role.all.length then
        match Ix.ClaimContext.literalClassOf table with
        | .ok k => pure (some k)
        | .error e => return .error s!"{piece}: {e}"
      else pure none
    let ixes := dir / s!"{m.label}.ixes"
    let (claim, count) ← if ← ixes.pathExists then
        let view ← match Ix.Shard.parseIxesManifest (← IO.FS.readBinFile ixes) with
          | .ok v => pure v
          | .error e => return .error s!"{ixes}: {e}"
        unless ← Ix.Shard.shardsCover env view.shards do
          return .error s!"{ixes}: invalid manifest coverage"
        let statement ← match Reference.expectedFromManifest env view structuralAbove with
          | .ok s => pure s
          | .error e => return .error s!"{ixes}: {e}"
        match auditAggregateConstants env statement with
        | .ok count => pure (statement.claim, count)
        | .error e => return .error s!"{ixes}: {e}"
      else
        let some tree := IxVM.ClaimHarness.envCanonicalTree env
          | return .error s!"{piece}: the piece has no constants"
        let ctx ← match Ix.ClaimContext.ofEnv env with
          | .ok ctx => pure ctx
          | .error e => return .error s!"{piece}: {e}"
        let statement : CheckEnvTrees := { ctx, subjects := tree, assumptions := none }
        match auditAggregateConstants env statement with
        | .ok count => pure (statement.claim, count)
        | .error e => return .error s!"{piece}: {e}"
    let member : CatalogMember :=
      { label := m.label, toolchain := m.toolchain, claim, bindingSection := binding.bytes,
        literalClass, axiomTree := Ix.ClaimContext.userAxiomTree env }
    out := out.push (member, m, count)
  return .ok out

/-- The plan of a catalog's members, and its root claim. -/
def catalogRoot (members : Array CatalogMember) : Except String (CatalogPlan × Ix.Claim) := do
  let plan ← catalogPlan members
  return (plan, plan.statements[plan.root]!.claim)

/-- Print each member's statement and the root. -/
def printStatements (members : Array (CatalogMember × Ix.Catalog.Member × Nat))
    (plan : CatalogPlan) : IO Unit := do
  for (m, entry, count) in members do
    let .checkEnv ctx root _ := m.claim | continue
    let classLabel := m.literalClass.map toString |>.getD "unavailable for an incomplete binding"
    IO.println s!"[catalog] member {m.label} (unauthenticated label; toolchain {m.toolchain}, unauthenticated): {count} constants, \
      binding {entry.binding}, literal class {classLabel}, spec {ctx.spec}, \
      subjects {root}"
  for i in [0:plan.nodes.size] do
    match plan.nodes[i]! with
    | .crossBinding klass l r =>
      IO.println s!"[catalog] node {i}: nodes {l} and {r} under literal class {klass} \
        (cross-binding pair): {plan.statements[i]!.claim}"
    | .catalogJoin l r =>
      IO.println s!"[catalog] node {i}: nodes {l} and {r} (catalog join): \
        {plan.statements[i]!.claim}"
    | .member _ => pure ()
  IO.println s!"[catalog] root: {plan.statements[plan.root]!.claim}"

/-- A proven node: its claim, its `ix_aggr` wrapper and the address of its proof
wrapper in the store. -/
structure Proven where
  claim : Ix.Claim
  wrapper : Ixon.Proof
  address : Address

private def addressOfHex (hex : String) : Except String Address :=
  match Address.fromString hex with
  | some a => .ok a
  | none => .error s!"aggregate proof: expected a 64-character hex address, got {hex}"

/-- Read the aggregate proof wrapper at `address`. -/
def readProven (address : Address) : IO (Except String Proven) := do
  let bytes ← StoreIO.toIO (Store.read address)
  let wrapper ← match decodeAggregateWrapperAt address bytes with
    | .ok wrapper => pure wrapper
    | .error e => return .error e
  return .ok { claim := wrapper.claim, wrapper, address }

/-- Compute the `ClaimPolicy.Route` for catalog member admission, preserving
compressed/shrunk, ZK, and `--dev-keys` outer flags so member statements never
attribute production theorems when verifying shrunk `--dev-keys` catalog proofs. -/
def catalogMemberRoute (vctx? : Option FormalAggregate.VerifyContext)
    (compressed : Bool := false) (zk : Bool := false)
    (devKeysOuter : Bool := false) : ClaimPolicy.Route :=
  match vctx? with
  | some vctx =>
    vctx.route compressed (zk := zk) (devKeysOuter := compressed && devKeysOuter)
  | none =>
    if compressed then .compressed (devKeysOuter := devKeysOuter) else .aggregate

/-- Theorem attribution line for `ix verify --aggregate --ixc`: distinguishes bound Option D2
`CertiWHIR` v2 (`certiWhirV2 = true`, verified pure-Lean via `WhirVerAir` against pinned
`aggregation-v7*` keys), standalone legacy `v1` `CertiWHIR` (`certiWhir = true`, diagnostic only),
uncertified, `--dev-keys` outer, single-class non-`Catalog` roots, axiom-bearing
or open-condition members, certified compiled-IxVM, and handwritten routes. -/
def catalogTheoremLine (vctx : FormalAggregate.VerifyContext)
    (compressed : Bool := false) (zk : Bool := false)
    (devKeysOuter : Bool := vctx.devKeysOuter)
    (expected? : Option Ix.Claim := none)
    (memberClaims : Array Ix.Claim := #[])
    (certiWhir : Bool := false)
    (certiWhirV2 : Bool := false) : String :=
  let anyMemberHasAxioms := memberClaims.any fun c =>
    match Ix.Claim.context? c with
    | some ctx => ctx.axioms.isSome
    | none => false
  let anyMemberOpenCondition := memberClaims.any fun c =>
    match c with
    | .checkEnv ctx _ asm => ctx.literalClass || ctx.bindingAssumed || asm.isSome ||
      some ctx.binding != Ix.Kernel.Reader.defaultTableAddress.toOption
    | _ => true
  let historical := "The historical v6 aggregation theorem does not establish full-width v7 acceptance. "
  let conditionalIntro := "theorem: none. " ++ historical ++
    "Catalog root acceptance alone does not supply an accepted witness tree. \
    Compiled leaves require checkLinked and clock checks for the same program. Conditional result: "
  if certiWhirV2 then
    let modeNote := if zk then "F9 05 ZOOK MSB ZK (< 560,000 B)" else "F9 04 transparent (< 512,000 B)"
    let capName := if zk then "verifyBoundWhirV2_zk_qrom128_hvzk_capstone" else "verifyBoundWhirV2_transparent_qrom128_capstone"
    s!"theorem: conditional (Option D2 WHIR-in-WHIR {modeNote}); verified pure-Lean by \
      Cryptix.CertiWHIR.Hop4Air (WhirVerAir) against pinned aggregation-v7* verifying key \
      (Ix.Cert.Aggr.RelativizedQrom.{capName}; catalog root acceptance alone does not supply \
      an accepted witness tree; see each member's statement above)"
  else if certiWhir then
    "theorem: none; CertiWHIR v1 (F9 04 / F9 05) is a standalone PCS proximity envelope without \
      Hop-4 aggregation-v7 STARK-verifier AIR/GKR circuit binding; no soundness theorem covers \
      legacy v1 envelopes as a catalog root proof"
  else if compressed && devKeysOuter then
    if vctx.uncertified then
      "theorem: none; WARNING: unpinned --dev-keys outer shrinker key (and verified under \
        --allow-uncertified-ixvm outside both handwritten and certified compiled-IxVM theorem \
        envelopes); see each member's statement above"
    else
      "theorem: none; WARNING: unpinned --dev-keys outer shrinker key (outer verifying key is \
        not checked against tools/formal-aiur.keys and is outside the proved theorem envelope); \
        see each member's statement above"
  else if vctx.uncertified then
    "theorem: none; WARNING — verified under --allow-uncertified-ixvm outside both handwritten \
      and certified compiled-IxVM theorem envelopes; see each member's statement above"
  else if match expected? with | none | some (.catalog _) => false | some _ => true then
    match expected? with
    | some (.checkEnv ctx _ _) =>
      if ctx.literalClass then
        "theorem: none; single-class catalog root is a literal-class CheckEnv claim (not a \
          Catalog claim), which is outside both catalog-root and unconditional CheckEnv \
          soundness theorems; see each member's statement above"
      else
        "theorem: none; single-member catalog root is a CheckEnv claim rather than a Catalog \
          claim (no catalog join ran; see the member's CheckEnv statement above)"
    | _ =>
      "theorem: none; catalog root is not a Catalog claim; see each member's statement above"
  else if anyMemberHasAxioms then
    "theorem: none; one or more catalog members depend on user axioms (--allow-axioms), whereas \
      catalog VSet soundness requires axiom-free members (Ax = empty); see each \
      member's statement above"
  else if anyMemberOpenCondition then
    "theorem: none; one or more catalog members carry open conditions (literal class, custom or assumed \
      binding, or undischarged typing assumptions) outside the supported catalog soundness \
      envelope; see each member's statement above"
  else if vctx.compiledIxvm then
    if compressed then
      if zk then
        if vctx.fixedIxvmVk then
          conditionalIntro ++ "Refine.EndToEnd.CompiledIxVMOuterE2E \
            (compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip, \
            and Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip \
            for single-final-proof compressed outer wrapper; over Ix.Cert.Aggr.MultiStarkAggrPcd + Ix.Cert.Aggr.FixedIxvmKey (--fixed-ixvm-vk) + \
            Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7 / \
            Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7, \
            historical Protocol v6-zk OuterCompact (retired in 0.6.0; does NOT cover CertiWHIR F9 05), \
            WellFounded Dep; R24 MultiStarkAggrPcd.multiHopShrink_relativized_pcd takes an open \
            Relativized R hypothesis in the relativized-ROM model (while \
            Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_rom_charged_closed covers \
            oracle-gated v6 circuits under OracleGateStructExtract)); see each member's statement above"
        else
          conditionalIntro ++ "Refine.EndToEnd.CompiledIxVMOuterE2E \
            (compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip, \
            and Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip \
            for single-final-proof compressed outer wrapper; over Ix.Cert.Aggr.MultiStarkAggrPcd + \
            Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7 / \
            Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7, \
            historical Protocol v6-zk OuterCompact (retired in 0.6.0; does NOT cover CertiWHIR F9 05), \
            WellFounded Dep; R24 MultiStarkAggrPcd.multiHopShrink_relativized_pcd takes an open \
            Relativized R hypothesis in the relativized-ROM model (while \
            Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_rom_charged_closed covers \
            oracle-gated v6 circuits under OracleGateStructExtract)); see each member's statement above"
      else if vctx.fixedIxvmVk then
        conditionalIntro ++ "Refine.EndToEnd.CompiledIxVMOuterE2E \
          (compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip, \
          and Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip \
          for single-final-proof compressed outer wrapper; over Ix.Cert.Aggr.MultiStarkAggrPcd + Ix.Cert.Aggr.FixedIxvmKey (--fixed-ixvm-vk) + \
          Ix.Cert.MultiStark.OuterCompact.outerVerify_sound, \
          historical Protocol v6 OuterCompact (retired in 0.6.0; does NOT cover CertiWHIR F9 04), \
          WellFounded Dep; R24 MultiStarkAggrPcd.multiHopShrink_relativized_pcd takes an open \
          Relativized R hypothesis in the relativized-ROM model (while \
          Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_rom_charged_closed covers \
          oracle-gated v6 circuits under OracleGateStructExtract)); see each member's statement above"
      else
        conditionalIntro ++ "Refine.EndToEnd.CompiledIxVMOuterE2E \
          (compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip, \
          and Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip \
          for single-final-proof compressed outer wrapper; over Ix.Cert.Aggr.MultiStarkAggrPcd + \
          Ix.Cert.MultiStark.OuterCompact.outerVerify_sound, \
          historical Protocol v6 OuterCompact (retired in 0.6.0; does NOT cover CertiWHIR F9 04), \
          WellFounded Dep; R24 MultiStarkAggrPcd.multiHopShrink_relativized_pcd takes an open \
          Relativized R hypothesis in the relativized-ROM model (while \
          Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_rom_charged_closed covers \
          oracle-gated v6 circuits under OracleGateStructExtract)); see each member's statement above"
    else if vctx.fixedIxvmVk then
      conditionalIntro ++ "Refine.EndToEnd.CompiledIxVMAggrE2E \
        (compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip, over \
        Ix.Cert.Aggr.MultiStarkAggrPcd + Ix.Cert.Aggr.FixedIxvmKey (--aggr-mode fixed), \
        WellFounded Dep and R24. \
        MultiStarkAggrPcd.fixed_ixvm_aggr_relativized_pcd_bits_123 takes an open Relativized R \
        hypothesis in the relativized-ROM model, while \
        Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_rom_charged_closed covers \
        oracle-gated v6 circuits under OracleGateStructExtract); see each member's statement above"
    else
      conditionalIntro ++ "Refine.EndToEnd.CompiledIxVMAggrE2E \
        (compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip, over \
        Ix.Cert.Aggr.MultiStarkAggrPcd, \
        WellFounded Dep; R24 \
        MultiStarkAggrPcd.handwritten_aggr_relativized_pcd_bits_123 takes an open Relativized R \
        hypothesis in the relativized-ROM model, while \
        Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_rom_charged_closed covers \
        oracle-gated v6 circuits under OracleGateStructExtract); see each member's statement above"
  else
    let fixedSuffix :=
      if vctx.fixedIxvmVk then
        " over Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123 + \
          Ix.Cert.Aggr.FixedIxvmKey (--aggr-mode fixed)"
      else ""
    "theorem: none. " ++ historical ++
    "An accepted witness tree is required for Ix.Cert.Aggr.aggregated_root_catalog_sound" ++
    fixedSuffix ++ " (under dependency acyclicity \
      WellFounded Dep; R24 MultiStarkAggrPcd.{fixed_ixvm_aggr,handwritten_aggr}_relativized_pcd_bits_123 \
      take an open Relativized R hypothesis in the relativized-ROM model, while \
      Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_rom_charged_closed covers \
      oracle-gated v6 circuits under OracleGateStructExtract)" ++
    (if compressed then
      "; historical compressed outer proof wraps the aggregation root through " ++
      (if zk then "historical Protocol v6-zk OuterCompact (Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7 / Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7; retired in 0.6.0, does NOT cover CertiWHIR F9 05)"
       else "historical Protocol v6 OuterCompact (Ix.Cert.MultiStark.OuterCompact.outerVerify_sound; retired in 0.6.0, does NOT cover CertiWHIR F9 04)")
    else "") ++
    "; see each member's statement above"

/-- `ix verify --aggregate <root> --ixc <cat.ixc>`: recompute the catalog's
root claim from its manifest and pieces, check that each proof states it, and
verify each proof. -/
def verifyCatalog (p : Cli.Parsed) (ixc : String) (vcfg : BatchVerifier.Config := {})
    (devMode : Bool := false) : IO UInt32 := do
  if p.hasFlag "require-theorem" then
    IO.eprintln "refused: --require-theorem requires a proof from catalog verifier acceptance"
    return 1
  try
    FormalAiur.rejectIxvmACompiledConflict p
  catch e =>
    IO.eprintln s!"error: {e}"
    return 1
  if p.hasFlag "ixe" then
    IO.eprintln "error: --ixc takes the members from the catalog; drop --ixe"
    return 1
  -- Fail closed rather than silently ignoring `--binding-proof`.
  if p.hasFlag "binding-proof" then
    IO.eprintln "error: --binding-proof is not used when verifying a catalog's aggregation root"
    return 1
  let hexes := (p.variableArgsAs! String).toList
  if hexes.isEmpty then
    IO.eprintln "error: --aggregate requires at least one aggregate proof address"
    return 1
  let compiledMode := FormalAiur.compiledIxvmSelected p
  let structuralAbove := ((p.flag? "structural-above").map (·.as! Nat)).getD
    defaultStructuralAbove
  let members ← match ← catalogMembers ixc structuralAbove with
    | .ok members => pure members
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let (plan, expected) ← match catalogRoot (members.map (·.1)) with
    | .ok r => pure r
    | .error e => IO.eprintln s!"error: {e}"; return 1
  printStatements members plan
  let mut proofShapes : Array (Bool × Bool) := #[]
  for hex in hexes do
    if let .ok addr := addressOfHex hex then
      match ← (readProven addr).toBaseIO with
      | .ok (.ok root) =>
        let isWhir := StarkShrinker.isCertiWhir root.wrapper.proof
        let isShrunk := StarkShrinker.isShrunk root.wrapper.proof || isWhir
        let isZk :=
          if isWhir then StarkShrinker.isCertiWhirZk root.wrapper.proof
          else isShrunk && ((StarkShrinker.aiurEnvelopeIsZk root.wrapper.proof).getD false)
        proofShapes := proofShapes.push (isShrunk, isZk)
      | _ => pure ()
  let anyCompressed := proofShapes.any (·.1)
  let allCompressedZk := anyCompressed && proofShapes.all fun (c, z) => !c || z
  let devKeysOuter := p.hasFlag "dev-keys"
  let prelimRoute : ClaimPolicy.Route :=
    if compiledMode then
      if anyCompressed then .compiledCompressed (zk := allCompressedZk) (devKeysOuter := devKeysOuter)
      else .compiledAggregated
    else
      if anyCompressed then .compressed (devKeysOuter := devKeysOuter)
      else .aggregate
  -- Enforce ClaimPolicy on every member before loading any STARK artifact or verifying key.
  let mut memberStatements : Array (String × Ix.Claim × String) := #[]
  for (m, _, _) in members do
    let piece := (System.FilePath.mk ixc / s!"{m.label}.ixe").toString
    try
      let statement ← ClaimPolicy.admit p m.claim
        (envs := do return [← TableAdmission.readEnv piece]) (route := prelimRoute) (vcfg := vcfg)
      memberStatements := memberStatements.push (m.label, m.claim, statement)
    catch e =>
      IO.eprintln s!"error: member {m.label}: {e}"
      return 1
  let vctx ← FormalAggregate.verifyContext p vcfg
  let liveRoute := catalogMemberRoute (some vctx) (compressed := anyCompressed)
    (zk := allCompressedZk) (devKeysOuter := devKeysOuter)
  for (label, claim, prelimStmt) in memberStatements do
    let statement ← if liveRoute == prelimRoute then
        pure prelimStmt
      else
        let piece := (System.FilePath.mk ixc / s!"{label}.ixe").toString
        ClaimPolicy.admit p claim (envs := do return [← TableAdmission.readEnv piece])
          (route := liveRoute) (vcfg := vcfg)
    IO.println s!"[catalog] member {label} admitted, claim {Ix.Claim.commit claim}:\n{statement}"
  let memberClaims := members.map (·.1.claim)
  let constants := members.foldl (fun n m => n + m.2.2) 0
  let mut rc : UInt32 := 0
  let mut partialDiag := false
  for hex in hexes do
    match ← verifyOne vctx expected memberClaims constants members.size hex with
    | .ok (message, isPartial) =>
      IO.println message
      if isPartial then partialDiag := true
    | .error e => IO.eprintln s!"error: {e}"; rc := 1
  if rc != 0 then return rc
  return if partialDiag then Ix.Cli.Options.exitPartial else 0
where
  verifyOne (vctx : FormalAggregate.VerifyContext) (expected : Ix.Claim)
      (memberClaims : Array Ix.Claim) (constants count : Nat)
      (hex : String) :
      IO (Except String (String × Bool)) := do
    let address ← match addressOfHex hex with
      | .ok a => pure a
      | .error e => return .error e
    let root ← match ← readProven address with
      | .ok root => pure root
      | .error e => return .error e
    if root.claim != expected then
      return .error s!"aggregate proof {address} states {root.claim}, not the catalog's \
        root {expected}"
    if Ix.Cert.Whir.isWhirV2EnvelopePrefix root.wrapper.proof then
      let zk := StarkShrinker.isCertiWhirZk root.wrapper.proof
      let aggrProg :=
        if vctx.fixedIxvmVk then
          if vctx.compiledIxvm then FormalKeys.compiledAggrProgram else FormalKeys.ixvmAFixedAggrProgram
        else FormalKeys.aggrV7Program
      let claimsBytes :=
        PureStarkVerifier.aggrClaimsBytes vctx.allowed vctx.aggr.index (Ix.Claim.ser root.wrapper.claim)
      try
        let hdr ← WhirD2.verifyBoundWhirV2WithKey vctx.aggr.key aggrProg claimsBytes
          root.wrapper.proof vctx.vcfg.hooks.pureV7Stark?
        let banner := WhirD2.formatVerifiedBanner (toString address) hdr root.wrapper.proof.size
          (Ix.Claim.commit expected)
        let catalogStmt :=
          s!"  kind: {ClaimPolicy.kind expected} (the catalog's root, claim {Ix.Claim.commit expected}, \
            {count} members, {constants} constants, each member's under its own role binding)\n  \
            subject: the {count} members' claims, as admitted above\n  \
            {catalogTheoremLine vctx (compressed := true) (zk := zk)
              (devKeysOuter := p.hasFlag "dev-keys")
              (expected? := some expected) (memberClaims := memberClaims) (certiWhirV2 := true)}\n  \
            conditions: each member's, as admitted above"
        return .ok (s!"{banner}\n{catalogStmt}", false)
      catch e =>
        return .error s!"pure-Lean Option D2 CertiWHIR v2 catalog verification of {address} failed: {e}"
    if StarkShrinker.isCertiWhir root.wrapper.proof then
      let diagPcsOnly := devMode && p.hasFlag "diagnostic-pcs-only"
      unless diagPcsOnly do
        return .error (FormalAggregate.certiWhirUnboundErrorMessage s!"catalog proof {address}")
      let zk := StarkShrinker.isCertiWhirZk root.wrapper.proof
      let catalogStmt :=
        s!"  kind: {ClaimPolicy.kind expected} (the catalog's root, claim {Ix.Claim.commit expected}, \
          {count} members, {constants} constants, each member's under its own role binding)\n  \
          subject: the {count} members' claims, as admitted above\n  \
          {catalogTheoremLine vctx (compressed := true) (zk := zk)
            (devKeysOuter := p.hasFlag "dev-keys")
            (expected? := some expected) (memberClaims := memberClaims) (certiWhir := true)}\n  \
          conditions: each member's, as admitted above"
      try
        let whirRc ← FormalAggregate.verifyCertiWhirProofWith address root.wrapper catalogStmt
          vctx (diagnosticPcsOnly := true)
        if whirRc != 0 && whirRc != Ix.Cli.Options.exitPartial then
          return .error s!"CertiWHIR catalog PCS diagnostic of {address} exited with code {whirRc}"
        return .ok (s!"[DIAGNOSTIC PCS-ONLY — NOT A CLAIM PROOF] CertiWHIR proof {address} passed \
          standalone PCS proximity check for catalog header {expected}: \
          {count} members, {constants} constants (no Hop-4 aggregation-v7 STARK-verifier circuit verified)", true)
      catch e =>
        return .error s!"CertiWHIR catalog PCS diagnostic of {address} failed: {e}"
    if StarkShrinker.isShrunk root.wrapper.proof then
      let zk := (StarkShrinker.aiurEnvelopeIsZk root.wrapper.proof).getD false
      let catalogStmt :=
        s!"  kind: {ClaimPolicy.kind expected} (the catalog's root, claim {Ix.Claim.commit expected}, \
          {count} members, {constants} constants, each member's under its own role binding)\n  \
          subject: the {count} members' claims, as admitted above\n  \
          {catalogTheoremLine vctx (compressed := true) (zk := zk)
            (devKeysOuter := p.hasFlag "dev-keys")
            (expected? := some expected) (memberClaims := memberClaims)}\n  \
          conditions: each member's, as admitted above"
      try
        let shrinkRc ← FormalAggregate.verifyShrunkProofWith p address root.wrapper catalogStmt (some vctx)
        if shrinkRc != 0 then
          return .error s!"shrunk STARK catalog verification of {address} exited with code {shrinkRc}"
        return .ok (s!"ok: shrunk STARK proof {address} verifies the catalog's root {expected}: \
          {count} members, {constants} constants, each member's under its own role binding", false)
      catch e =>
        return .error s!"shrunk STARK catalog verification of {address} failed: {e}"
    try
      FormalAiur.checkDevKeysIxvmGuard p
      FormalAggregate.verifyAggrWrapper vctx root.wrapper
      return .ok (s!"ok: aggregate proof {address} verifies the catalog's root {expected}: \
        {count} members, {constants} constants, each member's under its own role binding\n  \
        kind: {ClaimPolicy.kind expected} (the catalog's root, claim {Ix.Claim.commit expected})\n  \
        subject: the {count} members' claims, as admitted above\n  \
        {catalogTheoremLine vctx (expected? := some expected) (memberClaims := memberClaims)}\n  \
        conditions: each member's, as admitted above", false)
    catch e =>
      return .error s!"aggregate verification of {address} failed: {e}"

/-- The acceptance check of `ix verify --aggregate --ixc`, applied to a catalog
root that an untrusted prover produced: the catalog's root claim is recomputed
from its manifest and pieces, and the proof at `address` must state exactly
that claim and verify under the certified artifacts. Returns the number of
members and of their constants. -/
def acceptCatalog (ctx : FormalAggregate.Context) (ixc : String) (structuralAbove : Nat)
    (address : Address) : IO (Nat × Nat) := do
  let members ← match ← catalogMembers ixc structuralAbove with
    | .ok members => pure members
    | .error e => throw (IO.userError e)
  let (_, expected) ← IO.ofExcept (catalogRoot (members.map (·.1)))
  let root ← IO.ofExcept (← readProven address)
  unless root.claim == expected do
    throw (IO.userError s!"aggregate proof {address} states {root.claim}, not the catalog's \
      root {expected}")
  FormalAggregate.verifyWrapper ctx .aggr root.wrapper
  return (members.size, members.foldl (fun n m => n + m.2.2) 0)

open Lean in
/-- `ix aggregate --ixc <cat.ixc> <member-root>…`: prove every join of the
plan on the aggregate controller, which binds each member root to its member,
recomputes the plan from the members and must reach this plan's root claim,
then persists every join's proof wrapper. The root is printed only after
`acceptCatalog`. -/
def aggregateCatalog (p : Cli.Parsed) (ixc : String) : IO UInt32 := do
  FormalAiur.rejectIxvmACompiledConflict p
  FormalAiur.checkDevKeysIxvmGuard p
  let structuralAbove := ((p.flag? "structural-above").map (·.as! Nat)).getD
    defaultStructuralAbove
  let members ← match ← catalogMembers ixc structuralAbove with
    | .ok members => pure members
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let (plan, expected) ← match catalogRoot (members.map (·.1)) with
    | .ok r => pure r
    | .error e => IO.eprintln s!"error: {e}"; return 1
  printStatements members plan
  let options ← FormalAiur.hostOptions p
  let ctx ← FormalAggregate.context p
  let proofs ← (p.variableArgsAs! String).mapM fun hex => do
    let some address := Address.fromString hex
      | throw (IO.userError s!"expected a 64-character hex address, got {hex}")
    pure address.hash
  let storeDir := (← Store.customStoreDir?).map (·.toString)
  let config : FormalProver.CatalogConfig := {
    members := members.map fun (m, _, _) => {
      label := m.label, claim := Ix.Claim.ser m.claim, bindingSection := m.bindingSection
      literalClass := m.literalClass.map (·.hash)
      axiomLeaves := (m.axiomTree.map (·.leaves.map (·.hash))).getD #[] }
    proofs, expectedRoot := Ix.Claim.ser expected, device := options.device
    options := options.job, storeDir
    useCache := !(p.hasFlag "no-cache"), writeOutputs := true }
  let address ← match ← (FormalProver.aggregateCatalog ctx.ixvmSystem ctx.aggrSystem
      config).toBaseIO with
    | .ok bytes => pure (⟨bytes⟩ : Address)
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let root := toString address
  let (count, constants) ← acceptCatalog ctx ixc structuralAbove address
  IO.println s!"ok: Lean+Rust verified aggregate proof {address} for catalog root {expected}: \
    {count} members, {constants} constants, each member's under its own role binding"
  IO.println root
  return 0

end Ix.Cli.CatalogAggregate

end
