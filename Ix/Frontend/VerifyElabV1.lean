/-
  Ix.Frontend.VerifyElabV1: Pure Verification Entrypoint for `R24`
  (`--allow-elab-claim`) and `R26` (`--elab-proof`) over `Ix 0.6.0` `ElabClaimV1`
  (`0xE8 0x0B | 00 06 03`), `ImportManifestV1` (`importsAddr`), `RoleTableV6`
  (`0xE8 0x0C`), `IxonLiteV6` exact `64 B` `B2M16` `ConstantV6` hash parity, and
  all 5 Pollack defenses.

  Zero `IO`, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `bv_decide`, zero `@[implemented_by]`.
-/
import Ix.Claim
import Ix.Address.Pure
import Ix.Frontend.Sym
import Ix.Frontend.Parser.Command
import Ix.Frontend.Elab.CorePure
import Ix.Frontend.ImportManifest
import Ix.Frontend.Circuit.IxonLiteV6
import Ix.Frontend.Circuit.Wire

set_option autoImplicit false

namespace Ix.Frontend.VerifyElabV1

open _root_.Ix
open _root_.Ix.ClaimV1
open _root_.Ix.Frontend
open _root_.Ix.Frontend.Parser
open _root_.Ix.Frontend.Elab
open _root_.Ix.Frontend.ImportManifest
open _root_.Ix.Frontend.Circuit.IxonLiteV6
open _root_.Ix.Frontend.Circuit.Wire
open _root_.Ix.IxonV6.RoleTableV6

/-- Authenticated import witness bundle supplied ONLY when `ElabClaimV1.importsAddr = some _`
    (`P0-2.3`, `P0-2.4`).
    Untrusted `baseEnv`, `knownNames`, and `LayeredParserEnv.globalEnv` have been REMOVED:
    `validateImportBundleV1` deterministically reconstructs `baseEnv`, `knownNames`, and
    `IxParserEnv` SOLELY from Merkle-verified `symInclusions` and authenticated
    `targetFn`-carrying `parserSpec` entries! -/
structure ImportBundleV1 where
  manifest : ImportManifestV1
  parserSpec : AuthParserSpecV1
  roleTableBytes : ByteArray
  tcWitnesses : Array TcSelectionWitness := #[]
  /-- `MerkleV1` inclusion proofs (with optional cryptographically verified `ConstantInfo`
      payloads) from which `baseEnv` and `knownNames` are deterministically reconstructed. -/
  symInclusions : Array VerifiedSymInclusion := #[]

/-- Deterministically reconstructed import state returned by `validateImportBundleV1`. -/
structure ValidatedImportsV1 where
  roleTable : RoleTableV6
  roleTableDigest : AddressV1
  parserEnv : IxParserEnv
  baseEnv : IxElabEnv
  knownNames : NameSet
  importedTcNames : NameSet

/-- Successful result of standalone `R24` `ElabClaimV1` verification. -/
structure VerifiedElabV1 where
  claim : ElabClaimV1
  claimDigest : AddressV1
  outputAddr : AddressV1
  importsAddr? : Option AddressV1
  roleTableDigest? : Option AddressV1
  constantCount : Nat

/-- Successful result of paired `R26` `--elab-proof` verification linking source text
    to a `ClaimV1.checkEnv` root or `ClaimV1.check` constant address. -/
structure PairedElabLinkV1 where
  elabResult : VerifiedElabV1
  targetClaim : ClaimV1
  linkedAddr : AddressV1

/-- Compute `64 B` `B2M16` digest of canonical parsed syntax bytes. -/
def syntaxAddrV1 (stx : Stx) : AddressV1 :=
  AddressV1.b2m16Pure (byteListToByteArray (encodeSyntaxAcc stx .nil))

/-- Compute `64 B` `B2M16` digest of canonical alpha-normalized environment bytes. -/
def alphaEnvAddrV1 (elabEnv : IxElabEnv) : Except String AddressV1 := do
  let some bs := encodeAlphaEnv? elabEnv
    | throw "VerifyElabV1: failed to encode alpha-canonical elaboration environment"
  pure (AddressV1.b2m16Pure (byteListToByteArray bs))

/-- Validate an `ImportBundleV1` against `expectedImportsAddr` (`P0-2.3`, `P0-2.4`):
    1. Verifies `RoleTableV6` (`0xE8 0x0C`) and `ImportManifestV1` against `expectedImportsAddr`.
    2. Verifies `parserSpec` (including `targetFn` & `notationRule?`) against `parserEnvRoot`
       and deterministically reconstructs `IxParserEnv` from `defaultParserEnv` alone.
    3. Verifies all contiguous higher-priority prefix `tcWitnesses` against `tcRoot`.
    4. Verifies every `symInclusions` Merkle path + cryptographic `ConstantInfo` payload
       digest + Defense 5 safety, and deterministically reconstructs `baseEnv`, `knownNames`,
       and `importedTcNames` from scratch! -/
def validateImportBundleV1 (bundle : ImportBundleV1) (expectedImportsAddr : AddressV1) :
    Except String ValidatedImportsV1 := do
  let (rt, rtDigest) ← validateRoleTableV6Bytes bundle.roleTableBytes
  unless rtDigest == bundle.manifest.roleTableDigest do
    throw "VerifyElabV1: RoleTableV6 digest does not match ImportManifestV1.roleTableDigest"
  validateManifestV1 bundle.manifest expectedImportsAddr
  let parserEnv ← verifyAndReconstructParserEnv bundle.parserSpec bundle.manifest.parserEnvRoot
  checkDefense3WitnessedTcCoe bundle.manifest bundle.tcWitnesses
  let (baseEnv, knownNames, importedTcNames) ←
    reconstructBaseEnvFromInclusions bundle.manifest bundle.symInclusions
  pure {
    roleTable := rt
    roleTableDigest := rtDigest
    parserEnv
    baseEnv
    knownNames
    importedTcNames
  }

/-- Canonical empty manifest used for Defense 1 checks when `ElabClaimV1.importsAddr = none`. -/
def standaloneNoImportsManifest : ImportManifestV1 := {
  dirRoot := AddressV1.zero
  entryCount := 0
  parserEnvRoot := AddressV1.zero
  tcRoot := AddressV1.zero
  tcEntryCount := 0
  roleTableDigest := AddressV1.zero
  autoImplicitAllowed := false
  relaxedAutoImplicitAllowed := false
}

/-- Post-import stage of `verifyStandaloneElabV1`: strict parsing, Defense 1, optional
    `syntaxAddr` check, post-elaboration Defenses 3–5, and per-`kind` output verification. -/
def verifyStandaloneElabStage
    (ec : ElabClaimV1)
    (srcSym : Sym)
    (srcText : String)
    (importBundle? : Option ImportBundleV1)
    (targetConstName? : Option Ix.Name)
    (surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm))
    (adviceMap : List (Ixon.Univ × Ixon.Univ))
    (roleTable? : Option RoleTableV6)
    (roleTableDigest? : Option AddressV1)
    (parserEnv : IxParserEnv)
    (baseEnv : IxElabEnv)
    (knownNames : NameSet)
    (importedTcNames : NameSet)
    (manifest : ImportManifestV1) : Except String VerifiedElabV1 := do
  -- Parse strictly (Defense 2 UTF-8/bidi ban + Defense 1 `set_option` ban) using ONLY
  -- the deterministically reconstructed `parserEnv`.
  let (modStx, _) ← parseModuleBytesStrict srcSym parserEnv

  -- Check Defense 1 (no unbound auto-implicit variables across ALL decl kinds including
  -- `inductive`, `structure`, `class`, `instance`) against parsed syntax.
  checkDefense1NoAutoImplicit srcText manifest modStx knownNames

  -- Verify optional `syntaxAddr`.
  let actualStxAddr := syntaxAddrV1 modStx
  if let some expStx := ec.syntaxAddr then
    unless actualStxAddr == expStx do
      throw s!"VerifyElabV1: syntaxAddr B2M16 mismatch (got {actualStxAddr}, expected {expStx})"

  -- Post-elaboration shared Pollack Defenses 3, 4 (non-bypassable AST check!), and 5.
  let checkPostElabDefenses (elabEnv : IxElabEnv) : Except String Unit := do
    -- Defense 4 (P0-2.5): ALWAYS extract & check all surface `match` expressions from `modStx`!
    checkDefense4ModuleSyntax elabEnv modStx
    for (indName, arms) in surfaceMatches do
      checkDefense4SurfaceMatch elabEnv indName arms
    -- Defense 3 (P0-2.4): bind EVERY elaborated external TC/coercion lookup to a verified witness!
    if let some bundle := importBundle? then
      let modIdx ← buildModuleIndex modStx
      let queries ← extractElaboratedTcQueries elabEnv modIdx importedTcNames
      verifyElaboratedTcQueriesBound queries bundle.manifest bundle.tcWitnesses
    -- Defense 5: no sorryAx / inert / unsafe / partial.
    checkDefense5NoSorryUnsafePartial elabEnv

  match ec.kind with
  | .parseOnly =>
    if ec.seedPrelude || ec.syntaxAddr.isSome || ec.exportsAddr.isSome then
      throw "VerifyElabV1: parseOnly ElabClaimV1 forbids seedPrelude/syntaxAddr/exportsAddr"
    unless actualStxAddr == ec.outputAddr do
      throw s!"VerifyElabV1: parseOnly outputAddr mismatch (got {actualStxAddr}, expected {ec.outputAddr})"
    pure {
      claim := ec
      claimDigest := Ix.ClaimV1.commit (.elab ec)
      outputAddr := actualStxAddr
      importsAddr? := ec.importsAddr
      roleTableDigest?
      constantCount := 0
    }
  | .alphaEnv =>
    if ec.exportsAddr.isSome then
      throw "VerifyElabV1: alphaEnv ElabClaimV1 forbids unverified exportsAddr"
    let elabEnv ← elabModuleSyntaxCorePure modStx baseEnv ec.seedPrelude
    checkPostElabDefenses elabEnv
    let actualOut ← alphaEnvAddrV1 elabEnv
    unless actualOut == ec.outputAddr do
      throw s!"VerifyElabV1: alphaEnv outputAddr mismatch (got {actualOut}, expected {ec.outputAddr})"
    pure {
      claim := ec
      claimDigest := Ix.ClaimV1.commit (.elab ec)
      outputAddr := actualOut
      importsAddr? := ec.importsAddr
      roleTableDigest?
      constantCount := elabEnv.constOrder.length
    }
  | .ixonEnv =>
    if ec.exportsAddr.isSome then
      throw "VerifyElabV1: ixonEnv ElabClaimV1 forbids unverified exportsAddr"
    let elabEnv ← elabModuleSyntaxCorePure modStx baseEnv ec.seedPrelude
    checkPostElabDefenses elabEnv
    let liteV6 ← compileClosedEnvV6 elabEnv roleTable? adviceMap
    let some rootAddr := canonicalMerkleRootV6 liteV6
      | throw "VerifyElabV1: IxonLiteV6 produced no claimable ConstantV6 records"
    unless rootAddr == ec.outputAddr do
      throw s!"VerifyElabV1: ixonEnv MerkleV1 root mismatch (got {rootAddr}, expected {ec.outputAddr})"
    pure {
      claim := ec
      claimDigest := Ix.ClaimV1.commit (.elab ec)
      outputAddr := rootAddr
      importsAddr? := ec.importsAddr
      roleTableDigest?
      constantCount := liteV6.consts.size
    }
  | .singleConst =>
    if ec.exportsAddr.isSome then
      throw "VerifyElabV1: singleConst ElabClaimV1 forbids exportsAddr"
    -- P0-2.5: REQUIRE explicit authenticated `targetConstName?` (NEVER fall back to `decls.back?`!).
    let some targetName := targetConstName?
      | throw "VerifyElabV1 (P0-2.5): singleConst claim requires explicit authenticated targetConstName? (silent decls.back? fallback is forbidden)"
    let modIdx ← buildModuleIndex modStx
    unless modIdx.declByName.contains targetName do
      throw s!"VerifyElabV1 (P0-2.5): target constant '{targetName}' is not declared in source module"
    let elabEnv ← elabModuleSyntaxCorePure modStx baseEnv ec.seedPrelude
    checkPostElabDefenses elabEnv
    let liteV6 ← compileClosedEnvV6 elabEnv roleTable? adviceMap
    let some targetAddr64 := liteV6.named.get? targetName
      | throw s!"VerifyElabV1: target constant '{targetName}' not found in compiled ConstantV6 env"
    unless liteV6.claimable.contains targetAddr64 do
      throw s!"VerifyElabV1: target constant '{targetName}' is not claimable (unsafe/partial/inert)"
    let targetAddr := addrV1Of64 targetAddr64
    unless targetAddr == ec.outputAddr do
      throw s!"VerifyElabV1: singleConst outputAddr mismatch (got {targetAddr}, expected {ec.outputAddr})"
    pure {
      claim := ec
      claimDigest := Ix.ClaimV1.commit (.elab ec)
      outputAddr := targetAddr
      importsAddr? := ec.importsAddr
      roleTableDigest?
      constantCount := liteV6.consts.size
    }

/-- Pure `R24` (`--allow-elab-claim`) verification entrypoint for `Ix 0.6.0` `ElabClaimV1`.
    Enforces `P0-2.3` (deterministic reconstruction from verified proofs, fail-closed on
    `importsAddr = none` + `some bundle`), `P0-2.4` (every elaborated external TC/coercion
    query bound to a contiguous higher-priority prefix witness), `P0-2.5` (non-bypassable
    Defense 4 on parsed syntax + explicit authenticated `targetConstName?` for `singleConst`),
    and `P1-2.2` (comment-aware `set_option` ban + `inductive`/`structure` autoImplicit ban). -/
def verifyStandaloneElabV1
    (claimBytes : ByteArray)
    (srcBytes : ByteArray)
    (importBundle? : Option ImportBundleV1 := none)
    (targetConstName? : Option Ix.Name := none)
    (surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm) := #[])
    (adviceMap : List (Ixon.Univ × Ixon.Univ) := [])
    (maxMinor? : Option UInt8 := none) : Except String VerifiedElabV1 := do
  let decoded ← Ix.ClaimV1.de claimBytes maxMinor?
  let .elab ec := decoded
    | throw "VerifyElabV1: claim is not an ElabClaimV1 (0xE8 0x0B)"
  let actualSrcAddr := AddressV1.b2m16Pure srcBytes
  unless actualSrcAddr == ec.sourceAddr do
    throw s!"VerifyElabV1: sourceAddr B2M16 mismatch (got {actualSrcAddr}, expected {ec.sourceAddr})"
  let srcSym := Sym.ofUInt8List srcBytes.data.toList
  unless Sym.validateUtf8SourceSafe srcSym do
    throw "Pollack Defense 2: invalid UTF-8 or banned bidi/invisible/control character in source"
  let srcText := Sym.toString srcSym
  checkNoBannedAutoImplicitOptionStrict srcText

  -- Authenticate `importsAddr` bundle + `RoleTableV6` (`0xE8 0x0C`); fail closed on mismatch!
  let (roleTable?, roleTableDigest?, parserEnv, baseEnv, knownNames, importedTcNames, manifest) ←
    match ec.importsAddr, importBundle? with
    | some expImp, some bundle =>
      let v ← validateImportBundleV1 bundle expImp
      pure (some v.roleTable, some v.roleTableDigest, v.parserEnv, v.baseEnv, v.knownNames, v.importedTcNames, bundle.manifest)
    | some _, none =>
      throw "VerifyElabV1: ElabClaimV1 specifies importsAddr but no ImportBundleV1 was provided"
    | none, some _ =>
      throw "VerifyElabV1 (P0-2.3): ElabClaimV1 has importsAddr = none, so supplying an ImportBundleV1 is forbidden"
    | none, none =>
      pure (none, none, defaultParserEnv, IxElabEnv.empty, NameSet.empty, NameSet.empty, standaloneNoImportsManifest)

  verifyStandaloneElabStage ec srcSym srcText importBundle? targetConstName?
    surfaceMatches adviceMap roleTable? roleTableDigest? parserEnv baseEnv
    knownNames importedTcNames manifest

/-- Strict `P0-2.5` context & assumption gate for paired `R26` `--elab-proof` verification:
    - `assumptions = none` (forbids self-assuming `A ⊢ A` and conditional claims),
    - `ctx.bindingAssumed = false`, `ctx.literalClass = false`,
    - `ctx.axioms = none` (standard three axioms only, or explicitly approved `allowedAxiomSets`),
    - `ctx.spec` non-zero AND strictly equal to pinned `expectedSpec?` (always required, even when
      `importsAddr = some _`), and
    - `ctx.binding` non-zero AND strictly equal to pinned `expectedBinding?` (always required)
      AND equal to `elabRes.roleTableDigest?` when `importsAddr = some _`. -/
def validatePairedContextV1 (ctx : ClaimContextV1) (assumptions : Option AddressV1)
    (elabRes : VerifiedElabV1)
    (expectedBinding? : Option AddressV1 := none)
    (expectedSpec? : Option AddressV1 := none)
    (allowedAxiomSets : Array AddressV1 := #[]) : Except String Unit := do
  if let some asm := assumptions then
    throw s!"VerifyElabV1 (R26 / P0-2.5): conditional target claim with non-empty assumptions {asm} (e.g. self-assuming A ⊢ A) is forbidden"
  if ctx.bindingAssumed then
    throw "VerifyElabV1 (R26 / P0-2.5): target claim with bindingAssumed = true is forbidden"
  if ctx.literalClass then
    throw "VerifyElabV1 (R26 / P0-2.5): target claim with literalClass = true is forbidden"
  if let some ax := ctx.axioms then
    unless allowedAxiomSets.contains ax do
      throw s!"VerifyElabV1 (R26 / P0-2.5): target claim depends on unapproved non-standard axioms {ax}"
  if ctx.spec == AddressV1.zero then
    throw "VerifyElabV1 (R26 / P0-2.5): target claim has zero specification digest"
  let some expSpec := expectedSpec?
    | throw "VerifyElabV1 (R26 / P0-2.5): expectedSpec? must be pinned (unpinned ctx.spec is forbidden)"
  unless ctx.spec == expSpec do
    throw s!"VerifyElabV1 (R26 / P0-2.5): target claim spec {ctx.spec} != expected {expSpec}"
  if ctx.binding == AddressV1.zero then
    throw "VerifyElabV1 (R26 / P0-2.5): target claim has zero role-table binding digest"
  let some expBind := expectedBinding?
    | throw "VerifyElabV1 (R26 / P0-2.5): expectedBinding? must be pinned (unpinned RoleTableV6 binding is forbidden)"
  if let some rtDig := elabRes.roleTableDigest? then
    unless ctx.binding == rtDig do
      throw s!"VerifyElabV1 (R26 / P0-2.5): target claim role-table binding {ctx.binding} != authenticated RoleTableV6 digest {rtDig}"
  unless ctx.binding == expBind do
    throw s!"VerifyElabV1 (R26 / P0-2.5): target claim role-table binding {ctx.binding} != expected {expBind}"
  pure ()

/-- Pure `R26` (`--elab-proof`) paired verification entrypoint: certifies source-to-claim
    elaboration linkage (`verifyStandaloneElabV1` + exact output linkage to a
    `ClaimV1.checkEnv` root or `ClaimV1.check` constant address) and strict target-claim
    context, unconditional assumption, and role-table binding gates (`validatePairedContextV1`).

    This function does NOT perform STARK proof verification or kernel typing verification
    of `targetClaimBytes`; callers must separately verify the target typing proof.
    Prefer `verifyPairedElabV1Pinned` whenever both `expectedSpec` and `expectedBinding`
    are known. -/
def verifyPairedElabV1
    (elabClaimBytes : ByteArray)
    (targetClaimBytes : ByteArray)
    (srcBytes : ByteArray)
    (importBundle? : Option ImportBundleV1 := none)
    (targetConstName? : Option Ix.Name := none)
    (surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm) := #[])
    (adviceMap : List (Ixon.Univ × Ixon.Univ) := [])
    (maxMinor? : Option UInt8 := none)
    (expectedBinding? : Option AddressV1 := none)
    (expectedSpec? : Option AddressV1 := none)
    (allowedAxiomSets : Array AddressV1 := #[]) : Except String PairedElabLinkV1 := do
  let elabRes ← verifyStandaloneElabV1 elabClaimBytes srcBytes importBundle?
    targetConstName? surfaceMatches adviceMap maxMinor?
  let targetClaim ← Ix.ClaimV1.de targetClaimBytes maxMinor?
  let linkedAddr ←
    match targetClaim with
    | .checkEnv ctx root assumptions =>
      validatePairedContextV1 ctx assumptions elabRes expectedBinding? expectedSpec? allowedAxiomSets
      unless elabRes.claim.kind == .ixonEnv do
        throw s!"VerifyElabV1 (R26): expected kind=ixonEnv to link with checkEnv, got {repr elabRes.claim.kind}"
      unless elabRes.outputAddr == root do
        throw s!"VerifyElabV1 (R26): ElabClaimV1 outputAddr {elabRes.outputAddr} != checkEnv root {root}"
      pure root
    | .check ctx constAddr assumptions =>
      validatePairedContextV1 ctx assumptions elabRes expectedBinding? expectedSpec? allowedAxiomSets
      unless elabRes.claim.kind == .singleConst do
        throw s!"VerifyElabV1 (R26): expected kind=singleConst to link with check, got {repr elabRes.claim.kind}"
      unless targetConstName?.isSome do
        throw "VerifyElabV1 (R26 / P0-2.5): singleConst paired check requires explicit targetConstName?"
      unless elabRes.outputAddr == constAddr do
        throw s!"VerifyElabV1 (R26): ElabClaimV1 outputAddr {elabRes.outputAddr} != check constAddr {constAddr}"
      pure constAddr
    | other =>
      throw s!"VerifyElabV1 (R26): cannot link ElabClaimV1 against non-typing claim {repr other}"
  pure { elabResult := elabRes, targetClaim, linkedAddr }

/-- Strict pinned `R26` (`--elab-proof`) verification entrypoint requiring non-optional
    `expectedSpec` and `expectedBinding` digests. Certifies source-to-claim elaboration
    linkage and strict context, unconditional assumption, and role-table binding gates
    against those pinned digests (it does NOT perform STARK or kernel typing verification
    of `targetClaimBytes`; callers must verify the target typing proof independently). -/
def verifyPairedElabV1Pinned
    (elabClaimBytes : ByteArray)
    (targetClaimBytes : ByteArray)
    (srcBytes : ByteArray)
    (expectedSpec : AddressV1)
    (expectedBinding : AddressV1)
    (importBundle? : Option ImportBundleV1 := none)
    (targetConstName? : Option Ix.Name := none)
    (surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm) := #[])
    (adviceMap : List (Ixon.Univ × Ixon.Univ) := [])
    (maxMinor? : Option UInt8 := none)
    (allowedAxiomSets : Array AddressV1 := #[]) : Except String PairedElabLinkV1 :=
  verifyPairedElabV1 elabClaimBytes targetClaimBytes srcBytes importBundle?
    targetConstName? surfaceMatches adviceMap maxMinor?
    (some expectedBinding) (some expectedSpec) allowedAxiomSets

end Ix.Frontend.VerifyElabV1
