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

/-- Authenticated import witness bundle supplied when `ElabClaimV1.importsAddr = some _`
    (or whenever a caller provides a `RoleTableV6`, layered parser env, or TC witnesses). -/
structure ImportBundleV1 where
  manifest : ImportManifestV1
  parserEnv : LayeredParserEnv
  roleTableBytes : ByteArray
  tcWitnesses : Array TcSelectionWitness := #[]
  knownNames : NameSet := NameSet.empty
  /-- Optional pre-populated imported elaboration environment (already verified against `dirRoot`). -/
  baseEnv : IxElabEnv := IxElabEnv.empty
  /-- Optional `MerkleV1` inclusion proofs binding imported symbols in `baseEnv` to `manifest.dirRoot`. -/
  symInclusions : Array (ImportSymEntry × Ix.Merkle.MerklePathV1) := #[]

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

/-- Validate an `ImportBundleV1` against `expectedImportsAddr` (checking `RoleTableV6`,
    `ImportManifestV1`, `LayeredParserEnv`, TC/coe sorted-Merkle witnesses, symbol inclusions,
    and Defense 5 safety of every imported entry). -/
def validateImportBundleV1 (bundle : ImportBundleV1) (expectedImportsAddr : AddressV1) :
    Except String (RoleTableV6 × AddressV1) := do
  let (rt, rtDigest) ← validateRoleTableV6Bytes bundle.roleTableBytes
  unless rtDigest == bundle.manifest.roleTableDigest do
    throw "VerifyElabV1: RoleTableV6 digest does not match ImportManifestV1.roleTableDigest"
  validateManifestV1 bundle.manifest expectedImportsAddr
  verifyAuthParserEnv bundle.parserEnv bundle.manifest.parserEnvRoot
  checkDefense3WitnessedTcCoe bundle.manifest bundle.tcWitnesses
  for (entry, path) in bundle.symInclusions do
    unless verifySymInclusion bundle.manifest.dirRoot bundle.manifest.entryCount entry path do
      throw s!"VerifyElabV1: invalid MerkleV1 inclusion proof for imported symbol '{entry.fullName}'"
    unless entry.attrs.isSafeForPollack do
      throw s!"Pollack Defense 5: imported symbol '{entry.fullName}' is unsafe, partial, or inert"
  pure (rt, rtDigest)

/-- Pure `R24` (`--allow-elab-claim`) verification entrypoint for `Ix 0.6.0` `ElabClaimV1`. -/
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
  checkNoBannedAutoImplicitOption srcText

  -- Authenticate optional `importsAddr` bundle + `RoleTableV6` (`0xE8 0x0C`).
  let (roleTable?, roleTableDigest?, parserEnv, baseEnv, knownNames) ←
    match ec.importsAddr, importBundle? with
    | some expImp, some bundle =>
      let (rt, rtDig) ← validateImportBundleV1 bundle expImp
      pure (some rt, some rtDig, bundle.parserEnv.globalEnv, bundle.baseEnv, bundle.knownNames)
    | some _, none =>
      throw "VerifyElabV1: ElabClaimV1 specifies importsAddr but no ImportBundleV1 was provided"
    | none, some bundle =>
      -- Caller supplied a bundle even without `importsAddr` (e.g. RoleTableV6 / parser env check).
      let (rt, rtDig) ← validateRoleTableV6Bytes bundle.roleTableBytes
      if bundle.manifest.autoImplicitAllowed || bundle.manifest.relaxedAutoImplicitAllowed then
        throw "Pollack Defense 1: autoImplicit/relaxedAutoImplicit forbidden"
      verifyAuthParserEnv bundle.parserEnv bundle.manifest.parserEnvRoot
      checkDefense3WitnessedTcCoe bundle.manifest bundle.tcWitnesses
      pure (some rt, some rtDig, bundle.parserEnv.globalEnv, bundle.baseEnv, bundle.knownNames)
    | none, none =>
      pure (none, none, defaultParserEnv, IxElabEnv.empty, NameSet.empty)

  -- Parse strictly (Defense 2 UTF-8/bidi ban + Defense 1 `set_option` ban).
  let (modStx, _) ← parseModuleBytesStrict srcSym parserEnv

  -- Check Defense 1 (no unbound auto-implicit variables) against parsed syntax.
  if let some bundle := importBundle? then
    checkDefense1NoAutoImplicit srcText bundle.manifest modStx knownNames
  else
    let dummyManifest : ImportManifestV1 := {
      dirRoot := AddressV1.zero
      entryCount := 0
      parserEnvRoot := AddressV1.zero
      tcRoot := AddressV1.zero
      tcEntryCount := 0
      roleTableDigest := AddressV1.zero
      autoImplicitAllowed := false
      relaxedAutoImplicitAllowed := false
    }
    checkDefense1NoAutoImplicit srcText dummyManifest modStx knownNames

  -- Verify optional `syntaxAddr`.
  let actualStxAddr := syntaxAddrV1 modStx
  if let some expStx := ec.syntaxAddr then
    unless actualStxAddr == expStx do
      throw s!"VerifyElabV1: syntaxAddr B2M16 mismatch (got {actualStxAddr}, expected {expStx})"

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
    let elabEnv ← elabModuleSyntaxCorePure modStx baseEnv ec.seedPrelude
    for (indName, arms) in surfaceMatches do
      checkDefense4SurfaceMatch elabEnv indName arms
    checkDefense5NoSorryUnsafePartial elabEnv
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
    let elabEnv ← elabModuleSyntaxCorePure modStx baseEnv ec.seedPrelude
    for (indName, arms) in surfaceMatches do
      checkDefense4SurfaceMatch elabEnv indName arms
    checkDefense5NoSorryUnsafePartial elabEnv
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
    let elabEnv ← elabModuleSyntaxCorePure modStx baseEnv ec.seedPrelude
    for (indName, arms) in surfaceMatches do
      checkDefense4SurfaceMatch elabEnv indName arms
    checkDefense5NoSorryUnsafePartial elabEnv
    let liteV6 ← compileClosedEnvV6 elabEnv roleTable? adviceMap
    let targetName ← match targetConstName? with
      | some nm => pure nm
      | none =>
        let modIdx ← buildModuleIndex modStx
        let some lastDecl := modIdx.decls.back?
          | throw "VerifyElabV1: empty module cannot satisfy singleConst claim"
        pure lastDecl.fullName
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

/-- Pure `R26` (`--elab-proof`) paired verification entrypoint: validates `ElabClaimV1`
    and verifies exact linkage to a `ClaimV1.checkEnv` root or `ClaimV1.check` constant address. -/
def verifyPairedElabV1
    (elabClaimBytes : ByteArray)
    (targetClaimBytes : ByteArray)
    (srcBytes : ByteArray)
    (importBundle? : Option ImportBundleV1 := none)
    (targetConstName? : Option Ix.Name := none)
    (surfaceMatches : Array (Ix.Name × Array SurfaceMatchArm) := #[])
    (adviceMap : List (Ixon.Univ × Ixon.Univ) := [])
    (maxMinor? : Option UInt8 := none) : Except String PairedElabLinkV1 := do
  let elabRes ← verifyStandaloneElabV1 elabClaimBytes srcBytes importBundle?
    targetConstName? surfaceMatches adviceMap maxMinor?
  let targetClaim ← Ix.ClaimV1.de targetClaimBytes maxMinor?
  let linkedAddr ←
    match targetClaim with
    | .checkEnv _ root _ =>
      unless elabRes.claim.kind == .ixonEnv do
        throw s!"VerifyElabV1 (R26): expected kind=ixonEnv to link with checkEnv, got {repr elabRes.claim.kind}"
      unless elabRes.outputAddr == root do
        throw s!"VerifyElabV1 (R26): ElabClaimV1 outputAddr {elabRes.outputAddr} != checkEnv root {root}"
      pure root
    | .check _ constAddr _ =>
      unless elabRes.claim.kind == .singleConst do
        throw s!"VerifyElabV1 (R26): expected kind=singleConst to link with check, got {repr elabRes.claim.kind}"
      unless elabRes.outputAddr == constAddr do
        throw s!"VerifyElabV1 (R26): ElabClaimV1 outputAddr {elabRes.outputAddr} != check constAddr {constAddr}"
      pure constAddr
    | other =>
      throw s!"VerifyElabV1 (R26): cannot link ElabClaimV1 against non-typing claim {repr other}"
  pure { elabResult := elabRes, targetClaim, linkedAddr }

end Ix.Frontend.VerifyElabV1
