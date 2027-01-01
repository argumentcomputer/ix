import IxCCAiur.Compression.Refine.EndToEnd.StreamDriverFixedRootedE2E
import Ix.Cert.Aggr.V7CatalogDerivation
import Ix.Cert.Aggr.V7RangeInputs
import Ix.Cert.Aggr.V7LinkInputs
import Ix.Cert.Whir.FixedHopV7Claims
import Ix.Cert.Whir.V7BatchFraming
import IxCCAiur.Compression.Refine.EndToEnd.V7CheckedDirect
import IxCCAiur.Compression.Refine.EndToEnd.V7CheckedCoverage
import Ix.Cert.Whir.V7System
import Ix.Cert.Whir.V7Pinned
import Ix.Cert.Whir.SingleDigestHost
import Ix.Cert.Whir.SingleDigestDirect
import Ix.Cert.Whir.SingleDigestTranscript
import Ix.Cert.Whir.SingleDigestBatch
import Ix.Cert.Whir.SingleDigestKeys
import Ix.Cert.Whir.SingleDigestQueries
import Ix.Cert.Whir.SingleDigestHostExecution
import Ix.Cert.Whir.SingleDigestAuditHost
import Ix.Cert.Whir.SingleDigestWhirHost
import Ix.Cert.Whir.SingleDigestDomain
import Ix.Cert.Whir.SingleDigestRoutes
import Ix.Cert.Whir.SingleDigestRecording
import Ix.Cert.V7.ProfileAgreement
import IxCCAiur.Compression.Refine.EndToEnd.ShippedLinkGateSound
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Canonical
import CryptixProofs.CertiWHIR.Exec.BridgedTrace
import IxCCAiur.Compression.Refine.EndToEnd.V7BindingDischarge
import Ix.Cert.Whir.V7ClaimLink
import IxCCAiur.Compression.Refine.EndToEnd.V7DirectCompiled
import IxCCAiur.Compression.Refine.EndToEnd.V7ExtractedTree
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMV7Tree
import IxCCAiur.IxVM.V7VerifiedChain
import Ix.Cert.Aggr.V7QuadEntry
import Ix.Cert.Aggr.V7PairEntry
import IxCCAiur.Compression.Refine.Aggr.KeyIdentity
import IxCCAiur.Compression.Refine.Aggr.ShapesStructural64
import IxCCAiur.Compression.Refine.Aggr.ShapesClaims
import IxCCAiur.Compression.Refine.Aggr.ShapesWrap
import IxCCAiur.Compression.Oracle.RefG.CombineG
import IxCCAiur.Compression.Oracle.RefG.FixedObservedG
import Ix.Cert.IxVMBridge.WhirDispatch
import CryptixProofs.CertiWHIR.P3.WhirExt5Sound
import Ix.Cert.IxVMBridge.V7Envelope
import Ix.Ledger.AcceptPaths
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMClosureManifest
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedAggrE2E
import IxCCAiur.Compression.Refine.EndToEnd.StreamDriverFixedE2E
import IxVM_A_Refinement.Endpoint.ConditionalShards
import IxVM_A_Refinement.Endpoint.EvalSound
import Ix.Cert.MultiStark.BatchLogDeg23
import Ix.Cert.MultiStark.OuterZkSound
import Ix.Cert.MultiStark.OuterCompiledPinnedSound
import Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound
import Ix.Cert.MultiStark.OuterClaimPinnedSound
import Ix.Cert.MultiStark.OuterClaimTiling2PinnedSound
import Ix.Cert.MultiStark.OuterZkCompiled
import Ix.Cert.MultiStark.V7PureVerifierSound
import Ix.Cert.V7.Params
import Ix.Cert.Whir.BoundVerifierSound
import Ix.Cert.Aggr.RecursionPcdDepth
import Ix.Cert.Aggr.EndToEnd
import Ix.Cert.Aggr.IxVMAAggregateSpec
import Ix.Cert.Aggr.AggregationV7Sound
import Ix.Cert.Aggr.RelativizedQrom
import Ix.Cert.Aggr.V7OuterQromCapstone
import Ix.HostAdmission.Theorems
import Ix.HostAdmission.VerifyHostSound
import Ix.Cert.CompileCorrectProof
import Ix.Cert.CompileWritten
import Ix.Cert.Frontend.VerifyElabSound
import Ix.Cert.IxVMBridge.Displayed
import Ix.Cert.Security.GuardedField
import Ix.Cert.Security.GuardedCounts
import Ix.Cert.Security.GuardedArity
import Ix.Cert.Security.GuardedPerChannel
import Ix.Cert.ProgramBridge.OuterTiling2Sound
import IxCCCorrect.CellsGroundedSound
import IxCCCorrect.CellsGroundedBytesSound
import IxCCCorrect.Ep1Bridge.CellsShipped

/-! Check the CLI's theorem references against the built declarations.
This complements CheckDocs, which also accepts module names and source files.
The CLI sometimes gives the enclosing namespace once for a list of names.

The default command checks the committed index. Set IX_CLAIM_BINDERS_WRITE
to the target path when regenerating after reviewing changes. Set
IX_CLAIM_BINDERS_FULL to an additional output path for the expanded lists. -/

open Lean

private def theoremReference? (s : String) : Option Name := do
  let base := if s.endsWith "." then (s.dropEnd 1).toString else s
  let short := (base.splitOn ".").getLast!
  if base.startsWith "OuterCompact.outerVerify_" && !base.endsWith "_hypotheses" then
    return `Ix.Cert.MultiStark ++ base.toName
  if short.startsWith "compiled_ixvm_" then
    if base.contains '.' then return base.toName
    if short.startsWith "compiled_ixvm_certified_" then
      return `IxCCAiur.IxVM.CompiledEndToEnd ++ short.toName
    if short.startsWith "compiled_ixvm_driver_" then
      return `Refine.EndToEnd.CompiledIxVMAggrE2E ++ short.toName
    if short.startsWith "compiled_ixvm_outer_" then
      return `Refine.EndToEnd.CompiledIxVMOuterE2E ++ short.toName
    return short.toName
  if short.startsWith "ixVmC2p23_" then
    if base.contains '.' then return base.toName
    return `Ix.Cert.MultiStark.BatchLogDeg23 ++ short.toName
  if short.startsWith "verifyV7Envelope_" || short.startsWith "verifyV7ZkEnvelope_" ||
      short.startsWith "verifyBoundWhirV2_" then
    if base.contains '.' then return base.toName
    return `Ix.Cert.Aggr.RelativizedQrom ++ short.toName
  if ["IxVM.Refinement.Endpoint.", "Ix.Cert.Aggr.aggregated_root_",
      "Ix.Cert.Aggr.RecursionPcdDepth.", "Ix.Cert.MultiStark.OuterCompact.outerVerify_"].any
      (base.startsWith ·) then
    return base.toName
  if ["Refine.EndToEnd.StreamDriverFixedE2E.", "Refine.EndToEnd.CompiledIxVMFixedAggrE2E.",
      "Refine.EndToEnd.StreamDriverFixedRootedE2E.",
      "Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E."].any
      (base.startsWith ·) && short.toList.head?.any Char.isLower then
    return base.toName
  none

open Lean.Meta Lean.Elab.Command

private def binderLine (decl : Name) (localCondition : Bool) (x : Expr) : MetaM String := do
  let d ← x.fvarId!.getDecl
  let raw := d.userName.eraseMacroScopes
  let n := if raw.isImplementationDetail || raw.isAnonymous || raw.isInaccessibleUserName then "_"
    else toString raw
  let name := match d.binderInfo with
    | .default => n
    | .implicit => "{" ++ n ++ "}"
    | .strictImplicit => "⦃" ++ n ++ "⦄"
    | .instImplicit => "[" ++ n ++ "]"
  -- An abstract implementation certificate must never replace the
  -- executable binding check on the compiled stream route.
  if decl.toString.contains "_fused_stream_" && (d.type.find? fun t =>
      t.isConstOf ``IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow ||
      t.isConstOf ``IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert).isSome then
    throwError "{decl} still takes an abstract binding premise {n}"
  let kind := if (n == "hLinked" || n == "hLinkedV") &&
      d.type.isAppOfArity ``Eq 3 && d.type.appArg!.isConstOf ``Bool.true &&
      d.type.appFn!.appArg!.isAppOf `IxCC.AiurBackend.StreamBindings.checkLinked then
      "CI"
    else if localCondition then "open (local)" else "open"
  let type := (← ppExpr d.type).pretty 100000
  return s!"{kind}  {name} : {type}"

-- Do not descend into the *domain* of an implication. Its entire type is
-- already recorded as one premise. Follow the positive result branches,
-- including bounds quantified after existentially supplied verifier witnesses.
private partial def binderLines (decl : Name) (e : Expr) (localCondition := false)
    (unfolded : NameSet := {}) :
    MetaM (Array String) := do
  let e := e.consumeMData
  if e.isForall then
    return ← forallTelescope e fun xs rest => do
      let lines ← xs.mapM (binderLine decl localCondition)
      return lines ++ (← binderLines decl rest localCondition unfolded)
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 then
    return (← binderLines decl e.appFn!.appArg! true unfolded) ++
      (← binderLines decl e.appArg! true unfolded)
  if e.isAppOfArity ``Exists 2 then
    if let .lam n ty body bi := e.appArg!.consumeMData then
      return ← withLocalDecl n bi ty fun x =>
        binderLines decl (body.instantiate1 x) true unfolded
  if let .letE n ty v body _ := e then
    return ← withLetDecl n ty v fun x =>
      binderLines decl (body.instantiate1 x) localCondition unfolded
  -- E.g. compileCorrect : CompileCorrect and circuitComposed : CircuitComposed.
  -- These names hide the entire statement behind a definition. Unfold just one
  -- delta step (`unfoldDefinition?`) instead of full `whnf` so arithmetic bounds
  -- (e.g. `≤ 1 / 2^355`) are not reduced, and guard against recursive predicates.
  if !e.isAppOf ``Not && !e.isAppOf ``LE.le && !e.isAppOf ``LT.lt then
    if let some n := e.getAppFn.constName? then
      if !unfolded.contains n then
        if (← getEnv).find? n matches some (.defnInfo _) then
          if let some ty ← Meta.unfoldDefinition? e then
            let ty := ty.headBeta
            if ty != e && (ty.isForall || ty.isAppOf ``Exists || ty.isAppOf ``And || ty.isAppOf ``Or) then
              return ← binderLines decl ty localCondition (unfolded.insert n)
  return #[]

private def ranges (ids : Array Nat) : String := Id.run do
  let some first := ids[0]? | return "none"
  let mut start := first
  let mut last := first
  let mut result := #[]
  let display := fun i j : Nat => if i == j then toString i else s!"{i}–{j}"
  for i in ids[1:] do
    if i != last + 1 then
      result := result.push (display start last)
      start := i
    last := i
  return String.intercalate ", " (result.push (display start last)).toList

private def preface : String :=
  "Generated from the built Lean declarations by [CheckClaimTheorems](../Scripts/CheckClaimTheorems.lean). " ++
  "Scope includes the [claims table](claims.md#2-machine-checked-theorems), the CLI theorem citations " ++
  "and all theorem roots in the compiled IxVM manifest.\n\n" ++
  "Numbers in each row are inclusive ranges in declaration order. " ++
  "Look up the number in the binder key below. Repeated entries are shared by displayed name, type and status. " ++
  "Braces denote implicit parameters and brackets denote instance arguments.\n\n" ++
  "* **open** means the theorem caller chooses the input or must supply the evidence. " ++
  "It includes data and adversary parameters as well as logical premises. " ++
  "A runnable predicate stays open unless this index identifies a check for that exact instance.\n" ++
  "* **open (local)** applies inside a result branch or after a witness has been supplied. " ++
  "The local names refer to that branch. Existential outputs and facts inside a bad event are not inputs.\n" ++
  "* **CI** means discharged by [CheckIxvmFir](../Scripts/CheckIxvmFirDriver.lean) in the IxCCAiur job " ++
  "for the linked program reconstructed from the pinned closure and equations only. " ++
  "It stays open for any other linked value.\n\n" ++
  "Read the Lean declaration for the conclusion, definitions, branch structure and implicit arguments " ++
  "suppressed by the pretty printer. The index records hypotheses without asserting that a CLI route " ++
  "satisfies them.\n"

private def inventory (names : NameSet) (full : Bool) : MetaM String := do
  let env ← getEnv
  let mut table : Std.HashMap String Nat := {}
  let mut key : Array String := #[]
  let mut rows := #[]
  let mut count := 0
  for n in names.toList.toArray.qsort (fun a b => a.toString < b.toString) do
    let some info := env.find? n | throwError "Missing claim inventory declaration {n}"
    unless info matches .thmInfo _ do continue
    let lines ← binderLines n info.type
    if n == `Ix.Cert.ReaderStreamsTrace.compileCorrect && !lines.any (·.contains "SourceAcceptsQ") then
      throwError "Missing compiler premises under CompileCorrect"
    count := count + lines.size
    if full then
      rows := rows.push s!"### `{n}`\n\n```text\n{String.intercalate "\n" lines.toList}\n```\n"
    else
      let mut ids := #[]
      for line in lines do
        if let some id := table[line]? then
          ids := ids.push id
        else
          let id := key.size + 1
          table := table.insert line id
          ids := ids.push id
          key := key.push s!"[{id}] {line}"
      rows := rows.push s!"* `{n}` — {ranges ids}"
  let title := s!"# Claim binder inventory\n\n{rows.size} theorems, {count} binder occurrences.\n\n"
  if full then return title ++ String.intercalate "\n" rows.toList
  return title ++ preface ++ "\n## Theorem index\n\n" ++ String.intercalate "\n" rows.toList ++
    "\n\n## Binder key\n\n```text\n" ++ String.intercalate "\n" key.toList ++ "\n```\n"

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
run_cmd do
  let env ← getEnv
  let mut checked : NameSet := {}
  for file in ["ClaimPolicy", "CatalogAggregate", "BatchVerifier", "CompressCmd", "VerifyCmd"] do
    let path := s!"Ix/Cli/{file}.lean"
    let source ← IO.FS.readFile path
    for (line, index) in (source.splitOn "\n").zipIdx do
      for s in line.splitToList (fun c => !(c.isAlphanum || c == '_' || c == '.' || c == '\'')) do
        let some n := theoremReference? s | continue
        if checked.contains n then continue
        unless (env.find? n).any (· matches .thmInfo _) do
          throwError "{path}:{index + 1} references missing theorem {n}"
        checked := checked.insert n
  for required in [`IxVM.Refinement.Endpoint.circuitComposed,
      `Ix.Cert.Aggr.aggregated_root_catalog_sound,
      `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked,
      `Ix.Cert.MultiStark.BatchLogDeg23.ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond,
      `Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone,
      `Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone,
      `Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone] do
    unless checked.contains required do
      throwError "Missing CLI coverage for {required}"
  -- These historical 19-shape results remain mandatory while the CLI
  -- cites them. They do not certify the 21-shape v7 public input.
  for historical in [
      `Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_aggr_vset_of_treeClosed_rooted,
      `Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_outer_aggr_of_known_target_rooted,
      `Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked_rooted,
      `Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked_rooted] do
    unless checked.contains historical do
      throwError "Missing historical rooted CLI coverage for {historical}"
  logInfo m!"Resolved {checked.toList.length} CLI theorem citations against compiled declarations"

  -- Fail-closed enforcement of the 84-accept-path theorem ledger (`Ix.Ledger.AcceptPaths`, R20).
  let ledgerSummary ← match Ix.Ledger.AcceptPaths.validateLedger with
    | .ok s => pure s
    | .error err => throwError "84-accept-path ledger invariant violation: {err}"
  let ledgerTheorems := Ix.Ledger.AcceptPaths.allCitedTheorems
  for thmStr in ledgerTheorems do
    let n := thmStr.toName
    unless (env.find? n).any (· matches .thmInfo _) do
      throwError "Ix/Ledger/AcceptPaths.lean cites missing or non-theorem declaration {n}"
  -- Live CLI source guards tied to the ledger's Track B guarantees and zero-`IO.Ref` `VerifierBundle`.
  let batchSrc ← IO.FS.readFile "Ix/Cli/BatchVerifier.lean"
  unless batchSrc.contains "mode : Mode := .lean" do
    throwError "Ix/Cli/BatchVerifier.lean: Config.mode must default to .lean"
  if batchSrc.contains "initialize " || batchSrc.contains "initialize modeRef" then
    throwError "Ix/Cli/BatchVerifier.lean: module-level mutable `initialize` hook forbidden"
  if batchSrc.contains "IO.getEnv \"IX_KEY_CHECK_CACHE\"" || batchSrc.contains "cachedKeyCheck" then
    throwError "Ix/Cli/BatchVerifier.lean: removed IX_KEY_CHECK_CACHE bypass reappeared"
  let tableAdmSrc ← IO.FS.readFile "Ix/Cli/TableAdmission.lean"
  if tableAdmSrc.contains "initialize " || tableAdmSrc.contains "checkerRef : IO.Ref" then
    throwError "Ix/Cli/TableAdmission.lean: module-level mutable `initialize`/`IO.Ref` hook forbidden"
  if tableAdmSrc.contains "IO.getEnv \"IX_TABLE_ADMISSION_CACHE\"" || tableAdmSrc.contains "tableAdmissionCacheDisabled" then
    throwError "Ix/Cli/TableAdmission.lean: removed IX_TABLE_ADMISSION_CACHE bypass reappeared"
  let pureSrc ← IO.FS.readFile "Ix/Cli/PureStarkVerifier.lean"
  if pureSrc.contains "initialize " || pureSrc.contains "backendRef : IO.Ref" then
    throwError "Ix/Cli/PureStarkVerifier.lean: module-level mutable `initialize`/`IO.Ref` hook forbidden"
  let bundleSrc ← IO.FS.readFile "Ix/Cli/IxProdBundle.lean"
  unless bundleSrc.contains "def prodBundle : Ix.Ledger.VerifiedExit.VerifierBundle" do
    throwError "Ix/Cli/IxProdBundle.lean: immutable prodBundle : VerifierBundle missing"
  let mainSrc ← IO.FS.readFile "Main.lean"
  if mainSrc.contains ".install" then
    throwError "Main.lean: mutable `.install` call forbidden (thread IxProdBundle instead)"
  unless mainSrc.contains "import Ix.Cli.IxProdBundle" do
    throwError "Main.lean: must import Ix.Cli.IxProdBundle"
  for isolatedMain in ["Ix/Cli/IxckMain.lean", "Ix/Cli/CompileMain.lean"] do
    let s ← IO.FS.readFile isolatedMain
    if s.contains "IxProdBundle" then
      throwError "{isolatedMain}: must not import IxProdBundle (TCB isolation)"
  let formalAiurSrc ← IO.FS.readFile "Ix/Cli/FormalAiur.lean"
  for banned in ["IO.getEnv \"IX_AGGR_FIXED_IXVM_VK\"",
      "IO.getEnv \"IX_IXVM_COMPILED_PIN\"",
      "IO.getEnv \"IX_IXVM_COMPILED_PIN_DIGEST\"",
      "IO.getEnv \"IX_IXVM_COMPILED_DIGEST\"",
      "IO.getEnv \"IX_IXVM_COMPILED_VK_DIGEST\""] do
    if formalAiurSrc.contains banned then
      throwError "Ix/Cli/FormalAiur.lean: removed trust-altering env lookup `{banned}` reappeared"
  unless formalAiurSrc.contains "def devKeysForFrontend" do
    throwError "Ix/Cli/FormalAiur.lean: L3 devKeysForFrontend guard missing"
  let checkLeanSrc ← IO.FS.readFile "Ix/Cli/CheckLeanCmd.lean"
  unless checkLeanSrc.contains "theorem runExit_zero" do
    throwError "Ix/Cli/CheckLeanCmd.lean: L2 theorem runExit_zero missing"
  let ixccCliSrc ← IO.FS.readFile "IxCC/IxCC/Cli.lean"
  let cellsGroundedSrc ← IO.FS.readFile "IxCC/IxCC/Exe/Cert/CellsGrounded.lean"
  unless cellsGroundedSrc.contains "claim.roleTable.isSome" ||
      ixccCliSrc.contains "vg.claim.roleTable.isSome" do
    throwError "IxCC Mode 0x03 R16 roleTable=none fail-closed guard missing (expected in CellsGrounded.lean or Cli.lean)"
  logInfo m!"Validated 84-accept-path ledger ({ledgerSummary.total} paths: {ledgerSummary.releaseCount} release [{ledgerSummary.provedReleaseCount} proved, {ledgerSummary.partialProofReleaseCount} partial proofs, {ledgerSummary.pendingReleaseCount} pending tracks, {ledgerSummary.zkInProgressCount} ZK in-progress], {ledgerSummary.devCount} dev, {ledgerSummary.relabelCount} relabel, {ledgerSummary.removeCount} remove; {ledgerTheorems.size} ledger theorems resolved)"

  -- In the theorem table, lower-case final components denote declarations.
  -- Module references are checked separately by CheckDocs.
  let claims ← IO.FS.readFile "docs/claims.md"
  unless claims.contains "(claim-binders.md)" do
    throwError "The claims guide must link the checked binder inventory"
  let some sectionText := (claims.splitOn "## 2. Machine-Checked Theorems")[1]?
    | throwError "Missing claims theorem section"
  let claimsNonTheoremAllowlist : List Name := [
    `Ix.Cert.compileReport,
    `Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict
  ]
  let mut documented : NameSet := {}
  for line in sectionText.splitOn "\n" do
    if line.startsWith "### " then break
    for (item, pos) in (line.splitOn "`").zipIdx do
      unless pos % 2 == 1 && item.contains '.' && item.toList.all
          (fun c => c.isAlphanum || c == '_' || c == '.') do continue
      unless ["Ix.", "IxVM.", "IxCC.", "IxCCAiur.", "Cryptix.CertiFRI.", "Cryptix.CertiWHIR.", "CryptixProofs.", "Refine.", "RefineG.",
          "Oracle.FixedExecDischarge.", "Oracle.RelativizedAggr."].any
          (item.startsWith ·) do continue
      let short := (item.splitOn ".").getLast!
      if short.toList.head?.any Char.isLower then
        let n := item.toName
        match env.find? n with
        | some (.thmInfo _) => documented := documented.insert n
        | some (.defnInfo _) =>
          unless claimsNonTheoremAllowlist.contains n do
            throwError "docs/claims.md cites non-theorem definition {item} (not in claimsNonTheoremAllowlist)"
          documented := documented.insert n
        | some _ =>
          throwError "docs/claims.md cites non-theorem/non-def declaration {item}"
        | none =>
          throwError "docs/claims.md cites missing declaration {item}"
  -- Match each release citation by name. A count would miss a deleted or
  -- substituted route, and a missing parser prefix would silently drop all rows.
  for required in [
    `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_128,
    `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_b8_128,
    `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_128,
    `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_b4_128,
    `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_128,
    `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_b4_128,
    `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m24_transparent_128,
    `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_transparent_128,
    `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_zk_128,
    `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m24_transparent_128,
    `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_transparent_128,
    `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_zk_128,
    `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_hop4_cdhz25,
    `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_hop4_v7J,
    `Ix.Cert.Aggr.V7Child.leafWrap,
    `Ix.Cert.Aggr.V7Child.recursiveWrap,
    `IxCCAiur.IxVM.V7VerifiedWrap.unpack,
    `IxCCAiur.IxVM.V7VerifiedWrap.compiled_leaf_wrap,
    `Ix.Cert.Aggr.V7Child.ObservedEntry.wrap,
    `Ix.Cert.Aggr.V7Child.WrapTrace.leafObservation,
    `Ix.Cert.Aggr.V7Child.WrapTrace.binding,
    `Ix.Cert.Aggr.V7Child.terminalBinding,
    `IxCCAiur.IxVM.V7VerifiedChain.compiled_wrap_chain,
    `Ix.Cert.Aggr.V7Child.decoderWords_sound,
    `Ix.Cert.Aggr.V7Child.boundSlot,
    `Ix.Cert.Aggr.V7Child.quadSlots,
    `Ix.Cert.Aggr.V7Child.verifiedQuad,
    `Ix.Cert.Aggr.V7Child.pairDispatch,
    `Ix.Cert.Aggr.V7Child.pairSlotRows,
    `Ix.Cert.Aggr.V7Child.pairSlots,
    `Ix.Cert.Aggr.V7Child.pairInputs,
    `Ix.Cert.Aggr.V7Child.pairChildrenBinding,
    `Ix.Cert.Aggr.V7Child.verifiedPair,
    `Ix.Cert.Aggr.V7Child.wrapDispatch,
    `Ix.Cert.Aggr.V7Child.quadDispatch,
    `Ix.Cert.Aggr.V7Child.quadSlotRows,
    `Ix.Cert.Aggr.V7Child.quadChildrenBinding,
    `Ix.Cert.Aggr.V7Child.verifiedQuadChildren,
    `Ix.Cert.Aggr.V7Child.ReceiptTree.boundAt,
    `Ix.Cert.Aggr.V7Child.ReceiptTree.wire_at,
    `IxCCAiur.IxVM.V7VerifiedLeaf.wire_unique,
    `IxCCAiur.IxVM.V7VerifiedLeaf.accepted_row,
    `IxCCAiur.IxVM.V7VerifiedLeaf.compiled,
    `IxCCAiur.IxVM.V7LeafMemo.matchesRoot_iff,
    `IxCCAiur.IxVM.V7LeafMemo.replayed_iff,
    `IxCCAiur.IxVM.V7LeafMemo.Replayed.applied,
    `IxCCAiur.IxVM.V7VectorRun.run_of_checkMemo,
    `IxCCAiur.IxVM.V7VectorRun.run_of_lowered,
    `Refine.EndToEnd.CompiledIxVMV7Tree.at_leaf,
    `Refine.EndToEnd.CompiledIxVMV7Tree.compiled_at_leaf,
    `Refine.EndToEnd.CompiledIxVMV7Tree.compiled_tree,
    `Ix.Cert.Aggr.V7DirectReceipt.accepted,
    `Ix.Cert.Aggr.V7DirectReceipt.canonical,
    `Ix.Cert.Aggr.V7DirectReceipt.qrom_bound,
    `Refine.EndToEnd.V7DirectCompiled.of_opening,
    `Refine.EndToEnd.V7DirectCompiled.compiled_direct,
    `Ix.Cert.Aggr.V7Child.ReceiptTree.evidence_iff,
    `Ix.Cert.Aggr.V7Child.ReceiptTree.fromExtraction,
    `Refine.EndToEnd.V7ExtractedTree.covered_accepted,
    `Refine.EndToEnd.V7ExtractedTree.of_receipts,
    `Refine.EndToEnd.V7ExtractedTree.compiled_aggregate,
    `Ix.Cert.Whir.V7ClaimLink.full_wire_binding,
    `Ix.Cert.Whir.V7ClaimLink.wire_eq_or_mismatch,
    `Ix.Cert.Whir.V7ClaimLink.direct_batch,
    `Ix.Cert.Whir.V7ClaimLink.fixed_batch,
    `Ix.Cert.Whir.V7ClaimLink.accepted_hop3_pin,
    `Ix.Cert.Whir.V7ClaimLink.hop3_qrom_wire,
    `Ix.Cert.Aggr.V7DirectKey.installed,
    `Ix.Cert.Aggr.V7DirectKey.dispatch,
    `Ix.Cert.Aggr.V7DirectKey.capacity,
    `Ix.Cert.Aggr.V7DirectKey.canonical_sizes,
    `Ix.Cert.Aggr.V7DirectKey.first_message,
    `Ix.Cert.Aggr.V7DirectKey.shard_message,
    `Ix.Cert.Aggr.V7DirectKey.covered,
    `Refine.EndToEnd.V7CheckedDirect.key_bounds,
    `Refine.EndToEnd.V7CheckedDirect.checked_direct,
    `Ix.Cert.Aggr.V7Child.ReceiptTree.valid_of_reached,
    `Ix.Cert.Aggr.V7Child.ReceiptTree.walk_eq_some_iff,
    `Ix.Cert.Aggr.V7Child.ReceiptTree.walk_iff,
    `Ix.Cert.Aggr.V7Child.ReceiptTree.walk_eq_none_iff,
    `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.read_iff,
    `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.local_link,
    `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.reconstructed,
    `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.of_walk,
    `Refine.EndToEnd.V7CheckedCoverage.missing_occurrence,
    `Refine.EndToEnd.V7CheckedCoverage.checked_aggregate,
    `Ix.Cert.Whir.V7BatchFraming.checked_batch,
    `Ix.Cert.Whir.V7BatchFraming.reject_wrong_count,
    `Ix.Cert.Whir.V7BatchFraming.decoded_mismatch,
    `Ix.Cert.Whir.V7BatchFraming.checked_mismatch,
    `Ix.Cert.Whir.V7BatchFraming.direct_receipt,
    `Ix.Cert.Whir.V7BatchFraming.fixed_receipt,
    `Ix.Cert.Whir.FixedHopV7FullSound.root_checks,
    `Ix.Cert.Whir.FixedHopV7FullSound.root_wire,
    `Ix.Cert.Whir.FixedHopV7FullSound.pack_digest64,
    `Ix.Cert.Whir.FixedHopV7Claims.eq_word,
    `Ix.Cert.Whir.FixedHopV7Claims.same_limbs,
    `Ix.Cert.Whir.FixedHopV7Claims.same_claims,
    `Ix.Cert.Whir.FixedHopV7Claims.root_transfer,
    `Ix.Cert.Whir.FixedHopV7Claims.source_checked,
    `Ix.Cert.Whir.FixedHopV7Claims.root_aggregate,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkAt_iff,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.blocks,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.calls,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checked,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_seed,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_init,
    `Ix.Cert.Whir.V7Rom.checked,
    `Ix.Cert.Whir.V7Rom.start,
    `Ix.Cert.Whir.V7Rom.accepted_start,
    `Ix.Cert.Whir.V7Rom.observe,
    `Ix.Cert.Whir.V7Rom.accepted_first,
    `Ix.Cert.Whir.V7FirstDraw.first_circuit,
    `Ix.Cert.Whir.V7FirstDraw.decoder,
    `Ix.Cert.Whir.V7FirstDraw.draw,
    `Ix.Cert.Whir.V7FirstDraw.reached,
    `Ix.Cert.Whir.V7FirstDraw.accepted_first_circuit,
    `Ix.Cert.Whir.V7FirstDraw.accepted_draw,
    `Ix.Cert.Whir.V7Circuit.checks_entry,
    `Ix.Cert.Whir.V7Circuit.scanned,
    `Ix.Cert.Whir.V7Circuit.first_layout,
    `Ix.Cert.Whir.V7Circuit.decoder,
    `Ix.Cert.Whir.V7Circuit.accepted_scan,
    `Ix.Cert.Whir.V7Circuit.accepted_draw,
    `Ix.Cert.Whir.V7System.checks_entry,
    `Ix.Cert.Whir.V7System.decoder,
    `Ix.Cert.Whir.V7System.observed,
    `Ix.Cert.Whir.V7System.accepted_draw,
    `Ix.Cert.Whir.V7Pinned.reached,
    `Ix.Cert.Whir.V7Pinned.accepted_pinned,
    `Ix.Cert.Whir.SingleDigest.Direct.verify_concrete,
    `Ix.Cert.Whir.SingleDigest.Direct.installed,
    `Ix.Cert.Whir.SingleDigest.Direct.key_concrete,
    `Ix.Cert.Whir.SingleDigest.Direct.zkKey_concrete,
    `Ix.Cert.Whir.SingleDigest.Direct.authKey_concrete,
    `Ix.Cert.Whir.SingleDigest.Direct.accepted,
    `Ix.Cert.Whir.SingleDigest.Direct.accepted_vm,
    `Ix.Cert.Whir.SingleDigest.Direct.accepted_aggregate,
    `Ix.Cert.Whir.SingleDigest.Direct.accepted_floor,
    `Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch,
    `Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.shard_start,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ShardStart.observe_shard,
    `Ix.Cert.V7.ProfileAgreement.floor,
    `Ix.Cert.V7.ProfileAgreement.presets,
    `Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent,
    `Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding,
    `Ix.Cert.Whir.SingleDigest.Footprint.pruned_footprint,
    `Ix.Cert.Whir.SingleDigest.Footprint.hiding_footprint,
    `Ix.Cert.Whir.SingleDigest.Footprint.run_opening,
    `Ix.Cert.Whir.SingleDigest.Footprint.opening_footprint,
    `Ix.Cert.Whir.SingleDigest.Footprint.transparent_header,
    `Ix.Cert.Whir.SingleDigest.Footprint.hiding_header,
    `Ix.Cert.Whir.SingleDigest.Footprint.authenticated_key,
    `Ix.Cert.Whir.SingleDigest.Footprint.transparent_join,
    `Ix.Cert.Whir.SingleDigest.Footprint.hiding_join,
    `Ix.Cert.Whir.SingleDigest.Footprint.zero_difficulty,
    `Ix.Cert.Whir.SingleDigest.Footprint.positive_difficulty_buffered,
    `Ix.Cert.Whir.SingleDigest.Footprint.transcript_zero,
    `Ix.Cert.Whir.SingleDigest.Footprint.Tail.transcript_tail_exact,
    `Ix.Cert.Whir.SingleDigest.Footprint.Tail.v7_tail_controls,
    `Ix.Cert.Whir.SingleDigest.Footprint.covers_check,
    `Ix.Cert.Whir.SingleDigest.Footprint.covers_checkZk,
    `Ix.Cert.Whir.SingleDigest.Footprint.bound_check,
    `Ix.Cert.Whir.SingleDigest.Footprint.bound_checkZk,
    `Ix.Cert.Whir.SingleDigest.Footprint.transparent_execution,
    `Ix.Cert.Whir.SingleDigest.Footprint.hiding_execution,
    `Ix.Cert.Whir.SingleDigest.Footprint.bounded_execution,
    `Ix.Cert.Whir.SingleDigest.Footprint.installed_execution,
    `Ix.Cert.Whir.SingleDigest.Footprint.Limits.accepted_cost,
    `Ix.Cert.Whir.SingleDigest.Footprint.Limits.presets,
    `Ix.Cert.Whir.SingleDigest.Footprint.Limits.uniform_execution,
    `Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform,
    `Ix.Cert.Whir.SingleDigest.Footprint.Host.vm_footprint,
    `Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregate_footprint,
    `Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregate_addresses,
    `Ix.Cert.Whir.SingleDigest.Footprint.Host.no_legacy_vm,
    `Ix.Cert.Whir.SingleDigest.Footprint.Host.vm_wire_digest,
    `Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregate_wire_digests,
    `Ix.Cert.Whir.SingleDigest.Footprint.vm_execution,
    `Ix.Cert.Whir.SingleDigest.Footprint.aggregate_execution,
    `Ix.Cert.Whir.SingleDigest.Footprint.installed_vm,
    `Ix.Cert.Whir.SingleDigest.Footprint.installed_aggregate,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.active_map,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.stage_two,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.alpha,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.zeta_payload,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.Zeta.agrees,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.point_checks,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.accepted,
    `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.schedules,
    `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.call_limit,
    `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.verify_footprint,
    `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.installed_footprint,
    `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.route_limits,
    `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.aggregate_recorded,
    `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.installed_aggregate,
    `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_verify,
    `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_verify,
    `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_installed,
    `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.verify_calls,
    `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_aggregate,
    `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_aggregate,
    `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_aggregate_installed,
    `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.aggregate_calls,
    `Ix.Cert.Whir.SingleDigest.Footprint.Online.job_iff,
    `Ix.Cert.Whir.SingleDigest.Footprint.Online.uniform,
    `Ix.Cert.Whir.SingleDigest.Footprint.Online.installed,
    `Ix.Cert.Whir.SingleDigest.Footprint.Online.recorded,
    `Ix.Cert.Whir.SingleDigest.Footprint.Online.success_log,
    `Ix.Cert.Whir.SingleDigest.Footprint.Online.bound_vm,
    `Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_vm,
    `Ix.Cert.Whir.SingleDigest.Footprint.Online.bound_aggregate,
    `Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_aggregate,
    `Ix.Cert.Whir.SingleDigest.Footprint.Online.aggregate_trace,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.BatchCom.first_batch,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.batch_commits,
    `Ix.Cert.Whir.SingleDigest.Footprint.Domain.inputs_finite,
    `Ix.Cert.Whir.SingleDigest.Footprint.Domain.inputs_bound,
    `Ix.Cert.Whir.SingleDigest.Footprint.Domain.onSite_lift,
    `Ix.Cert.Whir.SingleDigest.Footprint.Domain.onSite_bound,
    `Ix.Cert.Whir.SingleDigest.Footprint.Domain.onSite_calls,
    `Ix.Cert.Whir.SingleDigest.Footprint.Domain.site_card,
    `Ix.Cert.Whir.SingleDigest.Footprint.Domain.extend_table,
    `Ix.Cert.Whir.SingleDigest.Footprint.Domain.adaptive_pair,
    `Ix.Cert.Whir.SingleDigest.Footprint.Domain.check_installed,
    `Ix.Cert.Whir.SingleDigest.Footprint.Domain.check_calls,
    `Ix.Cert.Whir.SingleDigest.Footprint.Routes.job_run,
    `Ix.Cert.Whir.SingleDigest.Footprint.Routes.job_installed,
    `Ix.Cert.Whir.SingleDigest.Footprint.Routes.range_iff,
    `Ix.Cert.Whir.SingleDigest.Footprint.Routes.address_eq,
    `Ix.Cert.Whir.SingleDigest.Footprint.Routes.lift_check,
    `Ix.Cert.Whir.SingleDigest.Footprint.Routes.check_calls,
    `Ix.Cert.Whir.SingleDigest.Footprint.Routes.extend,
    `Ix.Cert.Whir.SingleDigest.Footprint.Routes.cap_upper,
    `Ix.Cert.Whir.SingleDigest.Footprint.Routes.site_card,
    `Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_run,
    `Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed,
    `Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound,
    `Ix.Cert.Whir.SingleDigest.Footprint.Routes.choose_run,
    `Ix.Cert.Whir.SingleDigest.Footprint.Routes.choose_bound,
    `Ix.Cert.Whir.SingleDigest.Footprint.Recording.perm_zero,
    `Ix.Cert.Whir.SingleDigest.Footprint.Recording.program_run,
    `Ix.Cert.Whir.SingleDigest.Footprint.Recording.program_installed,
    `Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_on_table,
    `Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed,
    `Ix.Cert.Whir.SingleDigest.Footprint.Recording.has_extension,
    `Ix.Cert.Whir.SingleDigest.Footprint.Recording.program_bound,
    `Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay,
    `Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound,
    `IxCC.AiurBackend.StreamBindings.V7.catalogue,
    `IxCC.AiurBackend.StreamBindings.Pack16.implements,
    `Refine.EndToEnd.ShippedLinkGateSound.pack16_stream_of_okV7Metadata,
    `Refine.EndToEnd.ShippedLinkGateSound.pack16_stream_of_shippedV7LinkGate,
    `Ix.Cert.Whir.SingleDigest.rounds,
    `Ix.Cert.Whir.SingleDigest.accepted_transcript,
    `Ix.Cert.Whir.SingleDigest.installed_transcript,
    `Ix.Cert.Whir.SingleDigest.aggregate_transcript,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimAcc.exec_accumulate,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.claim_payload,
    `Refine.EndToEnd.ShippedLinkGateSound.pack16_of_okV7Metadata,
    `Refine.EndToEnd.ShippedLinkGateSound.pack16_of_shippedV7LinkGate,
    `Ix.Cert.Whir.V7Rom.observe_decoded,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_system_with_one,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.message_payload_preserved,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.MessageAcc.exec_accumulate,
    `Ix.Cert.Whir.SingleDigest.query_eq_iff,
    `Ix.Cert.Whir.SingleDigest.pair_concrete,
    `Ix.Cert.Whir.SingleDigest.whir_concrete,
    `Ix.Cert.Whir.SingleDigest.claim_concrete,
    `Ix.Cert.Whir.SingleDigest.verify_concrete,
    `Ix.Cert.Whir.SingleDigest.accepted,
    `Ix.Cert.Whir.SingleDigest.leafInput_eq_iff,
    `Ix.Cert.Whir.SingleDigest.nodeInput_eq_iff,
    `Ix.Cert.Whir.SingleDigest.leafInput_ne_nodeInput,
    `Ix.Cert.Whir.SingleDigest.leafInput_ne_query,
    `Ix.Cert.Whir.SingleDigest.nodeInput_ne_query,
    `Ix.Cert.Whir.SingleDigest.b2m16_concrete,
    `Ix.Cert.Whir.SingleDigest.address_concrete,
    `Ix.Cert.Whir.SingleDigest.narrow_concrete,
    `Ix.Cert.Whir.SingleDigest.fixed_concrete,
    `Ix.Cert.Whir.SingleDigest.accepted_fixed,
    `Ix.Cert.Whir.SingleDigest.vmWire_concrete,
    `Ix.Cert.Whir.SingleDigest.vmWire_claim,
    `Ix.Cert.Whir.SingleDigest.allowed_concrete,
    `Ix.Cert.Whir.SingleDigest.aggregateWire_concrete,
    `Ix.Cert.Whir.SingleDigest.aggregateWire_claim,
    `Ix.Cert.Whir.SingleDigest.aggregate_concrete,
    `Ix.Cert.Whir.SingleDigest.accepted_aggregate,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_pinned,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_pinned,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.pending_pinned,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.exec_slice,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.LookupMessage.draws,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.exec_draws_limbs,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.LookupLimbs.Slots.publics,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.lookup_payload,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.node_span,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_nodes_checked,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.finish_circuit,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.circuit_step,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Result.resident,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Prefix.advance,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Prefix.circuit,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.commitment,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_system,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_nodes,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_nodes,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_zeros_with_user,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_lookups,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_tables,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_widths,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.Tables.First.checked,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_scanned,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_circuit,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.circuit_header,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_base_bounded,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.first_ext_cases,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.sample_block,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.sample_first,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.BatchWord.sampled,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_vk_auth_with_tables,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_shape_with_tables,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_claim_rows,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_batch_tail,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_first,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_first_flush,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.buffer,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_base_attempt,
    `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_readState,
    `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkShift_sound,
    `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_spec,
    `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.bridged_spec,
    `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_qrom,
    `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_zk_qrom,
    `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.bridged_qrom,
    `Ix.Cert.Aggr.V7Child.dischargeDispatch,
    `Ix.Cert.Aggr.V7Child.dischargeInputs,
    `Ix.Cert.Aggr.V7Child.DischargeChecks.preimage.stream,
    `Ix.Cert.Aggr.V7Child.DischargeChecks.parsedBinding.fields,
    `Ix.Cert.Aggr.V7Child.DischargeChecks.parsedEnv.fields,
    `Ix.Cert.Aggr.V7Child.DischargeChecks.context.fields,
    `Ix.Cert.Aggr.V7Child.BindingDischarge.well_formed,
    `Ix.Cert.Aggr.V7Child.BindingDischarge.canonical,
    `Ix.Cert.Aggr.V7Child.BindingDischarge.verified,
    `Ix.Cert.Aggr.V7Child.BindingDischarge.observed,
    `Refine.EndToEnd.V7BindingDischarge.compiled,
    `Refine.EndToEnd.V7BindingDischarge.single_digest,
    `Refine.EndToEnd.V7BindingDischarge.single_two_run,
    `Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.production_contexts,
    `Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.disagreement_of_rejection,
    `Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.bridged_qrom,
    `Ix.Cert.Aggr.V7Child.catalogDispatch,
    `Ix.Cert.Aggr.V7Child.catalogInputs,
    `Ix.Cert.Aggr.V7Child.verifiedCatalogInputs,
    `Ix.Cert.Aggr.V7Child.CatalogChecks.preimage.stream,
    `Ix.Cert.Aggr.V7Child.CatalogChecks.parsedEnv.fields,
    `Ix.Cert.Aggr.V7Child.CatalogChecks.parsedCatalog.fields,
    `Ix.Cert.Aggr.V7Child.CatalogChecks.tree.fields,
    `Ix.Cert.Aggr.V7Child.CatalogChecks.classOf.fields,
    `Ix.Cert.Aggr.V7Child.CatalogChecks.sameBase.fields,
    `Ix.Cert.Aggr.V7Child.CatalogChecks.part.fields,
    `Ix.Cert.Aggr.V7Child.CatalogReceipt.selected,
    `Ix.Cert.Aggr.V7Child.CatalogReceipt.child_wires,
    `Ix.Cert.Aggr.V7Child.CatalogDerivation.catalog,
    `Ix.Cert.Aggr.V7Child.CatalogDerivation.cross,
    `Ix.Cert.Aggr.V7Child.CatalogDerivation.discharge,
    `Ix.Cert.Aggr.V7Child.decoded_header,
    `Ix.Cert.Aggr.V7Child.installed_header,
    `Ix.Cert.Aggr.V7Child.PairChild.accepted_frame,
    `Ix.Cert.Aggr.V7Child.remainingDispatch_of_selected,
    `Ix.Cert.Aggr.V7Child.RangeChecks.output_of_obs,
    `Ix.Cert.Aggr.V7Child.RangeChecks.join,
    `Ix.Cert.Aggr.V7Child.RangeChecks.verified_join,
    `Ix.Cert.Aggr.V7Child.RangeChecks.leaf,
    `Ix.Cert.Aggr.V7Child.RangeChecks.root,
    `Ix.Cert.Aggr.V7Child.RangeChecks.verified_leaf,
    `Ix.Cert.Aggr.V7Child.RangeChecks.verified_root,
    `Ix.Cert.Aggr.V7Child.LinkChecks.dynamic,
    `Ix.Cert.Aggr.V7Child.LinkChecks.evaluation,
    `Ix.Cert.Aggr.V7Child.LinkChecks.verified_dynamic,
    `Ix.Cert.Aggr.V7Child.LinkChecks.verified_evaluation,
    `Ix.Cert.Aggr.V7Child.linkOne_eq,
    `Ix.Cert.Aggr.V7Child.remainingDispatch,
    `Refine.Aggr.FixedLoader.authenticated_read,
    `Refine.Aggr.children_accepted,
    `Refine.Aggr.children_weakAccepted,
    `Refine.Aggr.allowedBlob_keys,
    `Refine.Aggr.PinnedChild64.hostKeys,
    `RefineG.Combine.ix_aggr_children_acceptedG_closed,
    `RefineG.Combine.ix_aggr_children_weakAcceptedG_closed,
    `RefineG.FixedDispatch.fixed_entry_observedGF,
    `RefineG.FixedShard.fixed_parent_observedGF_closed,
    `Oracle.FixedExecDischarge.fixedChildSlots_of_parent_observedG,
    `Oracle.FixedExecDischarge.fixedChildExec_of_parent_observedG,
    `Oracle.RelativizedAggr.ordered_slot_count,
    `Oracle.RelativizedAggr.FixedParentObservedG.covered,
    `Oracle.RelativizedAggr.oracleGatedFixedGood_of_fixedParentObservedG,
    `Refine.Aggregation.read_address64_calls,
    `Refine.Aggregation.parse_check_env64_refines,
    `Refine.Aggregation.load_preimage_addr64_refines,
    `Refine.Aggregation.aggrAddressOrder64_eq_one,
    `Refine.Aggregation.address_order64_refines,
    `Refine.Aggregation.canonical_root64_refines,
    `Refine.Aggregation.load_canonical_tree64_refines,
    `Refine.Aggregation.assert_axioms_merge64_refines,
    `Refine.Aggregation.StructuralMerge64.membership,
    `Ix.Cert.Whir.BoundVerifier.accepted_v2_dispatch,
    `Ix.Cert.IxVMBridge.WhirDispatch.accepted_root,
    `Ix.Cert.IxVMBridge.WhirDispatch.accepted_narrow_root,
    `Ix.Cert.IxVMBridge.WhirDispatch.narrow_digest_eq,
    `Ix.Cert.IxVMBridge.V7Envelope.accepted_parts,
    `Ix.Cert.IxVMBridge.V7Envelope.leaf_binding,
    `Ix.Cert.IxVMBridge.V7Envelope.root_binding,
    `Ix.Cert.IxVMBridge.V7Envelope.leaf_not_root,
    `Ix.Cert.IxVMBridge.V7Envelope.leaf_root_agree] do
    unless documented.contains required do
      throwError "Missing required claim-table theorem {required}"
  for requiredDoc in [`Ix.Cert.ReaderStreamsTrace.compileCorrect,
      `Ix.Cert.compileWritten_sound_live,
      `Ix.HostAdmission.VerifyHostSound.replayPure_zero_sound,
      `Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional_uncond,
      `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_transparent_sound,
      `Ix.Cert.Aggr.acceptedAggrTreeV7_sound,
      `Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone,
      `Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone,
      `Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone,
      `Ix.Cert.MultiStark.OuterZkCompiled.v7ZkRomHvzkGuarantee_holds,
      `Ix.Cert.Frontend.verifyStandaloneElabV1_sound,
      `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_transparent_128,
      `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128,
      `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23] do
    unless documented.contains requiredDoc do
      throwError "Missing headline theorem {requiredDoc} from the claims table"
  unless (env.find? `Ix.Cert.IxVMBridge.ixvm_two_run_soundness_displayed).any (· matches .thmInfo _) do
    throwError "Missing headline theorem Ix.Cert.IxVMBridge.ixvm_two_run_soundness_displayed"
  logInfo m!"Resolved {documented.toList.length} documented declarations in the theorem table"
  let mut cited := documented
  for n in checked do cited := cited.insert n
  for n in Refine.EndToEnd.CompiledIxVMClosureManifest.roots do cited := cited.insert n
  let data ← liftTermElabM <| inventory cited false
  if let some path ← IO.getEnv "IX_CLAIM_BINDERS_WRITE" then
    IO.FS.writeFile path data
  else
    unless (← IO.FS.readFile "docs/claim-binders.md") == data do
      throwError "Stale claim inventory. Review changes after regenerating with IX_CLAIM_BINDERS_WRITE=docs/claim-binders.md lake -d IxCCAiur env lean Scripts/CheckClaimTheorems.lean"
  if let some path ← IO.getEnv "IX_CLAIM_BINDERS_FULL" then
    IO.FS.writeFile path (← liftTermElabM <| inventory cited true)
