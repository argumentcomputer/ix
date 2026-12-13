module
public import Cli
public import Ix.Cli.Compression
public import Ix.Cli.FormalAiur
public import Ix.Cli.FormalAggregate
public import Ix.Cli.CatalogAggregate
public import Ix.Cli.ClaimPolicy

/-! # `ix verify`: Proof Verification CLI (`Ix.Cli.VerifyCmd`)

Reads persisted `Ixon.Proof` wrappers (or raw proof files) from the content-addressed store
or disk, enforces `ClaimPolicy` admission, reconstructs public claims, and verifies proofs
against the pinned IxVM, aggregation, or Endpoint 1 shrinker verifying keys (exit `0` on
success, `1` on failure):

- **Inner Protocol `v6` batches (`IXAIUR2` / `IXAGGR2`, default compiled `IxVM-C` or `--ixvm-a`):**
  by default requires agreement across `Ix.Cert.MultiStark.Pinned.ixVerifyAccepts`, the Rust
  verifier, and `Ix.Cert.MultiStark.PinnedVerifier.verifyBytesPinnedProduction` (`--rust-verifier`
  selects Rust alone). With `--ixvm-vk` / `--aggr-vk` (and `--ixvm-compiled-pin` /
  `--ixvm-compiled-vk-digest` for compiled IxVM), runs the zero-FFI pure-Lean production path
  (`BatchVerifier.checkProduction`).
- **Endpoint 1 shrunk STARKs (`IXSTARK6\0` v3, `--stark` / `--stark-zk`):** supports both
  1–2-hop wide lowerings and `1..=8`-hop pinned-VK `lean-tiling2-v1` chains (`--outer-vk`,
  `--outer-vk-digest`, `--outer-meta`, `--outer-meta-digest`), cross-checked in Lean mode by
  `OuterCompact.outerAcceptsStrict`, `outerKeyChecks` / `outerKeyChecksPinnedVk`, and
  `outerClaimOkCompat` / `outerClaimOkTiling2Checked`.
- **Dynamic-linking roots (`--dynamic-claim`):** verifies Shape 17 `DynamicLinkStatement`
  (`--allow-dynamic-circuit`), Shape 18 Mode-3a `LinkedClaim` (`--allow-linked-circuit`),
  and `EvalAssumedClaim` roots after fail-closed policy admission and external VK validation.
- **Legacy pairing endpoints (`--allow-legacy` required):** `IXL3BN1`/`IXL3BL1` (`--l3-verifier`)
  and Aiur `CompressGL`/chain (`--aggregate --aiur-gl`/`--aiur-chain`) demonstrations are
  refused without `--allow-legacy` (`AiurCompression.legacyPairingNotice`). Recursive-KZG
  (`IXCMP…`/`IXBN…`) and `IXSTARK6\0` v1/v2 envelopes have no verifier and are refused. -/

public section

namespace Ix.Cli.VerifyCmd

private def readBytesInput (input : String) : IO ByteArray := do
  if let some addr := Address.fromString input then
    let bytes ← Compression.readProofBytesAt addr
    let actual := Address.blake3 bytes
    if actual != addr then
      throw <| IO.userError s!"store object {addr} hashes to {actual}"
    return bytes
  Compression.readProofFile input

private def verifyL3Inputs (p : Cli.Parsed) : IO UInt32 := do
  try
    unless p.hasFlag "l3-verifier" && p.hasFlag "l3-verifier-blake3" do
      throw <| IO.userError "--l3-verifier and --l3-verifier-blake3 must be supplied together"
    for flag in #["aiur-gl", "aiur-gl-blake3", "aiur-chain", "aiur-chain-blake3",
        "aiur-kzg-key", "aiur-kzg-key-blake3",
        "ixc", "shard", "record", "binding-proof", "dynamic-claim"] do
      if p.hasFlag flag then
        throw <| IO.userError s!"--l3-verifier cannot be combined with --{flag}"
    let inputs := p.variableArgsAs! String
    if inputs.isEmpty then
      throw <| IO.userError "expected an L3 proof file or store address"
    let bundlePath := p.flag! "l3-verifier" |>.as! String
    let bundlePin := p.flag! "l3-verifier-blake3" |>.as! String
    let allowDev := p.hasFlag "dev-srs"
    let (expected, tableEnvs) ← FormalAggregate.expectedClaimForVerify p
    for input in inputs do
      let (addr, wrapper) ← Compression.readProofInput input
      unless expected.all (· == wrapper.claim) do
        throw <| IO.userError "L3 proof does not match the requested environment/manifest"
      let statement ← ClaimPolicy.admit p wrapper.claim (envs := pure tableEnvs)
        (route := .compressed (devSrs := allowDev))
      let .checkEnv .. := wrapper.claim
        | throw <| IO.userError s!"L3 proof {addr} must bundle a CheckEnv claim"
      unless FormalAggregate.isL3Proof wrapper.proof do
        throw <| IO.userError s!"proof {addr} is not an Aiur L3 proof envelope (expected IXL3BN1 or IXL3BL1)"
      let claimBytes := Ix.Claim.ser wrapper.claim
      let info ← FormalAggregate.verifyL3Bundle wrapper.proof claimBytes bundlePath bundlePin allowDev
      let [curve, setup] := info.splitOn "\t"
        | throw <| IO.userError s!"unexpected L3 verifier response: {info}"
      match setup with
      | "development" =>
        unless allowDev do
          throw <| IO.userError "development L3 proof accepted without --dev-srs"
        IO.println s!"ok: development L3 {curve} PLONK proof {addr} verifies claim {Address.blake3 claimBytes} under pinned bundle (not production-secure)"
      | "ignition" =>
        IO.println s!"ok: L3 {curve} PLONK proof {addr} verifies claim {Address.blake3 claimBytes} under the Aztec Ignition powers of tau"
      | "filecoin" =>
        IO.println s!"ok: L3 {curve} PLONK proof {addr} verifies claim {Address.blake3 claimBytes} under the Filecoin powers of tau"
      | other =>
        throw <| IO.userError s!"unsupported L3 verification setup: {other}"
      IO.println BatchVerifier.rustOnlyNotice
      IO.println AiurCompression.legacyPairingNotice
      IO.println statement
    return 0
  catch error =>
    IO.eprintln s!"verify: {error}"
    return 1

/-- Policy-check and verify dynamic-linking claims (`DynamicLinkStatement` `0xE8 0x0D`,
Mode-3a `LinkedClaim` validators `12`/`13`, or `EvalAssumedClaim` validators `10`/`11`)
paired with `IXAGGR2` aggregate proof(s) or Endpoint 1 `IXSTARK6\0` v3 shrunk STARK
envelope(s), under either default compiled `IxVM-C` (with full compiled-IxVM pin and
row-cap / static-hfuel checks via `FormalAggregate.verifyContext`, refusing unpinned
compiled keys unless `--dev-keys`) or `--ixvm-a`. Enforces `ClaimPolicy.admitDynamicBytes`
(`refusalDynamicBytes` / `refusalLinkedClaim` / `refusalDynamicLinkStatement`) BEFORE
invoking the STARK verifier. -/
def verifyDynamicInputs (p : Cli.Parsed) : IO UInt32 := do
  try
    for flag in #["ixe", "ixes", "shard", "ixc", "record", "structural-above", "distributed",
        "l3-verifier", "l3-verifier-blake3", "binding-proof"] do
      if p.hasFlag flag then
        throw <| IO.userError s!"--dynamic-claim cannot be combined with --{flag}"
    if AiurCompression.selected p then
      throw <| IO.userError "--dynamic-claim cannot be combined with legacy Aiur pairing compression flags"
    let claimInput := p.flag! "dynamic-claim" |>.as! String
    let claimBytes ← readBytesInput claimInput
    let rawEntryInputs := (p.flag? "linked-entry").map (·.as! (Array String)) |>.getD #[]
    let linkedEntries? : Option (Array Ix.DynamicLink.LinkedCircuitEntry) ←
      if rawEntryInputs.isEmpty then
        pure none
      else do
        let mut entries : Array Ix.DynamicLink.LinkedCircuitEntry := #[]
        for entryInput in rawEntryInputs do
          let ebytes ← readBytesInput entryInput
          let entry ← IO.ofExcept (Ix.DynamicLink.deLinkedCircuitEntry ebytes)
          entries := entries.push entry
        pure (some entries)
    let pol ← IO.ofExcept (ClaimPolicy.ofParsedChecked p)
    let rawVkInputs := (p.flag? "dynamic-vk").map (·.as! (Array String)) |>.getD #[]
    let mut validatedVks : Array Address := #[]
    let pureAggr := FormalAiur.productionSelected p .aggregation
    for vkInput in rawVkInputs do
      let vkBytes ← readBytesInput vkInput
      let vkAddr ← ClaimPolicy.validateExternalVkBytesForMode vkBytes pureAggr
      IO.ofExcept (ClaimPolicy.checkExternalVkDynamicArities vkBytes vkAddr pol.allowedDynamicCircuits)
      validatedVks := validatedVks.push vkAddr
    let inputs := p.variableArgsAs! String
    if inputs.isEmpty then
      throw <| IO.userError "expected an IXAGGR2 aggregate proof or IXSTARK6 shrunk STARK proof file or store address for --dynamic-claim"
    -- Enforce dynamic-claim policy before loading proving/verifying keys (fast fail on policy refusal),
    -- then re-render the theorem statement with the exact live `vctx.route` per proof.
    let _ ← ClaimPolicy.admitDynamicBytes p claimBytes linkedEntries?
      (validatedVkDigests := some validatedVks)
    let vctx ← FormalAggregate.verifyContext p
    let uncertifiedNote? : Option String :=
      if vctx.compiledIxvm && vctx.uncertified then
        some "  note: compiled IxVM artifact is uncertified or unpinned (--allow-uncertified-ixvm / --dev-keys); no compiled-IxVM soundness theorem covers this proof"
      else none
    let claimDigest := Address.blake3 claimBytes
    for input in inputs do
      let proofBytes ← readBytesInput input
      let isShrunk := StarkShrinker.isShrunk proofBytes
      let isZk := isShrunk && (StarkShrinker.aiurEnvelopeIsZk proofBytes == some true)
      let statement ← ClaimPolicy.admitDynamicBytes p claimBytes linkedEntries?
        (validatedVkDigests := some validatedVks) (route := vctx.route isShrunk isZk)
      if isShrunk then
        let stmtWithNote := match uncertifiedNote? with
          | some note => s!"{note}\n{statement}"
          | none => statement
        let _ ← FormalAggregate.verifyShrunkRawProofWith p input proofBytes claimBytes
          stmtWithNote (some vctx)
      else
        FormalAiur.checkDevKeysIxvmGuard p
        for flag in #["outer-vk", "outer-vk-digest", "outer-meta", "outer-meta-digest"] do
          if p.hasFlag flag then
            throw <| IO.userError s!"--{flag} applies only to lean-tiling2-v1 IXSTARK6 v3 envelopes"
        let raw ← FormalAggregate.rawProof .aggr proofBytes
        FormalAggregate.verifyAggrRaw vctx s!"aggregate proof {input}" claimBytes raw
        IO.println s!"ok: aggregate proof {input} verifies dynamic claim {claimDigest}"
        if let some note := uncertifiedNote? then
          IO.println note
        IO.println statement
    return 0
  catch error =>
    IO.eprintln s!"verify: {error}"
    return 1

def runVerifyCmd (p : Cli.Parsed) : IO UInt32 := do
  try
    FormalAiur.rejectIxvmACompiledConflict p
  catch err =>
    IO.eprintln s!"verify: {err}"
    return 1
  if let .error err := ClaimPolicy.ofParsedChecked p then
    IO.eprintln s!"verify: {err}"
    return 1
  if p.hasFlag "partition-only" then
    if !(p.variableArgsAs! String).isEmpty || !p.hasFlag "ixe" || !p.hasFlag "ixes" ||
        (["aggregate", "binding-proof", "dynamic-claim", "l3-verifier", "qrom64",
          "require-theorem", "ixc", "rust-verifier"].any p.hasFlag) || AiurCompression.selected p then
      IO.eprintln "verify: --partition-only requires --ixe and --ixes without any proof or verifier mode"
      return 1
  BatchVerifier.select p
  if p.hasFlag BatchVerifier.qrom64Flag && p.hasFlag BatchVerifier.rustFlag then
    IO.eprintln s!"verify: --{BatchVerifier.qrom64Flag} cannot be combined with \
      --{BatchVerifier.rustFlag} (--{BatchVerifier.qrom64Flag} requires Lean verifier \
      64.0-bit QROM log-degree caps)"
    return 1
  if p.hasFlag BatchVerifier.qrom64Flag &&
      (p.hasFlag "l3-verifier" || p.hasFlag "l3-verifier-blake3" || AiurCompression.selected p) then
    IO.eprintln s!"verify: --{BatchVerifier.qrom64Flag} cannot be combined with legacy pairing \
      flags (pairing endpoints have 0-bit post-quantum security)"
    return 1
  if p.hasFlag BatchVerifier.qrom64Flag then
    for flag in #["dev-keys", "allow-uncertified-ixvm", "dev-srs"] do
      if p.hasFlag flag then
        IO.eprintln s!"verify: --{BatchVerifier.qrom64Flag} cannot be combined with --{flag} \
          (--{BatchVerifier.qrom64Flag} requires certified production keys and parameters)"
        return 1
  if p.hasFlag BatchVerifier.rustFlag && (p.hasFlag "ixvm-vk" || p.hasFlag "aggr-vk") then
    IO.eprintln s!"verify: --{BatchVerifier.rustFlag} cannot be combined with --ixvm-vk or \
      --aggr-vk (the pure-Lean production path runs no Rust verifier)"
    return 1
  if FormalAiur.compiledIxvmSelected p then
    for flag in #["l3-verifier", "l3-verifier-blake3", "aiur-gl", "aiur-chain"] do
      if p.hasFlag flag then
        IO.eprintln s!"verify: legacy pairing flag --{flag} cannot be combined with the default \
          compiled IxVM (IxVM-C) backend; pass --ixvm-a (alongside --allow-legacy) \
          for legacy pairing proofs"
        return 1
    if AiurCompression.selected p then
      IO.eprintln "verify: legacy Aiur pairing compression flags cannot be combined with the \
        default compiled IxVM (IxVM-C) backend; pass --ixvm-a (alongside --allow-legacy) \
        for legacy pairing proofs"
      return 1
  if p.hasFlag "dev-keys" then
    let hasOuterFlags :=
      p.hasFlag "outer-vk" || p.hasFlag "outer-vk-digest" ||
      p.hasFlag "outer-meta" || p.hasFlag "outer-meta-digest"
    let mut hasShrunkInput := false
    for input in p.variableArgsAs! String do
      if let .ok (_, wrapper) ← (Compression.readProofInput input).toBaseIO then
        if StarkShrinker.isShrunk wrapper.proof then hasShrunkInput := true
      else if let .ok raw ← (readBytesInput input).toBaseIO then
        if StarkShrinker.isShrunk raw then hasShrunkInput := true
    let isShrunkOrOuter := hasOuterFlags || hasShrunkInput
    if isShrunkOrOuter then
      IO.eprintln StarkShrinker.devKeysWarning
    if (← FormalAiur.devKeysForIxvm p) && FormalAiur.compiledIxvmSelected p then
      IO.eprintln "WARNING: --dev-keys: compiled IxVM (IxVM-C) artifact and verifying key pins \
        are not enforced against tools/formal-aiur.keys; not production-secure"
  if p.hasFlag "dynamic-claim" then
    return ← verifyDynamicInputs p
  if p.hasFlag "l3-verifier" || p.hasFlag "l3-verifier-blake3" then
    unless p.hasFlag "allow-legacy" do
      IO.eprintln "verify: refusing legacy pairing proof (--l3-verifier): pairing endpoints \
        (BN254/BLS12-381) are legacy demonstrations, not supported in production; pass \
        --allow-legacy to verify (see docs/legacy-pairing.md)"
      return 1
    return ← verifyL3Inputs p
  if AiurCompression.selected p then
    unless p.hasFlag "allow-legacy" do
      IO.eprintln "verify: refusing legacy pairing proof (--aiur-gl / --aiur-chain): pairing \
        endpoints (BN254 KZG) are legacy demonstrations, not supported in production; pass \
        --allow-legacy to verify (see docs/legacy-pairing.md)"
      return 1
  if AiurCompression.selected p && !p.hasFlag "aggregate" then
    throw (IO.userError "Aiur compression verification requires --aggregate")
  if AiurCompression.selected p && p.hasFlag "ixc" then
    throw (IO.userError "Aiur compression currently accepts CheckEnv proofs, not --ixc catalog proofs")
  if AiurCompression.selected p then
    let _ ← AiurCompression.options p
  if p.hasFlag "aggregate" then
    if let some ixc := (p.flag? "ixc").map (·.as! String) then
      return ← CatalogAggregate.verifyCatalog p ixc
    return ← FormalAggregate.verify p
  for input in p.variableArgsAs! String do
    if let .ok (addr, wrapper) ← (Compression.readProofInput input).toBaseIO then
      if FormalAggregate.isL3Proof wrapper.proof then
        IO.eprintln s!"verify: L3 compressed proof {addr} is a legacy pairing proof and requires \
          --allow-legacy --l3-verifier <bundle> --l3-verifier-blake3 <pin>"
        return 1
  let vctxRef ← IO.mkRef (none : Option FormalAggregate.VerifyContext)
  let getVerifyCtx : IO FormalAggregate.VerifyContext := do
    match ← vctxRef.get with
    | some c => pure c
    | none =>
      let c ← FormalAggregate.verifyContext p
      vctxRef.set (some c)
      pure c
  let shrunkRoute (wrapper : Ixon.Proof) : IO ClaimPolicy.Route := do
    let vctx ← getVerifyCtx
    let isZk := (StarkShrinker.aiurEnvelopeIsZk wrapper.proof).getD false
    pure (vctx.route true (zk := isZk) (devKeysOuter := p.hasFlag "dev-keys"))
  let verifyShrunk (addr : Address) (wrapper : Ixon.Proof) (stmt : String) : IO UInt32 := do
    let vctx ← getVerifyCtx
    FormalAggregate.verifyShrunkProofWith p addr wrapper stmt (some vctx)
  FormalAiur.verify p verifyShrunk (shrunkRoute? := some shrunkRoute)

end Ix.Cli.VerifyCmd

open Ix.Cli.VerifyCmd in
def verifyCmd : Cli.Cmd := `[Cli|
  verify VIA runVerifyCmd;
  "Verify proof(s) against their bundled claims, or explicitly audit a `.ixes` shard partition with --partition-only, and print each claim's kind, subject, the theorem that covers it (or that none does) and its conditions. By default only unconditional typing claims (check, check-env) under this build's specifications and the default role table (or a table backed by a verified --binding-proof) are accepted; the --allow-* flags accept more. Legacy pairing proofs (--l3-verifier, --aiur-gl, --aiur-chain) require --allow-legacy. A catalog claim needs --aggregate --ixc."

  FLAGS:
    "allow-legacy"; "Explicitly accept verification of legacy pairing-based proofs (--l3-verifier, --aiur-gl, --aiur-chain); pairing endpoints (BN254/BLS12-381) are academic demonstrations, not supported in production (see docs/legacy-pairing.md)."
    "aiur-chain" : String; "Legacy pairing endpoint (BN254 KZG, not supported in production; requires --allow-legacy): trusted GL-to-BN chain manifest; verification needs no proving powers."
    "aiur-chain-blake3" : String; "Independent BLAKE3 pin for the exact --aiur-chain manifest bytes."
    "aiur-gl" : String; "Legacy pairing endpoint (BN254 KZG, not supported in production; requires --allow-legacy): use the Aiur CompressGL KZG stage with this independently trusted compiler artifact."
    "aiur-gl-blake3" : String; "Independent BLAKE3 pin for --aiur-gl."
    "aiur-kzg-key" : String; "Independently trusted CompressGL KZG verifier key."
    "aiur-kzg-key-blake3" : String; "Independent BLAKE3 pin for --aiur-kzg-key."
    "aiur-max-log-height" : Nat; "Fixed public Aiur trace-height bound (default 24)."
    "aiur-quotient-degree" : Nat; "Fixed public Aiur quotient-degree budget (default 2)."
    "aiur-artifact" : String; "Trusted exported IxVM artifact (admitted as compiled IxVM-C by default, or as Aiur-authored IxVM-A with --ixvm-a; otherwise resolve/cache default artifacts)."
    "aiur-artifact-digest" : String; "Refuse an IxVM artifact whose BLAKE3 digest is not this one."
    "ixvm-a"; "Use the isolated independent-TCB Aiur-authored IxVM-A backend instead of the default compiled IxVM-C backend."
    "ixvm-compiled" : String; "Override the default compiled IxVM-C artifact with an explicit IxCCAiur-compiled `.ixa` artifact (`ixcc-aiur --certified-build --preset ixvm`); verifies `<path>.pin.json` (or --ixvm-compiled-pin) fail-closed and checks the `ixvm-c` pin in tools/formal-aiur.keys."
    "ixvm-compiled-pin" : String; "Explicit `ixcc-aiur-pin/1` JSON pin file for default compiled IxVM-C / --ixvm-compiled (default: `<--ixvm-compiled>.pin.json` or embedded tools/ixvm-c.pin.json for the committed `ixvm-c` artifact), or paired with --ixvm-vk (and --aggr-vk with --aggregate) on the pure-Lean zero-FFI compiled path."
    "ixvm-compiled-pin-digest" : String; "Pin the 64-hex BLAKE3 digest of the `.ixa.pin.json` file bytes (or IX_IXVM_COMPILED_PIN_DIGEST); required for non-committed external pin files."
    "ixvm-compiled-digest" : String; "Refuse a compiled IxVM-C artifact whose BLAKE3 digest is not these 64 hex digits (or IX_IXVM_COMPILED_DIGEST)."
    "ixvm-compiled-vk-digest" : String; "Pin the 64-hex BLAKE3 digest of the compiled IxVM Protocol v6 verifying key (or IX_IXVM_COMPILED_VK_DIGEST); checked against the derived VK or required with --ixvm-vk when tools/formal-aiur.keys has no `ixvm-c` pin."
    "ixvm-compiled-entry" : Nat; "Pin the compiled IxVM entry function index (checked against the loaded artifact, pin JSON `entry_index`, and/or `ixvm-c` pin; required alongside --ixvm-compiled-vk-digest on --ixvm-vk when tools/formal-aiur.keys has no `ixvm-c` pin)."
    "allow-uncertified-ixvm"; "With default compiled IxVM-C (or --ixvm-compiled / --ixvm-compiled-pin): explicitly opt in to an uncertified compiled IxVM artifact (`certified_build: false`, `params_entry: false`, `static_hfuel_ok: false`, or `fuel_erase_min < 2^55`). Reports theorem: none."
    "ixvm-vk" : String; "Verify IxVM proofs on the pure-Lean production path with this raw Protocol v6 IxVM verifying key (.vk file or 64-hex store address), which must be the key pinned in tools/formal-aiur.keys: no .ixa is loaded and no Rust verifier runs; the pure-Lean production verifier (PinnedVerifier.verifyBytesPinnedProduction) and the Lean verifier of the default path must both accept, and the key check on the program's fixed traces does not run."
    "aggr-artifact" : String; "Trusted formal aggregation artifact; otherwise compile/cache local sources."
    "aggr-artifact-digest" : String; "Refuse an aggregation artifact whose BLAKE3 digest is not this one."
    "aggr-vk" : String; "Verify aggregation proofs on the pure-Lean production path with this raw Protocol v6 aggregation verifying key (.vk file or 64-hex store address), pinned as --ixvm-vk is; shrunk IXSTARK6 proofs still verify their outer proof with the Rust and CertiFRI compact verifiers."
    "fixed-ixvm-vk"; "With --aggregate: verify against a table-backed fixed kind=0 IxVM verifying-key aggregation circuit (MultiStark.FixedIxvmKey) whose baked IxVM VK digest matches tools/formal-aiur.keys (default for IxVM-C when `aggregation-c` is pinned; or IX_AGGR_FIXED_IXVM_VK=1)."
    "dynamic-aggr"; "With --aggregate: force verification against dynamic kind=0 VK deserialization (`aggregation` key) instead of fixed kind=0 IxVM-C aggregation (`aggregation-c`; or IX_AGGR_FIXED_IXVM_VK=0)."
    "verifier-artifact" : String; "Trusted formal recursive verifier artifact for IXSTARK6 proofs; otherwise compile/cache local sources."
    "verifier-artifact-digest" : String; "Refuse a recursive verifier artifact whose BLAKE3 digest is not this one."
    "outer-vk" : String; "Compact pinned outer verifying key (.vk file or 64-hex store address) for lean-tiling2-v1 (1..8-hop) IXSTARK6 v3 proofs (optional when bundled in tools/ep1-tiling2/)."
    "outer-vk-digest" : String; "Expected 64-hex BLAKE3 digest of --outer-vk bytes (required without --dev-keys when --outer-vk is a file path)."
    "outer-meta" : String; "JSON metadata file (or 64-hex store address) carrying entrypoint, shard_width, request_template, and hop_pins for lean-tiling2-v1 IXSTARK6 v3 verification (optional when bundled in tools/ep1-tiling2/)."
    "outer-meta-digest" : String; "Expected 64-hex BLAKE3 digest of --outer-meta bytes (required without --dev-keys or whenever --outer-vk-digest is set, unless --outer-meta is a 64-hex store address)."
    "dev-srs"; "Allow development compressed proofs; these are not production-secure."
    "rust-verifier"; "Use the Rust verifier alone for IxVM and aggregation batch proofs. By default the Lean verifier of the soundness statements, the Rust verifier and the pure-Lean production verifier must all accept."
    "qrom64"; "Enforce the Lean QRO model key shape, ≤4096 shards, row budget, and active trace and preprocessed-height caps (≤2^23) for direct non-recursive IXAIUR2 batches. Cannot be combined with --rust-verifier, --dev-keys, --allow-uncertified-ixvm, --dev-srs, legacy pairing flags, or recursive IXAGGR2/IXSTARK6 proofs (inner/intermediate hop trace caps are not certified in-circuit yet)."
    "dev-keys"; "For IXSTARK6 v3 shrunk proofs: accept proofs made with `--dev-keys` and check outer keys against IX_STARK_SHRINK_ARTIFACT / IX_COMPRESS_WRAP_ARTIFACT / IX_COMPRESS_WRAP_LAYOUT and IX_WIDE_EXPORT / IX_WIDE_EXPORT_CACHE (or local wide_export) instead of tools/formal-aiur.keys. For compiled IxVM-C: allow an unpinned explicit custom override (--ixvm-compiled, --aiur-artifact, --ixvm-vk, or a non-pinned IX_IXVM_COMPILED_ARTIFACT); bare --dev-keys cannot bypass the committed ixvm-c pin and is unsupported with --ixvm-a. Not production-secure."
    "l3-verifier" : String; "Legacy pairing endpoint (BN254 or BLS12-381 PLONK, not supported in production; requires --allow-legacy): explicitly trusted Aiur L3 verifier bundle JSON (ix-l3-verifier-v1). Requires --l3-verifier-blake3; accepts proof-wrapper files or store addresses."
    "l3-verifier-blake3" : String; "Independent BLAKE3 pin for --l3-verifier; do not obtain it from an untrusted proof."
    "partition-only"; "Check shard coverage and print reconstructed claim digests off circuit. Requires --ixe and --ixes. No proof is verified."
    "ixe"  : String; "Path to a serialized `.ixe` environment (with --ixes)."
    "ixes" : String; "Shard partition manifest for --ixe. Supply proof addresses or request --partition-only."
    "binding-proof" : String; "A proof of the binding claim (`ix prove-binding`) verified with the IxVM typing proofs: with --ixe/--ixes the environment's role table (the shard proofs may assume it, `ix prove --ixes --assume-binding`), otherwise the table the binding claim names. Each typing claim must be a check or check-env claim under that table, or it is refused. The compiled result requires checkLinked, the clock bounds and matching adapter evidence. IxVM.Refinement.Endpoint.circuitComposed (--ixvm-a) covers paired circuit runs for a claim with no user axioms, no typing assumptions and no literal class; no theorem states shard claims with assumption trees or the composition of a partition."
    "shard" : Nat;   "0-based shard index K (with --ixe + --ixes). With --partition-only: print shard K's reconstructed CheckEnv claim digest. With proof(s): bind each to shard K and verify."
    "aggregate";      "Interpret proofs as single-entrypoint aggregate roots. With --ixe, audit every environment constant and bind the canonical claim; add --ixes for the exact manifest-relative hybrid root."
    "ixc" : String;   "For --aggregate: a .ixc catalog directory. Recompute the catalog's root claim from its manifest and pieces (`ix aggregate --ixc`'s plan), check that each proof states it, verify it, and print every member's statement: label, toolchain, binding, literal class, specification digest and subjects."
    "structural-above" : Nat; "For --aggregate + --ixes, reproduce structural joins above N subject leaves (default 0; must match proving)."
    "record";         "With --ixe + --ixes and proof(s): after a proof binds to its shard and verifies, record it in the shard-proof index (`~/.ix/cache/formal-shard-proofs/<claim-digest>` → address) so `ix prove --skip-proven` and `ix shard refine` reuse it."
    "binding-env" : String; "An `.ixe` whose role binding is the claim's table, with the records it binds and its evidence theorems: runs kernel diagnostic table admission over them (cache off by default; opt in via IX_TABLE_ADMISSION_CACHE=1; does not waive --allow-custom-binding). --ixe serves when its binding is the claim's; a catalog's pieces serve their members."
    "dynamic-claim" : String; "Path or 64-hex store address of raw dynamic claim bytes (DynamicLinkStatement 0xE8 0x0D, LinkedClaim validator 12/13, or EvalAssumedClaim validator 10/11) to admit via ClaimPolicy and verify against IXAGGR2 aggregate proof(s) or IXSTARK6 shrunk STARK envelope(s) (supports default compiled IxVM-C and --ixvm-a)."
    "linked-entry" : Array String; "Path or 64-hex store address of a canonical LinkedCircuitEntry (0xE8 0x0F) preimage required to audit a validator 12/13 LinkedClaim passed via --dynamic-claim."
    "dynamic-vk" : Array String; "Path or 64-hex store address of the raw Protocol v6 Multi-STARK verifying key (.vk) backing an --allow-dynamic-circuit or --allow-linked-circuit entry; structurally and security-floor validated on the host before admission."
    "allow-custom-binding"; "Accept a claim relative to a role binding other than the default role table (when no verified --binding-proof discharges it), or to a literal class (which no theorem covers)."
    "allow-custom-literal-support"; "With --binding-proof on a custom role table: accept custom literal-support role bindings (checked by type only, while keeping True and True.intro pinned, matching ixck check --allow-custom-literal-support)."
    "require-theorem"; "Refuse any proof whose verification route reports `theorem: none` (e.g. --rust-verifier, --dev-keys, --allow-uncertified-ixvm, --allow-custom-binding without --binding-proof, or non-typing claims)."
    "allow-eval-claim"; "Accept an eval claim (an output is its input's normal form), which no theorem states."
    "allow-axioms"; "Accept a claim that depends on axioms beyond the standard three."
    "allow-assumed-binding"; "Accept a claim that assumes its role binding meets the specifications, with no binding proof."
    "allow-assumptions"; "Accept a claim conditional on typing assumptions (assumed leaves) that no verified proof discharges."
    "allow-reveal-claim"; "Accept a reveal claim (fields of a committed constant), which states no typing."
    "allow-contains-claim"; "Accept a contains claim (a leaf of a merkle tree), which states no typing."
    "allow-binding-claim"; "Accept a binding claim (a role table meets this build's specifications) verified on its own; --binding-proof needs no flag."
    "allow-dynamic-circuit" : Array String; "Allowlist a Tier-1 standalone DynamicLinkStatement circuit (<vk-hex>:<entry-idx>:<nin>:<nout>; VK-wide wildcards and unpinned I/O arities are forbidden); does NOT authorize validator 12/13 LinkedClaim proofs."
    "allow-linked-circuit" : Array String; "Allowlist a Mode-3a equality-bridge circuit (<vk-hex>:<entry-idx>:<target-hex>:<cert-hex>:<eval-type-hex> or with :ixonAddrPair: codec) for validator 12/13 LinkedClaim proofs; refused by default."

  ARGS:
    ...proofs : String; "32-byte hex addresses of persisted Ixon.Proof wrappers. With --l3-verifier, proof-wrapper file paths are also accepted. Omit only with --partition-only --ixe --ixes."
]

end
