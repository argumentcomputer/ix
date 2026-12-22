/-
  Which verifier decides acceptance of an Aiur batch proof (an IxVM claim
  proof or an aggregation proof) in `ix verify`.

  The soundness statements of `Ix.Cert.MultiStark.PinnedSoundness` are about
  the Lean verifier `Ix.Cert.MultiStark.verifyBatchBytes` on the key, claims
  and proof bytes, under runnable hypotheses on the key. Every command defaults
  to `Mode.lean` (`Ix.Cert.MultiStark.Pinned.ixVerifyAccepts`): the Lean
  verifier decides, the Rust verifier of the prover library runs as a
  cross-check, and so does the pure-Lean production verifier
  (`Ix.Cli.PureStarkVerifier`, passed as `production`); a proof is accepted
  only when all accept, and a disagreement is reported as one. Under
  `ix dev verify --rust-verifier`, `Mode.rust` lets the Rust verifier alone
  decide and prints that no Lean theorem covers the acceptance (`rustOnlyNotice`).
  There is no disk key-check cache: every key check runs in-process (memoized
  only within the current process for identical `(claimLength, key, source)`
  triples).

  A second, opt-in path (`checkProduction`): `ix verify --ixvm-vk <key>` /
  `--aggr-vk <key>` loads no program and calls no Rust code; the pure-Lean
  production verifier (`Ix.Cli.PureStarkVerifier`) and the Lean verifier
  above must both accept, and the key check on the program's fixed traces
  does not run (`productionNotice`).

  For shrunk outer (`IXSTARK6\0` v3) proofs, `checkOuter` validates the outer
  claim (`outerClaimOkWideWithEntry` for 1-hop wide / `CompressWrap`, or
  `OuterCompact.outerClaimOkTiling2Checked` for `1..=8`-hop pinned
  `lean-tiling2-v1`), runs CertiFRI's strict compact verifier
  (`OuterCompact.outerAcceptsStrict`), and checks the outer key via
  `OuterCompact.outerKeyChecks` (live `fixed`) or
  `OuterCompact.outerKeyChecksPinnedVk` (when `fixed` is empty for a pinned
  outer VK).

  The Lean verifier is outside the module system (`Ix.Cert.MultiStark`
  imports CertiFRI), so the command line receives it at startup (`install`,
  called by the `ix` executable's `Main` through `Ix.Cli.BatchVerifierLean`).
  In `Mode.lean`, a program that installs none refuses every batch proof.
-/
module
public import Cli
public import Ix.Store

public section

namespace Ix.Cli.BatchVerifier

/-- A byte-level batch verifier: the verifying key, the serialized claims and the raw batch
proof. -/
abbrev Verifier := ByteArray → ByteArray → ByteArray → Bool

/-- Which verifier decides acceptance. -/
inductive Mode where
  /-- The Lean verifier decides; the Rust verifier must agree. -/
  | lean
  /-- The Rust verifier alone decides, in `ix verify`: the acceptance is reported as covered by no
  Lean theorem. -/
  | rust
  /-- The Rust verifier alone decides, in a command that checks proofs it produced. -/
  | internal
  deriving BEq, Inhabited

/-- The Lean verifier this program runs, installed at startup (`install`). -/
initialize verifierRef : IO.Ref (Option Verifier) ← IO.mkRef none

/-- The Lean `64.0`-bit QROM batch verifier this program runs under `--qrom64`, installed at
startup (`installQrom64`, `Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23`). -/
initialize qrom64VerifierRef : IO.Ref (Option Verifier) ← IO.mkRef none

/-- The mode of the running command: defaults to `Mode.lean` (strictest verifier everywhere,
including producer self-checks in `ix aggregate`, `ix prove`, and `--skip-proven`). Only
`ix dev verify --rust-verifier` switches to `Mode.rust`. -/
initialize modeRef : IO.Ref Mode ← IO.mkRef .lean

/-- Whether `ix verify` enforces opt-in `64.0`-bit QROM active trace log-degree caps
(`--qrom64`). Off by default to preserve full-cap Lean + Rust parity (including honest `2^23`
`balanced`/`compact` EP1 outer proofs). -/
initialize qrom64Ref : IO.Ref Bool ← IO.mkRef false

/-- Whether `ix verify` was invoked in a recursive verification mode (`--aggregate` or
`--dynamic-claim`), set by `select`. Used to fail closed under `--qrom64` until in-circuit
log-degree caps are certified for recursive `IXAGGR2` / `IXSTARK6` proofs. -/
initialize recursiveCliRef : IO.Ref Bool ← IO.mkRef false

/-- The words of the claim an IxVM proof carries, as the aggregator accepts it
(`Ix.Cert.MultiStark.ConsumerKeyCheck.ixvmClaimLength`). -/
def ixvmClaimLength : Nat := 10

/-- The words of the claim an aggregation proof carries, as the aggregator and the root accept it
(`Ix.Cert.MultiStark.ConsumerKeyCheck.aggregationClaimLength`). -/
def aggregationClaimLength : Nat := 18

/-- Install the Lean verifier this program runs. -/
def install (v : Verifier) : IO Unit := verifierRef.set (some v)

/-- Install the Lean `64.0`-bit QROM batch verifier (`log_degree ≤ 23` and
`preprocessedHeight ≤ 2^23`). -/
def installQrom64 (v : Verifier) : IO Unit := qrom64VerifierRef.set (some v)

/-- Canonical Release 0.5 zero-knowledge in-progress disclosure printed on EVERY hiding
(`--mode stark-zk`) proving, compressing, or verifying run. -/
def zkInProgressNotice : String :=
  "  NOTICE (ZK IN PROGRESS — RELEASE 0.5): Zero-knowledge (stark-zk) end-to-end certification \
  and Rust prover witness hiding are NOT proved for Release 0.5 (only the outer hiding verifier's \
  123.7-bit soundness is proved). No privacy claim is made; do not rely on hiding guarantees."

/-- What `ix dev verify` prints after a diagnostic `--rust-verifier` acceptance. -/
def rustOnlyNotice : String :=
  "  warning (diagnostic only): --rust-verifier bypassed the Lean batch and pure-Lean \
  verifiers, Lean key and outer claim/acceptance checks, and hiding query-budget checks; \
  no Lean soundness theorem covers this acceptance"

/-- What `ix legacy verify` prints after a Rust-only legacy pairing acceptance. -/
def legacyRustOnlyNotice : String :=
  "  note: a Rust verifier alone accepted this legacy pairing proof; no Lean soundness theorem covers it"

/-- The flag that selects `Mode.rust` in `ix verify`. -/
def rustFlag : String := "rust-verifier"

/-- The opt-in flag that enforces `64.0`-bit QROM active trace log-degree and preprocessed-height
caps in `ix verify` (`≤ 2^23` for direct non-recursive `IXAIUR2` batches; fails closed on
recursive `IXAGGR2` / `IXSTARK6` proofs until in-circuit log-degree caps land). -/
def qrom64Flag : String := "qrom64"

/-- The mode `ix verify` runs in: `Mode.lean`, or `Mode.rust` under `--rust-verifier`, plus
whether `--qrom64` active log-degree caps are enforced and whether a recursive CLI mode was
selected. -/
def select (p : Cli.Parsed) : IO Unit := do
  modeRef.set (if p.hasFlag rustFlag then .rust else .lean)
  qrom64Ref.set (p.hasFlag qrom64Flag)
  recursiveCliRef.set (p.hasFlag "aggregate" || p.hasFlag "dynamic-claim")

private def readU64LE (bs : ByteArray) (off : Nat) : Option Nat :=
  if off + 8 ≤ bs.size then
    some <| (List.range 8).foldl
      (fun acc i => acc + (bs[off + i]!.toNat <<< (8 * i))) 0
  else
    none

/-- Whether serialized `claims` encode a single direct non-recursive `IxVM::verify_claim` claim
(`1` claim of `ixvmClaimLength = 10` field words, `96` bytes total). Recursive `IXAGGR2`
aggregation claims carry `aggregationClaimLength = 18` words (`160` bytes) and return `false`. -/
def isDirectIxvmClaims (claims : ByteArray) : Bool :=
  claims.size == (ixvmClaimLength + 2) * 8 &&
    readU64LE claims 0 == some 1 &&
    readU64LE claims 8 == some ixvmClaimLength

private def rejectRecursiveBatchQrom64 (label : String) (claims : ByteArray) : IO Unit := do
  if (← recursiveCliRef.get) || !isDirectIxvmClaims claims then
    throw (IO.userError s!"{label}: --{qrom64Flag} is not yet supported for recursive IXAGGR2 \
      aggregation proofs (inner/intermediate hop trace log-degree caps are not certified \
      in-circuit yet; --{qrom64Flag} currently supports direct non-recursive IXAIUR2 batches \
      only)")

private def checkBatchQrom64 (label : String) (key claims proof : ByteArray) : IO Unit := do
  rejectRecursiveBatchQrom64 label claims
  let some verifyQrom64 ← qrom64VerifierRef.get
    | throw (IO.userError s!"{label}: --{qrom64Flag} requires the Lean 64.0-bit QROM \
        batch verifier (`≤ 2^23` inner trace and preprocessed-height cap), which is not \
        installed in this program")
  unless ← IO.lazyPure fun _ => verifyQrom64 key claims proof do
    throw (IO.userError s!"{label}: --{qrom64Flag} rejects the proof (violates the \
      QRO model key shape, shard count, row budget or degree/height cap)")

/-- **Decide acceptance of a batch proof** of `claims` for `key`: in `Mode.lean`, the Lean
verifier on `key`, `claims` and the raw proof `proof` decides, `rust` (the Rust verifier,
throwing on rejection) must agree, and so must `production` (the pure-Lean production verifier
of the base's `ix verify`, `Ix.Cli.PureStarkVerifier`, throwing on rejection), so that this path
accepts no proof either side's `ix verify` rejected; in `Mode.rust`, `rust` alone decides.
Throws on rejection or disagreement, naming `label`. -/
def check (label : String) (key claims proof : ByteArray) (rust : IO Unit)
    (production : IO Unit := pure ()) : IO Unit := do
  match ← modeRef.get with
  | .internal => rust
  | .rust =>
    if ← qrom64Ref.get then
      throw (IO.userError s!"{label}: --{qrom64Flag} cannot be combined with --{rustFlag} \
        (--{qrom64Flag} requires Lean verifier 64.0-bit QROM log-degree caps)")
    rust
    IO.println rustOnlyNotice
  | .lean =>
    if ← qrom64Ref.get then
      rejectRecursiveBatchQrom64 label claims
    let some verify ← verifierRef.get
      | throw (IO.userError s!"{label}: this program has no Lean batch verifier; \
          use `ix dev verify --{rustFlag}` to verify with the Rust verifier alone")
    let ok ← IO.lazyPure fun _ => verify key claims proof
    let rustError ← try rust; pure none catch e => pure (some (toString e))
    match ok, rustError with
    | true, none =>
      try production
      catch e =>
        throw (IO.userError s!"{label}: verifier disagreement: the pure-Lean production \
          verifier rejects the proof ({e}), which the Lean and Rust verifiers accept")
      if ← qrom64Ref.get then
        checkBatchQrom64 label key claims proof
        IO.println "  --qrom64 passed BatchLogDeg23.verifyBatchBytesPinnedLogDeg23 (key shape, ≤4096 shards, row budget, degree and preprocessed height ≤2^23). The keyed field result ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond concerns 64 bits of quantum queries to the typed ideal sponge under its fixed-trace and oracle assumptions."
    | false, some e =>
      throw (IO.userError s!"{label}: the Lean verifier rejects the proof (the Rust verifier: {e})")
    | false, none =>
      throw (IO.userError s!"{label}: verifier disagreement: the Lean verifier rejects the \
        proof, which the Rust verifier accepts")
    | true, some e =>
      throw (IO.userError s!"{label}: verifier disagreement: the Rust verifier rejects the \
        proof ({e}), which the Lean verifier accepts")

/-- What `ix verify` prints after an acceptance on the pure-Lean production path
(`--ixvm-vk`, `--aggr-vk`): which verifiers decided, and which check of the default path did not
run. -/
def productionNotice : String :=
  "  note: the pure-Lean production verifier \
  (Ix.Cert.MultiStark.PinnedVerifier.verifyBytesPinnedProduction) and the Lean verifier \
  Ix.Cert.MultiStark.verifyBatchBytes with the key hypotheses (Pinned.ixVerifyAccepts) both \
  accepted this proof; no Rust verifier ran, and the Lean key check on the program's fixed \
  traces (consumerKeyCheck) did not run, since this path loads no program"

/-- **Decide acceptance on the pure-Lean production path** (`ix verify --ixvm-vk` /
`--aggr-vk`): `production` (`Ix.Cli.PureStarkVerifier`, the pinned production verifier, throwing on
rejection) must accept, and the installed Lean verifier (`check`'s, the verifier of the soundness
statements) must accept `key`, `claims` and the raw proof `proof` too. No Rust verifier runs, and
the key check `checkFixed` does not either (it reads the program's source, which this path does
not load); `productionNotice` says so after an acceptance. Throws on rejection, naming
`label`. -/
def checkProduction (label : String) (key claims proof : ByteArray) (production : IO Unit) :
    IO Unit := do
  if ← qrom64Ref.get then
    rejectRecursiveBatchQrom64 label claims
  try production
  catch e => throw (IO.userError s!"{label}: the pure-Lean production verifier rejects the \
    proof: {e}")
  let some verify ← verifierRef.get
    | throw (IO.userError s!"{label}: this program has no Lean batch verifier")
  unless ← IO.lazyPure fun _ => verify key claims proof do
    throw (IO.userError s!"{label}: verifier disagreement: the Lean verifier rejects the \
      proof, which the pure-Lean production verifier accepts")
  if ← qrom64Ref.get then
    checkBatchQrom64 label key claims proof
    IO.println "  --qrom64 passed BatchLogDeg23.verifyBatchBytesPinnedLogDeg23 (key shape, ≤4096 shards, row budget, degree and preprocessed height ≤2^23). The keyed field result ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond concerns 64 bits of quantum queries to the typed ideal sponge under its fixed-trace and oracle assumptions."
  IO.println productionNotice


/-- The Lean key check of `ix verify` (CertiFRI's bundled key checker on the fixed traces of the
key's program, the per-key bounds and the consumer's claim length): the number of words of the claim
the consumer accepts under the key, the key bytes, then the program's source
(`Ix.FormalProver.System.fixedSource`). -/
abbrev FixedChecker := Nat → ByteArray → ByteArray → Bool

/-- The key check this program runs, installed at startup (`installFixed`). -/
initialize fixedCheckerRef : IO.Ref (Option FixedChecker) ← IO.mkRef none

/-- The (claim length, key, program source) triples this process has checked. -/
initialize fixedCheckedRef : IO.Ref (Array (Nat × ByteArray × ByteArray)) ← IO.mkRef #[]

/-- Install the key check this program runs. -/
def installFixed (c : FixedChecker) : IO Unit := fixedCheckerRef.set (some c)

/-! ## In-process key checks (no disk cache)

A key check (`checkFixed`, `checkOuter`) is a pure function of its inputs. Disk caching
(`IX_KEY_CHECK_CACHE`) was removed so no local file under `~/.ix/cache/` can ever stand in
for a Lean key check or bypass the key hypotheses of the soundness theorems. Within a
single process, `fixedCheckedRef` memoizes `(claimLength, key, source)` triples that
already passed `checkFixed` in this process. -/

/-- The key-only consumer check (`Ix.Cert.MultiStark.ConsumerKeyCheck.consumerKeyOnlyCheck`) run
when no `.ixa` program source is loaded (`--ixvm-vk`, `--frontend-vk`, `--aggr-vk`): claim length,
then key bytes. -/
abbrev FixedKeyOnlyChecker := Nat → ByteArray → Bool

/-- The key-only consumer check installed at startup (`installFixedKeyOnly`). -/
initialize fixedKeyOnlyCheckerRef : IO.Ref (Option FixedKeyOnlyChecker) ← IO.mkRef none

/-- The `(claimLength, key)` pairs this process has checked via `checkFixedKeyOnly`. -/
initialize fixedKeyOnlyCheckedRef : IO.Ref (Array (Nat × ByteArray)) ← IO.mkRef #[]

/-- Install the key-only consumer check. -/
def installFixedKeyOnly (c : FixedKeyOnlyChecker) : IO Unit := fixedKeyOnlyCheckerRef.set (some c)

/-- **Check key-only consumer invariants** (`consumerKeyOnlyCheck`: tensor bounds, claim length,
absence of unsegmented ROM pulls, and `keyChecksPinnedNoFixed` when `noFixedOk`). Deduplicated
in memory only; fails closed if no checker is installed or the check returns `false`. -/
def checkFixedKeyOnly (label : String) (claimLength : Nat) (key : ByteArray) : IO Unit := do
  let some check ← fixedKeyOnlyCheckerRef.get
    | throw (IO.userError s!"{label}: this program has no Lean key-only consumer check \
        (missing Ix.Cli.BatchVerifierLean.install)")
  if (← fixedKeyOnlyCheckedRef.get).any (fun (n, k) => n == claimLength && k == key) then
    return
  unless ← IO.lazyPure fun _ => check claimLength key do
    throw (IO.userError s!"{label}: the key fails CertiFRI key-only consumer checks \
      (tensor bounds, claim length {claimLength}, unsegmented-ROM guard, or no-fixed key check)")
  fixedKeyOnlyCheckedRef.modify (·.push (claimLength, key))

/-- **Check a key** in `Mode.lean` with CertiFRI's bundled key checker, on the fixed traces of
its program's fixed tables if it has any, the per-key bounds, and the consumer's claim length
`claimLength` (`Ix.Cert.MultiStark.ConsumerKeyCheck.consumerKeyCheck`). A pass is recorded for the
triple of claim length, key and program source in this process (`fixedCheckedRef`) only, never on
disk. Throws when the check fails or this program has none. -/
def checkFixed (label : String) (claimLength : Nat) (key : ByteArray) (source : IO ByteArray) :
    IO Unit := do
  unless (← modeRef.get) == .lean do return
  let some check ← fixedCheckerRef.get
    | throw (IO.userError s!"{label}: this program has no Lean key check; \
        use `ix dev verify --{rustFlag}` to verify with the Rust verifier alone")
  let src ← source
  if (← fixedCheckedRef.get).any (fun (n, k, s) => n == claimLength && k == key && s == src) then
    return
  let ok ← IO.lazyPure fun _ => check claimLength key src
  unless ok do
    throw (IO.userError s!"{label}: the key fails CertiFRI's key checks for its program's \
      fixed traces")
  fixedCheckedRef.modify (·.push (claimLength, key, src))

/-- The Lean verifier of an outer (`IXSTARK6\0` v3) proof: hiding or not, the outer FRI profile's
name, the outer key, the expected claim and the compact proof bytes
(`Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict`). -/
abbrev OuterChecker := Bool → String → ByteArray → ByteArray → ByteArray → Bool

/-- Module-compatible mirror of `Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec`, pinning the
narrow shard width `W` and deterministic claim request template rows for `lean-tiling2-v1`. -/
structure OuterTiling2ClaimSpec where
  shardWidth : Nat
  requestTemplate : Array (Array Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Module-compatible mirror of `Ix.Cert.MultiStark.OuterCompact.OuterHopPin`, representing one
pinned predecessor hop in a `2..=8`-hop `lean-tiling2-v1` chain. -/
structure OuterHopPin where
  vkDigest : ByteArray
  entryCallChannel : Nat
  entryFnIndex : Nat
  tiling2Spec? : Option OuterTiling2ClaimSpec := none
  deriving BEq

/-- Checked `lean-tiling2-v1` outer claim metadata passed to `BatchVerifier.checkOuter`
(`Ix.Cert.MultiStark.OuterCompact.outerClaimOkTiling2Checked`). -/
structure OuterTiling2ClaimCheck where
  spec : OuterTiling2ClaimSpec
  statementRoot : Bool
  hopPins : List OuterHopPin := []
  deriving BEq

/-- The entry-index-pinned wide outer claim check
(`Ix.Cert.MultiStark.OuterCompact.outerClaimOkWideWithEntry` +
`outerClaimOkWideCompressWrapWithEntry`), binding `c.size == 18`, `c[0] == 1`,
`c[1] == expectedEntry`, and words `2..17`. -/
abbrev OuterWideClaimChecker := Nat → ByteArray → ByteArray → ByteArray → Bool

/-- The checked `lean-tiling2-v1` outer claim check
(`Ix.Cert.MultiStark.OuterCompact.outerClaimOkTiling2Checked`), binding `(spec, statementRoot,
hopPins, claims, innerVk, stmt)` across `1..=8` hops. -/
abbrev OuterTiling2ClaimChecker :=
  OuterTiling2ClaimCheck → ByteArray → ByteArray → ByteArray → Bool

/-- The entry-index-pinned wide outer claim check this program runs, installed at startup
(`installOuterClaimWide`). -/
initialize outerClaimWideCheckerRef : IO.Ref (Option OuterWideClaimChecker) ← IO.mkRef none

/-- Install the entry-index-pinned wide outer claim check this program runs. -/
def installOuterClaimWide (c : OuterWideClaimChecker) : IO Unit :=
  outerClaimWideCheckerRef.set (some c)

/-- The checked `lean-tiling2-v1` outer claim check this program runs, installed at startup
(`installOuterClaimTiling2`). -/
initialize outerClaimTiling2CheckerRef : IO.Ref (Option OuterTiling2ClaimChecker) ← IO.mkRef none

/-- Install the checked `lean-tiling2-v1` outer claim check this program runs. -/
def installOuterClaimTiling2 (c : OuterTiling2ClaimChecker) : IO Unit :=
  outerClaimTiling2CheckerRef.set (some c)

/-- The outer verifier this program runs, installed at startup (`installOuter`). -/
initialize outerCheckerRef : IO.Ref (Option OuterChecker) ← IO.mkRef none

/-- Install the outer verifier this program runs. -/
def installOuter (c : OuterChecker) : IO Unit := outerCheckerRef.set (some c)

/-- The Lean key check of an outer key: hiding or not, the outer FRI profile's name, the key
and the outer system's fixed traces (`Ix.Cert.MultiStark.OuterCompact.outerKeyChecks`). -/
abbrev OuterKeyChecker := Bool → String → ByteArray → ByteArray → Bool

/-- The outer key check this program runs, installed at startup (`installOuterKey`). -/
initialize outerKeyCheckerRef : IO.Ref (Option OuterKeyChecker) ← IO.mkRef none

/-- Install the outer key check this program runs. -/
def installOuterKey (c : OuterKeyChecker) : IO Unit := outerKeyCheckerRef.set (some c)

/-- What `ix verify` prints after the Lean verifier and the Lean key check accepted a transparent
outer proof that the Rust verifier accepted first. -/
def outerLeanNotice : String :=
  "  note: the strict Lean outer verifier accepted the outer proof. \
  OuterCompact.outerVerify_sound bounds this verifier at about 124 bits of hashing work \
  (under the unevaluated fixed-root hypothesis when fixed traces are omitted and only the \
  pinned verifying-key check runs). \
  Relativized R24 PCD theorems (MultiStarkAggrPcd.outerShrink_relativized_pcd / \
  multiHopShrink_relativized_pcd) discharge recursion without ChildKnowledgeAfter; \
  Refine.EndToEnd.CompiledIxVMOuterE2E additionally requires checkLinked, clock checks, \
  an accepted inner witness tree, and dependency acyclicity. No inner tree was extracted."

/-- Scope of strict hiding outer verification (includes the canonical ZK in-progress notice). -/
def outerZkNotice : String :=
  s!"{zkInProgressNotice}\n\
  note: OuterCompact.outerAcceptsStrict accepted the hiding outer proof. \
  OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7 bounds the pinned verifier at \
  123.7 bits of hashing work under the fixed-root hypothesis. \
  Relativized R24 PCD theorems (MultiStarkAggrPcd.outerShrink_relativized_pcd / \
  multiHopShrink_relativized_pcd) discharge recursion without ChildKnowledgeAfter; \
  Refine.EndToEnd.CompiledIxVMOuterE2E additionally requires checkLinked, clock checks, \
  an accepted inner witness tree, and dependency acyclicity. No inner tree was extracted. \
  The Rust prover has no proved hiding guarantee."

/-- What `ix dev verify --dev-keys` prints after the Lean verifier checked an outer proof under an
unpinned development key, withholding the production 124/123.7-bit theorem notice. -/
def outerDevKeysNotice : String :=
  "  WARNING: --dev-keys outer proof checked structurally in Lean \
  (non-production, unpinned outer key; no production soundness theorem covers it)"

/-- Select the post-verification outer-proof notice for the active verifier mode, ZK flag, and
`--dev-keys` flag. Withholds the production 124/123.7-bit notices under `--dev-keys` and
`--rust-verifier`, and always includes `zkInProgressNotice` whenever `zk = true`. -/
def outerNoticeFor (mode : Mode) (zk devKeys : Bool) : String :=
  if mode != .lean then
    if zk then s!"{zkInProgressNotice}\n{rustOnlyNotice}" else rustOnlyNotice
  else if devKeys then
    if zk then s!"{zkInProgressNotice}\n{outerDevKeysNotice}" else outerDevKeysNotice
  else if zk then outerZkNotice
  else outerLeanNotice

/-- The pinned-VK structural outer key check (`OuterCompact.outerKeyChecksPinnedVk`), used when
fixed-trace bytes are omitted at verify time for a pinned outer VK. -/
abbrev OuterPinnedKeyChecker := Bool → String → ByteArray → Bool

initialize outerPinnedKeyCheckerRef : IO.Ref (Option OuterPinnedKeyChecker) ← IO.mkRef none

/-- Install the pinned-VK structural outer key check this program runs when `fixed` is empty. -/
def installOuterPinnedKey (c : OuterPinnedKeyChecker) : IO Unit :=
  outerPinnedKeyCheckerRef.set (some c)

/-- **Decide acceptance of an outer proof** in `Mode.lean`, after the Rust verifier accepted it:
the outer claim must carry the inner key and statement digests `ix verify` computed
(`innerVk`, `stmt`), the Lean outer verifier must accept the inputs the Rust verifier read, and
the outer key must always pass the Lean key check on the outer fixed traces in this mode and
profile (no disk cache), or the pinned-VK structural key check when `fixed` is empty and a
pinned-VK checker is installed. A check that fails or cannot run throws, naming `label`. -/
def checkOuter (label : String) (zk : Bool) (profile : String)
    (key claims proof fixed innerVk stmt : ByteArray)
    (tiling2Meta? : Option OuterTiling2ClaimCheck := none)
    (expectedWideEntry? : Option Nat := none) : IO Unit := do
  unless (← modeRef.get) == .lean do
    if ← qrom64Ref.get then
      throw (IO.userError s!"{label}: --{qrom64Flag} cannot be combined with --{rustFlag} \
        (--{qrom64Flag} requires Lean verifier 64.0-bit QROM log-degree caps)")
    return
  if ← qrom64Ref.get then
    throw (IO.userError s!"{label}: --{qrom64Flag} is not yet supported for recursive IXSTARK6 \
      shrunk STARK proofs (inner/intermediate hop trace log-degree caps are not certified \
      in-circuit yet; --{qrom64Flag} currently supports direct non-recursive IXAIUR2 batches \
      only)")
  match tiling2Meta? with
  | some tilingMeta =>
    let some claimCheck ← outerClaimTiling2CheckerRef.get
      | throw (IO.userError s!"{label}: this program has no Lean lean-tiling2-v1 outer claim \
          check; use `ix dev verify --{rustFlag}` to verify with the Rust verifier alone")
    unless claimCheck tilingMeta claims innerVk stmt do
      throw (IO.userError s!"{label}: the lean-tiling2-v1 outer claim does not match the pinned \
        claim shape and chained inner digests ix verify computed")
  | none =>
    match expectedWideEntry? with
    | some expectedEntry =>
      let some wideCheck ← outerClaimWideCheckerRef.get
        | throw (IO.userError s!"{label}: this program has no Lean entry-pinned wide outer claim \
            check; use `ix dev verify --{rustFlag}` to verify with the Rust verifier alone")
      unless wideCheck expectedEntry claims innerVk stmt do
        throw (IO.userError s!"{label}: the wide outer claim does not match expected entry index \
          {expectedEntry} and the inner key and statement digests ix verify computed")
    | none =>
      throw (IO.userError s!"{label}: refusing outer proof without pinned lean-tiling2-v1 metadata \
        or expected wide entry index (legacy unpinned outerClaimOkCompat fallback removed, IX-81)")
  let some check ← outerCheckerRef.get
    | throw (IO.userError s!"{label}: this program has no Lean outer verifier; \
        use `ix dev verify --{rustFlag}` to verify with the Rust verifier alone")
  let ok ← IO.lazyPure fun _ => check zk profile key claims proof
  unless ok do
    throw (IO.userError s!"{label}: verifier disagreement: the Lean outer verifier rejects the \
      proof, which the Rust verifier accepts")
  let ok ←
    if fixed.isEmpty then do
      match ← outerPinnedKeyCheckerRef.get with
      | some pinnedCheck => IO.lazyPure fun _ => pinnedCheck zk profile key
      | none =>
        let some keyCheck ← outerKeyCheckerRef.get
          | throw (IO.userError s!"{label}: this program has no Lean outer key check; \
              use `ix dev verify --{rustFlag}` to verify with the Rust verifier alone")
        IO.lazyPure fun _ => keyCheck zk profile key fixed
    else do
      let some keyCheck ← outerKeyCheckerRef.get
        | throw (IO.userError s!"{label}: this program has no Lean outer key check; \
            use `ix dev verify --{rustFlag}` to verify with the Rust verifier alone")
      IO.lazyPure fun _ => keyCheck zk profile key fixed
  unless ok do
    throw (IO.userError s!"{label}: the outer key fails CertiFRI's key checks for its \
      fixed traces")
  if ← qrom64Ref.get then
    throw (IO.userError s!"{label}: --{qrom64Flag} is not yet supported for recursive IXSTARK6 \
      shrunk STARK proofs (inner/intermediate hop trace log-degree caps are not certified \
      in-circuit yet; --{qrom64Flag} currently supports direct non-recursive IXAIUR2 batches \
      only)")

/-- A claim-binding, key-pinning Endpoint 1 transparent outer verifier: outer FRI profile name,
raw outer verifying-key bytes, raw `Ix.Claim.ser` bytes, and raw outer compact proof payload. -/
abbrev Ep1ClaimVerifier := String → ByteArray → ByteArray → ByteArray → Bool

/-- The claim-binding 1-hop `compiled-trace-v1` Endpoint 1 verifier this program runs, installed
at startup (`installOuterClaim1HopVerifier`). -/
initialize outerClaim1HopVerifierRef : IO.Ref (Option Ep1ClaimVerifier) ← IO.mkRef none

/-- The claim-binding 4-hop `lean-tiling2-v1` Endpoint 1 verifier this program runs, installed
at startup (`installOuterClaimTiling2Verifier`). -/
initialize outerClaimTiling2VerifierRef : IO.Ref (Option Ep1ClaimVerifier) ← IO.mkRef none

/-- Install the claim-binding 1-hop `compiled-trace-v1` Endpoint 1 verifier. -/
def installOuterClaim1HopVerifier (v : Ep1ClaimVerifier) : IO Unit :=
  outerClaim1HopVerifierRef.set (some v)

/-- Install the claim-binding 4-hop `lean-tiling2-v1` Endpoint 1 verifier. -/
def installOuterClaimTiling2Verifier (v : Ep1ClaimVerifier) : IO Unit :=
  outerClaimTiling2VerifierRef.set (some v)

/-- Run the installed claim-binding, key-pinning Endpoint 1 transparent outer verifier in
`Mode.lean` on `(profile, vkBytes, rawClaimBytes, proofBytes)`, failing closed if none is
installed or if it returns `false`. Returns immediately outside `Mode.lean` (diagnostic
`--rust-verifier` mode already prints `rustOnlyNotice`). -/
def checkOuterEp1Claim (label : String) (tiling2 : Bool) (profile : String)
    (vkBytes rawClaimBytes proofBytes : ByteArray) : IO Unit := do
  if (← modeRef.get) != .lean then
    return
  let kind := if tiling2 then "4-hop lean-tiling2-v1" else "1-hop compiled-trace-v1"
  let ref := if tiling2 then outerClaimTiling2VerifierRef else outerClaim1HopVerifierRef
  let some verify ← ref.get
    | throw (IO.userError s!"{label}: this program has no Lean claim-binding {kind} \
        Endpoint 1 outer verifier; use `ix dev verify --{rustFlag}` to verify with the Rust verifier alone")
  unless ← IO.lazyPure fun _ => verify profile vkBytes rawClaimBytes proofBytes do
    throw (IO.userError s!"{label}: verifier disagreement: the Lean claim-binding {kind} \
      Endpoint 1 verifier (profile {profile}) rejects the outer key, raw claim, and proof")

end Ix.Cli.BatchVerifier

end
