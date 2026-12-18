/-
  Which verifier decides acceptance of an Aiur batch proof (an IxVM claim
  proof or an aggregation proof) in `ix verify`.

  The soundness statements of `Ix.Cert.MultiStark.PinnedSoundness` are about
  the Lean verifier `Ix.Cert.MultiStark.verifyBatchBytes` on the key, claims
  and proof bytes, under runnable hypotheses on the key. `ix verify` runs both
  (`Ix.Cert.MultiStark.Pinned.ixVerifyAccepts`) on every batch proof (`Mode.lean`):
  its answer decides, and the Rust verifier of the prover library runs as a
  cross-check, and so does the pure-Lean production verifier of the base's
  `ix verify` (`Ix.Cli.PureStarkVerifier`, passed as `production`); a proof is
  accepted only when all accept, and a disagreement is reported as one. `--rust-verifier` selects `Mode.rust`: the Rust
  verifier alone decides, and `ix verify` prints that no Lean theorem covers
  the acceptance (`rustOnlyNotice`).
  The default mode is `Mode.lean` across all commands (including `ix prove` and
  `ix aggregate` acceptance checks, `ix verify`, and standalone callers) so no
  command silently relies on Rust-only verification. `Mode.internal` is retained
  only for explicit internal callers and is never the default.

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
  /-- The Rust verifier alone decides, only when explicitly selected by an internal caller
  (never the default). -/
  | internal
  deriving BEq, Inhabited

/-- The Lean verifier this program runs, installed at startup (`install`). -/
initialize verifierRef : IO.Ref (Option Verifier) ← IO.mkRef none

/-- The Lean `64.0`-bit QROM batch verifier this program runs under `--qrom64`, installed at
startup (`installQrom64`, `Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23`). -/
initialize qrom64VerifierRef : IO.Ref (Option Verifier) ← IO.mkRef none

/-- The mode of the running command: defaults to `Mode.lean` (fail closed when no Lean verifier is
installed) unless explicitly switched (e.g. `select` with `--rust-verifier`). -/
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

/-- What `ix dev verify --rust-verifier` prints after an acceptance that only a Rust verifier decided. -/
def rustOnlyNotice : String :=
  "  warning (diagnostic only): --rust-verifier bypassed the Lean batch verifier, pure-Lean \
  verifier, consumerKeyCheck, outerAcceptsStrict, Lean outer claim/key checks, and zk \
  admitted_budget checks; no Lean soundness theorem covers this acceptance"

/-- The flag that selects `Mode.rust` in `ix dev verify`. -/
def rustFlag : String := "rust-verifier"

/-- The opt-in flag that enforces `64.0`-bit QROM active trace log-degree and preprocessed-height
caps in `ix verify` (`≤ 2^23` for direct non-recursive `IXAIUR2` batches; fails closed on
recursive `IXAGGR2` / `IXSTARK6` proofs until in-circuit log-degree caps land). -/
def qrom64Flag : String := "qrom64"

/-- The mode verification runs in: `Mode.lean`, or `Mode.rust` under `ix dev verify --rust-verifier`, plus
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

/-- What `ix verify --qrom64` prints after a direct batch proof passes
`Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23`. -/
def qrom64Notice : String :=
  "  note (--qrom64): passed BatchLogDeg23.verifyBatchBytesPinnedLogDeg23 (ixVmC2p23Bounds key \
  shape, ≤4096 shards, row budget, active log-degree ≤23, preprocessed height ≤2^23). \
  The theorem ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond proves 64 bits of \
  quantum-query soundness in the typed ideal-sponge QRO (not byte-level BLAKE3) for direct \
  non-recursive ≤4096-shard ≤2^23-height batches only, under its fixed-trace, oracle, and \
  query-budget assumptions; it does not cover aggregate or shrunk proofs, and ends at \
  BatchStatementHoldsFieldPlainBase (no IxVM claim semantics bridge yet)."

/-- Enforce `--qrom64` on a direct non-recursive `IXAIUR2` batch proof via the installed
`Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23` verifier, which checks
`IxVmC2p23_4096ShShape` and `Admissible.rowBudgetOk` against `BatchLogDeg23.ixVmC2p23Bounds`
(`shards ≤ 4096`, `claims = 1`, `preprocessedHeight ≤ 2^23`, active `logDegrees ≤ 23`, and
key-level ceilings; `isDirectIxvmClaims` checks the single 10-word claim encoding).
Fails closed if the verifier is not installed, rejects, or the claims are recursive. -/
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
  | .internal =>
    if ← qrom64Ref.get then
      throw (IO.userError s!"{label}: --{qrom64Flag} requires Mode.lean (Lean verifier 64.0-bit \
        QROM log-degree caps)")
    rust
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
          run `ix dev verify --{rustFlag}` to verify with the Rust verifier alone")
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
        IO.println qrom64Notice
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
  (Ix.Cert.MultiStark.PinnedVerifier.verifyBytesPinnedProduction), the Lean verifier \
  Ix.Cert.MultiStark.verifyBatchBytes with the key hypotheses (Pinned.ixVerifyAccepts), and \
  key-only consumer checks (consumerKeyOnlyCheck: tensor bounds, claim length, unsegmented-ROM \
  absence, and no-fixed key checks when applicable) all accepted this proof; no Rust verifier ran, \
  and the fixed-trace root check against the program's fixed tables (consumerKeyCheck) did not \
  run, since this path loads no program"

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
    IO.println qrom64Notice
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

/-! ## Key-check records (disk caching disabled)

On-disk caching of key checks (`checkFixed`, `checkOuter`) is **unconditionally disabled**: an
unauthenticated file under `~/.ix/cache/` must never stand in for a Lean key check that discharges
a soundness hypothesis (`Pinned.ixVerify_hypotheses`, `OuterCompact.outerVerify_hypotheses`,
`OuterZkChecks.outerVerify_zk_hypotheses`). Setting `IX_KEY_CHECK_CACHE` prints a warning to
stderr and still runs the real check; `IX_NO_KEY_CHECK_CACHE` is accepted as a no-op.

**Keying (defense in depth).** `KeyCheckRecord` remains defined with injective hex-encoded fields
and distinct version/mode tags for live-fixed (`outerKeyCheckVersion`) versus pinned-VK
(`outerPinnedKeyCheckVersion`) outer checks so the two checks can never share a record or rendered
path even if `fixed` is empty. -/

/-- The inputs a key check's answer depends on, as the cache records them: `check` names the
checker and its version, `mode` and `profile` the verifier configuration it runs under, and
`keyDigest` and `inputDigest` the BLAKE3 digests of the key bytes and of the other input bytes. -/
structure KeyCheckRecord where
  check : String
  mode : String
  profile : String
  keyDigest : String
  inputDigest : String
  deriving BEq, Repr, Inhabited

/-- The bytes of `s` in lowercase hexadecimal: file-name-safe and injective. -/
def hexOfString (s : String) : String :=
  let digit (n : Nat) : Char := "0123456789abcdef".toList[n]!
  s.toUTF8.foldl (fun acc b => (acc.push (digit (b.toNat / 16))).push (digit (b.toNat % 16))) ""

/-- The contents of a cache entry: one line per field, each field hex-encoded so that no field's
contents can be read as another field. -/
def KeyCheckRecord.render (r : KeyCheckRecord) : String :=
  s!"check {hexOfString r.check}\nmode {hexOfString r.mode}\nprofile {hexOfString r.profile}\n\
    key {hexOfString r.keyDigest}\ninput {hexOfString r.inputDigest}\n"

/-- The cache entry of `r` under `root`: `<root>/<key>/<input>/<check>.<mode>.<profile>`, each
field hex-encoded. -/
def KeyCheckRecord.path (root : System.FilePath) (r : KeyCheckRecord) : System.FilePath :=
  root / hexOfString r.keyDigest / hexOfString r.inputDigest /
    s!"{hexOfString r.check}.{hexOfString r.mode}.{hexOfString r.profile}"

/-- The directory the key-check caches live under, when not `~/.ix/cache`. -/
initialize cacheRootRef : IO.Ref (Option System.FilePath) ← IO.mkRef none

/-- The key-check cache directory `name`: `~/.ix/cache/<name>`, or `<root>/<name>` when
`cacheRootRef` holds `root`. -/
def keyCheckCacheDir (name : String) : IO System.FilePath := do
  match ← cacheRootRef.get with
  | some root => return root / name
  | none => return (← StoreIO.toIO Store.getHomeDir) / ".ix" / "cache" / name

/-- Retained for API compatibility; on-disk key-check caching is unconditionally disabled and
`keyCheckCacheDisabled` always returns `true`. -/
initialize cacheEnabledRef : IO.Ref (Option Bool) ← IO.mkRef none

private def envFlag (name : String) : IO Bool := do
  match ← IO.getEnv name with
  | some v => return v != "" && v != "0"
  | none => return false

/-- On-disk key-check caching is unconditionally disabled (`true`). If `IX_KEY_CHECK_CACHE` is set
to a non-empty value other than `0`, logs a warning to stderr and still returns `true` so the real
Lean key check always runs. -/
def keyCheckCacheDisabled : IO Bool := do
  if ← envFlag "IX_KEY_CHECK_CACHE" then
    IO.eprintln "warning: IX_KEY_CHECK_CACHE is disabled; disk key-check caching cannot skip \
      Lean key checks; running the check"
  return true

/-- **Run a key check without skipping via disk cache.** On-disk caching is unconditionally
disabled (`keyCheckCacheDisabled`), so `run` always executes and nothing is read from or written to
`dir`. `dir` and `r` are retained in the signature for caller compatibility. -/
def cachedKeyCheck (dir : System.FilePath) (r : KeyCheckRecord) (run : IO Bool) : IO Bool := do
  let _ := (dir, r)
  let _ ← keyCheckCacheDisabled
  run

/-- The batch key check whose answers the cache holds. Change it whenever the check's answers
may change, so that older entries are no longer read. -/
def fixedCheckVersion : String := "key-checks/4"

/-- The cache record of a batch key check. The check reads the claim length, the key bytes and the
program source (its FRI profile is the one the key names); the claim length is recorded as the
profile. -/
def fixedRecord (claimLength : Nat) (key source : ByteArray) : KeyCheckRecord :=
  { check := fixedCheckVersion, mode := "batch", profile := s!"claim-length {claimLength}",
    keyDigest := toString (Address.blake3 key), inputDigest := toString (Address.blake3 source) }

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
`claimLength` (`Ix.Cert.MultiStark.ConsumerKeyCheck.consumerKeyCheck`). A pass is deduplicated only
within the current process (`fixedCheckedRef`); on-disk caching is disabled (`cachedKeyCheck`
always executes the checker). Throws when the check fails or this program has none. -/
def checkFixed (label : String) (claimLength : Nat) (key : ByteArray) (source : IO ByteArray) :
    IO Unit := do
  unless (← modeRef.get) == .lean do return
  let some check ← fixedCheckerRef.get
    | throw (IO.userError s!"{label}: this program has no Lean key check; \
        run `ix dev verify --{rustFlag}` to verify with the Rust verifier alone")
  let src ← source
  if (← fixedCheckedRef.get).any (fun (n, k, s) => n == claimLength && k == key && s == src) then
    return
  let ok ← cachedKeyCheck ("" : System.FilePath) (fixedRecord claimLength key src)
    (IO.lazyPure fun _ => check claimLength key src)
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

/-- What `ix verify` prints after the strict Lean outer verifier and the Lean key check accepted a
transparent outer proof that the Rust verifier accepted first. -/
def outerLeanNotice : String :=
  "  note: OuterCompact.outerAcceptsStrict accepted the outer proof. \
  Single-verifier classical byte-ROM soundness is bounded at 124 bits of hashing work by \
  Ix.Cert.MultiStark.OuterCompiled.outerVerify_strict_sound_bits_124 (live fixed traces) and \
  Ix.Cert.MultiStark.OuterCompiled.outerVerify_strict_sound_pinnedVk_bits_124 (under offline \
  fixed-root hypotheses when fixed traces are omitted and only outerKeyChecksPinnedVk runs). \
  Refine.EndToEnd.CompiledIxVMOuterE2E also requires checkLinked, clock checks, an accepted inner \
  witness tree, dependency acyclicity and ChildKnowledgeAfter (composition across hops not yet \
  proved; no aggregate bit level). No inner tree was extracted."

/-- Scope of strict hiding outer verification (0.5 ZK-in-progress warning, matching
`StarkShrinker.zkInProgressBanner` inline to avoid an import cycle). -/
def outerZkNotice : String :=
  "  WARNING: IN PROGRESS (0.5) — Protocol v6-zk (--mode stark-zk) is NOT certified end to end and \
  makes NO privacy/hiding claim. Only single-verifier classical byte-ROM soundness (123.7 bits, \
  assuming offline fixed-root facts on 4-hop pinned keys) is proved. No hiding proof exists for \
  the shipped Rust/CUDA prover; CertiFRI's HVZK theorem covers only a Lean model prover on the \
  lb4/q55 preset (logTraceHeight >= 10 unconditionally; >= 9 only under g-closed query sets). \
  OuterCompact.outerAcceptsStrict accepted the hiding outer proof \
  (Ix.Cert.MultiStark.OuterCompiled.outerVerify_zk_strict_sound_fixedBytes_bits_123_7 on live \
  fixed traces; the strict pinned-VK counterpart of \
  OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7 in OuterZkSound.lean when fixed traces are \
  omitted). Refine.EndToEnd.CompiledIxVMOuterE2E also requires checkLinked, clock checks, an \
  accepted inner witness tree, dependency acyclicity and ChildKnowledgeAfter (composition across \
  hops not yet proved; no aggregate bit level). No inner tree was extracted."

/-- What `ix dev verify --dev-keys` prints after the Lean verifier checked an outer proof under an
unpinned development key, withholding the production 124/123.7-bit theorem notice. -/
def outerDevKeysNotice : String :=
  "  WARNING: --dev-keys outer proof checked structurally in Lean \
  (non-production, unpinned outer key; no production soundness theorem covers it)"

/-- Select the post-verification outer-proof notice for the active verifier mode, ZK flag, and
`--dev-keys` flag. Withholds the production 124/123.7-bit notices under `--dev-keys` and
`--rust-verifier`. -/
def outerNoticeFor (mode : Mode) (zk devKeys : Bool) : String :=
  if mode != .lean then rustOnlyNotice
  else if devKeys then outerDevKeysNotice
  else if zk then outerZkNotice
  else outerLeanNotice

/-- The pinned-VK structural outer key check (`OuterCompact.outerKeyChecksPinnedVk`), used when
fixed-trace bytes are omitted at verify time for a pinned outer VK. -/
abbrev OuterPinnedKeyChecker := Bool → String → ByteArray → Bool

initialize outerPinnedKeyCheckerRef : IO.Ref (Option OuterPinnedKeyChecker) ← IO.mkRef none

/-- Install the pinned-VK structural outer key check this program runs when `fixed` is empty. -/
def installOuterPinnedKey (c : OuterPinnedKeyChecker) : IO Unit :=
  outerPinnedKeyCheckerRef.set (some c)

/-- Record schema/version tag for a live-`fixed` outer key check (`OuterCompact.outerKeyChecks`),
distinct from `outerPinnedKeyCheckVersion` and from earlier unsplit versions. -/
def outerKeyCheckVersion : String := "outer-key-checks/4/fixed"

/-- Record schema/version tag for a pinned-VK structural outer key check
(`OuterCompact.outerKeyChecksPinnedVk`), distinct from `outerKeyCheckVersion` so live-fixed and
pinned-VK outer checks can never share a record entry. -/
def outerPinnedKeyCheckVersion : String := "outer-key-checks/4/pinned-vk"

/-- The record of an outer key check, kept distinct between live-fixed and pinned-VK checks
(`pinnedVk` defaults to `fixed.isEmpty`) via both `check` version tag and `mode` suffix so the two
can never share an entry or rendered path, even when `fixed` is empty. -/
def outerRecord (zk : Bool) (profile : String) (key fixed : ByteArray)
    (pinnedVk : Bool := fixed.isEmpty) : KeyCheckRecord :=
  let kind := if pinnedVk then "pinned-vk" else "fixed"
  let baseMode := if zk then "zk" else "transparent"
  { check := if pinnedVk then outerPinnedKeyCheckVersion else outerKeyCheckVersion
    mode := s!"{baseMode}-{kind}", profile
    keyDigest := toString (Address.blake3 key), inputDigest := toString (Address.blake3 fixed) }

/-- **Decide acceptance of an outer proof** in `Mode.lean`, after the Rust verifier accepted it:
the outer claim must carry the inner key and statement digests `ix verify` computed
(`innerVk`, `stmt`), the Lean outer verifier must accept the inputs the Rust verifier read, and
the outer key must pass the Lean key check on the outer fixed traces in this mode and profile, or
the pinned-VK structural key check when `fixed` is empty and a pinned-VK checker is installed
(always executed; on-disk caching is disabled). A check that fails or cannot run throws, naming
`label`. -/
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
          check; run `ix dev verify --{rustFlag}` to verify with the Rust verifier alone")
    unless claimCheck tilingMeta claims innerVk stmt do
      throw (IO.userError s!"{label}: the lean-tiling2-v1 outer claim does not match the pinned \
        claim shape and chained inner digests ix verify computed")
  | none =>
    match expectedWideEntry? with
    | some expectedEntry =>
      let some wideCheck ← outerClaimWideCheckerRef.get
        | throw (IO.userError s!"{label}: this program has no Lean entry-pinned wide outer claim \
            check; run `ix dev verify --{rustFlag}` to verify with the Rust verifier alone")
      unless wideCheck expectedEntry claims innerVk stmt do
        throw (IO.userError s!"{label}: the wide outer claim does not match expected entry index \
          {expectedEntry} and the inner key and statement digests ix verify computed")
    | none =>
      throw (IO.userError s!"{label}: refusing outer proof without pinned lean-tiling2-v1 metadata \
        or expected wide entry index (legacy unpinned outerClaimOkCompat fallback removed, IX-81)")
  let some check ← outerCheckerRef.get
    | throw (IO.userError s!"{label}: this program has no Lean outer verifier; \
        run `ix dev verify --{rustFlag}` to verify with the Rust verifier alone")
  let ok ← IO.lazyPure fun _ => check zk profile key claims proof
  unless ok do
    throw (IO.userError s!"{label}: verifier disagreement: the Lean outer verifier rejects the \
      proof, which the Rust verifier accepts")
  let (usedPinnedVk, keyCheckFn) : Bool × IO Bool ←
    if fixed.isEmpty then do
      match ← outerPinnedKeyCheckerRef.get with
      | some pinnedCheck => pure (true, IO.lazyPure fun _ => pinnedCheck zk profile key)
      | none =>
        let some keyCheck ← outerKeyCheckerRef.get
          | throw (IO.userError s!"{label}: this program has no Lean outer key check; \
              run `ix dev verify --{rustFlag}` to verify with the Rust verifier alone")
        pure (false, IO.lazyPure fun _ => keyCheck zk profile key fixed)
    else do
      let some keyCheck ← outerKeyCheckerRef.get
        | throw (IO.userError s!"{label}: this program has no Lean outer key check; \
            run `ix dev verify --{rustFlag}` to verify with the Rust verifier alone")
      pure (false, IO.lazyPure fun _ => keyCheck zk profile key fixed)
  let ok ← cachedKeyCheck ("" : System.FilePath)
    (outerRecord zk profile key fixed (pinnedVk := usedPinnedVk)) keyCheckFn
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
        Endpoint 1 outer verifier; run `ix dev verify --{rustFlag}` to verify with the Rust verifier alone")
  unless ← IO.lazyPure fun _ => verify profile vkBytes rawClaimBytes proofBytes do
    throw (IO.userError s!"{label}: verifier disagreement: the Lean claim-binding {kind} \
      Endpoint 1 verifier (profile {profile}) rejects the outer key, raw claim, and proof")

end Ix.Cli.BatchVerifier

end
