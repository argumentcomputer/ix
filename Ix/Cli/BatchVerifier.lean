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
  Commands other than `ix verify` (the acceptance checks `ix prove` and
  `ix aggregate` run on proofs they produced) keep the Rust verifier
  (`Mode.internal`).

  A second, opt-in path (`checkProduction`): `ix verify --ixvm-vk <key>` /
  `--aggr-vk <key>` loads no program and calls no Rust code; the pure-Lean
  production verifier (`Ix.Cli.PureStarkVerifier`) and the Lean verifier
  above must both accept, and the key check on the program's fixed traces
  does not run (`productionNotice`).

  For shrunk outer (`IXSTARK6\0` v3) proofs, `checkOuter` validates the outer
  claim (`outerClaimOkCompat` for 1-hop wide / `CompressWrap`, or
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

/-- The mode of the running command: `Mode.internal` unless `ix verify` selects another
(`select`). -/
initialize modeRef : IO.Ref Mode ← IO.mkRef .internal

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

/-- What `ix verify` prints after an acceptance that only a Rust verifier decided. -/
def rustOnlyNotice : String :=
  "  note: a Rust verifier alone accepted this proof; no Lean soundness theorem covers it"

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
      64.0-bit QROM inner trace log-degree or preprocessed-height cap `≤ 2^23`)")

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
          pass --{rustFlag} to verify with the Rust verifier alone")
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

/-! ## The cache of passed key checks

A key check (`checkFixed`, `checkOuter`) is a pure function of its inputs, and on the IxVM,
aggregation and outer keys it costs seconds, so with the cache enabled a pass is recorded on disk
and not rerun. The cache is **off unless asked for** (`IX_KEY_CHECK_CACHE=1`): by default every
key check runs, and no file stands in for it.

**Trust model.** The cache is a local file tree under the user's home directory
(`~/.ix/cache/key-checks`, `~/.ix/cache/outer-key-checks`). It is an optimisation, not evidence:
anyone who can write it can make `ix verify` skip a key check, and with it the key hypothesis of
the soundness theorem the check discharges (`Pinned.ixVerify_hypotheses`,
`OuterCompact.outerVerify_hypotheses`, `OuterZkChecks.outerVerify_zk_hypotheses`). It is read and
written only when the environment variable `IX_KEY_CHECK_CACHE` is a non-empty value other than
`0` (or `cacheEnabledRef` says so); `IX_NO_KEY_CHECK_CACHE` (non-empty, not `0`) turns it off
whatever else is set.

**Keying.** An entry records every input the check's answer depends on (`KeyCheckRecord`): the
checker and its version, the mode (batch, transparent outer or hiding outer), the profile name,
and the BLAKE3 digests of the key bytes and of the remaining input bytes (program source or fixed
traces). Its file is named by all of them (`KeyCheckRecord.path`) and holds the record's rendering
(`KeyCheckRecord.render`); it counts as a pass only when its contents equal the rendering of the
record of the current inputs exactly. A missing, unreadable or differing entry means the check
runs. -/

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

/-- Whether the key-check cache is enabled in this process, when not from the environment
(`keyCheckCacheDisabled`); set by tests. -/
initialize cacheEnabledRef : IO.Ref (Option Bool) ← IO.mkRef none

private def envFlag (name : String) : IO Bool := do
  match ← IO.getEnv name with
  | some v => return v != "" && v != "0"
  | none => return false

/-- Whether the key-check cache is off: always under `IX_NO_KEY_CHECK_CACHE`; otherwise unless
`cacheEnabledRef` or `IX_KEY_CHECK_CACHE` enables it. Off by default, so no cache entry stands in
for a key check unless the user asked for that. -/
def keyCheckCacheDisabled : IO Bool := do
  if ← envFlag "IX_NO_KEY_CHECK_CACHE" then return true
  match ← cacheEnabledRef.get with
  | some enabled => return !enabled
  | none => return !(← envFlag "IX_KEY_CHECK_CACHE")

/-- **Run a key check through the cache** in directory `dir`: if the entry of `r` holds exactly
`r.render`, `run` is skipped and the answer is `true`; otherwise `run` decides, and a pass is
recorded (written to a temporary file and renamed, so that a reader sees a whole entry or none). -/
def cachedKeyCheck (dir : System.FilePath) (r : KeyCheckRecord) (run : IO Bool) : IO Bool := do
  let disabled ← keyCheckCacheDisabled
  let path := r.path dir
  let hit ← if disabled then pure false else
    try pure ((← IO.FS.readFile path) == r.render) catch _ => pure false
  if hit then return true
  let ok ← run
  if ok && !disabled then
    try
      if let some d := path.parent then IO.FS.createDirAll d
      let tmp := path.withExtension s!"tmp.{← IO.Process.getPID}"
      IO.FS.writeFile tmp r.render
      IO.FS.rename tmp path
    catch _ => pure ()
  return ok

/-- The batch key check whose answers the cache holds. Change it whenever the check's answers
may change, so that older entries are no longer read. -/
def fixedCheckVersion : String := "key-checks/4"

/-- The cache record of a batch key check. The check reads the claim length, the key bytes and the
program source (its FRI profile is the one the key names); the claim length is recorded as the
profile. -/
def fixedRecord (claimLength : Nat) (key source : ByteArray) : KeyCheckRecord :=
  { check := fixedCheckVersion, mode := "batch", profile := s!"claim-length {claimLength}",
    keyDigest := toString (Address.blake3 key), inputDigest := toString (Address.blake3 source) }

/-- **Check a key** in `Mode.lean` with CertiFRI's bundled key checker, on the fixed traces of
its program's fixed tables if it has any, the per-key bounds, and the consumer's claim length
`claimLength` (`Ix.Cert.MultiStark.ConsumerKeyCheck.consumerKeyCheck`). A pass is recorded for the
triple of claim length, key and program source, in this process (`fixedCheckedRef`) and in the
cache (`cachedKeyCheck` on `fixedRecord`), and not rerun for the same triple. Throws when the check
fails or this program has none. -/
def checkFixed (label : String) (claimLength : Nat) (key : ByteArray) (source : IO ByteArray) :
    IO Unit := do
  unless (← modeRef.get) == .lean do return
  let some check ← fixedCheckerRef.get
    | throw (IO.userError s!"{label}: this program has no Lean key check; \
        pass --{rustFlag} to verify with the Rust verifier alone")
  let src ← source
  if (← fixedCheckedRef.get).any (fun (n, k, s) => n == claimLength && k == key && s == src) then
    return
  let ok ← cachedKeyCheck (← keyCheckCacheDir "key-checks") (fixedRecord claimLength key src)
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

/-- The Lean claim check of an outer proof: the claims bytes, the inner aggregate key's digest and
the statement digest (`Ix.Cert.MultiStark.OuterCompact.outerClaimOk` + 1-hop `CompressWrap`
statement-root compatibility). -/
abbrev OuterClaimChecker := ByteArray → ByteArray → ByteArray → Bool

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

/-- The outer claim check this program runs, installed at startup (`installOuterClaim`). -/
initialize outerClaimCheckerRef : IO.Ref (Option OuterClaimChecker) ← IO.mkRef none

/-- Install the outer claim check this program runs. -/
def installOuterClaim (c : OuterClaimChecker) : IO Unit := outerClaimCheckerRef.set (some c)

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

/-- The Lean `64.0`-bit QROM outer verifier this program runs under `--qrom64`, installed at
startup (`installOuterQrom64`, `Ix.Cert.MultiStark.BatchLogDeg23.outerAcceptsStrictQrom64`). -/
initialize outerQrom64CheckerRef : IO.Ref (Option OuterChecker) ← IO.mkRef none

/-- Install the Lean `64.0`-bit QROM outer verifier (per-preset active trace log-degree caps:
`balanced ≤ 2^22/2^21`, `fast ≤ 2^24/2^23`, `compact ≤ 2^19/2^18`). -/
def installOuterQrom64 (c : OuterChecker) : IO Unit := outerQrom64CheckerRef.set (some c)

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
  "  note: CertiFRI's strict Lean verifier `OuterCompact.outerAcceptsStrict` \
  (`verifyCompactSingleBytes` with `rejectInactivePreprocessed := true`) accepted the outer \
  proof, and its Lean key check validated the outer key (when fixed-trace bytes are omitted for \
  a pinned outer VK, structural wire/bounds/preset/gate checks run live in Lean while the pinned \
  VK's `FixedKeygen.fixedRoot` is certified offline against the pinned digest). Proved level \
  (`--stark`): about 124 bits of hashing work in the random-oracle model for BLAKE3 for the outer \
  proof (`OuterCompact.outerVerify_sound`; \
  `CertiFri.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1{Balanced,UltraZk,Fast}\
  _checked_plain_field_base_bits_124`), composed constructively with compiled-IxVM aggregation at \
  123 bits classical byte-ROM (`Refine.EndToEnd.CompiledIxVMOuterE2E`, \
  `Refine.EndToEnd.ConstructiveMultiHopE2E`, `Refine.EndToEnd.CompressWrapMultiHopE2E`, \
  `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E`, `Refine.EndToEnd.CompiledIxVMDlcOuterE2E`, and \
  `Refine.Outer.verify_multi_stark_proof_narrow_*` for 1..8-hop `LeanTiling2V1` Options B/C with \
  pinned multi-arity intermediate hops) under dependency acyclicity `WellFounded Dep` and \
  `ChildKnowledgeAfter` in the claim-chained parallel shared-oracle model (verifying all \
  intermediate hops and the inner root together under one shared oracle; single-outermost-proof \
  recursive extraction is formalized separately under `CompiledIxVMOuterExtract` / Tier-3 \
  `ChildKnowledgeAfter`)"

/-- What `ix verify` prints after the Lean verifier and the Lean key check accepted a hiding outer
proof that the Rust verifier accepted first. -/
def outerZkNotice : String :=
  "  note: CertiFRI's strict Lean verifier `OuterCompact.outerAcceptsStrict` \
  (`verifyCompactZkBytes` with `rejectInactivePreprocessed := true`) accepted the hiding outer \
  proof, and its Lean key check validated the hiding outer key (when fixed-trace bytes are \
  omitted for a pinned outer VK, structural wire/bounds/preset/gate checks run live in Lean while \
  the pinned VK's `KeygenZk.fixedRootZk` is certified offline against the pinned digest). Proved \
  classical level (`--stark-zk`): up to 123.7 bits (123 bits simplified) in the random-oracle \
  model for BLAKE3 (`OuterCompact.outerVerify_zk_sound_bits_123_7` / \
  `outerVerify_zk_sound_pinnedVk_bits_123_7` / `outerVerify_zk_sound_bits_123`), composed \
  constructively with compiled-IxVM aggregation at 123 bits classical byte-ROM \
  (`Refine.EndToEnd.CompiledIxVMOuterE2E`, `Refine.EndToEnd.ConstructiveMultiHopE2E`, \
  `Refine.EndToEnd.CompressWrapMultiHopE2E`, `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E`, \
  `Refine.EndToEnd.CompiledIxVMDlcOuterE2E`; in multi-hop chains, intermediate hops are transparent \
  pinned multi-arity and `--stark-zk` applies only to the terminal hop) under `WellFounded Dep` \
  and `ChildKnowledgeAfter` in the claim-chained parallel shared-oracle model (single-outermost-\
  proof recursive extraction is Tier-3 `ChildKnowledgeAfter` / `CompiledIxVMOuterExtract`); no \
  hiding property is proved for the shipped Rust prover"

/-- What `ix verify --dev-keys` prints after the Lean verifier checked an outer proof under an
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

/-- The outer key check whose answers the cache holds, as `fixedCheckVersion` is for batch
keys. -/
def outerKeyCheckVersion : String := "outer-key-checks/3"

/-- The cache record of an outer key check. `outerKeyChecks zk profile key fixed` reads the mode
(hiding or not), the profile name (through `outerProfile` and `outerPreset`), the key bytes and
the fixed-trace bytes, and the record holds all four. -/
def outerRecord (zk : Bool) (profile : String) (key fixed : ByteArray) : KeyCheckRecord :=
  { check := outerKeyCheckVersion, mode := if zk then "zk" else "transparent", profile,
    keyDigest := toString (Address.blake3 key), inputDigest := toString (Address.blake3 fixed) }

/-- **Decide acceptance of an outer proof** in `Mode.lean`, after the Rust verifier accepted it:
the outer claim must carry the inner key and statement digests `ix verify` computed
(`innerVk`, `stmt`), the Lean outer verifier must accept the inputs the Rust verifier read, and
the outer key must pass the Lean key check on the outer fixed traces in this mode and profile
(through the cache, `cachedKeyCheck` on `outerRecord`), or the pinned-VK structural key check
when `fixed` is empty and a pinned-VK checker is installed. A check that fails or cannot run
throws, naming `label`. -/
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
          check; pass --{rustFlag} to verify with the Rust verifier alone")
    unless claimCheck tilingMeta claims innerVk stmt do
      throw (IO.userError s!"{label}: the lean-tiling2-v1 outer claim does not match the pinned \
        claim shape and chained inner digests ix verify computed")
  | none =>
    match expectedWideEntry? with
    | some expectedEntry =>
      let some wideCheck ← outerClaimWideCheckerRef.get
        | throw (IO.userError s!"{label}: this program has no Lean entry-pinned wide outer claim \
            check; pass --{rustFlag} to verify with the Rust verifier alone")
      unless wideCheck expectedEntry claims innerVk stmt do
        throw (IO.userError s!"{label}: the wide outer claim does not match expected entry index \
          {expectedEntry} and the inner key and statement digests ix verify computed")
    | none =>
      let some claimCheck ← outerClaimCheckerRef.get
        | throw (IO.userError s!"{label}: this program has no Lean outer claim check; \
            pass --{rustFlag} to verify with the Rust verifier alone")
      unless claimCheck claims innerVk stmt do
        throw (IO.userError s!"{label}: the outer claim does not carry the inner key and statement \
          digests ix verify computed")
  let some check ← outerCheckerRef.get
    | throw (IO.userError s!"{label}: this program has no Lean outer verifier; \
        pass --{rustFlag} to verify with the Rust verifier alone")
  let ok ← IO.lazyPure fun _ => check zk profile key claims proof
  unless ok do
    throw (IO.userError s!"{label}: verifier disagreement: the Lean outer verifier rejects the \
      proof, which the Rust verifier accepts")
  let keyCheckFn : IO Bool :=
    if fixed.isEmpty then do
      match ← outerPinnedKeyCheckerRef.get with
      | some pinnedCheck => IO.lazyPure fun _ => pinnedCheck zk profile key
      | none =>
        let some keyCheck ← outerKeyCheckerRef.get
          | throw (IO.userError s!"{label}: this program has no Lean outer key check; \
              pass --{rustFlag} to verify with the Rust verifier alone")
        IO.lazyPure fun _ => keyCheck zk profile key fixed
    else do
      let some keyCheck ← outerKeyCheckerRef.get
        | throw (IO.userError s!"{label}: this program has no Lean outer key check; \
            pass --{rustFlag} to verify with the Rust verifier alone")
      IO.lazyPure fun _ => keyCheck zk profile key fixed
  let ok ← cachedKeyCheck (← keyCheckCacheDir "outer-key-checks")
    (outerRecord zk profile key fixed) keyCheckFn
  unless ok do
    throw (IO.userError s!"{label}: the outer key fails CertiFRI's key checks for its \
      fixed traces")
  if ← qrom64Ref.get then
    throw (IO.userError s!"{label}: --{qrom64Flag} is not yet supported for recursive IXSTARK6 \
      shrunk STARK proofs (inner/intermediate hop trace log-degree caps are not certified \
      in-circuit yet; --{qrom64Flag} currently supports direct non-recursive IXAIUR2 batches \
      only)")

end Ix.Cli.BatchVerifier

end
