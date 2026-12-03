/-
  Which verifier decides acceptance of an Aiur batch proof (an IxVM claim
  proof or an aggregation proof) in `ix verify`.

  The soundness statements of `Ix.Cert.MultiStark.PinnedSoundness` are about
  the Lean verifier `Ix.Cert.MultiStark.verifyBatchBytes` on the key, claims
  and proof bytes, under runnable hypotheses on the key. `ix verify` runs both
  (`Ix.Cert.MultiStark.Pinned.ixVerifyAccepts`) on every batch proof (`Mode.lean`):
  its answer decides, and the Rust verifier of the prover library runs as a
  cross-check; a proof is accepted only when both accept, and a disagreement
  is reported as one. `--rust-verifier` selects `Mode.rust`: the Rust
  verifier alone decides, and `ix verify` prints that no Lean theorem covers
  the acceptance (`rustOnlyNotice`).
  Commands other than `ix verify` (the acceptance checks `ix prove` and
  `ix aggregate` run on proofs they produced) keep the Rust verifier
  (`Mode.internal`).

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

/-- The mode of the running command: `Mode.internal` unless `ix verify` selects another
(`select`). -/
initialize modeRef : IO.Ref Mode ← IO.mkRef .internal

/-- Install the Lean verifier this program runs. -/
def install (v : Verifier) : IO Unit := verifierRef.set (some v)

/-- What `ix verify` prints after an acceptance that only a Rust verifier decided. -/
def rustOnlyNotice : String :=
  "  note: a Rust verifier alone accepted this proof; no Lean soundness theorem covers it"

/-- The flag that selects `Mode.rust` in `ix verify`. -/
def rustFlag : String := "rust-verifier"

/-- The mode `ix verify` runs in: `Mode.lean`, or `Mode.rust` under `--rust-verifier`. -/
def select (p : Cli.Parsed) : IO Unit :=
  modeRef.set (if p.hasFlag rustFlag then .rust else .lean)

/-- **Decide acceptance of a batch proof** of `claims` for `key`: in `Mode.lean`, the Lean
verifier on `key`, `claims` and the raw proof `proof` decides, and `rust` (the Rust verifier,
throwing on rejection) must agree; in `Mode.rust`, `rust` alone decides. Throws on rejection or
disagreement, naming `label`. -/
def check (label : String) (key claims proof : ByteArray) (rust : IO Unit) : IO Unit := do
  match ← modeRef.get with
  | .internal => rust
  | .rust =>
    rust
    IO.println rustOnlyNotice
  | .lean =>
    let some verify ← verifierRef.get
      | throw (IO.userError s!"{label}: this program has no Lean batch verifier; \
          pass --{rustFlag} to verify with the Rust verifier alone")
    let ok ← IO.lazyPure fun _ => verify key claims proof
    let rustError ← try rust; pure none catch e => pure (some (toString e))
    match ok, rustError with
    | true, none => pure ()
    | false, some e =>
      throw (IO.userError s!"{label}: the Lean verifier rejects the proof (the Rust verifier: {e})")
    | false, none =>
      throw (IO.userError s!"{label}: verifier disagreement: the Lean verifier rejects the \
        proof, which the Rust verifier accepts")
    | true, some e =>
      throw (IO.userError s!"{label}: verifier disagreement: the Rust verifier rejects the \
        proof ({e}), which the Lean verifier accepts")


/-- The Lean key check of `ix verify` (CertiFRI's bundled key checker on the fixed traces of the
key's program): the key bytes, then the program's source (`Ix.FormalProver.System.fixedSource`). -/
abbrev FixedChecker := ByteArray → ByteArray → Bool

/-- The key check this program runs, installed at startup (`installFixed`). -/
initialize fixedCheckerRef : IO.Ref (Option FixedChecker) ← IO.mkRef none

/-- The keys this process has checked. -/
initialize fixedCheckedRef : IO.Ref (Array ByteArray) ← IO.mkRef #[]

/-- Install the key check this program runs. -/
def installFixed (c : FixedChecker) : IO Unit := fixedCheckerRef.set (some c)

/-- The key check whose answers the cache holds. Change it whenever the check's answers
may change, so that older entries are no longer read. -/
def fixedCheckVersion : String := "key-checks/1"

/-- The record of a passed key check: `~/.ix/cache/key-checks/<key>/<source>`, by the
BLAKE3 digests of the key and of the program's fixed data. It is the local user's own record of
an earlier run, as the table-admission cache is, not evidence a proof carries. -/
def fixedCachePath (key source : ByteArray) : IO System.FilePath := do
  let home ← StoreIO.toIO Store.getHomeDir
  return home / ".ix" / "cache" / "key-checks" / toString (Address.blake3 key) /
    toString (Address.blake3 source)

/-- **Check a key** in `Mode.lean` with CertiFRI's bundled key checker, on the fixed traces of
its program's fixed tables if it has any (`Ix.Cert.MultiStark.FixedTables.programKeyCheck`). The
check costs seconds on the IxVM and aggregation keys, so a pass is recorded (`fixedCachePath`)
and not rerun for the same key and program, in this process or a later one. Throws when the
check fails or this program has none. -/
def checkFixed (label : String) (key : ByteArray) (source : IO ByteArray) : IO Unit := do
  unless (← modeRef.get) == .lean do return
  if (← fixedCheckedRef.get).contains key then return
  let some check ← fixedCheckerRef.get
    | throw (IO.userError s!"{label}: this program has no Lean key check; \
        pass --{rustFlag} to verify with the Rust verifier alone")
  let src ← source
  let path ← fixedCachePath key src
  let recorded ← try
      pure ((← IO.FS.readFile path).trimAscii.toString == fixedCheckVersion)
    catch _ => pure false
  unless recorded do
    let ok ← IO.lazyPure fun _ => check key src
    unless ok do
      throw (IO.userError s!"{label}: the key fails CertiFRI's key checks for its program's \
        fixed traces")
    try
      if let some dir := path.parent then IO.FS.createDirAll dir
      let tmp := path.withExtension s!"tmp.{← IO.Process.getPID}"
      IO.FS.writeFile tmp s!"{fixedCheckVersion}\n"
      IO.FS.rename tmp path
    catch _ => pure ()
  fixedCheckedRef.modify (·.push key)

/-- The Lean verifier of an outer (`IXSTARK6\0` v3) proof: hiding or not, the outer FRI profile's
name, the outer key, the expected claim and the compact proof bytes
(`Ix.Cert.MultiStark.OuterCompact.outerAccepts`). -/
abbrev OuterChecker := Bool → String → ByteArray → ByteArray → ByteArray → Bool

/-- The Lean claim check of an outer proof: the claims bytes, the inner aggregate key's digest and
the statement digest (`Ix.Cert.MultiStark.OuterCompact.outerClaimOk`). -/
abbrev OuterClaimChecker := ByteArray → ByteArray → ByteArray → Bool

/-- The outer claim check this program runs, installed at startup (`installOuterClaim`). -/
initialize outerClaimCheckerRef : IO.Ref (Option OuterClaimChecker) ← IO.mkRef none

/-- Install the outer claim check this program runs. -/
def installOuterClaim (c : OuterClaimChecker) : IO Unit := outerClaimCheckerRef.set (some c)

/-- The outer verifier this program runs, installed at startup (`installOuter`). -/
initialize outerCheckerRef : IO.Ref (Option OuterChecker) ← IO.mkRef none

/-- Install the outer verifier this program runs. -/
def installOuter (c : OuterChecker) : IO Unit := outerCheckerRef.set (some c)

/-- The Lean key check of an outer key: hiding or not, the outer FRI profile's name, the key
and the outer system's fixed traces (`Ix.Cert.MultiStark.OuterCompact.outerKeyCheck`). -/
abbrev OuterKeyChecker := Bool → String → ByteArray → ByteArray → Bool

/-- The outer key check this program runs, installed at startup (`installOuterKey`). -/
initialize outerKeyCheckerRef : IO.Ref (Option OuterKeyChecker) ← IO.mkRef none

/-- Install the outer key check this program runs. -/
def installOuterKey (c : OuterKeyChecker) : IO Unit := outerKeyCheckerRef.set (some c)

/-- What `ix verify` prints after the Lean verifier and the Lean key check accepted a transparent
outer proof that the Rust verifier accepted first. -/
def outerLeanNotice : String :=
  "  note: CertiFRI's Lean verifier `verifyCompactSingleBytes` accepted the outer proof, and \
  its bundled key checker the outer key and fixed traces the Rust shrinker derived from the \
  pinned package"

/-- What `ix verify` prints after the Lean verifier and the Lean key check accepted a hiding outer
proof that the Rust verifier accepted first. -/
def outerZkNotice : String :=
  "  note: CertiFRI's Lean verifier `verifyCompactZkBytes` accepted the outer proof, and its \
  bundled checker of hiding keys the outer key and fixed traces the Rust shrinker derived from the \
  pinned package"

/-- The version the cache of passed outer key checks records, as `fixedCheckVersion` does for
batch keys. -/
def outerKeyCheckVersion : String := "outer-key-checks/2"

/-- **Decide acceptance of an outer proof** in `Mode.lean`, after the Rust verifier accepted it:
the outer claim must carry the inner key and statement digests `ix verify` computed
(`innerVk`, `stmt`), the Lean outer verifier must accept the inputs the Rust verifier read, and for
the outer key must pass the Lean key check on the outer fixed traces, hiding or not
(recorded under `~/.ix/cache/outer-key-checks/<key>/<fixed traces>` by BLAKE3 digest, not
rerun). A check that fails or cannot run throws, naming `label`. -/
def checkOuter (label : String) (zk : Bool) (profile : String)
    (key claims proof fixed innerVk stmt : ByteArray) : IO Unit := do
  unless (← modeRef.get) == .lean do return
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
  let some keyCheck ← outerKeyCheckerRef.get
    | throw (IO.userError s!"{label}: this program has no Lean outer key check; \
        pass --{rustFlag} to verify with the Rust verifier alone")
  let home ← StoreIO.toIO Store.getHomeDir
  let path := home / ".ix" / "cache" / "outer-key-checks" / toString (Address.blake3 key) /
    toString (Address.blake3 fixed)
  let recorded ← try
      pure ((← IO.FS.readFile path).trimAscii.toString == outerKeyCheckVersion)
    catch _ => pure false
  unless recorded do
    let ok ← IO.lazyPure fun _ => keyCheck zk profile key fixed
    unless ok do
      throw (IO.userError s!"{label}: the outer key fails CertiFRI's key checks for its \
        fixed traces")
    try
      if let some dir := path.parent then IO.FS.createDirAll dir
      let tmp := path.withExtension s!"tmp.{← IO.Process.getPID}"
      IO.FS.writeFile tmp s!"{outerKeyCheckVersion}\n"
      IO.FS.rename tmp path
    catch _ => pure ()

end Ix.Cli.BatchVerifier

end
