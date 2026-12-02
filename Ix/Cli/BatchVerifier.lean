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


/-- The Lean check of a key's fixed traces against the fixed data of its program: the key
bytes, then the program's source (`Ix.FormalProver.System.fixedSource`). -/
abbrev FixedChecker := ByteArray → ByteArray → Bool

/-- The fixed-trace check this program runs, installed at startup (`installFixed`). -/
initialize fixedCheckerRef : IO.Ref (Option FixedChecker) ← IO.mkRef none

/-- The keys whose fixed traces this process has checked. -/
initialize fixedCheckedRef : IO.Ref (Array ByteArray) ← IO.mkRef #[]

/-- Install the fixed-trace check this program runs. -/
def installFixed (c : FixedChecker) : IO Unit := fixedCheckerRef.set (some c)

/-- The fixed-trace check whose answers the cache holds. Change it whenever the check's answers
may change, so that older entries are no longer read. -/
def fixedCheckVersion : String := "fixed-traces/1"

/-- The record of a passed fixed-trace check: `~/.ix/cache/fixed-traces/<key>/<source>`, by the
BLAKE3 digests of the key and of the program's fixed data. It is the local user's own record of
an earlier run, as the table-admission cache is, not evidence a proof carries. -/
def fixedCachePath (key source : ByteArray) : IO System.FilePath := do
  let home ← StoreIO.toIO Store.getHomeDir
  return home / ".ix" / "cache" / "fixed-traces" / toString (Address.blake3 key) /
    toString (Address.blake3 source)

/-- **Check a key's fixed traces** in `Mode.lean`: the key commits to the fixed traces of its
program's fixed tables, or has none (`Ix.Cert.MultiStark.FixedTables.programFixedCheck`). The
check costs seconds on the IxVM and aggregation keys, so a pass is recorded (`fixedCachePath`)
and not rerun for the same key and program, in this process or a later one. Throws when the
check fails or this program has none. -/
def checkFixed (label : String) (key : ByteArray) (source : IO ByteArray) : IO Unit := do
  unless (← modeRef.get) == .lean do return
  if (← fixedCheckedRef.get).contains key then return
  let some check ← fixedCheckerRef.get
    | throw (IO.userError s!"{label}: this program has no Lean fixed-trace check; \
        pass --{rustFlag} to verify with the Rust verifier alone")
  let src ← source
  let path ← fixedCachePath key src
  let recorded ← try
      pure ((← IO.FS.readFile path).trimAscii.toString == fixedCheckVersion)
    catch _ => pure false
  unless recorded do
    let ok ← IO.lazyPure fun _ => check key src
    unless ok do
      throw (IO.userError s!"{label}: the key does not commit to the fixed traces of its program")
    try
      if let some dir := path.parent then IO.FS.createDirAll dir
      let tmp := path.withExtension s!"tmp.{← IO.Process.getPID}"
      IO.FS.writeFile tmp s!"{fixedCheckVersion}\n"
      IO.FS.rename tmp path
    catch _ => pure ()
  fixedCheckedRef.modify (·.push key)

end Ix.Cli.BatchVerifier

end
