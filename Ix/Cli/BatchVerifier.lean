/-
  Which verifier decides acceptance of an Aiur batch proof (an IxVM claim
  proof or an aggregation proof) in `ix verify`.

  The soundness statements of `Ix.Cert.MultiStark.PinnedSoundness` are about
  the Lean verifier `Ix.Cert.MultiStark.verifyBatchBytes` on the key, claims
  and proof bytes. `ix verify` runs it on every batch proof (`Mode.lean`):
  its answer decides, and the Rust verifier of the prover library runs as a
  cross-check; a proof is accepted only when both accept, and a disagreement
  is reported as one. `--rust-verifier` selects `Mode.rust`: the Rust
  verifier alone decides, and no Lean statement covers the acceptance.
  Commands other than `ix verify` (the acceptance checks `ix prove` and
  `ix aggregate` run on proofs they produced) keep `Mode.rust`.

  The Lean verifier is outside the module system (`Ix.Cert.MultiStark`
  imports CertiFRI), so the command line receives it at startup (`install`,
  called by the `ix` executable's `Main` through `Ix.Cli.BatchVerifierLean`).
  In `Mode.lean`, a program that installs none refuses every batch proof.
-/
module
public import Cli

public section

namespace Ix.Cli.BatchVerifier

/-- A byte-level batch verifier: the verifying key, the serialized claims and the raw batch
proof. -/
abbrev Verifier := ByteArray → ByteArray → ByteArray → Bool

/-- Which verifier decides acceptance. -/
inductive Mode where
  /-- The Lean verifier decides; the Rust verifier must agree. -/
  | lean
  /-- The Rust verifier alone decides. -/
  | rust
  deriving BEq, Inhabited

/-- The Lean verifier this program runs, installed at startup (`install`). -/
initialize verifierRef : IO.Ref (Option Verifier) ← IO.mkRef none

/-- The mode of the running command: `Mode.rust` unless `ix verify` selects another
(`select`). -/
initialize modeRef : IO.Ref Mode ← IO.mkRef .rust

/-- Install the Lean verifier this program runs. -/
def install (v : Verifier) : IO Unit := verifierRef.set (some v)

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
  | .rust => rust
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

end Ix.Cli.BatchVerifier

end
