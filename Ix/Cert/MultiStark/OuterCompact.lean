import CertiFriP3.Compact
import CertiFriP3.CompactZk
import CertiFriP3.KeyChecks

/-! # The Lean verifier of Ix's outer (`IXSTARK6`) proofs (`Ix.Cert.MultiStark.OuterCompact`)

The Endpoint 1 shrinker ships one outer proof per envelope: a single multi-stark proof of the
recursive verifier's execution, under the single-proof transcript
(`System::verify_multiple_claims`) and an outer FRI profile, in the compact encoding of
`crates/stark-shrinker/src/compact_codec.rs`. CertiFRI's `Profile.verifyCompactSingleBytes`
(`CertiFriP3/Compact.lean`) and, for hiding proofs, `Profile.verifyCompactZkBytes`
(`CertiFriP3/CompactZk.lean`) decode those bytes and verify them under the single-proof
transcript. `outerAccepts` runs them under the profile of each outer FRI preset the shrinker
admits, so that `ix verify` decides acceptance of an outer proof with a Lean verifier.

The profile of a preset is `outerProfile`: the preset's FRI parameters, its Johnson list bound,
hiding or not, no pinning, and the bounds of one proof of one claim (`outerBounds`). The key, the
claim and the proof bytes are those the Rust verifier of the envelope read
(`Ix.Cli.StarkShrinker.OuterInputs`): the key is derived by the Rust shrinker from the pinned
recursive verifier package, and the claim from the envelope's statement.
The hiding key is in the layout of CertiFRI's `decodeZkKey` (`stark_key::try_to_bytes_zk`). -/

namespace Ix.Cert.MultiStark.OuterCompact

open CertiFri CertiFri.Stark

/-- The bounds of an outer proof: one proof of one claim of at most `64` field elements, no
messages. The verifier of one proof does not read the row budgets. -/
def outerBounds : BatchBounds where
  shards := 1
  claims := 1
  messages := 0
  len := 64
  rows := 0
  lookupRows := 0

/-- The profile of an outer FRI preset, by the name the shrinker gives it, hiding or not. -/
def outerProfile (zk : Bool) : String → Option Profile
  | "balanced" => some
    { fri := FriParams.compact400KBBalanced, bounds := outerBounds,
      listSize := Preset.balanced.listBound, zk }
  | "fast" => some
    { fri := FriParams.compact400KBFast, bounds := outerBounds,
      listSize := Preset.fast.listBound, zk }
  | "compact" => some
    { fri := FriParams.ultraCompact400KBZk, bounds := outerBounds,
      listSize := Preset.ultraZk.listBound, zk }
  | _ => none

/-- **The Lean acceptance of an outer proof**: under the profile of the named preset,
`Profile.verifyCompactSingleBytes` (transparent) or `Profile.verifyCompactZkBytes` (hiding)
accepts the compact proof bytes for the key and the claim. -/
def outerAccepts (zk : Bool) (profile : String) (key claims proof : ByteArray) : Bool :=
  match outerProfile zk profile with
  | some P =>
    if zk then P.verifyCompactZkBytes key claims proof
    else P.verifyCompactSingleBytes key claims proof
  | none => false

end Ix.Cert.MultiStark.OuterCompact
