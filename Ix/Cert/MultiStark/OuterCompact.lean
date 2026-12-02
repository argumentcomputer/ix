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
admits, so that `ix verify` decides acceptance of an outer proof with a Lean verifier. This file
and `OuterChecks` state what an accepted proof gives (`outerVerify_hypotheses`,
`outerVerify_compact_hypotheses`); no soundness statement about the outer proof is made here.

The profile of a preset is `outerProfile`: the preset's FRI parameters, its Johnson list bound,
hiding or not, no pinning, and the bounds of one proof of one claim (`outerBounds`). The key, the
claim and the proof bytes are those the Rust verifier of the envelope read
(`Ix.Cli.StarkShrinker.OuterInputs`): the key is derived by the Rust shrinker from the pinned
recursive verifier package, and the claim from the envelope's statement; `ix verify` recomputes the
claim's public arguments from its own digests (`outerClaimOk`).
The hiding key is in the layout of CertiFRI's `decodeZkKey` (`stark_key::try_to_bytes_zk`). -/

set_option autoImplicit false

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

/-! ## The claim of an outer proof -/

/-- The eight little-endian `u32` words of a 32-byte digest, as `stark_shrinker::digest_to_vals`
reads them. -/
def digestWords (d : ByteArray) : List Nat :=
  (List.range 8).map fun i =>
    (List.range 4).foldr (fun j acc => acc * 256 + (d.get! (4 * i + j)).toNat) 0

/-- **The claim check of an outer proof**: the claims decode to one claim whose public arguments,
words `2` to `17`, are the words of the inner aggregate key's digest `innerVk` and of the
statement digest `stmt` (`stark_shrinker::public_args`), both 32 bytes. Words `0` and `1` (the
`CALL` channel and the entry function's index) and a depth word after the arguments, if the claim
has one, are the outer program's, which the shrinker key digest commits to; they are not
recomputed here. -/
def outerClaimOk (claims innerVk stmt : ByteArray) : Bool :=
  innerVk.size == 32 && stmt.size == 32 &&
    match CertiFri.P3.Wire.decodeClaims claims with
    | some #[c] =>
      (c.size == 18 || c.size == 19) &&
        ((c.extract 2 18).toList.map fun x => x.val.toNat) ==
          digestWords innerVk ++ digestWords stmt
    | _ => false

/-! ## The key check of an outer key -/

open CertiFri.P3 CertiFri.P3.Wire

/-- The preset of the bundled key checkers an outer FRI preset is proved at. -/
def outerPreset : String → Option Preset
  | "balanced" => some .balanced
  | "fast" => some .fast
  | "compact" => some .ultraZk
  | _ => none

/-- The `u32` at byte `pos`, little-endian. -/
private def readU32 (b : ByteArray) (pos : Nat) : Option Nat :=
  if pos + 4 ≤ b.size then
    some ((List.range 4).foldr (fun i acc => acc * 256 + (b.get! (pos + i)).toNat) 0)
  else none

/-- The `u64` at byte `pos`, little-endian. -/
private def readU64 (b : ByteArray) (pos : Nat) : Option Nat :=
  if pos + 8 ≤ b.size then
    some ((List.range 8).foldr (fun i acc => acc * 256 + (b.get! (pos + i)).toNat) 0)
  else none

/-- The rows of one fixed trace from byte `pos`: `rows` rows of `width` canonical values. -/
private def readRows (b : ByteArray) (rows width : Nat) (pos : Nat) :
    Option (Array (Array Goldilocks) × Nat) := do
  let mut out : Array (Array Goldilocks) := Array.mkEmpty rows
  let mut p := pos
  for _ in [0:rows] do
    let mut row : Array Goldilocks := Array.mkEmpty width
    for _ in [0:width] do
      let v ← readU64 b p
      if Goldilocks.order ≤ v then none
      row := row.push (Goldilocks.ofNat v)
      p := p + 8
    out := out.push row
  return (out, p)

/-- **The fixed traces of an outer system** from their bytes (`stark_shrinker::fixed_trace_bytes`):
the circuit count, then per circuit its row count, its width and its rows of canonical values. -/
def fixedTraceOfBytes (b : ByteArray) : Option (FixedKeygen.FixedTrace Goldilocks) := do
  let n ← readU32 b 0
  let mut T : FixedKeygen.FixedTrace Goldilocks := Array.mkEmpty n
  let mut p := 4
  for _ in [0:n] do
    let rows ← readU32 b p
    let width ← readU32 b (p + 4)
    let (t, p') ← readRows b rows width (p + 8)
    T := T.push t
    p := p'
  if p != b.size then none
  return T

/-- **The key check of an outer key**: CertiFRI's bundled checker of the one-shard theorems
under the profile of the named preset, with balance in the field and plain constraints:
`Profile.keyChecksOneShardImported` on the key bytes and the outer system's fixed traces, which
recomputes the key's root from them, or `keyChecksOneShardNoFixed` for a key without a commitment
to fixed traces. Hiding keys fail it; theirs is
`outerZkKeyCheck` (`OuterZkCompact`). -/
def outerKeyCheck (zk : Bool) (profile : String) (key fixed : ByteArray) : Bool :=
  !zk &&
    match outerProfile false profile, outerPreset profile, decodeKey key with
    | some P, some pre, some k =>
      if k.preprocessedCommit.isNone then P.keyChecksOneShardNoFixed pre k true
      else
        match fixedTraceOfBytes fixed with
        | some T => P.keyChecksOneShardImported pre key T false true
        | none => false
    | _, _, _ => false

/-- **What `ix verify` establishes of a transparent outer proof**: when the Lean verifier accepts
it (`outerAccepts`) and the outer key passes `outerKeyCheck`, the profile is that of a preset,
`Profile.verifyCompactSingleBytes` accepts, and CertiFRI's bundled checker returns `true` on the
key, either `keyChecksOneShardImported` on the fixed traces the Rust shrinker handed over or
`keyChecksOneShardNoFixed`. CertiFRI's `keyChecksOneShardImported_spec` turns the checker into the
key hypotheses of its compact single-proof theorems. -/
theorem outerVerify_hypotheses {profile : String} {key claims proof fixed : ByteArray}
    (h : outerAccepts false profile key claims proof = true)
    (hk : outerKeyCheck false profile key fixed = true) :
    ∃ P pre k, outerProfile false profile = some P ∧ outerPreset profile = some pre ∧
      decodeKey key = some k ∧ P.verifyCompactSingleBytes key claims proof = true ∧
      (P.keyChecksOneShardNoFixed pre k true = true ∨
        ∃ T, fixedTraceOfBytes fixed = some T ∧
          P.keyChecksOneShardImported pre key T false true = true) := by
  unfold outerAccepts at h
  unfold outerKeyCheck at hk
  simp only [Bool.not_false, Bool.true_and] at hk
  cases hP : outerProfile false profile with
  | none => simp [hP] at h
  | some P =>
    simp only [hP, Bool.false_eq_true, ↓reduceIte] at h
    cases hpre : outerPreset profile with
    | none => simp [hP, hpre] at hk
    | some pre =>
      cases hd : decodeKey key with
      | none => simp [hP, hpre, hd] at hk
      | some k =>
        simp only [hP, hpre, hd] at hk
        refine ⟨P, pre, k, rfl, rfl, rfl, h, ?_⟩
        split at hk
        · exact Or.inl hk
        · cases hT : fixedTraceOfBytes fixed with
          | none => simp [hT] at hk
          | some T =>
            simp only [hT] at hk
            exact Or.inr ⟨T, rfl, hk⟩

end Ix.Cert.MultiStark.OuterCompact
