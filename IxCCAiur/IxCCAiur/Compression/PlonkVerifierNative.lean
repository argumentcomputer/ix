import IxCCAiur.Compression.PlonkVerifier

/-! # Native `IXNPPR01` proof bytes for the Lean PLONK verifier

`ix verify` and `l3_verifier.rs` hand the terminal verifier the native proof bytes
(`NativeProof::to_native_bytes`, `plonk/native/prover.rs`):

* the magic `"IXNPPR01"`, the curve tag `1` (BN254), the BSB22 commitment count `k` as a
  little-endian `u32` (at most 16);
* `L R O Z H0 H1 H2`, the `k` BSB22 commitments, `W_ζ`, `W_ωζ`, each an arkworks compressed `G1`
  point (32 bytes: `x` little-endian, bit 255 set when `y > −y`, bit 254 set for infinity);
* the `6 + k` claimed evaluations and `Z(ωζ)`, each 32 bytes little-endian below `r`;
* no trailing bytes.

`read_g1_compressed_for` (`kzg/curve.rs`) decompresses with arkworks and rejects any input whose
re-encoding differs, so exactly one byte string encodes each point. `decodeG1Compressed` does the
same: it recovers `y` as the square root `(x³ + 3)^((p+1)/4)` (valid since `p ≡ 3 mod 4`), checks
it, picks the root the flag selects, and requires `g1Compressed` of the result to equal the input.
`decodeG1Compressed_sound` records that an accepted encoding is the canonical encoding of the
decoded point.

`verifyNative` is `verify_native_bytes`: decode, then `verifyCore` with the `claimed[0]`
comparison (`checkLin = true`); `verifyNative_sound` gives the verification equations for the
decoded proof, and `verifyNativeStatement` takes the 32-byte statement digest as `l3_verifier.rs`
does.
-/

namespace IxCCAiur.Compression.PlonkVerifier

open PlonkTranscript

/-- Little-endian value of a byte list. -/
def leVal (bs : List UInt8) : Nat := beVal bs.reverse

/-- `"IXNPPR01"`. -/
def proofMagic : List UInt8 := [0x49, 0x58, 0x4e, 0x50, 0x50, 0x52, 0x30, 0x31]

/-- Candidate square root in `𝔽_p` for `p ≡ 3 (mod 4)`. -/
def fqSqrtCand (a : Nat) : Nat := KzgWire.fqPowMod bn254P a ((bn254P + 1) / 4)

/-- arkworks `deserialize_compressed` for BN254 `G1`: decompression and the curve check. -/
def decodeG1Cand (bs : List UInt8) : Option Pt :=
  let v := leVal bs
  let flags := v / 2 ^ 254
  let x := v % 2 ^ 254
  if flags = 1 then some default
  else if flags = 3 then none
  else if x < bn254P then
    let rhs := (x * x % bn254P * x + 3) % bn254P
    let y0 := fqSqrtCand rhs
    if y0 * y0 % bn254P = rhs then
      let yNeg := (bn254P - y0) % bn254P
      let big := if yNeg < y0 then y0 else yNeg
      let small := if yNeg < y0 then yNeg else y0
      mkPt (some (x, if flags = 2 then big else small))
    else none
  else none

/-- Decompression with the canonical re-encoding check of `read_g1_compressed_for`. -/
def decodeG1Compressed (bs : List UInt8) : Option Pt :=
  if bs.length ≠ 32 then none
  else
    match decodeG1Cand bs with
    | some P => if g1Compressed P = bs then some P else none
    | none => none

theorem decodeG1Compressed_sound {bs : List UInt8} {P : Pt} (h : decodeG1Compressed bs = some P) :
    g1Compressed P = bs := by
  unfold decodeG1Compressed at h
  split_ifs at h
  cases hc : decodeG1Cand bs with
  | none => rw [hc] at h; exact absurd h (by simp)
  | some Q =>
    rw [hc] at h
    simp only at h
    split_ifs at h with hq
    cases h
    exact hq

/-- arkworks compressed `Fr`: 32 bytes little-endian, strictly below `r`. -/
def decodeFrLe (bs : List UInt8) : Option Fr :=
  if bs.length ≠ 32 then none
  else if h : leVal bs < bn254R then some ⟨leVal bs, h⟩ else none

/-- `NativeProof::from_native_bytes` for BN254. -/
def decodeNativeProof (bs : List UInt8) : Option Pf := do
  if bs.length < 13 then none
  if bs.take 8 ≠ proofMagic then none
  if bs.getD 8 0 ≠ 1 then none
  let k := leVal (slice bs 9 4)
  if 16 < k then none
  if bs.length ≠ 13 + 32 * (9 + k) + 32 * (7 + k) then none
  let g (i : Nat) := decodeG1Compressed (slice bs (13 + 32 * i) 32)
  let f (i : Nat) := decodeFrLe (slice bs (13 + 32 * (9 + k) + 32 * i) 32)
  let lCom ← g 0
  let rCom ← g 1
  let oCom ← g 2
  let z ← g 3
  let h0 ← g 4
  let h1 ← g 5
  let h2 ← g 6
  let bsb ← (List.range k).mapM fun i => g (7 + i)
  let wZeta ← g (7 + k)
  let wZetaOmega ← g (8 + k)
  let claimed ← (List.range (6 + k)).mapM f
  let zShifted ← f (6 + k)
  return ⟨lCom, rCom, oCom, bsb, z, h0, h1, h2, claimed, zShifted, wZeta, wZetaOmega⟩

/-- `NativeProof::to_native_bytes` for BN254. -/
def encodeNativeProof (pf : Pf) : List UInt8 :=
  proofMagic ++ [1] ++ le 4 pf.bsb.length ++
    ([pf.lCom, pf.rCom, pf.oCom, pf.z, pf.h0, pf.h1, pf.h2] ++ pf.bsb ++
      [pf.wZeta, pf.wZetaOmega]).flatMap g1Compressed ++
    (pf.claimed ++ [pf.zShifted]).flatMap frLe

/-- `verify_native_bytes`: decode the native proof and verify it, including the comparison of
`claimed[0]` with the recomputed linearised evaluation. -/
def verifyNative (vk : Vk) (trusted : Vector UInt8 32) (proofBytes : List UInt8)
    (pub : List Fr) : Bool :=
  match decodeNativeProof proofBytes with
  | some pf => verifyCore vk trusted pub pf true
  | none => false

/-- The terminal verifier on native bytes: the public inputs are the two halves of the statement
digest. -/
def verifyNativeStatement (vk : Vk) (trusted : Vector UInt8 32) (proofBytes : List UInt8)
    (digest : List UInt8) : Bool :=
  verifyNative vk trusted proofBytes (statementPublicInputs digest)

/-- Acceptance of native bytes: they decode, and the decoded proof satisfies the verification
equations including the linearised-evaluation comparison. -/
theorem verifyNative_sound {vk : Vk} {trusted : Vector UInt8 32} {bytes : List UInt8}
    {pub : List Fr} (h : verifyNative vk trusted bytes pub = true) :
    ∃ pf, decodeNativeProof bytes = some pf ∧ VerifierEquations vk trusted pub pf true := by
  unfold verifyNative at h
  cases hd : decodeNativeProof bytes with
  | none => rw [hd] at h; simp at h
  | some pf => rw [hd] at h; exact ⟨pf, rfl, verifyCore_sound h⟩

end IxCCAiur.Compression.PlonkVerifier
