/-
  `Ix 1.0` `F9 20` / `F9 21` signature envelope codec
  (`[0xF9, 0x20|0x21, 0x00, 0x06] || sig[29792]`) with pure total
  `decode_encode` round-trip and fail-closed rejection proofs.

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`.
-/

module

public import Ix.TagRegistry
public import Ix.Crypto.BlackQuartz.Params

set_option autoImplicit false

@[expose] public section

namespace Ix.Crypto.BlackQuartz.Envelope

open Ix
open Ix.TagRegistry

/-- Outer envelope header byte length (`tag[2] || IxVersion[2]`). -/
def headerBytes : Nat := 4

/-- Exact envelope wire length (`4 + 29792 = 29796`). -/
def envelopeBytes : Nat := headerBytes + sigBytes

/-- Structured fail-closed decoding error for `BlackQuartz` envelopes. -/
inductive EnvelopeError where
  | truncatedHeader (available : Nat)
  | invalidTag (b0 b1 : UInt8)
  | invalidVersion (major minor : UInt8)
  | unexpectedAlgorithm (expected actual : Algorithm)
  | truncatedPayload (available : Nat)
  | trailingBytes (extra : Nat)
  deriving BEq, DecidableEq, Repr

/-- Exact `Ix.TagRegistry.ObjectTag` corresponding to `alg`. -/
def tagOf : Algorithm → ObjectTag
  | .blake2b256s => .slhDsaBlake2b256s
  | .shake256s   => .slhDsaShake256s

/-- Second tag byte (`0x20` for `BLAKE2b-256s`, `0x21` for `SHAKE-256s`). -/
def algByte : Algorithm → UInt8
  | .blake2b256s => 0x20
  | .shake256s   => 0x21

/-- Exact 4-byte envelope header `[0xF9, 0x20|0x21, 0x00, 0x06]`. -/
def header (alg : Algorithm) : ByteArray :=
  (((ByteArray.emptyWithCapacity 4).push 0xF9).push (algByte alg)).push
    IxVersion.current.major |>.push IxVersion.current.minor

theorem header_matches_tag_registry (alg : Algorithm) :
    (header alg).data.toList = (tagOf alg).wireBytes ++ IxVersion.current.toBytes.data.toList := by
  cases alg <;> decide

theorem header_size (alg : Algorithm) : (header alg).size = headerBytes := by
  cases alg <;> decide

/-- Encode `(alg, sig)` as `[0xF9, 0x20|0x21, 0x00, 0x06] || sig[29792]`, failing closed
if `sig.size ≠ 29792`. -/
def encode (alg : Algorithm) (sig : ByteArray) : Except EnvelopeError ByteArray :=
  if sig.size < sigBytes then
    .error (.truncatedPayload sig.size)
  else if sig.size > sigBytes then
    .error (.trailingBytes (sig.size - sigBytes))
  else
    .ok (header alg ++ sig)

/-- Decode any `BlackQuartz` envelope (`F9 20` or `F9 21`), failing closed on wrong tag,
wrong version, truncated header/payload, or trailing bytes. -/
def decode (bytes : ByteArray) : Except EnvelopeError (Algorithm × ByteArray) :=
  if h : bytes.size < headerBytes then
    .error (.truncatedHeader bytes.size)
  else
    let b0 := bytes[0]'(by unfold headerBytes at h; omega)
    let b1 := bytes[1]'(by unfold headerBytes at h; omega)
    let b2 := bytes[2]'(by unfold headerBytes at h; omega)
    let b3 := bytes[3]'(by unfold headerBytes at h; omega)
    let alg? : Option Algorithm :=
      if b0 == 0xF9 && b1 == 0x20 then some .blake2b256s
      else if b0 == 0xF9 && b1 == 0x21 then some .shake256s
      else none
    match alg? with
    | none => .error (.invalidTag b0 b1)
    | some alg =>
      if b2 != IxVersion.current.major || b3 != IxVersion.current.minor then
        .error (.invalidVersion b2 b3)
      else
        let payloadLen := bytes.size - headerBytes
        if payloadLen < sigBytes then
          .error (.truncatedPayload payloadLen)
        else if payloadLen > sigBytes then
          .error (.trailingBytes (payloadLen - sigBytes))
        else
          .ok (alg, bytes.extract headerBytes bytes.size)

/-- Decode a `BlackQuartz` envelope and enforce an expected algorithm tag. -/
def decodeFor (expected : Algorithm) (bytes : ByteArray) : Except EnvelopeError ByteArray := do
  let (actual, sig) ← decode bytes
  if actual != expected then
    throw (.unexpectedAlgorithm expected actual)
  return sig

/-! ## Pure Total Round-Trip & Fail-Closed Theorems -/

private theorem append_get_left (a b : ByteArray) (i : Nat) (hi : i < a.size) :
    (a ++ b)[i]'(by simp [ByteArray.size_append]; omega) = a[i]'hi := by
  exact ByteArray.getElem_append_left hi

private theorem header_get_0 (alg : Algorithm) :
    (header alg)[0]'(by rw [header_size]; decide) = 0xF9 := by
  cases alg <;> rfl

private theorem header_get_1 (alg : Algorithm) :
    (header alg)[1]'(by rw [header_size]; decide) = algByte alg := by
  cases alg <;> rfl

private theorem header_get_2 (alg : Algorithm) :
    (header alg)[2]'(by rw [header_size]; decide) = 0x00 := by
  cases alg <;> rfl

private theorem header_get_3 (alg : Algorithm) :
    (header alg)[3]'(by rw [header_size]; decide) = 0x06 := by
  cases alg <;> rfl

private theorem extract_append_right_full (a b : ByteArray) :
    (a ++ b).extract a.size (a.size + b.size) = b := by
  have hsz_ab : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have hsz_ex : ((a ++ b).extract a.size (a.size + b.size)).size = b.size := by
    rw [ByteArray.size_extract, hsz_ab]
    omega
  apply ByteArray.ext_getElem hsz_ex
  intro i hi1 hi2
  rw [ByteArray.getElem_extract]
  rw [ByteArray.getElem_append_right (by omega)]
  simp

private theorem header_append_bytes (alg : Algorithm) (p : ByteArray)
    (h0 : 0 < (header alg ++ p).size) (h1 : 1 < (header alg ++ p).size)
    (h2 : 2 < (header alg ++ p).size) (h3 : 3 < (header alg ++ p).size) :
    (header alg ++ p)[0]'h0 = 0xF9 ∧
    (header alg ++ p)[1]'h1 = algByte alg ∧
    (header alg ++ p)[2]'h2 = 0x00 ∧
    (header alg ++ p)[3]'h3 = 0x06 := by
  have hhsz : (header alg).size = 4 := header_size alg
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [append_get_left _ _ 0 (by omega)]; exact header_get_0 alg
  · rw [append_get_left _ _ 1 (by omega)]; exact header_get_1 alg
  · rw [append_get_left _ _ 2 (by omega)]; exact header_get_2 alg
  · rw [append_get_left _ _ 3 (by omega)]; exact header_get_3 alg

theorem decode_encode (alg : Algorithm) (sig : ByteArray) (wire : ByteArray)
    (henc : encode alg sig = .ok wire) :
    decode wire = .ok (alg, sig) := by
  unfold encode at henc
  split at henc
  · cases henc
  · split at henc
    · cases henc
    · next hnotlt hnotgt =>
      have hsz : sig.size = sigBytes := by omega
      simp only [Except.ok.injEq] at henc
      subst henc
      have hhsz : (header alg).size = 4 := header_size alg
      have htot : (header alg ++ sig).size = 4 + sigBytes := by
        rw [ByteArray.size_append, hhsz, hsz]
      have hnotshort : ¬ ((header alg ++ sig).size < headerBytes) := by
        unfold headerBytes; omega
      unfold decode
      rw [dite_eq_right hnotshort]
      obtain ⟨hb0, hb1, hb2, hb3⟩ :=
        header_append_bytes alg sig (by omega) (by omega) (by omega) (by omega)
      simp only [hb0, hb1, hb2, hb3]
      have hex : (header alg ++ sig).extract 4 (4 + sigBytes) = sig := by
        have h := extract_append_right_full (header alg) sig
        rwa [hhsz, hsz] at h
      cases alg <;>
        simp [algByte, IxVersion.current, IxVersion.MAJOR_CURRENT, IxVersion.MINOR_CURRENT, headerBytes, htot, hex]

theorem decodeFor_encode (alg : Algorithm) (sig wire : ByteArray)
    (henc : encode alg sig = .ok wire) :
    decodeFor alg wire = .ok sig := by
  unfold decodeFor
  rw [decode_encode alg sig wire henc]
  change (if (alg != alg) = true then Except.error (EnvelopeError.unexpectedAlgorithm alg alg) else Except.ok sig) = Except.ok sig
  cases alg <;> rfl

private theorem mk4_size (b0 b1 b2 b3 : UInt8) :
    (ByteArray.mk #[b0, b1, b2, b3]).size = 4 := rfl

theorem decode_rejects_wrong_tag (b0 b1 b2 b3 : UInt8) (rest : ByteArray)
    (hbad : ¬ ((b0 = 0xF9 ∧ b1 = 0x20) ∨ (b0 = 0xF9 ∧ b1 = 0x21))) :
    decode (ByteArray.mk #[b0, b1, b2, b3] ++ rest) = .error (.invalidTag b0 b1) := by
  have hsz4 : (ByteArray.mk #[b0, b1, b2, b3]).size = 4 := mk4_size b0 b1 b2 b3
  have hnotshort : ¬ ((ByteArray.mk #[b0, b1, b2, b3] ++ rest).size < headerBytes) := by
    rw [ByteArray.size_append, hsz4]; unfold headerBytes; omega
  unfold decode
  rw [dite_eq_right hnotshort]
  have h0 : (ByteArray.mk #[b0, b1, b2, b3] ++ rest)[0]'(by rw [ByteArray.size_append, hsz4]; omega) = b0 :=
    append_get_left _ _ 0 (by rw [hsz4]; omega)
  have h1 : (ByteArray.mk #[b0, b1, b2, b3] ++ rest)[1]'(by rw [ByteArray.size_append, hsz4]; omega) = b1 :=
    append_get_left _ _ 1 (by rw [hsz4]; omega)
  simp only [h0, h1]
  have hnone :
      (if (b0 == 0xF9 && b1 == 0x20) = true then some Algorithm.blake2b256s
       else if (b0 == 0xF9 && b1 == 0x21) = true then some Algorithm.shake256s
       else none) = none := by
    by_cases h20 : b0 = 0xF9 ∧ b1 = 0x20
    · exact absurd (Or.inl h20) hbad
    · by_cases h21 : b0 = 0xF9 ∧ b1 = 0x21
      · exact absurd (Or.inr h21) hbad
      · simp [h20, h21]
  rw [hnone]

theorem decode_rejects_wrong_version (alg : Algorithm) (maj min : UInt8) (rest : ByteArray)
    (hbad : maj ≠ 0x00 ∨ min ≠ 0x06) :
    decode (ByteArray.mk #[0xF9, algByte alg, maj, min] ++ rest) = .error (.invalidVersion maj min) := by
  have hsz4 : (ByteArray.mk #[0xF9, algByte alg, maj, min]).size = 4 := mk4_size 0xF9 (algByte alg) maj min
  have hnotshort : ¬ ((ByteArray.mk #[0xF9, algByte alg, maj, min] ++ rest).size < headerBytes) := by
    rw [ByteArray.size_append, hsz4]; unfold headerBytes; omega
  unfold decode
  rw [dite_eq_right hnotshort]
  have h0 : (ByteArray.mk #[0xF9, algByte alg, maj, min] ++ rest)[0]'(by rw [ByteArray.size_append, hsz4]; omega) = 0xF9 :=
    append_get_left _ _ 0 (by rw [hsz4]; omega)
  have h1 : (ByteArray.mk #[0xF9, algByte alg, maj, min] ++ rest)[1]'(by rw [ByteArray.size_append, hsz4]; omega) = algByte alg :=
    append_get_left _ _ 1 (by rw [hsz4]; omega)
  have h2 : (ByteArray.mk #[0xF9, algByte alg, maj, min] ++ rest)[2]'(by rw [ByteArray.size_append, hsz4]; omega) = maj :=
    append_get_left _ _ 2 (by rw [hsz4]; omega)
  have h3 : (ByteArray.mk #[0xF9, algByte alg, maj, min] ++ rest)[3]'(by rw [ByteArray.size_append, hsz4]; omega) = min :=
    append_get_left _ _ 3 (by rw [hsz4]; omega)
  simp only [h0, h1, h2, h3]
  cases alg
  · rcases hbad with hmaj | hmin
    · simp [algByte, IxVersion.current, IxVersion.MAJOR_CURRENT, IxVersion.MINOR_CURRENT, hmaj]
    · simp [algByte, IxVersion.current, IxVersion.MAJOR_CURRENT, IxVersion.MINOR_CURRENT, hmin]
  · rcases hbad with hmaj | hmin
    · simp [algByte, IxVersion.current, IxVersion.MAJOR_CURRENT, IxVersion.MINOR_CURRENT, hmaj]
    · simp [algByte, IxVersion.current, IxVersion.MAJOR_CURRENT, IxVersion.MINOR_CURRENT, hmin]

theorem decode_rejects_truncated_header (bytes : ByteArray) (h : bytes.size < headerBytes) :
    decode bytes = .error (.truncatedHeader bytes.size) := by
  unfold decode
  rw [dite_eq_left h]

theorem decode_rejects_truncated_payload (alg : Algorithm) (payload : ByteArray)
    (h : payload.size < sigBytes) :
    decode (header alg ++ payload) = .error (.truncatedPayload payload.size) := by
  have hhsz : (header alg).size = 4 := header_size alg
  have htot : (header alg ++ payload).size = 4 + payload.size := by
    rw [ByteArray.size_append, hhsz]
  have hnotshort : ¬ ((header alg ++ payload).size < headerBytes) := by
    unfold headerBytes; omega
  unfold decode
  rw [dite_eq_right hnotshort]
  obtain ⟨hb0, hb1, hb2, hb3⟩ :=
    header_append_bytes alg payload (by omega) (by omega) (by omega) (by omega)
  simp only [hb0, hb1, hb2, hb3]
  cases alg <;> simp [algByte, IxVersion.current, IxVersion.MAJOR_CURRENT, IxVersion.MINOR_CURRENT, headerBytes, htot, h]

theorem decode_rejects_trailing_bytes (alg : Algorithm) (payload : ByteArray)
    (h : payload.size > sigBytes) :
    decode (header alg ++ payload) = .error (.trailingBytes (payload.size - sigBytes)) := by
  have hhsz : (header alg).size = 4 := header_size alg
  have htot : (header alg ++ payload).size = 4 + payload.size := by
    rw [ByteArray.size_append, hhsz]
  have hnotshort : ¬ ((header alg ++ payload).size < headerBytes) := by
    unfold headerBytes; omega
  unfold decode
  rw [dite_eq_right hnotshort]
  obtain ⟨hb0, hb1, hb2, hb3⟩ :=
    header_append_bytes alg payload (by omega) (by omega) (by omega) (by omega)
  simp only [hb0, hb1, hb2, hb3]
  cases alg <;> simp [algByte, IxVersion.current, IxVersion.MAJOR_CURRENT, IxVersion.MINOR_CURRENT, headerBytes, htot, h, Nat.not_lt_of_gt h]

end Ix.Crypto.BlackQuartz.Envelope
