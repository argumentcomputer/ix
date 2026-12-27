import IxOS.Types
import IxOS.Format
import IxOS.Net

/-!
# Verified RFC 8439 ChaCha20-Poly1305 AEAD, Secure Transport & Remote `.ixsip` Admission (`IxOS.NetCrypto`)

Kernel-pure, universe-0 (`Type 0`, `Init`-only) transport cryptography, replay-proof secure
session state machine, isolated TLS-proxy wire protocol ABI, and authenticated remote `.ixsip`
module admission pipeline for IxOS.

Zero `sorry`, zero `partial`, zero `unsafe`, zero `native_decide`, zero FFI; all theorems
depend exclusively on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Covered Cryptographic & Transport Guarantees

1. **RFC 8439 ChaCha20 Stream Cipher (§2.1–§2.4)**:
   - 16-word `ChaChaState`, exact little-endian word codecs (`readU32LeList`, `u32ToLeBytes`),
     32-bit left rotation (`rotl32`), `quarterRound`, `innerBlock`, 20-round `chacha20Block`,
     and structurally recursive multi-block `chacha20Xor`.
   - Proves exact 64-byte block length (`chacha20Block_length`), exact plaintext-length
     preservation (`chacha20Xor_length`), universal involutivity (`chacha20Xor_involutive`)
     for all keys, counters, nonces, and arbitrary-length plaintexts, and exact bit-for-bit
     agreement with the RFC 8439 §2.3.2 test vector (`chacha20Block_rfc8439_vector`).
2. **RFC 8439 Poly1305 One-Time MAC (§2.5) & `AEAD_CHACHA20_POLY1305` (§2.8)**:
   - Exact prime `2^130 - 5`, RFC clamping (`clampR`), `poly1305Mac`, constant-time-style
     accumulator equality `ctEqBytes` (`ctEqBytes_eq_iff`), RFC 8439 §2.8 MAC framing
     (`aeadMacData`), `aeadSeal`, and fail-closed `aeadOpen` (verifies tag before decrypting).
   - Proves 16-byte tag length (`poly1305Mac_length`), RFC 8439 §2.5.2 test vector
     (`poly1305Mac_rfc8439_vector`), `ct + 16` ciphertext+tag length (`aeadSeal_length`),
     universal seal/open roundtrip (`aeadOpen_aeadSeal`), fail-closed rejection of short frames
     (`aeadOpen_rejects_short`) and corrupted/flipped tags (`aeadOpen_rejects_corrupted_tag`,
     `aeadOpen_rejects_flipped_tag_byte`), and exact RFC 8439 §2.8.2 "Sunscreen" test vector
     for both seal and open (`aead_rfc8439_sunscreen_vector`).
3. **Replay-Proof Secure Transport Session & Isolated Proxy SIP Wire ABI**:
   - `SessionPhase`, `SecureChannelState`, 96-bit Noise/RFC 8439 nonce encoding
     (`encodeNonce96`, proved 12 bytes and injective on `< 2^64`), `sealFrame`, `openFrame`,
     and `mkPaired`.
   - Native-`IxCC` zero-nullary-constructor isolated TLS proxy wire protocol
     (`TlsProxyReq` / `TlsProxyResp`) with pinned protocol type digests
     (`tlsProxyReqTypeHash`, `tlsProxyRespTypeHash`).
   - Proves paired roundtrip (`secureChannel_roundtrip`, `secureChannel_mkPaired_roundtrip`),
     unestablished-phase rejection (`secureChannel_rejects_unestablished`), strict monotonic
     nonce increments (`secureChannel_nonce_strictly_increasing`), nonce-exhaustion fail-closed
     rejection (`secureChannel_rejects_nonce_exhausted`), and concrete replay rejection
     (`secureChannel_rejects_replay_concrete`).
4. **Authenticated Remote `.ixsip` Admission Pipeline (`admitRemoteModule`)**:
   - Composes `SecureChannelState.openFrame`, `IxOS.Format.decodeImage`, remote content-hash
     pinning (`hashBytes (Format.canonicalImageBytes img) == expectedHash`), and the exact
     executed `IxOS.Format.admitImage` admission gate.
   - Proves fail-closed rejection on tampered/replayed frames
     (`admitRemoteModule_rejects_tampered`), hash mismatch
     (`admitRemoteModule_rejects_hash_mismatch`), unsigned images under production policy
     (`admitRemoteModule_prod_rejects_unsigned`), wrong STARK verifier keys
     (`admitRemoteModule_rejects_wrong_vkHash`), and end-to-end authenticated STARK admission
     with verified cache population and cache-hit reuse
     (`admitRemoteModule_stark_admits_and_caches`, `admitRemoteModule_cache_reuse`).
-/

set_option autoImplicit false

namespace IxOS.NetCrypto

open IxOS

/-! ## 1. RFC 8439 ChaCha20 Stream Cipher (§2.1–§2.4) -/

/-- Total byte lookup into a byte list, returning `0` when `i` is out of bounds. -/
def getByteD : List UInt8 → Nat → UInt8
  | [], _ => 0
  | b :: _, 0 => b
  | _ :: bs, n + 1 => getByteD bs n

/-- Read a 32-bit little-endian unsigned word starting at byte `offset` in `bs`
(zero-padding any out-of-bounds trailing bytes so the function is total). -/
def readU32LeList (bs : List UInt8) (offset : Nat) : UInt32 :=
  let b0 := (getByteD bs offset).toUInt32
  let b1 := (getByteD bs (offset + 1)).toUInt32
  let b2 := (getByteD bs (offset + 2)).toUInt32
  let b3 := (getByteD bs (offset + 3)).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- Encode a `UInt32` into 4 little-endian bytes. -/
def u32ToLeBytes (v : UInt32) : List UInt8 :=
  [ v.toUInt8
  , (v >>> 8).toUInt8
  , (v >>> 16).toUInt8
  , (v >>> 24).toUInt8 ]

/-- Encode a natural number modulo `2^64` into 8 little-endian bytes. -/
def u64ToLeBytes (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n % 256)
  , UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat ((n / 65536) % 256)
  , UInt8.ofNat ((n / 16777216) % 256)
  , UInt8.ofNat ((n / 4294967296) % 256)
  , UInt8.ofNat ((n / 1099511627776) % 256)
  , UInt8.ofNat ((n / 281474976710656) % 256)
  , UInt8.ofNat ((n / 72057594037927936) % 256) ]

/-- 32-bit cyclic left rotation `x <<<ᵣ n` (RFC 8439 §2.1). -/
def rotl32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

/-- 16-word (512-bit) ChaCha20 state matrix (RFC 8439 §2.3), stored as 16 unboxed
`UInt32` fields to avoid array-bounds overhead and keep kernel reduction fast. -/
structure ChaChaState where
  s0  : UInt32
  s1  : UInt32
  s2  : UInt32
  s3  : UInt32
  s4  : UInt32
  s5  : UInt32
  s6  : UInt32
  s7  : UInt32
  s8  : UInt32
  s9  : UInt32
  s10 : UInt32
  s11 : UInt32
  s12 : UInt32
  s13 : UInt32
  s14 : UInt32
  s15 : UInt32
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- RFC 8439 §2.1 ChaCha20 quarter round (rotations 16, 12, 8, 7). -/
def quarterRound (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b
  let d := rotl32 (d ^^^ a) 16
  let c := c + d
  let b := rotl32 (b ^^^ c) 12
  let a := a + b
  let d := rotl32 (d ^^^ a) 8
  let c := c + d
  let b := rotl32 (b ^^^ c) 7
  (a, b, c, d)

/-- RFC 8439 §2.3 ChaCha20 double round: 4 column quarter rounds followed by 4 diagonal
quarter rounds. -/
def innerBlock (st : ChaChaState) : ChaChaState :=
  -- Column rounds
  let (s0, s4, s8,  s12) := quarterRound st.s0 st.s4 st.s8  st.s12
  let (s1, s5, s9,  s13) := quarterRound st.s1 st.s5 st.s9  st.s13
  let (s2, s6, s10, s14) := quarterRound st.s2 st.s6 st.s10 st.s14
  let (s3, s7, s11, s15) := quarterRound st.s3 st.s7 st.s11 st.s15
  -- Diagonal rounds
  let (s0, s5, s10, s15) := quarterRound s0 s5 s10 s15
  let (s1, s6, s11, s12) := quarterRound s1 s6 s11 s12
  let (s2, s7, s8,  s13) := quarterRound s2 s7 s8  s13
  let (s3, s4, s9,  s14) := quarterRound s3 s4 s9  s14
  { s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15 }

/-- Iterate `innerBlock` `n` times (`n = 10` gives the full 20 rounds of ChaCha20). -/
def innerBlockIter : Nat → ChaChaState → ChaChaState
  | 0, st => st
  | n + 1, st => innerBlockIter n (innerBlock st)

/-- Word-wise wrapping `UInt32` addition of two ChaCha20 states. -/
def ChaChaState.add (a b : ChaChaState) : ChaChaState :=
  { s0  := a.s0  + b.s0,  s1  := a.s1  + b.s1,  s2  := a.s2  + b.s2,  s3  := a.s3  + b.s3
    s4  := a.s4  + b.s4,  s5  := a.s5  + b.s5,  s6  := a.s6  + b.s6,  s7  := a.s7  + b.s7
    s8  := a.s8  + b.s8,  s9  := a.s9  + b.s9,  s10 := a.s10 + b.s10, s11 := a.s11 + b.s11
    s12 := a.s12 + b.s12, s13 := a.s13 + b.s13, s14 := a.s14 + b.s14, s15 := a.s15 + b.s15 }

/-- Serialize a 16-word `ChaChaState` into 64 little-endian bytes. -/
def ChaChaState.toLeBytes (st : ChaChaState) : List UInt8 :=
  u32ToLeBytes st.s0  ++ u32ToLeBytes st.s1  ++ u32ToLeBytes st.s2  ++ u32ToLeBytes st.s3  ++
  u32ToLeBytes st.s4  ++ u32ToLeBytes st.s5  ++ u32ToLeBytes st.s6  ++ u32ToLeBytes st.s7  ++
  u32ToLeBytes st.s8  ++ u32ToLeBytes st.s9  ++ u32ToLeBytes st.s10 ++ u32ToLeBytes st.s11 ++
  u32ToLeBytes st.s12 ++ u32ToLeBytes st.s13 ++ u32ToLeBytes st.s14 ++ u32ToLeBytes st.s15

/-- RFC 8439 §2.3 ChaCha20 block function: produces exactly 64 keystream bytes from a
256-bit `key`, 32-bit block `counter`, and 96-bit `nonce`. -/
def chacha20Block (key : List UInt8) (counter : UInt32) (nonce : List UInt8) : List UInt8 :=
  let init : ChaChaState :=
    { s0  := 0x61707865 -- "expa"
      s1  := 0x3320646e -- "nd 3"
      s2  := 0x79622d32 -- "2-by"
      s3  := 0x6b206574 -- "te k"
      s4  := readU32LeList key 0
      s5  := readU32LeList key 4
      s6  := readU32LeList key 8
      s7  := readU32LeList key 12
      s8  := readU32LeList key 16
      s9  := readU32LeList key 20
      s10 := readU32LeList key 24
      s11 := readU32LeList key 28
      s12 := counter
      s13 := readU32LeList nonce 0
      s14 := readU32LeList nonce 4
      s15 := readU32LeList nonce 8 }
  let worked := innerBlockIter 10 init
  (worked.add init).toLeBytes

/-- Exact 64-byte output length of `chacha20Block`. -/
theorem chacha20Block_length (key : List UInt8) (counter : UInt32) (nonce : List UInt8) :
    (chacha20Block key counter nonce).length = 64 := by
  unfold chacha20Block ChaChaState.toLeBytes u32ToLeBytes
  rfl

/-- Bytewise XOR of two lists, terminating at the shorter list. -/
def xorBytes : List UInt8 → List UInt8 → List UInt8
  | [], _ => []
  | _, [] => []
  | x :: xs, k :: ks => (x ^^^ k) :: xorBytes xs ks

private theorem uint8_xor_cancel (x k : UInt8) : (x ^^^ k) ^^^ k = x := by
  apply UInt8.toBitVec_inj.mp
  simp [UInt8.toBitVec_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem xorBytes_length (xs ks : List UInt8) (h : xs.length ≤ ks.length) :
    (xorBytes xs ks).length = xs.length := by
  induction xs generalizing ks with
  | nil => rfl
  | cons x xs ih =>
    cases ks with
    | nil => simp at h
    | cons k ks =>
      simp only [xorBytes, List.length_cons]
      simp only [List.length_cons] at h
      rw [ih ks (by omega)]

private theorem xorBytes_involutive (xs ks : List UInt8) (h : xs.length ≤ ks.length) :
    xorBytes (xorBytes xs ks) ks = xs := by
  induction xs generalizing ks with
  | nil => rfl
  | cons x xs ih =>
    cases ks with
    | nil => simp at h
    | cons k ks =>
      simp only [xorBytes, uint8_xor_cancel]
      simp only [List.length_cons] at h
      rw [ih ks (by omega)]

/-- Structurally recursive ChaCha20 multi-block XOR loop. When `input.length ≤ fuel`,
every 64-byte block of `input` is XORed against `chacha20Block key (counter + j) nonce`. -/
def chacha20XorFuel (key nonce : List UInt8) : Nat → UInt32 → List UInt8 → List UInt8
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, counter, b :: bs =>
    let input := b :: bs
    let block := chacha20Block key counter nonce
    let chunk := input.take 64
    let rest  := input.drop 64
    xorBytes chunk block ++ chacha20XorFuel key nonce fuel (counter + 1) rest

/-- RFC 8439 §2.4 ChaCha20 encryption / decryption function: XORs arbitrary-length `input`
with successive 64-byte ChaCha20 keystream blocks starting at `counter`. -/
def chacha20Xor (key : List UInt8) (counter : UInt32) (nonce : List UInt8)
    (input : List UInt8) : List UInt8 :=
  chacha20XorFuel key nonce input.length counter input

private theorem chacha20XorFuel_length (key nonce : List UInt8) (fuel : Nat)
    (counter : UInt32) (input : List UInt8) (hfuel : input.length ≤ fuel) :
    (chacha20XorFuel key nonce fuel counter input).length = input.length := by
  induction fuel generalizing counter input with
  | zero =>
    cases input with
    | nil => rfl
    | cons _ _ => simp at hfuel
  | succ f ih =>
    cases input with
    | nil => rfl
    | cons b bs =>
      simp only [chacha20XorFuel, List.length_append]
      have hblk : (chacha20Block key counter nonce).length = 64 := chacha20Block_length _ _ _
      have hchunk : ((b :: bs).take 64).length ≤ (chacha20Block key counter nonce).length := by
        rw [hblk, List.length_take]
        omega
      have hrest : ((b :: bs).drop 64).length ≤ f := by
        simp only [List.length_drop, List.length_cons] at hfuel ⊢
        omega
      rw [xorBytes_length _ _ hchunk, ih (counter + 1) ((b :: bs).drop 64) hrest]
      simp only [List.length_take, List.length_drop, List.length_cons]
      omega

/-- `chacha20Xor` preserves exact plaintext/ciphertext byte length for all inputs. -/
theorem chacha20Xor_length (key : List UInt8) (counter : UInt32) (nonce pt : List UInt8) :
    (chacha20Xor key counter nonce pt).length = pt.length :=
  chacha20XorFuel_length key nonce pt.length counter pt (Nat.le_refl _)

private theorem chacha20XorFuel_involutive (key nonce : List UInt8) (fuel1 fuel2 : Nat)
    (counter : UInt32) (input : List UInt8)
    (h1 : input.length ≤ fuel1) (h2 : input.length ≤ fuel2) :
    chacha20XorFuel key nonce fuel2 counter (chacha20XorFuel key nonce fuel1 counter input) =
      input := by
  induction fuel1 generalizing fuel2 counter input with
  | zero =>
    cases input with
    | nil => cases fuel2 <;> rfl
    | cons _ _ => simp at h1
  | succ f1 ih =>
    cases input with
    | nil => cases fuel2 <;> rfl
    | cons b bs =>
      cases fuel2 with
      | zero => simp at h2
      | succ f2 =>
        have hblk : (chacha20Block key counter nonce).length = 64 := chacha20Block_length _ _ _
        let block := chacha20Block key counter nonce
        let chunk := (b :: bs).take 64
        let rest  := (b :: bs).drop 64
        let encChunk := xorBytes chunk block
        let encRest  := chacha20XorFuel key nonce f1 (counter + 1) rest
        have hchunkLe : chunk.length ≤ block.length := by
          change ((b :: bs).take 64).length ≤ (chacha20Block key counter nonce).length
          rw [hblk, List.length_take]
          omega
        have hencChunkLen : encChunk.length = chunk.length :=
          xorBytes_length chunk block hchunkLe
        have hchunkPos : 0 < chunk.length := by
          change 0 < ((b :: bs).take 64).length
          rw [List.length_take]
          simp only [List.length_cons]
          omega
        have hencNonEmpty : encChunk ++ encRest ≠ [] := by
          intro hempty
          have hlen : (encChunk ++ encRest).length = 0 := by rw [hempty]; rfl
          simp only [List.length_append] at hlen
          omega
        obtain ⟨c, cs, hccs⟩ : ∃ c cs, encChunk ++ encRest = c :: cs := by
          cases hsplit : encChunk ++ encRest with
          | nil => exact absurd hsplit hencNonEmpty
          | cons c cs => exact ⟨c, cs, rfl⟩
        have hstep1 :
            chacha20XorFuel key nonce (f1 + 1) counter (b :: bs) = encChunk ++ encRest := rfl
        rw [hstep1, hccs]
        simp only [chacha20XorFuel]
        rw [← hccs]
        have hrest1 : rest.length ≤ f1 := by
          change ((b :: bs).drop 64).length ≤ f1
          simp only [List.length_drop, List.length_cons] at h1 ⊢
          omega
        have hrest2 : rest.length ≤ f2 := by
          change ((b :: bs).drop 64).length ≤ f2
          simp only [List.length_drop, List.length_cons] at h2 ⊢
          omega
        by_cases hle64 : (b :: bs).length ≤ 64
        · have hrestNil : rest = [] := List.drop_eq_nil_of_le hle64
          have hencRestNil : encRest = [] := by
            change chacha20XorFuel key nonce f1 (counter + 1) rest = []
            rw [hrestNil]
            cases f1 <;> rfl
          have hchunkEq : chunk = b :: bs := List.take_of_length_le hle64
          have hencLenLe : encChunk.length ≤ 64 := by
            rw [hencChunkLen, hchunkEq]
            exact hle64
          rw [hencRestNil, List.append_nil, List.take_of_length_le hencLenLe,
            List.drop_eq_nil_of_le hencLenLe]
          have htail : chacha20XorFuel key nonce f2 (counter + 1) [] = [] := by
            cases f2 <;> rfl
          rw [htail, List.append_nil]
          change xorBytes (xorBytes chunk block) block = b :: bs
          rw [xorBytes_involutive chunk block hchunkLe, hchunkEq]
        · have hchunkLen64 : chunk.length = 64 := by
            change ((b :: bs).take 64).length = 64
            rw [List.length_take]
            omega
          have hencLen64 : encChunk.length = 64 := by omega
          have htake : (encChunk ++ encRest).take 64 = encChunk := by
            rw [← hencLen64, List.take_left]
          have hdrop : (encChunk ++ encRest).drop 64 = encRest := by
            rw [← hencLen64, List.drop_left]
          rw [htake, hdrop]
          change xorBytes (xorBytes chunk block) block ++
            chacha20XorFuel key nonce f2 (counter + 1)
              (chacha20XorFuel key nonce f1 (counter + 1) rest) = b :: bs
          rw [xorBytes_involutive chunk block hchunkLe,
            ih f2 (counter + 1) rest hrest1 hrest2]
          exact List.take_append_drop 64 (b :: bs)

/-- **ChaCha20 Stream Cipher Involutivity (`chacha20Xor_involutive`)**:
applying `chacha20Xor` twice with the same `(key, counter, nonce)` recovers the exact
plaintext for all keys, counters, nonces, and arbitrary-length plaintexts. -/
theorem chacha20Xor_involutive (key : List UInt8) (counter : UInt32) (nonce pt : List UInt8) :
    chacha20Xor key counter nonce (chacha20Xor key counter nonce pt) = pt := by
  unfold chacha20Xor
  rw [chacha20XorFuel_length key nonce pt.length counter pt (Nat.le_refl _)]
  exact chacha20XorFuel_involutive key nonce pt.length pt.length counter pt
    (Nat.le_refl _) (Nat.le_refl _)

/-! ### RFC 8439 §2.3.2 Test Vector -/

/-- RFC 8439 §2.3.2 test key (`00:01:...:1f`). -/
def rfc8439BlockTestKey : List UInt8 :=
  [ 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
    0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
    0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
    0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f ]

/-- RFC 8439 §2.3.2 test nonce (`00:00:00:09:00:00:00:4a:00:00:00:00`). -/
def rfc8439BlockTestNonce : List UInt8 :=
  [ 0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00 ]

/-- RFC 8439 §2.3.2 expected 64-byte ChaCha20 block output at counter `1`. -/
def rfc8439BlockTestExpected : List UInt8 :=
  [ 0x10, 0xf1, 0xe7, 0xe4, 0xd1, 0x3b, 0x59, 0x15,
    0x50, 0x0f, 0xdd, 0x1f, 0xa3, 0x20, 0x71, 0xc4,
    0xc7, 0xd1, 0xf4, 0xc7, 0x33, 0xc0, 0x68, 0x03,
    0x04, 0x22, 0xaa, 0x9a, 0xc3, 0xd4, 0x6c, 0x4e,
    0xd2, 0x82, 0x64, 0x46, 0x07, 0x9f, 0xaa, 0x09,
    0x14, 0xc2, 0xd7, 0x05, 0xd9, 0x8b, 0x02, 0xa2,
    0xb5, 0x12, 0x9c, 0xd1, 0xde, 0x16, 0x4e, 0xb9,
    0xcb, 0xd0, 0x83, 0xe8, 0xa2, 0x50, 0x3c, 0x4e ]

/-- **RFC 8439 §2.3.2 ChaCha20 Block Vector (`chacha20Block_rfc8439_vector`)**:
kernel-checked exact 64-byte agreement with the official RFC 8439 §2.3.2 test vector. -/
theorem chacha20Block_rfc8439_vector :
    chacha20Block rfc8439BlockTestKey 1 rfc8439BlockTestNonce = rfc8439BlockTestExpected := by
  rfl

/-! ## 2. RFC 8439 Poly1305 One-Time MAC (§2.5) & AEAD_CHACHA20_POLY1305 (§2.8) -/

/-- The Poly1305 prime modulus `P = 2^130 - 5` (RFC 8439 §2.5). -/
def poly1305Prime : Nat := 2 ^ 130 - 5

/-- Decode an arbitrary-length little-endian byte list into a `Nat`. -/
def bytesToNatLe : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * bytesToNatLe bs

/-- Encode the low `k` bytes of `n` in little-endian order. -/
def natToBytesLe : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: natToBytesLe k (n / 256)

/-- RFC 8439 §2.5 `r`-clamping: clears the top 4 bits of bytes 3, 7, 11, 15 and the
bottom 2 bits of bytes 4, 8, 12. -/
def clampR (rBytes : List UInt8) : List UInt8 :=
  [ getByteD rBytes 0,          getByteD rBytes 1, getByteD rBytes 2,  getByteD rBytes 3 &&& 0x0f
  , getByteD rBytes 4 &&& 0xfc, getByteD rBytes 5, getByteD rBytes 6,  getByteD rBytes 7 &&& 0x0f
  , getByteD rBytes 8 &&& 0xfc, getByteD rBytes 9, getByteD rBytes 10, getByteD rBytes 11 &&& 0x0f
  , getByteD rBytes 12 &&& 0xfc, getByteD rBytes 13, getByteD rBytes 14, getByteD rBytes 15 &&& 0x0f ]

/-- Structurally recursive Poly1305 block accumulation loop (`acc := ((acc + n) * r) mod P`). -/
def poly1305Loop (r : Nat) : Nat → Nat → List UInt8 → Nat
  | 0, acc, _ => acc
  | _ + 1, acc, [] => acc
  | fuel + 1, acc, b :: bs =>
    let msg := b :: bs
    let chunk := msg.take 16
    let rest  := msg.drop 16
    let n := bytesToNatLe (chunk ++ [0x01])
    let acc' := ((acc + n) * r) % poly1305Prime
    poly1305Loop r fuel acc' rest

/-- RFC 8439 §2.5 Poly1305 one-time MAC: computes the 16-byte authentication tag for `msg`
under the 32-byte one-time key `otk = r || s`. -/
def poly1305Mac (otk : List UInt8) (msg : List UInt8) : List UInt8 :=
  let r := bytesToNatLe (clampR (otk.take 16))
  let s := bytesToNatLe ((otk.drop 16).take 16)
  let acc := poly1305Loop r msg.length 0 msg
  natToBytesLe 16 ((acc + s) % (2 ^ 128))

/-- Exact 16-byte output length of `poly1305Mac`. -/
theorem poly1305Mac_length (otk msg : List UInt8) :
    (poly1305Mac otk msg).length = 16 := by
  unfold poly1305Mac natToBytesLe
  rfl

/-! ### Constant-Time-Style Byte Comparison (`ctEqBytes`) -/

/-- Accumulate `acc ||| (a_i ^^^ b_i)` across equal-length byte lists without
data-dependent short-circuiting. -/
def ctDiffAcc : List UInt8 → List UInt8 → UInt8 → UInt8
  | [], [], acc => acc
  | x :: xs, y :: ys, acc => ctDiffAcc xs ys (acc ||| (x ^^^ y))
  | _, _, _ => 1

/-- Constant-time-style equality check on byte lists. -/
def ctEqBytes (a b : List UInt8) : Bool :=
  if a.length == b.length then
    ctDiffAcc a b 0 == 0
  else
    false

private theorem uint8_or_eq_zero_iff (u v : UInt8) :
    (u ||| v) = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have hbv : (u ||| v).toBitVec = (0 : UInt8).toBitVec := congrArg UInt8.toBitVec h
    rw [UInt8.toBitVec_or] at hbv
    have h' : u.toBitVec = 0#8 ∧ v.toBitVec = 0#8 := BitVec.or_eq_zero_iff.mp hbv
    exact ⟨UInt8.toBitVec_inj.mp h'.1, UInt8.toBitVec_inj.mp h'.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem uint8_xor_eq_zero_iff (x y : UInt8) :
    (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro h
    have hbv : (x ^^^ y).toBitVec = (0 : UInt8).toBitVec := congrArg UInt8.toBitVec h
    rw [UInt8.toBitVec_xor] at hbv
    exact UInt8.toBitVec_inj.mp (BitVec.xor_eq_zero_iff.mp hbv)
  · rintro rfl
    apply UInt8.toBitVec_inj.mp
    simp

private theorem ctDiffAcc_eq_zero_iff (a b : List UInt8) (acc : UInt8)
    (hlen : a.length = b.length) :
    ctDiffAcc a b acc = 0 ↔ acc = 0 ∧ a = b := by
  induction a generalizing b acc with
  | nil =>
    cases b with
    | nil => simp [ctDiffAcc]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      simp only [ctDiffAcc]
      rw [ih ys (acc ||| (x ^^^ y)) (by omega), uint8_or_eq_zero_iff, uint8_xor_eq_zero_iff]
      constructor
      · rintro ⟨⟨hacc, hxy⟩, hxs⟩
        exact ⟨hacc, by rw [hxy, hxs]⟩
      · rintro ⟨hacc, hcons⟩
        injection hcons with hxy hxs
        exact ⟨⟨hacc, hxy⟩, hxs⟩

/-- **Soundness & Completeness of `ctEqBytes` (`ctEqBytes_eq_iff`)**:
`ctEqBytes a b = true` if and only if `a = b`. -/
theorem ctEqBytes_eq_iff (a b : List UInt8) :
    ctEqBytes a b = true ↔ a = b := by
  unfold ctEqBytes
  by_cases hlen : a.length = b.length
  · simp only [hlen, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
    rw [ctDiffAcc_eq_zero_iff a b 0 hlen]
    simp
  · have hneq : (a.length == b.length) = false := beq_false_of_ne hlen
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, false_iff]
    intro heq
    exact hlen (congrArg List.length heq)

/-! ### RFC 8439 §2.5.2 Poly1305 Test Vector -/

/-- RFC 8439 §2.5.2 32-byte one-time key. -/
def rfc8439PolyTestOtk : List UInt8 :=
  [ 0x85, 0xd6, 0xbe, 0x78, 0x57, 0x55, 0x6d, 0x33,
    0x7f, 0x44, 0x52, 0xfe, 0x42, 0xd5, 0x06, 0xa8,
    0x01, 0x03, 0x80, 0x8a, 0xfb, 0x0d, 0xb2, 0xfd,
    0x4a, 0xbf, 0xf6, 0xaf, 0x41, 0x49, 0xf5, 0x1b ]

/-- RFC 8439 §2.5.2 message (`"Cryptographic Forum Research Group"`). -/
def rfc8439PolyTestMsg : List UInt8 :=
  [ 0x43, 0x72, 0x79, 0x70, 0x74, 0x6f, 0x67, 0x72,
    0x61, 0x70, 0x68, 0x69, 0x63, 0x20, 0x46, 0x6f,
    0x72, 0x75, 0x6d, 0x20, 0x52, 0x65, 0x73, 0x65,
    0x61, 0x72, 0x63, 0x68, 0x20, 0x47, 0x72, 0x6f,
    0x75, 0x70 ]

/-- RFC 8439 §2.5.2 expected 16-byte Poly1305 tag. -/
def rfc8439PolyTestExpected : List UInt8 :=
  [ 0xa8, 0x06, 0x1d, 0xc1, 0x30, 0x51, 0x36, 0xc6,
    0xc2, 0x2b, 0x8b, 0xaf, 0x0c, 0x01, 0x27, 0xa9 ]

/-- **RFC 8439 §2.5.2 Poly1305 Vector (`poly1305Mac_rfc8439_vector`)**:
kernel-checked exact 16-byte tag agreement with the official RFC 8439 §2.5.2 test vector. -/
theorem poly1305Mac_rfc8439_vector :
    poly1305Mac rfc8439PolyTestOtk rfc8439PolyTestMsg = rfc8439PolyTestExpected := by
  rfl

/-! ### RFC 8439 §2.8 AEAD_CHACHA20_POLY1305 -/

/-- RFC 8439 §2.8 16-byte zero padding (`0..15` zero bytes). -/
def pad16 (xs : List UInt8) : List UInt8 :=
  let rem := xs.length % 16
  if rem == 0 then [] else List.replicate (16 - rem) 0

/-- RFC 8439 §2.8 Poly1305 authenticated-data framing:
`aad || pad16(aad) || ct || pad16(ct) || le64(|aad|) || le64(|ct|)`. -/
def aeadMacData (aad ct : List UInt8) : List UInt8 :=
  aad ++ (pad16 aad ++ (ct ++ (pad16 ct ++ (u64ToLeBytes aad.length ++ u64ToLeBytes ct.length))))

/-- RFC 8439 §2.6 Poly1305 one-time key derivation: first 32 bytes of ChaCha20 block 0. -/
def poly1305KeyGen (key nonce : List UInt8) : List UInt8 :=
  (chacha20Block key 0 nonce).take 32

/-- RFC 8439 §2.8 `AEAD_CHACHA20_POLY1305` seal: encrypts `plaintext` with counter `1`
and appends the 16-byte Poly1305 tag over `aeadMacData aad ct`. -/
def aeadSeal (key nonce aad plaintext : List UInt8) : List UInt8 :=
  let otk := poly1305KeyGen key nonce
  let ct  := chacha20Xor key 1 nonce plaintext
  let tag := poly1305Mac otk (aeadMacData aad ct)
  ct ++ tag

/-- RFC 8439 §2.8 `AEAD_CHACHA20_POLY1305` fail-closed open: rejects frames shorter than
16 bytes, recomputes the expected Poly1305 tag, verifies it with `ctEqBytes`, and releases
decrypted plaintext **only** when the tag matches identically. -/
def aeadOpen (key nonce aad sealed : List UInt8) : Option (List UInt8) :=
  if sealed.length < 16 then
    none
  else
    let ctLen := sealed.length - 16
    let ct  := sealed.take ctLen
    let tag := sealed.drop ctLen
    let otk := poly1305KeyGen key nonce
    let expectedTag := poly1305Mac otk (aeadMacData aad ct)
    if ctEqBytes tag expectedTag then
      some (chacha20Xor key 1 nonce ct)
    else
      none

/-- `aeadSeal` produces exactly `pt.length + 16` bytes (`ciphertext ++ 16-byte tag`). -/
theorem aeadSeal_length (key nonce aad pt : List UInt8) :
    (aeadSeal key nonce aad pt).length = pt.length + 16 := by
  unfold aeadSeal
  simp only [List.length_append, chacha20Xor_length, poly1305Mac_length]

/-- **Universal AEAD Seal/Open Roundtrip (`aeadOpen_aeadSeal`)**:
for all keys, nonces, AADs, and arbitrary-length plaintexts, `aeadOpen` recovers the
exact plaintext sealed by `aeadSeal`. -/
theorem aeadOpen_aeadSeal (key nonce aad pt : List UInt8) :
    aeadOpen key nonce aad (aeadSeal key nonce aad pt) = some pt := by
  unfold aeadOpen aeadSeal
  dsimp only
  let otk := poly1305KeyGen key nonce
  let ct  := chacha20Xor key 1 nonce pt
  let tag := poly1305Mac otk (aeadMacData aad ct)
  have htagLen : tag.length = 16 := poly1305Mac_length otk (aeadMacData aad ct)
  have hlen : (ct ++ tag).length = ct.length + 16 := by
    rw [List.length_append, htagLen]
  have hnotlt : ¬ (ct ++ tag).length < 16 := by omega
  have hsub : (ct ++ tag).length - 16 = ct.length := by omega
  change (if (ct ++ tag).length < 16 then none
    else
      let ctLen := (ct ++ tag).length - 16
      let ct' := (ct ++ tag).take ctLen
      let tag' := (ct ++ tag).drop ctLen
      let expectedTag := poly1305Mac otk (aeadMacData aad ct')
      if ctEqBytes tag' expectedTag then some (chacha20Xor key 1 nonce ct') else none) = some pt
  dsimp only
  simp only [hnotlt, ↓reduceIte, hsub, List.take_left, List.drop_left]
  have hctEq : ctEqBytes tag (poly1305Mac otk (aeadMacData aad ct)) = true :=
    (ctEqBytes_eq_iff _ _).mpr rfl
  simp only [hctEq, ↓reduceIte]
  exact congrArg some (chacha20Xor_involutive key 1 nonce pt)

/-- **Fail-Closed Short-Frame Rejection (`aeadOpen_rejects_short`)**:
any frame shorter than the 16-byte Poly1305 tag is unconditionally rejected. -/
theorem aeadOpen_rejects_short (key nonce aad sealed : List UInt8) (h : sealed.length < 16) :
    aeadOpen key nonce aad sealed = none := by
  unfold aeadOpen
  simp [h]

/-- **Fail-Closed Corrupted-Tag Rejection (`aeadOpen_rejects_corrupted_tag`)**:
any 16-byte tag differing from the computed Poly1305 tag over `(aad, ct)` causes `aeadOpen`
to return `none` without releasing plaintext. -/
theorem aeadOpen_rejects_corrupted_tag (key nonce aad ct tag' : List UInt8)
    (htagLen : tag'.length = 16)
    (hne : tag' ≠ poly1305Mac (poly1305KeyGen key nonce) (aeadMacData aad ct)) :
    aeadOpen key nonce aad (ct ++ tag') = none := by
  unfold aeadOpen
  have hlen : (ct ++ tag').length = ct.length + 16 := by
    rw [List.length_append, htagLen]
  have hnotlt : ¬ (ct ++ tag').length < 16 := by omega
  have hsub : (ct ++ tag').length - 16 = ct.length := by omega
  simp only [hnotlt, ↓reduceIte, hsub, List.take_left, List.drop_left]
  have hctFalse :
      ctEqBytes tag' (poly1305Mac (poly1305KeyGen key nonce) (aeadMacData aad ct)) = false := by
    cases h : ctEqBytes tag' (poly1305Mac (poly1305KeyGen key nonce) (aeadMacData aad ct)) with
    | false => rfl
    | true => exact absurd ((ctEqBytes_eq_iff _ _).mp h) hne
  simp [hctFalse]

/-- Flipping any byte `idx < 16` of a valid Poly1305 tag with any nonzero `mask ≠ 0`
guarantees fail-closed rejection by `aeadOpen`. -/
theorem aeadOpen_rejects_flipped_tag_byte (key nonce aad pt : List UInt8)
    (idx : Nat) (mask : UInt8) (hidx : idx < 16) (hmask : mask ≠ 0) :
    let ct  := chacha20Xor key 1 nonce pt
    let tag := poly1305Mac (poly1305KeyGen key nonce) (aeadMacData aad ct)
    let badTag := tag.set idx ((getByteD tag idx) ^^^ mask)
    aeadOpen key nonce aad (ct ++ badTag) = none := by
  intro ct tag badTag
  have htagLen : tag.length = 16 := poly1305Mac_length _ _
  have hbadLen : badTag.length = 16 := by
    change (tag.set idx ((getByteD tag idx) ^^^ mask)).length = 16
    rw [List.length_set, htagLen]
  apply aeadOpen_rejects_corrupted_tag key nonce aad ct badTag hbadLen
  intro heq
  have hgetIdx : ∀ (xs : List UInt8) (i : Nat), i < xs.length → xs[i]? = some (getByteD xs i) := by
    intro xs
    induction xs with
    | nil => intro i hi; simp at hi
    | cons x xs ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ k =>
        simp only [List.length_cons] at hi
        exact ih k (by omega)
  have hbadAt : badTag[idx]? = some ((getByteD tag idx) ^^^ mask) := by
    change (tag.set idx ((getByteD tag idx) ^^^ mask))[idx]? = some ((getByteD tag idx) ^^^ mask)
    rw [List.getElem?_set_self (by omega)]
  have htagAt : tag[idx]? = some (getByteD tag idx) := hgetIdx tag idx (by omega)
  rw [heq, htagAt] at hbadAt
  injection hbadAt with hbyte
  have hzero : mask = 0 := by
    have hx : (getByteD tag idx) ^^^ ((getByteD tag idx) ^^^ mask) =
        (getByteD tag idx) ^^^ (getByteD tag idx) := congrArg (getByteD tag idx ^^^ ·) hbyte.symm
    apply UInt8.toBitVec_inj.mp
    have hbv := congrArg UInt8.toBitVec hx
    simp only [UInt8.toBitVec_xor, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at hbv
    exact hbv
  exact hmask hzero

/-! ### RFC 8439 §2.8.2 "Sunscreen" AEAD Test Vector -/

/-- RFC 8439 §2.8.2 32-byte AEAD test key. -/
def rfc8439SunscreenKey : List UInt8 :=
  [ 0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87,
    0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e, 0x8f,
    0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97,
    0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f ]

/-- RFC 8439 §2.8.2 12-byte AEAD test nonce (`07:00:00:00:40:41:42:43:44:45:46:47`). -/
def rfc8439SunscreenNonce : List UInt8 :=
  [ 0x07, 0x00, 0x00, 0x00, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47 ]

/-- RFC 8439 §2.8.2 12-byte additional authenticated data. -/
def rfc8439SunscreenAad : List UInt8 :=
  [ 0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7 ]

/-- RFC 8439 §2.8.2 114-byte "Sunscreen" plaintext. -/
def rfc8439SunscreenPlaintext : List UInt8 :=
  [ 0x4c, 0x61, 0x64, 0x69, 0x65, 0x73, 0x20, 0x61, 0x6e, 0x64, 0x20, 0x47, 0x65, 0x6e, 0x74, 0x6c,
    0x65, 0x6d, 0x65, 0x6e, 0x20, 0x6f, 0x66, 0x20, 0x74, 0x68, 0x65, 0x20, 0x63, 0x6c, 0x61, 0x73,
    0x73, 0x20, 0x6f, 0x66, 0x20, 0x27, 0x39, 0x39, 0x3a, 0x20, 0x49, 0x66, 0x20, 0x49, 0x20, 0x63,
    0x6f, 0x75, 0x6c, 0x64, 0x20, 0x6f, 0x66, 0x66, 0x65, 0x72, 0x20, 0x79, 0x6f, 0x75, 0x20, 0x6f,
    0x6e, 0x6c, 0x79, 0x20, 0x6f, 0x6e, 0x65, 0x20, 0x74, 0x69, 0x70, 0x20, 0x66, 0x6f, 0x72, 0x20,
    0x74, 0x68, 0x65, 0x20, 0x66, 0x75, 0x74, 0x75, 0x72, 0x65, 0x2c, 0x20, 0x73, 0x75, 0x6e, 0x73,
    0x63, 0x72, 0x65, 0x65, 0x6e, 0x20, 0x77, 0x6f, 0x75, 0x6c, 0x64, 0x20, 0x62, 0x65, 0x20, 0x69,
    0x74, 0x2e ]

/-- RFC 8439 §2.8.2 expected 114-byte ciphertext. -/
def rfc8439SunscreenCiphertext : List UInt8 :=
  [ 0xd3, 0x1a, 0x8d, 0x34, 0x64, 0x8e, 0x60, 0xdb, 0x7b, 0x86, 0xaf, 0xbc, 0x53, 0xef, 0x7e, 0xc2,
    0xa4, 0xad, 0xed, 0x51, 0x29, 0x6e, 0x08, 0xfe, 0xa9, 0xe2, 0xb5, 0xa7, 0x36, 0xee, 0x62, 0xd6,
    0x3d, 0xbe, 0xa4, 0x5e, 0x8c, 0xa9, 0x67, 0x12, 0x82, 0xfa, 0xfb, 0x69, 0xda, 0x92, 0x72, 0x8b,
    0x1a, 0x71, 0xde, 0x0a, 0x9e, 0x06, 0x0b, 0x29, 0x05, 0xd6, 0xa5, 0xb6, 0x7e, 0xcd, 0x3b, 0x36,
    0x92, 0xdd, 0xbd, 0x7f, 0x2d, 0x77, 0x8b, 0x8c, 0x98, 0x03, 0xae, 0xe3, 0x28, 0x09, 0x1b, 0x58,
    0xfa, 0xb3, 0x24, 0xe4, 0xfa, 0xd6, 0x75, 0x94, 0x55, 0x85, 0x80, 0x8b, 0x48, 0x31, 0xd7, 0xbc,
    0x3f, 0xf4, 0xde, 0xf0, 0x8e, 0x4b, 0x7a, 0x9d, 0xe5, 0x76, 0xd2, 0x65, 0x86, 0xce, 0xc6, 0x4b,
    0x61, 0x16 ]

/-- RFC 8439 §2.8.2 expected 16-byte Poly1305 tag. -/
def rfc8439SunscreenTag : List UInt8 :=
  [ 0x1a, 0xe1, 0x0b, 0x59, 0x4f, 0x09, 0xe2, 0x6a, 0x7e, 0x90, 0x2e, 0xcb, 0xd0, 0x60, 0x06, 0x91 ]

private theorem chacha20XorFuel_one_block (key nonce : List UInt8) (fuel : Nat)
    (counter : UInt32) (input : List UInt8) (hfuel : 1 ≤ fuel)
    (hpos : 0 < input.length) (hle : input.length ≤ 64) :
    chacha20XorFuel key nonce fuel counter input =
      xorBytes input (chacha20Block key counter nonce) := by
  cases fuel with
  | zero => omega
  | succ f =>
    cases input with
    | nil => simp at hpos
    | cons b bs =>
      simp only [chacha20XorFuel]
      rw [List.take_of_length_le hle, List.drop_eq_nil_of_le hle]
      have hnil : chacha20XorFuel key nonce f (counter + 1) [] = [] := by cases f <;> rfl
      rw [hnil, List.append_nil]

private theorem chacha20XorFuel_two_blocks (key nonce : List UInt8) (fuel : Nat)
    (counter : UInt32) (input : List UInt8) (hfuel : 2 ≤ fuel)
    (hgt : 64 < input.length) (hle : input.length ≤ 128) :
    chacha20XorFuel key nonce fuel counter input =
      xorBytes (input.take 64) (chacha20Block key counter nonce) ++
      xorBytes (input.drop 64) (chacha20Block key (counter + 1) nonce) := by
  cases fuel with
  | zero => omega
  | succ f =>
    cases input with
    | nil => simp at hgt
    | cons b bs =>
      simp only [chacha20XorFuel]
      congr 1
      apply chacha20XorFuel_one_block key nonce f (counter + 1) ((b :: bs).drop 64) (by omega)
      · simp only [List.length_drop]; omega
      · simp only [List.length_drop]; omega

/-- RFC 8439 §2.8.2 expected 32-byte Poly1305 one-time key (ChaCha20 block 0). -/
private def rfc8439SunscreenOtk : List UInt8 :=
  [ 0x7b, 0xac, 0x2b, 0x25, 0x2d, 0xb4, 0x47, 0xaf, 0x09, 0xb6, 0x7a, 0x55, 0xa4, 0xe9, 0x55, 0x84,
    0x0a, 0xe1, 0xd6, 0x73, 0x10, 0x75, 0xd9, 0xeb, 0x2a, 0x93, 0x75, 0x78, 0x3e, 0xd5, 0x53, 0xff ]

/-- RFC 8439 §2.8.2 ChaCha20 keystream block 1. -/
private def rfc8439SunscreenBlock1 : List UInt8 :=
  [ 0x9f, 0x7b, 0xe9, 0x5d, 0x01, 0xfd, 0x40, 0xba, 0x15, 0xe2, 0x8f, 0xfb, 0x36, 0x81, 0x0a, 0xae,
    0xc1, 0xc0, 0x88, 0x3f, 0x09, 0x01, 0x6e, 0xde, 0xdd, 0x8a, 0xd0, 0x87, 0x55, 0x82, 0x03, 0xa5,
    0x4e, 0x9e, 0xcb, 0x38, 0xac, 0x8e, 0x5e, 0x2b, 0xb8, 0xda, 0xb2, 0x0f, 0xfa, 0xdb, 0x52, 0xe8,
    0x75, 0x04, 0xb2, 0x6e, 0xbe, 0x69, 0x6d, 0x4f, 0x60, 0xa4, 0x85, 0xcf, 0x11, 0xb8, 0x1b, 0x59 ]

/-- RFC 8439 §2.8.2 ChaCha20 keystream block 2. -/
private def rfc8439SunscreenBlock2 : List UInt8 :=
  [ 0xfc, 0xb1, 0xc4, 0x5f, 0x42, 0x19, 0xee, 0xac, 0xec, 0x6a, 0xde, 0xc3, 0x4e, 0x66, 0x69, 0x78,
    0x8e, 0xdb, 0x41, 0xc4, 0x9c, 0xa3, 0x01, 0xe1, 0x27, 0xe0, 0xac, 0xab, 0x3b, 0x44, 0xb9, 0xcf,
    0x5c, 0x86, 0xbb, 0x95, 0xe0, 0x6b, 0x0d, 0xf2, 0x90, 0x1a, 0xb6, 0x45, 0xe4, 0xab, 0xe6, 0x22,
    0x15, 0x38, 0x0c, 0x03, 0xce, 0x35, 0x6c, 0xd7, 0xa6, 0x76, 0x63, 0xfb, 0xdd, 0xef, 0xff, 0x64 ]

/-- First 80 bytes of the RFC 8439 §2.8.2 Poly1305 MAC input (`aad ++ pad16 aad ++ ct.take 64`). -/
private def rfc8439SunscreenMacLo : List UInt8 :=
  [ 0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7, 0x00, 0x00, 0x00, 0x00,
    0xd3, 0x1a, 0x8d, 0x34, 0x64, 0x8e, 0x60, 0xdb, 0x7b, 0x86, 0xaf, 0xbc, 0x53, 0xef, 0x7e, 0xc2,
    0xa4, 0xad, 0xed, 0x51, 0x29, 0x6e, 0x08, 0xfe, 0xa9, 0xe2, 0xb5, 0xa7, 0x36, 0xee, 0x62, 0xd6,
    0x3d, 0xbe, 0xa4, 0x5e, 0x8c, 0xa9, 0x67, 0x12, 0x82, 0xfa, 0xfb, 0x69, 0xda, 0x92, 0x72, 0x8b,
    0x1a, 0x71, 0xde, 0x0a, 0x9e, 0x06, 0x0b, 0x29, 0x05, 0xd6, 0xa5, 0xb6, 0x7e, 0xcd, 0x3b, 0x36 ]

/-- Final 80 bytes of the RFC 8439 §2.8.2 Poly1305 MAC input (`ct.drop 64 ++ pad16 ct ++ le64 lengths`). -/
private def rfc8439SunscreenMacHi : List UInt8 :=
  [ 0x92, 0xdd, 0xbd, 0x7f, 0x2d, 0x77, 0x8b, 0x8c, 0x98, 0x03, 0xae, 0xe3, 0x28, 0x09, 0x1b, 0x58,
    0xfa, 0xb3, 0x24, 0xe4, 0xfa, 0xd6, 0x75, 0x94, 0x55, 0x85, 0x80, 0x8b, 0x48, 0x31, 0xd7, 0xbc,
    0x3f, 0xf4, 0xde, 0xf0, 0x8e, 0x4b, 0x7a, 0x9d, 0xe5, 0x76, 0xd2, 0x65, 0x86, 0xce, 0xc6, 0x4b,
    0x61, 0x16, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x0c, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x72, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00 ]

private theorem poly1305Loop_append_mul16 (r k fuel1 fuel2 acc : Nat) (lo hi : List UInt8)
    (hlo : lo.length = 16 * k) (hf1 : k ≤ fuel1) (hf2 : k ≤ fuel2) :
    poly1305Loop r fuel2 acc (lo ++ hi) =
      poly1305Loop r (fuel2 - k) (poly1305Loop r fuel1 acc lo) hi := by
  induction k generalizing fuel1 fuel2 acc lo with
  | zero =>
    cases lo with
    | nil =>
      simp only [List.nil_append, Nat.sub_zero]
      have h0 : poly1305Loop r fuel1 acc [] = acc := by cases fuel1 <;> rfl
      rw [h0]
    | cons _ _ => simp at hlo
  | succ m ih =>
    cases fuel1 with
    | zero => omega
    | succ f1 =>
      cases fuel2 with
      | zero => omega
      | succ f2 =>
        cases lo with
        | nil => simp at hlo
        | cons b bs =>
          simp only [List.cons_append, poly1305Loop]
          have hle16 : 16 ≤ (b :: bs).length := by omega
          have htake : ((b :: bs) ++ hi).take 16 = (b :: bs).take 16 :=
            List.take_append_of_le_length hle16
          have hdrop : ((b :: bs) ++ hi).drop 16 = (b :: bs).drop 16 ++ hi :=
            List.drop_append_of_le_length hle16
          change poly1305Loop r f2
              (((acc + bytesToNatLe (((b :: bs) ++ hi).take 16 ++ [0x01])) * r) % poly1305Prime)
              (((b :: bs) ++ hi).drop 16) =
            poly1305Loop r (f2 + 1 - (m + 1))
              (poly1305Loop r f1
                (((acc + bytesToNatLe ((b :: bs).take 16 ++ [0x01])) * r) % poly1305Prime)
                ((b :: bs).drop 16))
              hi
          rw [htake, hdrop]
          have hsub : f2 + 1 - (m + 1) = f2 - m := by omega
          rw [hsub]
          apply ih f1 f2 _ ((b :: bs).drop 16)
          · simp only [List.length_drop]; omega
          · omega
          · omega

/-- **RFC 8439 §2.8.2 "Sunscreen" AEAD Vector (`aead_rfc8439_sunscreen_vector`)**:
verifies both that `aeadSeal` produces the exact 130-byte RFC ciphertext+tag AND that
`aeadOpen` recovers the exact 114-byte plaintext. -/
theorem aead_rfc8439_sunscreen_vector :
    aeadSeal rfc8439SunscreenKey rfc8439SunscreenNonce rfc8439SunscreenAad
      rfc8439SunscreenPlaintext =
      rfc8439SunscreenCiphertext ++ rfc8439SunscreenTag ∧
    aeadOpen rfc8439SunscreenKey rfc8439SunscreenNonce rfc8439SunscreenAad
      (rfc8439SunscreenCiphertext ++ rfc8439SunscreenTag) =
      some rfc8439SunscreenPlaintext := by
  have hotk :
      poly1305KeyGen rfc8439SunscreenKey rfc8439SunscreenNonce = rfc8439SunscreenOtk := rfl
  have hb1 :
      chacha20Block rfc8439SunscreenKey 1 rfc8439SunscreenNonce = rfc8439SunscreenBlock1 := rfl
  have hb2 :
      chacha20Block rfc8439SunscreenKey (1 + 1) rfc8439SunscreenNonce = rfc8439SunscreenBlock2 := rfl
  have hct :
      chacha20Xor rfc8439SunscreenKey 1 rfc8439SunscreenNonce rfc8439SunscreenPlaintext =
        rfc8439SunscreenCiphertext := by
    unfold chacha20Xor
    rw [chacha20XorFuel_two_blocks _ _ _ _ _ (by decide) (by decide) (by decide), hb1, hb2]
    rfl
  have hctLen : rfc8439SunscreenCiphertext.length = 114 := rfl
  have haadLen : rfc8439SunscreenAad.length = 12 := rfl
  have hpadCt : pad16 rfc8439SunscreenCiphertext = List.replicate 14 0 := by
    unfold pad16
    rw [hctLen]
    rfl
  have hlo :
      rfc8439SunscreenAad ++
        (pad16 rfc8439SunscreenAad ++ rfc8439SunscreenCiphertext.take 64) =
        rfc8439SunscreenMacLo := rfl
  have hhi :
      rfc8439SunscreenCiphertext.drop 64 ++
        (pad16 rfc8439SunscreenCiphertext ++
          (u64ToLeBytes rfc8439SunscreenAad.length ++
            u64ToLeBytes rfc8439SunscreenCiphertext.length)) =
        rfc8439SunscreenMacHi := by
    rw [hpadCt, haadLen, hctLen]
    rfl
  have hmacData :
      aeadMacData rfc8439SunscreenAad rfc8439SunscreenCiphertext =
        rfc8439SunscreenMacLo ++ rfc8439SunscreenMacHi := by
    have hsplit :
        aeadMacData rfc8439SunscreenAad rfc8439SunscreenCiphertext =
          (rfc8439SunscreenAad ++
            (pad16 rfc8439SunscreenAad ++ rfc8439SunscreenCiphertext.take 64)) ++
          (rfc8439SunscreenCiphertext.drop 64 ++
            (pad16 rfc8439SunscreenCiphertext ++
              (u64ToLeBytes rfc8439SunscreenAad.length ++
                u64ToLeBytes rfc8439SunscreenCiphertext.length))) := by
      unfold aeadMacData
      simp only [List.append_assoc]
      rw [← List.append_assoc (rfc8439SunscreenCiphertext.take 64), List.take_append_drop]
    rw [hsplit, hlo, hhi]
  have htag :
      poly1305Mac rfc8439SunscreenOtk (rfc8439SunscreenMacLo ++ rfc8439SunscreenMacHi) =
        rfc8439SunscreenTag := by
    unfold poly1305Mac
    dsimp only
    have hr : bytesToNatLe (clampR (rfc8439SunscreenOtk.take 16)) =
        5762996012667200637075057182979632251 := rfl
    have hs : bytesToNatLe ((rfc8439SunscreenOtk.drop 16).take 16) =
        339388424667083932452915359307506573578 := rfl
    have hloLen : rfc8439SunscreenMacLo.length = 16 * 5 := rfl
    have hhiLen : rfc8439SunscreenMacHi.length = 80 := rfl
    have htotLen : (rfc8439SunscreenMacLo ++ rfc8439SunscreenMacHi).length = 160 := by
      rw [List.length_append, hloLen, hhiLen]
    rw [hr, hs, htotLen,
      poly1305Loop_append_mul16 _ 5 5 160 0 rfc8439SunscreenMacLo rfc8439SunscreenMacHi
        hloLen (Nat.le_refl _) (by omega)]
    have hacc5 :
        poly1305Loop 5762996012667200637075057182979632251 5 0 rfc8439SunscreenMacLo =
          1062847682479957130358375720422616864139 := rfl
    have hacc10 :
        poly1305Loop 5762996012667200637075057182979632251 (160 - 5)
          1062847682479957130358375720422616864139 rfc8439SunscreenMacHi =
          533947485998418508472200317626559561744 := rfl
    rw [hacc5, hacc10]
    rfl
  have hseal :
      aeadSeal rfc8439SunscreenKey rfc8439SunscreenNonce rfc8439SunscreenAad
        rfc8439SunscreenPlaintext =
        rfc8439SunscreenCiphertext ++ rfc8439SunscreenTag := by
    unfold aeadSeal
    dsimp only
    rw [hotk, hct, hmacData, htag]
  refine ⟨hseal, ?_⟩
  rw [← hseal]
  exact aeadOpen_aeadSeal _ _ _ _

/-! ## 3. Replay-Proof Secure Transport Channel & Isolated Proxy Wire Protocol -/

/-- Lifecycle phase of a secure transport channel. Frames may only be sealed or opened
in `.established`. -/
inductive SessionPhase where
  | init
  | handshakeSent
  | established
  | closed
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Stateful directional ChaCha20-Poly1305 transport session with strictly monotonic
64-bit sequence nonces capped by `maxNonce`. -/
structure SecureChannelState where
  phase    : SessionPhase
  txKey    : List UInt8
  rxKey    : List UInt8
  txNonce  : Nat
  rxNonce  : Nat
  maxNonce : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Encode a monotonic sequence counter `seq` into a 96-bit (12-byte) RFC 8439 / Noise
nonce: 4 zero prefix bytes followed by 8 little-endian bytes of `seq`. -/
def encodeNonce96 (seq : Nat) : List UInt8 :=
  [0, 0, 0, 0] ++ u64ToLeBytes seq

theorem encodeNonce96_length (seq : Nat) :
    (encodeNonce96 seq).length = 12 := rfl

private theorem u64ToLeBytes_inj (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (heq : u64ToLeBytes a = u64ToLeBytes b) : a = b := by
  unfold u64ToLeBytes at heq
  simp only [List.cons.injEq, and_true] at heq
  rcases heq with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have c0 := congrArg UInt8.toNat h0
  have c1 := congrArg UInt8.toNat h1
  have c2 := congrArg UInt8.toNat h2
  have c3 := congrArg UInt8.toNat h3
  have c4 := congrArg UInt8.toNat h4
  have c5 := congrArg UInt8.toNat h5
  have c6 := congrArg UInt8.toNat h6
  have c7 := congrArg UInt8.toNat h7
  simp only [UInt8.toNat_ofNat'] at c0 c1 c2 c3 c4 c5 c6 c7
  rw [Nat.mod_eq_of_lt (by omega : a % 256 < 256),
      Nat.mod_eq_of_lt (by omega : b % 256 < 256)] at c0
  rw [Nat.mod_eq_of_lt (by omega : a / 256 % 256 < 256),
      Nat.mod_eq_of_lt (by omega : b / 256 % 256 < 256)] at c1
  rw [Nat.mod_eq_of_lt (by omega : a / 65536 % 256 < 256),
      Nat.mod_eq_of_lt (by omega : b / 65536 % 256 < 256)] at c2
  rw [Nat.mod_eq_of_lt (by omega : a / 16777216 % 256 < 256),
      Nat.mod_eq_of_lt (by omega : b / 16777216 % 256 < 256)] at c3
  rw [Nat.mod_eq_of_lt (by omega : a / 4294967296 % 256 < 256),
      Nat.mod_eq_of_lt (by omega : b / 4294967296 % 256 < 256)] at c4
  rw [Nat.mod_eq_of_lt (by omega : a / 1099511627776 % 256 < 256),
      Nat.mod_eq_of_lt (by omega : b / 1099511627776 % 256 < 256)] at c5
  rw [Nat.mod_eq_of_lt (by omega : a / 281474976710656 % 256 < 256),
      Nat.mod_eq_of_lt (by omega : b / 281474976710656 % 256 < 256)] at c6
  rw [Nat.mod_eq_of_lt (by omega : a / 72057594037927936 % 256 < 256),
      Nat.mod_eq_of_lt (by omega : b / 72057594037927936 % 256 < 256)] at c7
  omega

/-- Distinct sequence counters `< 2^64` always map to distinct 96-bit AEAD nonces. -/
theorem encodeNonce96_inj (s1 s2 : Nat) (h1 : s1 < 2 ^ 64) (h2 : s2 < 2 ^ 64)
    (heq : encodeNonce96 s1 = encodeNonce96 s2) : s1 = s2 := by
  unfold encodeNonce96 at heq
  exact u64ToLeBytes_inj s1 s2 h1 h2 (List.append_cancel_left heq)

/-- Seal one outbound transport frame. Fails closed unless `st.phase = .established` and
`st.txNonce < st.maxNonce`; increments `txNonce` by `1` on success. -/
def SecureChannelState.sealFrame (st : SecureChannelState) (aad pt : List UInt8) :
    Option (SecureChannelState × List UInt8) :=
  if st.phase == .established && decide (st.txNonce < st.maxNonce) then
    let nonce := encodeNonce96 st.txNonce
    let frame := aeadSeal st.txKey nonce aad pt
    some ({ st with txNonce := st.txNonce + 1 }, frame)
  else
    none

/-- Open and authenticate one inbound transport frame. Fails closed unless
`st.phase = .established`, `st.rxNonce < st.maxNonce`, and the Poly1305 tag verifies
under `(st.rxKey, encodeNonce96 st.rxNonce, aad)`; increments `rxNonce` by `1` only on
authentication success. -/
def SecureChannelState.openFrame (st : SecureChannelState) (aad sealed : List UInt8) :
    Option (SecureChannelState × List UInt8) :=
  if st.phase == .established && decide (st.rxNonce < st.maxNonce) then
    let nonce := encodeNonce96 st.rxNonce
    match aeadOpen st.rxKey nonce aad sealed with
    | some pt => some ({ st with rxNonce := st.rxNonce + 1 }, pt)
    | none    => none
  else
    none

/-- Construct a paired bidirectional established session (`initiator`, `responder`) with
opposite directional traffic keys `(kAB, kBA)` and zero initial nonces. -/
def SecureChannelState.mkPaired (kAB kBA : List UInt8) (maxNonce : Nat := 2 ^ 32) :
    SecureChannelState × SecureChannelState :=
  ( { phase := .established, txKey := kAB, rxKey := kBA,
      txNonce := 0, rxNonce := 0, maxNonce := maxNonce }
  , { phase := .established, txKey := kBA, rxKey := kAB,
      txNonce := 0, rxNonce := 0, maxNonce := maxNonce } )

/-! ### Isolated Transport Security Proxy SIP Wire Protocol (`TlsProxyReq` / `TlsProxyResp`) -/

/-- Canonical IxOS isolated transport security proxy request ADT (tags `0..6`; zero
nullary constructors so every request is a uniform `IxCC` heap cell at slab offset `640`,
matching `ixos_net_abi.h`). -/
inductive TlsProxyReq where
  | connect     (ip4 port : UInt64) (peerName : String)                            -- tag 0
  | send        (connId : UInt64) (data : ByteArray)                               -- tag 1
  | recv        (connId maxLen : UInt64)                                           -- tag 2
  | fetchModule (ip4 port : UInt64) (path : String) (expectedHash : ByteArray)     -- tag 3
  | close       (connId : UInt64)                                                  -- tag 4
  | stats       (dummy : UInt64)                                                   -- tag 5
  | quit        (code : UInt64)                                                    -- tag 6

/-- Canonical IxOS isolated transport security proxy response ADT (tags `0..6`; zero
nullary constructors so every response is a uniform `PF_R` `IxCC` heap cell at slab
offset `640`, matching `ixos_net_abi.h`). -/
inductive TlsProxyResp where
  | okConn   (connId : UInt64)                                                     -- tag 0
  | okSent   (written : UInt64)                                                    -- tag 1
  | okBytes  (eof : UInt64) (data : ByteArray)                                     -- tag 2
  | okModule (codeId verifiedBytes : UInt64)                                       -- tag 3
  | okStats  (sessionsActive framesSealed framesOpened tamperRejected replayRejected : UInt64) -- tag 4
  | okUnit   (code : UInt64)                                                       -- tag 5
  | err      (errno : UInt64)                                                      -- tag 6

/-- Real α-invariant 256-bit Ixon v5 digest of `IxOS.NetCrypto.TlsProxyReq`
(`ef3cd0cc5f727f4d9d2c8d6d8d34211e8bd3a0eba58cdcf165ea94e02d042943`;
matches `IXOS_TLS_PROXY_REQ_TYPE` in `ixos_net_abi.h`). -/
def tlsProxyReqTypeHash : Digest :=
  { w0 := 0xef3cd0cc5f727f4d
    w1 := 0x9d2c8d6d8d34211e
    w2 := 0x8bd3a0eba58cdcf1
    w3 := 0x65ea94e02d042943 }

/-- Real α-invariant 256-bit Ixon v5 digest of `IxOS.NetCrypto.TlsProxyResp`
(`9b49f946aeecea597f3a23835698d642ede6d8461fc144b5bfe4d6893f2e1072`;
matches `IXOS_TLS_PROXY_RESP_TYPE` in `ixos_net_abi.h`). -/
def tlsProxyRespTypeHash : Digest :=
  { w0 := 0x9b49f946aeecea59
    w1 := 0x7f3a23835698d642
    w2 := 0xede6d8461fc144b5
    w3 := 0xbfe4d6893f2e1072 }

/-- The TLS proxy protocol digests are pairwise distinct and disjoint from `NetReq`/`NetResp`. -/
theorem tlsProxyTypeHashes_distinct :
    tlsProxyReqTypeHash ≠ tlsProxyRespTypeHash ∧
    tlsProxyReqTypeHash ≠ Net.netReqTypeHash ∧
    tlsProxyReqTypeHash ≠ Net.netRespTypeHash ∧
    tlsProxyRespTypeHash ≠ Net.netReqTypeHash ∧
    tlsProxyRespTypeHash ≠ Net.netRespTypeHash := by
  decide

/-! ### Secure Transport Session Machine-Checked Theorems -/

/-- **Paired Channel Roundtrip (`secureChannel_roundtrip`)**:
sealing a frame on an established sender `tx` and opening it on a synchronized receiver `rx`
(`tx.txKey = rx.rxKey`, `tx.txNonce = rx.rxNonce`) recovers the exact plaintext and advances
both nonces by `1`. -/
theorem secureChannel_roundtrip (tx rx : SecureChannelState) (aad pt : List UInt8)
    (htxPhase : tx.phase = .established)
    (hrxPhase : rx.phase = .established)
    (hkey : tx.txKey = rx.rxKey)
    (hnonce : tx.txNonce = rx.rxNonce)
    (htxLt : tx.txNonce < tx.maxNonce)
    (hrxLt : rx.rxNonce < rx.maxNonce) :
    ∃ tx' frame rx',
      tx.sealFrame aad pt = some (tx', frame) ∧
      rx.openFrame aad frame = some (rx', pt) ∧
      tx'.txNonce = tx.txNonce + 1 ∧
      rx'.rxNonce = rx.rxNonce + 1 := by
  refine ⟨{ tx with txNonce := tx.txNonce + 1 },
          aeadSeal tx.txKey (encodeNonce96 tx.txNonce) aad pt,
          { rx with rxNonce := rx.rxNonce + 1 }, ?_, ?_, rfl, rfl⟩
  · unfold SecureChannelState.sealFrame
    simp [htxPhase, htxLt]
  · unfold SecureChannelState.openFrame
    simp only [hrxPhase, beq_self_eq_true, hrxLt, decide_true, Bool.and_self, ↓reduceIte]
    rw [← hkey, ← hnonce, aeadOpen_aeadSeal]

/-- Convenience corollary for `SecureChannelState.mkPaired`: initial frames roundtrip in
both initiator→responder and responder→initiator directions whenever `0 < maxNonce`. -/
theorem secureChannel_mkPaired_roundtrip (kAB kBA aad pt : List UInt8) (maxNonce : Nat)
    (hmax : 0 < maxNonce) :
    let pair := SecureChannelState.mkPaired kAB kBA maxNonce
    (∃ tx' frame rx',
      pair.1.sealFrame aad pt = some (tx', frame) ∧
      pair.2.openFrame aad frame = some (rx', pt) ∧
      tx'.txNonce = 1 ∧ rx'.rxNonce = 1) ∧
    (∃ tx' frame rx',
      pair.2.sealFrame aad pt = some (tx', frame) ∧
      pair.1.openFrame aad frame = some (rx', pt) ∧
      tx'.txNonce = 1 ∧ rx'.rxNonce = 1) := by
  dsimp only [SecureChannelState.mkPaired]
  exact ⟨secureChannel_roundtrip _ _ aad pt rfl rfl rfl rfl hmax hmax,
         secureChannel_roundtrip _ _ aad pt rfl rfl rfl rfl hmax hmax⟩

/-- **Unestablished Phase Fail-Closed Rejection (`secureChannel_rejects_unestablished`)**:
whenever `st.phase ≠ .established`, both `sealFrame` and `openFrame` return `none`. -/
theorem secureChannel_rejects_unestablished (st : SecureChannelState) (aad data : List UInt8)
    (h : st.phase ≠ .established) :
    st.sealFrame aad data = none ∧ st.openFrame aad data = none := by
  have hbeq : (st.phase == .established) = false := beq_false_of_ne h
  constructor
  · unfold SecureChannelState.sealFrame
    simp [hbeq]
  · unfold SecureChannelState.openFrame
    simp [hbeq]

/-- **Strict Monotonic Nonce Progression (`secureChannel_nonce_strictly_increasing`)**:
every successful `sealFrame` increments `txNonce` by exactly `1`, and every successful
`openFrame` increments `rxNonce` by exactly `1`. -/
theorem secureChannel_nonce_strictly_increasing (st : SecureChannelState) :
    (∀ st' aad pt frame,
      st.sealFrame aad pt = some (st', frame) → st'.txNonce = st.txNonce + 1) ∧
    (∀ st' aad sealed pt,
      st.openFrame aad sealed = some (st', pt) → st'.rxNonce = st.rxNonce + 1) := by
  constructor
  · intro st' aad pt frame h
    unfold SecureChannelState.sealFrame at h
    split at h
    · injection h with hpair
      injection hpair with hst _
      rw [← hst]
    · cases h
  · intro st' aad sealed pt h
    unfold SecureChannelState.openFrame at h
    split at h
    · dsimp only at h
      cases hopen : aeadOpen st.rxKey (encodeNonce96 st.rxNonce) aad sealed with
      | none => rw [hopen] at h; cases h
      | some dec =>
        rw [hopen] at h
        injection h with hpair
        injection hpair with hst _
        rw [← hst]
    · cases h

/-- **Nonce-Exhaustion Fail-Closed Rejection (`secureChannel_rejects_nonce_exhausted`)**:
once `st.txNonce ≥ st.maxNonce`, `sealFrame` refuses to encrypt any further frame. -/
theorem secureChannel_rejects_nonce_exhausted (st : SecureChannelState) (aad pt : List UInt8)
    (h : st.maxNonce ≤ st.txNonce) :
    st.sealFrame aad pt = none := by
  unfold SecureChannelState.sealFrame
  have hnotlt : ¬ (st.txNonce < st.maxNonce) := by omega
  simp [hnotlt]

/-- Once `st.rxNonce ≥ st.maxNonce`, `openFrame` refuses to accept any further frame. -/
theorem secureChannel_openFrame_rejects_nonce_exhausted (st : SecureChannelState)
    (aad sealed : List UInt8) (h : st.maxNonce ≤ st.rxNonce) :
    st.openFrame aad sealed = none := by
  unfold SecureChannelState.openFrame
  have hnotlt : ¬ (st.rxNonce < st.maxNonce) := by omega
  simp [hnotlt]

/-- Concrete replay-attack test AAD (`"IX"`). -/
def replayTestAad : List UInt8 := [0x49, 0x58]

/-- Concrete replay-attack test plaintext (`"IxOS"`). -/
def replayTestPt : List UInt8 := [0x49, 0x78, 0x4f, 0x53]

private def replayOtk0 : List UInt8 :=
  [ 0xf4, 0xfa, 0x2f, 0xcd, 0xf7, 0x2b, 0x1e, 0xde, 0xcd, 0x98, 0xae, 0xb7, 0x63, 0x7c, 0xaf, 0xfb,
    0x89, 0xeb, 0x57, 0xe2, 0xb2, 0xbf, 0x2d, 0x06, 0xeb, 0xab, 0xc0, 0xe5, 0x8a, 0xb9, 0x1e, 0x46 ]

private def replayBlock1_0 : List UInt8 :=
  [ 0x2a, 0x5c, 0x1a, 0xad, 0x3e, 0x5a, 0xee, 0xcb, 0xcd, 0x31, 0x25, 0xff, 0xa4, 0xdd, 0xad, 0x2a,
    0x76, 0xc8, 0x6a, 0xb9, 0xc3, 0x7a, 0xc1, 0x68, 0xa7, 0x32, 0x52, 0xa6, 0x13, 0x18, 0x0b, 0x8b,
    0x14, 0x8b, 0x5b, 0x62, 0xde, 0x5c, 0x4f, 0x6c, 0x83, 0x24, 0x5f, 0x4d, 0x60, 0xc8, 0xb0, 0x90,
    0x97, 0xb2, 0xed, 0xe5, 0x7b, 0xd7, 0x14, 0x28, 0x2f, 0xb0, 0x0e, 0xdf, 0x5a, 0x68, 0x18, 0x29 ]

private def replayCt0 : List UInt8 := [0x63, 0x24, 0x55, 0xfe]

private def replayTag0 : List UInt8 :=
  [ 0xdb, 0x8d, 0x38, 0x5c, 0x1c, 0xf9, 0x45, 0xca, 0x99, 0x7f, 0xdc, 0x16, 0xe7, 0xb5, 0x45, 0xd7 ]

private def replayOtk1 : List UInt8 :=
  [ 0xa9, 0x32, 0x77, 0x2a, 0x72, 0x94, 0x97, 0xaa, 0x41, 0x1f, 0x0f, 0xb8, 0x6d, 0xb4, 0x9e, 0x39,
    0xda, 0x8b, 0xb7, 0xf5, 0xa7, 0x1e, 0xbe, 0x3a, 0x85, 0x09, 0xf7, 0xb1, 0xa4, 0xa9, 0xcd, 0x8e ]

private def replayTag1 : List UInt8 :=
  [ 0x8f, 0xcc, 0x95, 0xed, 0x35, 0x6e, 0x5b, 0xb6, 0xf0, 0xce, 0x22, 0xd8, 0x09, 0xe0, 0x53, 0x88 ]

/-- **Concrete Replay Rejection (`secureChannel_rejects_replay_concrete`)**:
frame 0 sealed at nonce `0` is accepted once by the paired responder (advancing `rxNonce`
from `0` to `1`), and replaying that exact ciphertext+tag against the responder at nonce `1`
fails closed (`none`). -/
theorem secureChannel_rejects_replay_concrete :
    let pair := SecureChannelState.mkPaired rfc8439SunscreenKey rfc8439BlockTestKey 100
    ∃ tx1 frame0 rx1,
      pair.1.sealFrame replayTestAad replayTestPt = some (tx1, frame0) ∧
      pair.2.openFrame replayTestAad frame0 = some (rx1, replayTestPt) ∧
      rx1.rxNonce = 1 ∧
      rx1.openFrame replayTestAad frame0 = none := by
  dsimp only [SecureChannelState.mkPaired]
  let tx0 : SecureChannelState :=
    { phase := .established, txKey := rfc8439SunscreenKey, rxKey := rfc8439BlockTestKey,
      txNonce := 0, rxNonce := 0, maxNonce := 100 }
  let rx0 : SecureChannelState :=
    { phase := .established, txKey := rfc8439BlockTestKey, rxKey := rfc8439SunscreenKey,
      txNonce := 0, rxNonce := 0, maxNonce := 100 }
  have hotk0 : poly1305KeyGen rfc8439SunscreenKey (encodeNonce96 0) = replayOtk0 := rfl
  have hb1_0 : chacha20Block rfc8439SunscreenKey 1 (encodeNonce96 0) = replayBlock1_0 := rfl
  have hct0 : chacha20Xor rfc8439SunscreenKey 1 (encodeNonce96 0) replayTestPt = replayCt0 := by
    unfold chacha20Xor
    rw [chacha20XorFuel_one_block _ _ _ _ _ (by decide) (by decide) (by decide), hb1_0]
    rfl
  have htag0 : poly1305Mac replayOtk0 (aeadMacData replayTestAad replayCt0) = replayTag0 := rfl
  have hframe0 :
      aeadSeal rfc8439SunscreenKey (encodeNonce96 0) replayTestAad replayTestPt =
        replayCt0 ++ replayTag0 := by
    unfold aeadSeal
    dsimp only
    rw [hotk0, hct0, htag0]
  have hotk1 : poly1305KeyGen rfc8439SunscreenKey (encodeNonce96 1) = replayOtk1 := rfl
  have htag1 : poly1305Mac replayOtk1 (aeadMacData replayTestAad replayCt0) = replayTag1 := rfl
  have htagNe :
      replayTag0 ≠ poly1305Mac (poly1305KeyGen rfc8439SunscreenKey (encodeNonce96 1))
        (aeadMacData replayTestAad replayCt0) := by
    rw [hotk1, htag1]
    decide
  have hreplayAead :
      aeadOpen rfc8439SunscreenKey (encodeNonce96 1) replayTestAad (replayCt0 ++ replayTag0) =
        none :=
    aeadOpen_rejects_corrupted_tag rfc8439SunscreenKey (encodeNonce96 1)
      replayTestAad replayCt0 replayTag0 rfl htagNe
  refine ⟨{ tx0 with txNonce := 1 }, replayCt0 ++ replayTag0, { rx0 with rxNonce := 1 },
    ?_, ?_, rfl, ?_⟩
  · unfold SecureChannelState.sealFrame
    dsimp only [tx0]
    rw [hframe0]
    rfl
  · unfold SecureChannelState.openFrame
    dsimp only [rx0]
    rw [← hframe0, aeadOpen_aeadSeal]
    rfl
  · unfold SecureChannelState.openFrame
    dsimp only [rx0]
    rw [hreplayAead]
    rfl

/-! ## 4. Authenticated Remote `.ixsip` Fetch & Verified Admission Pipeline -/

/-- Outcome of decrypting, hash-verifying, and admitting a remote `.ixsip` binary image
over an authenticated `SecureChannelState`. -/
inductive RemoteAdmitResult where
  | admitted (st' : SecureChannelState) (mod : CodeModule)
             (cache' : Format.AdmissionCache) (fromCache : Bool)
  | rejected (reason : String)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- **Authenticated Remote `.ixsip` Admission Pipeline (`admitRemoteModule`)**:
1. Decrypts and authenticates `sealedFrame` via `st.openFrame aad sealedFrame` (fail-closed
   on tamper, replay, unestablished phase, or nonce exhaustion);
2. Decodes `.ixsip` wire bytes strictly via `Format.decodeImage`;
3. Computes `codeHash := hashBytes (Format.canonicalImageBytes img)` and checks exact
   equality against `expectedHash`;
4. Invokes the exact executed `Format.admitImage pol verifiers cache codeHash loadBase img`
   gate (enforcing structural validity, ISA compatibility, production refusal of unsigned
   images, pinned STARK verifier key hash, and verified cache insertion/reuse). -/
def admitRemoteModule
    (st : SecureChannelState)
    (pol : Format.AdmissionPolicy)
    (verifiers : Format.AdmissionVerifiers)
    (cache : Format.AdmissionCache)
    (hashBytes : List UInt8 → Digest)
    (expectedHash : Digest)
    (loadBase : UInt64)
    (aad sealedFrame : List UInt8) : RemoteAdmitResult :=
  match st.openFrame aad sealedFrame with
  | none => .rejected "transport authentication failed"
  | some (st', plainBytes) =>
    match Format.decodeImage plainBytes with
    | none => .rejected "malformed .ixsip binary image"
    | some img =>
      let codeHash := hashBytes (Format.canonicalImageBytes img)
      if codeHash != expectedHash then
        .rejected "remote codeHash mismatch"
      else
        match Format.admitImage pol verifiers cache codeHash loadBase img with
        | .admittedFromCache mod cache' => .admitted st' mod cache' true
        | .admittedVerified mod cache'  => .admitted st' mod cache' false
        | .rejected reason              => .rejected reason

/-- **Tampered / Replayed Transport Rejection (`admitRemoteModule_rejects_tampered`)**:
whenever `st.openFrame aad sealedFrame = none`, `admitRemoteModule` fails closed with
`"transport authentication failed"` before touching the `.ixsip` decoder or admission gate. -/
theorem admitRemoteModule_rejects_tampered
    (st : SecureChannelState) (pol : Format.AdmissionPolicy)
    (verifiers : Format.AdmissionVerifiers) (cache : Format.AdmissionCache)
    (hashBytes : List UInt8 → Digest) (expectedHash : Digest)
    (loadBase : UInt64) (aad sealedFrame : List UInt8)
    (hfail : st.openFrame aad sealedFrame = none) :
    admitRemoteModule st pol verifiers cache hashBytes expectedHash loadBase aad sealedFrame =
      .rejected "transport authentication failed" := by
  unfold admitRemoteModule
  rw [hfail]

/-- **Remote Content-Hash Pin Enforcement (`admitRemoteModule_rejects_hash_mismatch`)**:
even if transport authentication and `.ixsip` decoding succeed, any image whose
`hashBytes (Format.canonicalImageBytes img)` differs from `expectedHash` is rejected
before invoking `Format.admitImage`. -/
theorem admitRemoteModule_rejects_hash_mismatch
    (st st' : SecureChannelState) (pol : Format.AdmissionPolicy)
    (verifiers : Format.AdmissionVerifiers) (cache : Format.AdmissionCache)
    (hashBytes : List UInt8 → Digest) (expectedHash : Digest)
    (loadBase : UInt64) (aad sealedFrame plainBytes : List UInt8) (img : Format.IxSipImage)
    (hopen : st.openFrame aad sealedFrame = some (st', plainBytes))
    (hdec : Format.decodeImage plainBytes = some img)
    (hne : hashBytes (Format.canonicalImageBytes img) ≠ expectedHash) :
    admitRemoteModule st pol verifiers cache hashBytes expectedHash loadBase aad sealedFrame =
      .rejected "remote codeHash mismatch" := by
  unfold admitRemoteModule
  have hbne : (hashBytes (Format.canonicalImageBytes img) != expectedHash) = true := by
    simp [bne, beq_false_of_ne hne]
  simp only [hopen, hdec, hbne, ↓reduceIte]

/-- **Production Refusal of Unsigned Remote `.ixsip` (`admitRemoteModule_prod_rejects_unsigned`)**:
even over a valid authenticated encrypted frame carrying a well-formed `.ixsip` with matching
`expectedHash`, production policy (`pol.allowDevUnsigned = false`) unconditionally rejects
`.devUnsigned` images on a cache miss. -/
theorem admitRemoteModule_prod_rejects_unsigned
    (st st' : SecureChannelState) (pol : Format.AdmissionPolicy)
    (verifiers : Format.AdmissionVerifiers) (cache : Format.AdmissionCache)
    (hashBytes : List UInt8 → Digest) (expectedHash : Digest)
    (loadBase : UInt64) (aad sealedFrame plainBytes : List UInt8) (img : Format.IxSipImage)
    (hopen : st.openFrame aad sealedFrame = some (st', plainBytes))
    (hdec : Format.decodeImage plainBytes = some img)
    (hhash : hashBytes (Format.canonicalImageBytes img) = expectedHash)
    (hprod : pol.allowDevUnsigned = false)
    (hdev : img.proof = .devUnsigned)
    (hmiss : cache.contains
      { codeHash := expectedHash, verifierKeyHash := pol.pinnedVkHash,
        isa := img.isa, policy := img.policy } = false) :
    ∃ reason,
      admitRemoteModule st pol verifiers cache hashBytes expectedHash loadBase aad sealedFrame =
        .rejected reason := by
  unfold admitRemoteModule
  simp only [hopen, hdec, hhash, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold Format.admitImage
  by_cases hv : Format.validateImage img = true
  · by_cases hi : pol.hostIsa.compatible img.isa = true
    · simp only [hv, hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmiss, hdev, hprod]
      exact ⟨_, rfl⟩
    · have hif : pol.hostIsa.compatible img.isa = false := by
        cases hx : pol.hostIsa.compatible img.isa <;> simp_all
      simp only [hv, hif, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
  · have hvf : Format.validateImage img = false := by
      cases hx : Format.validateImage img <;> simp_all
    simp only [hvf, Bool.not_false, ↓reduceIte]
    exact ⟨_, rfl⟩

/-- **Pinned STARK Verifier Key Enforcement on Remote Modules
(`admitRemoteModule_rejects_wrong_vkHash`)**:
on a cache miss, a remote `.starkProof` carrying any `vk ≠ pol.pinnedVkHash` is rejected
regardless of `verifiers.verifyStark`. -/
theorem admitRemoteModule_rejects_wrong_vkHash
    (st st' : SecureChannelState) (pol : Format.AdmissionPolicy)
    (verifiers : Format.AdmissionVerifiers) (cache : Format.AdmissionCache)
    (hashBytes : List UInt8 → Digest) (expectedHash : Digest)
    (loadBase : UInt64) (aad sealedFrame plainBytes : List UInt8) (img : Format.IxSipImage)
    (claim : List UInt8) (vk : Digest) (proof : List UInt8)
    (hopen : st.openFrame aad sealedFrame = some (st', plainBytes))
    (hdec : Format.decodeImage plainBytes = some img)
    (hhash : hashBytes (Format.canonicalImageBytes img) = expectedHash)
    (hproof : img.proof = .starkProof claim vk proof)
    (hne : vk ≠ pol.pinnedVkHash)
    (hmiss : cache.contains
      { codeHash := expectedHash, verifierKeyHash := pol.pinnedVkHash,
        isa := img.isa, policy := img.policy } = false) :
    ∃ reason,
      admitRemoteModule st pol verifiers cache hashBytes expectedHash loadBase aad sealedFrame =
        .rejected reason := by
  unfold admitRemoteModule
  simp only [hopen, hdec, hhash, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold Format.admitImage
  by_cases hv : Format.validateImage img = true
  · by_cases hi : pol.hostIsa.compatible img.isa = true
    · have hbne : (vk != pol.pinnedVkHash) = true := by simp [bne, beq_false_of_ne hne]
      simp only [hv, hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmiss, hproof, hbne]
      exact ⟨_, rfl⟩
    · have hif : pol.hostIsa.compatible img.isa = false := by
        cases hx : pol.hostIsa.compatible img.isa <;> simp_all
      simp only [hv, hif, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
  · have hvf : Format.validateImage img = false := by
      cases hx : Format.validateImage img <;> simp_all
    simp only [hvf, Bool.not_false, ↓reduceIte]
    exact ⟨_, rfl⟩

/-- **End-to-End Authenticated Remote STARK Admission & Caching
(`admitRemoteModule_stark_admits_and_caches`)**:
a valid `.ixsip` with a verified `.starkProof` matching `pol.pinnedVkHash` and `expectedHash`,
sealed by a paired sender `tx` and delivered to `rx`, is decrypted, verified via
`Format.admitImage`, admitted with `mod.elfHash = expectedHash`, advances `rx.rxNonce` by `1`,
and inserts `(expectedHash, pol.pinnedVkHash, img.isa, img.policy)` into `cache'`. -/
theorem admitRemoteModule_stark_admits_and_caches
    (tx rx : SecureChannelState) (pol : Format.AdmissionPolicy)
    (verifiers : Format.AdmissionVerifiers) (cache : Format.AdmissionCache)
    (hashBytes : List UInt8 → Digest) (expectedHash : Digest)
    (loadBase : UInt64) (aad plainBytes : List UInt8) (img : Format.IxSipImage)
    (claim proof : List UInt8)
    (htxPhase : tx.phase = .established)
    (hrxPhase : rx.phase = .established)
    (hkey : tx.txKey = rx.rxKey)
    (hnonce : tx.txNonce = rx.rxNonce)
    (htxLt : tx.txNonce < tx.maxNonce)
    (hrxLt : rx.rxNonce < rx.maxNonce)
    (hdec : Format.decodeImage plainBytes = some img)
    (hhash : hashBytes (Format.canonicalImageBytes img) = expectedHash)
    (hval : Format.validateImage img = true)
    (hisa : pol.hostIsa.compatible img.isa = true)
    (hproof : img.proof = .starkProof claim pol.pinnedVkHash proof)
    (hverify : verifiers.verifyStark expectedHash claim pol.pinnedVkHash proof = true)
    (hmiss : cache.contains
      { codeHash := expectedHash, verifierKeyHash := pol.pinnedVkHash,
        isa := img.isa, policy := img.policy } = false) :
    ∃ tx' frame rx' mod cache',
      tx.sealFrame aad plainBytes = some (tx', frame) ∧
      admitRemoteModule rx pol verifiers cache hashBytes expectedHash loadBase aad frame =
        .admitted rx' mod cache' false ∧
      rx'.rxNonce = rx.rxNonce + 1 ∧
      mod.elfHash = expectedHash ∧
      cache'.contains
        { codeHash := expectedHash, verifierKeyHash := pol.pinnedVkHash,
          isa := img.isa, policy := img.policy } = true := by
  rcases secureChannel_roundtrip tx rx aad plainBytes
      htxPhase hrxPhase hkey hnonce htxLt hrxLt with
    ⟨tx', frame, rx', hseal, hopen, _, hrxInc⟩
  let key : Format.AdmissionCacheKey :=
    { codeHash := expectedHash, verifierKeyHash := pol.pinnedVkHash,
      isa := img.isa, policy := img.policy }
  refine ⟨tx', frame, rx', Format.toAdmittedCodeModule expectedHash loadBase img,
          cache.insert key, hseal, ?_, hrxInc, rfl, ?_⟩
  · unfold admitRemoteModule
    simp only [hopen, hdec, hhash, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    unfold Format.admitImage
    simp only [hval, hisa, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmiss, hproof,
      bne_self_eq_false, hverify]
    rfl
  · unfold Format.AdmissionCache.insert Format.AdmissionCache.contains
    split
    · assumption
    · simp [key]

/-- **Cache-Hit Reuse Across Remote Deliveries (`admitRemoteModule_cache_reuse`)**:
once `(expectedHash, pol.pinnedVkHash, img.isa, img.policy)` is present in `cache`,
re-delivering the authenticated module succeeds with `fromCache = true` without invoking
either STARK or recheck verifiers. -/
theorem admitRemoteModule_cache_reuse
    (st st' : SecureChannelState) (pol : Format.AdmissionPolicy)
    (verifiers : Format.AdmissionVerifiers) (cache : Format.AdmissionCache)
    (hashBytes : List UInt8 → Digest) (expectedHash : Digest)
    (loadBase : UInt64) (aad sealedFrame plainBytes : List UInt8) (img : Format.IxSipImage)
    (hopen : st.openFrame aad sealedFrame = some (st', plainBytes))
    (hdec : Format.decodeImage plainBytes = some img)
    (hhash : hashBytes (Format.canonicalImageBytes img) = expectedHash)
    (hval : Format.validateImage img = true)
    (hisa : pol.hostIsa.compatible img.isa = true)
    (hhit : cache.contains
      { codeHash := expectedHash, verifierKeyHash := pol.pinnedVkHash,
        isa := img.isa, policy := img.policy } = true) :
    admitRemoteModule st pol verifiers cache hashBytes expectedHash loadBase aad sealedFrame =
      .admitted st' (Format.toAdmittedCodeModule expectedHash loadBase img) cache true := by
  unfold admitRemoteModule
  simp only [hopen, hdec, hhash, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold Format.admitImage
  simp only [hval, hisa, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hhit]

end IxOS.NetCrypto
