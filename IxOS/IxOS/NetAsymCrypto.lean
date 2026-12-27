import IxOS.Types


/-!
# Verified X25519 (RFC 7748), SHA-512 (FIPS 180-4) & Ed25519 (RFC 8032) (`IxOS.NetAsymCrypto`)

Kernel-pure, universe-0 (`Type 0`, `Init`-only) asymmetric cryptography and 512-bit hashing
for IxOS secure transport key exchange and signature verification.

Zero `sorry`, zero `partial`, zero `unsafe`, zero `native_decide`, zero FFI; all theorems
depend exclusively on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Covered Primitives & Verified Guarantees

1. **Prime Field `F_p` (`p = 2^255 - 19`) & RFC 7748 X25519 ECDH**:
   - Exact modular field arithmetic (`feAdd`, `feSub`, `feMul`, `feSq`, `fePow`, `feInv`),
     little-endian 32-byte codecs (`bytesToNatLe`, `natToBytesLe32`), RFC 7748 §5 scalar
     clamping (`clampScalar25519`), 255-bit Montgomery ladder (`x25519`, `x25519Base`),
     constant-time-style all-zero check (`isAllZero32`), and fail-closed `x25519Checked`.
   - Proves exact 32-byte lengths (`clampScalar25519_length`, `x25519_length`,
     `x25519Base_length`), fail-closed rejection of non-32-byte inputs
     (`x25519Checked_rejects_short`), universal rejection of the all-zero low-order point
     for all scalars (`x25519Checked_rejects_zero_point`), and exact kernel-checked
     agreement with RFC 7748 §5.2 Test Vectors 1 & 2 and §6.1 Alice/Bob DH
     (`x25519_rfc7748_vector1`, `x25519_rfc7748_vector2`, `x25519_rfc7748_dh_agreement`).
2. **FIPS 180-4 SHA-512 (`sha512`)**:
   - Full 80-round SHA-512 over `UInt64` words using a 16-word sliding message schedule
     and exact FIPS 180-4 §5.1.2 padding (`0x80`, zero pad, 128-bit big-endian bit length).
   - Proves exact 64-byte digest length (`sha512_length`) and exact agreement with FIPS
     180-4 test vectors (`sha512_empty_vector`, `sha512_abc_vector`).
3. **RFC 8032 Ed25519 Digital Signatures**:
   - Prime subgroup order `ed25519L`, complete extended twisted Edwards coordinates
     (`EdPoint`, `edAdd`, `edDouble`, `edScalarMul`, `edBasepoint`), canonical point
     encoding (`edEncodePoint`) and strict RFC 8032 §5.1.3 decoding (`edDecodePoint`,
     rejecting non-32-byte inputs, `y ≥ p`, non-square `x^2`, and `x = 0 ∧ signBit = 1`),
     plus `ed25519PublicKey`, `ed25519Sign`, and strict fail-closed `ed25519Verify`.
   - Proves exact lengths (`edEncodePoint_length`, `ed25519PublicKey_length`,
     `ed25519Sign_length`), universal rejection of malformed lengths and non-canonical
     `S ≥ ed25519L` (`ed25519Verify_rejects_short_sig`, `ed25519Verify_rejects_noncanonical_s`),
     exact RFC 8032 §7.1 TEST 1 & TEST 2 public keys, signatures, and verification
     (`ed25519_rfc8032_vector1`, `ed25519_rfc8032_vector2`), and concrete adversarial
     rejection of tampered messages, tampered signatures, and wrong public keys
     (`ed25519_rejects_tampered_msg`, `ed25519_rejects_tampered_sig`,
     `ed25519_rejects_wrong_pubkey`).
-/

set_option autoImplicit false

namespace IxOS.NetAsymCrypto

open IxOS


/-! ## Common Byte Codecs & Logarithmic-Depth Strict Iteration -/

/-- Total byte lookup into a byte list, returning `0` when `i` is out of bounds. -/
def getByteD : List UInt8 → Nat → UInt8
  | [], _ => 0
  | b :: _, 0 => b
  | _ :: bs, n + 1 => getByteD bs n

/-- Decode an arbitrary-length little-endian byte list into a `Nat`. -/
def bytesToNatLe : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * bytesToNatLe bs

/-- Encode the low `k` bytes of `n` in little-endian order. -/
def natToBytesLe : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: natToBytesLe k (n / 256)

/-- Encode the low 8 bytes (64 bits) of `n` in little-endian order. -/
def natToBytesLe8 (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n % 256)
  , UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat ((n / 65536) % 256)
  , UInt8.ofNat ((n / 16777216) % 256)
  , UInt8.ofNat ((n / 4294967296) % 256)
  , UInt8.ofNat ((n / 1099511627776) % 256)
  , UInt8.ofNat ((n / 281474976710656) % 256)
  , UInt8.ofNat ((n / 72057594037927936) % 256) ]

/-- Force a `Nat` to weak-head normal form before continuing (`forceNat x k = k x`),
preventing thunk-chain growth during kernel reduction of 255-bit iterative loops. -/
def forceNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

private theorem forceNat_eq {α : Type} (x : Nat) (k : Nat → α) :
    forceNat x k = k x := by
  cases x <;> rfl

/-- Encode the low 32 bytes (256 bits) of `n` in little-endian order (4 flat 64-bit chunks). -/
def natToBytesLe32 (n : Nat) : List UInt8 :=
  forceNat n fun n0 =>
  forceNat (n0 / 18446744073709551616) fun n1 =>
  forceNat (n1 / 18446744073709551616) fun n2 =>
  forceNat (n2 / 18446744073709551616) fun n3 =>
    natToBytesLe8 n0 ++ natToBytesLe8 n1 ++ natToBytesLe8 n2 ++ natToBytesLe8 n3

theorem natToBytesLe_length (k n : Nat) :
    (natToBytesLe k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [natToBytesLe, ih]

theorem natToBytesLe32_length (n : Nat) :
    (natToBytesLe32 n).length = 32 := by
  unfold natToBytesLe32
  simp only [forceNat_eq]
  rfl

/-- Force a `UInt64` to weak-head normal form before continuing (`forceU64 x k = k x`),
preventing thunk-chain growth during 80-round SHA-512 kernel reduction. -/
def forceU64 {α : Type} (x : UInt64) (k : UInt64 → α) : α :=
  match x.toBitVec.toFin with
  | ⟨0, _⟩ => k 0
  | ⟨n + 1, h⟩ => k ⟨⟨⟨n + 1, h⟩⟩⟩

/-- Strict binary-tree iterator for pair states: executes `step` exactly `2^d` times
while keeping kernel WHNF recursion depth `O(d)` instead of `O(2^d)`. -/
def iterPow2Pair {α β : Type} (step : α × β → α × β) : Nat → α × β → α × β
  | 0, x => step x
  | d + 1, x =>
    let (a, b) := iterPow2Pair step d x
    iterPow2Pair step d (a, b)

/-- Strict binary-tree iterator for triple states: executes `step` exactly `2^d` times
while keeping kernel WHNF recursion depth `O(d)` instead of `O(2^d)`. -/
def iterPow2Triple {α β γ : Type} (step : α × β × γ → α × β × γ) :
    Nat → α × β × γ → α × β × γ
  | 0, x => step x
  | d + 1, x =>
    let (a, b, c) := iterPow2Triple step d x
    iterPow2Triple step d (a, b, c)

private theorem iterPow2Pair_invariant {α β : Type} (step : α × β → α × β) (P : α × β → Prop)
    (hstep : ∀ x, P x → P (step x)) :
    ∀ (d : Nat) (x : α × β), P x → P (iterPow2Pair step d x)
  | 0, x, hx => hstep x hx
  | d + 1, x, hx => by
    unfold iterPow2Pair
    have h1 := iterPow2Pair_invariant step P hstep d x hx
    rcases heq : iterPow2Pair step d x with ⟨a, b⟩
    rw [heq] at h1
    exact iterPow2Pair_invariant step P hstep d (a, b) h1

private theorem bytesToNatLe_lt (bs : List UInt8) :
    bytesToNatLe bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [bytesToNatLe]
  | cons b bs ih =>
    simp only [bytesToNatLe, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    omega

private theorem bytesToNatLe_append (xs ys : List UInt8) :
    bytesToNatLe (xs ++ ys) = bytesToNatLe xs + 256 ^ xs.length * bytesToNatLe ys := by
  induction xs with
  | nil => simp [bytesToNatLe]
  | cons x xs ih =>
    simp only [List.cons_append, bytesToNatLe, List.length_cons, ih]
    rw [Nat.pow_succ, Nat.mul_add]
    have hmul : 256 * (256 ^ xs.length * bytesToNatLe ys) =
        256 ^ xs.length * 256 * bytesToNatLe ys := by
      rw [Nat.mul_comm (256 ^ xs.length) 256, Nat.mul_assoc]
    omega

/-! ## 1. Prime Field `F_p` (`p = 2^255 - 19`) & RFC 7748 X25519 ECDH -/

/-- Curve25519 / Ed25519 field prime `p = 2^255 - 19`. -/
def p25519 : Nat := 2 ^ 255 - 19

/-- Field addition `(a + b) mod p25519`. -/
def feAdd (a b : Nat) : Nat :=
  (a + b) % p25519

/-- Field subtraction `(a - b) mod p25519` (underflow-free for all `a b : Nat`). -/
def feSub (a b : Nat) : Nat :=
  (a % p25519 + p25519 - b % p25519) % p25519

/-- Field multiplication `(a * b) mod p25519`. -/
def feMul (a b : Nat) : Nat :=
  (a * b) % p25519

/-- Field squaring `a^2 mod p25519`. -/
def feSq (a : Nat) : Nat :=
  (a * a) % p25519

/-- Binary-tree depth-`d` LSB-first binary exponentiation step (`2^d` bit steps with depth `d`). -/
def fePowTree : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, b, e, a =>
    if e == 0 then (b, 0, a)
    else
      let a' := if e % 2 == 1 then (a * b) % p25519 else a
      let b' := (b * b) % p25519
      forceNat a' fun af =>
      forceNat b' fun bf =>
        (bf, e / 2, af)
  | d + 1, b, e, a =>
    if e == 0 then (b, 0, a)
    else
      let (b1, e1, a1) := fePowTree d b e a
      fePowTree d b1 e1 a1

/-- Modular exponentiation `base ^ exp mod p25519` via 256-bit binary exponentiation
(reducing `exp` modulo `p25519 - 1` by Fermat's Little Theorem when `base % p25519 ≠ 0`). -/
def fePow (base exp : Nat) : Nat :=
  if exp == 0 then 1
  else if base % p25519 == 0 then 0
  else (fePowTree 8 (base % p25519) (exp % (p25519 - 1)) 1).2.2

/-- Modular multiplicative inverse `a ^ (p25519 - 2) mod p25519` (maps `0 ↦ 0`). -/
def feInv (a : Nat) : Nat :=
  fePow a (p25519 - 2)

private theorem feAdd_zero (a : Nat) : feAdd a 0 = a % p25519 := by
  simp [feAdd]

private theorem feSub_zero (a : Nat) : feSub a 0 = a % p25519 := by
  simp only [feSub, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]

private theorem feSub_self (a : Nat) : feSub a a = 0 := by
  unfold feSub
  have hlt : a % p25519 < p25519 := Nat.mod_lt a (by decide : 0 < p25519)
  have hEq : a % p25519 + p25519 - a % p25519 = p25519 := by omega
  rw [hEq, Nat.mod_self]

private theorem feMul_zero_left (a : Nat) : feMul 0 a = 0 := by
  simp [feMul]

private theorem feMul_zero_right (a : Nat) : feMul a 0 = 0 := by
  simp [feMul]

private theorem feInv_zero : feInv 0 = 0 := by
  rfl

/-- RFC 7748 §5 scalar clamping: clear bits 0, 1, 2 of byte 0 (`&= 0xf8`); clear bit 7
and set bit 6 of byte 31 (`(& 0x7f) | 0x40`). Always produces a 32-byte list. -/
def clampScalar25519 (k : List UInt8) : List UInt8 :=
  [ getByteD k 0 &&& 0xf8
  , getByteD k 1,  getByteD k 2,  getByteD k 3,  getByteD k 4
  , getByteD k 5,  getByteD k 6,  getByteD k 7,  getByteD k 8
  , getByteD k 9,  getByteD k 10, getByteD k 11, getByteD k 12
  , getByteD k 13, getByteD k 14, getByteD k 15, getByteD k 16
  , getByteD k 17, getByteD k 18, getByteD k 19, getByteD k 20
  , getByteD k 21, getByteD k 22, getByteD k 23, getByteD k 24
  , getByteD k 25, getByteD k 26, getByteD k 27, getByteD k 28
  , getByteD k 29, getByteD k 30
  , (getByteD k 31 &&& 0x7f) ||| 0x40 ]

/-- Exact 32-byte output length of `clampScalar25519`. -/
theorem clampScalar25519_length (k : List UInt8) :
    (clampScalar25519 k).length = 32 := by
  rfl

/-- RFC 7748 §5 u-coordinate decoding: masks the MSB (bit 7 of byte 31), decodes 32
little-endian bytes, and reduces modulo `p25519`. -/
def decodeUCoordinate (u : List UInt8) : Nat :=
  let masked :=
    [ getByteD u 0,  getByteD u 1,  getByteD u 2,  getByteD u 3
    , getByteD u 4,  getByteD u 5,  getByteD u 6,  getByteD u 7
    , getByteD u 8,  getByteD u 9,  getByteD u 10, getByteD u 11
    , getByteD u 12, getByteD u 13, getByteD u 14, getByteD u 15
    , getByteD u 16, getByteD u 17, getByteD u 18, getByteD u 19
    , getByteD u 20, getByteD u 21, getByteD u 22, getByteD u 23
    , getByteD u 24, getByteD u 25, getByteD u 26, getByteD u 27
    , getByteD u 28, getByteD u 29, getByteD u 30
    , getByteD u 31 &&& 0x7f ]
  bytesToNatLe masked % p25519

/-- Curve25519 Montgomery ladder constant `a24 = (486662 - 2) / 4 = 121665` (RFC 7748 §5). -/
def x25519A24 : Nat := 121665

/-- Projective ladder state `(x2, z2, x3, z3, swap)` for RFC 7748 §5 Montgomery ladder. -/
structure LadderState where
  x2   : Nat
  z2   : Nat
  x3   : Nat
  z3   : Nat
  swap : Bool
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Single bit step of the RFC 7748 §5 Curve25519 Montgomery ladder. -/
def montgomeryStep (x1 : Nat) (st : LadderState) (kt : Bool) : LadderState :=
  let doSwap := st.swap != kt
  let x2 := if doSwap then st.x3 else st.x2
  let x3 := if doSwap then st.x2 else st.x3
  let z2 := if doSwap then st.z3 else st.z2
  let z3 := if doSwap then st.z2 else st.z3
  let a  := feAdd x2 z2
  let aa := feSq a
  let b  := feSub x2 z2
  let bb := feSq b
  let e  := feSub aa bb
  let c  := feAdd x3 z3
  let d  := feSub x3 z3
  let da := feMul d a
  let cb := feMul c b
  let x3' := feSq (feAdd da cb)
  let z3' := feMul x1 (feSq (feSub da cb))
  let x2' := feMul aa bb
  let z2' := feMul e (feAdd aa (feMul x25519A24 e))
  { x2 := x2', z2 := z2', x3 := x3', z3 := z3', swap := kt }

/-- Strict single-bit ladder transition paired with the current bit mask `pow2 = 2^t`. -/
def montgomeryBitStep (x1 k : Nat) (acc : Nat × LadderState) : Nat × LadderState :=
  let (pow2, st) := acc
  if pow2 == 0 then
    (0, st)
  else
    let kt := (k / pow2) % 2 == 1
    let ⟨x2', z2', x3', z3', sw'⟩ := montgomeryStep x1 st kt
    forceNat x2' fun x2 =>
    forceNat z2' fun z2 =>
    forceNat x3' fun x3 =>
    forceNat z3' fun z3 =>
      (pow2 / 2, { x2 := x2, z2 := z2, x3 := x3, z3 := z3, swap := sw' })

/-- RFC 7748 §5 X25519 scalar multiplication: clamps `scalar`, masks MSB of `uCoord`,
runs the 255-bit Montgomery ladder (bit 254 down to bit 0) with `a24 = 121665`, and
encodes `x2 * z2^(p-2) mod p` in 32 little-endian bytes. -/
def x25519 (scalar uCoord : List UInt8) : List UInt8 :=
  let k  := bytesToNatLe (clampScalar25519 scalar)
  let x1 := decodeUCoordinate uCoord
  let init : LadderState := { x2 := 1, z2 := 0, x3 := x1, z3 := 1, swap := false }
  let kt0 := (k / (2 ^ 254)) % 2 == 1
  let st1 := montgomeryStep x1 init kt0
  let fin := (iterPow2Pair (montgomeryBitStep x1 k) 8 (2 ^ 253, st1)).2
  let x2 := if fin.swap then fin.x3 else fin.x2
  let z2 := if fin.swap then fin.z3 else fin.z2
  natToBytesLe32 (feMul x2 (feInv z2))

/-- Standard Curve25519 basepoint `u = 9` (`[9, 0, ..., 0]`, RFC 7748 §4.1). -/
def x25519Basepoint : List UInt8 :=
  9 :: List.replicate 31 0

/-- X25519 public key derivation `X25519(priv, 9)`. -/
def x25519Base (priv : List UInt8) : List UInt8 :=
  x25519 priv x25519Basepoint

/-- Constant-time-style bitwise OR accumulator across all bytes of a list. -/
def orBytesAcc : List UInt8 → UInt8 → UInt8
  | [], acc => acc
  | b :: bs, acc => orBytesAcc bs (acc ||| b)

/-- Constant-time-style check that a byte list is exactly 32 zero bytes (RFC 7748 §6.1). -/
def isAllZero32 (bs : List UInt8) : Bool :=
  bs.length == 32 && orBytesAcc bs 0 == 0

/-- Fail-closed RFC 7748 X25519 ECDH: returns `none` if `scalar.length ≠ 32`,
`uCoord.length ≠ 32`, or the resulting shared secret is the all-zero low-order output. -/
def x25519Checked (scalar uCoord : List UInt8) : Option (List UInt8) :=
  if scalar.length != 32 || uCoord.length != 32 then
    none
  else
    let shared := x25519 scalar uCoord
    if isAllZero32 shared then none else some shared

/-! ### X25519 Structural, Safety & Fail-Closed Theorems -/

/-- Exact 32-byte output length of `x25519`. -/
theorem x25519_length (scalar uCoord : List UInt8) :
    (x25519 scalar uCoord).length = 32 := by
  unfold x25519
  exact natToBytesLe32_length _

/-- Exact 32-byte output length of `x25519Base`. -/
theorem x25519Base_length (priv : List UInt8) :
    (x25519Base priv).length = 32 :=
  x25519_length priv x25519Basepoint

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

private theorem orBytesAcc_eq_zero_iff (bs : List UInt8) (acc : UInt8) :
    orBytesAcc bs acc = 0 ↔ acc = 0 ∧ ∀ b ∈ bs, b = 0 := by
  induction bs generalizing acc with
  | nil => simp [orBytesAcc]
  | cons b bs ih =>
    simp only [orBytesAcc, List.mem_cons]
    rw [ih (acc ||| b), uint8_or_eq_zero_iff]
    constructor
    · rintro ⟨⟨hacc, hb⟩, hrest⟩
      refine ⟨hacc, ?_⟩
      intro x hx
      cases hx with
      | inl hxb => exact hxb.symm ▸ hb
      | inr hxbs => exact hrest x hxbs
    · rintro ⟨hacc, hall⟩
      exact ⟨⟨hacc, hall b (Or.inl rfl)⟩, fun x hx => hall x (Or.inr hx)⟩

/-- Soundness and completeness of `isAllZero32`: `true` iff `bs = List.replicate 32 0`. -/
theorem isAllZero32_iff (bs : List UInt8) :
    isAllZero32 bs = true ↔ bs = List.replicate 32 0 := by
  unfold isAllZero32
  simp only [Bool.and_eq_true, beq_iff_eq, orBytesAcc_eq_zero_iff, true_and]
  constructor
  · rintro ⟨hlen, hall⟩
    exact List.eq_replicate_iff.mpr ⟨hlen, hall⟩
  · rintro rfl
    exact ⟨List.length_replicate, fun b hb => List.eq_of_mem_replicate hb⟩

/-- **Fail-Closed Length Rejection (`x25519Checked_rejects_short`)**:
`x25519Checked` unconditionally rejects any scalar or u-coordinate whose length is not 32. -/
theorem x25519Checked_rejects_short (scalar uCoord : List UInt8)
    (h : scalar.length ≠ 32 ∨ uCoord.length ≠ 32) :
    x25519Checked scalar uCoord = none := by
  unfold x25519Checked
  cases h with
  | inl hs =>
    have hne : (scalar.length != 32) = true := by simp [bne_iff_ne, hs]
    simp [hne]
  | inr hu =>
    have hne : (uCoord.length != 32) = true := by simp [bne_iff_ne, hu]
    simp [hne]

/-- Any accepted `x25519Checked` shared secret has length 32 and is non-zero. -/
theorem x25519Checked_some_props (scalar uCoord shared : List UInt8)
    (h : x25519Checked scalar uCoord = some shared) :
    shared.length = 32 ∧ shared ≠ List.replicate 32 0 := by
  unfold x25519Checked at h
  by_cases hlen : (scalar.length != 32 || uCoord.length != 32) = true
  · simp [hlen] at h
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hz : isAllZero32 (x25519 scalar uCoord) = true
    · simp [hz] at h
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨x25519_length scalar uCoord, ?_⟩
      intro heq
      exact hz ((isAllZero32_iff _).mpr heq)

private theorem clamp_top_byte_bounds (b : UInt8) :
    64 ≤ ((b &&& 0x7f) ||| 0x40).toNat ∧ ((b &&& 0x7f) ||| 0x40).toNat < 128 := by
  have h1 : (b &&& 0x7f).toNat < 128 := by
    rw [UInt8.toNat_and]
    change b.toNat &&& (2 ^ 7 - 1) < 2 ^ 7
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  rw [UInt8.toNat_or]
  constructor
  · have hbit : ((b &&& 0x7f).toNat ||| (0x40 : UInt8).toNat).testBit 6 = true := by
      rw [Nat.testBit_or]
      have h64 : Nat.testBit (0x40 : UInt8).toNat 6 = true := by decide
      rw [h64, Bool.or_true]
    rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
    have hdiv : ((b &&& 0x7f).toNat ||| (0x40 : UInt8).toNat) / 64 % 2 = 1 := by
      simpa using of_decide_eq_true hbit
    omega
  · exact Nat.or_lt_two_pow (n := 7) h1 (by decide)

private theorem clampScalar25519_top_bit (scalar : List UInt8) :
    (bytesToNatLe (clampScalar25519 scalar) / 2 ^ 254) % 2 = 1 := by
  let p31 : List UInt8 :=
    [ getByteD scalar 0 &&& 0xf8
    , getByteD scalar 1,  getByteD scalar 2,  getByteD scalar 3,  getByteD scalar 4
    , getByteD scalar 5,  getByteD scalar 6,  getByteD scalar 7,  getByteD scalar 8
    , getByteD scalar 9,  getByteD scalar 10, getByteD scalar 11, getByteD scalar 12
    , getByteD scalar 13, getByteD scalar 14, getByteD scalar 15, getByteD scalar 16
    , getByteD scalar 17, getByteD scalar 18, getByteD scalar 19, getByteD scalar 20
    , getByteD scalar 21, getByteD scalar 22, getByteD scalar 23, getByteD scalar 24
    , getByteD scalar 25, getByteD scalar 26, getByteD scalar 27, getByteD scalar 28
    , getByteD scalar 29, getByteD scalar 30 ]
  let top : UInt8 := (getByteD scalar 31 &&& 0x7f) ||| 0x40
  have hsplit : clampScalar25519 scalar = p31 ++ [top] := rfl
  have hp31Len : p31.length = 31 := rfl
  have hlow : bytesToNatLe p31 < 256 ^ 31 := by
    simpa [hp31Len] using bytesToNatLe_lt p31
  have htop := clamp_top_byte_bounds (getByteD scalar 31)
  have hval : bytesToNatLe (clampScalar25519 scalar) =
      bytesToNatLe p31 + 256 ^ 31 * top.toNat := by
    rw [hsplit, bytesToNatLe_append, hp31Len]
    simp only [bytesToNatLe, Nat.mul_zero, Nat.add_zero]
  have hpow : (256 : Nat) ^ 31 = 2 ^ 248 := by decide
  have h254 : (2 : Nat) ^ 254 = 64 * 2 ^ 248 := by decide
  have h255 : (2 : Nat) ^ 255 = 128 * 2 ^ 248 := by decide
  have hge : 2 ^ 254 ≤ bytesToNatLe (clampScalar25519 scalar) := by
    rw [hval, hpow, h254]
    have hmul : 64 * 2 ^ 248 ≤ 2 ^ 248 * top.toNat := by
      rw [Nat.mul_comm (2 ^ 248) top.toNat]
      exact Nat.mul_le_mul_right (2 ^ 248) htop.1
    omega
  have hlt : bytesToNatLe (clampScalar25519 scalar) < 2 ^ 255 := by
    rw [hval, hpow, h255]
    rw [hpow] at hlow
    have hmul : 2 ^ 248 * (top.toNat + 1) ≤ 128 * 2 ^ 248 := by
      rw [Nat.mul_comm (2 ^ 248) (top.toNat + 1)]
      exact Nat.mul_le_mul_right (2 ^ 248) (Nat.succ_le_of_lt htop.2)
    have hexp : 2 ^ 248 * (top.toNat + 1) = 2 ^ 248 * top.toNat + 2 ^ 248 := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hdiv : bytesToNatLe (clampScalar25519 scalar) / 2 ^ 254 = 1 := by
    have hpos : 0 < (2 : Nat) ^ 254 := by decide
    have htwo : 2 * 2 ^ 254 = 2 ^ 255 := by decide
    have hge1 : 1 ≤ bytesToNatLe (clampScalar25519 scalar) / 2 ^ 254 :=
      (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hge)
    have hlt2 : bytesToNatLe (clampScalar25519 scalar) / 2 ^ 254 < 2 :=
      (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [htwo] using hlt)
    omega
  rw [hdiv]

private theorem montgomeryStep_zero_invariant (st : LadderState) (kt : Bool)
    (hz2 : st.z2 = 0) (hz3 : st.z3 = 0) :
    (montgomeryStep 0 st kt).z2 = 0 ∧ (montgomeryStep 0 st kt).z3 = 0 := by
  rcases st with ⟨x2, z2, x3, z3, swap⟩
  dsimp only at hz2 hz3
  subst hz2; subst hz3
  cases swap <;> cases kt <;>
    simp [montgomeryStep, feAdd_zero, feSub_zero, feSub_self, feMul_zero_left]

private theorem montgomeryBitStep_zero_invariant (k : Nat) (acc : Nat × LadderState)
    (hz : acc.2.z2 = 0 ∧ acc.2.z3 = 0) :
    (montgomeryBitStep 0 k acc).2.z2 = 0 ∧ (montgomeryBitStep 0 k acc).2.z3 = 0 := by
  rcases acc with ⟨pow2, st⟩
  dsimp only at hz
  unfold montgomeryBitStep
  by_cases hp : (pow2 == 0) = true
  · simp [hp, hz.1, hz.2]
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    have hstep := montgomeryStep_zero_invariant st ((k / pow2) % 2 == 1) hz.1 hz.2
    rcases hst' : montgomeryStep 0 st ((k / pow2) % 2 == 1) with ⟨x2', z2', x3', z3', sw'⟩
    rw [hst'] at hstep
    simpa only [forceNat_eq] using hstep

private theorem x25519_finish_zero (p : Nat × LadderState)
    (hz : p.2.z2 = 0 ∧ p.2.z3 = 0) :
    natToBytesLe32 (feMul (if p.2.swap then p.2.x3 else p.2.x2)
      (feInv (if p.2.swap then p.2.z3 else p.2.z2))) = List.replicate 32 0 := by
  rcases p with ⟨_, fin⟩
  dsimp only at hz ⊢
  have hzf : (if fin.swap = true then fin.z3 else fin.z2) = 0 := by
    cases fin.swap <;> simp [hz.1, hz.2]
  rw [hzf, feInv_zero, feMul_zero_right]
  rfl

/-- **Universal Low-Order Zero-Point Rejection (`x25519Checked_rejects_zero_point`)**:
for every scalar `scalar : List UInt8`, the all-zero low-order point `List.replicate 32 0`
produces an all-zero Montgomery ladder output and is unconditionally rejected (`none`)
by `x25519Checked`. -/
theorem x25519Checked_rejects_zero_point (scalar : List UInt8) :
    x25519Checked scalar (List.replicate 32 0) = none := by
  by_cases hlen : scalar.length = 32
  · unfold x25519Checked
    have hnotbad :
        (scalar.length != 32 || (List.replicate 32 (0 : UInt8)).length != 32) = false := by
      simp [hlen]
    simp only [hnotbad, Bool.false_eq_true, ↓reduceIte]
    have hx : x25519 scalar (List.replicate 32 0) = List.replicate 32 0 := by
      unfold x25519
      dsimp only
      have hu : decodeUCoordinate (List.replicate 32 0) = 0 := by rfl
      rw [hu]
      have hkt0 : ((bytesToNatLe (clampScalar25519 scalar) / 2 ^ 254) % 2 == 1) = true := by
        simp [clampScalar25519_top_bit scalar]
      rw [hkt0]
      have hstep0 :
          montgomeryStep 0 { x2 := 1, z2 := 0, x3 := 0, z3 := 1, swap := false } true =
            { x2 := 1, z2 := 0, x3 := 0, z3 := 0, swap := true } := by
        rfl
      rw [hstep0]
      have hfin :=
        iterPow2Pair_invariant
          (montgomeryBitStep 0 (bytesToNatLe (clampScalar25519 scalar)))
          (fun p => p.2.z2 = 0 ∧ p.2.z3 = 0)
          (montgomeryBitStep_zero_invariant (bytesToNatLe (clampScalar25519 scalar)))
          8 (2 ^ 253, { x2 := 1, z2 := 0, x3 := 0, z3 := 0, swap := true }) ⟨rfl, rfl⟩
      exact x25519_finish_zero _ hfin
    rw [hx]
    rfl
  · exact x25519Checked_rejects_short scalar (List.replicate 32 0) (Or.inl hlen)

/-! ### RFC 7748 §5.2 & §6.1 X25519 Official Test Vectors -/

/-- RFC 7748 §5.2 Test Vector 1 scalar. -/
def rfc7748Vec1Scalar : List UInt8 :=
  [ 0xa5, 0x46, 0xe3, 0x6b, 0xf0, 0x52, 0x7c, 0x9d,
    0x3b, 0x16, 0x15, 0x4b, 0x82, 0x46, 0x5e, 0xdd,
    0x62, 0x14, 0x4c, 0x0a, 0xc1, 0xfc, 0x5a, 0x18,
    0x50, 0x6a, 0x22, 0x44, 0xba, 0x44, 0x9a, 0xc4 ]

/-- RFC 7748 §5.2 Test Vector 1 input u-coordinate. -/
def rfc7748Vec1U : List UInt8 :=
  [ 0xe6, 0xdb, 0x68, 0x67, 0x58, 0x30, 0x30, 0xdb,
    0x35, 0x94, 0xc1, 0xa4, 0x24, 0xb1, 0x5f, 0x7c,
    0x72, 0x66, 0x24, 0xec, 0x26, 0xb3, 0x35, 0x3b,
    0x10, 0xa9, 0x03, 0xa6, 0xd0, 0xab, 0x1c, 0x4c ]

/-- RFC 7748 §5.2 Test Vector 1 expected output u-coordinate. -/
def rfc7748Vec1Expected : List UInt8 :=
  [ 0xc3, 0xda, 0x55, 0x37, 0x9d, 0xe9, 0xc6, 0x90,
    0x8e, 0x94, 0xea, 0x4d, 0xf2, 0x8d, 0x08, 0x4f,
    0x32, 0xec, 0xcf, 0x03, 0x49, 0x1c, 0x71, 0xf7,
    0x54, 0xb4, 0x07, 0x55, 0x77, 0xa2, 0x85, 0x52 ]

/-- **RFC 7748 §5.2 X25519 Test Vector 1 (`x25519_rfc7748_vector1`)**:
kernel-checked exact 32-byte match with RFC 7748 §5.2 Vector 1. -/
theorem x25519_rfc7748_vector1 :
    x25519 rfc7748Vec1Scalar rfc7748Vec1U = rfc7748Vec1Expected := by
  rfl

/-- RFC 7748 §5.2 Test Vector 2 scalar. -/
def rfc7748Vec2Scalar : List UInt8 :=
  [ 0x4b, 0x66, 0xe9, 0xd4, 0xd1, 0xb4, 0x67, 0x3c,
    0x5a, 0xd2, 0x26, 0x91, 0x95, 0x7d, 0x6a, 0xf5,
    0xc1, 0x1b, 0x64, 0x21, 0xe0, 0xea, 0x01, 0xd4,
    0x2c, 0xa4, 0x16, 0x9e, 0x79, 0x18, 0xba, 0x0d ]

/-- RFC 7748 §5.2 Test Vector 2 input u-coordinate. -/
def rfc7748Vec2U : List UInt8 :=
  [ 0xe5, 0x21, 0x0f, 0x12, 0x78, 0x68, 0x11, 0xd3,
    0xf4, 0xb7, 0x95, 0x9d, 0x05, 0x38, 0xae, 0x2c,
    0x31, 0xdb, 0xe7, 0x10, 0x6f, 0xc0, 0x3c, 0x3e,
    0xfc, 0x4c, 0xd5, 0x49, 0xc7, 0x15, 0xa4, 0x93 ]

/-- RFC 7748 §5.2 Test Vector 2 expected output u-coordinate. -/
def rfc7748Vec2Expected : List UInt8 :=
  [ 0x95, 0xcb, 0xde, 0x94, 0x76, 0xe8, 0x90, 0x7d,
    0x7a, 0xad, 0xe4, 0x5c, 0xb4, 0xb8, 0x73, 0xf8,
    0x8b, 0x59, 0x5a, 0x68, 0x79, 0x9f, 0xa1, 0x52,
    0xe6, 0xf8, 0xf7, 0x64, 0x7a, 0xac, 0x79, 0x57 ]

/-- **RFC 7748 §5.2 X25519 Test Vector 2 (`x25519_rfc7748_vector2`)**:
kernel-checked exact 32-byte match with RFC 7748 §5.2 Vector 2. -/
theorem x25519_rfc7748_vector2 :
    x25519 rfc7748Vec2Scalar rfc7748Vec2U = rfc7748Vec2Expected := by
  rfl

/-- RFC 7748 §6.1 Alice's private key. -/
def rfc7748AlicePriv : List UInt8 :=
  [ 0x77, 0x07, 0x6d, 0x0a, 0x73, 0x18, 0xa5, 0x7d,
    0x3c, 0x16, 0xc1, 0x72, 0x51, 0xb2, 0x66, 0x45,
    0xdf, 0x4c, 0x2f, 0x87, 0xeb, 0xc0, 0x99, 0x2a,
    0xb1, 0x77, 0xfb, 0xa5, 0x1d, 0xb9, 0x2c, 0x2a ]

/-- RFC 7748 §6.1 Alice's expected public key. -/
def rfc7748AlicePubExpected : List UInt8 :=
  [ 0x85, 0x20, 0xf0, 0x09, 0x89, 0x30, 0xa7, 0x54,
    0x74, 0x8b, 0x7d, 0xdc, 0xb4, 0x3e, 0xf7, 0x5a,
    0x0d, 0xbf, 0x3a, 0x0d, 0x26, 0x38, 0x1a, 0xf4,
    0xeb, 0xa4, 0xa9, 0x8e, 0xaa, 0x9b, 0x4e, 0x6a ]

/-- RFC 7748 §6.1 Bob's private key. -/
def rfc7748BobPriv : List UInt8 :=
  [ 0x5d, 0xab, 0x08, 0x7e, 0x62, 0x4a, 0x8a, 0x4b,
    0x79, 0xe1, 0x7f, 0x8b, 0x83, 0x80, 0x0e, 0xe6,
    0x6f, 0x3b, 0xb1, 0x29, 0x26, 0x18, 0xb6, 0xfd,
    0x1c, 0x2f, 0x8b, 0x27, 0xff, 0x88, 0xe0, 0xeb ]

/-- RFC 7748 §6.1 Bob's expected public key. -/
def rfc7748BobPubExpected : List UInt8 :=
  [ 0xde, 0x9e, 0xdb, 0x7d, 0x7b, 0x7d, 0xc1, 0xb4,
    0xd3, 0x5b, 0x61, 0xc2, 0xec, 0xe4, 0x35, 0x37,
    0x3f, 0x83, 0x43, 0xc8, 0x5b, 0x78, 0x67, 0x4d,
    0xad, 0xfc, 0x7e, 0x14, 0x6f, 0x88, 0x2b, 0x4f ]

/-- RFC 7748 §6.1 expected shared secret between Alice and Bob. -/
def rfc7748SharedExpected : List UInt8 :=
  [ 0x4a, 0x5d, 0x9d, 0x5b, 0xa4, 0xce, 0x2d, 0xe1,
    0x72, 0x8e, 0x3b, 0xf4, 0x80, 0x35, 0x0f, 0x25,
    0xe0, 0x7e, 0x21, 0xc9, 0x47, 0xd1, 0x9e, 0x33,
    0x76, 0xf0, 0x9b, 0x3c, 0x1e, 0x16, 0x17, 0x42 ]

/-- **RFC 7748 §6.1 Alice/Bob X25519 Diffie-Hellman Agreement (`x25519_rfc7748_dh_agreement`)**:
kernel-checked proof of exact Alice public key, exact Bob public key, and bilateral
`x25519Checked` agreement on the exact RFC 7748 §6.1 shared secret. -/
theorem x25519_rfc7748_dh_agreement :
    x25519Base rfc7748AlicePriv = rfc7748AlicePubExpected ∧
    x25519Base rfc7748BobPriv = rfc7748BobPubExpected ∧
    x25519Checked rfc7748AlicePriv rfc7748BobPubExpected = some rfc7748SharedExpected ∧
    x25519Checked rfc7748BobPriv rfc7748AlicePubExpected = some rfc7748SharedExpected :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. FIPS 180-4 SHA-512 (`sha512`) -/

/-- 64-bit cyclic right rotation `x >>>ᵣ n` (FIPS 180-4 §3.2). -/
def rotr64 (x n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

/-- SHA-512 choice function `Ch(x, y, z)` (FIPS 180-4 §4.1.3). -/
def ch64 (x y z : UInt64) : UInt64 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

/-- SHA-512 majority function `Maj(x, y, z)` (FIPS 180-4 §4.1.3). -/
def maj64 (x y z : UInt64) : UInt64 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- SHA-512 `Σ0(x) = ROTR^28(x) ⊕ ROTR^34(x) ⊕ ROTR^39(x)` (FIPS 180-4 §4.1.3). -/
def bigSigma0 (x : UInt64) : UInt64 :=
  rotr64 x 28 ^^^ rotr64 x 34 ^^^ rotr64 x 39

/-- SHA-512 `Σ1(x) = ROTR^14(x) ⊕ ROTR^18(x) ⊕ ROTR^41(x)` (FIPS 180-4 §4.1.3). -/
def bigSigma1 (x : UInt64) : UInt64 :=
  rotr64 x 14 ^^^ rotr64 x 18 ^^^ rotr64 x 41

/-- SHA-512 `σ0(x) = ROTR^1(x) ⊕ ROTR^8(x) ⊕ SHR^7(x)` (FIPS 180-4 §4.1.3). -/
def smallSigma0 (x : UInt64) : UInt64 :=
  rotr64 x 1 ^^^ rotr64 x 8 ^^^ (x >>> 7)

/-- SHA-512 `σ1(x) = ROTR^19(x) ⊕ ROTR^61(x) ⊕ SHR^6(x)` (FIPS 180-4 §4.1.3). -/
def smallSigma1 (x : UInt64) : UInt64 :=
  rotr64 x 19 ^^^ rotr64 x 61 ^^^ (x >>> 6)

/-- Encode a `UInt64` into 8 big-endian bytes. -/
def u64ToBeBytes (v : UInt64) : List UInt8 :=
  [ (v >>> 56).toUInt8, (v >>> 48).toUInt8, (v >>> 40).toUInt8, (v >>> 32).toUInt8
  , (v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8,  v.toUInt8 ]

/-- Peel one big-endian `UInt64` word (8 bytes) from the head of a byte list. -/
def readU64BeHead : List UInt8 → UInt64 × List UInt8
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    let w :=
      (b0.toUInt64 <<< 56) ||| (b1.toUInt64 <<< 48) |||
      (b2.toUInt64 <<< 40) ||| (b3.toUInt64 <<< 32) |||
      (b4.toUInt64 <<< 24) ||| (b5.toUInt64 <<< 16) |||
      (b6.toUInt64 <<< 8)  |||  b7.toUInt64
    forceU64 w fun wf => (wf, rest)
  | bs =>
    let w :=
      ((getByteD bs 0).toUInt64 <<< 56) ||| ((getByteD bs 1).toUInt64 <<< 48) |||
      ((getByteD bs 2).toUInt64 <<< 40) ||| ((getByteD bs 3).toUInt64 <<< 32) |||
      ((getByteD bs 4).toUInt64 <<< 24) ||| ((getByteD bs 5).toUInt64 <<< 16) |||
      ((getByteD bs 6).toUInt64 <<< 8)  |||  (getByteD bs 7).toUInt64
    (w, bs.drop 8)

/-- 8-word (512-bit) SHA-512 hash state. -/
structure Sha512State where
  h0 : UInt64
  h1 : UInt64
  h2 : UInt64
  h3 : UInt64
  h4 : UInt64
  h5 : UInt64
  h6 : UInt64
  h7 : UInt64
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- FIPS 180-4 §5.3.5 initial SHA-512 hash value `H^(0)`. -/
def Sha512State.init : Sha512State :=
  { h0 := 0x6a09e667f3bcc908, h1 := 0xbb67ae8584caa73b
    h2 := 0x3c6ef372fe94f82b, h3 := 0xa54ff53a5f1d36f1
    h4 := 0x510e527fade682d1, h5 := 0x9b05688c2b3e6c1f
    h6 := 0x1f83d9abfb41bd6b, h7 := 0x5be0cd19137e2179 }

/-- Word-wise wrapping 64-bit addition of two SHA-512 states. -/
def Sha512State.add (a b : Sha512State) : Sha512State :=
  { h0 := a.h0 + b.h0, h1 := a.h1 + b.h1, h2 := a.h2 + b.h2, h3 := a.h3 + b.h3
    h4 := a.h4 + b.h4, h5 := a.h5 + b.h5, h6 := a.h6 + b.h6, h7 := a.h7 + b.h7 }

/-- Serialize a SHA-512 state into 64 big-endian bytes. -/
def Sha512State.toBeBytes (st : Sha512State) : List UInt8 :=
  u64ToBeBytes st.h0 ++ u64ToBeBytes st.h1 ++ u64ToBeBytes st.h2 ++ u64ToBeBytes st.h3 ++
  u64ToBeBytes st.h4 ++ u64ToBeBytes st.h5 ++ u64ToBeBytes st.h6 ++ u64ToBeBytes st.h7

/-- 16-word sliding message schedule window `(W_t, W_{t+1}, ..., W_{t+15})`. -/
structure Sha512Window where
  w0  : UInt64
  w1  : UInt64
  w2  : UInt64
  w3  : UInt64
  w4  : UInt64
  w5  : UInt64
  w6  : UInt64
  w7  : UInt64
  w8  : UInt64
  w9  : UInt64
  w10 : UInt64
  w11 : UInt64
  w12 : UInt64
  w13 : UInt64
  w14 : UInt64
  w15 : UInt64
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- FIPS 180-4 §4.2.3 SHA-512 round constants `K_0 .. K_79`. -/
def sha512K : List UInt64 :=
  [ 0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc
  , 0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118
  , 0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2
  , 0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694
  , 0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65
  , 0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5
  , 0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4
  , 0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70
  , 0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df
  , 0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b
  , 0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30
  , 0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8
  , 0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8
  , 0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3
  , 0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec
  , 0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b
  , 0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178
  , 0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b
  , 0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c
  , 0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817 ]

/-- Single SHA-512 compression round advancing both the 8-word working state and the
16-word sliding message schedule (`W_{t+16} = σ1(W_{t+14}) + W_{t+9} + σ0(W_{t+1}) + W_t`). -/
def sha512RoundStep (acc : List UInt64 × Sha512State × Sha512Window) :
    List UInt64 × Sha512State × Sha512Window :=
  match acc with
  | ([], st, w) => ([], st, w)
  | (k :: ks, st, w) =>
    let t1 := st.h7 + bigSigma1 st.h4 + ch64 st.h4 st.h5 st.h6 + k + w.w0
    let t2 := bigSigma0 st.h0 + maj64 st.h0 st.h1 st.h2
    let h0' := t1 + t2
    let h4' := st.h3 + t1
    let wNext := smallSigma1 w.w14 + w.w9 + smallSigma0 w.w1 + w.w0
    forceU64 h0' fun h0f =>
    forceU64 h4' fun h4f =>
    forceU64 wNext fun wnf =>
      (ks,
       { h0 := h0f, h1 := st.h0, h2 := st.h1, h3 := st.h2
         h4 := h4f, h5 := st.h4, h6 := st.h5, h7 := st.h6 },
       { w0  := w.w1,  w1  := w.w2,  w2  := w.w3,  w3  := w.w4
         w4  := w.w5,  w5  := w.w6,  w6  := w.w7,  w7  := w.w8
         w8  := w.w9,  w9  := w.w10, w10 := w.w11, w11 := w.w12
         w12 := w.w13, w13 := w.w14, w14 := w.w15, w15 := wnf })

/-- Single 1024-bit SHA-512 block compression function (`64 + 16 = 80` rounds). -/
def sha512Compress (st : Sha512State) (win : Sha512Window) : Sha512State :=
  let s1 := iterPow2Triple sha512RoundStep 6 (sha512K, st, win)
  let s2 := iterPow2Triple sha512RoundStep 4 s1
  let res := s2.2.1.add st
  forceU64 res.h0 fun h0 => forceU64 res.h1 fun h1 =>
  forceU64 res.h2 fun h2 => forceU64 res.h3 fun h3 =>
  forceU64 res.h4 fun h4 => forceU64 res.h5 fun h5 =>
  forceU64 res.h6 fun h6 => forceU64 res.h7 fun h7 =>
    { h0, h1, h2, h3, h4, h5, h6, h7 }

/-- Peel a 128-byte (16-word) SHA-512 message block in a single linear pass. -/
def readSha512Block (bs : List UInt8) : Sha512Window × List UInt8 :=
  let (w0,  bs) := readU64BeHead bs
  let (w1,  bs) := readU64BeHead bs
  let (w2,  bs) := readU64BeHead bs
  let (w3,  bs) := readU64BeHead bs
  let (w4,  bs) := readU64BeHead bs
  let (w5,  bs) := readU64BeHead bs
  let (w6,  bs) := readU64BeHead bs
  let (w7,  bs) := readU64BeHead bs
  let (w8,  bs) := readU64BeHead bs
  let (w9,  bs) := readU64BeHead bs
  let (w10, bs) := readU64BeHead bs
  let (w11, bs) := readU64BeHead bs
  let (w12, bs) := readU64BeHead bs
  let (w13, bs) := readU64BeHead bs
  let (w14, bs) := readU64BeHead bs
  let (w15, bs) := readU64BeHead bs
  ({ w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15 }, bs)

/-- Structurally recursive multi-block SHA-512 loop. -/
def sha512BlocksFuel : Nat → Sha512State → List UInt8 → Sha512State
  | 0, st, _ => st
  | _, st, [] => st
  | fuel + 1, st, b :: bs =>
    let (win, rest) := readSha512Block (b :: bs)
    sha512BlocksFuel fuel (sha512Compress st win) rest

/-- Flat `n`-byte zero list for `n < 128` (zero recursion depth in kernel WHNF). -/
def zerosLt128 (n : Nat) : List UInt8 :=
  let z1  : List UInt8 := [0]
  let z2  : List UInt8 := [0, 0]
  let z4  : List UInt8 := [0, 0, 0, 0]
  let z8  : List UInt8 := [0, 0, 0, 0, 0, 0, 0, 0]
  let z16 : List UInt8 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let z32 := z16 ++ z16
  let z64 := z32 ++ z32
  (if n % 2 == 1 then z1 else []) ++
  ((if (n / 2) % 2 == 1 then z2 else []) ++
  ((if (n / 4) % 2 == 1 then z4 else []) ++
  ((if (n / 8) % 2 == 1 then z8 else []) ++
  ((if (n / 16) % 2 == 1 then z16 else []) ++
  ((if (n / 32) % 2 == 1 then z32 else []) ++
   (if (n / 64) % 2 == 1 then z64 else []))))))

/-- FIPS 180-4 §5.1.2 SHA-512 padding: appends `0x80`, zero-pads to `112 mod 128` bytes,
and appends the 128-bit big-endian bit length. -/
def sha512Pad (msg : List UInt8) : List UInt8 :=
  let len := msg.length
  let zeroPad := (239 - len % 128) % 128
  let bitLen := len * 8
  let hi64 := UInt64.ofNat (bitLen / 18446744073709551616)
  let lo64 := UInt64.ofNat (bitLen % 18446744073709551616)
  msg ++ (0x80 :: (zerosLt128 zeroPad ++ (u64ToBeBytes hi64 ++ u64ToBeBytes lo64)))

/-- FIPS 180-4 SHA-512 final 8-word hash state (already forced to flat `UInt64` words). -/
def sha512State (msg : List UInt8) : Sha512State :=
  let padded := sha512Pad msg
  sha512BlocksFuel (msg.length / 128 + 2) Sha512State.init padded

/-- FIPS 180-4 SHA-512 cryptographic hash: returns a 64-byte big-endian digest. -/
def sha512 (msg : List UInt8) : List UInt8 :=
  (sha512State msg).toBeBytes

/-- Exact 64-byte digest length of `sha512` for all messages. -/
theorem sha512_length (msg : List UInt8) :
    (sha512 msg).length = 64 := by
  unfold sha512 Sha512State.toBeBytes u64ToBeBytes
  rfl

/-! ### FIPS 180-4 SHA-512 Official Test Vectors -/

/-- FIPS 180-4 expected SHA-512 digest of the empty message `""`. -/
def sha512EmptyExpected : List UInt8 :=
  [ 0xcf, 0x83, 0xe1, 0x35, 0x7e, 0xef, 0xb8, 0xbd,
    0xf1, 0x54, 0x28, 0x50, 0xd6, 0x6d, 0x80, 0x07,
    0xd6, 0x20, 0xe4, 0x05, 0x0b, 0x57, 0x15, 0xdc,
    0x83, 0xf4, 0xa9, 0x21, 0xd3, 0x6c, 0xe9, 0xce,
    0x47, 0xd0, 0xd1, 0x3c, 0x5d, 0x85, 0xf2, 0xb0,
    0xff, 0x83, 0x18, 0xd2, 0x87, 0x7e, 0xec, 0x2f,
    0x63, 0xb9, 0x31, 0xbd, 0x47, 0x41, 0x7a, 0x81,
    0xa5, 0x38, 0x32, 0x7a, 0xf9, 0x27, 0xda, 0x3e ]

/-- **FIPS 180-4 SHA-512 Empty Vector (`sha512_empty_vector`)**:
kernel-checked exact 64-byte SHA-512 digest of `""`. -/
theorem sha512_empty_vector :
    sha512 [] = sha512EmptyExpected := by
  rfl

/-- FIPS 180-4 expected SHA-512 digest of `"abc"` (`[0x61, 0x62, 0x63]`). -/
def sha512AbcExpected : List UInt8 :=
  [ 0xdd, 0xaf, 0x35, 0xa1, 0x93, 0x61, 0x7a, 0xba,
    0xcc, 0x41, 0x73, 0x49, 0xae, 0x20, 0x41, 0x31,
    0x12, 0xe6, 0xfa, 0x4e, 0x89, 0xa9, 0x7e, 0xa2,
    0x0a, 0x9e, 0xee, 0xe6, 0x4b, 0x55, 0xd3, 0x9a,
    0x21, 0x92, 0x99, 0x2a, 0x27, 0x4f, 0xc1, 0xa8,
    0x36, 0xba, 0x3c, 0x23, 0xa3, 0xfe, 0xeb, 0xbd,
    0x45, 0x4d, 0x44, 0x23, 0x64, 0x3c, 0xe8, 0x0e,
    0x2a, 0x9a, 0xc9, 0x4f, 0xa5, 0x4c, 0xa4, 0x9f ]

/-- **FIPS 180-4 SHA-512 `"abc"` Vector (`sha512_abc_vector`)**:
kernel-checked exact 64-byte SHA-512 digest of `"abc"`. -/
theorem sha512_abc_vector :
    sha512 [0x61, 0x62, 0x63] = sha512AbcExpected := by
  rfl

/-! ## 3. RFC 8032 Ed25519 Digital Signatures -/

/-- Prime subgroup order `L = 2^252 + 27742317777372353535851937790883648493` (RFC 8032 §5.1). -/
def ed25519L : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

/-- Twisted Edwards parameter `d = -121665 / 121666 mod p25519` (RFC 8032 §5.1). -/
def ed25519D : Nat :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- Precomputed `2 * d mod p25519` for extended-coordinate addition. -/
def ed25519D2 : Nat :=
  16295367250680780974490674513165176452449235426866156013048779062215315747161

/-- Precomputed `sqrt(-1) = 2 ^ ((p25519 - 1) / 4) mod p25519` (RFC 8032 §5.1). -/
def ed25519SqrtM1 : Nat :=
  19681161376707505956807079304988542015446066515923890162744021073123829784752

/-- Ed25519 basepoint affine `X(B)` (positive/even root for `Y(B) = 4/5`, RFC 8032 §5.1). -/
def ed25519BaseX : Nat :=
  15112221349535400772501151409588531511454012693041857206046113283949847762202

/-- Ed25519 basepoint affine `Y(B) = 4 / 5 mod p25519` (RFC 8032 §5.1). -/
def ed25519BaseY : Nat :=
  46316835694926478169428394003475163141307993866256225615783033603165251855960

/-- Ed25519 basepoint extended coordinate `T(B) = X(B) * Y(B) mod p25519`. -/
def ed25519BaseT : Nat :=
  46827403850823179245072216630277197565144205554125654976674165829533817101731

/-- Algebraic certification of the precomputed Ed25519 curve constants (`d`, `2d`, `sqrt(-1)`,
and basepoint `(B_x, B_y, B_t)` on `-x^2 + y^2 = 1 + d*x^2*y^2`). -/
theorem ed25519_constants_valid :
    feMul ed25519D 121666 = feSub 0 121665 ∧
    ed25519D2 = feAdd ed25519D ed25519D ∧
    feSq ed25519SqrtM1 = p25519 - 1 ∧
    feMul ed25519BaseY 5 = 4 ∧
    feSub (feSq ed25519BaseY) (feSq ed25519BaseX) =
      feAdd 1 (feMul ed25519D (feMul (feSq ed25519BaseX) (feSq ed25519BaseY))) ∧
    ed25519BaseT = feMul ed25519BaseX ed25519BaseY ∧
    ed25519BaseX % 2 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Extended homogeneous twisted Edwards coordinates `(X : Y : Z : T)` representing
affine point `(X/Z, Y/Z)` with invariant `X * Y ≡ Z * T (mod p25519)` (RFC 8032 §5.1.4). -/
structure EdPoint where
  x : Nat
  y : Nat
  z : Nat
  t : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Neutral element `(0, 1, 1, 0)` on Ed25519. -/
def edIdentity : EdPoint :=
  { x := 0, y := 1, z := 1, t := 0 }

/-- Standard Ed25519 basepoint `B` in extended coordinates (RFC 8032 §5.1). -/
def edBasepoint : EdPoint :=
  { x := ed25519BaseX, y := ed25519BaseY, z := 1, t := ed25519BaseT }

/-- Complete unified extended twisted Edwards point addition for `a = -1` (RFC 8032 §5.1.4). -/
def edAdd (p q : EdPoint) : EdPoint :=
  forceNat (feMul (feSub p.y p.x) (feSub q.y q.x)) fun a =>
  forceNat (feMul (feAdd p.y p.x) (feAdd q.y q.x)) fun b =>
  forceNat (feMul (feMul p.t ed25519D2) q.t) fun c =>
  forceNat (feMul (feMul p.z 2) q.z) fun d =>
  forceNat (feSub b a) fun e =>
  forceNat (feSub d c) fun f =>
  forceNat (feAdd d c) fun g =>
  forceNat (feAdd b a) fun h =>
    { x := feMul e f
      y := feMul g h
      z := feMul f g
      t := feMul e h }

/-- Extended twisted Edwards point doubling for `a = -1` (RFC 8032 §5.1.4). -/
def edDouble (p : EdPoint) : EdPoint :=
  forceNat (feSq p.x) fun a =>
  forceNat (feSq p.y) fun b =>
  forceNat (feMul 2 (feSq p.z)) fun c =>
  forceNat (feAdd a b) fun h =>
  forceNat (feSub h (feSq (feAdd p.x p.y))) fun e =>
  forceNat (feSub a b) fun g =>
  forceNat (feAdd c g) fun f =>
    { x := feMul e f
      y := feMul g h
      z := feMul f g
      t := feMul e h }

/-- Strict binary-tree LSB-first double-and-add scalar multiplication (`2^d` bit steps
with WHNF recursion depth `d`). -/
def edScalarMulTree : Nat → Nat → EdPoint → EdPoint → Nat × EdPoint × EdPoint
  | 0, s, cur, acc =>
    if s == 0 then (0, cur, acc)
    else
      let ⟨ax0, ay0, az0, at0⟩ := if s % 2 == 1 then edAdd acc cur else acc
      let ⟨cx0, cy0, cz0, ct0⟩ := edDouble cur
      forceNat ax0 fun ax =>
      forceNat ay0 fun ay =>
      forceNat az0 fun az =>
      forceNat at0 fun at' =>
      forceNat cx0 fun cx =>
      forceNat cy0 fun cy =>
      forceNat cz0 fun cz =>
      forceNat ct0 fun ct =>
        (s / 2,
         { x := cx, y := cy, z := cz, t := ct },
         { x := ax, y := ay, z := az, t := at' })
  | d + 1, s, cur, acc =>
    if s == 0 then (0, cur, acc)
    else
      let (s1, cur1, acc1) := edScalarMulTree d s cur acc
      edScalarMulTree d s1 cur1 acc1

/-- Scalar multiplication `[s] P` on Ed25519 (reducing `s` modulo the full curve order
`8 * ed25519L < 2^256`, preserving exact torsion behavior for all points on the curve). -/
def edScalarMul (s : Nat) (p : EdPoint) : EdPoint :=
  forceNat (s % (8 * ed25519L)) fun sm =>
    (edScalarMulTree 8 sm p edIdentity).2.2

/-- Projective equality check on extended Ed25519 points without modular inversion. -/
def edPointEq (p q : EdPoint) : Bool :=
  p.z % p25519 != 0 &&
  q.z % p25519 != 0 &&
  feMul p.x q.z == feMul q.x p.z &&
  feMul p.y q.z == feMul q.y p.z

/-- RFC 8032 §5.1.2 canonical 256-bit encoded point integer `y + (x % 2) * 2^255`. -/
def edEncodePointNat (p : EdPoint) : Nat :=
  let ⟨px, py, pz, _⟩ := p
  forceNat (feInv pz) fun zinv =>
  forceNat (feMul px zinv) fun x =>
  forceNat (feMul py zinv) fun y =>
    y + (x % 2) * (2 ^ 255)

/-- RFC 8032 §5.1.2 canonical 32-byte point encoding: little-endian `y` with bit 255 set
to the parity bit `x % 2`. -/
def edEncodePoint (p : EdPoint) : List UInt8 :=
  natToBytesLe32 (edEncodePointNat p)

/-- Exact 32-byte output length of `edEncodePoint`. -/
theorem edEncodePoint_length (p : EdPoint) :
    (edEncodePoint p).length = 32 := by
  unfold edEncodePoint
  exact natToBytesLe32_length _

/-- RFC 8032 §5.1.3 strict canonical 32-byte point decoding:
rejects non-32-byte inputs, non-canonical `y ≥ p25519`, points with no square root
`x^2 = (y^2 - 1) / (d*y^2 + 1)`, and non-canonical negative zero (`x = 0 ∧ signBit = 1`). -/
def edDecodePoint (bs : List UInt8) : Option EdPoint :=
  if bs.length != 32 then
    none
  else
    forceNat (bytesToNatLe bs) fun n =>
    let signBit := (n / (2 ^ 255)) % 2
    let y       := n % (2 ^ 255)
    if y >= p25519 then
      none
    else
      forceNat (feSq y) fun y2 =>
      forceNat (feSub y2 1) fun u =>
      forceNat (feAdd (feMul ed25519D y2) 1) fun v =>
      forceNat (feMul (feSq v) v) fun v3 =>
      forceNat (feMul (feSq v3) v) fun v7 =>
      forceNat (feMul (feMul u v3) (fePow (feMul u v7) ((p25519 - 5) / 8))) fun x0 =>
      forceNat (feMul v (feSq x0)) fun vx2 =>
      let xOpt : Option Nat :=
        if vx2 == u then some x0
        else if vx2 == feSub 0 u then some (feMul x0 ed25519SqrtM1)
        else none
      match xOpt with
      | none => none
      | some xRaw =>
        forceNat xRaw fun xf =>
        if xf == 0 && signBit == 1 then
          none
        else
          let x := if xf % 2 != signBit then feSub 0 xf else xf
          forceNat x fun xfin =>
          forceNat (feMul xfin y) fun tfin =>
            some { x := xfin, y := y, z := 1, t := tfin }

/-- Force a `Sha512State` to WHNF before continuing (`forceSha512State st k = k st`),
keeping SHA-512 reduction at depth 0 before downstream Ed25519 arithmetic. -/
def forceSha512State {α : Type} (st : Sha512State) (k : Sha512State → α) : α :=
  match st with
  | ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ => k ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private theorem forceSha512State_eq {α : Type} (st : Sha512State) (k : Sha512State → α) :
    forceSha512State st k = k st := by
  cases st; rfl

/-- First 32 bytes (lower 4 words) of a `Sha512State`. -/
def Sha512State.loBeBytes (st : Sha512State) : List UInt8 :=
  u64ToBeBytes st.h0 ++ u64ToBeBytes st.h1 ++ u64ToBeBytes st.h2 ++ u64ToBeBytes st.h3

/-- Last 32 bytes (upper 4 words) of a `Sha512State`. -/
def Sha512State.hiBeBytes (st : Sha512State) : List UInt8 :=
  u64ToBeBytes st.h4 ++ u64ToBeBytes st.h5 ++ u64ToBeBytes st.h6 ++ u64ToBeBytes st.h7

/-- Little-endian `Nat` value of the 8 big-endian bytes of a `UInt64` word
(`bytesToNatLe (u64ToBeBytes v)`). -/
def u64BeBytesToNatLe (v : UInt64) : Nat :=
  ((v >>> 56).toUInt8).toNat +
  256 * (((v >>> 48).toUInt8).toNat +
  256 * (((v >>> 40).toUInt8).toNat +
  256 * (((v >>> 32).toUInt8).toNat +
  256 * (((v >>> 24).toUInt8).toNat +
  256 * (((v >>> 16).toUInt8).toNat +
  256 * (((v >>> 8).toUInt8).toNat +
  256 * v.toUInt8.toNat))))))

/-- Flat depth-1 little-endian 512-bit integer decoding of a `Sha512State`
(equal to `bytesToNatLe st.toBeBytes`). -/
def Sha512State.toNatLe (st : Sha512State) : Nat :=
  forceNat (u64BeBytesToNatLe st.h0) fun n0 =>
  forceNat (u64BeBytesToNatLe st.h1) fun n1 =>
  forceNat (u64BeBytesToNatLe st.h2) fun n2 =>
  forceNat (u64BeBytesToNatLe st.h3) fun n3 =>
  forceNat (u64BeBytesToNatLe st.h4) fun n4 =>
  forceNat (u64BeBytesToNatLe st.h5) fun n5 =>
  forceNat (u64BeBytesToNatLe st.h6) fun n6 =>
  forceNat (u64BeBytesToNatLe st.h7) fun n7 =>
    n0 + 18446744073709551616 *
    (n1 + 18446744073709551616 *
    (n2 + 18446744073709551616 *
    (n3 + 18446744073709551616 *
    (n4 + 18446744073709551616 *
    (n5 + 18446744073709551616 *
    (n6 + 18446744073709551616 * n7))))))

private theorem u64BeBytesToNatLe_eq (v : UInt64) :
    u64BeBytesToNatLe v = bytesToNatLe (u64ToBeBytes v) := by
  simp [u64BeBytesToNatLe, u64ToBeBytes, bytesToNatLe]

private theorem u64ToBeBytes_length (v : UInt64) :
    (u64ToBeBytes v).length = 8 := rfl

/-- Refinement proof: `Sha512State.toNatLe` equals `bytesToNatLe st.toBeBytes` for all states. -/
theorem Sha512State.toNatLe_eq (st : Sha512State) :
    st.toNatLe = bytesToNatLe st.toBeBytes := by
  unfold Sha512State.toNatLe Sha512State.toBeBytes
  simp only [forceNat_eq, u64BeBytesToNatLe_eq]
  have h8 : (256 : Nat) ^ 8 = 18446744073709551616 := by decide
  have h16 : (256 : Nat) ^ 16 = 18446744073709551616 * 18446744073709551616 := by decide
  have h24 : (256 : Nat) ^ 24 = 18446744073709551616 ^ 3 := by decide
  have h32 : (256 : Nat) ^ 32 = 18446744073709551616 ^ 4 := by decide
  have h40 : (256 : Nat) ^ 40 = 18446744073709551616 ^ 5 := by decide
  have h48 : (256 : Nat) ^ 48 = 18446744073709551616 ^ 6 := by decide
  have h56 : (256 : Nat) ^ 56 = 18446744073709551616 ^ 7 := by decide
  simp only [bytesToNatLe_append, List.length_append, u64ToBeBytes_length]
  rw [h8, h16, h24, h32, h40, h48, h56]
  generalize bytesToNatLe (u64ToBeBytes st.h0) = a0
  generalize bytesToNatLe (u64ToBeBytes st.h1) = a1
  generalize bytesToNatLe (u64ToBeBytes st.h2) = a2
  generalize bytesToNatLe (u64ToBeBytes st.h3) = a3
  generalize bytesToNatLe (u64ToBeBytes st.h4) = a4
  generalize bytesToNatLe (u64ToBeBytes st.h5) = a5
  generalize bytesToNatLe (u64ToBeBytes st.h6) = a6
  generalize bytesToNatLe (u64ToBeBytes st.h7) = a7
  omega

/-- RFC 8032 §5.1.5 Ed25519 public key derivation from a 32-byte private seed. -/
def ed25519PublicKey (seed32 : List UInt8) : List UInt8 :=
  forceSha512State (sha512State seed32) fun hst =>
  forceNat (bytesToNatLe (clampScalar25519 hst.loBeBytes)) fun s =>
    edEncodePoint (edScalarMul s edBasepoint)

/-- RFC 8032 §5.1.6 deterministic Ed25519 signing: returns a 64-byte signature
`enc(R) ++ le32(S)`. -/
def ed25519Sign (seed32 msg : List UInt8) : List UInt8 :=
  forceSha512State (sha512State seed32) fun hst =>
  forceNat (bytesToNatLe (clampScalar25519 hst.loBeBytes)) fun s =>
  forceNat (edEncodePointNat (edScalarMul s edBasepoint)) fun pubNat =>
  let pub := natToBytesLe32 pubNat
  forceSha512State (sha512State (hst.hiBeBytes ++ msg)) fun rst =>
  forceNat (rst.toNatLe % ed25519L) fun r =>
  forceNat (edEncodePointNat (edScalarMul r edBasepoint)) fun rNat =>
  let rEnc := natToBytesLe32 rNat
  forceSha512State (sha512State (rEnc ++ pub ++ msg)) fun kst =>
  forceNat (kst.toNatLe % ed25519L) fun k =>
  forceNat ((r + k * s) % ed25519L) fun sVal =>
    rEnc ++ natToBytesLe32 sVal

/-- RFC 8032 §5.1.7 strict fail-closed Ed25519 signature verification:
checks `pub32.length = 32`, `sig64.length = 64`, canonical `S < ed25519L` (defeating
signature malleability), strict canonical decoding of both `A` and `R`, and verifies the
exact group equation `[S]B = R + [k]A`. -/
def ed25519Verify (pub32 msg sig64 : List UInt8) : Bool :=
  if pub32.length != 32 || sig64.length != 64 then
    false
  else
    let rBytes := sig64.take 32
    let sBytes := sig64.drop 32
    forceNat (bytesToNatLe sBytes) fun sVal =>
    if sVal >= ed25519L then
      false
    else
      match edDecodePoint pub32, edDecodePoint rBytes with
      | some ptA, some ptR =>
        forceSha512State (sha512State (rBytes ++ pub32 ++ msg)) fun kst =>
        forceNat (kst.toNatLe % ed25519L) fun k =>
        let ⟨lx, ly, lz, lt⟩ := edScalarMul sVal edBasepoint
        let ⟨kx, ky, kz, kt⟩ := edScalarMul k ptA
        let ⟨rx, ry, rz, rt⟩ := edAdd ptR ⟨kx, ky, kz, kt⟩
        edPointEq ⟨lx, ly, lz, lt⟩ ⟨rx, ry, rz, rt⟩
      | _, _ => false

/-! ### Ed25519 Structural, Canonicality & Fail-Closed Theorems -/

private theorem forceSha512State_len {α : Type} (st : Sha512State) (k : Sha512State → List α)
    (n : Nat) (h : ∀ s, (k s).length = n) : (forceSha512State st k).length = n := by
  rw [forceSha512State_eq]; exact h st

private theorem forceNat_len {α : Type} (x : Nat) (k : Nat → List α)
    (n : Nat) (h : ∀ v, (k v).length = n) : (forceNat x k).length = n := by
  rw [forceNat_eq]; exact h x

/-- Exact 32-byte output length of `ed25519PublicKey`. -/
theorem ed25519PublicKey_length (seed32 : List UInt8) :
    (ed25519PublicKey seed32).length = 32 := by
  unfold ed25519PublicKey
  apply forceSha512State_len; intro _
  apply forceNat_len; intro _
  exact edEncodePoint_length _

/-- Exact 64-byte output length of `ed25519Sign`. -/
theorem ed25519Sign_length (seed32 msg : List UInt8) :
    (ed25519Sign seed32 msg).length = 64 := by
  unfold ed25519Sign
  apply forceSha512State_len; intro _
  apply forceNat_len; intro _
  apply forceNat_len; intro _
  apply forceSha512State_len; intro _
  apply forceNat_len; intro _
  apply forceNat_len; intro _
  apply forceSha512State_len; intro _
  apply forceNat_len; intro _
  apply forceNat_len; intro _
  rw [List.length_append, natToBytesLe32_length, natToBytesLe32_length]

/-- Strict point decoding rejects any byte list whose length is not 32. -/
theorem edDecodePoint_rejects_bad_len (bs : List UInt8) (h : bs.length ≠ 32) :
    edDecodePoint bs = none := by
  unfold edDecodePoint
  have hne : (bs.length != 32) = true := by simp [bne_iff_ne, h]
  simp [hne]

/-- Strict point decoding rejects any 32-byte encoding with non-canonical `y ≥ p25519`. -/
theorem edDecodePoint_rejects_noncanonical_y (bs : List UInt8)
    (hy : bytesToNatLe bs % (2 ^ 255) ≥ p25519) :
    edDecodePoint bs = none := by
  unfold edDecodePoint
  by_cases hlen : (bs.length != 32) = true
  · exact ite_eq_left hlen
  · rw [ite_eq_right hlen, forceNat_eq]
    exact ite_eq_left hy

/-- Concrete check: `edDecodePoint` rejects both non-canonical `y = p25519` and
non-canonical negative zero (`y = 1`, `signBit = 1`). -/
theorem edDecodePoint_rejects_noncanonical_concrete :
    edDecodePoint (natToBytesLe32 p25519) = none ∧
    edDecodePoint (natToBytesLe32 (1 + 2 ^ 255)) = none :=
  ⟨rfl, rfl⟩

/-- Roundtrip check: encoding and decoding `edBasepoint` recovers `edBasepoint` identically. -/
theorem edDecodePoint_basepoint_roundtrip :
    edDecodePoint (edEncodePoint edBasepoint) = some edBasepoint := by
  rfl

/-- **Fail-Closed Signature Length Rejection (`ed25519Verify_rejects_short_sig`)**:
`ed25519Verify` unconditionally rejects any signature whose length is not 64 bytes. -/
theorem ed25519Verify_rejects_short_sig (pub32 msg sig64 : List UInt8)
    (h : sig64.length ≠ 64) :
    ed25519Verify pub32 msg sig64 = false := by
  unfold ed25519Verify
  have hne : (sig64.length != 64) = true := by simp [bne_iff_ne, h]
  simp [hne]

/-- **Fail-Closed Public Key Length Rejection (`ed25519Verify_rejects_bad_pub_len`)**:
`ed25519Verify` unconditionally rejects any public key whose length is not 32 bytes. -/
theorem ed25519Verify_rejects_bad_pub_len (pub32 msg sig64 : List UInt8)
    (h : pub32.length ≠ 32) :
    ed25519Verify pub32 msg sig64 = false := by
  unfold ed25519Verify
  have hne : (pub32.length != 32) = true := by simp [bne_iff_ne, h]
  simp [hne]

/-- **Fail-Closed Non-Canonical `S` Rejection (`ed25519Verify_rejects_noncanonical_s`)**:
any signature whose scalar `S = bytesToNatLe (sig64.drop 32)` satisfies `S ≥ ed25519L`
is unconditionally rejected, preventing signature malleability (`S + L`). -/
theorem ed25519Verify_rejects_noncanonical_s (pub32 msg sig64 : List UInt8)
    (hs : bytesToNatLe (sig64.drop 32) ≥ ed25519L) :
    ed25519Verify pub32 msg sig64 = false := by
  unfold ed25519Verify
  by_cases hlen : (pub32.length != 32 || sig64.length != 64) = true
  · exact ite_eq_left hlen
  · rw [ite_eq_right hlen, forceNat_eq]
    exact ite_eq_left hs

/-! ### RFC 8032 §7.1 Ed25519 Official Test Vectors & Adversarial Controls -/

/-- RFC 8032 §7.1 TEST 1 secret seed (empty message `""`). -/
def rfc8032Vec1Seed : List UInt8 :=
  [ 0x9d, 0x61, 0xb1, 0x9d, 0xef, 0xfd, 0x5a, 0x60,
    0xba, 0x84, 0x4a, 0xf4, 0x92, 0xec, 0x2c, 0xc4,
    0x44, 0x49, 0xc5, 0x69, 0x7b, 0x32, 0x69, 0x19,
    0x70, 0x3b, 0xac, 0x03, 0x1c, 0xae, 0x7f, 0x60 ]

/-- RFC 8032 §7.1 TEST 1 expected public key. -/
def rfc8032Vec1Pub : List UInt8 :=
  [ 0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7,
    0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07, 0x3a,
    0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25,
    0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07, 0x51, 0x1a ]

/-- RFC 8032 §7.1 TEST 1 expected 64-byte signature over `""`. -/
def rfc8032Vec1Sig : List UInt8 :=
  [ 0xe5, 0x56, 0x43, 0x00, 0xc3, 0x60, 0xac, 0x72,
    0x90, 0x86, 0xe2, 0xcc, 0x80, 0x6e, 0x82, 0x8a,
    0x84, 0x87, 0x7f, 0x1e, 0xb8, 0xe5, 0xd9, 0x74,
    0xd8, 0x73, 0xe0, 0x65, 0x22, 0x49, 0x01, 0x55,
    0x5f, 0xb8, 0x82, 0x15, 0x90, 0xa3, 0x3b, 0xac,
    0xc6, 0x1e, 0x39, 0x70, 0x1c, 0xf9, 0xb4, 0x6b,
    0xd2, 0x5b, 0xf5, 0xf0, 0x59, 0x5b, 0xbe, 0x24,
    0x65, 0x51, 0x41, 0x43, 0x8e, 0x7a, 0x10, 0x0b ]

/-- **RFC 8032 §7.1 Ed25519 TEST 1 (`ed25519_rfc8032_vector1`)**:
kernel-checked proof of exact public key, exact 64-byte signature over `""`, and
acceptance by `ed25519Verify`. -/
theorem ed25519_rfc8032_vector1 :
    ed25519PublicKey rfc8032Vec1Seed = rfc8032Vec1Pub ∧
    ed25519Sign rfc8032Vec1Seed [] = rfc8032Vec1Sig ∧
    ed25519Verify rfc8032Vec1Pub [] rfc8032Vec1Sig = true :=
  ⟨rfl, rfl, rfl⟩

/-- RFC 8032 §7.1 TEST 2 secret seed (1-byte message `[0x72]`). -/
def rfc8032Vec2Seed : List UInt8 :=
  [ 0x4c, 0xcd, 0x08, 0x9b, 0x28, 0xff, 0x96, 0xda,
    0x9d, 0xb6, 0xc3, 0x46, 0xec, 0x11, 0x4e, 0x0f,
    0x5b, 0x8a, 0x31, 0x9f, 0x35, 0xab, 0xa6, 0x24,
    0xda, 0x8c, 0xf6, 0xed, 0x4f, 0xb8, 0xa6, 0xfb ]

/-- RFC 8032 §7.1 TEST 2 expected public key. -/
def rfc8032Vec2Pub : List UInt8 :=
  [ 0x3d, 0x40, 0x17, 0xc3, 0xe8, 0x43, 0x89, 0x5a,
    0x92, 0xb7, 0x0a, 0xa7, 0x4d, 0x1b, 0x7e, 0xbc,
    0x9c, 0x98, 0x2c, 0xcf, 0x2e, 0xc4, 0x96, 0x8c,
    0xc0, 0xcd, 0x55, 0xf1, 0x2a, 0xf4, 0x66, 0x0c ]

/-- RFC 8032 §7.1 TEST 2 expected 64-byte signature over `[0x72]`. -/
def rfc8032Vec2Sig : List UInt8 :=
  [ 0x92, 0xa0, 0x09, 0xa9, 0xf0, 0xd4, 0xca, 0xb8,
    0x72, 0x0e, 0x82, 0x0b, 0x5f, 0x64, 0x25, 0x40,
    0xa2, 0xb2, 0x7b, 0x54, 0x16, 0x50, 0x3f, 0x8f,
    0xb3, 0x76, 0x22, 0x23, 0xeb, 0xdb, 0x69, 0xda,
    0x08, 0x5a, 0xc1, 0xe4, 0x3e, 0x15, 0x99, 0x6e,
    0x45, 0x8f, 0x36, 0x13, 0xd0, 0xf1, 0x1d, 0x8c,
    0x38, 0x7b, 0x2e, 0xae, 0xb4, 0x30, 0x2a, 0xee,
    0xb0, 0x0d, 0x29, 0x16, 0x12, 0xbb, 0x0c, 0x00 ]

/-- **RFC 8032 §7.1 Ed25519 TEST 2 (`ed25519_rfc8032_vector2`)**:
kernel-checked proof of exact public key, exact 64-byte signature over `[0x72]`, and
acceptance by `ed25519Verify`. -/
theorem ed25519_rfc8032_vector2 :
    ed25519PublicKey rfc8032Vec2Seed = rfc8032Vec2Pub ∧
    ed25519Sign rfc8032Vec2Seed [0x72] = rfc8032Vec2Sig ∧
    ed25519Verify rfc8032Vec2Pub [0x72] rfc8032Vec2Sig = true :=
  ⟨rfl, rfl, rfl⟩

/-- Helper to flip a single bit in byte `idx` of a byte list (for adversarial fixtures). -/
def flipByteBit (bs : List UInt8) (idx : Nat) (mask : UInt8) : List UInt8 :=
  match bs, idx with
  | [], _ => []
  | b :: rest, 0 => (b ^^^ mask) :: rest
  | b :: rest, n + 1 => b :: flipByteBit rest n mask

/-- **Adversarial Tampered-Message Rejection (`ed25519_rejects_tampered_msg`)**:
valid RFC 8032 TEST 1 and TEST 2 signatures are rejected when the message is modified. -/
theorem ed25519_rejects_tampered_msg :
    ed25519Verify rfc8032Vec1Pub [0x00] rfc8032Vec1Sig = false ∧
    ed25519Verify rfc8032Vec2Pub [0x73] rfc8032Vec2Sig = false :=
  ⟨rfl, rfl⟩

/-- **Adversarial Tampered-Signature Rejection (`ed25519_rejects_tampered_sig`)**:
flipping a bit in either `R` (byte 0) or `S` (byte 32) of RFC 8032 TEST 1 or TEST 2
signatures causes `ed25519Verify` to reject. -/
theorem ed25519_rejects_tampered_sig :
    ed25519Verify rfc8032Vec1Pub [] (flipByteBit rfc8032Vec1Sig 0 0x01) = false ∧
    ed25519Verify rfc8032Vec1Pub [] (flipByteBit rfc8032Vec1Sig 32 0x01) = false ∧
    ed25519Verify rfc8032Vec2Pub [0x72] (flipByteBit rfc8032Vec2Sig 0 0x01) = false ∧
    ed25519Verify rfc8032Vec2Pub [0x72] (flipByteBit rfc8032Vec2Sig 32 0x01) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Adversarial Wrong-Public-Key Rejection (`ed25519_rejects_wrong_pubkey`)**:
verifying RFC 8032 TEST 1's signature under TEST 2's public key (and vice versa) is
rejected by `ed25519Verify`. -/
theorem ed25519_rejects_wrong_pubkey :
    ed25519Verify rfc8032Vec2Pub [] rfc8032Vec1Sig = false ∧
    ed25519Verify rfc8032Vec1Pub [0x72] rfc8032Vec2Sig = false :=
  ⟨rfl, rfl⟩

end IxOS.NetAsymCrypto
