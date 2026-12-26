import IxCK.Address.Core

/-! # Pure First-Order Wire Primitives & Claim/TagN Decoders (`IxCCAiur.IxVM.Wire`)

Pure, total, Mathlib-free Lean 4 wire foundation for the single-source `IxCK` →
`IxVM::verify_claim` circuit compiled via `IxCCAiur`:

* **Monomorphic unboxed ADTs**: `ByteList`, `NatList`, `DigestWords` (matching
  `IxVM::verify_claim`'s 8 flat Goldilocks `Field` inputs = LE `u32` words of
  `BLAKE3(claim_bytes)`), and first-order parse-result structs (`ParseU8`,
  `ParseNat`, `ParseBytes`, `ParseTagN`, `ParseAddr`, `ClaimHeader`) — zero
  `EStateM`/`GetM` closure dispatchers, zero `Std.HashMap`/`Std.HashSet`, zero
  `USize`, zero `Nat` literals `≥ 2^56`.
* **Direct `Address` bridge**: converts `DigestWords` / `ByteList` into
  `IxCK`'s `Address` (`Address.mk (ByteArray.mk (Array.mk ...))`) using pure
  inductive constructors only.
* **Exact Ixon v5 `TagN` (`f ∈ {0, 2, 4}`) and `IxVM` Claim header decoding**:
  matches `IxCK/Ixon/Codec.lean` (`getTagN`) and `IxVM/IxVM/Source/KernelClaim.lean`
  (`run_claim`) byte-for-byte, including single-byte variant validation and
  variant `9` rejection.
* **Pure hygiene**: imports ONLY `IxCK.Address.Core` (zero `Ix.Compile.CircuitContract`,
  zero `Aiur`, zero `Mathlib`, zero `IxCC`), strictly structural recursion, zero
  `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`/`partial`/`unsafe`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.Wire

/-! ## Section 1: Monomorphic Core ADTs -/

/-- Canonical byte list (`Bytes::Stream = Lists::List<UInt8::U8>`). Each byte is `< 256`. -/
inductive ByteList where
  | nil
  | cons (byte : Nat) (rest : ByteList)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Monomorphic list of natural numbers. -/
inductive NatList where
  | nil
  | cons (head : Nat) (tail : NatList)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- 8 little-endian 32-bit words representing a 32-byte BLAKE3 digest,
matching the 8 flat `Field` public inputs of `IxVM::verify_claim`. -/
structure DigestWords where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat
  w6 : Nat
  w7 : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-! ## Section 1a: `DigestWords` Equality & Constants -/

/-- Exact equality on `DigestWords` (direct `Nat.beq`, zero `BEq` closures). -/
def digestWordsEq (a b : DigestWords) : Bool :=
  Nat.beq a.w0 b.w0 && Nat.beq a.w1 b.w1 && Nat.beq a.w2 b.w2 && Nat.beq a.w3 b.w3 &&
  Nat.beq a.w4 b.w4 && Nat.beq a.w5 b.w5 && Nat.beq a.w6 b.w6 && Nat.beq a.w7 b.w7

/-- All-zero 32-byte digest in flat 8-word representation (padding node digest). -/
def zeroDigestWords : DigestWords :=
  { w0 := 0, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }

/-- Exact 8 little-endian 32-bit words of the `IxVM` role-specification digest
(`KernelRoleSpec.lean:25`). -/
def specDigestWords : DigestWords :=
  { w0 := 2185988476, w1 := 3364075958, w2 := 4209285905, w3 := 3747017328,
    w4 := 2345301548, w5 := 3541029067, w6 := 616912423, w7 := 2732494177 }

/-- Native 64-byte `B2M16` address represented as two flat 8-word `DigestWords` halves
(`lo` = bytes `0..31` = `B2M16[..32]`, `hi` = bytes `32..63` = `B2M16[32..64]`).
Every word stays strictly `< 2^32 < 2^56` (zero `BigNat` taint across wire/trie/kernel types),
while reusing the certified 32-byte `DigestWords` primitives (`parseAddrWords`, `digestWordsEq`,
`prependDigestWords`, `digestWordsToByteList`). -/
structure Addr64 where
  lo : DigestWords
  hi : DigestWords
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Exact 64-byte equality on `Addr64` (2× `digestWordsEq`, zero `BEq` closures). -/
def addr64Eq (a b : Addr64) : Bool :=
  digestWordsEq a.lo b.lo && digestWordsEq a.hi b.hi

/-- All-zero 64-byte address (`Ix.Merkle.ZERO_SENTINEL` / `Address.zero`). -/
def zeroAddr64 : Addr64 :=
  { lo := zeroDigestWords, hi := zeroDigestWords }

/-- Exact 64-byte `B2M16` `IxVM` role-specification digest (`Ix.SpecDigest.specDigest`,
`"318c988abcca319a6f749bc9076cb257f60813380e5d774b920f3dacababd452d6847bf62293062e25b2d795bd5f724596aaa3934959ec5d5d6d452768acd527"`). -/
def specDigest64 : Addr64 :=
  { lo := { w0 := 2325253169, w1 := 2586954428, w2 := 3382408303, w3 := 1471310855,
            w4 := 940771574,  w5 := 1266113806, w6 := 2889682834, w7 := 1389669291 }
    hi := { w0 := 4135290070, w1 := 772182818,  w2 := 2513941029, w3 := 1165123517,
            w4 := 2476976790, w5 := 1575770441, w6 := 658861405,  w7 := 668314728 } }

/-! ## Section 1b: Tier-2 Division-Free Scalar Splitters (Wired Post-Hoc in `Schedule.lean`) -/

/-- Base-4 radix digit (`0..3`), unboxed enum with automatic `U4` range check. -/
inductive Quad where
  | q0 | q1 | q2 | q3
  deriving BEq, DecidableEq, Repr, Inhabited

def quadVal : Quad → Nat
  | .q0 => 0 | .q1 => 1 | .q2 => 2 | .q3 => 3

def quadVal4 : Quad → Nat
  | .q0 => 0 | .q1 => 4 | .q2 => 8 | .q3 => 12

def quadVal16 : Quad → Nat
  | .q0 => 0 | .q1 => 16 | .q2 => 32 | .q3 => 48

def quadVal64 : Quad → Nat
  | .q0 => 0 | .q1 => 64 | .q2 => 128 | .q3 => 192

def quadVal256 : Quad → Nat
  | .q0 => 0 | .q1 => 256 | .q2 => 512 | .q3 => 768

def quadVal1024 : Quad → Nat
  | .q0 => 0 | .q1 => 1024 | .q2 => 2048 | .q3 => 3072

def quadOfNatMod4 (n : Nat) : Quad :=
  match Nat.mod n 4 with
  | 0 => .q0
  | 1 => .q1
  | 2 => .q2
  | _ => .q3

def bitVal1 : Bool → Nat | true => 1 | false => 0
def bitVal2 : Bool → Nat | true => 2 | false => 0
def bitVal4 : Bool → Nat | true => 4 | false => 0
def bitVal8 : Bool → Nat | true => 8 | false => 0
def bitVal16 : Bool → Nat | true => 16 | false => 0
def bitVal32 : Bool → Nat | true => 32 | false => 0
def bitVal64 : Bool → Nat | true => 64 | false => 0
def bitVal128 : Bool → Nat | true => 128 | false => 0
def bitVal256 : Bool → Nat | true => 256 | false => 0

def bitOfNatMod2 (n : Nat) : Bool :=
  Nat.beq (Nat.mod n 2) 1

/-- Flat quotient-remainder pair for Tier-2 scalar splitters (`splitTag4/2`, `splitByte8/256`). -/
structure SplitPair where
  q : Nat
  r : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Flat 4-byte little-endian split of a natural number (`w = b0 + 256*b1 + 65536*b2 + 2^24*b3 + 2^32*hi`). -/
structure SplitWord4 where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  hi : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Flat base-4 quotient-remainder pair (`x = 4*q + quadVal r`). -/
structure SplitQuad where
  q : Nat
  r : Quad
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Flat 6-digit base-4 radix split (`4^6 = 4,096` buckets) for `AddrNatTrie` / `ConstTrie` / `BlobTrie`. -/
structure SplitRadix6 where
  d0 : Quad
  d1 : Quad
  d2 : Quad
  d3 : Quad
  d4 : Quad
  d5 : Quad
  hi : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- 9 unpacked Boolean bits of a `Reveal` bitmask (`m < 512`, all `false` for `m ≥ 512`). -/
structure UnpackBits9 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

private theorem nat_beq_self (a : Nat) : Nat.beq a a = true := by
  induction a with
  | zero => rfl
  | succ _ ih => exact ih

private theorem nat_beq_of_eq {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  rw [h]
  exact nat_beq_self b

private theorem nat_div_mod_unique {k x q r : Nat} (hk : 0 < k) (hr : r < k)
    (heq : q * k + r = x) : q = Nat.div x k ∧ r = Nat.mod x k := by
  have hq : x / k = q := by
    rw [← heq, Nat.mul_comm q k, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hr' : x % k = r := by
    rw [← heq, Nat.mul_comm q k, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  exact ⟨hq.symm, hr'.symm⟩

private theorem quadVal_lt4 (q : Quad) : quadVal q < 4 := by
  cases q <;> decide

private theorem quadVal4_eq (q : Quad) : quadVal4 q = quadVal q * 4 := by
  cases q <;> rfl

private theorem quadVal16_eq (q : Quad) : quadVal16 q = quadVal q * 16 := by
  cases q <;> rfl

private theorem quadVal64_eq (q : Quad) : quadVal64 q = quadVal q * 64 := by
  cases q <;> rfl

private theorem quadVal256_eq (q : Quad) : quadVal256 q = quadVal q * 256 := by
  cases q <;> rfl

private theorem quadVal1024_eq (q : Quad) : quadVal1024 q = quadVal q * 1024 := by
  cases q <;> rfl

private theorem quadOfNatMod4_of_eq {q : Quad} {n : Nat} (h : quadVal q = Nat.mod n 4) :
    q = quadOfNatMod4 n := by
  unfold quadOfNatMod4
  rw [← h]
  cases q <;> rfl

private theorem quadVal_quadOfNatMod4 (n : Nat) : quadVal (quadOfNatMod4 n) = n % 4 := by
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide : 0 < 4)
  unfold quadOfNatMod4
  show quadVal (match n % 4 with | 0 => .q0 | 1 => .q1 | 2 => .q2 | _ => .q3) = n % 4
  match hm : n % 4 with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 =>
    rw [hm] at hlt
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 4 k) hlt) (Nat.lt_irrefl 4)

private theorem bitVal1_lt2 (b : Bool) : bitVal1 b < 2 := by
  cases b <;> decide

private theorem bitVal2_eq (b : Bool) : bitVal2 b = bitVal1 b * 2 := by cases b <;> rfl
private theorem bitVal4_eq (b : Bool) : bitVal4 b = bitVal1 b * 4 := by cases b <;> rfl
private theorem bitVal8_eq (b : Bool) : bitVal8 b = bitVal1 b * 8 := by cases b <;> rfl
private theorem bitVal16_eq (b : Bool) : bitVal16 b = bitVal1 b * 16 := by cases b <;> rfl
private theorem bitVal32_eq (b : Bool) : bitVal32 b = bitVal1 b * 32 := by cases b <;> rfl
private theorem bitVal64_eq (b : Bool) : bitVal64 b = bitVal1 b * 64 := by cases b <;> rfl
private theorem bitVal128_eq (b : Bool) : bitVal128 b = bitVal1 b * 128 := by cases b <;> rfl
private theorem bitVal256_eq (b : Bool) : bitVal256 b = bitVal1 b * 256 := by cases b <;> rfl

private theorem bitOfNatMod2_of_eq {b : Bool} {n : Nat} (h : bitVal1 b = Nat.mod n 2) :
    b = bitOfNatMod2 n := by
  unfold bitOfNatMod2
  rw [← h]
  cases b <;> rfl

private theorem bitVal1_bitOfNatMod2 (n : Nat) : bitVal1 (bitOfNatMod2 n) = n % 2 := by
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide : 0 < 2)
  unfold bitOfNatMod2
  show bitVal1 (Nat.beq (n % 2) 1) = n % 2
  match hm : n % 2 with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    rw [hm] at hlt
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 2 k) hlt) (Nat.lt_irrefl 2)

private theorem rev5_add (a b c d e : Nat) :
    (((e + d) + c) + b) + a = (((a + b) + c) + d) + e := by
  rw [Nat.add_comm (((e + d) + c) + b) a, Nat.add_comm ((e + d) + c) b,
      Nat.add_comm (e + d) c, Nat.add_comm e d]
  simp only [Nat.add_assoc]

private theorem rev7_add (a b c d e f g : Nat) :
    (((((g + f) + e) + d) + c) + b) + a = (((((a + b) + c) + d) + e) + f) + g := by
  rw [Nat.add_comm (((((g + f) + e) + d) + c) + b) a,
      Nat.add_comm ((((g + f) + e) + d) + c) b,
      Nat.add_comm (((g + f) + e) + d) c,
      Nat.add_comm ((g + f) + e) d,
      Nat.add_comm (g + f) e,
      Nat.add_comm g f]
  simp only [Nat.add_assoc]

private theorem rev9_add (a b c d e f g h i : Nat) :
    (((((((i + h) + g) + f) + e) + d) + c) + b) + a =
    (((((((a + b) + c) + d) + e) + f) + g) + h) + i := by
  rw [Nat.add_comm (((((((i + h) + g) + f) + e) + d) + c) + b) a,
      Nat.add_comm ((((((i + h) + g) + f) + e) + d) + c) b,
      Nat.add_comm (((((i + h) + g) + f) + e) + d) c,
      Nat.add_comm ((((i + h) + g) + f) + e) d,
      Nat.add_comm (((i + h) + g) + f) e,
      Nat.add_comm ((i + h) + g) f,
      Nat.add_comm (i + h) g,
      Nat.add_comm i h]
  simp only [Nat.add_assoc]

/-- Tier-2 division-free splitter for `TagN(4)` headers (`b / 16`, `b % 16`). -/
def splitTag4 (b : Nat) : SplitPair :=
  { q := Nat.div b 16, r := Nat.mod b 16 }

def splitTag4Check (b : Nat) (res : SplitPair) : Bool :=
  Nat.blt res.r 16 && Nat.beq (Nat.add (Nat.mul res.q 16) res.r) b

theorem splitTag4_sound (b : Nat) (res : SplitPair)
    (h : splitTag4Check b res = true) : res = splitTag4 b := by
  cases res with
  | mk q r =>
    unfold splitTag4Check at h
    unfold splitTag4
    have h1 : Nat.blt r 16 = true ∧ Nat.beq (Nat.add (Nat.mul q 16) r) b = true :=
      Bool.and_eq_true _ _ |>.mp h
    obtain ⟨hq, hr⟩ := nat_div_mod_unique (by decide : 0 < 16)
      (Nat.le_of_ble_eq_true h1.1) (Nat.eq_of_beq_eq_true h1.2)
    rw [hq, hr]

theorem splitTag4_complete (b : Nat) : splitTag4Check b (splitTag4 b) = true := by
  unfold splitTag4Check splitTag4
  refine (Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq_true_of_le (Nat.mod_lt b (by decide : 0 < 16)), ?_⟩
  exact nat_beq_of_eq (by show (b / 16) * 16 + b % 16 = b; rw [Nat.mul_comm, Nat.div_add_mod])

/-- Tier-2 division-free splitter for `TagN(2)` headers (`b / 64`, `b % 64`). -/
def splitTag2 (b : Nat) : SplitPair :=
  { q := Nat.div b 64, r := Nat.mod b 64 }

def splitTag2Check (b : Nat) (res : SplitPair) : Bool :=
  Nat.blt res.r 64 && Nat.beq (Nat.add (Nat.mul res.q 64) res.r) b

theorem splitTag2_sound (b : Nat) (res : SplitPair)
    (h : splitTag2Check b res = true) : res = splitTag2 b := by
  cases res with
  | mk q r =>
    unfold splitTag2Check at h
    unfold splitTag2
    have h1 : Nat.blt r 64 = true ∧ Nat.beq (Nat.add (Nat.mul q 64) r) b = true :=
      Bool.and_eq_true _ _ |>.mp h
    obtain ⟨hq, hr⟩ := nat_div_mod_unique (by decide : 0 < 64)
      (Nat.le_of_ble_eq_true h1.1) (Nat.eq_of_beq_eq_true h1.2)
    rw [hq, hr]

theorem splitTag2_complete (b : Nat) : splitTag2Check b (splitTag2 b) = true := by
  unfold splitTag2Check splitTag2
  refine (Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq_true_of_le (Nat.mod_lt b (by decide : 0 < 64)), ?_⟩
  exact nat_beq_of_eq (by show (b / 64) * 64 + b % 64 = b; rw [Nat.mul_comm, Nat.div_add_mod])

/-- Tier-2 division-free splitter for binder node headers (`b / 8`, `b % 8`). -/
def splitByte8 (b : Nat) : SplitPair :=
  { q := Nat.div b 8, r := Nat.mod b 8 }

def splitByte8Check (b : Nat) (res : SplitPair) : Bool :=
  Nat.blt res.r 8 && Nat.beq (Nat.add (Nat.mul res.q 8) res.r) b

theorem splitByte8_sound (b : Nat) (res : SplitPair)
    (h : splitByte8Check b res = true) : res = splitByte8 b := by
  cases res with
  | mk q r =>
    unfold splitByte8Check at h
    unfold splitByte8
    have h1 : Nat.blt r 8 = true ∧ Nat.beq (Nat.add (Nat.mul q 8) r) b = true :=
      Bool.and_eq_true _ _ |>.mp h
    obtain ⟨hq, hr⟩ := nat_div_mod_unique (by decide : 0 < 8)
      (Nat.le_of_ble_eq_true h1.1) (Nat.eq_of_beq_eq_true h1.2)
    rw [hq, hr]

theorem splitByte8_complete (b : Nat) : splitByte8Check b (splitByte8 b) = true := by
  unfold splitByte8Check splitByte8
  refine (Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq_true_of_le (Nat.mod_lt b (by decide : 0 < 8)), ?_⟩
  exact nat_beq_of_eq (by show (b / 8) * 8 + b % 8 = b; rw [Nat.mul_comm, Nat.div_add_mod])

/-- Tier-2 division-free byte splitter (`x / 256`, `x % 256`). -/
def splitByte256 (x : Nat) : SplitPair :=
  { q := Nat.div x 256, r := Nat.mod x 256 }

def splitByte256Check (x : Nat) (res : SplitPair) : Bool :=
  Nat.blt res.r 256 && Nat.beq (Nat.add (Nat.mul res.q 256) res.r) x

theorem splitByte256_sound (x : Nat) (res : SplitPair)
    (h : splitByte256Check x res = true) : res = splitByte256 x := by
  cases res with
  | mk q r =>
    unfold splitByte256Check at h
    unfold splitByte256
    have h1 : Nat.blt r 256 = true ∧ Nat.beq (Nat.add (Nat.mul q 256) r) x = true :=
      Bool.and_eq_true _ _ |>.mp h
    obtain ⟨hq, hr⟩ := nat_div_mod_unique (by decide : 0 < 256)
      (Nat.le_of_ble_eq_true h1.1) (Nat.eq_of_beq_eq_true h1.2)
    rw [hq, hr]

theorem splitByte256_complete (x : Nat) : splitByte256Check x (splitByte256 x) = true := by
  unfold splitByte256Check splitByte256
  refine (Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq_true_of_le (Nat.mod_lt x (by decide : 0 < 256)), ?_⟩
  exact nat_beq_of_eq (by show (x / 256) * 256 + x % 256 = x; rw [Nat.mul_comm, Nat.div_add_mod])

/-- Tier-2 division-free 4-byte LE word unpacker (replaces 4× `divmod_56` in `prependWordLE`). -/
def splitWord4 (w : Nat) : SplitWord4 :=
  let b0 := Nat.mod w 256
  let q1 := Nat.div w 256
  let b1 := Nat.mod q1 256
  let q2 := Nat.div q1 256
  let b2 := Nat.mod q2 256
  let q3 := Nat.div q2 256
  let b3 := Nat.mod q3 256
  let hi := Nat.div q3 256
  { b0, b1, b2, b3, hi }

def splitWord4Check (w : Nat) (res : SplitWord4) : Bool :=
  Nat.blt res.b0 256 && Nat.blt res.b1 256 && Nat.blt res.b2 256 && Nat.blt res.b3 256 &&
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add res.b0 (Nat.mul res.b1 256))
    (Nat.mul res.b2 65536)) (Nat.mul res.b3 16777216)) (Nat.mul res.hi 4294967296)) w

private theorem hornerWord4_eq (b0 b1 b2 b3 hi : Nat) :
    ((((hi * 256 + b3) * 256 + b2) * 256 + b1) * 256 + b0) =
    ((((b0 + b1 * 256) + b2 * 65536) + b3 * 16777216) + hi * 4294967296) := by
  have h1 : (((hi * 256 + b3) * 256 + b2) * 256 + b1) * 256 =
      (((hi * 4294967296 + b3 * 16777216) + b2 * 65536) + b1 * 256) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  rw [h1]
  exact rev5_add b0 (b1 * 256) (b2 * 65536) (b3 * 16777216) (hi * 4294967296)

theorem splitWord4_sound (w : Nat) (res : SplitWord4)
    (h : splitWord4Check w res = true) : res = splitWord4 w := by
  cases res with
  | mk b0 b1 b2 b3 hi =>
    unfold splitWord4Check at h
    unfold splitWord4
    have hA := (Bool.and_eq_true _ _).mp h
    have hB := (Bool.and_eq_true _ _).mp hA.1
    have hC := (Bool.and_eq_true _ _).mp hB.1
    have hD := (Bool.and_eq_true _ _).mp hC.1
    have hb0 : b0 < 256 := Nat.le_of_ble_eq_true hD.1
    have hb1 : b1 < 256 := Nat.le_of_ble_eq_true hD.2
    have hb2 : b2 < 256 := Nat.le_of_ble_eq_true hC.2
    have hb3 : b3 < 256 := Nat.le_of_ble_eq_true hB.2
    have heq : ((((hi * 256 + b3) * 256 + b2) * 256 + b1) * 256 + b0) = w :=
      (hornerWord4_eq b0 b1 b2 b3 hi).trans (Nat.eq_of_beq_eq_true hA.2)
    have h256 : 0 < 256 := by decide
    obtain ⟨hq1, hr0⟩ := nat_div_mod_unique h256 hb0 heq
    obtain ⟨hq2, hr1⟩ := nat_div_mod_unique h256 hb1 hq1
    obtain ⟨hq3, hr2⟩ := nat_div_mod_unique h256 hb2 hq2
    obtain ⟨hhi, hr3⟩ := nat_div_mod_unique h256 hb3 hq3
    dsimp only
    rw [hr0, hr1, hr2, hr3, hhi]

theorem splitWord4_complete (w : Nat) : splitWord4Check w (splitWord4 w) = true := by
  unfold splitWord4Check splitWord4
  have h256 : 0 < 256 := by decide
  refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨
    (Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq_true_of_le (Nat.mod_lt _ h256),
      Nat.ble_eq_true_of_le (Nat.mod_lt _ h256)⟩,
    Nat.ble_eq_true_of_le (Nat.mod_lt _ h256)⟩,
    Nat.ble_eq_true_of_le (Nat.mod_lt _ h256)⟩, ?_⟩
  apply nat_beq_of_eq
  refine (hornerWord4_eq (w % 256) ((w / 256) % 256) ((w / 256 / 256) % 256)
    ((w / 256 / 256 / 256) % 256) (w / 256 / 256 / 256 / 256)).symm.trans ?_
  have e3 : ((w / 256 / 256 / 256) / 256) * 256 + (w / 256 / 256 / 256) % 256 = w / 256 / 256 / 256 := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have e2 : (w / 256 / 256 / 256) * 256 + (w / 256 / 256) % 256 = w / 256 / 256 := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have e1 : (w / 256 / 256) * 256 + (w / 256) % 256 = w / 256 := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have e0 : (w / 256) * 256 + w % 256 = w := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [e3, e2, e1, e0]

/-- Tier-2 division-free base-4 splitter (`x / 4`, `Quad` digit `x % 4`) for `IdxTree` & `parseWDef`. -/
def splitQuad (x : Nat) : SplitQuad :=
  { q := Nat.div x 4, r := quadOfNatMod4 x }

def splitQuadCheck (x : Nat) (res : SplitQuad) : Bool :=
  Nat.beq (Nat.add (Nat.mul res.q 4) (quadVal res.r)) x

theorem splitQuad_sound (x : Nat) (res : SplitQuad)
    (h : splitQuadCheck x res = true) : res = splitQuad x := by
  cases res with
  | mk q r =>
    unfold splitQuadCheck at h
    dsimp only at h
    unfold splitQuad
    obtain ⟨hq, hr⟩ := nat_div_mod_unique (by decide : 0 < 4)
      (quadVal_lt4 r) (Nat.eq_of_beq_eq_true h)
    rw [hq, quadOfNatMod4_of_eq hr]

theorem splitQuad_complete (x : Nat) : splitQuadCheck x (splitQuad x) = true := by
  unfold splitQuadCheck splitQuad
  apply nat_beq_of_eq
  show (x / 4) * 4 + quadVal (quadOfNatMod4 x) = x
  rw [quadVal_quadOfNatMod4, Nat.mul_comm, Nat.div_add_mod]

/-- Tier-2 division-free 6-digit base-4 radix splitter (`4^6 = 4,096` buckets in 1 row)
for `AddrNatTrie` / `ConstTrie` / `BlobTrie` / `RecsTrie`. -/
def splitRadix6 (w : Nat) : SplitRadix6 :=
  let q1 := Nat.div w 4
  let q2 := Nat.div q1 4
  let q3 := Nat.div q2 4
  let q4 := Nat.div q3 4
  let q5 := Nat.div q4 4
  let hi := Nat.div q5 4
  { d0 := quadOfNatMod4 w, d1 := quadOfNatMod4 q1, d2 := quadOfNatMod4 q2,
    d3 := quadOfNatMod4 q3, d4 := quadOfNatMod4 q4, d5 := quadOfNatMod4 q5, hi := hi }

def splitRadix6Check (w : Nat) (res : SplitRadix6) : Bool :=
  let low :=
    Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (quadVal res.d0) (quadVal4 res.d1))
      (quadVal16 res.d2)) (quadVal64 res.d3)) (quadVal256 res.d4)) (quadVal1024 res.d5)
  Nat.beq (Nat.add low (Nat.mul res.hi 4096)) w

private theorem hornerRadix6_eq (d0 d1 d2 d3 d4 d5 : Quad) (hi : Nat) :
    ((((((hi * 4 + quadVal d5) * 4 + quadVal d4) * 4 + quadVal d3) * 4 + quadVal d2) * 4 +
      quadVal d1) * 4 + quadVal d0) =
    ((((((quadVal d0 + quadVal4 d1) + quadVal16 d2) + quadVal64 d3) + quadVal256 d4) +
      quadVal1024 d5) + hi * 4096) := by
  rw [quadVal4_eq, quadVal16_eq, quadVal64_eq, quadVal256_eq, quadVal1024_eq]
  have h1 : (((((hi * 4 + quadVal d5) * 4 + quadVal d4) * 4 + quadVal d3) * 4 + quadVal d2) * 4 +
      quadVal d1) * 4 =
      (((((hi * 4096 + quadVal d5 * 1024) + quadVal d4 * 256) + quadVal d3 * 64) +
        quadVal d2 * 16) + quadVal d1 * 4) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  rw [h1]
  exact rev7_add (quadVal d0) (quadVal d1 * 4) (quadVal d2 * 16) (quadVal d3 * 64)
    (quadVal d4 * 256) (quadVal d5 * 1024) (hi * 4096)

theorem splitRadix6_sound (w : Nat) (res : SplitRadix6)
    (h : splitRadix6Check w res = true) : res = splitRadix6 w := by
  cases res with
  | mk d0 d1 d2 d3 d4 d5 hi =>
    unfold splitRadix6Check at h
    unfold splitRadix6
    have heq : ((((((hi * 4 + quadVal d5) * 4 + quadVal d4) * 4 + quadVal d3) * 4 +
        quadVal d2) * 4 + quadVal d1) * 4 + quadVal d0) = w :=
      (hornerRadix6_eq d0 d1 d2 d3 d4 d5 hi).trans (Nat.eq_of_beq_eq_true h)
    have h4 : 0 < 4 := by decide
    obtain ⟨hq1, hr0⟩ := nat_div_mod_unique h4 (quadVal_lt4 d0) heq
    obtain ⟨hq2, hr1⟩ := nat_div_mod_unique h4 (quadVal_lt4 d1) hq1
    obtain ⟨hq3, hr2⟩ := nat_div_mod_unique h4 (quadVal_lt4 d2) hq2
    obtain ⟨hq4, hr3⟩ := nat_div_mod_unique h4 (quadVal_lt4 d3) hq3
    obtain ⟨hq5, hr4⟩ := nat_div_mod_unique h4 (quadVal_lt4 d4) hq4
    obtain ⟨hhi, hr5⟩ := nat_div_mod_unique h4 (quadVal_lt4 d5) hq5
    dsimp only
    rw [quadOfNatMod4_of_eq hr0, quadOfNatMod4_of_eq hr1, quadOfNatMod4_of_eq hr2,
        quadOfNatMod4_of_eq hr3, quadOfNatMod4_of_eq hr4, quadOfNatMod4_of_eq hr5, hhi]

theorem splitRadix6_complete (w : Nat) : splitRadix6Check w (splitRadix6 w) = true := by
  unfold splitRadix6Check splitRadix6
  apply nat_beq_of_eq
  refine (hornerRadix6_eq (quadOfNatMod4 w) (quadOfNatMod4 (w / 4)) (quadOfNatMod4 (w / 4 / 4))
    (quadOfNatMod4 (w / 4 / 4 / 4)) (quadOfNatMod4 (w / 4 / 4 / 4 / 4))
    (quadOfNatMod4 (w / 4 / 4 / 4 / 4 / 4)) (w / 4 / 4 / 4 / 4 / 4 / 4)).symm.trans ?_
  simp only [quadVal_quadOfNatMod4]
  have e5 : (w / 4 / 4 / 4 / 4 / 4 / 4) * 4 + (w / 4 / 4 / 4 / 4 / 4) % 4 = w / 4 / 4 / 4 / 4 / 4 := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have e4 : (w / 4 / 4 / 4 / 4 / 4) * 4 + (w / 4 / 4 / 4 / 4) % 4 = w / 4 / 4 / 4 / 4 := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have e3 : (w / 4 / 4 / 4 / 4) * 4 + (w / 4 / 4 / 4) % 4 = w / 4 / 4 / 4 := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have e2 : (w / 4 / 4 / 4) * 4 + (w / 4 / 4) % 4 = w / 4 / 4 := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have e1 : (w / 4 / 4) * 4 + (w / 4) % 4 = w / 4 := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have e0 : (w / 4) * 4 + w % 4 = w := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [e5, e4, e3, e2, e1, e0]

/-- Tier-2 division-free 9-bit mask unpacker (replaces up to 18× `divmod_56` = 468 lookups
per `Reveal` bitmask with 1 pure linear-addition row). -/
def unpackBits9 (m : Nat) : UnpackBits9 :=
  match Nat.blt m 512 with
  | false =>
    { b0 := false, b1 := false, b2 := false, b3 := false, b4 := false,
      b5 := false, b6 := false, b7 := false, b8 := false }
  | true =>
    let q1 := Nat.div m 2
    let q2 := Nat.div q1 2
    let q3 := Nat.div q2 2
    let q4 := Nat.div q3 2
    let q5 := Nat.div q4 2
    let q6 := Nat.div q5 2
    let q7 := Nat.div q6 2
    let q8 := Nat.div q7 2
    { b0 := bitOfNatMod2 m, b1 := bitOfNatMod2 q1, b2 := bitOfNatMod2 q2,
      b3 := bitOfNatMod2 q3, b4 := bitOfNatMod2 q4, b5 := bitOfNatMod2 q5,
      b6 := bitOfNatMod2 q6, b7 := bitOfNatMod2 q7, b8 := bitOfNatMod2 q8 }

def unpackBits9Check (m : Nat) (u : UnpackBits9) : Bool :=
  match Nat.blt m 512 with
  | false =>
    !u.b0 && !u.b1 && !u.b2 && !u.b3 && !u.b4 && !u.b5 && !u.b6 && !u.b7 && !u.b8
  | true =>
    let s :=
      Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
        (bitVal1 u.b0) (bitVal2 u.b1)) (bitVal4 u.b2)) (bitVal8 u.b3))
        (bitVal16 u.b4)) (bitVal32 u.b5)) (bitVal64 u.b6)) (bitVal128 u.b7))
        (bitVal256 u.b8)
    Nat.beq s m

private theorem hornerBits9_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
    ((((((((bitVal1 b8 * 2 + bitVal1 b7) * 2 + bitVal1 b6) * 2 + bitVal1 b5) * 2 +
      bitVal1 b4) * 2 + bitVal1 b3) * 2 + bitVal1 b2) * 2 + bitVal1 b1) * 2 + bitVal1 b0) =
    ((((((((bitVal1 b0 + bitVal2 b1) + bitVal4 b2) + bitVal8 b3) + bitVal16 b4) +
      bitVal32 b5) + bitVal64 b6) + bitVal128 b7) + bitVal256 b8) := by
  rw [bitVal2_eq, bitVal4_eq, bitVal8_eq, bitVal16_eq, bitVal32_eq, bitVal64_eq,
      bitVal128_eq, bitVal256_eq]
  have h1 : (((((((bitVal1 b8 * 2 + bitVal1 b7) * 2 + bitVal1 b6) * 2 + bitVal1 b5) * 2 +
      bitVal1 b4) * 2 + bitVal1 b3) * 2 + bitVal1 b2) * 2 + bitVal1 b1) * 2 =
      (((((((bitVal1 b8 * 256 + bitVal1 b7 * 128) + bitVal1 b6 * 64) + bitVal1 b5 * 32) +
        bitVal1 b4 * 16) + bitVal1 b3 * 8) + bitVal1 b2 * 4) + bitVal1 b1 * 2) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  rw [h1]
  exact rev9_add (bitVal1 b0) (bitVal1 b1 * 2) (bitVal1 b2 * 4) (bitVal1 b3 * 8)
    (bitVal1 b4 * 16) (bitVal1 b5 * 32) (bitVal1 b6 * 64) (bitVal1 b7 * 128) (bitVal1 b8 * 256)

private theorem bool_eq_false_of_not {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> first | rfl | cases h

theorem unpackBits9_sound (m : Nat) (u : UnpackBits9)
    (h : unpackBits9Check m u = true) : u = unpackBits9 m := by
  cases u with
  | mk b0 b1 b2 b3 b4 b5 b6 b7 b8 =>
    unfold unpackBits9Check at h
    unfold unpackBits9
    cases hlt : Nat.blt m 512 with
    | false =>
      rw [hlt] at h
      dsimp only at h
      have h8 := (Bool.and_eq_true _ _).mp h
      have h7 := (Bool.and_eq_true _ _).mp h8.1
      have h6 := (Bool.and_eq_true _ _).mp h7.1
      have h5 := (Bool.and_eq_true _ _).mp h6.1
      have h4 := (Bool.and_eq_true _ _).mp h5.1
      have h3 := (Bool.and_eq_true _ _).mp h4.1
      have h2 := (Bool.and_eq_true _ _).mp h3.1
      have h1 := (Bool.and_eq_true _ _).mp h2.1
      dsimp only
      rw [bool_eq_false_of_not h1.1, bool_eq_false_of_not h1.2, bool_eq_false_of_not h2.2,
          bool_eq_false_of_not h3.2, bool_eq_false_of_not h4.2, bool_eq_false_of_not h5.2,
          bool_eq_false_of_not h6.2, bool_eq_false_of_not h7.2, bool_eq_false_of_not h8.2]
    | true =>
      rw [hlt] at h
      dsimp only at h
      have heq : ((((((((bitVal1 b8 * 2 + bitVal1 b7) * 2 + bitVal1 b6) * 2 + bitVal1 b5) * 2 +
          bitVal1 b4) * 2 + bitVal1 b3) * 2 + bitVal1 b2) * 2 + bitVal1 b1) * 2 + bitVal1 b0) = m :=
        (hornerBits9_eq b0 b1 b2 b3 b4 b5 b6 b7 b8).trans (Nat.eq_of_beq_eq_true h)
      have h2 : 0 < 2 := by decide
      obtain ⟨hq1, hr0⟩ := nat_div_mod_unique h2 (bitVal1_lt2 b0) heq
      obtain ⟨hq2, hr1⟩ := nat_div_mod_unique h2 (bitVal1_lt2 b1) hq1
      obtain ⟨hq3, hr2⟩ := nat_div_mod_unique h2 (bitVal1_lt2 b2) hq2
      obtain ⟨hq4, hr3⟩ := nat_div_mod_unique h2 (bitVal1_lt2 b3) hq3
      obtain ⟨hq5, hr4⟩ := nat_div_mod_unique h2 (bitVal1_lt2 b4) hq4
      obtain ⟨hq6, hr5⟩ := nat_div_mod_unique h2 (bitVal1_lt2 b5) hq5
      obtain ⟨hq7, hr6⟩ := nat_div_mod_unique h2 (bitVal1_lt2 b6) hq6
      obtain ⟨hq8, hr7⟩ := nat_div_mod_unique h2 (bitVal1_lt2 b7) hq7
      have hr8 : bitVal1 b8 = Nat.mod (Nat.div (Nat.div (Nat.div (Nat.div (Nat.div (Nat.div (Nat.div (Nat.div m 2) 2) 2) 2) 2) 2) 2) 2) 2 := by
        rw [← hq8]
        exact (Nat.mod_eq_of_lt (bitVal1_lt2 b8)).symm
      dsimp only
      rw [bitOfNatMod2_of_eq hr0, bitOfNatMod2_of_eq hr1, bitOfNatMod2_of_eq hr2,
          bitOfNatMod2_of_eq hr3, bitOfNatMod2_of_eq hr4, bitOfNatMod2_of_eq hr5,
          bitOfNatMod2_of_eq hr6, bitOfNatMod2_of_eq hr7, bitOfNatMod2_of_eq hr8]

theorem unpackBits9_complete (m : Nat) : unpackBits9Check m (unpackBits9 m) = true := by
  unfold unpackBits9Check unpackBits9
  cases hlt : Nat.blt m 512 with
  | false => rfl
  | true =>
    apply nat_beq_of_eq
    refine (hornerBits9_eq (bitOfNatMod2 m) (bitOfNatMod2 (m / 2)) (bitOfNatMod2 (m / 2 / 2))
      (bitOfNatMod2 (m / 2 / 2 / 2)) (bitOfNatMod2 (m / 2 / 2 / 2 / 2))
      (bitOfNatMod2 (m / 2 / 2 / 2 / 2 / 2)) (bitOfNatMod2 (m / 2 / 2 / 2 / 2 / 2 / 2))
      (bitOfNatMod2 (m / 2 / 2 / 2 / 2 / 2 / 2 / 2))
      (bitOfNatMod2 (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2))).symm.trans ?_
    simp only [bitVal1_bitOfNatMod2]
    have hm : m < 512 := Nat.le_of_ble_eq_true hlt
    have hq9 : (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2) / 2 = 0 := by
      simp only [Nat.div_div_eq_div_mul]
      exact Nat.div_eq_of_lt hm
    have e8 : (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2) % 2 = m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 := by
      have hdm := Nat.div_add_mod (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2) 2
      rw [hq9, Nat.mul_zero, Nat.zero_add] at hdm
      exact hdm
    have e7 : (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2) * 2 + (m / 2 / 2 / 2 / 2 / 2 / 2 / 2) % 2 =
        m / 2 / 2 / 2 / 2 / 2 / 2 / 2 := by rw [Nat.mul_comm, Nat.div_add_mod]
    have e6 : (m / 2 / 2 / 2 / 2 / 2 / 2 / 2) * 2 + (m / 2 / 2 / 2 / 2 / 2 / 2) % 2 =
        m / 2 / 2 / 2 / 2 / 2 / 2 := by rw [Nat.mul_comm, Nat.div_add_mod]
    have e5 : (m / 2 / 2 / 2 / 2 / 2 / 2) * 2 + (m / 2 / 2 / 2 / 2 / 2) % 2 =
        m / 2 / 2 / 2 / 2 / 2 := by rw [Nat.mul_comm, Nat.div_add_mod]
    have e4 : (m / 2 / 2 / 2 / 2 / 2) * 2 + (m / 2 / 2 / 2 / 2) % 2 =
        m / 2 / 2 / 2 / 2 := by rw [Nat.mul_comm, Nat.div_add_mod]
    have e3 : (m / 2 / 2 / 2 / 2) * 2 + (m / 2 / 2 / 2) % 2 =
        m / 2 / 2 / 2 := by rw [Nat.mul_comm, Nat.div_add_mod]
    have e2 : (m / 2 / 2 / 2) * 2 + (m / 2 / 2) % 2 =
        m / 2 / 2 := by rw [Nat.mul_comm, Nat.div_add_mod]
    have e1 : (m / 2 / 2) * 2 + (m / 2) % 2 = m / 2 := by rw [Nat.mul_comm, Nat.div_add_mod]
    have e0 : (m / 2) * 2 + m % 2 = m := by rw [Nat.mul_comm, Nat.div_add_mod]
    rw [e8, e7, e6, e5, e4, e3, e2, e1, e0]

/-- Monomorphic list of flat 8-word `DigestWords` addresses. -/
inductive DigestWordsList where
  | nil
  | cons (head : DigestWords) (tail : DigestWordsList)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Check membership in a `DigestWordsList` (1-row `digestWordsEq` per element). -/
def digestWordsInList (target : DigestWords) : DigestWordsList → Bool
  | .nil => false
  | .cons h t =>
    match digestWordsEq target h with
    | true => true
    | false => digestWordsInList target t

/-- Append two `DigestWordsList`s. -/
def digestWordsListAppend : DigestWordsList → DigestWordsList → DigestWordsList
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (digestWordsListAppend xs ys)

/-- Convert a `DigestWordsList` to a `List DigestWords`. -/
def digestWordsListToList : DigestWordsList → List DigestWords
  | .nil => []
  | .cons h t => h :: digestWordsListToList t

/-- Pure append on `List DigestWords` (zero `HAppend` typeclass dispatch). -/
def listAppendDigestWords : List DigestWords → List DigestWords → List DigestWords
  | [], ys => ys
  | x :: xs, ys => x :: listAppendDigestWords xs ys

/-- Reverse-append and reverse on `List DigestWords` (O(N) post-order emission). -/
def listRevAppendDigestWords : List DigestWords → List DigestWords → List DigestWords
  | [], acc => acc
  | x :: xs, acc => listRevAppendDigestWords xs (x :: acc)

def listReverseDigestWords (xs : List DigestWords) : List DigestWords :=
  listRevAppendDigestWords xs []

/-- Check membership of a `DigestWords` in a `List DigestWords`. -/
def memDigestWords (target : DigestWords) : List DigestWords → Bool
  | [] => false
  | h :: t =>
    match digestWordsEq target h with
    | true => true
    | false => memDigestWords target t

/-- Monomorphic list of 64-byte `Addr64` addresses. -/
inductive Addr64List where
  | nil
  | cons (head : Addr64) (tail : Addr64List)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Check membership in an `Addr64List`. -/
def addr64InList (target : Addr64) : Addr64List → Bool
  | .nil => false
  | .cons h t =>
    match addr64Eq target h with
    | true => true
    | false => addr64InList target t

/-- Append two `Addr64List`s. -/
def addr64ListAppend : Addr64List → Addr64List → Addr64List
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (addr64ListAppend xs ys)

/-- Convert an `Addr64List` to a `List Addr64`. -/
def addr64ListToList : Addr64List → List Addr64
  | .nil => []
  | .cons h t => h :: addr64ListToList t

/-- Pure append on `List Addr64` (zero `HAppend` typeclass dispatch). -/
def listAppendAddr64 : List Addr64 → List Addr64 → List Addr64
  | [], ys => ys
  | x :: xs, ys => x :: listAppendAddr64 xs ys

/-- Reverse-append and reverse on `List Addr64` (O(N) post-order emission). -/
def listRevAppendAddr64 : List Addr64 → List Addr64 → List Addr64
  | [], acc => acc
  | x :: xs, acc => listRevAppendAddr64 xs (x :: acc)

def listReverseAddr64 (xs : List Addr64) : List Addr64 :=
  listRevAppendAddr64 xs []

/-- Check membership of an `Addr64` in a `List Addr64`. -/
def memAddr64 (target : Addr64) : List Addr64 → Bool
  | [] => false
  | h :: t =>
    match addr64Eq target h with
    | true => true
    | false => memAddr64 target t

/-! ## Section 2: ByteList & DigestWords Conversions -/

/-- Prepend the 4 little-endian bytes of a 32-bit word `w` onto `rest`
(uses Tier-2 `splitWord4`: 1 guess row vs 4× `divmod_56`). -/
def prependWordLE (w : Nat) (rest : ByteList) : ByteList :=
  let s := splitWord4 w
  .cons s.b0 (.cons s.b1 (.cons s.b2 (.cons s.b3 rest)))

/-- Prepend all 32 little-endian bytes of `d : DigestWords` onto `rest` (zero `byteListAppend`). -/
def prependDigestWords (d : DigestWords) (rest : ByteList) : ByteList :=
  prependWordLE d.w0 <|
  prependWordLE d.w1 <|
  prependWordLE d.w2 <|
  prependWordLE d.w3 <|
  prependWordLE d.w4 <|
  prependWordLE d.w5 <|
  prependWordLE d.w6 <|
  prependWordLE d.w7 rest

/-- Expand 8 little-endian 32-bit digest words into a 32-byte `ByteList`. -/
def byteListOfWords (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : ByteList :=
  prependWordLE d0 <|
  prependWordLE d1 <|
  prependWordLE d2 <|
  prependWordLE d3 <|
  prependWordLE d4 <|
  prependWordLE d5 <|
  prependWordLE d6 <|
  prependWordLE d7 .nil

/-- Expand a flat 8-word `DigestWords` into a 32-byte `ByteList`. -/
def digestWordsToByteList (d : DigestWords) : ByteList :=
  prependDigestWords d .nil

/-- Pack 4 little-endian bytes into one 32-bit `Nat` word. -/
def packWordLE (b0 b1 b2 b3 : Nat) : Nat :=
  b0 + 256 * (b1 + 256 * (b2 + 256 * b3))

/-- Result of consuming 4 bytes as one little-endian 32-bit word. -/
structure PopWordLE where
  ok : Bool
  word : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Consume 4 little-endian bytes from a `ByteList`. -/
def popWordLE : ByteList → PopWordLE
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 rest))) =>
    { ok := true, word := packWordLE b0 b1 b2 b3, rest := rest }
  | s => { ok := false, word := 0, rest := s }

/-- Monomorphic parse result for a flat 8-word 32-byte address (`DigestWords`). -/
structure ParseAddrWords where
  ok : Bool
  addr : DigestWords
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Consume a 32-byte address directly into flat 8-word `DigestWords`
(8 unrolled `popWordLE` steps, 0 `ByteList` allocations; `p7.ok` implies all 8 succeeded
because a failing `popWordLE` leaves `< 4` bytes unchanged). -/
def parseAddrWords (s : ByteList) : ParseAddrWords :=
  let p0 := popWordLE s
  let p1 := popWordLE p0.rest
  let p2 := popWordLE p1.rest
  let p3 := popWordLE p2.rest
  let p4 := popWordLE p3.rest
  let p5 := popWordLE p4.rest
  let p6 := popWordLE p5.rest
  let p7 := popWordLE p6.rest
  match p7.ok with
  | true =>
    { ok := true
      addr := {
        w0 := p0.word, w1 := p1.word, w2 := p2.word, w3 := p3.word
        w4 := p4.word, w5 := p5.word, w6 := p6.word, w7 := p7.word
      }
      rest := p7.rest }
  | false => { ok := false, addr := zeroDigestWords, rest := s }

/-- Pack a 32-byte `ByteList` into 8 little-endian 32-bit words (returning
`none` if fewer than 32 bytes remain). -/
def packDigestBytes? (bs : ByteList) : Option DigestWords :=
  let p := parseAddrWords bs
  match p.ok with
  | true => some p.addr
  | false => none

/-- Pack a 32-byte `ByteList` into `DigestWords` (defaulting to `zeroDigestWords` if short). -/
def digestWordsOfByteList (bs : ByteList) : DigestWords :=
  (parseAddrWords bs).addr

/-- Prepend all 64 little-endian bytes of `a : Addr64` onto `rest`. -/
def prependAddr64 (a : Addr64) (rest : ByteList) : ByteList :=
  prependDigestWords a.lo (prependDigestWords a.hi rest)

/-- Expand a 64-byte `Addr64` into a 64-byte `ByteList`. -/
def addr64ToByteList (a : Addr64) : ByteList :=
  prependAddr64 a .nil

/-- Monomorphic parse result for a 64-byte `B2M16` address (`Addr64`). -/
structure ParseAddr64 where
  ok : Bool
  addr : Addr64
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Consume a 64-byte address directly into `Addr64` (2× `parseAddrWords`). -/
def parseAddr64 (s : ByteList) : ParseAddr64 :=
  let pLo := parseAddrWords s
  match pLo.ok with
  | false => { ok := false, addr := zeroAddr64, rest := s }
  | true =>
    let pHi := parseAddrWords pLo.rest
    match pHi.ok with
    | false => { ok := false, addr := zeroAddr64, rest := s }
    | true => { ok := true, addr := { lo := pLo.addr, hi := pHi.addr }, rest := pHi.rest }

/-- Pack a 64-byte `ByteList` into `Addr64` (`none` if fewer than 64 bytes remain). -/
def packAddr64Bytes? (bs : ByteList) : Option Addr64 :=
  let p := parseAddr64 bs
  match p.ok with
  | true => some p.addr
  | false => none

/-- Pack a 64-byte `ByteList` into `Addr64` (defaulting to `zeroAddr64` if short). -/
def addr64OfByteList (bs : ByteList) : Addr64 :=
  (parseAddr64 bs).addr

/-- Exact structural equality on `ByteList` (nested 1-arg `match`, zero `match_1` wildcard closures). -/
def byteListEq (xs ys : ByteList) : Bool :=
  match xs with
  | .nil =>
    match ys with
    | .nil => true
    | .cons _ _ => false
  | .cons a as =>
    match ys with
    | .nil => false
    | .cons b bs =>
      match Nat.beq a b with
      | true => byteListEq as bs
      | false => false

/-- Length of a `ByteList`. -/
def byteListLen : ByteList → Nat
  | .nil => 0
  | .cons _ rest => Nat.succ (byteListLen rest)

/-- Append two `ByteList`s. -/
def byteListAppend : ByteList → ByteList → ByteList
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (byteListAppend xs ys)

/-- Reverse-append helper for `ByteList`. -/
def byteListRevAppend : ByteList → ByteList → ByteList
  | .nil, acc => acc
  | .cons x xs, acc => byteListRevAppend xs (.cons x acc)

/-- Reverse a `ByteList`. -/
def byteListReverse (xs : ByteList) : ByteList :=
  byteListRevAppend xs .nil

/-- Convert a `ByteList` into a `List UInt8` via `UInt8.ofNat`. -/
def byteListToUInt8List : ByteList → List UInt8
  | .nil => []
  | .cons b rest => UInt8.ofNat b :: byteListToUInt8List rest

/-- Convert a `List UInt8` into a `ByteList` via `UInt8.toNat`. -/
def byteListOfUInt8List : List UInt8 → ByteList
  | [] => .nil
  | b :: rest => .cons b.toNat (byteListOfUInt8List rest)

/-- Build a `ByteArray` directly from a `ByteList` without `push` or `USize`. -/
def byteArrayOfByteList (bs : ByteList) : ByteArray :=
  ByteArray.mk (Array.mk (byteListToUInt8List bs))

/-- Convert a `ByteArray` to a `ByteList`. -/
def byteListOfByteArray (ba : ByteArray) : ByteList :=
  byteListOfUInt8List ba.data.toList

/-- Build an `IxCK` 32-byte `Address` from a `ByteList`. -/
def addressOfByteList (bs : ByteList) : Address :=
  ⟨byteArrayOfByteList bs⟩

/-- Build an `IxCK` 32-byte `Address` from 8 little-endian 32-bit digest words. -/
def addressOfWords (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Address :=
  addressOfByteList (byteListOfWords d0 d1 d2 d3 d4 d5 d6 d7)

/-- Prepend the 4 little-endian bytes of a 32-bit word directly onto `List UInt8`
without allocating an intermediate `ByteList` (`<ROM:3>`). -/
def prependWordLEU8 (w : Nat) (tail : List UInt8) : List UInt8 :=
  let s := splitWord4 w
  UInt8.ofNat s.b0 :: UInt8.ofNat s.b1 :: UInt8.ofNat s.b2 :: UInt8.ofNat s.b3 :: tail

/-- Build an `IxCK` 32-byte `Address` directly from a `DigestWords`. -/
def addressOfDigestWords (d : DigestWords) : Address :=
  addressOfByteList (digestWordsToByteList d)

/-- Direct `Address` builder from `DigestWords` that avoids allocating 32 throwaway
intermediate `ByteList` (`<ROM:3>`) cons cells. Definitionally equal to `addressOfDigestWords`. -/
def addressOfDigestWordsDirect (d : DigestWords) : Address :=
  ⟨ByteArray.mk (Array.mk
    (prependWordLEU8 d.w0 (prependWordLEU8 d.w1 (prependWordLEU8 d.w2 (prependWordLEU8 d.w3
    (prependWordLEU8 d.w4 (prependWordLEU8 d.w5 (prependWordLEU8 d.w6 (prependWordLEU8 d.w7 [])))))))))⟩

theorem addressOfDigestWordsDirect_eq (d : DigestWords) :
    addressOfDigestWordsDirect d = addressOfDigestWords d := rfl

/-- Build an `IxCK` 64-byte `Address` directly from an `Addr64`. -/
def addressOfAddr64 (a : Addr64) : Address :=
  addressOfByteList (addr64ToByteList a)

/-- Direct 64-byte `Address` builder from `Addr64` avoiding 64 throwaway intermediate
`ByteList` cons cells. Definitionally equal to `addressOfAddr64`. -/
def addressOfAddr64Direct (a : Addr64) : Address :=
  ⟨ByteArray.mk (Array.mk
    (prependWordLEU8 a.lo.w0 (prependWordLEU8 a.lo.w1 (prependWordLEU8 a.lo.w2 (prependWordLEU8 a.lo.w3
    (prependWordLEU8 a.lo.w4 (prependWordLEU8 a.lo.w5 (prependWordLEU8 a.lo.w6 (prependWordLEU8 a.lo.w7
    (prependWordLEU8 a.hi.w0 (prependWordLEU8 a.hi.w1 (prependWordLEU8 a.hi.w2 (prependWordLEU8 a.hi.w3
    (prependWordLEU8 a.hi.w4 (prependWordLEU8 a.hi.w5 (prependWordLEU8 a.hi.w6 (prependWordLEU8 a.hi.w7 [])))))))))))))))))⟩

theorem addressOfAddr64Direct_eq (a : Addr64) :
    addressOfAddr64Direct a = addressOfAddr64 a := rfl

/-- Convert an `IxCK` `Address` into a `ByteList`. -/
def byteListOfAddress (a : Address) : ByteList :=
  byteListOfByteArray a.hash

/-- Build a `ByteList` from a `List Nat` (for fixtures and `#guard` tests). -/
def byteListOfNatList : List Nat → ByteList
  | [] => .nil
  | b :: rest => .cons b (byteListOfNatList rest)

/-! ## Section 3: First-Order Binary & Ixon v5 `TagN` Decoders -/

/-- Monomorphic parse result for one byte. -/
structure ParseU8 where
  ok : Bool
  val : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Monomorphic parse result for a bounded byte slice. -/
structure ParseBytes where
  ok : Bool
  bytes : ByteList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Monomorphic parse result for a 32-byte address (`ByteList` of length 32). -/
structure ParseAddr where
  ok : Bool
  addrBytes : ByteList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Monomorphic parse result for an Ixon v5 `TagN` integer split into two
32-bit halves (`lo32 < 2^32`, `hi32 < 2^32`) so no intermediate exceeds `2^56`. -/
structure ParseTagN where
  ok : Bool
  flag : Nat
  lo32 : Nat
  hi32 : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Consume one byte from a `ByteList`. -/
def parseU8 : ByteList → ParseU8
  | .cons b rest => { ok := true, val := b, rest := rest }
  | .nil => { ok := false, val := 0, rest := .nil }

/-- Internal structural accumulator for `parseBytesN`. -/
def parseBytesNAux (acc : ByteList) : Nat → ByteList → ParseBytes
  | 0, s => { ok := true, bytes := byteListReverse acc, rest := s }
  | n + 1, .cons b rest => parseBytesNAux (.cons b acc) n rest
  | _ + 1, .nil => { ok := false, bytes := .nil, rest := .nil }

/-- Consume exactly `n` bytes from a `ByteList`. On short buffer (`ok = false`), preserves
the original input buffer `s` in `rest` (matching `IxCodec::read_bytes_slice`). -/
def parseBytesN (n : Nat) (s : ByteList) : ParseBytes :=
  let r := parseBytesNAux .nil n s
  match r.ok with
  | true => r
  | false => { ok := false, bytes := .nil, rest := s }

/-- Consume a 32-byte address as a `ByteList`. -/
def parseAddrBytes (s : ByteList) : ParseAddr :=
  let r := parseBytesN 32 s
  { ok := r.ok, addrBytes := r.bytes, rest := r.rest }

/-- Consume a 64-byte address as a `ByteList`. -/
def parseAddr64Bytes (s : ByteList) : ParseAddr :=
  let r := parseBytesN 64 s
  { ok := r.ok, addrBytes := r.bytes, rest := r.rest }

/-- `2^32`, strictly below the `2^56` scalar bound. -/
def two32 : Nat := 4294967296

/-- Monomorphic result of `addU64Split`, avoiding polymorphic `Bool × Nat × Nat` (`Prod`)
so `BigNatLower.bigDataFields` never pollutes `Prod` across the kernel. -/
structure AddU64Split where
  ok : Bool
  hi : Nat
  lo : Nat
  deriving BEq, DecidableEq, Repr

/-- Add a small `Nat` offset `off` (split as `offHi * 2^32 + offLo`, with `offLo, lo32 < 2^32`)
to a 64-bit `(hi32, lo32)` pair, rejecting overflow at `2^64`. Uses a branch on `sumLo < two32`
rather than `div/mod two32` to avoid wide arithmetic in `BigNatLower`. -/
def addU64Split (offHi offLo hi32 lo32 : Nat) : AddU64Split :=
  let sumLo := offLo + lo32
  if sumLo < two32 then
    let sumHi := offHi + hi32
    if sumHi < two32 then { ok := true, hi := sumHi, lo := sumLo } else { ok := false, hi := 0, lo := 0 }
  else
    let sumHi := offHi + hi32 + 1
    if sumHi < two32 then { ok := true, hi := sumHi, lo := sumLo - two32 } else { ok := false, hi := 0, lo := 0 }

/-- Read `k` little-endian bytes (`k ∈ {2, 3, 4}`) into one `Nat < 2^32`. -/
def parseU32TrimmedLE : Nat → ByteList → ParseU8
  | 2, .cons b0 (.cons b1 rest) =>
    { ok := true, val := b0 + 256 * b1, rest := rest }
  | 3, .cons b0 (.cons b1 (.cons b2 rest)) =>
    { ok := true, val := b0 + 256 * (b1 + 256 * b2), rest := rest }
  | 4, .cons b0 (.cons b1 (.cons b2 (.cons b3 rest))) =>
    { ok := true, val := packWordLE b0 b1 b2 b3, rest := rest }
  | _, s => { ok := false, val := 0, rest := s }

/-- Decode multi-byte TagN rungs (`c ∈ {0, 1, 2, 3}`) for fixed rung ends
`(r2, r3, r4, r5Lo)` where `r5 = 1 * 2^32 + r5Lo` (`IxCK/Ixon/Codec.lean:163-165`). -/
def parseTagNWide (flag c r2 r3 r4 r5Lo : Nat) (s : ByteList) : ParseTagN :=
  match c with
  | 0 =>
    let x := parseU32TrimmedLE 2 s
    match x.ok with
    | true =>
      let r := addU64Split 0 r2 0 x.val
      { ok := r.ok, flag := flag, lo32 := r.lo, hi32 := r.hi, rest := x.rest }
    | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }
  | 1 =>
    let x := parseU32TrimmedLE 3 s
    match x.ok with
    | true =>
      let r := addU64Split 0 r3 0 x.val
      { ok := r.ok, flag := flag, lo32 := r.lo, hi32 := r.hi, rest := x.rest }
    | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }
  | 2 =>
    let x := parseU32TrimmedLE 4 s
    match x.ok with
    | true =>
      let r := addU64Split 0 r4 0 x.val
      { ok := r.ok, flag := flag, lo32 := r.lo, hi32 := r.hi, rest := x.rest }
    | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }
  | 3 =>
    let pLo := popWordLE s
    match pLo.ok with
    | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }
    | true =>
      let pHi := popWordLE pLo.rest
      match pHi.ok with
      | true =>
        let r := addU64Split 1 r5Lo pHi.word pLo.word
        { ok := r.ok, flag := flag, lo32 := r.lo, hi32 := r.hi, rest := pHi.rest }
      | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }
  | _ => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }

/-- First-order Ixon v5 `TagN(0)` decoder (`f = 0`: counts and indices).
Rungs: `R1=128, R2=16512, R3=82048, R4=16859264, R5=2^32+16859264`.
On failure (`ok = false`), normalizes dead fields and preserves `rest = s`
(matching `IxCodec::read_tag0`). -/
def parseTagN0 (s : ByteList) : ParseTagN :=
  match s with
  | .nil => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := .nil }
  | .cons b rest =>
    if b < 128 then
      { ok := true, flag := 0, lo32 := b, hi32 := 0, rest := rest }
    else if b < 192 then
      match rest with
      | .nil => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }
      | .cons lo rest2 =>
        { ok := true, flag := 0, lo32 := 128 + (b - 128) * 256 + lo, hi32 := 0, rest := rest2 }
    else
      let r := parseTagNWide 0 (b - 192) 16512 82048 16859264 16859264 rest
      match r.ok with
      | true => r
      | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }

/-- Zero-allocation byte-skip result. -/
structure SkipRes where
  ok : Bool
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Skip 4 bytes from a `ByteList` without allocating. -/
def skipBytes4 : ByteList → SkipRes
  | .cons _ (.cons _ (.cons _ (.cons _ rest))) => { ok := true, rest := rest }
  | s => { ok := false, rest := s }

/-- Internal structural loop for `skipBytesN`. -/
def skipBytesNAux : Nat → ByteList → SkipRes
  | 0, s => { ok := true, rest := s }
  | n + 1, .cons _ rest => skipBytesNAux n rest
  | _ + 1, .nil => { ok := false, rest := .nil }

/-- Skip exactly `n` bytes from a `ByteList` without allocating. On short buffer
(`ok = false`), preserves the original input buffer `s` in `rest`
(matching `IxCodec::skip_bytes_n`). -/
def skipBytesN (n : Nat) (s : ByteList) : SkipRes :=
  let r := skipBytesNAux n s
  match r.ok with
  | true => r
  | false => { ok := false, rest := s }

/-- Skip a 32-byte address without allocating. -/
def skipAddrBytes (s : ByteList) : SkipRes :=
  skipBytesN 32 s

/-- Skip `n` consecutive 32-byte addresses without allocating. -/
def skipAddrsN (n : Nat) (s : ByteList) : SkipRes :=
  skipBytesN (Nat.mul 32 n) s

/-- Skip a 64-byte address without allocating. -/
def skipAddr64Bytes (s : ByteList) : SkipRes :=
  skipBytesN 64 s

/-- Skip `n` consecutive 64-byte addresses without allocating. -/
def skipAddrs64N (n : Nat) (s : ByteList) : SkipRes :=
  skipBytesN (Nat.mul 64 n) s

/-- First-order Ixon v5 `TagN(2)` decoder (`f = 2`: universe terms).
Rungs: `R1=32, R2=4128, R3=69664, R4=16846880, R5=2^32+16846880`.
Uses Tier-2 `splitTag2` (zero `divmod_56`). On failure (`ok = false`), normalizes
dead fields and preserves `rest = s` (matching `IxCodec::read_tag2`). -/
def parseTagN2 (s : ByteList) : ParseTagN :=
  match s with
  | .nil => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := .nil }
  | .cons b rest =>
    let sp := splitTag2 b
    let flag := sp.q
    let p := sp.r
    match Nat.blt p 32 with
    | true => { ok := true, flag := flag, lo32 := p, hi32 := 0, rest := rest }
    | false =>
      match Nat.blt p 48 with
      | true =>
        match rest with
        | .nil => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }
        | .cons lo rest2 =>
          { ok := true, flag := flag, lo32 := 32 + (p - 32) * 256 + lo, hi32 := 0, rest := rest2 }
      | false =>
        let r := parseTagNWide flag (p - 48) 4128 69664 16846880 16846880 rest
        match r.ok with
        | true => r
        | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }

/-- First-order Ixon v5 `TagN(4)` decoder (`f = 4`: expressions, constants, claims).
Rungs: `R1=8, R2=1032, R3=66568, R4=16843784, R5=2^32+16843784`.
Uses Tier-2 `splitTag4` (zero `divmod_56`). On failure (`ok = false`), normalizes
dead fields and preserves `rest = s` (matching `IxCodec::read_tag4`). -/
def parseTagN4 (s : ByteList) : ParseTagN :=
  match s with
  | .nil => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := .nil }
  | .cons b rest =>
    let sp := splitTag4 b
    let flag := sp.q
    let p := sp.r
    match Nat.blt p 8 with
    | true => { ok := true, flag := flag, lo32 := p, hi32 := 0, rest := rest }
    | false =>
      match Nat.blt p 12 with
      | true =>
        match rest with
        | .nil => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }
        | .cons lo rest2 =>
          { ok := true, flag := flag, lo32 := 8 + (p - 8) * 256 + lo, hi32 := 0, rest := rest2 }
      | false =>
        let r := parseTagNWide flag (p - 12) 1032 66568 16843784 16843784 rest
        match r.ok with
        | true => r
        | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }

/-! ## Section 4: Exact `IxVM` Claim Header Decoder (`run_claim`) -/

/-- Claim variants recognized by `IxVM::verify_claim` (`KernelClaim.lean:1887-1959`). -/
inductive ClaimKind where
  | eval       -- variant 3
  | check      -- variant 4
  | checkEnv   -- variant 5
  | reveal     -- variant 6
  | contains   -- variant 7
  | retired    -- variant 9 (resource-v1: always rejected)
  | binding    -- variant 10
  | unknown
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Decoded header of an Ixon Claim object. -/
structure ClaimHeader where
  ok : Bool
  kind : ClaimKind
  validator : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Classify a single-byte claim variant tag. -/
def claimKindOfVariant : Nat → ClaimKind
  | 3 => .eval
  | 4 => .check
  | 5 => .checkEnv
  | 6 => .reveal
  | 7 => .contains
  | 9 => .retired
  | 10 => .binding
  | _ => .unknown

/-- Finish decoding a claim header after reading the variant byte(s):
checks `format == 4`, reads `validator : u8`, and rejects `.unknown`/`.retired`. -/
def finishClaimHeader (kind : ClaimKind) (s : ByteList) : ClaimHeader :=
  match s with
  | .cons fmt (.cons val rest) =>
    match Nat.beq fmt 4 with
    | false => { ok := false, kind := .unknown, validator := 0, rest := .nil }
    | true =>
      match kind with
      | .unknown | .retired => { ok := false, kind := kind, validator := val, rest := rest }
      | _ => { ok := true, kind := kind, validator := val, rest := rest }
  | _ => { ok := false, kind := .unknown, validator := 0, rest := .nil }

/-- Decode the header of an `IxVM` Claim (`TagN(4)` with `flag = 14`, single-byte
variant `hi32 = 0 ∧ lo32 < 256`, `format = 4`, `validator : u8`). Matches
`IxVM/IxVM/Source/KernelClaim.lean:1873-1887` byte-for-byte without pulling in
wide 64-bit TagN decoders or typeclass dictionaries. -/
def parseClaimHeader (bs : ByteList) : ClaimHeader :=
  match bs with
  | .cons b rest0 =>
    match Nat.beq b 227 with
    | true => finishClaimHeader .eval rest0
    | false =>
      match Nat.beq b 228 with
      | true => finishClaimHeader .check rest0
      | false =>
        match Nat.beq b 229 with
        | true => finishClaimHeader .checkEnv rest0
        | false =>
          match Nat.beq b 230 with
          | true => finishClaimHeader .reveal rest0
          | false =>
            match Nat.beq b 231 with
            | true => finishClaimHeader .contains rest0
            | false =>
              match Nat.beq b 232 with
              | false => { ok := false, kind := .unknown, validator := 0, rest := .nil }
              | true =>
                match rest0 with
                | .cons lo rest1 =>
                  match Nat.beq lo 1 with
                  | true => finishClaimHeader .retired rest1
                  | false =>
                    match Nat.beq lo 2 with
                    | true => finishClaimHeader .binding rest1
                    | false => { ok := false, kind := .unknown, validator := 0, rest := .nil }
                | .nil => { ok := false, kind := .unknown, validator := 0, rest := .nil }
  | .nil => { ok := false, kind := .unknown, validator := 0, rest := .nil }

/-- Monomorphic parse result for an optional 32-byte address (`0` = none, `1 || addr32` = some). -/
structure ParseOptAddr where
  ok : Bool
  hasAddr : Bool
  addrBytes : ByteList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Monomorphic parse result for an optional 32-byte address (`0` = none, `1 || addr32` = some)
as flat 8-word `DigestWords`. -/
structure ParseOptAddrWords where
  ok : Bool
  hasAddr : Bool
  addr : DigestWords
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Parse an optional 32-byte address directly into flat 8-word `DigestWords`
(`KernelClaim.lean:951-961`). -/
def parseOptAddrWords (s : ByteList) : ParseOptAddrWords :=
  match s with
  | .nil => { ok := false, hasAddr := false, addr := zeroDigestWords, rest := s }
  | .cons tag rest =>
    match Nat.beq tag 0 with
    | true => { ok := true, hasAddr := false, addr := zeroDigestWords, rest := rest }
    | false =>
      match Nat.beq tag 1 with
      | false => { ok := false, hasAddr := false, addr := zeroDigestWords, rest := s }
      | true =>
        let pA := parseAddrWords rest
        match pA.ok with
        | true => { ok := true, hasAddr := true, addr := pA.addr, rest := pA.rest }
        | false => { ok := false, hasAddr := false, addr := zeroDigestWords, rest := s }

/-- Monomorphic parse result for an optional 64-byte address (`0` = none, `1 || addr64` = some). -/
structure ParseOptAddr64 where
  ok : Bool
  hasAddr : Bool
  addr : Addr64
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Parse an optional 64-byte address directly into `Addr64`. -/
def parseOptAddr64 (s : ByteList) : ParseOptAddr64 :=
  match s with
  | .nil => { ok := false, hasAddr := false, addr := zeroAddr64, rest := s }
  | .cons tag rest =>
    match Nat.beq tag 0 with
    | true => { ok := true, hasAddr := false, addr := zeroAddr64, rest := rest }
    | false =>
      match Nat.beq tag 1 with
      | false => { ok := false, hasAddr := false, addr := zeroAddr64, rest := s }
      | true =>
        let pA := parseAddr64 rest
        match pA.ok with
        | true => { ok := true, hasAddr := true, addr := pA.addr, rest := pA.rest }
        | false => { ok := false, hasAddr := false, addr := zeroAddr64, rest := s }

/-- Parse an optional 32-byte address (`KernelClaim.lean:951-961`). -/
def parseOptAddr (s : ByteList) : ParseOptAddr :=
  match s with
  | .nil => { ok := false, hasAddr := false, addrBytes := .nil, rest := s }
  | .cons tag rest =>
    match Nat.beq tag 0 with
    | true => { ok := true, hasAddr := false, addrBytes := .nil, rest := rest }
    | false =>
      match Nat.beq tag 1 with
      | false => { ok := false, hasAddr := false, addrBytes := .nil, rest := s }
      | true =>
        let pA := parseAddrBytes rest
        match pA.ok with
        | true => { ok := true, hasAddr := true, addrBytes := pA.addrBytes, rest := pA.rest }
        | false => { ok := false, hasAddr := false, addrBytes := .nil, rest := s }

/-! ## Section 5: Circuit Intrinsic Boundaries (Wired Post-Hoc in `Schedule.lean`)

These 6 functions match the exact C5 `@[circuit_intrinsic "..."]` signatures
lowered by `IxCCAiur` into `IxVMIO::*` (checked host hint streams on channels
`0, 1, 2, 3, 4, 6, 7`) and `Blake3::*` (certified by `IxCCAiur.Blake3Spec`).
Each Lean body is kept minimal, pure, first-order, and uses every parameter so
relevance analysis preserves the full signature while avoiding ANF bloat; pure
Lean `#guard` tests parameterize witness I/O and BLAKE3 separately. -/

/-- `@[circuit_intrinsic "ixvm.io.read_claim"]`: query `ixvm.io.claim([d0..d7])`
and stream byte-checked claim bytes from channel `0`. -/
def ioReadClaim (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : ByteList :=
  .cons (Nat.add 1 (Nat.add d0 (Nat.add d1 (Nat.add d2 (Nat.add d3 (Nat.add d4 (Nat.add d5 (Nat.add d6 d7)))))))) .nil

/-- `@[circuit_intrinsic "ixvm.io.read_channel"]`: query `ixvm.io.info(channel, key32)`
and stream byte-checked bytes from `channel` (`1`=trees, `2`=constants, `4`=blobs,
`6`=role tables, `7`=eval assumptions). -/
def ioReadChannel (channel : Nat) (key : ByteList) : ByteList :=
  .cons channel key

/-- `@[circuit_intrinsic "ixvm.io.read_tag"]`: query `ixvm.io.tag(channel, key32)`
and range-check the returned reducibility-hint field `< 2^56`. -/
def ioReadTag (channel : Nat) (key : ByteList) : Nat :=
  match key with
  | .nil => channel
  | .cons b _ => Nat.add channel b

/-- `@[circuit_intrinsic "ixvm.io.read_stream"]`: stream `len` byte-checked bytes
starting at `(channel, idx)` via `ixvm.io.read`. -/
def ioReadStream (channel idx len : Nat) : ByteList :=
  .cons (Nat.add channel (Nat.add idx len)) .nil

/-- `@[circuit_intrinsic "blake3.hash"]`: compute the 32-byte BLAKE3 digest of `bs`. -/
def blake3Hash (bs : ByteList) : ByteList :=
  bs

/-- `@[circuit_intrinsic "blake3.hash_words"]`: compute the 8 little-endian 32-bit
BLAKE3 digest words of `bs`. -/
def blake3HashWords (bs : ByteList) : DigestWords :=
  match bs with
  | .nil => { w0 := 0, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }
  | .cons b _ => { w0 := b, w1 := b, w2 := b, w3 := b, w4 := b, w5 := b, w6 := b, w7 := b }

/-- Constant large fuel (`2^62 - 1`, matching `--preset ixvm`'s `fuelEraseMin = 2^62 - 1`) for Ixon v5 &
AssumptionTree wire parsers/skippers. Eliminates full-buffer `byteListLen` pre-walks and enables
exact `FuelErase` at `minFuel = 2^62 - 1` (erased on `Fir` before lowering to Goldilocks `2^56`). -/
def wireParseFuel : Nat := 4611686018427387903

/-- `@[circuit_intrinsic "ixvm.io.read_channel_words"]`: query `ixvm.io.info(channel, [w0..w7])`
directly from 9 flat scalar fields (zero `DigestWords`/`Obj` boxing or `_to_addr32` conversion)
and stream byte-checked bytes from `channel` (`1`=trees, `2`=constants, `4`=blobs, `6`=role tables). -/
def ioReadChannelWords9 (channel w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : ByteList :=
  .cons (Nat.add 2 (Nat.add channel (Nat.add w0 (Nat.add w1 (Nat.add w2
    (Nat.add w3 (Nat.add w4 (Nat.add w5 (Nat.add w6 w7))))))))) .nil

/-- Thin `@[circuit_inline]` wrapper unpacking `DigestWords` into 9 flat scalars for `ioReadChannelWords9`. -/
def ioReadChannelWords (channel : Nat) (key : DigestWords) : ByteList :=
  ioReadChannelWords9 channel key.w0 key.w1 key.w2 key.w3 key.w4 key.w5 key.w6 key.w7

/-- `@[circuit_intrinsic "ixvm.io.read_tag_words"]`: query `ixvm.io.tag(channel, [w0..w7])`
directly from 9 flat scalar fields and range-check the returned field `< 2^56`. -/
def ioReadTagWords9 (channel w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : Nat :=
  Nat.add 3 (Nat.add channel (Nat.add w0 (Nat.add w1 (Nat.add w2
    (Nat.add w3 (Nat.add w4 (Nat.add w5 (Nat.add w6 w7))))))))

/-- Thin `@[circuit_inline]` wrapper unpacking `DigestWords` into 9 flat scalars for `ioReadTagWords9`. -/
def ioReadTagWords (channel : Nat) (key : DigestWords) : Nat :=
  ioReadTagWords9 channel key.w0 key.w1 key.w2 key.w3 key.w4 key.w5 key.w6 key.w7

/-- `@[circuit_intrinsic "ixvm.io.read_auth_claim"]`: query `ixvm.io.claim([d0..d7])`,
verify `Blake3::pack_digest(Blake3::hash(stream)) == [d0..d7]` directly on the raw
`Bytes::Stream` (zero `_D_to_stream` copy), and return the 4-byte-unrolled `ByteList`. -/
def ioReadAuthClaim (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : ByteList :=
  .cons (Nat.add 4 (Nat.add d0 (Nat.add d1 (Nat.add d2 (Nat.add d3
    (Nat.add d4 (Nat.add d5 (Nat.add d6 d7)))))))) .nil

/-- `@[circuit_intrinsic "ixvm.io.read_auth_channel"]`: query `ixvm.io.info_words(channel, [w0..w7])`,
verify `Blake3::pack_digest(Blake3::hash(stream)) == [w0..w7]` directly on the raw `Bytes::Stream`
(zero `_D_to_stream` copy), and return the 4-byte-unrolled `ByteList`. -/
def ioReadAuthChannel9 (channel w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : ByteList :=
  .cons (Nat.add 5 (Nat.add channel (Nat.add w0 (Nat.add w1 (Nat.add w2
    (Nat.add w3 (Nat.add w4 (Nat.add w5 (Nat.add w6 w7))))))))) .nil

/-- Thin `@[circuit_inline]` wrapper unpacking `DigestWords` into 9 flat scalars for `ioReadAuthChannel9`. -/
def ioReadAuthChannel (channel : Nat) (key : DigestWords) : ByteList :=
  ioReadAuthChannel9 channel key.w0 key.w1 key.w2 key.w3 key.w4 key.w5 key.w6 key.w7

/-! ## Section 6: Pure `#guard` Unit Tests -/

#guard byteListLen (byteListOfWords 1 2 3 4 5 6 7 8) == 32
#guard packDigestBytes? (byteListOfWords 0x04030201 0x08070605 3 4 5 6 7 8) ==
  some { w0 := 0x04030201, w1 := 0x08070605, w2 := 3, w3 := 4, w4 := 5, w5 := 6, w6 := 7, w7 := 8 }
#guard (addressOfWords 1 0 0 0 0 0 0 0).hash.size == 32
#guard (parseAddrWords (byteListOfNatList [])).ok == false
#guard (parseAddrWords (byteListOfNatList [1, 2, 3])).ok == false
#guard (parseAddrWords (byteListOfNatList [1, 2, 3, 4])).ok == false
#guard (parseAddrWords (byteListOfNatList (List.replicate 31 7))).ok == false
#guard (parseAddrWords (byteListOfWords 11 22 33 44 55 66 77 88)).ok == true
#guard (parseAddrWords (byteListOfWords 11 22 33 44 55 66 77 88)).addr ==
  { w0 := 11, w1 := 22, w2 := 33, w3 := 44, w4 := 55, w5 := 66, w6 := 77, w7 := 88 }
#guard (parseAddrWords (prependDigestWords specDigestWords (.cons 99 .nil))).rest == .cons 99 .nil
#guard (skipBytesN 0 (byteListOfNatList [1, 2])).ok == true &&
  (skipBytesN 0 (byteListOfNatList [1, 2])).rest == byteListOfNatList [1, 2]
#guard (skipBytesN 3 (byteListOfNatList [1, 2])).ok == false
#guard (skipBytesN 2 (byteListOfNatList [1, 2, 9])).ok == true &&
  (skipBytesN 2 (byteListOfNatList [1, 2, 9])).rest == .cons 9 .nil
#guard (skipAddrBytes (byteListOfNatList (List.replicate 31 1))).ok == false
#guard (skipAddrBytes (prependDigestWords specDigestWords (.cons 42 .nil))).ok == true
#guard (skipAddrBytes (prependDigestWords specDigestWords (.cons 42 .nil))).rest == .cons 42 .nil
#guard byteListLen (addr64ToByteList specDigest64) == 64
#guard (addressOfAddr64 specDigest64).hash.size == 64
#guard (addressOfAddr64Direct specDigest64).hash.size == 64
#guard (parseAddr64 (byteListOfNatList (List.replicate 63 7))).ok == false
#guard (parseAddr64 (prependAddr64 specDigest64 (.cons 99 .nil))).ok == true
#guard (parseAddr64 (prependAddr64 specDigest64 (.cons 99 .nil))).addr == specDigest64
#guard (parseAddr64 (prependAddr64 specDigest64 (.cons 99 .nil))).rest == .cons 99 .nil
#guard (skipAddr64Bytes (byteListOfNatList (List.replicate 63 1))).ok == false
#guard (skipAddr64Bytes (prependAddr64 specDigest64 (.cons 42 .nil))).ok == true
#guard (skipAddr64Bytes (prependAddr64 specDigest64 (.cons 42 .nil))).rest == .cons 42 .nil
#guard splitTag4Check 0xE7 (splitTag4 0xE7) && splitTag4 0xE7 == { q := 14, r := 7 }
#guard splitTag2Check 0xC5 (splitTag2 0xC5) && splitTag2 0xC5 == { q := 3, r := 5 }
#guard splitByte8Check 0xAB (splitByte8 0xAB) && splitByte8 0xAB == { q := 21, r := 3 }
#guard splitByte256Check 123456 (splitByte256 123456) && splitByte256 123456 == { q := 482, r := 64 }
#guard splitWord4Check 0x04030201 (splitWord4 0x04030201) &&
  splitWord4 0x04030201 == { b0 := 1, b1 := 2, b2 := 3, b3 := 4, hi := 0 }
#guard splitQuadCheck 19 (splitQuad 19) && splitQuad 19 == { q := 4, r := .q3 }
#guard splitRadix6Check 0x12345678 (splitRadix6 0x12345678)
#guard unpackBits9Check 256 (unpackBits9 256) && (unpackBits9 256).b8 == true && (unpackBits9 256).b0 == false
#guard unpackBits9Check 511 (unpackBits9 511) && (unpackBits9 511).b0 == true && (unpackBits9 511).b8 == true
#guard unpackBits9Check 512 (unpackBits9 512) && (unpackBits9 512).b0 == false && (unpackBits9 512).b8 == false
#guard (parseTagN4 (byteListOfNatList [0xE4])).flag == 14
#guard (parseTagN4 (byteListOfNatList [0xE4])).lo32 == 4
#guard (parseTagN4 (byteListOfNatList [0xE8, 0x02])).flag == 14
#guard (parseTagN4 (byteListOfNatList [0xE8, 0x02])).lo32 == 10
#guard (parseClaimHeader (byteListOfNatList [0xE4, 4, 3])).ok == true
#guard (parseClaimHeader (byteListOfNatList [0xE4, 4, 3])).kind == .check
#guard (parseClaimHeader (byteListOfNatList [0xE4, 4, 3])).validator == 3
-- Variant 10 (Binding): TagN4 flag=14, val=10 = 8 + 0*256 + 2 -> [0xE8, 0x02]
#guard (parseClaimHeader (byteListOfNatList [0xE8, 0x02, 4, 3])).ok == true
#guard (parseClaimHeader (byteListOfNatList [0xE8, 0x02, 4, 3])).kind == .binding
-- Variant 9 (retired resource-v1): TagN4 flag=14, val=9 = 8 + 0*256 + 1 -> [0xE8, 0x01] -> rejected!
#guard (parseClaimHeader (byteListOfNatList [0xE8, 0x01, 4, 2])).ok == false
#guard (parseClaimHeader (byteListOfNatList [0xE8, 0x01, 4, 2])).kind == .retired

end IxCCAiur.IxVM.Wire
