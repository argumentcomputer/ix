import IxCCAiur.Compression.StarkWire
import CertiFriP3.Wire

/-! # Primitive readers of the two wire decoders (`WireBridge.Prim`)

`StarkWire` reads a `ByteList` of natural numbers with readers returning monomorphic records
`{ ok, val, rest }`; CertiFRI's `CertiFri.P3.Wire` reads a `List UInt8` with `Option`-valued
decoders. On the bytes `ofBytes bs` of a byte list `bs` the primitive readers of the two sides
are the same function:

* `readLeNatAux_ofBytes`: the `k`-byte little-endian reader is `uLEAux k`;
* `readU64LE_ofBytes`: the 8-byte word reader is `u64`, with the word's bytes split as two
  `u32` halves (`u64BytesOfPair`);
* `readGlCanonical_ofBytes`, `readExtGl_ofBytes`: the canonical Goldilocks and cubic-extension
  readers are `felt` and `ext3`, the values related by `Goldilocks.toNat` (`extGlOf`);
* `readDigest_ofBytes`: the digest reader is `digest`, the digest's eight `u32` words laid out
  as four `u64` words (`digestBytesOf`);
* `readCount_ofBytes`: the length reader is `u64` restricted to values below `2 ^ 32` and at
  most the number of remaining bytes.

`manyAux_acc` moves the accumulator of CertiFRI's `many` out of the recursion, which the
vector lemmas of the other `WireBridge` modules use.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire
open CertiFri.P3 CertiFri.P3.Wire CertiFri.P3.Wire.Decoder

/-! ## Conversions -/

/-- The `ByteList` of a list of bytes. -/
def ofBytes : List UInt8 → ByteList
  | [] => .nil
  | b :: rest => .cons b.toNat (ofBytes rest)

theorem byteListLen_ofBytes : ∀ bs : List UInt8, byteListLen (ofBytes bs) = bs.length
  | [] => rfl
  | _ :: rest => by
    simp only [ofBytes, byteListLen, byteListLen_ofBytes rest, List.length_cons]
    omega

/-- Little-endian value of an 8-byte word (`StarkWire.U64Bytes`). -/
def u64Val (x : U64Bytes) : Nat :=
  (x.b0 + 256 * x.b1 + 65536 * x.b2 + 16777216 * x.b3) +
  4294967296 * (x.b4 + 256 * x.b5 + 65536 * x.b6 + 16777216 * x.b7)

/-- The 8-byte word whose low and high `u32` halves are `lo` and `hi`, as `readU64LE` builds it. -/
def u64BytesOfPair (lo hi : Nat) : U64Bytes :=
  let l := u64BytesOfU32 lo
  let h := u64BytesOfU32 hi
  { b0 := l.b0, b1 := l.b1, b2 := l.b2, b3 := l.b3, b4 := h.b0, b5 := h.b1, b6 := h.b2, b7 := h.b3 }

theorem u64Val_u64BytesOfPair {lo hi : Nat} (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    u64Val (u64BytesOfPair lo hi) = lo + 2 ^ 32 * hi := by
  simp only [u64Val, u64BytesOfPair, u64BytesOfU32]
  omega

/-- The cubic-extension element of `StarkWire` with the canonical coordinates of `x`. -/
def extGlOf (x : GoldilocksExt3) : ExtGl :=
  { c0 := x.c0.toNat, c1 := x.c1.toNat, c2 := x.c2.toNat }

/-- The four 8-byte words of a digest's eight little-endian `u32` words. -/
def digestBytesOf (d : Digest) : DigestBytes :=
  { d0 := u64BytesOfPair d.w0.toNat d.w1.toNat
    d1 := u64BytesOfPair d.w2.toNat d.w3.toNat
    d2 := u64BytesOfPair d.w4.toNat d.w5.toNat
    d3 := u64BytesOfPair d.w6.toNat d.w7.toNat }

/-! ## Little-endian integers -/

/-- The `k`-byte reader of `StarkWire` is CertiFRI's `uLEAux k`, its value scaled by `shift` and
offset by `acc`. -/
theorem readLeNatAux_ofBytes (k : Nat) :
    ∀ (bs : List UInt8) (shift acc : Nat),
      readLeNatAux k (ofBytes bs) shift acc =
        match uLEAux k bs with
        | some (n, r) => { ok := 1, val := acc + shift * n, rest := ofBytes r }
        | none => { ok := 0, val := 0, rest := .nil } := by
  induction k with
  | zero => intro bs shift acc; simp [readLeNatAux, uLEAux]
  | succ k ih =>
    intro bs shift acc
    cases bs with
    | nil => simp [readLeNatAux, uLEAux, ofBytes]
    | cons b bs =>
      have hb : b.toNat < 256 := b.toNat_lt
      simp only [readLeNatAux, ofBytes, hb, ↓reduceIte, uLEAux, ih]
      cases uLEAux k bs with
      | none => rfl
      | some p =>
        obtain ⟨n, r⟩ := p
        simp only [ParseNat.mk.injEq, and_true, true_and]
        rw [Nat.mul_add, Nat.mul_comm b.toNat shift, ← Nat.mul_assoc, Nat.mul_comm shift 256]
        omega

theorem uLEAux_lt : ∀ (k : Nat) (bs : List UInt8) (n : Nat) (r : List UInt8),
    uLEAux k bs = some (n, r) → n < 256 ^ k
  | 0, bs, n, r, h => by simp [uLEAux] at h; simp [← h.1]
  | _ + 1, [], _, _, h => by simp [uLEAux] at h
  | k + 1, b :: bs, n, r, h => by
    simp only [uLEAux] at h
    cases h' : uLEAux k bs with
    | none => simp [h'] at h
    | some p =>
      obtain ⟨m, r'⟩ := p
      simp only [h', Option.some.injEq, Prod.mk.injEq] at h
      have hm := uLEAux_lt k bs m r' h'
      have hb := b.toNat_lt
      rw [← h.1, Nat.pow_succ]
      have : 256 * m + 256 ≤ 256 ^ k * 256 := by
        rw [Nat.mul_comm (256 ^ k)]; exact Nat.mul_le_mul_left 256 hm
      omega

/-- An `(j + k)`-byte read is a `j`-byte read followed by a `k`-byte read. -/
theorem uLEAux_add (j k : Nat) : ∀ bs : List UInt8,
    uLEAux (j + k) bs =
      match uLEAux j bs with
      | some (lo, r1) =>
        match uLEAux k r1 with
        | some (hi, r) => some (lo + 256 ^ j * hi, r)
        | none => none
      | none => none := by
  induction j with
  | zero =>
    intro bs
    simp only [Nat.zero_add, uLEAux, Nat.pow_zero, Nat.one_mul]
    cases uLEAux k bs with
    | none => rfl
    | some p => rfl
  | succ j ih =>
    intro bs
    cases bs with
    | nil =>
      rw [show j + 1 + k = (j + k) + 1 by omega]
      simp [uLEAux]
    | cons b bs =>
      rw [show j + 1 + k = (j + k) + 1 by omega]
      simp only [uLEAux, ih]
      cases uLEAux j bs with
      | none => rfl
      | some p =>
        obtain ⟨lo, r1⟩ := p
        simp only
        cases uLEAux k r1 with
        | none => rfl
        | some q =>
          obtain ⟨hi, r⟩ := q
          simp only [Option.some.injEq, Prod.mk.injEq, and_true]
          rw [Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm 256 (256 ^ j) hi]
          omega

theorem readU8_ofBytes (bs : List UInt8) :
    readU8 (ofBytes bs) =
      match u8 bs with
      | some (n, r) => { ok := 1, val := n, rest := ofBytes r }
      | none => { ok := 0, val := 0, rest := .nil } := by
  rw [readU8_eq_readLeNatAux]
  unfold u8 uLE
  rw [readLeNatAux_ofBytes]
  cases uLEAux 1 bs with
  | none => rfl
  | some p => obtain ⟨n, r⟩ := p; simp

theorem readU16LE_ofBytes (bs : List UInt8) :
    readU16LE (ofBytes bs) =
      match u16 bs with
      | some (n, r) => { ok := 1, val := n, rest := ofBytes r }
      | none => { ok := 0, val := 0, rest := .nil } := by
  rw [readU16LE_eq_readLeNatAux]
  unfold u16 uLE
  rw [readLeNatAux_ofBytes]
  cases uLEAux 2 bs with
  | none => rfl
  | some p => obtain ⟨n, r⟩ := p; simp

theorem readU32LE_ofBytes (bs : List UInt8) :
    readU32LE (ofBytes bs) =
      match u32 bs with
      | some (n, r) => { ok := 1, val := n, rest := ofBytes r }
      | none => { ok := 0, val := 0, rest := .nil } := by
  rw [readU32LE_eq_readLeNatAux]
  unfold u32 uLE
  rw [readLeNatAux_ofBytes]
  cases uLEAux 4 bs with
  | none => rfl
  | some p => obtain ⟨n, r⟩ := p; simp

/-- `readU64LE` succeeds exactly when `u64` does, with the word of `u64`'s value. -/
theorem readU64LE_ofBytes (bs : List UInt8) :
    match u64 bs with
    | some (n, r) =>
      (readU64LE (ofBytes bs)).ok = 1 ∧ u64Val (readU64LE (ofBytes bs)).val = n ∧
        (readU64LE (ofBytes bs)).rest = ofBytes r ∧
        (readU64LE (ofBytes bs)).val = u64BytesOfPair (n % 2 ^ 32) (n / 2 ^ 32)
    | none => (readU64LE (ofBytes bs)).ok = 0 := by
  unfold u64 uLE
  rw [show (8 : Nat) = 4 + 4 from rfl, uLEAux_add]
  have hok := readU64LE_ok_eq_readLeNatAux (ofBytes bs)
  simp only [readLeNatAux_ofBytes] at hok
  cases h1 : uLEAux 4 bs with
  | none =>
    simp [h1, readLeNatAux] at hok
    exact hok
  | some p =>
    obtain ⟨lo, r1⟩ := p
    simp only [h1, readLeNatAux_ofBytes] at hok
    cases h2 : uLEAux 4 r1 with
    | none =>
      simp [h2] at hok ⊢
      exact hok
    | some q =>
      obtain ⟨hi, r⟩ := q
      simp only [h2, Nat.mul_one] at hok
      have hlo : lo < 2 ^ 32 := uLEAux_lt 4 bs lo r1 h1
      have hhi : hi < 2 ^ 32 := uLEAux_lt 4 r1 hi r h2
      have hm : (lo + 256 ^ 4 * hi) % 2 ^ 32 = lo := by omega
      have hd : (lo + 256 ^ 4 * hi) / 2 ^ 32 = hi := by omega
      rw [readU64LE_eq_of_ok hok]
      simp only [readLeNatAux_ofBytes, h1, h2, Nat.zero_add, Nat.one_mul, Nat.mul_one,
        true_and, hm, hd]
      refine ⟨?_, rfl⟩
      have := u64Val_u64BytesOfPair hlo hhi
      simp only [u64BytesOfPair] at this
      rw [this]

/-! ## Decoder plumbing -/

theorem bind_apply_some {α β : Type} {p : Decoder α} {f : α → Decoder β} {bs : List UInt8}
    {a : α} {r : List UInt8} (h : p bs = some (a, r)) : (p >>= f) bs = f a r := by
  show Decoder.bind p f bs = _
  unfold Decoder.bind; rw [h]

theorem bind_apply_none {α β : Type} {p : Decoder α} {f : α → Decoder β} {bs : List UInt8}
    (h : p bs = none) : (p >>= f) bs = none := by
  show Decoder.bind p f bs = _
  unfold Decoder.bind; rw [h]

theorem pure_apply {α : Type} (a : α) (bs : List UInt8) :
    (pure a : Decoder α) bs = some (a, bs) := rfl

/-! ## Field elements and digests -/

/-- `glLtPBytes` decides `u64Val x < p` on words of bytes. -/
theorem glLtPBytes_eq_one_iff {x : U64Bytes}
    (h0 : x.b0 < 256) (h1 : x.b1 < 256) (h2 : x.b2 < 256) (h3 : x.b3 < 256)
    (h4 : x.b4 < 256) (h5 : x.b5 < 256) (h6 : x.b6 < 256) (h7 : x.b7 < 256) :
    glLtPBytes x = 1 ↔ u64Val x < Goldilocks.order := by
  rcases x with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [glLtPBytes, u64Val]
  rw [show Goldilocks.order = 18446744069414584321 from rfl]
  by_cases hhi : b4 + b5 + b6 + b7 = 1020
  · simp only [hhi, beq_self_eq_true, ↓reduceIte]
    by_cases hlo : b0 + b1 + b2 + b3 = 0
    · simp only [hlo, beq_self_eq_true, ↓reduceIte, true_iff]
      omega
    · have hloB : (b0 + b1 + b2 + b3 == 0) = false := beq_false_of_ne hlo
      simp only [hloB, Bool.false_eq_true, ↓reduceIte]
      omega
  · have hhiB : (b4 + b5 + b6 + b7 == 1020) = false := beq_false_of_ne hhi
    simp only [hhiB, Bool.false_eq_true, ↓reduceIte, true_iff]
    omega

theorem glLtPBytes_zero_or_one (x : U64Bytes) : glLtPBytes x = 0 ∨ glLtPBytes x = 1 := by
  simp only [glLtPBytes]
  split
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inr rfl

theorem glLtPBytes_u64BytesOfPair {lo hi : Nat} (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    glLtPBytes (u64BytesOfPair lo hi) = 1 ↔ lo + 2 ^ 32 * hi < Goldilocks.order := by
  rw [← u64Val_u64BytesOfPair hlo hhi]
  apply glLtPBytes_eq_one_iff <;> simp only [u64BytesOfPair, u64BytesOfU32] <;> omega

theorem glValBytes_u64BytesOfPair {lo hi : Nat} (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32)
    (hp : lo + 2 ^ 32 * hi < Goldilocks.order) :
    glValBytes (u64BytesOfPair lo hi) = lo + 2 ^ 32 * hi := by
  have hval := u64Val_u64BytesOfPair hlo hhi
  simp only [glValBytes, glOfU32Pair, glAdd, glMul]
  simp only [u64Val, u64BytesOfPair] at hval
  rw [show glPrime = Goldilocks.order from rfl]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_comm _ 4294967296]
  rw [show (u64BytesOfPair lo hi).b0 + 256 * (u64BytesOfPair lo hi).b1 +
      65536 * (u64BytesOfPair lo hi).b2 + 16777216 * (u64BytesOfPair lo hi).b3 +
      4294967296 * ((u64BytesOfPair lo hi).b4 + 256 * (u64BytesOfPair lo hi).b5 +
      65536 * (u64BytesOfPair lo hi).b6 + 16777216 * (u64BytesOfPair lo hi).b7) =
      lo + 2 ^ 32 * hi from hval]
  exact Nat.mod_eq_of_lt hp

theorem feltOfNat?_eq_some {n : Nat} (hn : n < Goldilocks.order) :
    ∃ a : Goldilocks, feltOfNat? n = some a ∧ a.toNat = n := by
  have h64 : n < 2 ^ 64 := Nat.lt_trans hn (by decide)
  refine ⟨⟨UInt64.ofNat n, ?_⟩, ?_, ?_⟩
  · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' h64]; exact hn
  · unfold feltOfNat? Goldilocks.ofCanonical?
    have h' : UInt64.ofNat n < (0xFFFFFFFF00000001 : UInt64) := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' h64]; exact hn
    simp [hn, h']
  · simp only [Goldilocks.toNat]; exact UInt64.toNat_ofNat_of_lt' h64

theorem feltOfNat?_eq_none {n : Nat} (hn : ¬ n < Goldilocks.order) : feltOfNat? n = none := by
  unfold feltOfNat?; simp [hn]

theorem felt_eq (bs : List UInt8) :
    felt bs =
      match u64 bs with
      | some (n, rest) =>
        match feltOfNat? n with
        | some a => some (a, rest)
        | none => none
      | none => none := by
  show Decoder.bind u64 _ bs = _
  unfold Decoder.bind
  cases u64 bs with
  | none => rfl
  | some p =>
    obtain ⟨n, rest⟩ := p
    simp only
    cases feltOfNat? n <;> rfl

/-- The canonical Goldilocks reader of `StarkWire` is `felt`. -/
theorem readGlCanonical_ofBytes (bs : List UInt8) :
    match felt bs with
    | some (a, r) =>
      (readGlCanonical (ofBytes bs)).ok = 1 ∧ (readGlCanonical (ofBytes bs)).val = a.toNat ∧
        (readGlCanonical (ofBytes bs)).rest = ofBytes r
    | none => (readGlCanonical (ofBytes bs)).ok = 0 := by
  have hu := readU64LE_ofBytes bs
  rw [felt_eq]
  unfold readGlCanonical
  cases h : u64 bs with
  | none =>
    rw [h] at hu; simp [hu]
  | some p =>
    obtain ⟨n, r⟩ := p
    rw [h] at hu
    obtain ⟨hok, _, hrest, hval⟩ := hu
    have hn64 := uLEAux_lt 8 bs n r h
    have hlo : n % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hhi : n / 2 ^ 32 < 2 ^ 32 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; exact hn64
    have hsplit : n % 2 ^ 32 + 2 ^ 32 * (n / 2 ^ 32) = n := Nat.mod_add_div n _
    by_cases hp : n < Goldilocks.order
    · obtain ⟨a, ha, hav⟩ := feltOfNat?_eq_some hp
      simp only [ha]
      have hlt : glLtPBytes (readU64LE (ofBytes bs)).val = 1 := by
        rw [hval, glLtPBytes_u64BytesOfPair hlo hhi, hsplit]; exact hp
      simp only [hok, hlt, Nat.mul_one, beq_self_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_, hrest⟩
      rw [hval, glValBytes_u64BytesOfPair hlo hhi (by rw [hsplit]; exact hp), hsplit, hav]
    · simp only [feltOfNat?_eq_none hp]
      have hlt : glLtPBytes (readU64LE (ofBytes bs)).val ≠ 1 := by
        rw [hval, Ne, glLtPBytes_u64BytesOfPair hlo hhi, hsplit]; exact hp
      have h0 : glLtPBytes (readU64LE (ofBytes bs)).val = 0 :=
        (glLtPBytes_zero_or_one _).resolve_right hlt
      simp [hok, h0]

/-- The cubic-extension reader of `StarkWire` is `ext3`. -/
theorem readExtGl_ofBytes (bs : List UInt8) :
    match ext3 bs with
    | some (x, r) =>
      (readExtGl (ofBytes bs)).ok = 1 ∧ (readExtGl (ofBytes bs)).val = extGlOf x ∧
        (readExtGl (ofBytes bs)).rest = ofBytes r
    | none => (readExtGl (ofBytes bs)).ok = 0 := by
  unfold readExtGl
  have h0 := readGlCanonical_ofBytes bs
  cases hf0 : felt bs with
  | none =>
    rw [hf0] at h0
    have he : ext3 bs = none := by unfold ext3; rw [bind_apply_none hf0]
    rw [he]; simp [h0]
  | some p0 =>
    obtain ⟨c0, r0⟩ := p0
    rw [hf0] at h0
    obtain ⟨ok0, v0, rs0⟩ := h0
    have h1 := readGlCanonical_ofBytes r0
    cases hf1 : felt r0 with
    | none =>
      rw [hf1] at h1
      have he : ext3 bs = none := by
        unfold ext3; rw [bind_apply_some hf0, bind_apply_none hf1]
      rw [he]; simp [ok0, rs0, h1]
    | some p1 =>
      obtain ⟨c1, r1⟩ := p1
      rw [hf1] at h1
      obtain ⟨ok1, v1, rs1⟩ := h1
      have h2 := readGlCanonical_ofBytes r1
      cases hf2 : felt r1 with
      | none =>
        rw [hf2] at h2
        have he : ext3 bs = none := by
          unfold ext3; rw [bind_apply_some hf0, bind_apply_some hf1, bind_apply_none hf2]
        rw [he]; simp [ok0, rs0, ok1, rs1, h2]
      | some p2 =>
        obtain ⟨c2, r2⟩ := p2
        rw [hf2] at h2
        obtain ⟨ok2, v2, rs2⟩ := h2
        have he : ext3 bs = some (⟨c0, c1, c2⟩, r2) := by
          unfold ext3
          rw [bind_apply_some hf0, bind_apply_some hf1, bind_apply_some hf2]; rfl
        rw [he]
        simp only [rs0, rs1, ok0, ok1, ok2, Nat.mul_one, Nat.one_ne_zero, beq_iff_eq,
          ↓reduceIte, true_and]
        refine ⟨?_, rs2⟩
        simp only [extGlOf, v0, v1, v2]

/-- Two `u32` reads, as `readU64LE` makes them. -/
theorem readU64LE_pair (s : List UInt8) :
    match u32 s with
    | some (lo, r1) =>
      match u32 r1 with
      | some (hi, r) =>
        (readU64LE (ofBytes s)).ok = 1 ∧ (readU64LE (ofBytes s)).val = u64BytesOfPair lo hi ∧
          (readU64LE (ofBytes s)).rest = ofBytes r
      | none => (readU64LE (ofBytes s)).ok = 0
    | none => (readU64LE (ofBytes s)).ok = 0 := by
  unfold u32 uLE
  have hok := readU64LE_ok_eq_readLeNatAux (ofBytes s)
  simp only [readLeNatAux_ofBytes] at hok
  cases h1 : uLEAux 4 s with
  | none =>
    simp [h1, readLeNatAux] at hok
    exact hok
  | some p =>
    obtain ⟨lo, r1⟩ := p
    simp only [h1, readLeNatAux_ofBytes] at hok
    cases h2 : uLEAux 4 r1 with
    | none =>
      simp [h2] at hok ⊢
      exact hok
    | some q =>
      obtain ⟨hi, r⟩ := q
      simp only [h2, Nat.mul_one] at hok
      rw [readU64LE_eq_of_ok hok]
      simp [readLeNatAux_ofBytes, h1, h2, u64BytesOfPair]

theorem u32_toNat {bs r : List UInt8} {n : Nat} (h : u32 bs = some (n, r)) :
    (UInt32.ofNat n).toNat = n :=
  UInt32.toNat_ofNat_of_lt' (uLEAux_lt 4 bs n r h)

/-- The digest reader of `StarkWire` is `digest`, the eight `u32` words laid out as four `u64`
words. -/
theorem readDigest_ofBytes (bs : List UInt8) :
    match digest bs with
    | some (d, r) =>
      (readDigest (ofBytes bs)).ok = 1 ∧ (readDigest (ofBytes bs)).val = digestBytesOf d ∧
        (readDigest (ofBytes bs)).rest = ofBytes r
    | none => (readDigest (ofBytes bs)).ok = 0 := by
  unfold readDigest
  have p0 := readU64LE_pair bs
  cases h0 : u32 bs with
  | none =>
    simp only [h0] at p0
    have hd : digest bs = none := by unfold digest; rw [bind_apply_none h0]
    rw [hd]; simp [p0]
  | some q0 =>
  obtain ⟨w0, r0⟩ := q0
  simp only [h0] at p0
  cases h1 : u32 r0 with
  | none =>
    simp only [h1] at p0
    have hd : digest bs = none := by
      unfold digest; rw [bind_apply_some h0, bind_apply_none h1]
    rw [hd]; simp [p0]
  | some q1 =>
  obtain ⟨w1, r1⟩ := q1
  simp only [h1] at p0
  obtain ⟨ok0, v0, rs0⟩ := p0
  have p1 := readU64LE_pair r1
  cases h2 : u32 r1 with
  | none =>
    simp only [h2] at p1
    have hd : digest bs = none := by
      unfold digest; rw [bind_apply_some h0, bind_apply_some h1, bind_apply_none h2]
    rw [hd]; simp [ok0, rs0, p1]
  | some q2 =>
  obtain ⟨w2, r2⟩ := q2
  simp only [h2] at p1
  cases h3 : u32 r2 with
  | none =>
    simp only [h3] at p1
    have hd : digest bs = none := by
      unfold digest
      rw [bind_apply_some h0, bind_apply_some h1, bind_apply_some h2, bind_apply_none h3]
    rw [hd]; simp [ok0, rs0, p1]
  | some q3 =>
  obtain ⟨w3, r3⟩ := q3
  simp only [h3] at p1
  obtain ⟨ok1, v1, rs1⟩ := p1
  have p2 := readU64LE_pair r3
  cases h4 : u32 r3 with
  | none =>
    simp only [h4] at p2
    have hd : digest bs = none := by
      unfold digest
      rw [bind_apply_some h0, bind_apply_some h1, bind_apply_some h2, bind_apply_some h3,
        bind_apply_none h4]
    rw [hd]; simp [ok0, rs0, ok1, rs1, p2]
  | some q4 =>
  obtain ⟨w4, r4⟩ := q4
  simp only [h4] at p2
  cases h5 : u32 r4 with
  | none =>
    simp only [h5] at p2
    have hd : digest bs = none := by
      unfold digest
      rw [bind_apply_some h0, bind_apply_some h1, bind_apply_some h2, bind_apply_some h3,
        bind_apply_some h4, bind_apply_none h5]
    rw [hd]; simp [ok0, rs0, ok1, rs1, p2]
  | some q5 =>
  obtain ⟨w5, r5⟩ := q5
  simp only [h5] at p2
  obtain ⟨ok2, v2, rs2⟩ := p2
  have p3 := readU64LE_pair r5
  cases h6 : u32 r5 with
  | none =>
    simp only [h6] at p3
    have hd : digest bs = none := by
      unfold digest
      rw [bind_apply_some h0, bind_apply_some h1, bind_apply_some h2, bind_apply_some h3,
        bind_apply_some h4, bind_apply_some h5, bind_apply_none h6]
    rw [hd]; simp [ok0, rs0, ok1, rs1, ok2, rs2, p3]
  | some q6 =>
  obtain ⟨w6, r6⟩ := q6
  simp only [h6] at p3
  cases h7 : u32 r6 with
  | none =>
    simp only [h7] at p3
    have hd : digest bs = none := by
      unfold digest
      rw [bind_apply_some h0, bind_apply_some h1, bind_apply_some h2, bind_apply_some h3,
        bind_apply_some h4, bind_apply_some h5, bind_apply_some h6, bind_apply_none h7]
    rw [hd]; simp [ok0, rs0, ok1, rs1, ok2, rs2, p3]
  | some q7 =>
  obtain ⟨w7, r7⟩ := q7
  simp only [h7] at p3
  obtain ⟨ok3, v3, rs3⟩ := p3
  have hd : digest bs = some (⟨UInt32.ofNat w0, UInt32.ofNat w1, UInt32.ofNat w2,
      UInt32.ofNat w3, UInt32.ofNat w4, UInt32.ofNat w5, UInt32.ofNat w6, UInt32.ofNat w7⟩, r7) := by
    unfold digest
    rw [bind_apply_some h0, bind_apply_some h1, bind_apply_some h2, bind_apply_some h3,
      bind_apply_some h4, bind_apply_some h5, bind_apply_some h6, bind_apply_some h7]; rfl
  rw [hd]
  simp only [ok0, ok1, ok2, ok3, rs0, rs1, rs2, rs3, v0, v1, v2, v3, Nat.mul_one,
    digestBytesOf, u32_toNat h0, u32_toNat h1, u32_toNat h2, u32_toNat h3, u32_toNat h4,
    u32_toNat h5, u32_toNat h6, u32_toNat h7, and_self]

/-- The length reader of `StarkWire` is `u64`, accepting only lengths below `2 ^ 32` that are at
most the number of remaining bytes. -/
theorem readCount_ofBytes (bs : List UInt8) :
    match u64 bs with
    | some (n, r) =>
      if n < 2 ^ 32 ∧ n ≤ r.length then
        (readCount (ofBytes bs)).ok = 1 ∧ (readCount (ofBytes bs)).val = n ∧
          (readCount (ofBytes bs)).rest = ofBytes r
      else (readCount (ofBytes bs)).ok = 0
    | none => (readCount (ofBytes bs)).ok = 0 := by
  have hu := readU64LE_ofBytes bs
  unfold readCount
  cases h : u64 bs with
  | none => rw [h] at hu; simp [hu]
  | some p =>
    obtain ⟨n, r⟩ := p
    rw [h] at hu
    obtain ⟨hok, _, hrest, hval⟩ := hu
    have hn64 := uLEAux_lt 8 bs n r h
    simp only [hok, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, hval, hrest, byteListLen_ofBytes]
    simp only [u64BytesOfPair, u64BytesOfU32]
    by_cases hsm : n < 2 ^ 32
    · have hd : n / 2 ^ 32 = 0 := Nat.div_eq_of_lt hsm
      have hm : n % 2 ^ 32 = n := Nat.mod_eq_of_lt hsm
      simp only [hd, hm, Nat.zero_mod, Nat.zero_div, Nat.add_zero, ↓reduceIte, hsm, true_and]
      have hrec : n % 256 + 256 * (n / 256 % 256) + 65536 * (n / 256 / 256 % 256) +
          16777216 * (n / 256 / 256 / 256 % 256) = n := by omega
      rw [hrec]
      by_cases hle : n ≤ r.length
      · simp [hle]
      · simp [hle]
    · have hne : n / 2 ^ 32 % 256 + n / 2 ^ 32 / 256 % 256 + n / 2 ^ 32 / 256 / 256 % 256 +
          n / 2 ^ 32 / 256 / 256 / 256 % 256 ≠ 0 := by omega
      simp only [hsm, false_and, ↓reduceIte, hne]

/-! ## `many` -/

theorem manyAux_acc {α : Type} (p : Decoder α) :
    ∀ (n : Nat) (acc : Array α) (bs : List UInt8),
      manyAux p n acc bs = (manyAux p n #[] bs).map fun x => (acc ++ x.1, x.2)
  | 0, acc, bs => by simp [manyAux]
  | n + 1, acc, bs => by
    simp only [manyAux]
    cases p bs with
    | none => rfl
    | some q =>
      obtain ⟨a, rest⟩ := q
      simp only
      rw [manyAux_acc p n (acc.push a) rest, manyAux_acc p n (#[].push a) rest, Option.map_map]
      congr 1
      funext x
      simp only [Function.comp, Array.push_eq_append, Array.append_assoc, Array.empty_append]

/-- One step of `many`: the first value, then `n` more. -/
theorem many_succ {α : Type} (p : Decoder α) (n : Nat) (bs : List UInt8) :
    many p (n + 1) bs =
      match p bs with
      | some (a, rest) => (many p n rest).map fun x => (#[a] ++ x.1, x.2)
      | none => none := by
  unfold many
  simp only [manyAux]
  cases p bs with
  | none => rfl
  | some q => obtain ⟨a, rest⟩ := q; exact manyAux_acc p n _ rest

theorem many_zero {α : Type} (p : Decoder α) (bs : List UInt8) : many p 0 bs = some (#[], bs) :=
  rfl

end WireBridge
