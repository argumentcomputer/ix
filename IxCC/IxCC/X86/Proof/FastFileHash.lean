import IxCC.Crypto.B2M16

/-!
# Doppio-Style 1024B-`Nat` Kernel-Fast ELF `File` Hashing (`IxCC.X86.Proof.FastFileHash`)

Port of Doppio's 1024B-`Nat`-chunked `File` / `Section` / `seq`-forced kernel SHA-256
(`Doppio/Headline/File.lean`, `Doppio/Bytes/Section.lean`, `Doppio/Bytes/Sha256.lean`,
`Doppio/Bytes/FileSha.lean`; Apache-2.0, see `IxCC/IxCC/X86/Proof/NOTICE`), extended
with an exact proved bridge to `ByteArray` and `IxCC.Crypto.B2M16` (`BLAKE2b-512` / `B2M16`).

Because `1024 = 8 * 128 = 128 * 8` and `16384 = 16 * 1024`:
- Every 8-byte-aligned 64-bit word of a `B2M16` 128-byte BLAKE2b block lies strictly
  inside a single 1024-byte `Nat` chunk (zero chunk-boundary crossing, zero `ByteArray.extract`).
- `FastFile.b2m16Root_eq_root` and `FastFile.ofByteArray_b2m16Root` prove bit-for-bit
  identity between 1024B-`Nat` chunked hashing and `IxCC.Crypto.B2M16.root` /
  `AddressV1.b2m16Pure` with zero TCB change!
-/

set_option autoImplicit false

namespace IxCC.X86.Proof.FastFileHash

open IxCC.Crypto

/-! ## 1. 1024B-`Nat`-Chunked `FastFile` & `FastSection` -/

/-- Number of bytes packed into one `Nat` chunk (`1024 B = 8192 bits`). -/
def chunkBytes : Nat := 1024

/-- A binary file as compact Lean kernel data: total byte size `size`, and bytes packed
1024 per `Nat` (little-endian: byte `k` of chunk `c` is `c / 256 ^ k % 256`), 64 chunks
per row (Doppio's `File` layout). -/
structure FastFile where
  size : Nat
  rows : List (List Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace FastFile

/-- Chunk `q` (holding bytes `[1024 * q, 1024 * (q + 1))`). -/
def chunk (f : FastFile) (q : Nat) : Nat :=
  (f.rows.getD (q / 64) []).getD (q % 64) 0

/-- Byte at offset `o` of the file; `0` past `f.size`. -/
def byte (f : FastFile) (o : Nat) : Nat :=
  if o < f.size then f.chunk (o / 1024) / 256 ^ (o % 1024) % 256 else 0

/-- `n` bytes starting at offset `o`. -/
def bytes (f : FastFile) (o n : Nat) : List Nat :=
  (List.range n).map fun i => f.byte (o + i)

/-- Little-endian natural number read from `n` bytes starting at `o`. -/
def num (f : FastFile) (o n : Nat) : Nat :=
  (f.bytes o n).foldr (fun b v => b + 256 * v) 0

/-- Every chunk is a 1024-byte (`< 2 ^ 8192`) natural number. -/
def WF (f : FastFile) : Prop :=
  ∀ q : Nat, f.chunk q < 2 ^ (8 * chunkBytes)

/-- Kernel-decidable check of `FastFile.WF`. -/
def fileOk (f : FastFile) : Bool :=
  f.rows.all fun row => row.all fun c => Nat.beq (Nat.shiftRight c 8192) 0

theorem wf_of_ok {f : FastFile} (h : f.fileOk = true) : f.WF := by
  intro q
  unfold chunk
  simp only [List.getD_eq_getElem?_getD]
  cases hr : f.rows[q / 64]? with
  | none => exact Nat.two_pow_pos _
  | some row =>
      have hrow := List.all_eq_true.mp h row (List.mem_of_getElem? hr)
      simp only [Option.getD_some]
      cases hc : row[q % 64]? with
      | none => exact Nat.two_pow_pos _
      | some c =>
          have h0 : c >>> (8 * chunkBytes) = 0 :=
            Nat.eq_of_beq_eq_true (List.all_eq_true.mp hrow c (List.mem_of_getElem? hc))
          rw [Nat.shiftRight_eq_div_pow] at h0
          exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos _) h0

/-- Every row except possibly the last has exact length 64 (Doppio `rowsOk`). -/
def rowsOk : List (List Nat) → Bool
  | [] => true
  | [row] => Nat.ble row.length 64
  | row :: rows => Nat.beq row.length 64 && rowsOk rows

theorem getD_flatten : ∀ {rows : List (List Nat)}, rowsOk rows = true → ∀ q : Nat,
    rows.flatten.getD q 0 = (rows.getD (q / 64) []).getD (q % 64) 0
  | [], _, q => by simp
  | [row], h, q => by
      have hl : row.length ≤ 64 := Nat.le_of_ble_eq_true h
      by_cases hq : q < 64
      · rw [Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]; simp
      · obtain ⟨k, hk⟩ : ∃ k, q / 64 = k + 1 := ⟨q / 64 - 1, by omega⟩
        rw [hk]
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by omega)]
        simp
  | row :: row' :: rows, h, q => by
      simp only [rowsOk, Bool.and_eq_true] at h
      have hl : row.length = 64 := Nat.eq_of_beq_eq_true h.1
      rw [List.flatten_cons]
      by_cases hq : q < 64
      · rw [Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
        simp
      · obtain ⟨k, rfl⟩ : ∃ k, q = 64 + k := ⟨q - 64, by omega⟩
        have e1 : (64 + k) / 64 = k / 64 + 1 := by omega
        have e2 : (64 + k) % 64 = k % 64 := by omega
        have ih := getD_flatten (rows := row' :: rows) h.2 k
        rw [e1, e2, List.getD_cons_succ, ← ih]
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]

theorem chunk_eq {f : FastFile} (hr : rowsOk f.rows = true) :
    f.chunk = fun q => f.rows.flatten.getD q 0 :=
  funext fun q => (getD_flatten hr q).symm

theorem byte_lt_256 (f : FastFile) (o : Nat) : f.byte o < 256 := by
  unfold byte
  split
  · exact Nat.mod_lt _ (by decide)
  · decide

end FastFile

/-- A view of a contiguous section of a `FastFile` (Doppio `Section`). -/
structure FastSection where
  file : FastFile
  offset : Nat
  addr : Nat
  size : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

def FastSection.byte (s : FastSection) (o : Nat) : Nat := s.file.byte (s.offset + o)
def FastSection.bytes (s : FastSection) (o n : Nat) : List Nat := s.file.bytes (s.offset + o) n

/-- Concatenate `k` consecutive 1024-byte chunks starting at `q` into one `Nat`. -/
def fileChunks (f : FastFile) : Nat → Nat → Nat
  | _, 0 => 0
  | q, k + 1 => Nat.add (f.chunk q) (Nat.shiftLeft (fileChunks f (q + 1) k) 8192)

/-- Extract `n` bytes starting at section offset `o` as one little-endian `Nat`. -/
def FastSection.window (s : FastSection) (o n : Nat) : Nat :=
  let i := s.offset + o
  Nat.mod (Nat.shiftRight (fileChunks s.file (i / 1024) ((i % 1024 + n + 1023) / 1024)) (8 * (i % 1024)))
    (Nat.pow 2 (8 * n))

theorem cross_byte (c0 c1 C k : Nat) (h0 : c0 < 2 ^ (8 * C)) (hk : C ≤ k) :
    (c0 + c1 <<< (8 * C)) / 256 ^ k % 256 = c1 / 256 ^ (k - C) % 256 := by
  have h256 (m : Nat) : (256 : Nat) ^ m = 2 ^ (8 * m) := by rw [Nat.pow_mul]
  have e : 8 * k = 8 * C + 8 * (k - C) := by omega
  rw [h256, h256, Nat.shiftLeft_eq, e, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h0, Nat.zero_add]

theorem low_byte (c1 c2 C r : Nat) (hr : r < C) :
    (c1 + c2 <<< (8 * C)) / 256 ^ r % 256 = c1 / 256 ^ r % 256 := by
  have h256 (m : Nat) : (256 : Nat) ^ m = 2 ^ (8 * m) := by rw [Nat.pow_mul]
  have e : 8 * C = 8 * (C - r) - 8 + 8 + 8 * r := by omega
  have e2 : c2 * 2 ^ (8 * C) = (c2 * 2 ^ (8 * (C - r) - 8) * 2 ^ 8) * 2 ^ (8 * r) := by
    rw [e, Nat.pow_add, Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  rw [h256, Nat.shiftLeft_eq, e2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
  exact Nat.add_mul_mod_self_right _ _ _

theorem fileChunks_byte {f : FastFile} (hw : f.WF) :
    ∀ (k q j : Nat), j < chunkBytes * k → chunkBytes * q + j < f.size →
      fileChunks f q k / 256 ^ j % 256 = f.byte (chunkBytes * q + j)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, q, j, h, hs => by
      have hC : chunkBytes = 1024 := rfl
      have hu : fileChunks f q (k + 1) = f.chunk q + fileChunks f (q + 1) k <<< (8 * chunkBytes) := rfl
      rw [hu]
      by_cases hj : j < chunkBytes
      · rw [low_byte _ _ _ _ hj]
        have e1 : (chunkBytes * q + j) / 1024 = q := by rw [hC] at hj ⊢; omega
        have e2 : (chunkBytes * q + j) % 1024 = j := by rw [hC] at hj ⊢; omega
        unfold FastFile.byte
        rw [ite_eq_left hs, e1, e2]
      · have e : chunkBytes * (q + 1) + (j - chunkBytes) = chunkBytes * q + j := by rw [hC] at hj ⊢; omega
        rw [cross_byte _ _ _ _ (hw q) (by omega),
          fileChunks_byte hw k (q + 1) (j - chunkBytes) (by rw [hC] at h hj ⊢; omega) (by rw [e]; exact hs), e]

theorem FastSection.window_byte {s : FastSection} (hw : s.file.WF) {o n j : Nat} (hj : j < n)
    (hs : s.offset + o + n ≤ s.file.size) :
    s.window o n / 256 ^ j % 256 = s.byte (o + j) := by
  have h256 (m : Nat) : (256 : Nat) ^ m = 2 ^ (8 * m) := by rw [Nat.pow_mul]
  have hd : (256 : Nat) ∣ 256 ^ (n - j) := ⟨256 ^ (n - j - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
  have hu : s.window o n =
      fileChunks s.file ((s.offset + o) / 1024) (((s.offset + o) % 1024 + n + 1023) / 1024) /
        256 ^ ((s.offset + o) % 1024) % 256 ^ n := by
    show (_ >>> (8 * ((s.offset + o) % 1024))) % 2 ^ (8 * n) = _
    rw [Nat.shiftRight_eq_div_pow, h256, h256]
  have e : chunkBytes * ((s.offset + o) / 1024) + ((s.offset + o) % 1024 + j) = s.offset + (o + j) := by
    show 1024 * ((s.offset + o) / 1024) + ((s.offset + o) % 1024 + j) = _
    omega
  rw [hu, show (256 : Nat) ^ n = 256 ^ j * 256 ^ (n - j) by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    fileChunks_byte hw _ _ _ (by show _ < 1024 * _; omega) (by rw [e]; omega), e]
  rfl

/-! ## 2. Exact `ByteArray` ↔ `FastFile` Bridge -/

/-- Pack `n` bytes of `bs` starting at `base` into one little-endian `Nat`. -/
def packChunkAux (bs : ByteArray) (base : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (B2M16.byteOrZero bs (base + k)).toNat * 256 ^ k + packChunkAux bs base k

theorem packChunkAux_lt (bs : ByteArray) (base : Nat) :
    ∀ n : Nat, packChunkAux bs base n < 256 ^ n
  | 0 => Nat.zero_lt_one
  | k + 1 => by
      unfold packChunkAux
      have h1 : (B2M16.byteOrZero bs (base + k)).toNat < 256 := UInt8.toNat_lt _
      have h2 := packChunkAux_lt bs base k
      have hmul : (B2M16.byteOrZero bs (base + k)).toNat * 256 ^ k + 256 ^ k ≤ 256 * 256 ^ k := by
        have : (B2M16.byteOrZero bs (base + k)).toNat + 1 ≤ 256 := by omega
        calc (B2M16.byteOrZero bs (base + k)).toNat * 256 ^ k + 256 ^ k
            = ((B2M16.byteOrZero bs (base + k)).toNat + 1) * 256 ^ k := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ 256 * 256 ^ k := Nat.mul_le_mul_right _ this
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256]
      omega

theorem packChunkAux_byte (bs : ByteArray) (base : Nat) :
    ∀ (n j : Nat), j < n →
      packChunkAux bs base n / 256 ^ j % 256 = (B2M16.byteOrZero bs (base + j)).toNat
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj => by
      unfold packChunkAux
      by_cases hjk : j = k
      · subst hjk
        have hrem := packChunkAux_lt bs base j
        have hpos : 0 < 256 ^ j := Nat.pow_pos (by decide)
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hrem, Nat.zero_add,
            Nat.mod_eq_of_lt (UInt8.toNat_lt _)]
      · have hlt : j < k := by omega
        have heq : 256 ^ k = (256 ^ (k - j - 1) * 256) * 256 ^ j := by
          rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
        have hpos : 0 < 256 ^ j := Nat.pow_pos (by decide)
        rw [heq, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
            ← Nat.mul_assoc ((B2M16.byteOrZero bs (base + k)).toNat) (256 ^ (k - j - 1)) 256,
            Nat.add_mul_mod_self_right]
        exact packChunkAux_byte bs base k j hlt

/-- Convert any `ByteArray` into a 1024B-`Nat`-chunked `FastFile` (64 chunks per row). -/
def FastFile.ofByteArray (bs : ByteArray) : FastFile :=
  let numChunks := (bs.size + 1023) / 1024
  let chunks := (List.range numChunks).map fun q => packChunkAux bs (1024 * q) 1024
  let numRows := (numChunks + 63) / 64
  let rows := (List.range numRows).map fun r => (chunks.drop (64 * r)).take 64
  ⟨bs.size, rows⟩

/-- Convert a `FastFile` back into a `ByteArray`. -/
def FastFile.toByteArray (f : FastFile) : ByteArray :=
  ⟨Array.ofFn fun i : Fin f.size => UInt8.ofNat (f.byte i.val)⟩

@[simp] theorem FastFile.toByteArray_size (f : FastFile) : f.toByteArray.size = f.size := by
  simp [FastFile.toByteArray, ByteArray.size]

theorem FastFile.ofByteArray_chunk (bs : ByteArray) (q : Nat) :
    (FastFile.ofByteArray bs).chunk q =
      if q < (bs.size + 1023) / 1024 then packChunkAux bs (1024 * q) 1024 else 0 := by
  unfold FastFile.ofByteArray FastFile.chunk
  dsimp only
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hq : q < (bs.size + 1023) / 1024
  · have hr : q / 64 < ((bs.size + 1023) / 1024 + 63) / 64 := by omega
    rw [List.getElem?_range hr, Option.map_some, Option.getD_some,
        List.getElem?_take_of_lt (Nat.mod_lt q (by decide)), List.getElem?_drop,
        show 64 * (q / 64) + q % 64 = q by omega, List.getElem?_map, List.getElem?_range hq,
        Option.map_some, Option.getD_some, ite_eq_left hq]
  · rw [ite_eq_right hq]
    by_cases hr : q / 64 < ((bs.size + 1023) / 1024 + 63) / 64
    · rw [List.getElem?_range hr, Option.map_some, Option.getD_some,
          List.getElem?_take_of_lt (Nat.mod_lt q (by decide)), List.getElem?_drop,
          show 64 * (q / 64) + q % 64 = q by omega, List.getElem?_map,
          List.getElem?_eq_none (by rw [List.length_range]; omega)]
      rfl
    · have hnone : (List.range (((bs.size + 1023) / 1024 + 63) / 64))[q / 64]? = none :=
        List.getElem?_eq_none (by rw [List.length_range]; omega)
      rw [hnone]
      rfl

private theorem pow256_eq_pow2 (n : Nat) : (256 : Nat) ^ n = 2 ^ (8 * n) := by
  have h : (256 : Nat) = 2 ^ 8 := by decide
  rw [h, ← Nat.pow_mul]

theorem FastFile.ofByteArray_wf (bs : ByteArray) : (FastFile.ofByteArray bs).WF := by
  intro q
  rw [FastFile.ofByteArray_chunk]
  split
  · have h := packChunkAux_lt bs (1024 * q) chunkBytes
    rwa [pow256_eq_pow2 chunkBytes] at h
  · exact Nat.two_pow_pos _

theorem FastFile.ofByteArray_byte (bs : ByteArray) (o : Nat) :
    (FastFile.ofByteArray bs).byte o = (B2M16.byteOrZero bs o).toNat := by
  unfold FastFile.byte B2M16.byteOrZero
  change (if o < bs.size then (FastFile.ofByteArray bs).chunk (o / 1024) / 256 ^ (o % 1024) % 256 else 0) = _
  by_cases ho : o < bs.size
  · rw [ite_eq_left ho, dite_eq_left ho, FastFile.ofByteArray_chunk, ite_eq_left (by omega),
        packChunkAux_byte bs (1024 * (o / 1024)) 1024 (o % 1024) (Nat.mod_lt _ (by decide)),
        show 1024 * (o / 1024) + o % 1024 = o by omega]
    simp [B2M16.byteOrZero, ho]
  · rw [ite_eq_right ho, dite_eq_right ho]; rfl

theorem FastFile.toByteArray_byteOrZero (f : FastFile) (o : Nat) :
    (B2M16.byteOrZero f.toByteArray o).toNat = f.byte o := by
  unfold B2M16.byteOrZero
  by_cases ho : o < f.size
  · have hsz : o < f.toByteArray.size := by rw [FastFile.toByteArray_size]; exact ho
    rw [dite_eq_left hsz]
    have hget : f.toByteArray[o]'hsz = UInt8.ofNat (f.byte o) := by
      have hfn : (Array.ofFn fun i : Fin f.size => UInt8.ofNat (f.byte i.val))[o]'(by simp [ho]) =
          UInt8.ofNat (f.byte o) := Array.getElem_ofFn ..
      exact hfn
    rw [hget, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (f.byte_lt_256 o)]
  · have hsz : ¬ (o < f.toByteArray.size) := by rw [FastFile.toByteArray_size]; exact ho
    rw [dite_eq_right hsz]
    unfold FastFile.byte
    rw [ite_eq_right ho]; rfl

theorem FastFile.toByteArray_ofByteArray (bs : ByteArray) :
    (FastFile.ofByteArray bs).toByteArray = bs := by
  have hsz_eq : (FastFile.ofByteArray bs).toByteArray.size = bs.size := by
    rw [FastFile.toByteArray_size]; rfl
  apply ByteArray.ext
  apply Array.ext
  · exact hsz_eq
  · intro i h1 h2
    have hlt : i < bs.size := h2
    have hsz1 : i < (FastFile.ofByteArray bs).toByteArray.size := h1
    have hbyte := FastFile.ofByteArray_byte bs i
    have hto := FastFile.toByteArray_byteOrZero (FastFile.ofByteArray bs) i
    unfold B2M16.byteOrZero at hbyte hto
    rw [dite_eq_left hsz1] at hto
    rw [dite_eq_left hlt] at hbyte
    exact UInt8.toNat_inj.mp (hto.trans hbyte)

/-! ## 3. Kernel-Fast `seq`-Forced SHA-256 (Doppio `Sha256`, FIPS 180-4) -/

namespace Sha256

/-- Forces evaluation of `n` before continuing with `k n`, preventing expression tree blowup
in Lean's kernel during multi-chunk hashing. -/
def seq (n : Nat) (k : Nat → Nat) : Nat :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem seq_eq (n : Nat) (k : Nat → Nat) : seq n k = k n := by
  cases n <;> rfl

def low (x : Nat) : Nat := Nat.mod x 4294967296
def twice (x : Nat) : Nat := Nat.add x (Nat.shiftLeft x 32)
def ch (x y z : Nat) : Nat := Nat.xor (Nat.land x y) (Nat.land (Nat.xor x 4294967295) z)
def maj (x y z : Nat) : Nat := Nat.xor (Nat.xor (Nat.land x y) (Nat.land x z)) (Nat.land y z)

def bigSigma0 (x : Nat) : Nat :=
  low (Nat.xor (Nat.xor (Nat.shiftRight (twice x) 2) (Nat.shiftRight (twice x) 13)) (Nat.shiftRight (twice x) 22))

def bigSigma1 (x : Nat) : Nat :=
  low (Nat.xor (Nat.xor (Nat.shiftRight (twice x) 6) (Nat.shiftRight (twice x) 11)) (Nat.shiftRight (twice x) 25))

def smallSigma0 (x : Nat) : Nat :=
  Nat.xor (low (Nat.xor (Nat.shiftRight (twice x) 7) (Nat.shiftRight (twice x) 18))) (Nat.shiftRight x 3)

def smallSigma1 (x : Nat) : Nat :=
  Nat.xor (low (Nat.xor (Nat.shiftRight (twice x) 17) (Nat.shiftRight (twice x) 19))) (Nat.shiftRight x 10)

def K48 : List Nat := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070]

def K16 : List Nat := [
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def iv : Nat := 0x6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19

def pack (a b c d e f g h : Nat) : Nat :=
  Nat.add (Nat.shiftLeft a 224) (Nat.add (Nat.shiftLeft b 192) (Nat.add (Nat.shiftLeft c 160)
    (Nat.add (Nat.shiftLeft d 128) (Nat.add (Nat.shiftLeft e 96) (Nat.add (Nat.shiftLeft f 64)
      (Nat.add (Nat.shiftLeft g 32) h))))))

def word (s i : Nat) : Nat := low (Nat.shiftRight s (Nat.mul 32 (Nat.sub 7 i)))

def newA (a b c e f g h k w : Nat) : Nat :=
  low (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add h (bigSigma1 e)) (ch e f g)) k) w)
    (Nat.add (bigSigma0 a) (maj a b c)))

def newE (d e f g h k w : Nat) : Nat :=
  low (Nat.add d (Nat.add (Nat.add (Nat.add (Nat.add h (bigSigma1 e)) (ch e f g)) k) w))

def rounds16 : List Nat → (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h : Nat) → Nat
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a, b, c, d, e, f, g, h => pack a b c d e f g h
  | k :: ks, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, a, b, c, d, e, f, g, h =>
    rounds16 ks w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 0
      (newA a b c e f g h k w0) a b c (newE d e f g h k w0) e f g

def rounds48 : List Nat → (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h : Nat) → Nat
  | [], w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, a, b, c, d, e, f, g, h =>
    rounds16 K16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h
  | k :: ks, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, a, b, c, d, e, f, g, h =>
    rounds48 ks w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
      (low (Nat.add (Nat.add (Nat.add (smallSigma1 w14) w9) (smallSigma0 w1)) w0))
      (newA a b c e f g h k w0) a b c (newE d e f g h k w0) e f g

def swap32 (x : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.shiftLeft (Nat.mod x 256) 24) (Nat.shiftLeft (Nat.mod (Nat.shiftRight x 8) 256) 16))
    (Nat.shiftLeft (Nat.mod (Nat.shiftRight x 16) 256) 8)) (Nat.shiftRight x 24)

def mword (blk t : Nat) : Nat := swap32 (low (Nat.shiftRight blk (Nat.mul 32 t)))

def hashBlock (blk s : Nat) : Nat :=
  let v := rounds48 K48
    (mword blk 0) (mword blk 1) (mword blk 2) (mword blk 3) (mword blk 4) (mword blk 5) (mword blk 6) (mword blk 7)
    (mword blk 8) (mword blk 9) (mword blk 10) (mword blk 11) (mword blk 12) (mword blk 13) (mword blk 14)
    (mword blk 15)
    (word s 0) (word s 1) (word s 2) (word s 3) (word s 4) (word s 5) (word s 6) (word s 7)
  pack (low (Nat.add (word s 0) (word v 0))) (low (Nat.add (word s 1) (word v 1)))
    (low (Nat.add (word s 2) (word v 2))) (low (Nat.add (word s 3) (word v 3)))
    (low (Nat.add (word s 4) (word v 4))) (low (Nat.add (word s 5) (word v 5)))
    (low (Nat.add (word s 6) (word v 6))) (low (Nat.add (word s 7) (word v 7)))

def hashBlocks : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | n + 1, c, s => seq (hashBlock (Nat.mod c (Nat.pow 2 512)) s) (hashBlocks n (Nat.shiftRight c 512))

def hashChunks (chunk : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | n + 1, q, s => seq (hashBlocks 16 (chunk q) s) (hashChunks chunk n (q + 1))

def padBlocks (r : Nat) : Nat := (r + 9 + 63) / 64

def padded (last r size : Nat) : Nat :=
  let bits := 8 * size % 2 ^ 64
  last + 0x80 * 256 ^ r +
    (swap32 (bits / 2 ^ 32) + swap32 (bits % 2 ^ 32) * 2 ^ 32) * 256 ^ (64 * padBlocks r - 8)

def finish (chunk : Nat → Nat) (size s : Nat) : Nat :=
  hashBlocks (padBlocks (size % 1024)) (padded (chunk (size / 1024) % 256 ^ (size % 1024)) (size % 1024) size) s

def sha256 (chunk : Nat → Nat) (size : Nat) : Nat :=
  finish chunk size (hashChunks chunk (size / 1024) 0 iv)

theorem hashChunks_add (chunk : Nat → Nat) (m n q s : Nat) :
    hashChunks chunk (m + n) q s = hashChunks chunk n (q + m) (hashChunks chunk m q s) := by
  induction m generalizing q s with
  | zero => simp [hashChunks]
  | succ m ih =>
      rw [show m + 1 + n = (m + n) + 1 by omega]
      simp only [hashChunks, seq_eq]
      rw [ih, show q + 1 + m = q + (m + 1) by omega]

theorem hashChunks_append {chunk : Nat → Nat} {m n q q' mn s t u : Nat}
    (hq : q + m = q') (hmn : m + n = mn)
    (h₁ : hashChunks chunk m q s = t) (h₂ : hashChunks chunk n q' t = u) :
    hashChunks chunk mn q s = u := by
  subst hq hmn; rw [hashChunks_add, h₁, h₂]

theorem sha256_of_chunks {chunk : Nat → Nat} {size n s : Nat} (hn : size / 1024 = n)
    (h : hashChunks chunk n 0 iv = s) : sha256 chunk size = finish chunk size s := by
  unfold sha256; rw [hn, h]

/-- FIPS 180-4 SHA-256 KATs checked directly in the Lean kernel. -/
theorem kat_empty :
    sha256 (fun _ => 0) 0 = 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 := by
  decide +kernel

theorem kat_abc :
    sha256 (fun _ => 0x61 + 256 * (0x62 + 256 * 0x63)) 3 =
      0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad := by
  decide +kernel

theorem kat_a1024 :
    sha256 (fun _ => 0x61 * ((256 ^ 1024 - 1) / 255)) 1024 =
      0x2edc986847e209b4016e141a6dc8716d3207350f416969382d431539bf292e4a := by
  decide +kernel

end Sha256

/-- SHA-256 digest of a `FastFile` (256-bit `Nat`, big-endian hexadecimal printing order). -/
def FastFile.sha256 (f : FastFile) : Nat := Sha256.sha256 f.chunk f.size

theorem FastFile.sha256_of_parts {f : FastFile} {n t digest : Nat}
    (hc : Sha256.hashChunks f.chunk n 0 Sha256.iv = t)
    (h : (Nat.beq (Nat.div f.size 1024) n && Nat.beq (Sha256.finish f.chunk f.size t) digest) = true) :
    f.sha256 = digest := by
  rw [Bool.and_eq_true] at h
  rw [FastFile.sha256, Sha256.sha256_of_chunks (Nat.eq_of_beq_eq_true h.1) hc]
  exact Nat.eq_of_beq_eq_true h.2

/-! ## 4. Kernel-Fast 1024B-`Nat` `B2M16` Commitment & Proved Bridge to `IxCC.Crypto.B2M16` -/

namespace FastFile

/-- Read an 8-byte-aligned 64-bit little-endian word from a `FastFile` inside window
`[leafStart, leafStart + len)` directly from ONE 1024B `Nat` chunk (zero `ByteArray.extract`). -/
def word64InWindow (f : FastFile) (leafStart len relOff : Nat) : UInt64 :=
  if relOff < len then
    let o := leafStart + relOff
    let c := f.chunk (o / 1024)
    let shifted := c >>> (8 * (o % 1024))
    if relOff + 8 ≤ len then
      UInt64.ofNat (shifted % 2 ^ 64)
    else
      UInt64.ofNat (shifted % 256 ^ (len - relOff))
  else
    0

/-- Read one 128-byte BLAKE2b `Block` directly from a 1024B `Nat` chunk of `f`! -/
def b2m16Block (f : FastFile) (leafStart len blockIdx : Nat) : B2M16.Block :=
  let b := 128 * blockIdx
  ⟨f.word64InWindow leafStart len b,
   f.word64InWindow leafStart len (b + 8),
   f.word64InWindow leafStart len (b + 16),
   f.word64InWindow leafStart len (b + 24),
   f.word64InWindow leafStart len (b + 32),
   f.word64InWindow leafStart len (b + 40),
   f.word64InWindow leafStart len (b + 48),
   f.word64InWindow leafStart len (b + 56),
   f.word64InWindow leafStart len (b + 64),
   f.word64InWindow leafStart len (b + 72),
   f.word64InWindow leafStart len (b + 80),
   f.word64InWindow leafStart len (b + 88),
   f.word64InWindow leafStart len (b + 96),
   f.word64InWindow leafStart len (b + 104),
   f.word64InWindow leafStart len (b + 112),
   f.word64InWindow leafStart len (b + 120)⟩

/-- Hash one 16 KiB `B2M16` leaf directly from `FastFile` 1024B `Nat` chunks. -/
def b2m16HashLeaf (f : FastFile) (startChunk : Nat) (isRoot : Bool) : B2M16.Digest64 :=
  let leafStart := 16384 * startChunk
  let len := B2M16.chunkLen f.size startChunk
  let h0 := B2M16.initState512 (B2M16.leafSalt startChunk.toUInt64 len.toUInt32 isRoot) B2M16.ixB2mLeafPersonal
  B2M16.hashBlocksFrom h0 0 0 len (fun i => f.b2m16Block leafStart len i)

/-- Compute the `B2M16` subtree digest directly over `FastFile` chunks. -/
def b2m16Subtree (f : FastFile) (startChunk count : Nat) (isRoot : Bool) : Nat → B2M16.Digest64
  | 0 => B2M16.Digest64.zero
  | fuel + 1 =>
      if count ≤ 1 then
        f.b2m16HashLeaf startChunk isRoot
      else
        let split := B2M16.leftSplit count
        let leftCv := f.b2m16Subtree startChunk split false fuel
        let rightCv := f.b2m16Subtree (startChunk + split) (count - split) false fuel
        B2M16.hashNode leftCv rightCv isRoot

/-- Kernel-fast `B2M16` 64-byte root digest computed directly on a 1024B-`Nat` `FastFile`. -/
def b2m16Root (f : FastFile) : B2M16.Digest64 :=
  let n := B2M16.chunkCount f.size
  f.b2m16Subtree 0 n true (n + 1)

/-- Kernel-fast `AddressV1` computed directly on a 1024B-`Nat` `FastFile`. -/
def b2m16Address (f : FastFile) : B2M16.AddressV1 :=
  ⟨f.b2m16Root.toBytes⟩

/-! ### Proved Equivalence: `FastFile.b2m16Root = IxCC.Crypto.B2M16.root f.toByteArray` -/

private theorem byteOrZero_extract (bs : ByteArray) (s e k : Nat) (he : e ≤ bs.size) :
    B2M16.byteOrZero (bs.extract s e) k =
      if k < e - s then B2M16.byteOrZero bs (s + k) else 0 := by
  unfold B2M16.byteOrZero
  have hsz : (bs.extract s e).size = e - s := by
    simp [ByteArray.size_extract, Nat.min_eq_left he]
  by_cases hk : k < e - s
  · rw [ite_eq_left hk, dite_eq_left (by omega), dite_eq_left (by omega)]
    exact ByteArray.getElem_extract (by omega)
  · rw [ite_eq_right hk, dite_eq_right (by omega)]

private theorem u64_eq_of_bytes (x y : UInt64)
    (h : ∀ j < 8, (x >>> UInt64.ofNat (8 * j)).toUInt8 = (y >>> UInt64.ofNat (8 * j)).toUInt8) :
    x = y := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hj : b / 8 < 8 := by omega
  have hbit : b % 8 < 8 := Nat.mod_lt _ (by decide)
  have hbEq := congrArg (fun u : UInt8 => u.toBitVec.getLsbD (b % 8)) (h (b / 8) hj)
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.ushiftRight_eq', BitVec.toNat_umod,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight] at hbEq
  have hlt64 : 8 * (b / 8) % 64 = 8 * (b / 8) := Nat.mod_eq_of_lt (by omega)
  simpa [hlt64, hbit, show 8 * (b / 8) + b % 8 = b by omega] using hbEq

private theorem word64_byte_eq (bs : ByteArray) (off j : Nat) (hj : j < 8) :
    (B2M16.word64 bs off >>> UInt64.ofNat (8 * j)).toUInt8 = B2M16.byteOrZero bs (off + j) := by
  unfold B2M16.word64
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, UInt64.toBitVec_ofNat,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_umod, BitVec.toNat_ofNat,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (discharger := omega) [decide_eq_true, decide_eq_false]

private theorem u64_ofNat_mod_byte (x m j : Nat) (hm : m ≤ 8) (hj : j < 8) :
    ((UInt64.ofNat (x % 256 ^ m)) >>> UInt64.ofNat (8 * j)).toUInt8 =
      if j < m then UInt8.ofNat (x / 256 ^ j % 256) else 0 := by
  have hlt : x % 256 ^ m < 2 ^ 64 := by
    have h1 : x % 256 ^ m < 256 ^ m := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have h2 : 256 ^ m ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hm
    have h3 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
    omega
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hlt, show (8 * j) % 2 ^ 64 % 64 = 8 * j by omega,
      Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (8 * j) = 256 ^ j by rw [Nat.pow_mul]]
  by_cases hjm : j < m
  · rw [ite_eq_left hjm, UInt8.toNat_ofNat']
    have hd : (256 : Nat) ∣ 256 ^ (m - j) := ⟨256 ^ (m - j - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
    have hpow : (256 : Nat) ^ m = 256 ^ j * 256 ^ (m - j) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.mod_mod]
  · rw [ite_eq_right hjm]
    have hpow : 256 ^ m ≤ 256 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt2 : x % 256 ^ m < 256 ^ j := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) hpow
    rw [Nat.div_eq_of_lt hlt2]; rfl

theorem word64InWindow_eq_word64 (f : FastFile) {leafStart len relOff : Nat}
    (halign : (leafStart + relOff) % 8 = 0)
    (hin : leafStart + len ≤ f.size) :
    f.word64InWindow leafStart len relOff =
      B2M16.word64 (f.toByteArray.extract leafStart (leafStart + len)) relOff := by
  apply u64_eq_of_bytes
  intro j hj
  rw [word64_byte_eq _ relOff j hj,
      byteOrZero_extract f.toByteArray leafStart (leafStart + len) (relOff + j) (by simpa using hin),
      Nat.add_sub_cancel_left]
  unfold word64InWindow
  by_cases hrel : relOff < len
  · rw [ite_eq_left hrel]
    have hr8 : (leafStart + relOff) % 1024 + 8 ≤ 1024 := by omega
    have hdiv : (leafStart + relOff + j) / 1024 = (leafStart + relOff) / 1024 := by omega
    have hmod : (leafStart + relOff + j) % 1024 = (leafStart + relOff) % 1024 + j := by omega
    have hsh : (f.chunk ((leafStart + relOff) / 1024) >>> (8 * ((leafStart + relOff) % 1024))) / 256 ^ j % 256 =
        f.chunk ((leafStart + relOff + j) / 1024) / 256 ^ ((leafStart + relOff + j) % 1024) % 256 := by
      rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (8 * ((leafStart + relOff) % 1024)) =
            256 ^ ((leafStart + relOff) % 1024) by rw [Nat.pow_mul],
          Nat.div_div_eq_div_mul, ← Nat.pow_add, hdiv, hmod]
    by_cases h8 : relOff + 8 ≤ len
    · rw [ite_eq_left h8, ite_eq_left (by omega)]
      have hpow64 : (2 : Nat) ^ 64 = 256 ^ 8 := by decide
      rw [hpow64, u64_ofNat_mod_byte _ 8 j (Nat.le_refl 8) hj, ite_eq_left hj, hsh]
      apply UInt8.toNat_inj.mp
      rw [FastFile.toByteArray_byteOrZero, UInt8.toNat_ofNat',
          Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
      unfold FastFile.byte
      rw [ite_eq_left (by omega), Nat.add_assoc]
    · rw [ite_eq_right h8]
      rw [u64_ofNat_mod_byte _ (len - relOff) j (by omega) hj]
      by_cases hjm : j < len - relOff
      · rw [ite_eq_left hjm, ite_eq_left (by omega), hsh]
        apply UInt8.toNat_inj.mp
        rw [FastFile.toByteArray_byteOrZero, UInt8.toNat_ofNat',
            Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
        unfold FastFile.byte
        rw [ite_eq_left (by omega), Nat.add_assoc]
      · rw [ite_eq_right hjm, ite_eq_right (by omega)]
  · rw [ite_eq_right hrel, ite_eq_right (by omega)]
    have h0 : ((0 : UInt64) >>> UInt64.ofNat (8 * j)).toUInt8 = 0 := by
      apply UInt8.toNat_inj.mp
      rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
      simp [Nat.zero_shiftRight]
    exact h0

private theorem shiftLeft14_eq {k : Nat} (hk : k < 2 ^ 50) :
    (k.toUInt64 <<< 14).toNat = 16384 * k := by
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat',
      show (14 : UInt64).toNat % 64 = 14 from rfl,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : k * 2 ^ 14 < 2 ^ 64)]
  omega

private theorem shiftLeft7_eq {k : Nat} (hk : k < 2 ^ 50) :
    (k.toUInt64 <<< 7).toNat = 128 * k := by
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat',
      show (7 : UInt64).toNat % 64 = 7 from rfl,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : k * 2 ^ 7 < 2 ^ 64)]
  omega

private theorem chainBlocks_congr (h : B2M16.Digest64) (f1 f2 : Nat → B2M16.Block)
    (tLo tHi : UInt64) (startIdx n : Nat)
    (heq : ∀ i, startIdx ≤ i → i < startIdx + n → f1 i = f2 i) :
    B2M16.chainBlocks h f1 tLo tHi startIdx n = B2M16.chainBlocks h f2 tLo tHi startIdx n := by
  induction n generalizing h tLo tHi startIdx with
  | zero => rfl
  | succ k ih =>
      simp only [B2M16.chainBlocks, heq startIdx (Nat.le_refl _) (by omega)]
      exact ih _ _ _ (startIdx + 1) (fun i h1 h2 => heq i (by omega) (by omega))

private theorem hashBlocksFrom_congr (h : B2M16.Digest64) (tLo tHi : UInt64) (totalLen : Nat)
    (f1 f2 : Nat → B2M16.Block)
    (heq : ∀ i, totalLen ≠ 0 → i ≤ ((totalLen - 1).toUInt64 >>> 7).toNat → f1 i = f2 i) :
    B2M16.hashBlocksFrom h tLo tHi totalLen f1 = B2M16.hashBlocksFrom h tLo tHi totalLen f2 := by
  unfold B2M16.hashBlocksFrom
  by_cases h0 : totalLen = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    dsimp only
    rw [chainBlocks_congr h f1 f2 tLo tHi 0 (((totalLen - 1).toUInt64 >>> 7).toNat)
          (fun i _ hi => heq i h0 (by omega)),
        heq _ h0 (Nat.le_refl _)]

private theorem b2m16HashLeaf_def (f : FastFile) (startChunk : Nat) (isRoot : Bool) :
    f.b2m16HashLeaf startChunk isRoot =
      B2M16.hashBlocksFrom
        (B2M16.initState512 (B2M16.leafSalt startChunk.toUInt64 (B2M16.chunkLen f.size startChunk).toUInt32 isRoot)
          B2M16.ixB2mLeafPersonal)
        0 0 (B2M16.chunkLen f.size startChunk)
        (fun i => f.b2m16Block (16384 * startChunk) (B2M16.chunkLen f.size startChunk) i) := rfl

private theorem hashLeaf_def (chunk : ByteArray) (idx : UInt64) (isRoot : Bool) :
    B2M16.hashLeaf chunk idx isRoot =
      B2M16.hashBlocksFrom
        (B2M16.initState512 (B2M16.leafSalt idx chunk.size.toUInt32 isRoot) B2M16.ixB2mLeafPersonal)
        0 0 chunk.size (fun i => B2M16.bytesBlock chunk (i.toUInt64 <<< 7).toNat) := rfl

private theorem block_eq_of_fields
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
     b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt64}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3)
    (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7)
    (h8 : a8 = b8) (h9 : a9 = b9) (h10 : a10 = b10) (h11 : a11 = b11)
    (h12 : a12 = b12) (h13 : a13 = b13) (h14 : a14 = b14) (h15 : a15 = b15) :
    B2M16.Block.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =
    B2M16.Block.mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15; rfl

private theorem b2m16HashLeaf_eq_hashLeaf (f : FastFile) {startChunk : Nat} (isRoot : Bool)
    (hsz : f.size < 2 ^ 50) (hchunk : startChunk < B2M16.chunkCount f.size) :
    let start := (startChunk.toUInt64 <<< 14).toNat
    let len := B2M16.chunkLen f.size startChunk
    f.b2m16HashLeaf startChunk isRoot =
      B2M16.hashLeaf (f.toByteArray.extract start (start + len)) startChunk.toUInt64 isRoot := by
  have hchunkCountVal : B2M16.chunkCount f.size =
      if f.size = 0 then 1 else (f.size + 16383) / 16384 := by
    unfold B2M16.chunkCount
    split
    · rfl
    · rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
          show (14 : UInt64).toNat % 64 = 14 from rfl,
          Nat.mod_eq_of_lt (by omega : f.size + 16383 < 2 ^ 64),
          Nat.shiftRight_eq_div_pow]
  have hchunkLt : startChunk < 2 ^ 50 := by
    rw [hchunkCountVal] at hchunk
    split at hchunk <;> omega
  have hstart : (startChunk.toUInt64 <<< 14).toNat = 16384 * startChunk := shiftLeft14_eq hchunkLt
  have hlen_le : 16384 * startChunk + B2M16.chunkLen f.size startChunk ≤ f.size := by
    rw [hchunkCountVal] at hchunk
    unfold B2M16.chunkLen B2M16.chunkSize
    split
    · rename_i hz
      rw [ite_eq_left hz] at hchunk
      omega
    · rename_i hnz
      rw [ite_eq_right hnz] at hchunk
      dsimp only
      rw [hstart]
      split
      · omega
      · split
        · omega
        · omega
  have hlen_bound : B2M16.chunkLen f.size startChunk ≤ 16384 := by
    unfold B2M16.chunkLen B2M16.chunkSize
    split
    · omega
    · dsimp only
      split
      · omega
      · split
        · omega
        · omega
  have hexSz : (f.toByteArray.extract (16384 * startChunk)
      (16384 * startChunk + B2M16.chunkLen f.size startChunk)).size = B2M16.chunkLen f.size startChunk := by
    simp [ByteArray.size_extract, FastFile.toByteArray_size, Nat.min_eq_left hlen_le]
  dsimp only
  rw [hstart, b2m16HashLeaf_def, hashLeaf_def, hexSz]
  refine hashBlocksFrom_congr _ 0 0 (B2M16.chunkLen f.size startChunk) _ _ (fun i _ hi => ?_)
  have hnf : (((B2M16.chunkLen f.size startChunk - 1).toUInt64 >>> 7).toNat) < 128 := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
        show (7 : UInt64).toNat % 64 = 7 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    omega
  rw [shiftLeft7_eq (by omega)]
  unfold b2m16Block B2M16.bytesBlock
  dsimp only
  exact block_eq_of_fields
    (word64InWindow_eq_word64 f (by omega) hlen_le)
    (word64InWindow_eq_word64 f (by omega) hlen_le)
    (word64InWindow_eq_word64 f (by omega) hlen_le)
    (word64InWindow_eq_word64 f (by omega) hlen_le)
    (word64InWindow_eq_word64 f (by omega) hlen_le)
    (word64InWindow_eq_word64 f (by omega) hlen_le)
    (word64InWindow_eq_word64 f (by omega) hlen_le)
    (word64InWindow_eq_word64 f (by omega) hlen_le)
    (word64InWindow_eq_word64 f (by omega) hlen_le)
    (word64InWindow_eq_word64 f (by omega) hlen_le)
    (word64InWindow_eq_word64 f (by omega) hlen_le)
    (word64InWindow_eq_word64 f (by omega) hlen_le)
    (word64InWindow_eq_word64 f (by omega) hlen_le)
    (word64InWindow_eq_word64 f (by omega) hlen_le)
    (word64InWindow_eq_word64 f (by omega) hlen_le)
    (word64InWindow_eq_word64 f (by omega) hlen_le)

private theorem b2m16Subtree_eq_hashSubtree (f : FastFile) (hsz : f.size < 2 ^ 50) :
    ∀ (fuel startChunk count : Nat) (isRoot : Bool),
      0 < count → startChunk + count ≤ B2M16.chunkCount f.size →
      f.b2m16Subtree startChunk count isRoot fuel =
        B2M16.hashSubtree f.toByteArray startChunk count isRoot fuel
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, startChunk, count, isRoot, hpos, hbound => by
      unfold b2m16Subtree B2M16.hashSubtree
      rw [FastFile.toByteArray_size]
      by_cases hc : count ≤ 1
      · rw [ite_eq_left hc, ite_eq_left hc]
        exact b2m16HashLeaf_eq_hashLeaf f isRoot hsz (by omega)
      · rw [ite_eq_right hc, ite_eq_right hc]
        have hsplit_pos : 0 < B2M16.leftSplit count ∧ B2M16.leftSplit count < count := by
          unfold B2M16.leftSplit
          rw [ite_eq_right hc]
          have haux : ∀ (n p k : Nat), 0 < p → p < n →
              0 < B2M16.largestPow2LtAux k p n ∧ B2M16.largestPow2LtAux k p n < n := by
            intro n p k
            induction k generalizing p with
            | zero => intro h1 h2; exact ⟨h1, h2⟩
            | succ k ih =>
                intro h1 h2
                unfold B2M16.largestPow2LtAux
                split
                · rename_i hlt; exact ih (p + p) (by omega) hlt
                · exact ⟨h1, h2⟩
          exact haux count 1 64 (by decide) (by omega)
        dsimp only
        rw [b2m16Subtree_eq_hashSubtree f hsz fuel startChunk (B2M16.leftSplit count) false
              hsplit_pos.1 (by omega),
            b2m16Subtree_eq_hashSubtree f hsz fuel (startChunk + B2M16.leftSplit count)
              (count - B2M16.leftSplit count) false (by omega) (by omega)]

/-- **Main Bridge Theorem (`FastFile.b2m16Root_eq_root`):**
The 1024B-`Nat`-chunked kernel-fast `FastFile.b2m16Root` is proved **bit-for-bit identical**
to `IxCC.Crypto.B2M16.root f.toByteArray` for every file `< 2 ^ 50` bytes (~1 PB)! -/
theorem b2m16Root_eq_root (f : FastFile) (hsz : f.size < 2 ^ 50) :
    f.b2m16Root = B2M16.root f.toByteArray := by
  unfold b2m16Root B2M16.root
  rw [FastFile.toByteArray_size]
  have hpos : 0 < B2M16.chunkCount f.size := by
    unfold B2M16.chunkCount
    split
    · decide
    · rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
          show (14 : UInt64).toNat % 64 = 14 from rfl,
          Nat.mod_eq_of_lt (by omega : f.size + 16383 < 2 ^ 64),
          Nat.shiftRight_eq_div_pow]
      omega
  exact b2m16Subtree_eq_hashSubtree f hsz (B2M16.chunkCount f.size + 1) 0 (B2M16.chunkCount f.size)
    true hpos (by omega)

/-- Exact `AddressV1` bridge: `FastFile.b2m16Address` equals `B2M16.AddressV1.b2m16Pure`. -/
theorem b2m16Address_eq_b2m16Pure (f : FastFile) (hsz : f.size < 2 ^ 50) :
    f.b2m16Address = B2M16.AddressV1.b2m16Pure f.toByteArray := by
  unfold b2m16Address B2M16.AddressV1.b2m16Pure
  rw [b2m16Root_eq_root f hsz]

/-- Round-trip bridge for any `ByteArray` `< 2 ^ 50` bytes. -/
theorem ofByteArray_b2m16Root (bs : ByteArray) (hsz : bs.size < 2 ^ 50) :
    (FastFile.ofByteArray bs).b2m16Root = B2M16.root bs := by
  have h := b2m16Root_eq_root (FastFile.ofByteArray bs) (by simpa [FastFile.ofByteArray] using hsz)
  rwa [FastFile.toByteArray_ofByteArray] at h

/-- Round-trip `AddressV1` bridge for any `ByteArray` `< 2 ^ 50` bytes. -/
theorem ofByteArray_b2m16Address (bs : ByteArray) (hsz : bs.size < 2 ^ 50) :
    (FastFile.ofByteArray bs).b2m16Address = B2M16.AddressV1.b2m16Pure bs := by
  unfold b2m16Address B2M16.AddressV1.b2m16Pure
  rw [ofByteArray_b2m16Root bs hsz]

end FastFile

end IxCC.X86.Proof.FastFileHash
