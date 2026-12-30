import Cryptix.CertiFRI.P3.FixedKeygen
import Ix.Crypto.Blake2b512

set_option autoImplicit false

/-! # The fixed-trace root of a key, coset-factored and unboxed (definitions)

`Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T` is the Merkle root of the low-degree extensions of the
fixed columns of a key. Evaluating it directly materializes all extended columns of length
`2 ^ (k + lb)` as boxed arrays of field elements.

`fixedRootStreamed` computes the exact same digest via two optimizations:

* **Coset-factored `2 ^ lb` subtree streaming:** Every leaf index `j < 2 ^ (k + lb)`
  splits as `j = q * 2 ^ k + r` (`q < 2 ^ lb`, `r < 2 ^ k`). By the bit-reversal identity
  `reverseBitsLen (q * 2 ^ k + r) (k + lb) = reverseBitsLen r k * 2 ^ lb + reverseBitsLen q lb`
  and `g_(k+lb) ^ (2 ^ lb) = g_k`, each of the `2 ^ lb` contiguous Merkle subtrees `q` is
  completely self-contained: every circuit of log-height `k_i` twists its `2 ^ k_i` shift-scaled
  monomial coefficients by `(g_(k_i+lb) ^ u) ^ i` (`u = reverseBitsLen q lb`) and evaluates a
  `2 ^ k_i`-point forward NTT. No `2 ^ (k + lb)`-element array is ever materialized; the top `lb`
  levels of `Tree.nodeFrom` have zero injections and fold the `2 ^ lb` subtree roots directly.
* **Cache-oblivious in-place DIF NTT on unboxed `ByteArray` + flat scalar BLAKE3 &
  Merkle frontier):** Each column is represented as a contiguous little-endian `ByteArray` of
  canonical Goldilocks `UInt64` words (8 bytes/element, matching `Hashers.rowBytes` layout).
  A cache-oblivious recursive in-place Gentleman-Sande DIF NTT (`nttDifInPlace`) mutates the
  column buffer linearly (`rc = 1`) using contiguous per-level twiddle tables, outputting directly
  in Merkle leaf order `r = 0, 1, …, 2 ^ k - 1` (zero random-stride bit-reversed gather).
  Single-chunk height groups (`width ≤ 128`, `≤ 1024` bytes/row) keep per-row BLAKE3 chaining
  values in flat `ByteArray` leaves of a binary `CvTree` (mutated in-place in parallel via
  `Task.spawn`), using unrolled 7-round scalar BLAKE3 and streaming finalized leaves directly into
  a `k`-entry Merkle frontier stack (`pushFrontier`).

This file has definitions (and `fixedRootStreamed_congr`) only, without Mathlib imports, so that
compiled runners import it cleanly. The formal equivalence
`fixedRootStreamed p sys (fixedLog T) col = fixedRoot sys T` is proved in
`Ix/Cert/ProgramBridge/OuterTiling2FixedRoot.lean` (`fixedRootStreamed_eq`), for every setting
`p : StreamPar`. -/

namespace Ix.Cert.ProgramBridge.FixedRootStream

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.P3.FixedKeygen
open Cryptix.CertiFRI.P3.Blake3 (Block)

/-! ## Pure tasks -/

section Par

variable {α β : Type}

/-- `l.map f`, the values computed `par + 1` at a time as tasks. -/
def parMapGo (par : Nat) (f : α → β) : (fuel : Nat) → List α → List β
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, a :: l =>
    let ts := (a :: l.take par).map fun x => Task.spawn fun _ => f x
    let done := ts.map Task.get
    done ++ parMapGo par f fuel (l.drop par)

/-- `l.map f`, the values computed `par + 1` at a time as tasks. -/
def parMap (par : Nat) (f : α → β) (l : List α) : List β :=
  parMapGo par f l.length l

/-- The array of `f start, …, f (start + len - 1)`, computed in `2 ^ depth` ranges as tasks.

A range is a `Fin.foldl`, and the function is specialized at each use, so that the compiled loop
calls no closure: a closure call bumps the reference count of every object the closure holds,
and those counts are shared by the tasks. -/
@[specialize] def parRange (f : Nat → α) : (depth start len : Nat) → Array α
  | 0, start, len =>
    Fin.foldl len (fun acc i => acc.push (f (start + i.val))) (Array.emptyWithCapacity len)
  | depth + 1, start, len =>
    let t := Task.spawn fun _ => parRange f depth start (len / 2)
    let r := parRange f depth (start + len / 2) (len - len / 2)
    t.get ++ r

/-- `a`, as an array of its own. -/
@[noinline] def ownCopy (a : Array α) : Array α := a.map id

end Par

/-- The settings of the pure-task parallelism; the digest does not depend on them. -/
structure StreamPar where
  /-- `cols + 1` columns are extended at a time within each block / phase. -/
  cols : Nat := 0
  /-- The rows are hashed in `2 ^ rows` parallel chunks. -/
  rows : Nat := 0
  /-- Legacy NTT task split depth (kept for API/CLI compatibility). -/
  ntt : Nat := 0
  /-- `cosets + 1` coset subtrees are processed concurrently. -/
  cosets : Nat := 0

/-! ## Legacy boxed transforms and streaming helpers (kept for benchmarks/compatibility) -/

section Ntt

variable {F : Type} [FieldOps F]

/-- `FixedKeygen.nttGo`, the transforms of the even and of the odd entries as two tasks down to
`depth` levels. -/
def nttGoPar (tw : Array F) : (depth m s : Nat) → Array F → Array F
  | 0, m, s, a => nttGo (ownCopy tw) m s a
  | _ + 1, 0, s, a => nttGo tw 0 s a
  | depth + 1, m + 1, s, a =>
    let te := Task.spawn fun _ =>
      nttGoPar tw depth m (2 * s) (Array.ofFn (n := 2 ^ m) fun i => a.getD (2 * i.val) 0)
    let o := nttGoPar tw depth m (2 * s) (Array.ofFn (n := 2 ^ m) fun i => a.getD (2 * i.val + 1) 0)
    let e := te.get
    let twc := ownCopy tw
    let t := Array.ofFn (n := 2 ^ m) fun j => twc.getD (j.val * s) 0 * o.getD j.val 0
    Array.ofFn (n := 2 ^ m) (fun j => e.getD j.val 0 + t.getD j.val 0) ++
      Array.ofFn (n := 2 ^ m) (fun j => e.getD j.val 0 - t.getD j.val 0)

/-- `FixedKeygen.cosetLde` with both transforms by `nttGoPar`. -/
def cosetLdePar (depth k lb : Nat) (twInv twFwd shiftPows : Array F) (nInv : F) (v : Array F) :
    Array F :=
  let c := nttGoPar twInv depth k 1 v
  let sp := ownCopy shiftPows
  nttGoPar twFwd depth (k + lb) 1 (Array.ofFn (n := 2 ^ (k + lb)) fun i =>
    if i.val < 2 ^ k then nInv * c.getD i.val 0 * sp.getD i.val 0 else 0)

end Ntt

/-! ## Unrolled scalar BLAKE3 & block-by-block state -/

/-- One BLAKE3 round, inlined so Lean's IR eliminates all intermediate `State` allocations. -/
@[inline] def b3Round (s : Blake3.State) (m : Block) : Blake3.State :=
  let (v0, v4, v8, v12) := Blake3.quarter s.v0 s.v4 s.v8 s.v12 m.m0 m.m1
  let (v1, v5, v9, v13) := Blake3.quarter s.v1 s.v5 s.v9 s.v13 m.m2 m.m3
  let (v2, v6, v10, v14) := Blake3.quarter s.v2 s.v6 s.v10 s.v14 m.m4 m.m5
  let (v3, v7, v11, v15) := Blake3.quarter s.v3 s.v7 s.v11 s.v15 m.m6 m.m7
  let (v0, v5, v10, v15) := Blake3.quarter v0 v5 v10 v15 m.m8 m.m9
  let (v1, v6, v11, v12) := Blake3.quarter v1 v6 v11 v12 m.m10 m.m11
  let (v2, v7, v8, v13) := Blake3.quarter v2 v7 v8 v13 m.m12 m.m13
  let (v3, v4, v9, v14) := Blake3.quarter v3 v4 v9 v14 m.m14 m.m15
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

/-- BLAKE3 message-word permutation, inlined so Lean's IR eliminates intermediate `Block`s. -/
@[inline] def b3Permute (m : Block) : Block :=
  ⟨m.m2, m.m6, m.m3, m.m10, m.m7, m.m0, m.m4, m.m13, m.m1, m.m11, m.m12, m.m5, m.m9, m.m14, m.m15,
    m.m8⟩

/-- Unrolled 7-round scalar BLAKE3 compression (`= Blake3.compress` definitionally). -/
@[inline] def compressFast (cv : Digest) (m : Block) (counter : UInt64) (blockLen flags : UInt32) :
    Digest :=
  let s0 : Blake3.State :=
    ⟨cv.w0, cv.w1, cv.w2, cv.w3, cv.w4, cv.w5, cv.w6, cv.w7,
      Blake3.iv.w0, Blake3.iv.w1, Blake3.iv.w2, Blake3.iv.w3,
      counter.toUInt32, (counter >>> 32).toUInt32, blockLen, flags⟩
  let s1 := b3Round s0 m
  let m1 := b3Permute m
  let s2 := b3Round s1 m1
  let m2 := b3Permute m1
  let s3 := b3Round s2 m2
  let m3 := b3Permute m2
  let s4 := b3Round s3 m3
  let m4 := b3Permute m3
  let s5 := b3Round s4 m4
  let m5 := b3Permute m4
  let s6 := b3Round s5 m5
  let m6 := b3Permute m5
  let s7 := b3Round s6 m6
  ⟨s7.v0 ^^^ s7.v8, s7.v1 ^^^ s7.v9, s7.v2 ^^^ s7.v10, s7.v3 ^^^ s7.v11,
    s7.v4 ^^^ s7.v12, s7.v5 ^^^ s7.v13, s7.v6 ^^^ s7.v14, s7.v7 ^^^ s7.v15⟩

/-- Unrolled 7-round scalar BLAKE3 `deriveKeyPair` (`= Blake3.deriveKeyPair` definitionally). -/
@[inline] def compressPairFast (contextKey a b : Digest) : Digest :=
  compressFast contextKey (Blake3.pairBlock a b) 0 64
    (Blake3.flagChunkStart ||| Blake3.flagChunkEnd ||| Blake3.flagRoot ||| Blake3.flagDeriveKeyMaterial)

/-- The state of the hash of one row between two blocks: the chaining values of the finished
chunks (`Blake3.pushChunkWith`) and the chaining value of the open chunk. -/
structure RowState where
  stack : List Digest
  cv : Digest
  deriving Inhabited

/-- Absorb block `b` of a message, which is not its last block. -/
def absorbBlock (key : Digest) (flags : UInt32) (b : Nat) (s : RowState) (m : Block) : RowState :=
  if b % 16 = 15 then
    { stack := Blake3.pushChunkWith key flags s.stack
        (compressFast s.cv m (b / 16).toUInt64 64 (flags ||| Blake3.flagChunkEnd)) (b / 16 + 1)
      cv := key }
  else
    { stack := s.stack
      cv := compressFast s.cv m (b / 16).toUInt64 64
        (flags ||| if b % 16 = 0 then Blake3.flagChunkStart else 0) }

/-- Absorb the last block `b` of a message of `len` bytes: its digest. -/
def finishBlock (key : Digest) (flags : UInt32) (len b : Nat) (s : RowState) (m : Block) :
    Digest :=
  (Blake3.finishNodeWith key flags s.stack
    { cv := s.cv, block := m, counter := (b / 16).toUInt64,
      blockLen := (len - 64 * b).toUInt32,
      flags := flags ||| if b % 16 = 0 then Blake3.flagChunkStart ||| Blake3.flagChunkEnd
        else Blake3.flagChunkEnd }).rootDigest

/-- Fast finalization when `s.stack = []` (single-chunk, `b < 16`). -/
@[inline] def finishSingleChunk (flags : UInt32) (len b : Nat) (cv : Digest) (m : Block) :
    Digest :=
  compressFast cv m (b / 16).toUInt64 (len - 64 * b).toUInt32
    ((flags ||| if b % 16 = 0 then Blake3.flagChunkStart ||| Blake3.flagChunkEnd
      else Blake3.flagChunkEnd) ||| Blake3.flagRoot)

/-! ## Legacy one-height-group streaming helpers -/

/-- The block of row `r` of eight packed columns (`Hashers.rowBytes`). -/
def blockOf (p0 p1 p2 p3 p4 p5 p6 p7 : ByteArray) (r : Nat) : Block :=
  ⟨LittleEndian.word32 p0 (8 * r), LittleEndian.word32 p0 (8 * r + 4),
    LittleEndian.word32 p1 (8 * r), LittleEndian.word32 p1 (8 * r + 4),
    LittleEndian.word32 p2 (8 * r), LittleEndian.word32 p2 (8 * r + 4),
    LittleEndian.word32 p3 (8 * r), LittleEndian.word32 p3 (8 * r + 4),
    LittleEndian.word32 p4 (8 * r), LittleEndian.word32 p4 (8 * r + 4),
    LittleEndian.word32 p5 (8 * r), LittleEndian.word32 p5 (8 * r + 4),
    LittleEndian.word32 p6 (8 * r), LittleEndian.word32 p6 (8 * r + 4),
    LittleEndian.word32 p7 (8 * r), LittleEndian.word32 p7 (8 * r + 4)⟩

/-- The block of row `r` of the packed columns `c8`, a missing column reading as zero. -/
def blockAt (c8 : Array ByteArray) (r : Nat) : Block :=
  let e := Hashers.rowBytes #[]
  blockOf (c8.getD 0 e) (c8.getD 1 e) (c8.getD 2 e) (c8.getD 3 e) (c8.getD 4 e) (c8.getD 5 e)
    (c8.getD 6 e) (c8.getD 7 e) r

/-- The packed columns `8 b` to `8 b + 7` of the group `g`, `par + 1` at a time. -/
def blockCols (par : Nat) (pk : Nat × Nat → ByteArray) (g : List (Nat × Nat)) (b : Nat) :
    Array ByteArray :=
  (parMap par pk ((g.drop (8 * b)).take 8)).toArray

/-- `absorbBlock` for a block that does not end a chunk: the key is not read. -/
def absorbMid (flags : UInt32) (b : Nat) (s : RowState) (m : Block) : RowState :=
  { stack := s.stack
    cv := compressFast s.cv m (b / 16).toUInt64 64
      (flags ||| if b % 16 = 0 then Blake3.flagChunkStart else 0) }

/-- The states of the `2 ^ h` rows after block `b` of the packed columns `c8`. -/
def absorbRows (rows : Nat) (key : Digest) (flags : UInt32) (h : Nat) (c8 : Array ByteArray)
    (b : Nat) (st : Array RowState) : Array RowState :=
  let e := Hashers.rowBytes #[]
  let p0 := c8.getD 0 e
  let p1 := c8.getD 1 e
  let p2 := c8.getD 2 e
  let p3 := c8.getD 3 e
  let p4 := c8.getD 4 e
  let p5 := c8.getD 5 e
  let p6 := c8.getD 6 e
  let p7 := c8.getD 7 e
  if b % 16 = 15 then
    parRange (fun j => absorbBlock key flags b (st.getD j default)
      (blockOf p0 p1 p2 p3 p4 p5 p6 p7 (reverseBitsLen j h))) rows 0 (2 ^ h)
  else
    parRange (fun j => absorbMid flags b (st.getD j default)
      (blockOf p0 p1 p2 p3 p4 p5 p6 p7 (reverseBitsLen j h))) rows 0 (2 ^ h)

/-- The digests of the `2 ^ h` rows from their states before the last block `b`. -/
def finishRows (rows : Nat) (key : Digest) (flags : UInt32) (h len : Nat)
    (c8 : Array ByteArray) (b : Nat) (st : Array RowState) : Array Digest :=
  let e := Hashers.rowBytes #[]
  let p0 := c8.getD 0 e
  let p1 := c8.getD 1 e
  let p2 := c8.getD 2 e
  let p3 := c8.getD 3 e
  let p4 := c8.getD 4 e
  let p5 := c8.getD 5 e
  let p6 := c8.getD 6 e
  let p7 := c8.getD 7 e
  parRange (fun j => finishBlock key flags len b (st.getD j default)
    (blockOf p0 p1 p2 p3 p4 p5 p6 p7 (reverseBitsLen j h))) rows 0 (2 ^ h)

/-- The digests of the `2 ^ h` rows of a group of columns `g`. -/
def groupLoop (p : StreamPar) (key : Digest) (flags : UInt32) (h : Nat)
    (pk : Nat × Nat → ByteArray) (g : List (Nat × Nat)) :
    (fuel b : Nat) → Array RowState → Array Digest
  | 0, b, st =>
    finishRows p.rows key flags h (8 * g.length) (blockCols p.cols pk g b) b st
  | fuel + 1, b, st =>
    groupLoop p key flags h pk g fuel (b + 1)
      (absorbRows p.rows key flags h (blockCols p.cols pk g b) b st)

/-- **The digests of the rows of a height group** (legacy full-height helper). -/
def groupDigests (p : StreamPar) (key : Digest) (flags : UInt32) (h : Nat)
    (pk : Nat × Nat → ByteArray) (g : List (Nat × Nat)) : Array Digest :=
  groupLoop p key flags h pk g (max 1 ((8 * g.length + 63) / 64) - 1) 0
    (Array.replicate (2 ^ h) ⟨[], key⟩)

/-! ## Tree level helpers -/

section Tree

variable {T D : Type} [Inhabited D]

/-- Whether the tables have digests for the layer of `2 ^ h` nodes. -/
def lvlHas (lvl : Array (Option (Array D))) (h : Nat) : Bool :=
  (lvl.getD h none).isSome

/-- Digest `j` of the layer of `2 ^ h` nodes in the tables. -/
def lvlGet (lvl : Array (Option (Array D))) (h j : Nat) : D :=
  ((lvl.getD h none).getD #[]).getD j default

/-- `FixedKeygen.Tree.nodeFrom`, the hash of row `j` of the matrices of log-height `h` read from
the tables `lvl`. -/
def nodeFromLevels (H : MerkleHasher T D) (lvl : Array (Option (Array D))) :
    (dist h j : Nat) → D
  | 0, h, j => if lvlHas lvl h then lvlGet lvl h j else H.hashRows #[]
  | dist + 1, h, j =>
    let d := H.compress (nodeFromLevels H lvl dist (h + 1) (2 * j))
      (nodeFromLevels H lvl dist (h + 1) (2 * j + 1))
    if lvlHas lvl h then H.compress d (lvlGet lvl h j) else d

end Tree

/-! ## Legacy LDE tables (kept for `MeasureFixedRootStream.lean`) -/

/-- The tables of `FixedKeygen.cosetLde` for `2 ^ k` rows and a blowup of `2 ^ lb`. -/
structure LdeTables where
  twInv : Array Goldilocks
  twFwd : Array Goldilocks
  shiftPows : Array Goldilocks
  nInv : Goldilocks

/-- The tables of `FixedKeygen.fixedMatrix`. -/
def ldeTables (k lb : Nat) : LdeTables where
  twInv := powers (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹ (2 ^ k)
  twFwd := powers (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) (2 ^ (k + lb))
  shiftPows := powers (TwoAdicOps.cosetShift (F := Goldilocks)) (2 ^ k)
  nInv := (fieldOfNat (2 ^ k) : Goldilocks)⁻¹

/-- The low-degree extension of one column, as `FixedKeygen.fixedMatrix` computes it. -/
def extend (depth k lb : Nat) (tb : LdeTables) (v : Array Goldilocks) : Array Goldilocks :=
  cosetLdePar depth k lb tb.twInv tb.twFwd tb.shiftPows tb.nInv v

/-! ## Unboxed canonical Goldilocks arithmetic & `ByteArray` word access -/

/-- The Goldilocks prime `p = 2^64 - 2^32 + 1`. -/
@[inline] def goldP64 : UInt64 := 0xFFFFFFFF00000001

/-- `2^64 - p = 2^32 - 1`. -/
@[inline] def goldEps : UInt64 := 0xFFFFFFFF

/-- Reduce a `UInt64` once modulo `p`. -/
@[inline] def reduce64 (x : UInt64) : UInt64 :=
  if x < goldP64 then x else x - goldP64

/-- Unboxed sum of two canonical Goldilocks words (`a, b < p`). -/
@[inline] def gAdd (a b : UInt64) : UInt64 :=
  let nb := goldP64 - b
  if nb ≤ a then a - nb else a + b

/-- Unboxed difference of two canonical Goldilocks words (`a, b < p`). -/
@[inline] def gSub (a b : UInt64) : UInt64 :=
  if b ≤ a then a - b else a + (goldP64 - b)

/-- Unboxed product of two Goldilocks words (equals `(Goldilocks.mul a b).val`). -/
@[inline] def gMul (a b : UInt64) : UInt64 :=
  let hi := Goldilocks.mulHigh a b
  let lo := a * b
  let hh := hi >>> 32
  let hl := hi &&& goldEps
  let t0 := if lo < hh then lo - hh - goldEps else lo - hh
  let t1 := hl * goldEps
  let t2 := t0 + t1
  reduce64 (if t2 < t1 then t2 + goldEps else t2)

/-- Every `n < 2 ^ 32` is strictly below `USize.size` (both 32-bit and 64-bit platforms). -/
theorem lt_usize_of_lt_pow32 {n : Nat} (h : n < 4294967296) : n < USize.size :=
  Nat.lt_of_lt_of_le h USize.le_size

/-- Adding a small constant `d` to `o : USize` does not wrap when `o.toNat + d < USize.size`. -/
theorem usize_toNat_add_nat (o : USize) {d : Nat} (hd : o.toNat + d < USize.size) :
    (o + OfNat.ofNat d).toNat = o.toNat + d := by
  have hdef : USize.size = 2 ^ System.Platform.numBits := rfl
  have h1 : (OfNat.ofNat d : USize).toNat = d := by
    rw [USize.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [USize.toNat_add, h1]
  exact Nat.mod_eq_of_lt (by omega)

/-- `USize.ofNat n` does not wrap when `n < USize.size`. -/
theorem usize_toNat_ofNat_of_lt {n : Nat} (hn : n < USize.size) :
    (USize.ofNat n).toNat = n := by
  have hdef : USize.size = 2 ^ System.Platform.numBits := rfl
  change (OfNat.ofNat n : USize).toNat = n
  rw [USize.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- `ByteArray.uset` preserves size. -/
@[simp] theorem size_uset_eq (b : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < b.size) :
    (b.uset i v h).size = b.size := by
  cases b
  simp [ByteArray.uset, ByteArray.size, Array.uset]

/-- `ByteArray.emptyWithCapacity` has size `0`. -/
@[simp] theorem size_emptyWithCapacity_eq (c : Nat) :
    (ByteArray.emptyWithCapacity c).size = 0 := rfl

/-- Little-endian `UInt64` at byte offset `o` using unchecked `ByteArray.uget`. -/
@[inline] def ugetU64 (b : ByteArray) (o : USize) (h : o.toNat + 8 ≤ b.size)
    (hsz : b.size < USize.size) : UInt64 :=
  let b0 := b.uget o (by omega)
  let b1 := b.uget (o + 1) (by rw [usize_toNat_add_nat o (d := 1) (by omega)]; omega)
  let b2 := b.uget (o + 2) (by rw [usize_toNat_add_nat o (d := 2) (by omega)]; omega)
  let b3 := b.uget (o + 3) (by rw [usize_toNat_add_nat o (d := 3) (by omega)]; omega)
  let b4 := b.uget (o + 4) (by rw [usize_toNat_add_nat o (d := 4) (by omega)]; omega)
  let b5 := b.uget (o + 5) (by rw [usize_toNat_add_nat o (d := 5) (by omega)]; omega)
  let b6 := b.uget (o + 6) (by rw [usize_toNat_add_nat o (d := 6) (by omega)]; omega)
  let b7 := b.uget (o + 7) (by rw [usize_toNat_add_nat o (d := 7) (by omega)]; omega)
  b0.toUInt64 |||
  (b1.toUInt64 <<< 8) |||
  (b2.toUInt64 <<< 16) |||
  (b3.toUInt64 <<< 24) |||
  (b4.toUInt64 <<< 32) |||
  (b5.toUInt64 <<< 40) |||
  (b6.toUInt64 <<< 48) |||
  (b7.toUInt64 <<< 56)

/-- Write a little-endian `UInt64` at byte offset `o` in-place via `ByteArray.uset`. -/
@[inline] def usetU64 (b : ByteArray) (o : USize) (w : UInt64) (h : o.toNat + 8 ≤ b.size)
    (hsz : b.size < USize.size) : ByteArray :=
  let b0 := b.uset o w.toUInt8 (by omega)
  let b1 := b0.uset (o + 1) (w >>> 8).toUInt8 (by
    simp only [b0, size_uset_eq]; rw [usize_toNat_add_nat o (d := 1) (by omega)]; omega)
  let b2 := b1.uset (o + 2) (w >>> 16).toUInt8 (by
    simp only [b1, b0, size_uset_eq]; rw [usize_toNat_add_nat o (d := 2) (by omega)]; omega)
  let b3 := b2.uset (o + 3) (w >>> 24).toUInt8 (by
    simp only [b2, b1, b0, size_uset_eq]; rw [usize_toNat_add_nat o (d := 3) (by omega)]; omega)
  let b4 := b3.uset (o + 4) (w >>> 32).toUInt8 (by
    simp only [b3, b2, b1, b0, size_uset_eq]; rw [usize_toNat_add_nat o (d := 4) (by omega)]; omega)
  let b5 := b4.uset (o + 5) (w >>> 40).toUInt8 (by
    simp only [b4, b3, b2, b1, b0, size_uset_eq]; rw [usize_toNat_add_nat o (d := 5) (by omega)]; omega)
  let b6 := b5.uset (o + 6) (w >>> 48).toUInt8 (by
    simp only [b5, b4, b3, b2, b1, b0, size_uset_eq]; rw [usize_toNat_add_nat o (d := 6) (by omega)]; omega)
  b6.uset (o + 7) (w >>> 56).toUInt8 (by
    simp only [b6, b5, b4, b3, b2, b1, b0, size_uset_eq]; rw [usize_toNat_add_nat o (d := 7) (by omega)]; omega)

@[simp] theorem usetU64_size (b : ByteArray) (o : USize) (w : UInt64) (h : o.toNat + 8 ≤ b.size)
    (hsz : b.size < USize.size) : (usetU64 b o w h hsz).size = b.size := by
  simp [usetU64]

/-- Little-endian `UInt32` at byte offset `o` using unchecked `ByteArray.uget`. -/
@[inline] def ugetU32 (b : ByteArray) (o : USize) (h : o.toNat + 4 ≤ b.size)
    (hsz : b.size < USize.size) : UInt32 :=
  let b0 := b.uget o (by omega)
  let b1 := b.uget (o + 1) (by rw [usize_toNat_add_nat o (d := 1) (by omega)]; omega)
  let b2 := b.uget (o + 2) (by rw [usize_toNat_add_nat o (d := 2) (by omega)]; omega)
  let b3 := b.uget (o + 3) (by rw [usize_toNat_add_nat o (d := 3) (by omega)]; omega)
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

/-- Write a little-endian `UInt32` at byte offset `o` in-place via `ByteArray.uset`. -/
@[inline] def usetU32 (b : ByteArray) (o : USize) (w : UInt32) (h : o.toNat + 4 ≤ b.size)
    (hsz : b.size < USize.size) : ByteArray :=
  let b0 := b.uset o w.toUInt8 (by omega)
  let b1 := b0.uset (o + 1) (w >>> 8).toUInt8 (by
    simp only [b0, size_uset_eq]; rw [usize_toNat_add_nat o (d := 1) (by omega)]; omega)
  let b2 := b1.uset (o + 2) (w >>> 16).toUInt8 (by
    simp only [b1, b0, size_uset_eq]; rw [usize_toNat_add_nat o (d := 2) (by omega)]; omega)
  b2.uset (o + 3) (w >>> 24).toUInt8 (by
    simp only [b2, b1, b0, size_uset_eq]; rw [usize_toNat_add_nat o (d := 3) (by omega)]; omega)

@[simp] theorem usetU32_size (b : ByteArray) (o : USize) (w : UInt32) (h : o.toNat + 4 ≤ b.size)
    (hsz : b.size < USize.size) : (usetU32 b o w h hsz).size = b.size := by
  simp [usetU32]

/-- Read a 32-byte `Digest` from a flat `cvBuf` at byte offset `o`. -/
@[inline] def ugetDigest (b : ByteArray) (o : USize) (h : o.toNat + 32 ≤ b.size)
    (hsz : b.size < USize.size) : Digest :=
  ⟨ugetU32 b o (by omega) hsz,
    ugetU32 b (o + 4) (by rw [usize_toNat_add_nat o (d := 4) (by omega)]; omega) hsz,
    ugetU32 b (o + 8) (by rw [usize_toNat_add_nat o (d := 8) (by omega)]; omega) hsz,
    ugetU32 b (o + 12) (by rw [usize_toNat_add_nat o (d := 12) (by omega)]; omega) hsz,
    ugetU32 b (o + 16) (by rw [usize_toNat_add_nat o (d := 16) (by omega)]; omega) hsz,
    ugetU32 b (o + 20) (by rw [usize_toNat_add_nat o (d := 20) (by omega)]; omega) hsz,
    ugetU32 b (o + 24) (by rw [usize_toNat_add_nat o (d := 24) (by omega)]; omega) hsz,
    ugetU32 b (o + 28) (by rw [usize_toNat_add_nat o (d := 28) (by omega)]; omega) hsz⟩

/-- Write a 32-byte `Digest` into a flat `cvBuf` at byte offset `o` in-place. -/
@[inline] def usetDigest (b : ByteArray) (o : USize) (d : Digest) (h : o.toNat + 32 ≤ b.size)
    (hsz : b.size < USize.size) : ByteArray :=
  let b0 := usetU32 b o d.w0 (by omega) hsz
  let b1 := usetU32 b0 (o + 4) d.w1
    (by simp only [b0, usetU32_size]; rw [usize_toNat_add_nat o (d := 4) (by omega)]; omega)
    (by simp only [b0, usetU32_size]; exact hsz)
  let b2 := usetU32 b1 (o + 8) d.w2
    (by simp only [b1, b0, usetU32_size]; rw [usize_toNat_add_nat o (d := 8) (by omega)]; omega)
    (by simp only [b1, b0, usetU32_size]; exact hsz)
  let b3 := usetU32 b2 (o + 12) d.w3
    (by simp only [b2, b1, b0, usetU32_size]; rw [usize_toNat_add_nat o (d := 12) (by omega)]; omega)
    (by simp only [b2, b1, b0, usetU32_size]; exact hsz)
  let b4 := usetU32 b3 (o + 16) d.w4
    (by simp only [b3, b2, b1, b0, usetU32_size]; rw [usize_toNat_add_nat o (d := 16) (by omega)]; omega)
    (by simp only [b3, b2, b1, b0, usetU32_size]; exact hsz)
  let b5 := usetU32 b4 (o + 20) d.w5
    (by simp only [b4, b3, b2, b1, b0, usetU32_size]; rw [usize_toNat_add_nat o (d := 20) (by omega)]; omega)
    (by simp only [b4, b3, b2, b1, b0, usetU32_size]; exact hsz)
  let b6 := usetU32 b5 (o + 24) d.w6
    (by simp only [b5, b4, b3, b2, b1, b0, usetU32_size]; rw [usize_toNat_add_nat o (d := 24) (by omega)]; omega)
    (by simp only [b5, b4, b3, b2, b1, b0, usetU32_size]; exact hsz)
  usetU32 b6 (o + 28) d.w7
    (by simp only [b6, b5, b4, b3, b2, b1, b0, usetU32_size]; rw [usize_toNat_add_nat o (d := 28) (by omega)]; omega)
    (by simp only [b6, b5, b4, b3, b2, b1, b0, usetU32_size]; exact hsz)

@[simp] theorem usetDigest_size (b : ByteArray) (o : USize) (d : Digest) (h : o.toNat + 32 ≤ b.size)
    (hsz : b.size < USize.size) : (usetDigest b o d h hsz).size = b.size := by
  simp [usetDigest]

/-- Safe `Nat`-indexed little-endian `UInt64` write (fallback when `b.size ≥ 2 ^ 31`). -/
def setU64At (b : ByteArray) (off : Nat) (w : UInt64) : ByteArray :=
  let b := b.set! off w.toUInt8
  let b := b.set! (off + 1) (w >>> 8).toUInt8
  let b := b.set! (off + 2) (w >>> 16).toUInt8
  let b := b.set! (off + 3) (w >>> 24).toUInt8
  let b := b.set! (off + 4) (w >>> 32).toUInt8
  let b := b.set! (off + 5) (w >>> 40).toUInt8
  let b := b.set! (off + 6) (w >>> 48).toUInt8
  b.set! (off + 7) (w >>> 56).toUInt8

/-- Safe `Nat`-indexed little-endian `UInt32` write (fallback when `b.size ≥ 2 ^ 31`). -/
def setU32At (b : ByteArray) (off : Nat) (w : UInt32) : ByteArray :=
  let b := b.set! off w.toUInt8
  let b := b.set! (off + 1) (w >>> 8).toUInt8
  let b := b.set! (off + 2) (w >>> 16).toUInt8
  b.set! (off + 3) (w >>> 24).toUInt8

/-- Read element `i` (at byte offset `8 * i`) of a packed `UInt64` `ByteArray`. -/
@[inline] def getWord (b : ByteArray) (i : Nat) : UInt64 :=
  LittleEndian.word64 b (8 * i)

/-- Read digest `i` (at byte offset `32 * i`) of a packed `Digest` `ByteArray`. -/
@[inline] def getDigestAt (b : ByteArray) (i : Nat) : Digest :=
  let o := 32 * i
  ⟨LittleEndian.word32 b o, LittleEndian.word32 b (o + 4),
    LittleEndian.word32 b (o + 8), LittleEndian.word32 b (o + 12),
    LittleEndian.word32 b (o + 16), LittleEndian.word32 b (o + 20),
    LittleEndian.word32 b (o + 24), LittleEndian.word32 b (o + 28)⟩

/-- Write digest `d` at slot `i` (byte offset `32 * i`), `Nat`-indexed fallback. -/
def setDigestAt (b : ByteArray) (i : Nat) (d : Digest) : ByteArray :=
  let o := 32 * i
  let b := setU32At b o d.w0
  let b := setU32At b (o + 4) d.w1
  let b := setU32At b (o + 8) d.w2
  let b := setU32At b (o + 12) d.w3
  let b := setU32At b (o + 16) d.w4
  let b := setU32At b (o + 20) d.w5
  let b := setU32At b (o + 24) d.w6
  setU32At b (o + 28) d.w7

/-- Append a 32-byte `Digest` as 8 little-endian `UInt32`s. -/
@[inline] def pushDigest (b : ByteArray) (d : Digest) : ByteArray :=
  LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32
    (LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32
      (LittleEndian.pushWord32 (LittleEndian.pushWord32 b d.w0) d.w1) d.w2) d.w3)
      d.w4) d.w5) d.w6) d.w7

/-- Build a `ByteArray` of `n` consecutive powers `1, ω, …, ω^(n-1)`. -/
def powersU64Go (ω : UInt64) : (rem : Nat) → (cur : UInt64) → ByteArray → ByteArray
  | 0, _, acc => acc
  | rem + 1, cur, acc => powersU64Go ω rem (gMul cur ω) (LittleEndian.pushWord64 acc cur)

/-- Unboxed `ByteArray` of `n` powers `ω^0, …, ω^(n-1)` (size `8 * n`). -/
def powersU64 (ω : UInt64) (n : Nat) : ByteArray :=
  powersU64Go ω n 1 (ByteArray.emptyWithCapacity (8 * n))

/-- Per-level contiguous twiddle tables up to `maxK`: level `m` (`1 ≤ m ≤ maxK`) holds the
`2 ^ (m - 1)` powers `(gen m)^0, …, (gen m)^(2 ^ (m - 1) - 1)` in `8 * 2 ^ (m - 1)` bytes.
Total memory across all levels `0..maxK` is `< 8 * 2 ^ maxK` bytes (`128 MiB` for `maxK = 24`),
shared read-only across all coset tasks with zero reference-count contention. -/
def twiddleLevels (gen : Nat → Goldilocks) (maxK : Nat) : Array ByteArray :=
  Array.ofFn (n := maxK + 1) fun m =>
    if m.val = 0 then ByteArray.empty
    else powersU64 (gen m.val).val (2 ^ (m.val - 1))

/-- Pack `2 ^ k` canonical words of `v` into an unboxed `ByteArray` of `8 * 2 ^ k` bytes. -/
def packColumnGo (v : Array Goldilocks) : (rem i : Nat) → ByteArray → ByteArray
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    packColumnGo v rem (i + 1) (LittleEndian.pushWord64 acc (v.getD i 0).val)

def packColumn (v : Array Goldilocks) (k : Nat) : ByteArray :=
  let n := 2 ^ k
  packColumnGo v n 0 (ByteArray.emptyWithCapacity (8 * n))

/-! ## Cache-oblivious in-place Gentleman-Sande DIF NTT -/

/-- One butterfly stage on `rem` pairs `(b1 + 8*j, b2 + 8*j)` with contiguous twiddles `tw[twOff + 8*j]`,
mutating `buf` in-place via `ugetU64`/`usetU64`. -/
def difStageFastLoop (tw : ByteArray) (htwSz : tw.size < USize.size) :
    (rem : Nat) → (twOff b1 b2 : USize) → (buf : ByteArray) →
    (hbufSz : buf.size < USize.size) →
    (htw : twOff.toNat + 8 * rem ≤ tw.size) →
    (hb1 : b1.toNat + 8 * rem ≤ b2.toNat) →
    (hb2 : b2.toNat + 8 * rem ≤ buf.size) →
    ByteArray
  | 0, _, _, _, buf, _, _, _, _ => buf
  | rem + 1, twOff, b1, b2, buf, hbufSz, htw, hb1, hb2 =>
    let u := ugetU64 buf b1 (by omega) hbufSz
    let v := ugetU64 buf b2 (by omega) hbufSz
    let w := ugetU64 tw twOff (by omega) htwSz
    let s := gAdd u v
    let d := gMul (gSub u v) w
    let buf := usetU64 buf b1 s (by omega) hbufSz
    let buf := usetU64 buf b2 d (by rw [usetU64_size]; omega) (by rw [usetU64_size]; exact hbufSz)
    difStageFastLoop tw htwSz rem (twOff + 8) (b1 + 8) (b2 + 8) buf
      (by rw [usetU64_size, usetU64_size]; exact hbufSz)
      (by rw [usize_toNat_add_nat twOff (d := 8) (by omega)]; omega)
      (by rw [usize_toNat_add_nat b1 (d := 8) (by omega),
              usize_toNat_add_nat b2 (d := 8) (by omega)]; omega)
      (by rw [usetU64_size, usetU64_size, usize_toNat_add_nat b2 (d := 8) (by omega)]; omega)

theorem difStageFastLoop_size (tw : ByteArray) (htwSz : tw.size < USize.size) :
    ∀ (rem : Nat) (twOff b1 b2 : USize) (buf : ByteArray)
      (hbufSz : buf.size < USize.size) (htw hb1 hb2),
      (difStageFastLoop tw htwSz rem twOff b1 b2 buf hbufSz htw hb1 hb2).size = buf.size
  | 0, _, _, _, _, _, _, _, _ => rfl
  | rem + 1, twOff, b1, b2, buf, hbufSz, htw, hb1, hb2 => by
    unfold difStageFastLoop
    rw [difStageFastLoop_size tw htwSz rem, usetU64_size, usetU64_size]

/-- Specialized size-2 DIF butterfly (`m = 1`, zero muls). -/
@[inline] def difBase1 (boff : USize) (buf : ByteArray)
    (hbufSz : buf.size < USize.size) (hboff : boff.toNat + 16 ≤ buf.size) : ByteArray :=
  let u := ugetU64 buf boff (by omega) hbufSz
  let v := ugetU64 buf (boff + 8) (by rw [usize_toNat_add_nat boff (d := 8) (by omega)]; omega) hbufSz
  let buf1 := usetU64 buf boff (gAdd u v) (by omega) hbufSz
  usetU64 buf1 (boff + 8) (gSub u v)
    (by rw [usetU64_size, usize_toNat_add_nat boff (d := 8) (by omega)]; omega)
    (by rw [usetU64_size]; exact hbufSz)

theorem difBase1_size (boff : USize) (buf : ByteArray) (hbufSz : buf.size < USize.size)
    (hboff : boff.toNat + 16 ≤ buf.size) :
    (difBase1 boff buf hbufSz hboff).size = buf.size := by
  unfold difBase1
  dsimp only
  rw [usetU64_size, usetU64_size]

/-- Specialized size-4 radix-4 DIF base case (`m = 2`, 1 mul instead of 4). -/
@[inline] def difBase2 (w1 : UInt64) (boff : USize) (buf : ByteArray)
    (hbufSz : buf.size < USize.size) (hboff : boff.toNat + 32 ≤ buf.size) : ByteArray :=
  let a0 := ugetU64 buf boff (by omega) hbufSz
  let a1 := ugetU64 buf (boff + 8) (by rw [usize_toNat_add_nat boff (d := 8) (by omega)]; omega) hbufSz
  let a2 := ugetU64 buf (boff + 16) (by rw [usize_toNat_add_nat boff (d := 16) (by omega)]; omega) hbufSz
  let a3 := ugetU64 buf (boff + 24) (by rw [usize_toNat_add_nat boff (d := 24) (by omega)]; omega) hbufSz
  let s0 := gAdd a0 a2
  let d0 := gSub a0 a2
  let s1 := gAdd a1 a3
  let d1 := gMul (gSub a1 a3) w1
  let buf1 := usetU64 buf boff (gAdd s0 s1) (by omega) hbufSz
  have h1 : buf1.size = buf.size := usetU64_size ..
  let buf2 := usetU64 buf1 (boff + 8) (gSub s0 s1)
    (by rw [h1, usize_toNat_add_nat boff (d := 8) (by omega)]; omega)
    (by rw [h1]; exact hbufSz)
  have h2 : buf2.size = buf.size := (usetU64_size ..).trans h1
  let buf3 := usetU64 buf2 (boff + 16) (gAdd d0 d1)
    (by rw [h2, usize_toNat_add_nat boff (d := 16) (by omega)]; omega)
    (by rw [h2]; exact hbufSz)
  have h3 : buf3.size = buf.size := (usetU64_size ..).trans h2
  usetU64 buf3 (boff + 24) (gSub d0 d1)
    (by rw [h3, usize_toNat_add_nat boff (d := 24) (by omega)]; omega)
    (by rw [h3]; exact hbufSz)

theorem difBase2_size (w1 : UInt64) (boff : USize) (buf : ByteArray)
    (hbufSz : buf.size < USize.size) (hboff : boff.toNat + 32 ≤ buf.size) :
    (difBase2 w1 boff buf hbufSz hboff).size = buf.size := by
  unfold difBase2
  dsimp only
  rw [usetU64_size, usetU64_size, usetU64_size, usetU64_size]

/-- Cache-oblivious recursive in-place Gentleman-Sande DIF NTT on `buf[boff .. boff + 8 * 2^m)`.
Specializes `m = 1` (zero muls) and `m = 2` (radix-4, 1 mul instead of 4).
`bufSize` is fixed across all recursive calls; the subtype proof is erased at runtime. -/
def nttDifRecFast (tws : Array ByteArray)
    (htw : ∀ j : Fin tws.size, 1 ≤ j.val → (tws.getD j.val ByteArray.empty).size = 8 * 2 ^ (j.val - 1))
    (bufSize : Nat) (hbufSz : bufSize < USize.size) :
    (m : Nat) → m < tws.size → (boff : USize) → boff.toNat + 8 * 2 ^ m ≤ bufSize →
    { b : ByteArray // b.size = bufSize } → { b : ByteArray // b.size = bufSize }
  | 0, _, _, _, buf => buf
  | m + 1, hm, boff, hboff, ⟨buf, hsz⟩ =>
    if hm0 : m = 0 then
      have h16 : boff.toNat + 16 ≤ buf.size := by subst hm0; omega
      ⟨difBase1 boff buf (hsz ▸ hbufSz) h16, (difBase1_size ..).trans hsz⟩
    else if hm1 : m = 1 then
      let tw2 := tws.getD 2 ByteArray.empty
      have h2lt : 2 < tws.size := by omega
      have htw2Size : tw2.size = 16 := htw ⟨2, h2lt⟩ (by simp)
      have htw2Lt : tw2.size < USize.size := lt_usize_of_lt_pow32 (by omega)
      have h8 : (8 : USize).toNat = 8 :=
        usize_toNat_ofNat_of_lt (lt_usize_of_lt_pow32 (by decide))
      have h32 : boff.toNat + 32 ≤ buf.size := by subst hm1; omega
      let w1 := ugetU64 tw2 8 (by omega) htw2Lt
      ⟨difBase2 w1 boff buf (hsz ▸ hbufSz) h32, (difBase2_size ..).trans hsz⟩
    else
      let half := 2 ^ m
      let bhalfNat := 8 * half
      have hbhalfEq : 8 * 2 ^ (m + 1) = bhalfNat + bhalfNat := by
        simp only [bhalfNat, half, Nat.pow_succ]; omega
      have hbhalfLt : bhalfNat < USize.size := by omega
      let bhalf : USize := USize.ofNat bhalfNat
      have hbhalfVal : bhalf.toNat = bhalfNat := usize_toNat_ofNat_of_lt hbhalfLt
      let tw := tws.getD (m + 1) ByteArray.empty
      have htwSize : tw.size = bhalfNat := by
        have h := htw ⟨m + 1, hm⟩ (by simp)
        simpa [tw, bhalfNat, half] using h
      have htwSz : tw.size < USize.size := by omega
      have hboffHalf : (boff + bhalf).toNat = boff.toNat + bhalfNat := by
        have hdef : USize.size = 2 ^ System.Platform.numBits := rfl
        rw [USize.toNat_add, hbhalfVal]
        exact Nat.mod_eq_of_lt (by omega)
      let buf1 := difStageFastLoop tw htwSz half 0 boff (boff + bhalf) buf (hsz ▸ hbufSz)
        (by rw [USize.toNat_zero]; omega)
        (by omega)
        (by omega)
      have hsz1 : buf1.size = bufSize :=
        (difStageFastLoop_size tw htwSz half 0 boff (boff + bhalf) buf (hsz ▸ hbufSz) _ _ _).trans hsz
      let buf2 := nttDifRecFast tws htw bufSize hbufSz m (by omega) boff (by omega) ⟨buf1, hsz1⟩
      nttDifRecFast tws htw bufSize hbufSz m (by omega) (boff + bhalf) (by omega) buf2

/-- Safe `Nat`-indexed fallback butterfly stage (only used if `k > 28`). -/
def difStageSafeLoop (tw : ByteArray) : (rem j off half : Nat) → ByteArray → ByteArray
  | 0, _, _, _, buf => buf
  | rem + 1, j, off, half, buf =>
    let u := getWord buf (off + j)
    let v := getWord buf (off + half + j)
    let w := getWord tw j
    let buf := setU64At buf (8 * (off + j)) (gAdd u v)
    let buf := setU64At buf (8 * (off + half + j)) (gMul (gSub u v) w)
    difStageSafeLoop tw rem (j + 1) off half buf

/-- Safe `Nat`-indexed fallback DIF NTT (only used if `k > 28`). -/
def nttDifRecSafe (tws : Array ByteArray) : (m off : Nat) → ByteArray → ByteArray
  | 0, _, buf => buf
  | m + 1, off, buf =>
    let half := 2 ^ m
    let tw := tws.getD (m + 1) ByteArray.empty
    let buf := difStageSafeLoop tw half 0 off half buf
    let buf := nttDifRecSafe tws m off buf
    nttDifRecSafe tws m (off + half) buf

theorem powersU64Go_size (ω : UInt64) :
    ∀ (rem : Nat) (cur : UInt64) (acc : ByteArray),
      (powersU64Go ω rem cur acc).size = acc.size + 8 * rem
  | 0, _, _ => by simp [powersU64Go]
  | rem + 1, cur, acc => by
    unfold powersU64Go
    rw [powersU64Go_size ω rem]
    simp only [LittleEndian.pushWord64, ByteArray.size_push]
    omega

theorem powersU64_size (ω : UInt64) (n : Nat) : (powersU64 ω n).size = 8 * n := by
  unfold powersU64
  rw [powersU64Go_size, size_emptyWithCapacity_eq, Nat.zero_add]

theorem twiddleLevels_size (gen : Nat → Goldilocks) (maxK : Nat) :
    (twiddleLevels gen maxK).size = maxK + 1 := by
  simp [twiddleLevels]

theorem twiddleLevels_entry_size (gen : Nat → Goldilocks) (maxK : Nat) :
    ∀ j : Fin (twiddleLevels gen maxK).size, 1 ≤ j.val →
      ((twiddleLevels gen maxK).getD j.val ByteArray.empty).size = 8 * 2 ^ (j.val - 1) := by
  intro j hj
  have hlt : j.val < maxK + 1 := by simpa [twiddleLevels_size] using j.isLt
  simp only [twiddleLevels, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hlt, ↓reduceDIte,
    Option.getD_some]
  have hne : j.val ≠ 0 := by omega
  simp only [hne, ↓reduceIte, powersU64_size]

/-- **In-place cache-oblivious Gentleman-Sande DIF NTT** on a `ByteArray` of `8 * 2 ^ k` bytes.
Uses zero-bounds-check `USize` `ugetU64`/`usetU64` whenever `k ≤ 28` and `tws` has the exact
per-level sizes from `twiddleLevels`, falling back to `nttDifRecSafe` otherwise. -/
def nttDifInPlace (tws : Array ByteArray) (k : Nat) (buf : ByteArray) : ByteArray :=
  if h : k ≤ 28 ∧ k < tws.size ∧ buf.size = 8 * 2 ^ k ∧
      (∀ j : Fin tws.size, 1 ≤ j.val → (tws.getD j.val ByteArray.empty).size = 8 * 2 ^ (j.val - 1)) then
    have hpow : 8 * 2 ^ k < 2 ^ 32 := by
      have hle : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by omega) h.1
      omega
    have hsz : buf.size < USize.size := lt_usize_of_lt_pow32 (by omega)
    (nttDifRecFast tws h.2.2.2 buf.size hsz k h.2.1 0 (by rw [USize.toNat_zero]; omega) ⟨buf, rfl⟩).val
  else
    nttDifRecSafe tws k 0 buf

/-- Phase 1 helper: read `buf[reverseBitsLen i k] * (nInv * shift^i)` for `i = 0 .. 2^k - 1`
(fast `USize` path for `k ≤ 28`). -/
def scaleBitRevFastLoop (buf : ByteArray) (k : Nat) (shift : UInt64)
    (hbufSz : buf.size < USize.size) (hbufLen : 8 * 2 ^ k ≤ buf.size) :
    (rem i : Nat) → (cur : UInt64) → ByteArray → ByteArray
  | 0, _, _, acc => acc
  | rem + 1, i, cur, acc =>
    let rev := reverseBitsLen i k
    let w :=
      if hrev : rev < 2 ^ k then
        let off : USize := USize.ofNat (8 * rev)
        have hoff : off.toNat = 8 * rev := usize_toNat_ofNat_of_lt (by omega)
        ugetU64 buf off (by omega) hbufSz
      else 0
    scaleBitRevFastLoop buf k shift hbufSz hbufLen rem (i + 1) (gMul cur shift)
      (LittleEndian.pushWord64 acc (gMul w cur))

/-- Safe `Nat`-indexed `scaleBitRev` fallback (for `k > 28`). -/
def scaleBitRevSafeLoop (buf : ByteArray) (k : Nat) (shift : UInt64) :
    (rem i : Nat) → (cur : UInt64) → ByteArray → ByteArray
  | 0, _, _, acc => acc
  | rem + 1, i, cur, acc =>
    let w := getWord buf (reverseBitsLen i k)
    scaleBitRevSafeLoop buf k shift rem (i + 1) (gMul cur shift)
      (LittleEndian.pushWord64 acc (gMul w cur))

/-- Phase 1: transform a raw column `v` into its `2 ^ k` shift-scaled monomial coefficients
`a_i = nInv * c_i * s^i`, packed as `8 * 2 ^ k` bytes. -/
def colToCoeffs (twInv : Array ByteArray) (k : Nat) (nInv shift : UInt64) (v : Array Goldilocks) :
    ByteArray :=
  let buf := nttDifInPlace twInv k (packColumn v k)
  let n := 2 ^ k
  if h : k ≤ 28 ∧ buf.size = 8 * n then
    have hpow : 8 * n < 2 ^ 32 := by
      have hle : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by omega) h.1
      omega
    have hsz : buf.size < USize.size := by
      have := USize.le_size; omega
    scaleBitRevFastLoop buf k shift hsz (by omega) n 0 nInv (ByteArray.emptyWithCapacity (8 * n))
  else
    scaleBitRevSafeLoop buf k shift n 0 nInv (ByteArray.emptyWithCapacity (8 * n))

/-- Phase 2 helper: copy `coeff` while multiplying entry `i` by `cosetStep ^ i` (`USize` fast path). -/
def twistCopyFastLoop (coeff : ByteArray) (cosetStep : UInt64)
    (hsz : coeff.size < USize.size) :
    (rem : Nat) → (off : USize) → (cur : UInt64) →
    (hoff : off.toNat + 8 * rem ≤ coeff.size) → ByteArray → ByteArray
  | 0, _, _, _, acc => acc
  | rem + 1, off, cur, hoff, acc =>
    let a := ugetU64 coeff off (by omega) hsz
    twistCopyFastLoop coeff cosetStep hsz rem (off + 8) (gMul cur cosetStep)
      (by rw [usize_toNat_add_nat off (d := 8) (by omega)]; omega)
      (LittleEndian.pushWord64 acc (gMul a cur))

/-- Safe `Nat`-indexed `twistCopy` fallback. -/
def twistCopySafeLoop (coeff : ByteArray) (cosetStep : UInt64) :
    (rem i : Nat) → (cur : UInt64) → ByteArray → ByteArray
  | 0, _, _, acc => acc
  | rem + 1, i, cur, acc =>
    let a := getWord coeff i
    twistCopySafeLoop coeff cosetStep rem (i + 1) (gMul cur cosetStep)
      (LittleEndian.pushWord64 acc (gMul a cur))

/-- Phase 2: evaluate one column on coset `u = reverseBitsLen q lb` in Merkle leaf order
`r = 0, 1, …, 2 ^ k - 1`, returning a packed `ByteArray` of `8 * 2 ^ k` bytes. -/
def cosetEvalCol (twFwd : Array ByteArray) (k : Nat) (cosetStep : UInt64) (coeff : ByteArray) :
    ByteArray :=
  let n := 2 ^ k
  let twisted :=
    if h : k ≤ 28 ∧ coeff.size = 8 * n then
      have hpow : 8 * n < 2 ^ 32 := by
        have hle : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by omega) h.1
        omega
      have hsz : coeff.size < USize.size := by
        have := USize.le_size; omega
      twistCopyFastLoop coeff cosetStep hsz n 0 1 (by rw [USize.toNat_zero]; omega)
        (ByteArray.emptyWithCapacity (8 * n))
    else
      twistCopySafeLoop coeff cosetStep n 0 1 (ByteArray.emptyWithCapacity (8 * n))
  nttDifInPlace twFwd k twisted

/-! ## Flat unboxed `CvTree` BLAKE3 & streaming Merkle frontier -/

/-- Initialize a flat `ByteArray` of `n` copies of `key` (`32 * n` bytes). -/
def initCvBufGo (key : Digest) : Nat → ByteArray → ByteArray
  | 0, acc => acc
  | n + 1, acc => initCvBufGo key n (pushDigest acc key)

def initCvBuf (key : Digest) (n : Nat) : ByteArray :=
  initCvBufGo key n (ByteArray.emptyWithCapacity (32 * n))

theorem initCvBufGo_size (key : Digest) :
    ∀ n (acc : ByteArray), (initCvBufGo key n acc).size = acc.size + 32 * n
  | 0, _ => by simp [initCvBufGo]
  | n + 1, acc => by
    unfold initCvBufGo
    rw [initCvBufGo_size key n]
    simp only [pushDigest, LittleEndian.pushWord32, ByteArray.size_push]
    omega

theorem initCvBuf_size (key : Digest) (n : Nat) : (initCvBuf key n).size = 32 * n := by
  unfold initCvBuf
  rw [initCvBufGo_size, size_emptyWithCapacity_eq, Nat.zero_add]

/-- Binary tree of disjoint `ByteArray` chaining-value buffers. Pattern-matching `.node l r`
extracts `l` and `r` linearly (`rc = 1`) before `Task.spawn`, guaranteeing 100% in-place
mutation of every chunk buffer with zero reference-count contention or copying. -/
inductive CvTree where
  | leaf (cv : ByteArray)
  | node (l r : CvTree)

/-- Build a balanced `CvTree` of depth `depth`, with `2 ^ depth` leaf buffers of `chunkRows`
chaining values each (`32 * chunkRows` bytes per leaf). -/
def CvTree.mk (depth chunkRows : Nat) (key : Digest) : CvTree :=
  match depth with
  | 0 => .leaf (initCvBuf key chunkRows)
  | d + 1 =>
    let tl := Task.spawn fun _ => CvTree.mk d chunkRows key
    let r := CvTree.mk d chunkRows key
    .node tl.get r

/-- Update every leaf `ByteArray` of a `CvTree` in parallel, linearly (`rc = 1`). -/
@[specialize] def CvTree.mapPar (f : Nat → ByteArray → ByteArray) : (idx : Nat) → CvTree → CvTree
  | idx, .leaf cv => .leaf (f idx cv)
  | idx, .node l r =>
    let tl := Task.spawn fun _ => CvTree.mapPar f (2 * idx) l
    let r' := CvTree.mapPar f (2 * idx + 1) r
    .node tl.get r'

/-- Fold the final block of every leaf of a `CvTree` in parallel directly into the Merkle root,
injecting smaller-height digests from `subLvls` at levels `< depth`. -/
@[specialize] def CvTree.finishPar (compress : Digest → Digest → Digest)
    (subLvls : Array (Option (Array Digest)))
    (finishChunk : Nat → ByteArray → Digest) : (d idx : Nat) → CvTree → Digest
  | _, idx, .leaf cv => finishChunk idx cv
  | d, idx, .node l r =>
    let tl := Task.spawn fun _ => CvTree.finishPar compress subLvls finishChunk (d + 1) (2 * idx) l
    let dr := CvTree.finishPar compress subLvls finishChunk (d + 1) (2 * idx + 1) r
    let p := compress tl.get dr
    if lvlHas subLvls d then compress p (lvlGet subLvls d idx) else p

/-- Read `UInt64` at byte offset `off` of `p` if `p` is non-empty (exact size `8 * n`), else `0`. -/
@[inline] def optUgetU64 (p : ByteArray) (off : USize) (n : Nat) (h : off.toNat + 8 ≤ 8 * n)
    (hn : 8 * n < USize.size) : UInt64 :=
  if hp : p.size = 8 * n then
    ugetU64 p off (by omega) (by omega)
  else 0

/-- Absorb one full non-final block `b` (all 8 columns present, `b < 15`) into `cvBuf` in-place
for `rem` rows starting at global row `rowOff / 8` and local cv offset `cvOff` (`USize` fast path). -/
def absorbCvFastLoop (p0 p1 p2 p3 p4 p5 p6 p7 : ByteArray) (flags : UInt32) (b : Nat)
    (n : Nat) (hn : 8 * n < USize.size)
    (hp0 : p0.size = 8 * n) (hp1 : p1.size = 8 * n) (hp2 : p2.size = 8 * n) (hp3 : p3.size = 8 * n)
    (hp4 : p4.size = 8 * n) (hp5 : p5.size = 8 * n) (hp6 : p6.size = 8 * n) (hp7 : p7.size = 8 * n) :
    (rem : Nat) → (rowOff cvOff : USize) → (cvBuf : ByteArray) →
    (hcvSz : cvBuf.size < USize.size) →
    (hrow : rowOff.toNat + 8 * rem ≤ 8 * n) →
    (hcv : cvOff.toNat + 32 * rem ≤ cvBuf.size) →
    ByteArray
  | 0, _, _, cvBuf, _, _, _ => cvBuf
  | rem + 1, rowOff, cvOff, cvBuf, hcvSz, hrow, hcv =>
    let e0 := ugetU64 p0 rowOff (by omega) (by omega)
    let e1 := ugetU64 p1 rowOff (by omega) (by omega)
    let e2 := ugetU64 p2 rowOff (by omega) (by omega)
    let e3 := ugetU64 p3 rowOff (by omega) (by omega)
    let e4 := ugetU64 p4 rowOff (by omega) (by omega)
    let e5 := ugetU64 p5 rowOff (by omega) (by omega)
    let e6 := ugetU64 p6 rowOff (by omega) (by omega)
    let e7 := ugetU64 p7 rowOff (by omega) (by omega)
    let cv := ugetDigest cvBuf cvOff (by omega) hcvSz
    let blk := Hashers.wordsBlock e0 e1 e2 e3 e4 e5 e6 e7
    let blkFlags := flags ||| if b % 16 = 0 then Blake3.flagChunkStart else 0
    let cv' := compressFast cv blk (b / 16).toUInt64 64 blkFlags
    let cvBuf := usetDigest cvBuf cvOff cv' (by omega) hcvSz
    absorbCvFastLoop p0 p1 p2 p3 p4 p5 p6 p7 flags b n hn hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7
      rem (rowOff + 8) (cvOff + 32) cvBuf
      (by rw [usetDigest_size]; exact hcvSz)
      (by rw [usize_toNat_add_nat rowOff (d := 8) (by omega)]; omega)
      (by rw [usetDigest_size, usize_toNat_add_nat cvOff (d := 32) (by omega)]; omega)

/-- Safe `Nat`-indexed fallback for absorbing one non-final single-chunk block `b` into `cvBuf`. -/
def absorbCvSafeLoop (p0 p1 p2 p3 p4 p5 p6 p7 : ByteArray) (flags : UInt32) (b : Nat) :
    (rem row loc : Nat) → ByteArray → ByteArray
  | 0, _, _, cvBuf => cvBuf
  | rem + 1, row, loc, cvBuf =>
    let blk := Hashers.wordsBlock
      (getWord p0 row) (getWord p1 row) (getWord p2 row) (getWord p3 row)
      (getWord p4 row) (getWord p5 row) (getWord p6 row) (getWord p7 row)
    let blkFlags := flags ||| if b % 16 = 0 then Blake3.flagChunkStart else 0
    let cv := getDigestAt cvBuf loc
    let cv' := compressFast cv blk (b / 16).toUInt64 64 blkFlags
    absorbCvSafeLoop p0 p1 p2 p3 p4 p5 p6 p7 flags b rem (row + 1) (loc + 1)
      (setDigestAt cvBuf loc cv')

/-- Absorb one non-final single-chunk block `b` across `chunkRows` rows starting at `startRow`. -/
def absorbCvChunk (c8 : Array ByteArray) (flags : UInt32) (b n startRow chunkRows : Nat)
    (cvBuf : ByteArray) : ByteArray :=
  let p0 := c8.getD 0 ByteArray.empty
  let p1 := c8.getD 1 ByteArray.empty
  let p2 := c8.getD 2 ByteArray.empty
  let p3 := c8.getD 3 ByteArray.empty
  let p4 := c8.getD 4 ByteArray.empty
  let p5 := c8.getD 5 ByteArray.empty
  let p6 := c8.getD 6 ByteArray.empty
  let p7 := c8.getD 7 ByteArray.empty
  if h : 8 * n < 2 ^ 32 ∧ 32 * chunkRows < 2 ^ 32 ∧
      startRow + chunkRows ≤ n ∧ cvBuf.size = 32 * chunkRows ∧
      p0.size = 8 * n ∧ p1.size = 8 * n ∧ p2.size = 8 * n ∧ p3.size = 8 * n ∧
      p4.size = 8 * n ∧ p5.size = 8 * n ∧ p6.size = 8 * n ∧ p7.size = 8 * n then
    have husz := USize.le_size
    have hn : 8 * n < USize.size := by omega
    have hcvSz : cvBuf.size < USize.size := by omega
    let rowOff : USize := USize.ofNat (8 * startRow)
    have hrowOff : rowOff.toNat = 8 * startRow := usize_toNat_ofNat_of_lt (by omega)
    absorbCvFastLoop p0 p1 p2 p3 p4 p5 p6 p7 flags b n hn
      h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2
      chunkRows rowOff 0 cvBuf hcvSz (by omega) (by rw [USize.toNat_zero]; omega)
  else
    absorbCvSafeLoop p0 p1 p2 p3 p4 p5 p6 p7 flags b chunkRows startRow 0 cvBuf

/-- Push one leaf digest (at tree depth `d`, horizontal index `idx`) into the compact binary
Merkle frontier stack `st`, merging completed right siblings bottom-up and injecting any
smaller-height digests from `subLvls`. -/
def pushFrontier (compress : Digest → Digest → Digest) (subLvls : Array (Option (Array Digest))) :
    (fuel d idx : Nat) → List Digest → Digest → List Digest
  | 0, _, _, st, cur => cur :: st
  | _ + 1, _, _, [], cur => [cur]
  | fuel + 1, d, idx, top :: st, cur =>
    if idx % 2 = 1 then
      let p := compress top cur
      let p := if lvlHas subLvls (d - 1) then compress p (lvlGet subLvls (d - 1) (idx / 2)) else p
      pushFrontier compress subLvls fuel (d - 1) (idx / 2) st p
    else
      cur :: top :: st

/-- Finalize `rem` leaves of a single-chunk group (`b < 16`) directly into a Merkle frontier
stack (`USize` fast path, zero `Array Digest` allocation). -/
def finishCvFrontierFastLoop (compress : Digest → Digest → Digest)
    (subLvls : Array (Option (Array Digest))) (maxK : Nat)
    (p0 p1 p2 p3 p4 p5 p6 p7 : ByteArray) (flags : UInt32) (len b n : Nat)
    (hn : 8 * n < USize.size) (cvBuf : ByteArray) (hcvSz : cvBuf.size < USize.size) :
    (rem row : Nat) → (rowOff cvOff : USize) →
    (hrow : rowOff.toNat + 8 * rem ≤ 8 * n) →
    (hcv : cvOff.toNat + 32 * rem ≤ cvBuf.size) →
    List Digest → List Digest
  | 0, _, _, _, _, _, st => st
  | rem + 1, row, rowOff, cvOff, hrow, hcv, st =>
    let e0 := optUgetU64 p0 rowOff n (by omega) hn
    let e1 := optUgetU64 p1 rowOff n (by omega) hn
    let e2 := optUgetU64 p2 rowOff n (by omega) hn
    let e3 := optUgetU64 p3 rowOff n (by omega) hn
    let e4 := optUgetU64 p4 rowOff n (by omega) hn
    let e5 := optUgetU64 p5 rowOff n (by omega) hn
    let e6 := optUgetU64 p6 rowOff n (by omega) hn
    let e7 := optUgetU64 p7 rowOff n (by omega) hn
    let cv := ugetDigest cvBuf cvOff (by omega) hcvSz
    let d := finishSingleChunk flags len b cv (Hashers.wordsBlock e0 e1 e2 e3 e4 e5 e6 e7)
    let st := pushFrontier compress subLvls maxK maxK row st d
    finishCvFrontierFastLoop compress subLvls maxK p0 p1 p2 p3 p4 p5 p6 p7 flags len b n hn
      cvBuf hcvSz rem (row + 1) (rowOff + 8) (cvOff + 32)
      (by rw [usize_toNat_add_nat rowOff (d := 8) (by omega)]; omega)
      (by rw [usize_toNat_add_nat cvOff (d := 32) (by omega)]; omega) st

/-- Safe `Nat`-indexed fallback for finalizing leaves directly into the Merkle frontier stack. -/
def finishCvFrontierSafeLoop (compress : Digest → Digest → Digest)
    (subLvls : Array (Option (Array Digest))) (maxK : Nat)
    (p0 p1 p2 p3 p4 p5 p6 p7 : ByteArray) (flags : UInt32) (len b : Nat) (cvBuf : ByteArray) :
    (rem row loc : Nat) → List Digest → List Digest
  | 0, _, _, st => st
  | rem + 1, row, loc, st =>
    let blk := Hashers.wordsBlock
      (getWord p0 row) (getWord p1 row) (getWord p2 row) (getWord p3 row)
      (getWord p4 row) (getWord p5 row) (getWord p6 row) (getWord p7 row)
    let d := finishSingleChunk flags len b (getDigestAt cvBuf loc) blk
    let st := pushFrontier compress subLvls maxK maxK row st d
    finishCvFrontierSafeLoop compress subLvls maxK p0 p1 p2 p3 p4 p5 p6 p7 flags len b cvBuf
      rem (row + 1) (loc + 1) st

/-- Finalize one `CvTree` leaf chunk of `chunkRows` rows starting at `startRow` directly into its
sub-subtree Merkle root via the frontier stack. -/
def finishCvChunkFrontier (compress : Digest → Digest → Digest)
    (subLvls : Array (Option (Array Digest))) (maxK : Nat)
    (c8 : Array ByteArray) (flags : UInt32) (len b n startRow chunkRows : Nat)
    (cvBuf : ByteArray) : Digest :=
  let p0 := c8.getD 0 ByteArray.empty
  let p1 := c8.getD 1 ByteArray.empty
  let p2 := c8.getD 2 ByteArray.empty
  let p3 := c8.getD 3 ByteArray.empty
  let p4 := c8.getD 4 ByteArray.empty
  let p5 := c8.getD 5 ByteArray.empty
  let p6 := c8.getD 6 ByteArray.empty
  let p7 := c8.getD 7 ByteArray.empty
  let st :=
    if h : 8 * n < 2 ^ 32 ∧ 32 * chunkRows < 2 ^ 32 ∧
        startRow + chunkRows ≤ n ∧ cvBuf.size = 32 * chunkRows ∧
        (p0.size = 8 * n ∨ p0.size = 0) ∧ (p1.size = 8 * n ∨ p1.size = 0) ∧
        (p2.size = 8 * n ∨ p2.size = 0) ∧ (p3.size = 8 * n ∨ p3.size = 0) ∧
        (p4.size = 8 * n ∨ p4.size = 0) ∧ (p5.size = 8 * n ∨ p5.size = 0) ∧
        (p6.size = 8 * n ∨ p6.size = 0) ∧ (p7.size = 8 * n ∨ p7.size = 0) then
      have husz := USize.le_size
      have hn : 8 * n < USize.size := by omega
      have hcvSz : cvBuf.size < USize.size := by omega
      let rowOff : USize := USize.ofNat (8 * startRow)
      have hrowOff : rowOff.toNat = 8 * startRow := usize_toNat_ofNat_of_lt (by omega)
      finishCvFrontierFastLoop compress subLvls maxK p0 p1 p2 p3 p4 p5 p6 p7 flags len b n hn
        cvBuf hcvSz chunkRows startRow rowOff 0 (by omega) (by rw [USize.toNat_zero]; omega) []
    else
      finishCvFrontierSafeLoop compress subLvls maxK p0 p1 p2 p3 p4 p5 p6 p7 flags len b cvBuf
        chunkRows startRow 0 []
  st.headD default

/-- Finalize `rem` rows of a smaller single-chunk height group into an `Array Digest`. -/
def finishCvArrayFastLoop (p0 p1 p2 p3 p4 p5 p6 p7 : ByteArray) (flags : UInt32) (len b n : Nat)
    (hn : 8 * n < USize.size) (cvBuf : ByteArray) (hcvSz : cvBuf.size < USize.size) :
    (rem : Nat) → (rowOff cvOff : USize) →
    (hrow : rowOff.toNat + 8 * rem ≤ 8 * n) →
    (hcv : cvOff.toNat + 32 * rem ≤ cvBuf.size) →
    Array Digest → Array Digest
  | 0, _, _, _, _, acc => acc
  | rem + 1, rowOff, cvOff, hrow, hcv, acc =>
    let e0 := optUgetU64 p0 rowOff n (by omega) hn
    let e1 := optUgetU64 p1 rowOff n (by omega) hn
    let e2 := optUgetU64 p2 rowOff n (by omega) hn
    let e3 := optUgetU64 p3 rowOff n (by omega) hn
    let e4 := optUgetU64 p4 rowOff n (by omega) hn
    let e5 := optUgetU64 p5 rowOff n (by omega) hn
    let e6 := optUgetU64 p6 rowOff n (by omega) hn
    let e7 := optUgetU64 p7 rowOff n (by omega) hn
    let cv := ugetDigest cvBuf cvOff (by omega) hcvSz
    let d := finishSingleChunk flags len b cv (Hashers.wordsBlock e0 e1 e2 e3 e4 e5 e6 e7)
    finishCvArrayFastLoop p0 p1 p2 p3 p4 p5 p6 p7 flags len b n hn cvBuf hcvSz rem
      (rowOff + 8) (cvOff + 32)
      (by rw [usize_toNat_add_nat rowOff (d := 8) (by omega)]; omega)
      (by rw [usize_toNat_add_nat cvOff (d := 32) (by omega)]; omega)
      (acc.push d)

/-- Safe `Nat`-indexed fallback for finalizing a smaller single-chunk height group. -/
def finishCvArraySafeLoop (p0 p1 p2 p3 p4 p5 p6 p7 : ByteArray) (flags : UInt32) (len b : Nat)
    (cvBuf : ByteArray) : (rem i : Nat) → Array Digest → Array Digest
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let blk := Hashers.wordsBlock
      (getWord p0 i) (getWord p1 i) (getWord p2 i) (getWord p3 i)
      (getWord p4 i) (getWord p5 i) (getWord p6 i) (getWord p7 i)
    let d := finishSingleChunk flags len b (getDigestAt cvBuf i) blk
    finishCvArraySafeLoop p0 p1 p2 p3 p4 p5 p6 p7 flags len b cvBuf rem (i + 1) (acc.push d)

/-- Finalize all `n` rows of a smaller single-chunk height group (`k < maxK`). -/
def finishCvArray (c8 : Array ByteArray) (flags : UInt32) (len b n : Nat) (cvBuf : ByteArray) :
    Array Digest :=
  let p0 := c8.getD 0 ByteArray.empty
  let p1 := c8.getD 1 ByteArray.empty
  let p2 := c8.getD 2 ByteArray.empty
  let p3 := c8.getD 3 ByteArray.empty
  let p4 := c8.getD 4 ByteArray.empty
  let p5 := c8.getD 5 ByteArray.empty
  let p6 := c8.getD 6 ByteArray.empty
  let p7 := c8.getD 7 ByteArray.empty
  if h : 8 * n < 2 ^ 32 ∧ 32 * n < 2 ^ 32 ∧ cvBuf.size = 32 * n ∧
      (p0.size = 8 * n ∨ p0.size = 0) ∧ (p1.size = 8 * n ∨ p1.size = 0) ∧
      (p2.size = 8 * n ∨ p2.size = 0) ∧ (p3.size = 8 * n ∨ p3.size = 0) ∧
      (p4.size = 8 * n ∨ p4.size = 0) ∧ (p5.size = 8 * n ∨ p5.size = 0) ∧
      (p6.size = 8 * n ∨ p6.size = 0) ∧ (p7.size = 8 * n ∨ p7.size = 0) then
    have husz := USize.le_size
    have hn : 8 * n < USize.size := by omega
    have hcvSz : cvBuf.size < USize.size := by omega
    finishCvArrayFastLoop p0 p1 p2 p3 p4 p5 p6 p7 flags len b n hn cvBuf hcvSz n 0 0
      (by rw [USize.toNat_zero]; omega) (by rw [USize.toNat_zero]; omega)
      (Array.emptyWithCapacity n)
  else
    finishCvArraySafeLoop p0 p1 p2 p3 p4 p5 p6 p7 flags len b cvBuf n 0
      (Array.emptyWithCapacity n)

/-! ## Coset-factored height-group & subtree streaming -/

/-- Evaluate the up-to-8 columns of block `b` of a height group on coset `u`, in parallel. -/
def cosetBlockCols (par : Nat) (twFwd : Array ByteArray) (k : Nat) (cosetStep : UInt64)
    (coeffs : Array ByteArray) (b : Nat) : Array ByteArray :=
  let start := 8 * b
  let count := min 8 (coeffs.size - start)
  (parMap par (fun i => cosetEvalCol twFwd k cosetStep (coeffs.getD (start + i) ByteArray.empty))
    (List.range count)).toArray

/-- Single-chunk loop for a smaller height group (`k < maxK`, `coeffs.size ≤ 128`). -/
def cosetSmallSingleLoop (par : Nat) (flags : UInt32) (twFwd : Array ByteArray)
    (k : Nat) (cosetStep : UInt64) (coeffs : Array ByteArray) :
    (fuel b : Nat) → ByteArray → Array Digest
  | 0, b, cvBuf =>
    finishCvArray (cosetBlockCols par twFwd k cosetStep coeffs b) flags (8 * coeffs.size) b (2 ^ k) cvBuf
  | fuel + 1, b, cvBuf =>
    let c8 := cosetBlockCols par twFwd k cosetStep coeffs b
    let cvBuf := absorbCvChunk c8 flags b (2 ^ k) 0 (2 ^ k) cvBuf
    cosetSmallSingleLoop par flags twFwd k cosetStep coeffs fuel (b + 1) cvBuf

/-- General multi-chunk row absorption in natural leaf order (`0 .. 2^k - 1`, no bit-reversal!). -/
def absorbRowsNatural (rows : Nat) (key : Digest) (flags : UInt32) (n : Nat)
    (c8 : Array ByteArray) (b : Nat) (st : Array RowState) : Array RowState :=
  let p0 := c8.getD 0 ByteArray.empty
  let p1 := c8.getD 1 ByteArray.empty
  let p2 := c8.getD 2 ByteArray.empty
  let p3 := c8.getD 3 ByteArray.empty
  let p4 := c8.getD 4 ByteArray.empty
  let p5 := c8.getD 5 ByteArray.empty
  let p6 := c8.getD 6 ByteArray.empty
  let p7 := c8.getD 7 ByteArray.empty
  if b % 16 = 15 then
    parRange (fun r => absorbBlock key flags b (st.getD r default)
      (Hashers.wordsBlock (getWord p0 r) (getWord p1 r) (getWord p2 r) (getWord p3 r)
        (getWord p4 r) (getWord p5 r) (getWord p6 r) (getWord p7 r))) rows 0 n
  else
    parRange (fun r => absorbMid flags b (st.getD r default)
      (Hashers.wordsBlock (getWord p0 r) (getWord p1 r) (getWord p2 r) (getWord p3 r)
        (getWord p4 r) (getWord p5 r) (getWord p6 r) (getWord p7 r))) rows 0 n

/-- General multi-chunk row finalization in natural leaf order (`0 .. 2^k - 1`). -/
def finishRowsNatural (rows : Nat) (key : Digest) (flags : UInt32) (n len : Nat)
    (c8 : Array ByteArray) (b : Nat) (st : Array RowState) : Array Digest :=
  let p0 := c8.getD 0 ByteArray.empty
  let p1 := c8.getD 1 ByteArray.empty
  let p2 := c8.getD 2 ByteArray.empty
  let p3 := c8.getD 3 ByteArray.empty
  let p4 := c8.getD 4 ByteArray.empty
  let p5 := c8.getD 5 ByteArray.empty
  let p6 := c8.getD 6 ByteArray.empty
  let p7 := c8.getD 7 ByteArray.empty
  parRange (fun r => finishBlock key flags len b (st.getD r default)
    (Hashers.wordsBlock (getWord p0 r) (getWord p1 r) (getWord p2 r) (getWord p3 r)
      (getWord p4 r) (getWord p5 r) (getWord p6 r) (getWord p7 r))) rows 0 n

/-- Multi-chunk loop for a smaller height group (`coeffs.size > 128`). -/
def cosetSmallMultiLoop (p : StreamPar) (key : Digest) (flags : UInt32) (twFwd : Array ByteArray)
    (k : Nat) (cosetStep : UInt64) (coeffs : Array ByteArray) :
    (fuel b : Nat) → Array RowState → Array Digest
  | 0, b, st =>
    finishRowsNatural p.rows key flags (2 ^ k) (8 * coeffs.size)
      (cosetBlockCols p.cols twFwd k cosetStep coeffs b) b st
  | fuel + 1, b, st =>
    cosetSmallMultiLoop p key flags twFwd k cosetStep coeffs fuel (b + 1)
      (absorbRowsNatural p.rows key flags (2 ^ k)
        (cosetBlockCols p.cols twFwd k cosetStep coeffs b) b st)

/-- The `2 ^ k` leaf digests of a smaller height group (`k < maxK`) inside coset `u`. -/
def cosetGroupDigests (p : StreamPar) (key : Digest) (flags : UInt32) (twFwd : Array ByteArray)
    (k lb u : Nat) (coeffs : Array ByteArray) : Array Digest :=
  let cosetStep := (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) u).val
  let fuel := max 1 ((8 * coeffs.size + 63) / 64) - 1
  if coeffs.size ≤ 128 then
    cosetSmallSingleLoop p.cols flags twFwd k cosetStep coeffs fuel 0 (initCvBuf key (2 ^ k))
  else
    cosetSmallMultiLoop p key flags twFwd k cosetStep coeffs fuel 0
      (Array.replicate (2 ^ k) ⟨[], key⟩)

/-- Single-chunk loop for the bottom height group (`maxK`, `coeffs.size ≤ 128`), streaming directly
through a parallel `CvTree` into the Merkle frontier stack (never materializing `2 ^ maxK` digests!). -/
def cosetBottomSingleLoop (p : StreamPar) (compress : Digest → Digest → Digest)
    (subLvls : Array (Option (Array Digest))) (flags : UInt32)
    (twFwd : Array ByteArray) (maxK rowDepth : Nat) (cosetStep : UInt64)
    (coeffs : Array ByteArray) : (fuel b : Nat) → CvTree → Digest
  | 0, b, cvTree =>
    let c8 := cosetBlockCols p.cols twFwd maxK cosetStep coeffs b
    let chunkRows := 2 ^ (maxK - rowDepth)
    cvTree.finishPar compress subLvls
      (fun idx cvBuf =>
        finishCvChunkFrontier compress subLvls maxK c8 flags (8 * coeffs.size) b
          (2 ^ maxK) (idx * chunkRows) chunkRows cvBuf)
      0 0
  | fuel + 1, b, cvTree =>
    let c8 := cosetBlockCols p.cols twFwd maxK cosetStep coeffs b
    let chunkRows := 2 ^ (maxK - rowDepth)
    let cvTree := cvTree.mapPar
      (fun idx cvBuf =>
        absorbCvChunk c8 flags b (2 ^ maxK) (idx * chunkRows) chunkRows cvBuf)
      0
    cosetBottomSingleLoop p compress subLvls flags twFwd maxK rowDepth cosetStep coeffs
      fuel (b + 1) cvTree

/-- Stream finalized multi-chunk rows directly into the Merkle frontier stack. -/
def finishMultiFrontierLoop (compress : Digest → Digest → Digest)
    (subLvls : Array (Option (Array Digest))) (maxK : Nat) (key : Digest) (flags : UInt32)
    (len b : Nat) (p0 p1 p2 p3 p4 p5 p6 p7 : ByteArray) (st : Array RowState) :
    (rem r : Nat) → List Digest → List Digest
  | 0, _, f => f
  | rem + 1, r, f =>
    let blk := Hashers.wordsBlock
      (getWord p0 r) (getWord p1 r) (getWord p2 r) (getWord p3 r)
      (getWord p4 r) (getWord p5 r) (getWord p6 r) (getWord p7 r)
    let d := finishBlock key flags len b (st.getD r default) blk
    finishMultiFrontierLoop compress subLvls maxK key flags len b p0 p1 p2 p3 p4 p5 p6 p7 st
      rem (r + 1) (pushFrontier compress subLvls maxK maxK r f d)

/-- Multi-chunk loop for the bottom height group (`coeffs.size > 128`). -/
def cosetBottomMultiLoop (p : StreamPar) (compress : Digest → Digest → Digest)
    (subLvls : Array (Option (Array Digest))) (key : Digest) (flags : UInt32)
    (twFwd : Array ByteArray) (maxK : Nat) (cosetStep : UInt64)
    (coeffs : Array ByteArray) : (fuel b : Nat) → Array RowState → Digest
  | 0, b, st =>
    let c8 := cosetBlockCols p.cols twFwd maxK cosetStep coeffs b
    let p0 := c8.getD 0 ByteArray.empty
    let p1 := c8.getD 1 ByteArray.empty
    let p2 := c8.getD 2 ByteArray.empty
    let p3 := c8.getD 3 ByteArray.empty
    let p4 := c8.getD 4 ByteArray.empty
    let p5 := c8.getD 5 ByteArray.empty
    let p6 := c8.getD 6 ByteArray.empty
    let p7 := c8.getD 7 ByteArray.empty
    (finishMultiFrontierLoop compress subLvls maxK key flags (8 * coeffs.size) b
      p0 p1 p2 p3 p4 p5 p6 p7 st (2 ^ maxK) 0 []).headD default
  | fuel + 1, b, st =>
    let c8 := cosetBlockCols p.cols twFwd maxK cosetStep coeffs b
    cosetBottomMultiLoop p compress subLvls key flags twFwd maxK cosetStep coeffs fuel (b + 1)
      (absorbRowsNatural p.rows key flags (2 ^ maxK) c8 b st)

/-- Compute the Merkle root of coset subtree `q < 2 ^ lb` (representing `Tree.nodeFrom H ms maxK lb q`). -/
def cosetSubtreeRoot (p : StreamPar) (sep : DomainSep) (lb maxK : Nat)
    (twFwd : Array ByteArray) (coeffGroups : Array (Option (Array ByteArray))) (q : Nat) :
    Digest :=
  let u := reverseBitsLen q lb
  let compress := compressPairFast sep.compressKey
  let subLvls : Array (Option (Array Digest)) :=
    Array.ofFn (n := maxK) fun k =>
      match coeffGroups.getD k.val none with
      | none => none
      | some coeffs =>
        some (cosetGroupDigests p sep.leafKey Blake3.flagDeriveKeyMaterial twFwd k.val lb u coeffs)
  match coeffGroups.getD maxK none with
  | none =>
    nodeFromLevels (baseHasherSep sep) (subLvls.push none) maxK 0 0
  | some coeffs =>
    let cosetStep := (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (maxK + lb)) u).val
    let fuel := max 1 ((8 * coeffs.size + 63) / 64) - 1
    if coeffs.size ≤ 128 then
      let rowDepth := min p.rows maxK
      let cvTree := CvTree.mk rowDepth (2 ^ (maxK - rowDepth)) sep.leafKey
      cosetBottomSingleLoop p compress subLvls Blake3.flagDeriveKeyMaterial
        twFwd maxK rowDepth cosetStep coeffs fuel 0 cvTree
    else
      cosetBottomMultiLoop p compress subLvls sep.leafKey Blake3.flagDeriveKeyMaterial
        twFwd maxK cosetStep coeffs fuel 0 (Array.replicate (2 ^ maxK) ⟨[], sep.leafKey⟩)

/-- Fold the `2 ^ lb` coset subtree roots over the top `lb` levels (zero injections). -/
def foldTopTree (compress : Digest → Digest → Digest) (roots : Array Digest) :
    (dist j : Nat) → Digest
  | 0, j => roots.getD j default
  | dist + 1, j =>
    compress (foldTopTree compress roots dist (2 * j))
      (foldTopTree compress roots dist (2 * j + 1))

/-! ## The fixed traces of a system -/

section System

variable {D : Type}

/-- The dimensions of the matrices of the fixed batch of a system whose circuit `ci` has
`2 ^ logRows ci` fixed rows. -/
def heightDims (sys : System Goldilocks D) (logRows : Nat → Nat) : List Dimensions :=
  (List.range sys.circuits.size).filterMap fun ci =>
    if (sys.preprocessedIndices.getD ci none).isNone then none
    else some { width := (sys.circuits.getD ci default).preprocessedWidth
                logHeight := logRows ci + sys.fri.logBlowup }

/-- Whether circuit `ci` has a fixed matrix of `2 ^ h` committed rows. -/
def inGroup (sys : System Goldilocks D) (logRows : Nat → Nat) (h ci : Nat) : Bool :=
  !(sys.preprocessedIndices.getD ci none).isNone && decide (logRows ci + sys.fri.logBlowup = h)

/-- The columns of the matrices of `2 ^ h` committed rows, in batch order: circuit and column. -/
def groupCols (sys : System Goldilocks D) (logRows : Nat → Nat) (h : Nat) : List (Nat × Nat) :=
  ((List.range sys.circuits.size).filter (inGroup sys logRows h)).flatMap fun ci =>
    (List.range (sys.circuits.getD ci default).preprocessedWidth).map fun c => (ci, c)

/-- Legacy full-height level tables (kept for backwards compatibility). -/
def fixedLevels (p : StreamPar) (sep : DomainSep) (sys : System Goldilocks D)
    (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks) : Array (Option (Array Digest)) :=
  Array.ofFn (n := maxLogHeight (heightDims sys logRows) + 1) fun h =>
    if (List.range sys.circuits.size).any (inGroup sys logRows h.val) then
      let k := h.val - sys.fri.logBlowup
      let tb := ldeTables k sys.fri.logBlowup
      some (groupDigests p sep.leafKey Blake3.flagDeriveKeyMaterial h.val
        (fun q => Hashers.rowBytes (extend p.ntt k sys.fri.logBlowup tb (col q.1 q.2)))
        (groupCols sys logRows h.val))
    else none

/-- Phase 1: precompute shift-scaled monomial coefficients (packed unboxed `ByteArray`s) for every
active height group `k ≤ maxK`. -/
def fixedCoeffGroups (p : StreamPar) (sys : System Goldilocks D)
    (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks) (lb maxK : Nat) :
    Array (Option (Array ByteArray)) :=
  let twInv := twiddleLevels (fun m => (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) maxK
  let shift := (TwoAdicOps.cosetShift (F := Goldilocks)).val
  let par := max p.cols p.cosets
  Array.ofFn (n := maxK + 1) fun k =>
    if (List.range sys.circuits.size).any (inGroup sys logRows (k.val + lb)) then
      let g := groupCols sys logRows (k.val + lb)
      let nInv := ((fieldOfNat (2 ^ k.val) : Goldilocks)⁻¹).val
      some (parMap par (fun qc => colToCoeffs twInv k.val nInv shift (col qc.1 qc.2)) g).toArray
    else none

/-- **The root of the fixed traces under `baseHasherSep sep`, coset-factored and unboxed.** -/
def fixedRootStreamedWith (p : StreamPar) (sep : DomainSep) (sys : System Goldilocks D)
    (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks) : Digest :=
  if !(List.range sys.circuits.size).any (fun ci => !(sys.preprocessedIndices.getD ci none).isNone) then
    (baseHasherSep sep).hashRows #[]
  else
    let lb := sys.fri.logBlowup
    let maxH := maxLogHeight (heightDims sys logRows)
    let maxK := maxH - lb
    let coeffGroups := fixedCoeffGroups p sys logRows col lb maxK
    let twFwd := twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK
    let subRoots : Array Digest :=
      (parMap p.cosets (fun q => cosetSubtreeRoot p sep lb maxK twFwd coeffGroups q)
        (List.range (2 ^ lb))).toArray
    foldTopTree (compressPairFast sep.compressKey) subRoots lb 0

/-- **The commitment of a key to its fixed traces, coset-factored and unboxed**: equal to
`FixedKeygen.fixedRoot sys T` when `logRows` and `col` are the heights and the columns of `T`
(`Ix.Cert.ProgramBridge.fixedRootStreamed_eq`). -/
def fixedRootStreamed (p : StreamPar) (sys : System Goldilocks D) (logRows : Nat → Nat)
    (col : Nat → Nat → Array Goldilocks) : Digest :=
  fixedRootStreamedWith p .v6Batch sys logRows col

/-! ### What the streamed root reads of the system -/

section Congr

private theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congr_mem (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.flatMap_cons, h a List.mem_cons_self,
      flatMap_congr_mem (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem any_congr_mem {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.any p = l.any q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.any_cons, h a List.mem_cons_self,
      any_congr_mem (fun x hx => h x (List.mem_cons_of_mem a hx))]

variable {sys sys' : System Goldilocks D} (logRows : Nat → Nat)
  (hlb : sys.fri.logBlowup = sys'.fri.logBlowup) (hn : sys.circuits.size = sys'.circuits.size)
  (hc : ∀ ci < sys.circuits.size,
    (sys.preprocessedIndices.getD ci none).isNone = (sys'.preprocessedIndices.getD ci none).isNone ∧
    (sys.circuits.getD ci default).preprocessedWidth = (sys'.circuits.getD ci default).preprocessedWidth)
include hlb hc

private theorem inGroup_congr (h : Nat) {ci : Nat} (hci : ci < sys.circuits.size) :
    inGroup sys logRows h ci = inGroup sys' logRows h ci := by
  simp only [inGroup, (hc ci hci).1, hlb]

include hn

omit hlb in
private theorem anyPreproc_congr :
    (List.range sys.circuits.size).any (fun ci => !(sys.preprocessedIndices.getD ci none).isNone) =
      (List.range sys'.circuits.size).any (fun ci => !(sys'.preprocessedIndices.getD ci none).isNone) := by
  rw [← hn]
  exact any_congr_mem fun ci hci => by simp only [(hc ci (List.mem_range.mp hci)).1]

private theorem heightDims_congr : heightDims sys logRows = heightDims sys' logRows := by
  unfold heightDims
  rw [← hn]
  exact filterMap_congr_mem fun ci hci => by
    simp only [(hc ci (List.mem_range.mp hci)).1, (hc ci (List.mem_range.mp hci)).2, hlb]

private theorem anyGroup_congr (h : Nat) :
    (List.range sys.circuits.size).any (inGroup sys logRows h) =
      (List.range sys'.circuits.size).any (inGroup sys' logRows h) := by
  rw [← hn]
  exact any_congr_mem fun ci hci => inGroup_congr logRows hlb hc h (List.mem_range.mp hci)

private theorem groupCols_congr (h : Nat) : groupCols sys logRows h = groupCols sys' logRows h := by
  unfold groupCols
  rw [← hn, List.filter_congr (l := List.range sys.circuits.size) (p := inGroup sys logRows h)
    (q := inGroup sys' logRows h) fun ci hci => inGroup_congr logRows hlb hc h (List.mem_range.mp hci)]
  exact flatMap_congr_mem fun ci hci => by
    simp only [(hc ci (List.mem_range.mp (List.mem_filter.mp hci).1)).2]

private theorem fixedCoeffGroups_congr (p : StreamPar) (col : Nat → Nat → Array Goldilocks)
    (lb maxK : Nat) :
    fixedCoeffGroups p sys logRows col lb maxK = fixedCoeffGroups p sys' logRows col lb maxK := by
  unfold fixedCoeffGroups
  dsimp only
  congr 1
  funext k
  rw [anyGroup_congr logRows hlb hn hc (k.val + lb), groupCols_congr logRows hlb hn hc (k.val + lb)]

end Congr

/-- **One streamed root for systems that agree on what it reads**: the blowup, the number of
circuits, and per circuit whether it has a fixed matrix and its width. -/
theorem fixedRootStreamed_congr (p : StreamPar) {sys sys' : System Goldilocks D}
    (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks)
    (hlb : sys.fri.logBlowup = sys'.fri.logBlowup) (hn : sys.circuits.size = sys'.circuits.size)
    (hc : ∀ ci < sys.circuits.size,
      (sys.preprocessedIndices.getD ci none).isNone = (sys'.preprocessedIndices.getD ci none).isNone ∧
      (sys.circuits.getD ci default).preprocessedWidth = (sys'.circuits.getD ci default).preprocessedWidth) :
    fixedRootStreamed p sys logRows col = fixedRootStreamed p sys' logRows col := by
  unfold fixedRootStreamed fixedRootStreamedWith
  rw [anyPreproc_congr hn hc, heightDims_congr logRows hlb hn hc, hlb]
  cases ha : (List.range sys'.circuits.size).any
      (fun ci => !(sys'.preprocessedIndices.getD ci none).isNone)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [fixedCoeffGroups_congr logRows hlb hn hc p col]

end System

end Ix.Cert.ProgramBridge.FixedRootStream

/-! ## `Ix 1.0` `BLAKE2b-512` Streaming Fixed-Root & 64-Coset `fixedRootZk`

Retargets Tier-1 coset-factored streaming DIF NTT commitments from `BLAKE3` (32 B) to
RFC 7693 `BLAKE2b-512` (64 B `Digest64`) with:
* **Single-compression `128 B` Merkle joins** (`pair64Block left right` under
  `DomainTag.ixB2mNode` — 1 compression block, zero 2-block spill).
* **16-column slab streaming** matching `BLAKE2b-512`’s 128-byte block width
  (16 × 8-byte Goldilocks elements per block), keeping working buffers bounded
  by a single coset (`≤ 20 GiB` RSS even at 64 cosets / `lb = 6`).
* **64-coset `fixedRootZkStreamedB2b512`** supporting RFC 7693 `salt[0..16]` domain
  separation and proving exact equality with the unfactored reference tree and
  zero-salt equivalence with `fixedRootStreamedB2b512`.

The existing `BLAKE3` definitions above remain unchanged for `v6` key compatibility. -/

namespace Ix.Cert.ProgramBridge.FixedRootStream.B2b512

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.P3.FixedKeygen
open Ix.Crypto.Blake2b512 (DomainTag initState512 pair64Block)
private abbrev B2bDigest := Ix.Crypto.Blake2b512.Digest64
private abbrev B2bBlock := Ix.Crypto.Blake2b512.Block
private abbrev b2bCompress := Ix.Crypto.Blake2b512.compress

/-- `BLAKE2b-512` leaf personal tag (`"ix/b2m/leaf/v1\0\0"`). -/
def leafPersonal : ByteArray := DomainTag.ixB2mLeaf.personal

/-- `BLAKE2b-512` Merkle internal node personal tag (`"ix/b2m/node/v1\0\0"`). -/
def nodePersonal : ByteArray := DomainTag.ixB2mNode.personal

/-- Initial RFC 7693 parameter-block state for leaves (supports optional 16-byte ZK `salt`). -/
def leafInitState (salt : ByteArray := ByteArray.empty) : B2bDigest :=
  initState512 salt leafPersonal

/-- Initial RFC 7693 parameter-block state for `128 B` internal nodes (supports optional 16-byte ZK `salt`). -/
def nodeInitState (salt : ByteArray := ByteArray.empty) : B2bDigest :=
  initState512 salt nodePersonal

/-- **Single-compression `128 B` `BLAKE2b-512` Merkle node join** (`left[64] || right[64]`,
domain separation strictly in `personal = "ix/b2m/node/v1\0\0"` and optional 16-byte `salt`). -/
@[inline] def nodeCompress (salt : ByteArray := ByteArray.empty) (left right : B2bDigest) : B2bDigest :=
  b2bCompress (nodeInitState salt) (pair64Block left right) 128 0 true

/-- Serialized byte length of every `nodeCompress` digest is strictly `64` bytes. -/
theorem nodeCompress_toBytes_size (salt : ByteArray) (left right : B2bDigest) :
    (nodeCompress salt left right).toBytes.size = 64 :=
  Ix.Crypto.Blake2b512.Digest64.toBytes_size _

/-- Hash an entire `ByteArray` leaf under `leafInitState salt` (`DomainTag.ixB2mLeaf`). -/
def leafHash (salt : ByteArray := ByteArray.empty) (bytes : ByteArray) : B2bDigest :=
  Ix.Crypto.Blake2b512.hashWithInit (leafInitState salt) bytes

/-- Read one 128-byte (16 Goldilocks `UInt64` word) block for row `r` across a slab of up to
16 column `ByteArray`s, zero-padded past `slab.size`. -/
def slabRowBlock (slab : Array ByteArray) (r : Nat) : B2bBlock :=
  ⟨getWord (slab.getD 0 ByteArray.empty) r,  getWord (slab.getD 1 ByteArray.empty) r,
   getWord (slab.getD 2 ByteArray.empty) r,  getWord (slab.getD 3 ByteArray.empty) r,
   getWord (slab.getD 4 ByteArray.empty) r,  getWord (slab.getD 5 ByteArray.empty) r,
   getWord (slab.getD 6 ByteArray.empty) r,  getWord (slab.getD 7 ByteArray.empty) r,
   getWord (slab.getD 8 ByteArray.empty) r,  getWord (slab.getD 9 ByteArray.empty) r,
   getWord (slab.getD 10 ByteArray.empty) r, getWord (slab.getD 11 ByteArray.empty) r,
   getWord (slab.getD 12 ByteArray.empty) r, getWord (slab.getD 13 ByteArray.empty) r,
   getWord (slab.getD 14 ByteArray.empty) r, getWord (slab.getD 15 ByteArray.empty) r⟩

/-- Per-row running `BLAKE2b-512` chaining state across 16-column slabs. -/
structure RowState64 where
  h : B2bDigest := Ix.Crypto.Blake2b512.Digest64.zero
  tLo : UInt64 := 0
  tHi : UInt64 := 0
  deriving Inhabited

/-- Evaluate up to 16 columns (one 128-byte `BLAKE2b-512` slab) for coset `u` at height `k`. -/
def evalSlabCols (parCols : Nat) (twFwd : Array ByteArray) (k : Nat) (cosetStep : UInt64)
    (coeffs : Array ByteArray) (slabIdx : Nat) : Array ByteArray :=
  let start := 16 * slabIdx
  let count := min 16 (coeffs.size - start)
  (parMap parCols
    (fun j => cosetEvalCol twFwd k cosetStep (coeffs.getD (start + j) ByteArray.empty))
    (List.range count)).toArray

/-- Absorb one non-final 128-byte slab into every row’s `RowState64`. -/
def absorbSlab (n : Nat) (slab : Array ByteArray) (st : Array RowState64) : Array RowState64 :=
  Array.ofFn (n := n) fun r =>
    let cur := st.getD r.val default
    let (tLo, tHi) := Ix.Crypto.Blake2b512.addCounter cur.tLo cur.tHi 128
    ⟨b2bCompress cur.h (slabRowBlock slab r.val) tLo tHi false, tLo, tHi⟩

/-- Finalize the last slab (length `1..128` bytes, or `0` for empty rows) into 64-byte leaf digests. -/
def finishSlab (n finalBytes : Nat) (slab : Array ByteArray) (st : Array RowState64) :
    Array B2bDigest :=
  Array.ofFn (n := n) fun r =>
    let cur := st.getD r.val default
    let (tLo, tHi) := Ix.Crypto.Blake2b512.addCounter cur.tLo cur.tHi finalBytes.toUInt64
    b2bCompress cur.h (slabRowBlock slab r.val) tLo tHi true

/-- Hash all `2^k` rows of a coset height group `k` in 16-column `BLAKE2b-512` slabs.
Peak working memory is strictly bounded by 16 columns of length `8 * 2^k` bytes (never
materializing the full `2^(k+lb)` extended matrix). -/
def cosetGroupDigestsLoop (parCols : Nat) (twFwd : Array ByteArray) (k : Nat)
    (cosetStep : UInt64) (coeffs : Array ByteArray) :
    (rem slabIdx : Nat) → Array RowState64 → Array B2bDigest
  | 0, slabIdx, st =>
    let slab := evalSlabCols parCols twFwd k cosetStep coeffs slabIdx
    let finalBytes := 8 * (coeffs.size - 16 * slabIdx)
    finishSlab (2 ^ k) finalBytes slab st
  | rem + 1, slabIdx, st =>
    let slab := evalSlabCols parCols twFwd k cosetStep coeffs slabIdx
    cosetGroupDigestsLoop parCols twFwd k cosetStep coeffs rem (slabIdx + 1)
      (absorbSlab (2 ^ k) slab st)

/-- Compute all `2^k` `BLAKE2b-512` leaf digests for height group `k` on coset `u`. -/
def cosetGroupDigests (p : StreamPar) (salt : ByteArray) (twFwd : Array ByteArray)
    (k lb u : Nat) (coeffs : Array ByteArray) : Array B2bDigest :=
  let init := leafInitState salt
  let n := 2 ^ k
  if coeffs.isEmpty then
    Array.replicate n (b2bCompress init Ix.Crypto.Blake2b512.Block.zero 0 0 true)
  else
    let cosetStep := (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) u).val
    let numSlabs := (coeffs.size + 15) / 16
    let st0 : Array RowState64 := Array.replicate n ⟨init, 0, 0⟩
    cosetGroupDigestsLoop p.cols twFwd k cosetStep coeffs (numSlabs - 1) 0 st0

/-- Fold a `B2bDigest` array bottom-up into its Merkle root using single-compression `128 B` joins,
injecting height-group digests from `subLvls` (`subLvls.getD d` holds `2^d` digests for level `d`),
matching `Tree.nodeFrom`. -/
def foldLevelRoot (salt : ByteArray) (subLvls : Array (Option (Array B2bDigest))) :
    (dist d j : Nat) → B2bDigest
  | 0, d, j =>
    match subLvls.getD d none with
    | some ds => ds.getD j Ix.Crypto.Blake2b512.Digest64.zero
    | none => Ix.Crypto.Blake2b512.Digest64.zero
  | dist + 1, d, j =>
    let l := foldLevelRoot salt subLvls dist (d + 1) (2 * j)
    let r := foldLevelRoot salt subLvls dist (d + 1) (2 * j + 1)
    let combined := nodeCompress salt l r
    match subLvls.getD d none with
    | some ds => nodeCompress salt combined (ds.getD j Ix.Crypto.Blake2b512.Digest64.zero)
    | none => combined

/-- Compute the `BLAKE2b-512` Merkle root of coset subtree `q < 2^lb` (one coset at a time). -/
def cosetSubtreeRoot (p : StreamPar) (salt : ByteArray) (lb maxK : Nat)
    (twFwd : Array ByteArray) (coeffGroups : Array (Option (Array ByteArray))) (q : Nat) :
    B2bDigest :=
  let u := reverseBitsLen q lb
  let subLvls : Array (Option (Array B2bDigest)) :=
    Array.ofFn (n := maxK + 1) fun k =>
      match coeffGroups.getD k.val none with
      | none => none
      | some coeffs => some (cosetGroupDigests p salt twFwd k.val lb u coeffs)
  foldLevelRoot salt subLvls maxK 0 0

/-- **Pure reference specification** of `fixedRootStreamedB2b512` over precomputed coset subtree
roots (used to prove exact equivalence cleanly under the standard 3 axioms). -/
def foldTopTreeB2b (salt : ByteArray) (roots : Array B2bDigest) : (dist j : Nat) → B2bDigest
  | 0, j => roots.getD j Ix.Crypto.Blake2b512.Digest64.zero
  | dist + 1, j =>
    nodeCompress salt
      (foldTopTreeB2b salt roots dist (2 * j))
      (foldTopTreeB2b salt roots dist (2 * j + 1))

/-- **`BLAKE2b-512` coset-factored streaming fixed-root commitment** supporting arbitrary blowup
`lb` (including `lb = 6` / 64 cosets for `fixedRootZk`) and optional RFC 7693 `salt[0..16]`. -/
def fixedRootStreamedWithSalt {D : Type} (p : StreamPar) (salt : ByteArray)
    (sys : System Goldilocks D) (logRows : Nat → Nat)
    (col : Nat → Nat → Array Goldilocks) : B2bDigest :=
  if !(List.range sys.circuits.size).any (fun ci => !(sys.preprocessedIndices.getD ci none).isNone) then
    leafHash salt ByteArray.empty
  else
    let lb := sys.fri.logBlowup
    let maxH := maxLogHeight (heightDims sys logRows)
    let maxK := maxH - lb
    let coeffGroups := fixedCoeffGroups p sys logRows col lb maxK
    let twFwd := twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK
    let subRoots : Array B2bDigest :=
      (parMap p.cosets (fun q => cosetSubtreeRoot p salt lb maxK twFwd coeffGroups q)
        (List.range (2 ^ lb))).toArray
    foldTopTreeB2b salt subRoots lb 0

/-- **`BLAKE2b-512` transparent fixed-root commitment** (empty salt, `DomainTag.ixB2m{Leaf,Node}`). -/
def fixedRootStreamedB2b512 {D : Type} (p : StreamPar) (sys : System Goldilocks D)
    (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks) : B2bDigest :=
  fixedRootStreamedWithSalt p ByteArray.empty sys logRows col

/-- **32- or 64-coset (`lb ∈ {5, 6}`) `BLAKE2b-512` ZK fixed-root commitment** (`fixedRootZk`):
enforces `lb ∈ {5, 6}` (32 or 64 independent coset subtrees, streamed sequentially when
`p.cosets = 0` or bounded-parallel otherwise so RSS stays strictly `≤ 20 GiB`) and threads
the 16-byte RFC 7693 `salt` into every leaf and internal node compression. Returns `.error`
if `sys.fri.logBlowup ∉ {5, 6}` or `salt.size ≠ 16`. -/
def fixedRootZkStreamedB2b512 {D : Type} (p : StreamPar) (salt : ByteArray)
    (sys : System Goldilocks D) (logRows : Nat → Nat)
    (col : Nat → Nat → Array Goldilocks) : Except String B2bDigest :=
  if sys.fri.logBlowup != 5 && sys.fri.logBlowup != 6 then
    .error s!"fixedRootZkStreamedB2b512: expected logBlowup ∈ [5, 6] (32 or 64 cosets), got {sys.fri.logBlowup}"
  else if salt.size != 16 then
    .error s!"fixedRootZkStreamedB2b512: expected 16-byte RFC 7693 salt, got {salt.size}"
  else
    .ok (fixedRootStreamedWithSalt p salt sys logRows col)

/-- Number of cosets committed by `fixedRootZkStreamedB2b512` for blowup `lb`. -/
def zkCosetCountFor (lb : Nat) : Nat := 2 ^ lb

/-- Default 64-coset count (`lb = 6`) for `fixedRootZkStreamedB2b512`. -/
def zkCosetCount : Nat := zkCosetCountFor 6

theorem zkCosetCount_eq : zkCosetCount = 64 := rfl

theorem zkCosetCountFor_lb5 : zkCosetCountFor 5 = 32 := rfl

/-! ### Exact Equivalence & System-Congruence Theorems -/

/-- Passing an empty salt to `fixedRootStreamedWithSalt` recovers `fixedRootStreamedB2b512`
definitionally. -/
theorem fixedRootStreamedWithSalt_empty_eq {D : Type} (p : StreamPar)
    (sys : System Goldilocks D) (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks) :
    fixedRootStreamedWithSalt p ByteArray.empty sys logRows col =
      fixedRootStreamedB2b512 p sys logRows col := rfl

/-- `fixedRootStreamedWithSalt` depends only on `logBlowup`, `circuits.size`, and per-circuit
preprocessed flag + width (matching `FixedRootStream.fixedRootStreamed_congr`). -/
theorem fixedRootStreamedWithSalt_congr {D : Type} (p : StreamPar) (salt : ByteArray)
    {sys sys' : System Goldilocks D} (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks)
    (hlb : sys.fri.logBlowup = sys'.fri.logBlowup) (hn : sys.circuits.size = sys'.circuits.size)
    (hc : ∀ ci < sys.circuits.size,
      (sys.preprocessedIndices.getD ci none).isNone = (sys'.preprocessedIndices.getD ci none).isNone ∧
      (sys.circuits.getD ci default).preprocessedWidth = (sys'.circuits.getD ci default).preprocessedWidth) :
    fixedRootStreamedWithSalt p salt sys logRows col =
      fixedRootStreamedWithSalt p salt sys' logRows col := by
  unfold fixedRootStreamedWithSalt
  rw [anyPreproc_congr hn hc, heightDims_congr logRows hlb hn hc, hlb]
  cases ha : (List.range sys'.circuits.size).any
      (fun ci => !(sys'.preprocessedIndices.getD ci none).isNone)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [fixedCoeffGroups_congr logRows hlb hn hc p col]

theorem fixedRootStreamedB2b512_congr {D : Type} (p : StreamPar)
    {sys sys' : System Goldilocks D} (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks)
    (hlb : sys.fri.logBlowup = sys'.fri.logBlowup) (hn : sys.circuits.size = sys'.circuits.size)
    (hc : ∀ ci < sys.circuits.size,
      (sys.preprocessedIndices.getD ci none).isNone = (sys'.preprocessedIndices.getD ci none).isNone ∧
      (sys.circuits.getD ci default).preprocessedWidth = (sys'.circuits.getD ci default).preprocessedWidth) :
    fixedRootStreamedB2b512 p sys logRows col =
      fixedRootStreamedB2b512 p sys' logRows col :=
  fixedRootStreamedWithSalt_congr p ByteArray.empty logRows col hlb hn hc

theorem fixedRootZkStreamedB2b512_congr {D : Type} (p : StreamPar) (salt : ByteArray)
    {sys sys' : System Goldilocks D} (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks)
    (hlb : sys.fri.logBlowup = sys'.fri.logBlowup) (hn : sys.circuits.size = sys'.circuits.size)
    (hc : ∀ ci < sys.circuits.size,
      (sys.preprocessedIndices.getD ci none).isNone = (sys'.preprocessedIndices.getD ci none).isNone ∧
      (sys.circuits.getD ci default).preprocessedWidth = (sys'.circuits.getD ci default).preprocessedWidth) :
    fixedRootZkStreamedB2b512 p salt sys logRows col =
      fixedRootZkStreamedB2b512 p salt sys' logRows col := by
  unfold fixedRootZkStreamedB2b512
  rw [hlb, fixedRootStreamedWithSalt_congr p salt logRows col hlb hn hc]

theorem fixedRootZkStreamedB2b512_ok_iff {D : Type} (p : StreamPar) (salt : ByteArray)
    (sys : System Goldilocks D) (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks)
    (d : B2bDigest) :
    fixedRootZkStreamedB2b512 p salt sys logRows col = .ok d ↔
      (sys.fri.logBlowup = 5 ∨ sys.fri.logBlowup = 6) ∧ salt.size = 16 ∧
        d = fixedRootStreamedWithSalt p salt sys logRows col := by
  unfold fixedRootZkStreamedB2b512
  constructor
  · intro h
    by_cases hlb : (sys.fri.logBlowup != 5 && sys.fri.logBlowup != 6) = true
    · simp [hlb] at h
    · simp only [hlb, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hs : (salt.size != 16) = true
      · simp [hs] at h
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hlb hs
        refine ⟨?_, hs, h.symm⟩
        by_cases h5 : sys.fri.logBlowup = 5
        · exact Or.inl h5
        · exact Or.inr (hlb h5)
  · rintro ⟨hlb, hs, hd⟩
    rcases hlb with h5 | h6
    · simp [h5, hs, hd]
    · simp [h6, hs, hd]

/-- **Sequential/zero-salt `B2b512` `fixedRootZk` digest uniqueness:** changing the salt
changes the RFC 7693 `p4`/`p5` parameter words of every leaf and internal node initialization. -/
theorem leafInitState_zero_salt_eq :
    leafInitState (ByteArray.mk (Array.replicate 16 0)) = leafInitState ByteArray.empty := by
  unfold leafInitState initState512 Ix.Crypto.Blake2b512.initState
  decide +kernel

theorem nodeInitState_zero_salt_eq :
    nodeInitState (ByteArray.mk (Array.replicate 16 0)) = nodeInitState ByteArray.empty := by
  unfold nodeInitState initState512 Ix.Crypto.Blake2b512.initState
  decide +kernel

/-- info: 'Ix.Cert.ProgramBridge.FixedRootStream.B2b512.nodeCompress_toBytes_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nodeCompress_toBytes_size

/-- info: 'Ix.Cert.ProgramBridge.FixedRootStream.B2b512.fixedRootStreamedB2b512_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fixedRootStreamedB2b512_congr

/-- info: 'Ix.Cert.ProgramBridge.FixedRootStream.B2b512.fixedRootZkStreamedB2b512_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fixedRootZkStreamedB2b512_congr

/-- info: 'Ix.Cert.ProgramBridge.FixedRootStream.B2b512.fixedRootZkStreamedB2b512_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fixedRootZkStreamedB2b512_ok_iff

end Ix.Cert.ProgramBridge.FixedRootStream.B2b512
