import CertiFriP3.FixedKeygen

set_option autoImplicit false

/-! # The fixed-trace root of a key, column by column (definitions)

`CertiFri.P3.FixedKeygen.fixedRoot sys T` is the Merkle root of the low-degree extensions of the
fixed columns of a key. As written it holds every extended column of a circuit at once
(`fixedMatrix`), as arrays of boxed field elements: for a `lean-tiling2-v1` outer key (one circuit of
`105` fixed columns and `2 ^ 28` committed rows) that is several hundred gigabytes.

`fixedRootStreamed` computes the same digest holding eight extended columns at a time:

* the leaves of a height group are hashed block by block. One 64-byte BLAKE3 block is eight field
  elements, so the columns `8 b` to `8 b + 7` of the group are extended (`cosetLde`, the function
  `fixedMatrix` uses, on the same tables), packed (`Hashers.rowBytes`, eight bytes an element), and
  absorbed into one hashing state per row (`RowState`: the chaining value of the open chunk and the
  stack of finished chunks), then dropped (`groupLoop`);
* the tree is CertiFRI's `Tree.nodeFrom`, reading the leaf and injection digests from the tables
  computed that way (`nodeFromLevels`).

Parallelism is by pure tasks only (`Task.spawn`, settings `StreamPar`): several columns are extended at a time
(`parMap`), the rows are absorbed in ranges (`parRange`), and the transform of a column splits into
tasks (`nttGoPar`).

This file has the definitions only, so that a runner can import it without the proofs. The equality
`fixedRootStreamed p sys (fixedLog T) col = fixedRoot sys T` is
`Ix.Cert.ProgramBridge.fixedRootStreamed_eq` (`Ix/Cert/ProgramBridge/OuterTiling2FixedRoot.lean`),
for every setting `p` of the parallelism, about these definitions. -/

namespace Ix.Cert.ProgramBridge.FixedRootStream

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Merkle CertiFri.P3.FixedKeygen
open CertiFri.P3.Blake3 (Block)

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

/-- `a`, as an array of its own. `Array.ofFn` calls its function as a closure, and each call bumps
the reference count of every array the closure holds; when tasks read one table that count is
one word they all write. A task reads its tables through `ownCopy`, whose count is its own. -/
@[noinline] def ownCopy (a : Array α) : Array α := a.map id

end Par

/-- The three settings of the pure-task parallelism; the digest does not depend on them. -/
structure StreamPar where
  /-- `cols + 1` columns are extended at a time. -/
  cols : Nat := 0
  /-- The rows are hashed in `2 ^ rows` ranges. -/
  rows : Nat := 0
  /-- The transform of a column splits into two tasks down to `ntt` levels. -/
  ntt : Nat := 0

/-! ## The transform, its two halves as tasks -/

section Ntt

variable {F : Type} [FieldOps F]

/-- `FixedKeygen.nttGo`, the transforms of the even and of the odd entries as two tasks down to
`depth` levels. Every task reads the table `tw` through a copy of its own (`ownCopy`). -/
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

/-- `FixedKeygen.cosetLde` with both transforms by `nttGoPar`, the table `shiftPows` read through
a copy of the caller's own. -/
def cosetLdePar (depth k lb : Nat) (twInv twFwd shiftPows : Array F) (nInv : F) (v : Array F) :
    Array F :=
  let c := nttGoPar twInv depth k 1 v
  let sp := ownCopy shiftPows
  nttGoPar twFwd depth (k + lb) 1 (Array.ofFn (n := 2 ^ (k + lb)) fun i =>
    if i.val < 2 ^ k then nInv * c.getD i.val 0 * sp.getD i.val 0 else 0)

end Ntt

/-! ## BLAKE3 block by block -/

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
        (Blake3.compress s.cv m (b / 16).toUInt64 64 (flags ||| Blake3.flagChunkEnd)) (b / 16 + 1)
      cv := key }
  else
    { stack := s.stack
      cv := Blake3.compress s.cv m (b / 16).toUInt64 64
        (flags ||| if b % 16 = 0 then Blake3.flagChunkStart else 0) }

/-- Absorb the last block `b` of a message of `len` bytes: its digest. -/
def finishBlock (key : Digest) (flags : UInt32) (len b : Nat) (s : RowState) (m : Block) :
    Digest :=
  (Blake3.finishNodeWith key flags s.stack
    { cv := s.cv, block := m, counter := (b / 16).toUInt64,
      blockLen := (len - 64 * b).toUInt32,
      flags := flags ||| if b % 16 = 0 then Blake3.flagChunkStart ||| Blake3.flagChunkEnd
        else Blake3.flagChunkEnd }).rootDigest

/-! ## One height group -/

/-- The block of row `r` of eight packed columns (`Hashers.rowBytes`): the two halves of the
word of each column. -/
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
    cv := Blake3.compress s.cv m (b / 16).toUInt64 64
      (flags ||| if b % 16 = 0 then Blake3.flagChunkStart else 0) }

/-- The states of the `2 ^ h` rows after block `b` of the packed columns `c8`, which is not the
last block: `absorbBlock` on every row, row `j` reading entry `reverseBitsLen j h`. The eight
columns are bound outside the function of a row, and a block that ends no chunk goes through
`absorbMid`, so that the loop of a range of rows writes no reference count shared between
tasks. -/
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

/-- The digests of the `2 ^ h` rows from their states before the last block `b`, of the packed
columns `c8`, of a message of `len` bytes: `finishBlock` on every row. -/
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

/-- The digests of the `2 ^ h` rows of a group of columns `g`, from the states `st` of the rows
before block `b`, with `fuel` blocks to absorb before the last. Row `j` reads entry
`reverseBitsLen j h` of every column. -/
def groupLoop (p : StreamPar) (key : Digest) (flags : UInt32) (h : Nat)
    (pk : Nat × Nat → ByteArray) (g : List (Nat × Nat)) :
    (fuel b : Nat) → Array RowState → Array Digest
  | 0, b, st =>
    finishRows p.rows key flags h (8 * g.length) (blockCols p.cols pk g b) b st
  | fuel + 1, b, st =>
    groupLoop p key flags h pk g fuel (b + 1)
      (absorbRows p.rows key flags h (blockCols p.cols pk g b) b st)

/-- **The digests of the rows of a height group**: entry `j` is the keyed BLAKE3 digest
(`Blake3.hashBlocksWith key flags`) of the row made of entry `reverseBitsLen j h` of every
column of `g`, eight bytes an element. -/
def groupDigests (p : StreamPar) (key : Digest) (flags : UInt32) (h : Nat)
    (pk : Nat × Nat → ByteArray) (g : List (Nat × Nat)) : Array Digest :=
  groupLoop p key flags h pk g (max 1 ((8 * g.length + 63) / 64) - 1) 0
    (Array.replicate (2 ^ h) ⟨[], key⟩)

/-! ## The tree -/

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

/-! ## The fixed traces of a system -/

/-- The tables of `FixedKeygen.cosetLde` for `2 ^ k` rows and a blowup of `2 ^ lb`, as
`FixedKeygen.fixedMatrix` builds them. -/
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

/-- The digests of the rows of every height group of the fixed batch, under the leaf hash of
`baseHasherSep sep`; `col ci c` is column `c` of the fixed trace of circuit `ci`. -/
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

/-- **The root of the fixed traces under `baseHasherSep sep`, column by column.** -/
def fixedRootStreamedWith (p : StreamPar) (sep : DomainSep) (sys : System Goldilocks D)
    (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks) : Digest :=
  nodeFromLevels (baseHasherSep sep) (fixedLevels p sep sys logRows col)
    (maxLogHeight (heightDims sys logRows)) 0 0

/-- **The commitment of a key to its fixed traces, column by column**: equal to
`FixedKeygen.fixedRoot sys T` when `logRows` and `col` are the heights and the columns of `T`
(`Ix.Cert.ProgramBridge.fixedRootStreamed_eq`). -/
def fixedRootStreamed (p : StreamPar) (sys : System Goldilocks D) (logRows : Nat → Nat)
    (col : Nat → Nat → Array Goldilocks) : Digest :=
  fixedRootStreamedWith p .v6Batch sys logRows col

/-! ### What the streamed root reads of the system

Of `sys` the streamed root reads the blowup, the number of circuits and, per circuit, whether it
has a fixed matrix and its width. Two systems that agree on these (the three transparent hop-4
keys, which differ in their FRI parameters only) have one streamed root for the same columns. -/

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

private theorem fixedLevels_congr (p : StreamPar) (sep : DomainSep) (col : Nat → Nat → Array Goldilocks) :
    fixedLevels p sep sys logRows col = fixedLevels p sep sys' logRows col := by
  unfold fixedLevels
  rw [heightDims_congr logRows hlb hn hc]
  congr 1
  funext h
  rw [anyGroup_congr logRows hlb hn hc h.val, groupCols_congr logRows hlb hn hc h.val, hlb]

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
  rw [fixedLevels_congr logRows hlb hn hc p .v6Batch col, heightDims_congr logRows hlb hn hc]

end System

end Ix.Cert.ProgramBridge.FixedRootStream
