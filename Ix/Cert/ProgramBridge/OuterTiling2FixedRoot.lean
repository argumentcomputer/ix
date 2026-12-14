import Ix.Cert.ProgramBridge.OuterTiling2Fixed
import Ix.Cert.ProgramBridge.FixedRootStream
import CertiFriProofs.P3.EncodingInjective

set_option autoImplicit false

/-! # The fixed-trace root of a key, column by column: equal to `FixedKeygen.fixedRoot`

The hops of the shipped ladder take the hypothesis that the key's fixed-trace commitment is
`FixedKeygen.fixedRoot sys T`. Evaluated as written that is several hundred gigabytes for a
`lean-tiling2-v1` outer key. `FixedRootStream.fixedRootStreamed` computes the digest holding eight
extended columns at a time; here it is proved equal to `fixedRoot`, for every setting of its two
parallelism parameters, so that a checked run may evaluate the streamed function and conclude the
hypothesis as stated.

* `parMap_eq`, `parRange_eq`: the task helpers are `List.map` and `Array.ofFn`.
* `hashBlocksWith_eq_stream`: BLAKE3 (`Blake3.hashBlocksWith`, any length, so any number of
  chunks) is the fold of `absorbBlock` over the blocks before the last, then `finishBlock`.
* `nodeFromLevels_eq`: the tree read from tables of row digests is `Tree.nodeFrom`.
* `groupDigests_getD`: the digests of a height group.
* `fixedRootStreamed_eq`: the root. -/

namespace Ix.Cert.ProgramBridge

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Merkle CertiFri.P3.FixedKeygen
open CertiFri.P3.Blake3 (Block)
open Ix.Cert.ProgramBridge.FixedRootStream

namespace FixedRootStream

/-! ## Pure tasks -/

section Par

variable {α β : Type}

theorem parMapGo_eq (par : Nat) (f : α → β) :
    ∀ (fuel : Nat) (l : List α), l.length ≤ fuel → parMapGo par f fuel l = l.map f
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => rfl
  | fuel + 1, a :: l, h => by
    have hrec := parMapGo_eq par f fuel (l.drop par)
      (by simp only [List.length_drop, List.length_cons] at h ⊢; omega)
    have hget : ((a :: l.take par).map fun x => Task.spawn fun _ => f x).map Task.get =
        (a :: l.take par).map f := by
      rw [List.map_map]; rfl
    show ((a :: l.take par).map fun x => Task.spawn fun _ => f x).map Task.get ++
      parMapGo par f fuel (l.drop par) = (a :: l).map f
    rw [hget, hrec, List.map_cons, List.map_cons, List.cons_append, ← List.map_append,
      List.take_append_drop]

/-- `parMap` is `List.map`. -/
theorem parMap_eq (par : Nat) (f : α → β) (l : List α) : parMap par f l = l.map f :=
  parMapGo_eq par f l.length l (Nat.le_refl _)

/-- Pushing `g 0, …, g (n - 1)` in turn is `Array.ofFn g`. -/
theorem foldl_push_ofFn : ∀ {n : Nat} (g : Fin n → α) (c : Nat),
    Fin.foldl n (fun acc i => acc.push (g i)) (Array.emptyWithCapacity c) = Array.ofFn g
  | 0, g, c => by
    rw [Fin.foldl_zero, Array.ofFn_zero]
    rfl
  | n + 1, g, c => by
    rw [Fin.foldl_succ_last, Array.ofFn_succ]
    exact congrArg (fun acc => acc.push (g (Fin.last n))) (foldl_push_ofFn (fun i => g i.castSucc) c)

/-- `ownCopy` is the identity. -/
theorem ownCopy_eq (a : Array α) : ownCopy a = a :=
  Array.map_id a

/-- `parRange` is `Array.ofFn`. -/
theorem parRange_eq (f : Nat → α) :
    ∀ (depth start len : Nat),
      parRange f depth start len = Array.ofFn (n := len) fun i => f (start + i.val)
  | 0, start, len => foldl_push_ofFn (fun i : Fin len => f (start + i.val)) len
  | depth + 1, start, len => by
    show parRange f depth start (len / 2) ++ parRange f depth (start + len / 2) (len - len / 2) = _
    rw [parRange_eq f depth, parRange_eq f depth]
    apply Array.ext
    · simp only [Array.size_append, Array.size_ofFn]; omega
    · intro i h1 h2
      rw [Array.getElem_append]
      split
      · simp
      · rename_i hlt
        simp only [Array.size_ofFn] at hlt
        simp only [Array.getElem_ofFn, Array.size_ofFn]
        congr 1; omega

theorem getD_ofFn {n : Nat} (f : Fin n → α) (d : α) (j : Nat) (hj : j < n) :
    (Array.ofFn f).getD j d = f ⟨j, hj⟩ := by
  simp [Array.getD_eq_getD_getElem?, hj]

/-- Entry `j` of `parRange f depth 0 n`. -/
theorem parRange_getD (f : Nat → α) (depth n : Nat) (d : α) (j : Nat) (hj : j < n) :
    (parRange f depth 0 n).getD j d = f j := by
  rw [parRange_eq, getD_ofFn _ _ _ hj, Nat.zero_add]

end Par

/-! ## BLAKE3 block by block -/

/-- The state of the hash of a message before its block `b`. -/
def streamState (key : Digest) (flags : UInt32) (block : Nat → Block) : Nat → RowState
  | 0 => ⟨[], key⟩
  | b + 1 => absorbBlock key flags b (streamState key flags block b) (block b)

theorem chainBlocksWith_succ (flags : UInt32) (block : Nat → Block) (first : Nat)
    (counter : UInt64) :
    ∀ (count j : Nat) (cv : Digest),
      Blake3.chainBlocksWith flags block first counter (count + 1) j cv =
        Blake3.compress (Blake3.chainBlocksWith flags block first counter count j cv)
          (block (first + (j + count))) counter 64
          (flags ||| if j + count = 0 then Blake3.flagChunkStart else 0)
  | 0, _, _ => rfl
  | count + 1, j, cv => by
    show Blake3.chainBlocksWith flags block first counter (count + 1) (j + 1) _ = _
    rw [chainBlocksWith_succ flags block first counter count (j + 1),
      show j + 1 + count = j + (count + 1) by omega]
    rfl

theorem pushChunksWith_succ (key : Digest) (flags : UInt32) (len : Nat) (block : Nat → Block) :
    ∀ (count chunk : Nat) (stack : List Digest),
      Blake3.pushChunksWith key flags len block (count + 1) chunk stack =
        Blake3.pushChunkWith key flags
          (Blake3.pushChunksWith key flags len block count chunk stack)
          (Blake3.chunkNodeWith key flags len block (chunk + count)).chainingValue
          (chunk + count + 1)
  | 0, _, _ => rfl
  | count + 1, chunk, stack => by
    show Blake3.pushChunksWith key flags len block (count + 1) (chunk + 1) _ = _
    rw [pushChunksWith_succ key flags len block count (chunk + 1),
      show chunk + 1 + count = chunk + (count + 1) by omega]
    rfl

/-- A chunk that is not the last has sixteen full blocks. -/
theorem chunkNodeWith_full (key : Digest) (flags : UInt32) (len : Nat) (block : Nat → Block)
    (ch : Nat) (h : 1024 * ch + 1024 < len) :
    (Blake3.chunkNodeWith key flags len block ch).chainingValue =
      Blake3.compress (Blake3.chainBlocksWith flags block (16 * ch) ch.toUInt64 15 0 key)
        (block (16 * ch + 15)) ch.toUInt64 64 (flags ||| Blake3.flagChunkEnd) := by
  have h1 : min 1024 (len - 1024 * ch) = 1024 := by omega
  unfold Blake3.chunkNodeWith Blake3.Node.chainingValue
  simp only [h1]
  rfl

/-- The last chunk, in terms of the index `b` of the last block of the message. -/
theorem chunkNodeWith_last (key : Digest) (flags : UInt32) (len : Nat) (block : Nat → Block)
    (b : Nat) (hB : max 1 ((len + 63) / 64) - 1 = b) :
    Blake3.chunkNodeWith key flags len block (b / 16) =
      { cv := Blake3.chainBlocksWith flags block (16 * (b / 16)) (b / 16).toUInt64 (b % 16) 0 key
        block := block b
        counter := (b / 16).toUInt64
        blockLen := (len - 64 * b).toUInt32
        flags := flags ||| if b % 16 = 0 then Blake3.flagChunkStart ||| Blake3.flagChunkEnd
          else Blake3.flagChunkEnd } := by
  have hcl : min 1024 (len - 1024 * (b / 16)) = len - 1024 * (b / 16) := by omega
  have hblocks : max 1 ((len - 1024 * (b / 16) + 63) / 64) = b % 16 + 1 := by omega
  have e1 : 16 * (b / 16) + b % 16 = b := by omega
  have e2 : len - 1024 * (b / 16) - 64 * (b % 16) = len - 64 * b := by omega
  unfold Blake3.chunkNodeWith
  simp only [hcl, hblocks, Nat.add_sub_cancel, e1, e2]
  by_cases h0 : b % 16 = 0
  · simp [h0]
  · simp [h0]

theorem streamState_spec (key : Digest) (flags : UInt32) (len : Nat) (block : Nat → Block) :
    ∀ b, b + 1 ≤ max 1 ((len + 63) / 64) →
      (streamState key flags block b).stack =
          Blake3.pushChunksWith key flags len block (b / 16) 0 [] ∧
        (streamState key flags block b).cv =
          Blake3.chainBlocksWith flags block (16 * (b / 16)) (b / 16).toUInt64 (b % 16) 0 key
  | 0, _ => ⟨rfl, rfl⟩
  | b + 1, hb => by
    obtain ⟨hs, hc⟩ := streamState_spec key flags len block b (by omega)
    show (absorbBlock key flags b (streamState key flags block b) (block b)).stack = _ ∧
      (absorbBlock key flags b (streamState key flags block b) (block b)).cv = _
    unfold absorbBlock
    by_cases h15 : b % 16 = 15
    · have hd : (b + 1) / 16 = b / 16 + 1 := by omega
      have hm : (b + 1) % 16 = 0 := by omega
      have hb16 : 16 * (b / 16) + 15 = b := by omega
      have hfull : 1024 * (b / 16) + 1024 < len := by omega
      rw [ite_eq_left h15, hd, hm]
      refine ⟨?_, rfl⟩
      show Blake3.pushChunkWith key flags (streamState key flags block b).stack _ _ = _
      rw [pushChunksWith_succ, Nat.zero_add,
        chunkNodeWith_full key flags len block (b / 16) hfull, hb16, hs, hc, h15]
    · have hd : (b + 1) / 16 = b / 16 := by omega
      have hm : (b + 1) % 16 = b % 16 + 1 := by omega
      have e1 : 16 * (b / 16) + b % 16 = b := by omega
      rw [ite_eq_right h15, hd, hm]
      refine ⟨hs, ?_⟩
      show Blake3.compress (streamState key flags block b).cv _ _ _ _ = _
      rw [chainBlocksWith_succ, ← hc, Nat.zero_add, e1]

/-- **BLAKE3 block by block**: the digest of a message of `len` bytes read through `block`, under
any key and flags, is `finishBlock` on its last block from the state `streamState` of the blocks
before it. -/
theorem hashBlocksWith_eq_stream (key : Digest) (flags : UInt32) (len : Nat)
    (block : Nat → Block) :
    Blake3.hashBlocksWith key flags len block =
      finishBlock key flags len (max 1 ((len + 63) / 64) - 1)
        (streamState key flags block (max 1 ((len + 63) / 64) - 1))
        (block (max 1 ((len + 63) / 64) - 1)) := by
  have hb := streamState_spec key flags len block (max 1 ((len + 63) / 64) - 1) (by omega)
  have hch : max 1 ((len + 1023) / 1024) - 1 = (max 1 ((len + 63) / 64) - 1) / 16 := by omega
  unfold Blake3.hashBlocksWith Blake3.rootNodeWith finishBlock
  simp only [hch]
  rw [chunkNodeWith_last key flags len block (max 1 ((len + 63) / 64) - 1) rfl, hb.1, hb.2]

/-! ## The tree -/

section Tree

variable {T D : Type} [Inhabited D]

theorem groupAt_of_not_any (ms : List (RowsMatrix T)) (h j : Nat)
    (hn : (ms.any fun M => decide (M.logHeight = h)) = false) : FixedKeygen.Tree.groupAt ms h j = [] := by
  unfold FixedKeygen.Tree.groupAt
  have hf : ms.filter (fun M => decide (M.logHeight = h)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro M hM
    have := List.any_eq_false.mp hn M hM
    simpa using this
  rw [hf]; rfl

/-- **The tree read from tables is `Tree.nodeFrom`**, when the tables have, for every layer up to
`top`, digests exactly when some matrix has that height, and these are the hashes of the rows. -/
theorem nodeFromLevels_eq (H : MerkleHasher T D) (ms : List (RowsMatrix T))
    (lvl : Array (Option (Array D))) (top : Nat)
    (hhas : ∀ h ≤ top, lvlHas lvl h = ms.any fun M => decide (M.logHeight = h))
    (hget : ∀ h ≤ top, ∀ j < 2 ^ h, lvlHas lvl h = true →
      lvlGet lvl h j = H.hashRows (FixedKeygen.Tree.groupAt ms h j).toArray) :
    ∀ (dist h j : Nat), dist + h = top → j < 2 ^ h →
      nodeFromLevels H lvl dist h j = FixedKeygen.Tree.nodeFrom H ms dist h j
  | 0, h, j, ht, hj => by
    show (if lvlHas lvl h then lvlGet lvl h j else H.hashRows #[]) =
      H.hashRows (FixedKeygen.Tree.groupAt ms h j).toArray
    by_cases hh : lvlHas lvl h = true
    · rw [ite_eq_left hh, hget h (by omega) j hj hh]
    · rw [ite_eq_right hh, groupAt_of_not_any ms h j (by rw [← hhas h (by omega)]; simpa using hh)]
  | dist + 1, h, j, ht, hj => by
    have hj1 : 2 * j < 2 ^ (h + 1) := by rw [Nat.pow_succ]; omega
    have hj2 : 2 * j + 1 < 2 ^ (h + 1) := by rw [Nat.pow_succ]; omega
    show (if lvlHas lvl h then
        H.compress (H.compress (nodeFromLevels H lvl dist (h + 1) (2 * j))
          (nodeFromLevels H lvl dist (h + 1) (2 * j + 1))) (lvlGet lvl h j)
      else H.compress (nodeFromLevels H lvl dist (h + 1) (2 * j))
        (nodeFromLevels H lvl dist (h + 1) (2 * j + 1))) =
      FixedKeygen.Tree.injectAt H ms h j (H.compress (FixedKeygen.Tree.nodeFrom H ms dist (h + 1) (2 * j))
        (FixedKeygen.Tree.nodeFrom H ms dist (h + 1) (2 * j + 1)))
    rw [nodeFromLevels_eq H ms lvl top hhas hget dist (h + 1) (2 * j) (by omega) hj1,
      nodeFromLevels_eq H ms lvl top hhas hget dist (h + 1) (2 * j + 1) (by omega) hj2]
    unfold FixedKeygen.Tree.injectAt
    rw [← hhas h (by omega)]
    by_cases hh : lvlHas lvl h = true
    · rw [ite_eq_left hh, ite_eq_left hh, hget h (by omega) j hj hh]
    · rw [ite_eq_right hh, ite_eq_right hh]

end Tree

/-! ## The transform -/

section Ntt

variable {F : Type} [FieldOps F]

/-- `nttGoPar` is `nttGo`. -/
theorem nttGoPar_eq (tw : Array F) :
    ∀ (depth m s : Nat) (a : Array F), nttGoPar tw depth m s a = nttGo tw m s a
  | 0, m, s, a => by
    show nttGo (ownCopy tw) m s a = nttGo tw m s a
    rw [ownCopy_eq]
  | _ + 1, 0, _, _ => rfl
  | depth + 1, m + 1, s, a => by
    show
      (let e := nttGoPar tw depth m (2 * s) (Array.ofFn (n := 2 ^ m) fun i => a.getD (2 * i.val) 0)
       let o := nttGoPar tw depth m (2 * s)
         (Array.ofFn (n := 2 ^ m) fun i => a.getD (2 * i.val + 1) 0)
       let t := Array.ofFn (n := 2 ^ m) fun j => (ownCopy tw).getD (j.val * s) 0 * o.getD j.val 0
       Array.ofFn (n := 2 ^ m) (fun j => e.getD j.val 0 + t.getD j.val 0) ++
         Array.ofFn (n := 2 ^ m) (fun j => e.getD j.val 0 - t.getD j.val 0)) = _
    rw [nttGoPar_eq tw depth m (2 * s), nttGoPar_eq tw depth m (2 * s), ownCopy_eq]
    rfl

/-- `cosetLdePar` is `cosetLde`. -/
theorem cosetLdePar_eq (depth k lb : Nat) (twInv twFwd shiftPows : Array F) (nInv : F)
    (v : Array F) :
    cosetLdePar depth k lb twInv twFwd shiftPows nInv v =
      cosetLde k lb twInv twFwd shiftPows nInv v := by
  unfold cosetLdePar cosetLde
  simp only [nttGoPar_eq, ownCopy_eq]

/-- Entry `r` of a column, zero past its end: the reading of `FixedKeygen.fixedMatrix`. -/
def entryAt (a : Array F) (r : Nat) : F := a.getD r 0

end Ntt

/-! ## One height group -/

theorem wordOrZero_entryAt (a : Array Goldilocks) (r : Nat) :
    Hashers.wordOrZero a r = (entryAt a r).val := by
  unfold Hashers.wordOrZero entryAt Array.getD
  by_cases h : r < a.size
  · simp only [h, ↓reduceDIte]
    rfl
  · simp only [h, ↓reduceDIte]
    rfl

/-- The word of column `p` of a group at entry `r`, zero for a column past the last. -/
def wordAt (ext : Nat × Nat → Array Goldilocks) (g : List (Nat × Nat)) (r p : Nat) : UInt64 :=
  Hashers.wordOrZero ((g[p]?.map ext).getD #[]) r

/-- The row of a group made of entry `r` of every column. -/
def groupRow (ext : Nat × Nat → Array Goldilocks) (g : List (Nat × Nat)) (r : Nat) :
    Array Goldilocks :=
  (g.map fun q => entryAt (ext q) r).toArray

theorem groupRow_size (ext : Nat × Nat → Array Goldilocks) (g : List (Nat × Nat)) (r : Nat) :
    (groupRow ext g r).size = g.length := by
  simp [groupRow]

theorem wordOrZero_groupRow (ext : Nat × Nat → Array Goldilocks) (g : List (Nat × Nat))
    (r p : Nat) : Hashers.wordOrZero (groupRow ext g r) p = wordAt ext g r p := by
  unfold wordAt groupRow
  rw [wordOrZero_entryAt, wordOrZero_entryAt]
  unfold entryAt
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  cases g[p]? <;> rfl

theorem blockAt_blockCols (par : Nat) (ext : Nat × Nat → Array Goldilocks)
    (g : List (Nat × Nat)) (b r : Nat) :
    blockAt (blockCols par (fun q => Hashers.rowBytes (ext q)) g b) r =
      Hashers.wordsBlock (wordAt ext g r (8 * b)) (wordAt ext g r (8 * b + 1))
        (wordAt ext g r (8 * b + 2)) (wordAt ext g r (8 * b + 3)) (wordAt ext g r (8 * b + 4))
        (wordAt ext g r (8 * b + 5)) (wordAt ext g r (8 * b + 6)) (wordAt ext g r (8 * b + 7)) := by
  have key : ∀ i, i < 8 →
      (blockCols par (fun q => Hashers.rowBytes (ext q)) g b).getD i (Hashers.rowBytes #[]) =
        Hashers.rowBytes ((g[8 * b + i]?.map ext).getD #[]) := by
    intro i hi
    unfold blockCols
    rw [parMap_eq]
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_take, List.getElem?_drop, hi, ↓reduceIte]
    cases g[8 * b + i]? <;> rfl
  have lo : ∀ a : Array Goldilocks, LittleEndian.word32 (Hashers.rowBytes a) (8 * r) =
      (Hashers.wordOrZero a r).toUInt32 := fun a => Encoding.word32_rowBytes a r 0 (by decide)
  have hi : ∀ a : Array Goldilocks, LittleEndian.word32 (Hashers.rowBytes a) (8 * r + 4) =
      (Hashers.wordOrZero a r >>> 32).toUInt32 := fun a => Encoding.word32_rowBytes a r 1 (by decide)
  have k0 := key 0 (by decide)
  rw [Nat.add_zero] at k0
  simp only [blockAt, blockOf, k0, key 1 (by decide), key 2 (by decide), key 3 (by decide),
    key 4 (by decide), key 5 (by decide), key 6 (by decide), key 7 (by decide), lo, hi,
    Hashers.wordsBlock, wordAt]

/-- The block the streamed hash reads for row entry `r` and block `b` is the block of the row. -/
theorem blockAt_eq_rowBlock (par : Nat) (ext : Nat × Nat → Array Goldilocks)
    (g : List (Nat × Nat)) (b r : Nat) :
    blockAt (blockCols par (fun q => Hashers.rowBytes (ext q)) g b) r =
      Hashers.rowBlock (groupRow ext g r) b := by
  rw [blockAt_blockCols]
  simp only [Hashers.rowBlock, wordOrZero_groupRow]

/-- `absorbBlock` on a block that ends no chunk. -/
theorem absorbBlock_mid (key : Digest) (flags : UInt32) {b : Nat} (hb : ¬ b % 16 = 15)
    (s : RowState) (m : Block) : absorbBlock key flags b s m = absorbMid flags b s m := by
  unfold absorbBlock absorbMid
  rw [ite_eq_right hb]

/-- `absorbRows` is `absorbBlock` on every row. -/
theorem absorbRows_eq (rows : Nat) (key : Digest) (flags : UInt32) (h : Nat)
    (c8 : Array ByteArray) (b : Nat) (st : Array RowState) :
    absorbRows rows key flags h c8 b st =
      parRange (fun j => absorbBlock key flags b (st.getD j default)
        (blockAt c8 (reverseBitsLen j h))) rows 0 (2 ^ h) := by
  show (if b % 16 = 15 then
      parRange (fun j => absorbBlock key flags b (st.getD j default)
        (blockAt c8 (reverseBitsLen j h))) rows 0 (2 ^ h)
    else
      parRange (fun j => absorbMid flags b (st.getD j default)
        (blockAt c8 (reverseBitsLen j h))) rows 0 (2 ^ h)) = _
  by_cases hb : b % 16 = 15
  · rw [ite_eq_left hb]
  · rw [ite_eq_right hb]
    congr 1
    funext j
    exact (absorbBlock_mid key flags hb _ _).symm

/-- `finishRows` is `finishBlock` on every row. -/
theorem finishRows_eq (rows : Nat) (key : Digest) (flags : UInt32) (h len : Nat)
    (c8 : Array ByteArray) (b : Nat) (st : Array RowState) :
    finishRows rows key flags h len c8 b st =
      parRange (fun j => finishBlock key flags len b (st.getD j default)
        (blockAt c8 (reverseBitsLen j h))) rows 0 (2 ^ h) :=
  rfl

theorem groupLoop_spec (p : StreamPar) (key : Digest) (flags : UInt32) (h : Nat)
    (ext : Nat × Nat → Array Goldilocks) (g : List (Nat × Nat)) :
    ∀ (fuel b : Nat) (st : Array RowState),
      (∀ j < 2 ^ h, st.getD j default =
        streamState key flags (Hashers.rowBlock (groupRow ext g (reverseBitsLen j h))) b) →
      ∀ j < 2 ^ h,
        (groupLoop p key flags h (fun q => Hashers.rowBytes (ext q)) g fuel b st).getD j default =
          finishBlock key flags (8 * g.length) (b + fuel)
            (streamState key flags (Hashers.rowBlock (groupRow ext g (reverseBitsLen j h)))
              (b + fuel))
            (Hashers.rowBlock (groupRow ext g (reverseBitsLen j h)) (b + fuel))
  | 0, b, st, hst, j, hj => by
    show (finishRows p.rows key flags h (8 * g.length)
      (blockCols p.cols (fun q => Hashers.rowBytes (ext q)) g b) b st).getD j default = _
    rw [finishRows_eq, parRange_getD _ _ _ _ _ hj, hst j hj, blockAt_eq_rowBlock]
    rfl
  | fuel + 1, b, st, hst, j, hj => by
    have hst' : ∀ j' < 2 ^ h,
        (absorbRows p.rows key flags h
          (blockCols p.cols (fun q => Hashers.rowBytes (ext q)) g b) b st).getD j' default =
          streamState key flags (Hashers.rowBlock (groupRow ext g (reverseBitsLen j' h)))
            (b + 1) := by
      intro j' hj'
      rw [absorbRows_eq, parRange_getD _ _ _ _ _ hj', hst j' hj', blockAt_eq_rowBlock]
      rfl
    have hrec := groupLoop_spec p key flags h ext g fuel (b + 1) _ hst' j hj
    rw [show b + 1 + fuel = b + (fuel + 1) by omega] at hrec
    exact hrec

/-- **The digests of a height group**: entry `j` of `groupDigests` is the BLAKE3 digest of the
row made of entry `reverseBitsLen j h` of every extended column. -/
theorem groupDigests_getD (p : StreamPar) (key : Digest) (flags : UInt32) (h : Nat)
    (ext : Nat × Nat → Array Goldilocks) (g : List (Nat × Nat)) (j : Nat) (hj : j < 2 ^ h) :
    (groupDigests p key flags h (fun q => Hashers.rowBytes (ext q)) g).getD j default =
      Blake3.hashBlocksWith key flags (8 * g.length)
        (Hashers.rowBlock (groupRow ext g (reverseBitsLen j h))) := by
  have h0 : ∀ j' < 2 ^ h, (Array.replicate (2 ^ h) (⟨[], key⟩ : RowState)).getD j' default =
      streamState key flags (Hashers.rowBlock (groupRow ext g (reverseBitsLen j' h))) 0 := by
    intro j' hj'
    simp [Array.getD_eq_getD_getElem?, hj', streamState]
  have hrec := groupLoop_spec p key flags h ext g (max 1 ((8 * g.length + 63) / 64) - 1) 0 _ h0
    j hj
  rw [Nat.zero_add] at hrec
  rw [hashBlocksWith_eq_stream]
  exact hrec

end FixedRootStream

/-! ## The fixed traces of a system -/

/-- Column `c` of the fixed trace of circuit `ci`, as `FixedKeygen.fixedMatrix` passes it to
`cosetLde`: `2 ^ fixedLog T ci` entries, zero past the end of a row. -/
def fixedColumn {F : Type} [FieldOps F] (T : FixedTrace F) (ci c : Nat) : Array F :=
  Array.ofFn (n := 2 ^ fixedLog T ci) fun r => ((FixedKeygen.fixedRows T ci).getD r.val #[]).getD c 0

namespace FixedRootStream

section System

variable {D : Type}

theorem fixedMatrix_logHeight (lb : Nat) (T : FixedTrace Goldilocks) (ci w : Nat) :
    (fixedMatrix lb T ci w).logHeight = fixedLog T ci + lb := by
  unfold fixedMatrix
  dsimp only
  split <;> rfl

theorem fixedMatrix_width (lb : Nat) (T : FixedTrace Goldilocks) (ci w : Nat) :
    (fixedMatrix lb T ci w).width = w := by
  unfold fixedMatrix
  dsimp only
  split <;> rfl

/-- A row of `fixedMatrix`, inside the two-adicity: entry `reverseBitsLen j h` of the extended
columns. -/
theorem fixedMatrix_row_toList (ntt lb : Nat) (T : FixedTrace Goldilocks) (ci w j : Nat)
    (hta : fixedLog T ci + lb ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) :
    ((fixedMatrix lb T ci w).row j).toList =
      (List.range w).map fun c =>
        entryAt (extend ntt (fixedLog T ci) lb (ldeTables (fixedLog T ci) lb)
          (fixedColumn T ci c)) (reverseBitsLen j (fixedLog T ci + lb)) := by
  unfold fixedMatrix
  simp only [hta, ↓reduceIte]
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [Array.getD_eq_getD_getElem?, extend, cosetLdePar_eq, ldeTables, fixedColumn, entryAt]

theorem inGroup_of_isNone {sys : System Goldilocks D} {logRows : Nat → Nat} {h ci : Nat}
    (hno : (sys.preprocessedIndices.getD ci none).isNone = true) :
    inGroup sys logRows h ci = false := by
  unfold inGroup
  rw [hno]
  rfl

theorem inGroup_of_not_isNone {sys : System Goldilocks D} {logRows : Nat → Nat} {h ci : Nat}
    (hno : (sys.preprocessedIndices.getD ci none).isNone = false) :
    inGroup sys logRows h ci = decide (logRows ci + sys.fri.logBlowup = h) := by
  unfold inGroup
  rw [hno]
  rfl

theorem groupAt_cons {T : Type} (M : RowsMatrix T) (ms : List (RowsMatrix T)) (h j : Nat) :
    FixedKeygen.Tree.groupAt (M :: ms) h j =
      (if M.logHeight = h then (M.row j).toList else []) ++ FixedKeygen.Tree.groupAt ms h j := by
  unfold FixedKeygen.Tree.groupAt
  by_cases hM : M.logHeight = h
  · simp [hM]
  · simp [hM]

/-- The hypotheses on the heights and columns given to the streamed root, for the fixed traces
`T`: the heights are those of `T`, every committed height is inside the two-adicity, and the
columns are those of `T`. -/
structure ColumnsOf (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (logRows : Nat → Nat)
    (col : Nat → Nat → Array Goldilocks) : Prop where
  log : ∀ ci < sys.circuits.size, logRows ci = fixedLog T ci
  twoAdic : ∀ ci < sys.circuits.size, (sys.preprocessedIndices.getD ci none).isNone = false →
    fixedLog T ci + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := Goldilocks)
  col : ∀ ci < sys.circuits.size, ∀ c < (sys.circuits.getD ci default).preprocessedWidth,
    col ci c = fixedColumn T ci c

variable {sys : System Goldilocks D} {T : FixedTrace Goldilocks} {logRows : Nat → Nat}
  {col : Nat → Nat → Array Goldilocks}

/-- The matrix of circuit `ci` in the fixed batch, if it has a position under the commitment. -/
def matOf (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (ci : Nat) :
    Option (RowsMatrix Goldilocks) :=
  if (sys.preprocessedIndices.getD ci none).isNone then none
  else some (fixedMatrix sys.fri.logBlowup T ci (sys.circuits.getD ci default).preprocessedWidth)

/-- The dimensions `heightDims` gives circuit `ci`. -/
def dimOf (sys : System Goldilocks D) (logRows : Nat → Nat) (ci : Nat) : Option Dimensions :=
  if (sys.preprocessedIndices.getD ci none).isNone then none
  else some { width := (sys.circuits.getD ci default).preprocessedWidth
              logHeight := logRows ci + sys.fri.logBlowup }

theorem matOf_none {ci : Nat} (hno : (sys.preprocessedIndices.getD ci none).isNone = true) :
    matOf sys T ci = none := by
  unfold matOf
  rw [ite_eq_left hno]

theorem matOf_some {ci : Nat} (hno : (sys.preprocessedIndices.getD ci none).isNone = false) :
    matOf sys T ci = some (fixedMatrix sys.fri.logBlowup T ci
      (sys.circuits.getD ci default).preprocessedWidth) := by
  unfold matOf
  rw [hno]
  rfl

theorem dimOf_none {ci : Nat} (hno : (sys.preprocessedIndices.getD ci none).isNone = true) :
    dimOf sys logRows ci = none := by
  unfold dimOf
  rw [ite_eq_left hno]

theorem dimOf_some {ci : Nat} (hno : (sys.preprocessedIndices.getD ci none).isNone = false) :
    dimOf sys logRows ci = some { width := (sys.circuits.getD ci default).preprocessedWidth
                                  logHeight := logRows ci + sys.fri.logBlowup } := by
  unfold dimOf
  rw [hno]
  rfl

theorem groupAt_fixedMats_aux (ntt : Nat) (hc : ColumnsOf sys T logRows col) (h j : Nat) :
    ∀ l : List Nat, (∀ ci ∈ l, ci < sys.circuits.size) →
      FixedKeygen.Tree.groupAt (l.filterMap (matOf sys T)) h j =
        ((l.filter (inGroup sys logRows h)).flatMap fun ci =>
          (List.range (sys.circuits.getD ci default).preprocessedWidth).map fun c => (ci, c)).map
          fun q => entryAt (extend ntt (h - sys.fri.logBlowup) sys.fri.logBlowup
            (ldeTables (h - sys.fri.logBlowup) sys.fri.logBlowup) (col q.1 q.2))
            (reverseBitsLen j h)
  | [], _ => rfl
  | ci :: l, hl => by
    have ih := groupAt_fixedMats_aux ntt hc h j l (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hci : ci < sys.circuits.size := hl ci (List.mem_cons_self ..)
    have hlg := hc.log ci hci
    by_cases hno : (sys.preprocessedIndices.getD ci none).isNone = true
    · have hg : ¬ inGroup sys logRows h ci = true := by
        rw [inGroup_of_isNone hno]; exact Bool.false_ne_true
      rw [List.filterMap_cons_none (matOf_none hno), List.filter_cons_of_neg hg]
      exact ih
    · have hno' : (sys.preprocessedIndices.getD ci none).isNone = false :=
        Bool.eq_false_of_not_eq_true hno
      rw [List.filterMap_cons_some (matOf_some hno'), groupAt_cons, ih, fixedMatrix_logHeight]
      by_cases hh : fixedLog T ci + sys.fri.logBlowup = h
      · subst hh
        have hg : inGroup sys logRows (fixedLog T ci + sys.fri.logBlowup) ci = true := by
          rw [inGroup_of_not_isNone hno', hlg]; exact decide_eq_true rfl
        rw [List.filter_cons_of_pos hg, List.flatMap_cons, List.map_append]
        simp only [↓reduceIte]
        congr 1
        rw [fixedMatrix_row_toList ntt _ _ _ _ _ (hc.twoAdic ci hci hno'), List.map_map,
          Nat.add_sub_cancel]
        apply List.map_congr_left
        intro c hc'
        simp only [Function.comp_apply]
        rw [hc.col ci hci c (List.mem_range.mp hc')]
      · have hg : ¬ inGroup sys logRows h ci = true := by
          rw [inGroup_of_not_isNone hno', hlg]; exact fun hd => hh (of_decide_eq_true hd)
        rw [List.filter_cons_of_neg hg]
        simp only [hh, ↓reduceIte, List.nil_append]

/-- Row `j` of the matrices of log-height `h` of the fixed batch: entry `reverseBitsLen j h` of
the extended columns of the group. -/
theorem groupAt_fixedMats (ntt : Nat) (hc : ColumnsOf sys T logRows col) (h j : Nat) :
    FixedKeygen.Tree.groupAt (fixedMats sys T) h j =
      (groupCols sys logRows h).map fun q =>
        entryAt (extend ntt (h - sys.fri.logBlowup) sys.fri.logBlowup
          (ldeTables (h - sys.fri.logBlowup) sys.fri.logBlowup) (col q.1 q.2))
          (reverseBitsLen j h) :=
  groupAt_fixedMats_aux ntt hc h j _ (fun _ hci => List.mem_range.mp hci)

theorem any_fixedMats_aux (hc : ColumnsOf sys T logRows col) (h : Nat) :
    ∀ l : List Nat, (∀ ci ∈ l, ci < sys.circuits.size) →
      ((l.filterMap (matOf sys T)).any fun M => decide (M.logHeight = h)) =
        l.any (inGroup sys logRows h)
  | [], _ => rfl
  | ci :: l, hl => by
    have ih := any_fixedMats_aux hc h l (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hlg := hc.log ci (hl ci (List.mem_cons_self ..))
    by_cases hno : (sys.preprocessedIndices.getD ci none).isNone = true
    · rw [List.filterMap_cons_none (matOf_none hno), List.any_cons, ih, inGroup_of_isNone hno]
      rfl
    · have hno' : (sys.preprocessedIndices.getD ci none).isNone = false :=
        Bool.eq_false_of_not_eq_true hno
      rw [List.filterMap_cons_some (matOf_some hno'), List.any_cons, List.any_cons, ih,
        fixedMatrix_logHeight, inGroup_of_not_isNone hno', hlg]

theorem dims_fixedMats_aux (hc : ColumnsOf sys T logRows col) :
    ∀ l : List Nat, (∀ ci ∈ l, ci < sys.circuits.size) →
      dims (l.filterMap (matOf sys T)) = l.filterMap (dimOf sys logRows)
  | [], _ => rfl
  | ci :: l, hl => by
    have ih := dims_fixedMats_aux hc l (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hlg := hc.log ci (hl ci (List.mem_cons_self ..))
    by_cases hno : (sys.preprocessedIndices.getD ci none).isNone = true
    · rw [List.filterMap_cons_none (matOf_none hno), List.filterMap_cons_none (dimOf_none hno)]
      exact ih
    · have hno' : (sys.preprocessedIndices.getD ci none).isNone = false :=
        Bool.eq_false_of_not_eq_true hno
      rw [List.filterMap_cons_some (matOf_some hno'), List.filterMap_cons_some (dimOf_some hno')]
      show ({ width := _, logHeight := _ } : Dimensions) :: dims _ = _
      rw [ih, fixedMatrix_logHeight, fixedMatrix_width, hlg]

/-- **The streamed root under `baseHasherSep sep` is `fixedRootWith`.** -/
theorem fixedRootStreamedWith_eq (p : StreamPar) (sep : DomainSep)
    (hc : ColumnsOf sys T logRows col) :
    fixedRootStreamedWith p sep sys logRows col = fixedRootWith (baseHasherSep sep) sys T := by
  have hdims : dims (fixedMats sys T) = heightDims sys logRows :=
    dims_fixedMats_aux hc _ (fun _ hci => List.mem_range.mp hci)
  have hany : ∀ h, ((fixedMats sys T).any fun M => decide (M.logHeight = h)) =
      (List.range sys.circuits.size).any (inGroup sys logRows h) :=
    fun h => any_fixedMats_aux hc h _ (fun _ hci => List.mem_range.mp hci)
  unfold fixedRootStreamedWith fixedRootWith FixedKeygen.root
  rw [hdims]
  have hlvl : ∀ h ≤ maxLogHeight (heightDims sys logRows),
      (fixedLevels p sep sys logRows col).getD h none =
        if (List.range sys.circuits.size).any (inGroup sys logRows h) then
          some (groupDigests p sep.leafKey Blake3.flagDeriveKeyMaterial h
            (fun q => Hashers.rowBytes (extend p.ntt (h - sys.fri.logBlowup) sys.fri.logBlowup
              (ldeTables (h - sys.fri.logBlowup) sys.fri.logBlowup) (col q.1 q.2)))
            (groupCols sys logRows h))
        else none := by
    intro h hh
    unfold fixedLevels
    rw [getD_ofFn _ _ _ (by omega)]
  refine nodeFromLevels_eq (baseHasherSep sep) (fixedMats sys T) _
    (maxLogHeight (heightDims sys logRows)) ?_ ?_ _ 0 0 (Nat.add_zero _) (by decide)
  · intro h hh
    rw [hany h]
    unfold lvlHas
    rw [hlvl h hh]
    by_cases hg : (List.range sys.circuits.size).any (inGroup sys logRows h) = true
    · simp [hg]
    · simp [hg]
  · intro h hh j hj hhas
    have hg : (List.range sys.circuits.size).any (inGroup sys logRows h) = true := by
      unfold lvlHas at hhas
      rw [hlvl h hh] at hhas
      by_cases hg : (List.range sys.circuits.size).any (inGroup sys logRows h) = true
      · exact hg
      · simp [hg] at hhas
    unfold lvlGet
    rw [hlvl h hh]
    simp only [hg, ↓reduceIte, Option.getD_some]
    rw [groupDigests_getD p sep.leafKey Blake3.flagDeriveKeyMaterial h
      (fun q => extend p.ntt (h - sys.fri.logBlowup) sys.fri.logBlowup
        (ldeTables (h - sys.fri.logBlowup) sys.fri.logBlowup) (col q.1 q.2))
      (groupCols sys logRows h) j hj, groupAt_fixedMats p.ntt hc h j,
      ← groupRow_size (fun q => extend p.ntt (h - sys.fri.logBlowup) sys.fri.logBlowup
        (ldeTables (h - sys.fri.logBlowup) sys.fri.logBlowup) (col q.1 q.2))
        (groupCols sys logRows h) (reverseBitsLen j h)]
    rfl

end System

end FixedRootStream

open FixedRootStream in
/-- **The streamed root is `FixedKeygen.fixedRoot`**, for every setting of the parallelism: when
`logRows` and `col` are the heights and the columns of the fixed traces `T`, and the committed
heights are inside the two-adicity (`FixedRootStream.ColumnsOf`). -/
theorem fixedRootStreamed_eq {D : Type} (p : StreamPar) {sys : System Goldilocks D}
    {T : FixedTrace Goldilocks} {logRows : Nat → Nat} {col : Nat → Nat → Array Goldilocks}
    (hc : ColumnsOf sys T logRows col) :
    fixedRootStreamed p sys logRows col = FixedKeygen.fixedRoot sys T :=
  fixedRootStreamedWith_eq p .v6Batch hc

/-! ## The fixed matrices of a tiling description -/

/-- Column `c` of a fixed matrix, as canonical words: what the streamed root reads. -/
def tilingFixedColumn (s : TilingFixedSpec) (c : ℕ) : Array Goldilocks :=
  Array.ofFn (n := s.rows) fun r => fpWord (s.fixed r.val c)

theorem keygenFixedRows_tiling2 (specs : List TilingFixedSpec) (ci : ℕ) (hci : ci < specs.length) :
    FixedKeygen.fixedRows (tiling2FixedTraceOfSpecs specs) ci = tilingFixedRows (specs[ci]'hci) := by
  simp [FixedKeygen.fixedRows, tiling2FixedTraceOfSpecs, Array.getD_eq_getD_getElem?, hci]

/-- **The columns of the constructed trace.** Under the shape and power-of-two checks, the
heights `log2 rows` and any source `col` of the columns of the matrices are the heights and
columns of `tiling2FixedTraceOfSpecs specs`. -/
theorem columnsOf_tiling2 {sys : System Goldilocks Digest} {specs : List TilingFixedSpec}
    (h : tiling2FixedShapeB sys specs = true)
    (h2 : tiling2FixedPow2B sys sys.fri.logBlowup = true)
    {col : ℕ → ℕ → Array Goldilocks}
    (hcol : ∀ ci (hci : ci < specs.length), ∀ c < (specs[ci]'hci).width,
      col ci c = tilingFixedColumn (specs[ci]'hci) c) :
    FixedRootStream.ColumnsOf sys (tiling2FixedTraceOfSpecs specs)
      (fun ci => Nat.log2 (specs.getD ci default).rows) col := by
  obtain ⟨hlen, hall⟩ := tiling2FixedShapeB_spec h
  simp only [tiling2FixedPow2B, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at h2
  obtain ⟨-, hpow⟩ := h2
  have hlogeq : ∀ ci (hci : ci < specs.length),
      fixedLog (tiling2FixedTraceOfSpecs specs) ci = Nat.log2 (specs[ci]'hci).rows := by
    intro ci hci
    unfold fixedLog
    rw [keygenFixedRows_tiling2 specs ci hci, tilingFixedRows_size]
  refine ⟨fun ci hci => ?_, fun ci hci _ => ?_, fun ci hci c hc => ?_⟩
  · have hci' : ci < specs.length := by rw [hlen]; exact hci
    rw [hlogeq ci hci', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci',
      Option.getD_some]
  · have hci' : ci < specs.length := by rw [hlen]; exact hci
    obtain ⟨-, hheight, -, -⟩ := hall ci hci'
    rw [hlogeq ci hci', ← hheight]
    exact (hpow ci hci).2
  · have hci' : ci < specs.length := by rw [hlen]; exact hci
    obtain ⟨-, hheight, -, hwidth⟩ := hall ci hci'
    have hrows : 2 ^ fixedLog (tiling2FixedTraceOfSpecs specs) ci = (specs[ci]'hci').rows := by
      rw [hlogeq ci hci', ← hheight]
      exact (hpow ci hci).1.symm
    rw [hcol ci hci' c (hwidth ▸ hc)]
    apply Array.ext
    · simp [tilingFixedColumn, fixedColumn, hrows]
    · intro r h1 _
      have hr : r < (specs[ci]'hci').rows := by simpa [tilingFixedColumn] using h1
      simp only [tilingFixedColumn, fixedColumn, Array.getElem_ofFn]
      rw [keygenFixedRows_tiling2 specs ci hci', tilingFixedRows_getD _ hr (hwidth ▸ hc)]

open FixedRootStream in
/-- **The Boolean of a root run**, for fixed matrices `specs` and a source `col` of their columns:
the shape check of the key, the power-of-two check of its heights, and the key's commitment
`commit` equal to the streamed root of the columns. -/
def tiling2FixedRootB (p : StreamPar) (sys : System Goldilocks Digest)
    (commit : Option (Array Digest)) (specs : List TilingFixedSpec)
    (col : ℕ → ℕ → Array Goldilocks) : Bool :=
  tiling2FixedShapeB sys specs && tiling2FixedPow2B sys sys.fri.logBlowup &&
    decide (commit =
      some #[fixedRootStreamed p sys (fun ci => Nat.log2 (specs.getD ci default).rows) col])

section RootB

open FixedRootStream

variable {p : StreamPar} {sys : System Goldilocks Digest} {commit : Option (Array Digest)}
  {specs : List TilingFixedSpec} {col : ℕ → ℕ → Array Goldilocks}

theorem tiling2FixedRootB_shape (h : tiling2FixedRootB p sys commit specs col = true) :
    tiling2FixedShapeB sys specs = true := by
  simp only [tiling2FixedRootB, Bool.and_eq_true] at h
  exact h.1.1

/-- `hT` of a transparent hop, from the Boolean of the root run. -/
theorem tiling2FixedRootB_fixedTraceOk (h : tiling2FixedRootB p sys commit specs col = true) :
    KeyChecks.fixedTraceOk sys (tiling2FixedTraceOfSpecs specs) = true := by
  simp only [tiling2FixedRootB, Bool.and_eq_true] at h
  exact fixedTraceOk_of_shape h.1.1 h.1.2

/-- **`hRoot` of a transparent hop, from the Boolean of the root run**: the key's commitment is
`FixedKeygen.fixedRoot` of the constructed trace, when `col` gives the columns of the matrices. -/
theorem tiling2FixedRootB_root
    (hcol : ∀ ci (hci : ci < specs.length), ∀ c < (specs[ci]'hci).width,
      col ci c = tilingFixedColumn (specs[ci]'hci) c)
    (h : tiling2FixedRootB p sys commit specs col = true) :
    commit = some #[FixedKeygen.fixedRoot sys (tiling2FixedTraceOfSpecs specs)] := by
  simp only [tiling2FixedRootB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.2, fixedRootStreamed_eq p (columnsOf_tiling2 h.1.1 h.1.2 hcol)]

end RootB

/-! ## The split of the bundled pinned checker -/

open CertiFri.P3.Wire in
/-- **`Profile.keyChecksPinnedImported` from its parts**, so that hops 2 and 3 can take the root
conjunct from a streamed evaluation (`tiling2FixedRootB_root`) and the shape conjunct from
`tiling2FixedRootB_fixedTraceOk`. -/
theorem keyChecksPinnedImported_of_parts {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks} {balance plain : Bool} {k : Key} {sys : System Goldilocks Digest}
    (hdec : decodeKey vkBytes = some k) (hsys : k.toPinnedSystem = some sys)
    (hw : k.wireOk = true) (hck : k.check = true) (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hsysOk : KeyChecks.pinnedSysOk P pre sys balance plain = true)
    (hgate : KeyChecks.pinnedGateOk P sys = true) :
    P.keyChecksPinnedImported pre vkBytes T balance plain = true := by
  simp [Profile.keyChecksPinnedImported, hdec, hsys, hw, hck, hT, hRoot, hsysOk, hgate]

/-! ## Axiom audit -/

/-- info: 'Ix.Cert.ProgramBridge.FixedRootStream.hashBlocksWith_eq_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FixedRootStream.hashBlocksWith_eq_stream

/-- info: 'Ix.Cert.ProgramBridge.FixedRootStream.nodeFromLevels_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FixedRootStream.nodeFromLevels_eq

/-- info: 'Ix.Cert.ProgramBridge.fixedRootStreamed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRootStreamed_eq

/-- info: 'Ix.Cert.ProgramBridge.tiling2FixedRootB_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2FixedRootB_root

/-- info: 'Ix.Cert.ProgramBridge.tiling2FixedRootB_fixedTraceOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2FixedRootB_fixedTraceOk

/-- info: 'Ix.Cert.ProgramBridge.keyChecksPinnedImported_of_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyChecksPinnedImported_of_parts

end Ix.Cert.ProgramBridge
