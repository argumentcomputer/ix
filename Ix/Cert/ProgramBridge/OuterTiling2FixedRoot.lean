import Ix.Cert.ProgramBridge.OuterTiling2Fixed
import Ix.Cert.ProgramBridge.FixedRootStream
import CryptixProofs.CertiFRI.P3.EncodingInjective
import CryptixProofs.CertiFRI.P3.FixedKeygenFast
import CryptixProofs.CertiFRI.P3.Goldilocks

set_option autoImplicit false

/-! # The fixed-trace root of a key, coset-factored and unboxed: equal to `FixedKeygen.fixedRoot`

The hops of the shipped ladder take the hypothesis that the key's fixed-trace commitment is
`FixedKeygen.fixedRoot sys T`. Evaluated as written that is several hundred gigabytes for a
`lean-tiling2-v1` outer key. `FixedRootStream.fixedRootStreamed` factors the committed Merkle tree
into `2 ^ logBlowup` independent coset subtrees, runs an in-place cache-oblivious Gentleman-Sande
DIF NTT on unboxed `ByteArray` buffers (`UInt64` little-endian), and hashes rows through flat
`ByteArray` chaining-value trees and a compact streaming Merkle frontier stack; here it is proved
equal to `fixedRoot`, for every setting of `StreamPar`, so that a checked run may evaluate the
streamed function and conclude the hypothesis as stated.

* `parMap_eq`, `parRange_eq`: the task helpers are `List.map` and `Array.ofFn`.
* `hashBlocksWith_eq_stream`: BLAKE3 (`Blake3.hashBlocksWith`, any length, so any number of
  chunks) is the fold of `absorbBlock` over the blocks before the last, then `finishBlock`.
* `reverseBitsLen_split`, `nttDifInPlace_spec`, `cosetEvalCol_colToCoeffs_spec`: bit-reversal
  coset splitting and exact equivalence of the in-place DIF NTT to `FixedKeygen.cosetLde`.
* `frontierFold_pow2`, `CvTree_finishPar_eq`, `subNodeSpec_eq_nodeFrom`, `foldTopTree_eq_nodeFrom`:
  flat `CvTree` absorption/finalization, streaming Merkle frontier folding, and top-tree folding.
* `nodeFromLevels_eq`, `groupDigests_getD`: legacy level-table and height-group specifications.
* `fixedRootStreamed_eq`: exact equality to `Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot`. -/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.P3.FixedKeygen
open Cryptix.CertiFRI.P3.Blake3 (Block)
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

theorem b3Round_eq (s : Blake3.State) (m : Block) : b3Round s m = Blake3.round s m := rfl

theorem b3Permute_eq (m : Block) : b3Permute m = Blake3.permute m := rfl

theorem compressFast_eq (cv : Digest) (m : Block) (counter : UInt64) (blockLen flags : UInt32) :
    compressFast cv m counter blockLen flags = Blake3.compress cv m counter blockLen flags := by
  unfold compressFast Blake3.compress
  simp only [Blake3.rounds, b3Round_eq, b3Permute_eq]

theorem compressPairFast_eq (key a b : Digest) :
    compressPairFast key a b = Blake3.deriveKeyPair key a b := by
  unfold compressPairFast Blake3.deriveKeyPair
  exact compressFast_eq ..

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
      show Blake3.pushChunkWith key flags (streamState key flags block b).stack
        (compressFast _ _ _ _ _) _ = _
      rw [compressFast_eq, pushChunksWith_succ, Nat.zero_add,
        chunkNodeWith_full key flags len block (b / 16) hfull, hb16, hs, hc, h15]
    · have hd : (b + 1) / 16 = b / 16 := by omega
      have hm : (b + 1) % 16 = b % 16 + 1 := by omega
      have e1 : 16 * (b / 16) + b % 16 = b := by omega
      rw [ite_eq_right h15, hd, hm]
      refine ⟨hs, ?_⟩
      show compressFast (streamState key flags block b).cv _ _ _ _ = _
      rw [compressFast_eq, chainBlocksWith_succ, ← hc, Nat.zero_add, e1]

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

/-! ## Unboxed Goldilocks arithmetic & `ByteArray` word/digest lemmas -/

/-- Unboxed `UInt64` word interpreted in `ZMod Goldilocks.order`. -/
def wordToZMod (w : UInt64) : ZMod Goldilocks.order :=
  (w.toNat : ZMod Goldilocks.order)

theorem goldP64_toNat : goldP64.toNat = Goldilocks.order := rfl

theorem gAdd_lt {a b : UInt64} (ha : a < goldP64) (hb : b < goldP64) : gAdd a b < goldP64 := by
  have haN : a.toNat < Goldilocks.order := by
    rw [UInt64.lt_iff_toNat_lt, goldP64_toNat] at ha; exact ha
  have hbN : b.toNat < Goldilocks.order := by
    rw [UInt64.lt_iff_toNat_lt, goldP64_toNat] at hb; exact hb
  have hble : b ≤ goldP64 := UInt64.le_iff_toNat_le.mpr (by rw [goldP64_toNat]; omega)
  have hnb : (goldP64 - b).toNat = Goldilocks.order - b.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hble, goldP64_toNat]
  rw [gAdd.eq_def]
  dsimp only
  by_cases h : goldP64 - b ≤ a
  · simp only [h, ↓reduceIte]
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ h, hnb, goldP64_toNat]
    omega
  · simp only [h, ↓reduceIte]
    have hlt : a.toNat < Goldilocks.order - b.toNat := by
      have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h)
      rw [hnb] at this; exact this
    have hsum : a.toNat + b.toNat < 2 ^ 64 := by unfold Goldilocks.order at hlt; omega
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt hsum, goldP64_toNat]
    omega

theorem wordToZMod_gAdd {a b : UInt64} (ha : a < goldP64) (hb : b < goldP64) :
    wordToZMod (gAdd a b) = wordToZMod a + wordToZMod b := by
  have haN : a.toNat < Goldilocks.order := by
    rw [UInt64.lt_iff_toNat_lt, goldP64_toNat] at ha; exact ha
  have hbN : b.toNat < Goldilocks.order := by
    rw [UInt64.lt_iff_toNat_lt, goldP64_toNat] at hb; exact hb
  have hble : b ≤ goldP64 := UInt64.le_iff_toNat_le.mpr (by rw [goldP64_toNat]; omega)
  have hnb : (goldP64 - b).toNat = Goldilocks.order - b.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hble, goldP64_toNat]
  rw [gAdd.eq_def]
  dsimp only
  by_cases h : goldP64 - b ≤ a
  · simp only [h, ↓reduceIte, wordToZMod]
    rw [UInt64.toNat_sub_of_le _ _ h, hnb]
    have hle : Goldilocks.order - b.toNat ≤ a.toNat := by
      rw [← hnb]; exact UInt64.le_iff_toNat_le.mp h
    have heq : a.toNat - (Goldilocks.order - b.toNat) + Goldilocks.order = a.toNat + b.toNat := by omega
    have hcast := congrArg (Nat.cast (R := ZMod Goldilocks.order)) heq
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero] at hcast
    exact hcast
  · simp only [h, ↓reduceIte, wordToZMod]
    have hlt : a.toNat < Goldilocks.order - b.toNat := by
      have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h)
      rw [hnb] at this; exact this
    have hsum : a.toNat + b.toNat < 2 ^ 64 := by unfold Goldilocks.order at hlt; omega
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum, Nat.cast_add]

theorem gSub_lt {a b : UInt64} (ha : a < goldP64) (hb : b < goldP64) : gSub a b < goldP64 := by
  have haN : a.toNat < Goldilocks.order := by
    rw [UInt64.lt_iff_toNat_lt, goldP64_toNat] at ha; exact ha
  have hbN : b.toNat < Goldilocks.order := by
    rw [UInt64.lt_iff_toNat_lt, goldP64_toNat] at hb; exact hb
  rw [gSub.eq_def]
  by_cases h : b ≤ a
  · simp only [h, ↓reduceIte]
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ h, goldP64_toNat]
    omega
  · simp only [h, ↓reduceIte]
    have hlt : a.toNat < b.toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h)
    have hble : b ≤ goldP64 := UInt64.le_iff_toNat_le.mpr (by rw [goldP64_toNat]; omega)
    have hnb : (goldP64 - b).toNat = Goldilocks.order - b.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hble, goldP64_toNat]
    have hsum : a.toNat + (Goldilocks.order - b.toNat) < 2 ^ 64 := by
      unfold Goldilocks.order at *; omega
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, hnb, Nat.mod_eq_of_lt hsum, goldP64_toNat]
    omega

theorem wordToZMod_gSub {a b : UInt64} (ha : a < goldP64) (hb : b < goldP64) :
    wordToZMod (gSub a b) = wordToZMod a - wordToZMod b := by
  have haN : a.toNat < Goldilocks.order := by
    rw [UInt64.lt_iff_toNat_lt, goldP64_toNat] at ha; exact ha
  have hbN : b.toNat < Goldilocks.order := by
    rw [UInt64.lt_iff_toNat_lt, goldP64_toNat] at hb; exact hb
  rw [gSub.eq_def]
  by_cases h : b ≤ a
  · simp only [h, ↓reduceIte, wordToZMod]
    rw [UInt64.toNat_sub_of_le _ _ h, Nat.cast_sub (UInt64.le_iff_toNat_le.mp h)]
  · simp only [h, ↓reduceIte, wordToZMod]
    have hlt : a.toNat < b.toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h)
    have hble : b ≤ goldP64 := UInt64.le_iff_toNat_le.mpr (by rw [goldP64_toNat]; omega)
    have hnb : (goldP64 - b).toNat = Goldilocks.order - b.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hble, goldP64_toNat]
    have hsum : a.toNat + (Goldilocks.order - b.toNat) < 2 ^ 64 := by
      unfold Goldilocks.order at *; omega
    rw [UInt64.toNat_add, hnb, Nat.mod_eq_of_lt hsum, Nat.cast_add, Nat.cast_sub hbN.le,
      ZMod.natCast_self]
    ring

theorem reduce64_lt (x : UInt64) : reduce64 x < goldP64 := by
  rw [reduce64.eq_def]
  by_cases h : x < goldP64
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact Goldilocks.sub_order_lt h

theorem wordToZMod_reduce64 (x : UInt64) :
    wordToZMod (reduce64 x) = (x.toNat : ZMod Goldilocks.order) := by
  rw [reduce64.eq_def]
  by_cases h : x < goldP64
  · simp only [h, ↓reduceIte, wordToZMod]
  · simp only [h, ↓reduceIte, wordToZMod]
    have hle : goldP64 ≤ x := UInt64.not_lt.mp h
    have hleN : Goldilocks.order ≤ x.toNat := by
      simpa only [UInt64.le_iff_toNat_le, goldP64_toNat] using hle
    rw [UInt64.toNat_sub_of_le _ _ hle, goldP64_toNat, Nat.cast_sub hleN, ZMod.natCast_self, sub_zero]

theorem gMul_lt {a b : UInt64} (_ : a < goldP64) (_ : b < goldP64) : gMul a b < goldP64 := by
  rw [gMul.eq_def]
  exact reduce64_lt _

theorem wordToZMod_gMul {a b : UInt64} (_ : a < goldP64) (_ : b < goldP64) :
    wordToZMod (gMul a b) = wordToZMod a * wordToZMod b := by
  have h1 : wordToZMod (gMul a b) = Goldilocks.toZMod (Goldilocks.reduce128 (Goldilocks.mulHigh a b) (a * b)) := by
    rw [gMul.eq_def, wordToZMod_reduce64, Goldilocks.reduce128.eq_def, Goldilocks.toZMod_ofUInt64]
    rfl
  rw [h1, Goldilocks.reduce128_spec]
  have h2 := congrArg (Nat.cast (R := ZMod Goldilocks.order)) (Goldilocks.mulHigh_spec a b)
  simp only [Nat.cast_add, Nat.cast_mul] at h2
  exact h2

theorem wordToZMod_inj {a b : UInt64} (ha : a < goldP64) (hb : b < goldP64)
    (h : wordToZMod a = wordToZMod b) : a = b := by
  have h1 : (⟨a, ha⟩ : Goldilocks) = ⟨b, hb⟩ :=
    of_decide_eq_true ((Goldilocks.beq_iff_toZMod ⟨a, ha⟩ ⟨b, hb⟩).mpr h)
  exact congrArg Goldilocks.val h1

theorem gAdd_eq (a b : Goldilocks) : gAdd a.val b.val = (a + b).val :=
  wordToZMod_inj (gAdd_lt a.canonical b.canonical) (a + b).canonical
    ((wordToZMod_gAdd a.canonical b.canonical).trans (Goldilocks.toZMod_add a b).symm)

theorem gSub_eq (a b : Goldilocks) : gSub a.val b.val = (a - b).val :=
  wordToZMod_inj (gSub_lt a.canonical b.canonical) (a - b).canonical
    ((wordToZMod_gSub a.canonical b.canonical).trans (Goldilocks.toZMod_sub a b).symm)

theorem gMul_eq (a b : Goldilocks) : gMul a.val b.val = (a * b).val :=
  wordToZMod_inj (gMul_lt a.canonical b.canonical) (a * b).canonical
    ((wordToZMod_gMul a.canonical b.canonical).trans (Goldilocks.toZMod_mul a b).symm)

theorem goldilocks_val_lt (a : Goldilocks) : a.val < goldP64 := a.canonical

theorem one_lt_goldP64 : (1 : UInt64) < goldP64 := Goldilocks.one.canonical

theorem zero_lt_goldP64 : (0 : UInt64) < goldP64 := Goldilocks.zero.canonical

/-! ### `ByteArray` read/write specifications -/

theorem byteOrZero_uget (b : ByteArray) (i : USize) (h : i.toNat < b.size) :
    b.uget i h = LittleEndian.byteOrZero b i.toNat := by
  simp [ByteArray.uget, LittleEndian.byteOrZero, h]
  rfl

theorem ugetU64_eq (b : ByteArray) (o : USize) (h : o.toNat + 8 ≤ b.size)
    (hsz : b.size < USize.size) :
    ugetU64 b o h hsz = LittleEndian.word64 b o.toNat := by
  unfold ugetU64 LittleEndian.word64
  simp only [byteOrZero_uget,
    usize_toNat_add_nat o (d := 1) (by omega),
    usize_toNat_add_nat o (d := 2) (by omega),
    usize_toNat_add_nat o (d := 3) (by omega),
    usize_toNat_add_nat o (d := 4) (by omega),
    usize_toNat_add_nat o (d := 5) (by omega),
    usize_toNat_add_nat o (d := 6) (by omega),
    usize_toNat_add_nat o (d := 7) (by omega)]

theorem ugetU32_eq (b : ByteArray) (o : USize) (h : o.toNat + 4 ≤ b.size)
    (hsz : b.size < USize.size) :
    ugetU32 b o h hsz = LittleEndian.word32 b o.toNat := by
  unfold ugetU32 LittleEndian.word32
  simp only [byteOrZero_uget,
    usize_toNat_add_nat o (d := 1) (by omega),
    usize_toNat_add_nat o (d := 2) (by omega),
    usize_toNat_add_nat o (d := 3) (by omega)]

theorem ugetDigest_eq (b : ByteArray) (o : USize) (h : o.toNat + 32 ≤ b.size)
    (hsz : b.size < USize.size) :
    ugetDigest b o h hsz =
      ⟨LittleEndian.word32 b o.toNat, LittleEndian.word32 b (o.toNat + 4),
       LittleEndian.word32 b (o.toNat + 8), LittleEndian.word32 b (o.toNat + 12),
       LittleEndian.word32 b (o.toNat + 16), LittleEndian.word32 b (o.toNat + 20),
       LittleEndian.word32 b (o.toNat + 24), LittleEndian.word32 b (o.toNat + 28)⟩ := by
  unfold ugetDigest
  simp only [ugetU32_eq,
    usize_toNat_add_nat o (d := 4) (by omega),
    usize_toNat_add_nat o (d := 8) (by omega),
    usize_toNat_add_nat o (d := 12) (by omega),
    usize_toNat_add_nat o (d := 16) (by omega),
    usize_toNat_add_nat o (d := 20) (by omega),
    usize_toNat_add_nat o (d := 24) (by omega),
    usize_toNat_add_nat o (d := 28) (by omega)]

theorem ugetDigest_eq_getDigestAt (b : ByteArray) (o : USize) (i : Nat) (ho : o.toNat = 32 * i)
    (h : o.toNat + 32 ≤ b.size) (hsz : b.size < USize.size) :
    ugetDigest b o h hsz = getDigestAt b i := by
  rw [ugetDigest_eq, ho]; rfl

theorem ugetU64_eq_getWord (b : ByteArray) (o : USize) (i : Nat) (ho : o.toNat = 8 * i)
    (h : o.toNat + 8 ≤ b.size) (hsz : b.size < USize.size) :
    ugetU64 b o h hsz = getWord b i := by
  rw [ugetU64_eq, ho]; rfl

theorem byteOrZero_uset (b : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < b.size) (j : Nat) :
    LittleEndian.byteOrZero (b.uset i v h) j =
      if j = i.toNat then v else LittleEndian.byteOrZero b j := by
  cases b with
  | mk data =>
    unfold LittleEndian.byteOrZero ByteArray.uset ByteArray.size
    dsimp only
    have hs : (data.uset i v h).size = data.size := by simp [Array.uset]
    by_cases hj : j < data.size
    · have hj' : j < (data.uset i v h).size := hs ▸ hj
      simp only [hj, hj', ↓reduceDIte]
      show (data.uset i v h)[j] = if j = i.toNat then v else data[j]
      simp only [Array.uset, Array.getElem_set]
      split_ifs with hji hji' <;> first | rfl | omega
    · have hj' : ¬ j < (data.uset i v h).size := hs ▸ hj
      have hne : j ≠ i.toNat := by change i.toNat < data.size at h; omega
      simp only [hj, hj', ↓reduceDIte, hne, ↓reduceIte]

theorem byteOrZero_set! (b : ByteArray) (i : Nat) (v : UInt8) (hi : i < b.size) (j : Nat) :
    LittleEndian.byteOrZero (b.set! i v) j =
      if j = i then v else LittleEndian.byteOrZero b j := by
  cases b with
  | mk data =>
    unfold LittleEndian.byteOrZero ByteArray.set! ByteArray.size
    dsimp only
    have hs : (data.set! i v).size = data.size := Array.size_set! data i v
    by_cases hj : j < data.size
    · have hi' : i < data.size := hi
      have hj' : j < (data.set! i v).size := hs ▸ hj
      simp only [hj, hj', ↓reduceDIte]
      show (data.set! i v)[j] = if j = i then v else data[j]
      simp only [Array.set!, Array.setIfInBounds, hi', ↓reduceDIte, Array.getElem_set]
      split_ifs with hji <;> first | rfl | omega
    · have hj' : ¬ j < (data.set! i v).size := hs ▸ hj
      have hne : j ≠ i := by change i < data.size at hi; omega
      simp only [hj, hj', ↓reduceDIte, hne, ↓reduceIte]

theorem size_set!_eq (b : ByteArray) (i : Nat) (v : UInt8) : (b.set! i v).size = b.size := by
  cases b with
  | mk data => exact Array.size_set! data i v

theorem setU64At_size (b : ByteArray) (off : Nat) (w : UInt64) :
    (setU64At b off w).size = b.size := by
  simp only [setU64At, size_set!_eq]

theorem setU32At_size (b : ByteArray) (off : Nat) (w : UInt32) :
    (setU32At b off w).size = b.size := by
  simp only [setU32At, size_set!_eq]

theorem setDigestAt_size (b : ByteArray) (i : Nat) (d : Digest) :
    (setDigestAt b i d).size = b.size := by
  simp only [setDigestAt, setU32At_size]

theorem byteOrZero_push (b : ByteArray) (v : UInt8) (j : Nat) :
    LittleEndian.byteOrZero (b.push v) j =
      if j = b.size then v else LittleEndian.byteOrZero b j := by
  cases b with
  | mk data =>
    unfold LittleEndian.byteOrZero ByteArray.push ByteArray.size
    dsimp only
    by_cases hlt : j < data.size
    · have hlt' : j < (data.push v).size := by rw [Array.size_push]; omega
      have hne : j ≠ data.size := by omega
      simp only [hlt, hlt', ↓reduceDIte, hne, ↓reduceIte]
      exact Array.getElem_push_lt hlt
    · by_cases heq : j = data.size
      · subst heq
        have hlt' : data.size < (data.push v).size := by rw [Array.size_push]; omega
        simp only [hlt', ↓reduceDIte, ↓reduceIte]
        exact Array.getElem_push_eq
      · have hge : ¬ j < (data.push v).size := by rw [Array.size_push]; omega
        simp only [hlt, hge, ↓reduceDIte, heq, ↓reduceIte]

theorem word64_from_bytes (w : UInt64) :
    w.toUInt8.toUInt64 |||
    ((w >>> 8).toUInt8.toUInt64 <<< 8) |||
    ((w >>> 16).toUInt8.toUInt64 <<< 16) |||
    ((w >>> 24).toUInt8.toUInt64 <<< 24) |||
    ((w >>> 32).toUInt8.toUInt64 <<< 32) |||
    ((w >>> 40).toUInt8.toUInt64 <<< 40) |||
    ((w >>> 48).toUInt8.toUInt64 <<< 48) |||
    ((w >>> 56).toUInt8.toUInt64 <<< 56) = w := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
    UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, Nat.testBit_or,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have hlt : w.toNat < 2 ^ 64 := w.toNat_lt
  change _ = w.toNat.testBit i
  by_cases hi : i < 64
  · have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
        (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · simp [hi, h, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega,
        show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
        show ¬ (56 ≤ i) by omega]
    · simp [hi, show ¬ (i < 8) by omega, h.1, show i - 8 < 8 by omega,
        show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega,
        show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega,
        show 8 + (i - 8) = i by omega]
    · simp [hi, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega, h.1, show i - 16 < 8 by omega,
        show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega,
        show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega, show 16 + (i - 16) = i by omega]
    · simp [hi, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
        h.1, show i - 24 < 8 by omega, show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega,
        show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega, show 24 + (i - 24) = i by omega]
    · simp [hi, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
        show ¬ (i - 24 < 8) by omega, h.1, show i - 32 < 8 by omega, show ¬ (40 ≤ i) by omega,
        show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega, show 32 + (i - 32) = i by omega]
    · simp [hi, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
        show ¬ (i - 24 < 8) by omega, show ¬ (i - 32 < 8) by omega, h.1, show i - 40 < 8 by omega,
        show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega, show 40 + (i - 40) = i by omega]
    · simp [hi, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
        show ¬ (i - 24 < 8) by omega, show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
        h.1, show i - 48 < 8 by omega, show ¬ (56 ≤ i) by omega, show 48 + (i - 48) = i by omega]
    · simp [hi, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
        show ¬ (i - 24 < 8) by omega, show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
        show ¬ (i - 48 < 8) by omega, h.1, show i - 56 < 8 by omega, show 56 + (i - 56) = i by omega]
  · have hwf : w.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, show ¬ (i < 8) by omega, hwf]

theorem word32_from_bytes (w : UInt32) :
    w.toUInt8.toUInt32 |||
    ((w >>> 8).toUInt8.toUInt32 <<< 8) |||
    ((w >>> 16).toUInt8.toUInt32 <<< 16) |||
    ((w >>> 24).toUInt8.toUInt32 <<< 24) = w := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight,
    UInt32.toNat_toUInt8, UInt8.toNat_toUInt32, Nat.testBit_or,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have hlt : w.toNat < 2 ^ 32 := w.toNat_lt
  change _ = w.toNat.testBit i
  by_cases hi : i < 32
  · have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
    rcases hcases with h | h | h | h
    · simp [hi, h, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
    · simp [hi, show ¬ (i < 8) by omega, h.1, show i - 8 < 8 by omega,
        show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega, show 8 + (i - 8) = i by omega]
    · simp [hi, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega, h.1, show i - 16 < 8 by omega,
        show ¬ (24 ≤ i) by omega, show 16 + (i - 16) = i by omega]
    · simp [hi, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
        h.1, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
  · have hwf : w.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, show ¬ (i < 8) by omega, hwf]

theorem byteOrZero_usetU64 (b : ByteArray) (o : USize) (w : UInt64)
    (h : o.toNat + 8 ≤ b.size) (hsz : b.size < USize.size) (j : Nat) :
    LittleEndian.byteOrZero (usetU64 b o w h hsz) j =
      if j = o.toNat then w.toUInt8
      else if j = o.toNat + 1 then (w >>> 8).toUInt8
      else if j = o.toNat + 2 then (w >>> 16).toUInt8
      else if j = o.toNat + 3 then (w >>> 24).toUInt8
      else if j = o.toNat + 4 then (w >>> 32).toUInt8
      else if j = o.toNat + 5 then (w >>> 40).toUInt8
      else if j = o.toNat + 6 then (w >>> 48).toUInt8
      else if j = o.toNat + 7 then (w >>> 56).toUInt8
      else LittleEndian.byteOrZero b j := by
  unfold usetU64
  simp only [byteOrZero_uset,
    usize_toNat_add_nat o (d := 1) (by omega),
    usize_toNat_add_nat o (d := 2) (by omega),
    usize_toNat_add_nat o (d := 3) (by omega),
    usize_toNat_add_nat o (d := 4) (by omega),
    usize_toNat_add_nat o (d := 5) (by omega),
    usize_toNat_add_nat o (d := 6) (by omega),
    usize_toNat_add_nat o (d := 7) (by omega)]
  split_ifs <;> first | rfl | omega

theorem word64_usetU64_self (b : ByteArray) (o : USize) (w : UInt64)
    (h : o.toNat + 8 ≤ b.size) (hsz : b.size < USize.size) :
    LittleEndian.word64 (usetU64 b o w h hsz) o.toNat = w := by
  unfold LittleEndian.word64
  simp only [byteOrZero_usetU64]
  simp only [↓reduceIte, Nat.add_eq_left, Nat.add_left_cancel_iff,
    OfNat.ofNat_ne_one, Nat.reduceEqDiff]
  exact word64_from_bytes w

theorem word64_usetU64_disjoint (b : ByteArray) (o : USize) (w : UInt64)
    (h : o.toNat + 8 ≤ b.size) (hsz : b.size < USize.size)
    {off' : Nat} (hd : off' + 8 ≤ o.toNat ∨ o.toNat + 8 ≤ off') :
    LittleEndian.word64 (usetU64 b o w h hsz) off' = LittleEndian.word64 b off' := by
  have hb : ∀ d < 8, LittleEndian.byteOrZero (usetU64 b o w h hsz) (off' + d) =
      LittleEndian.byteOrZero b (off' + d) := fun d hd' => by
    rw [byteOrZero_usetU64]
    split_ifs <;> first | rfl | omega
  unfold LittleEndian.word64
  have h0 := hb 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
    hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]

theorem byteOrZero_setU64At (b : ByteArray) (off : Nat) (w : UInt64)
    (h : off + 8 ≤ b.size) (j : Nat) :
    LittleEndian.byteOrZero (setU64At b off w) j =
      if j = off then w.toUInt8
      else if j = off + 1 then (w >>> 8).toUInt8
      else if j = off + 2 then (w >>> 16).toUInt8
      else if j = off + 3 then (w >>> 24).toUInt8
      else if j = off + 4 then (w >>> 32).toUInt8
      else if j = off + 5 then (w >>> 40).toUInt8
      else if j = off + 6 then (w >>> 48).toUInt8
      else if j = off + 7 then (w >>> 56).toUInt8
      else LittleEndian.byteOrZero b j := by
  unfold setU64At
  rw [byteOrZero_set! _ _ _ (by simp only [size_set!_eq]; omega),
    byteOrZero_set! _ _ _ (by simp only [size_set!_eq]; omega),
    byteOrZero_set! _ _ _ (by simp only [size_set!_eq]; omega),
    byteOrZero_set! _ _ _ (by simp only [size_set!_eq]; omega),
    byteOrZero_set! _ _ _ (by simp only [size_set!_eq]; omega),
    byteOrZero_set! _ _ _ (by simp only [size_set!_eq]; omega),
    byteOrZero_set! _ _ _ (by simp only [size_set!_eq]; omega),
    byteOrZero_set! _ _ _ (by omega)]
  split_ifs <;> first | rfl | omega

theorem word64_setU64At_self (b : ByteArray) (off : Nat) (w : UInt64) (h : off + 8 ≤ b.size) :
    LittleEndian.word64 (setU64At b off w) off = w := by
  unfold LittleEndian.word64
  simp only [byteOrZero_setU64At _ _ _ h]
  simp only [↓reduceIte, Nat.add_eq_left, Nat.add_left_cancel_iff,
    OfNat.ofNat_ne_one, Nat.reduceEqDiff]
  exact word64_from_bytes w

theorem word64_setU64At_disjoint (b : ByteArray) (off : Nat) (w : UInt64)
    (h : off + 8 ≤ b.size) {off' : Nat} (hd : off' + 8 ≤ off ∨ off + 8 ≤ off') :
    LittleEndian.word64 (setU64At b off w) off' = LittleEndian.word64 b off' := by
  have hb : ∀ d < 8, LittleEndian.byteOrZero (setU64At b off w) (off' + d) =
      LittleEndian.byteOrZero b (off' + d) := fun d hd' => by
    rw [byteOrZero_setU64At _ _ _ h]
    split_ifs <;> first | rfl | omega
  unfold LittleEndian.word64
  have h0 := hb 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
    hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]

theorem pushWord64_size (b : ByteArray) (w : UInt64) :
    (LittleEndian.pushWord64 b w).size = b.size + 8 := by
  simp [LittleEndian.pushWord64, ByteArray.size_push]

theorem byteOrZero_pushWord64 (b : ByteArray) (w : UInt64) (j : Nat) :
    LittleEndian.byteOrZero (LittleEndian.pushWord64 b w) j =
      if j = b.size then w.toUInt8
      else if j = b.size + 1 then (w >>> 8).toUInt8
      else if j = b.size + 2 then (w >>> 16).toUInt8
      else if j = b.size + 3 then (w >>> 24).toUInt8
      else if j = b.size + 4 then (w >>> 32).toUInt8
      else if j = b.size + 5 then (w >>> 40).toUInt8
      else if j = b.size + 6 then (w >>> 48).toUInt8
      else if j = b.size + 7 then (w >>> 56).toUInt8
      else LittleEndian.byteOrZero b j := by
  unfold LittleEndian.pushWord64
  simp only [byteOrZero_push, ByteArray.size_push]
  split_ifs <;> first | rfl | omega

theorem word64_pushWord64_self (b : ByteArray) (w : UInt64) :
    LittleEndian.word64 (LittleEndian.pushWord64 b w) b.size = w := by
  unfold LittleEndian.word64
  simp only [byteOrZero_pushWord64]
  simp only [↓reduceIte, Nat.add_eq_left, Nat.add_left_cancel_iff,
    OfNat.ofNat_ne_one, Nat.reduceEqDiff]
  exact word64_from_bytes w

theorem word64_pushWord64_lt (b : ByteArray) (w : UInt64) {off : Nat} (ho : off + 8 ≤ b.size) :
    LittleEndian.word64 (LittleEndian.pushWord64 b w) off = LittleEndian.word64 b off := by
  have hb : ∀ d < 8, LittleEndian.byteOrZero (LittleEndian.pushWord64 b w) (off + d) =
      LittleEndian.byteOrZero b (off + d) := fun d hd => by
    rw [byteOrZero_pushWord64]
    split_ifs <;> first | rfl | omega
  unfold LittleEndian.word64
  have h0 := hb 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
    hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]

theorem byteOrZero_usetU32 (b : ByteArray) (o : USize) (w : UInt32)
    (h : o.toNat + 4 ≤ b.size) (hsz : b.size < USize.size) (j : Nat) :
    LittleEndian.byteOrZero (usetU32 b o w h hsz) j =
      if j = o.toNat then w.toUInt8
      else if j = o.toNat + 1 then (w >>> 8).toUInt8
      else if j = o.toNat + 2 then (w >>> 16).toUInt8
      else if j = o.toNat + 3 then (w >>> 24).toUInt8
      else LittleEndian.byteOrZero b j := by
  unfold usetU32
  simp only [byteOrZero_uset,
    usize_toNat_add_nat o (d := 1) (by omega),
    usize_toNat_add_nat o (d := 2) (by omega),
    usize_toNat_add_nat o (d := 3) (by omega)]
  split_ifs <;> first | rfl | omega

theorem word32_usetU32_self (b : ByteArray) (o : USize) (w : UInt32)
    (h : o.toNat + 4 ≤ b.size) (hsz : b.size < USize.size) :
    LittleEndian.word32 (usetU32 b o w h hsz) o.toNat = w := by
  unfold LittleEndian.word32
  simp only [byteOrZero_usetU32]
  simp only [↓reduceIte, Nat.add_eq_left, Nat.add_left_cancel_iff,
    OfNat.ofNat_ne_one, Nat.reduceEqDiff]
  exact word32_from_bytes w

theorem word32_usetU32_disjoint (b : ByteArray) (o : USize) (w : UInt32)
    (h : o.toNat + 4 ≤ b.size) (hsz : b.size < USize.size)
    {off' : Nat} (hd : off' + 4 ≤ o.toNat ∨ o.toNat + 4 ≤ off') :
    LittleEndian.word32 (usetU32 b o w h hsz) off' = LittleEndian.word32 b off' := by
  have hb : ∀ d < 4, LittleEndian.byteOrZero (usetU32 b o w h hsz) (off' + d) =
      LittleEndian.byteOrZero b (off' + d) := fun d hd' => by
    rw [byteOrZero_usetU32]
    split_ifs <;> first | rfl | omega
  unfold LittleEndian.word32
  have h0 := hb 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]

theorem getDigestAt_usetDigest_self (b : ByteArray) (i : Nat) (o : USize) (d : Digest)
    (ho : o.toNat = 32 * i) (h : o.toNat + 32 ≤ b.size) (hsz : b.size < USize.size) :
    getDigestAt (usetDigest b o d h hsz) i = d := by
  unfold getDigestAt usetDigest
  dsimp only
  have e : ∀ k < 32, (o + OfNat.ofNat k).toNat = 32 * i + k := fun k hk => by
    rw [usize_toNat_add_nat o (d := k) (by omega), ho]
  cases d
  congr 1
  · rw [word32_usetU32_disjoint _ _ _ _ _ (by rw [e 28 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 24 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 20 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 16 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 12 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 8 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 4 (by decide)]; omega),
        ← ho, word32_usetU32_self]
  · rw [word32_usetU32_disjoint _ _ _ _ _ (by rw [e 28 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 24 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 20 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 16 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 12 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 8 (by decide)]; omega),
        ← e 4 (by decide), word32_usetU32_self]
  · rw [word32_usetU32_disjoint _ _ _ _ _ (by rw [e 28 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 24 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 20 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 16 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 12 (by decide)]; omega),
        ← e 8 (by decide), word32_usetU32_self]
  · rw [word32_usetU32_disjoint _ _ _ _ _ (by rw [e 28 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 24 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 20 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 16 (by decide)]; omega),
        ← e 12 (by decide), word32_usetU32_self]
  · rw [word32_usetU32_disjoint _ _ _ _ _ (by rw [e 28 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 24 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 20 (by decide)]; omega),
        ← e 16 (by decide), word32_usetU32_self]
  · rw [word32_usetU32_disjoint _ _ _ _ _ (by rw [e 28 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 24 (by decide)]; omega),
        ← e 20 (by decide), word32_usetU32_self]
  · rw [word32_usetU32_disjoint _ _ _ _ _ (by rw [e 28 (by decide)]; omega),
        ← e 24 (by decide), word32_usetU32_self]
  · rw [← e 28 (by decide), word32_usetU32_self]

theorem getDigestAt_usetDigest_ne (b : ByteArray) (i j : Nat) (o : USize) (d : Digest)
    (ho : o.toNat = 32 * i) (h : o.toNat + 32 ≤ b.size) (hsz : b.size < USize.size)
    (hne : j ≠ i) :
    getDigestAt (usetDigest b o d h hsz) j = getDigestAt b j := by
  have hw : ∀ k < 8, LittleEndian.word32 (usetDigest b o d h hsz) (32 * j + 4 * k) =
      LittleEndian.word32 b (32 * j + 4 * k) := fun k hk => by
    unfold usetDigest
    have e : ∀ m < 32, (o + OfNat.ofNat m).toNat = 32 * i + m := fun m hm => by
      rw [usize_toNat_add_nat o (d := m) (by omega), ho]
    rw [word32_usetU32_disjoint _ _ _ _ _ (by rw [e 28 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 24 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 20 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 16 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 12 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 8 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by rw [e 4 (by decide)]; omega),
        word32_usetU32_disjoint _ _ _ _ _ (by omega)]
  unfold getDigestAt
  dsimp only
  have h0 := hw 0 (by decide); simp at h0
  rw [h0, hw 1 (by decide), hw 2 (by decide), hw 3 (by decide),
    hw 4 (by decide), hw 5 (by decide), hw 6 (by decide), hw 7 (by decide)]

theorem byteOrZero_setU32At (b : ByteArray) (off : Nat) (w : UInt32) (h : off + 4 ≤ b.size) (j : Nat) :
    LittleEndian.byteOrZero (setU32At b off w) j =
      if j = off then w.toUInt8
      else if j = off + 1 then (w >>> 8).toUInt8
      else if j = off + 2 then (w >>> 16).toUInt8
      else if j = off + 3 then (w >>> 24).toUInt8
      else LittleEndian.byteOrZero b j := by
  unfold setU32At
  rw [byteOrZero_set! _ _ _ (by simp only [size_set!_eq]; omega),
    byteOrZero_set! _ _ _ (by simp only [size_set!_eq]; omega),
    byteOrZero_set! _ _ _ (by simp only [size_set!_eq]; omega),
    byteOrZero_set! _ _ _ (by omega)]
  split_ifs <;> first | rfl | omega

theorem word32_setU32At_self (b : ByteArray) (off : Nat) (w : UInt32) (h : off + 4 ≤ b.size) :
    LittleEndian.word32 (setU32At b off w) off = w := by
  unfold LittleEndian.word32
  simp only [byteOrZero_setU32At _ _ _ h]
  simp only [↓reduceIte, Nat.add_eq_left, Nat.add_left_cancel_iff,
    OfNat.ofNat_ne_one, Nat.reduceEqDiff]
  exact word32_from_bytes w

theorem word32_setU32At_disjoint (b : ByteArray) (off : Nat) (w : UInt32) (h : off + 4 ≤ b.size)
    {off' : Nat} (hd : off' + 4 ≤ off ∨ off + 4 ≤ off') :
    LittleEndian.word32 (setU32At b off w) off' = LittleEndian.word32 b off' := by
  have hb : ∀ d < 4, LittleEndian.byteOrZero (setU32At b off w) (off' + d) =
      LittleEndian.byteOrZero b (off' + d) := fun d hd' => by
    rw [byteOrZero_setU32At _ _ _ h]
    split_ifs <;> first | rfl | omega
  unfold LittleEndian.word32
  have h0 := hb 0 (by decide); rw [Nat.add_zero] at h0
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]

theorem getDigestAt_setDigestAt_self (b : ByteArray) (i : Nat) (d : Digest)
    (h : 32 * i + 32 ≤ b.size) : getDigestAt (setDigestAt b i d) i = d := by
  unfold getDigestAt setDigestAt
  dsimp only
  cases d
  congr 1
  · rw [word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_self _ _ _ (by omega)]
  · rw [word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_self _ _ _ (by simp [setU32At_size]; omega)]
  · rw [word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_self _ _ _ (by simp [setU32At_size]; omega)]
  · rw [word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_self _ _ _ (by simp [setU32At_size]; omega)]
  · rw [word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_self _ _ _ (by simp [setU32At_size]; omega)]
  · rw [word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_self _ _ _ (by simp [setU32At_size]; omega)]
  · rw [word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_self _ _ _ (by simp [setU32At_size]; omega)]
  · rw [word32_setU32At_self _ _ _ (by simp [setU32At_size]; omega)]

theorem getDigestAt_setDigestAt_ne (b : ByteArray) (i j : Nat) (d : Digest)
    (h : 32 * i + 32 ≤ b.size) (hne : j ≠ i) :
    getDigestAt (setDigestAt b i d) j = getDigestAt b j := by
  have hw : ∀ k < 8, LittleEndian.word32 (setDigestAt b i d) (32 * j + 4 * k) =
      LittleEndian.word32 b (32 * j + 4 * k) := fun k hk => by
    unfold setDigestAt
    rw [word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by simp [setU32At_size]; omega) (by omega),
        word32_setU32At_disjoint _ _ _ (by omega) (by omega)]
  unfold getDigestAt
  dsimp only
  have h0 := hw 0 (by decide); simp at h0
  rw [h0, hw 1 (by decide), hw 2 (by decide), hw 3 (by decide),
    hw 4 (by decide), hw 5 (by decide), hw 6 (by decide), hw 7 (by decide)]

theorem pushWord32_size (b : ByteArray) (w : UInt32) :
    (LittleEndian.pushWord32 b w).size = b.size + 4 := by
  simp [LittleEndian.pushWord32, ByteArray.size_push]

theorem byteOrZero_pushWord32 (b : ByteArray) (w : UInt32) (j : Nat) :
    LittleEndian.byteOrZero (LittleEndian.pushWord32 b w) j =
      if j = b.size then w.toUInt8
      else if j = b.size + 1 then (w >>> 8).toUInt8
      else if j = b.size + 2 then (w >>> 16).toUInt8
      else if j = b.size + 3 then (w >>> 24).toUInt8
      else LittleEndian.byteOrZero b j := by
  unfold LittleEndian.pushWord32
  simp only [byteOrZero_push, ByteArray.size_push]
  split_ifs <;> first | rfl | omega

theorem word32_pushWord32_self (b : ByteArray) (w : UInt32) :
    LittleEndian.word32 (LittleEndian.pushWord32 b w) b.size = w := by
  unfold LittleEndian.word32
  simp only [byteOrZero_pushWord32]
  simp only [↓reduceIte, Nat.add_eq_left, Nat.add_left_cancel_iff,
    OfNat.ofNat_ne_one, Nat.reduceEqDiff]
  exact word32_from_bytes w

theorem word32_pushWord32_lt (b : ByteArray) (w : UInt32) {off : Nat} (ho : off + 4 ≤ b.size) :
    LittleEndian.word32 (LittleEndian.pushWord32 b w) off = LittleEndian.word32 b off := by
  have hb : ∀ d < 4, LittleEndian.byteOrZero (LittleEndian.pushWord32 b w) (off + d) =
      LittleEndian.byteOrZero b (off + d) := fun d hd => by
    rw [byteOrZero_pushWord32]
    split_ifs <;> first | rfl | omega
  unfold LittleEndian.word32
  have h0 := hb 0 (by decide); rw [Nat.add_zero] at h0
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]

theorem pushDigest_size (b : ByteArray) (d : Digest) :
    (pushDigest b d).size = b.size + 32 := by
  simp [pushDigest, pushWord32_size]

theorem getDigestAt_pushDigest_self (b : ByteArray) (i : Nat) (d : Digest) (hb : b.size = 32 * i) :
    getDigestAt (pushDigest b d) i = d := by
  unfold getDigestAt pushDigest
  dsimp only
  cases d
  congr 1
  · rw [word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        ← hb, word32_pushWord32_self]
  · rw [word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        show 32 * i + 4 = (LittleEndian.pushWord32 b _).size by simp [pushWord32_size, hb],
        word32_pushWord32_self]
  · rw [word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        show 32 * i + 8 = (LittleEndian.pushWord32 (LittleEndian.pushWord32 b _) _).size by
          simp [pushWord32_size, hb],
        word32_pushWord32_self]
  · rw [word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        show 32 * i + 12 = (LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32 b _) _) _).size by
          simp [pushWord32_size, hb],
        word32_pushWord32_self]
  · rw [word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        show 32 * i + 16 = (LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32 b _) _) _) _).size by
          simp [pushWord32_size, hb],
        word32_pushWord32_self]
  · rw [word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        show 32 * i + 20 = (LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32 b _) _) _) _) _).size by
          simp [pushWord32_size, hb],
        word32_pushWord32_self]
  · rw [word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        show 32 * i + 24 = (LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32 b _) _) _) _) _) _).size by
          simp [pushWord32_size, hb],
        word32_pushWord32_self]
  · rw [show 32 * i + 28 = (LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32 (LittleEndian.pushWord32 b _) _) _) _) _) _) _).size by
          simp [pushWord32_size, hb],
        word32_pushWord32_self]

theorem getDigestAt_pushDigest_lt (b : ByteArray) (d : Digest) {j : Nat} (hj : 32 * j + 32 ≤ b.size) :
    getDigestAt (pushDigest b d) j = getDigestAt b j := by
  have hw : ∀ k < 8, LittleEndian.word32 (pushDigest b d) (32 * j + 4 * k) =
      LittleEndian.word32 b (32 * j + 4 * k) := fun k hk => by
    unfold pushDigest
    rw [word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by simp [pushWord32_size]; omega),
        word32_pushWord32_lt _ _ (by omega)]
  unfold getDigestAt
  dsimp only
  have h0 := hw 0 (by decide); simp at h0
  rw [h0, hw 1 (by decide), hw 2 (by decide), hw 3 (by decide),
    hw 4 (by decide), hw 5 (by decide), hw 6 (by decide), hw 7 (by decide)]

theorem optUgetU64_eq (p : ByteArray) (o : USize) (n r : Nat)
    (ho : o.toNat = 8 * r) (h : o.toNat + 8 ≤ 8 * n) (hn : 8 * n < USize.size)
    (hp : p.size = 8 * n ∨ p.size = 0) :
    optUgetU64 p o n h hn = getWord p r := by
  unfold optUgetU64 getWord
  split_ifs with hsz
  · rw [ugetU64_eq, ho]
  · rcases hp with h1 | h0
    · exact absurd h1 hsz
    · unfold LittleEndian.word64 LittleEndian.byteOrZero
      simp [h0]

/-! ## Bit-reversal splitting & involution -/

theorem reverseBitsLen_go_add :
    ∀ (bits x acc : Nat),
      reverseBitsLen.go bits x acc = acc * 2 ^ bits + reverseBitsLen.go bits x 0
  | 0, _, acc => by simp [reverseBitsLen.go]
  | bits + 1, x, acc => by
    simp only [reverseBitsLen.go, Nat.mul_zero, Nat.zero_add]
    rw [reverseBitsLen_go_add bits (x / 2) (2 * acc + x % 2),
      reverseBitsLen_go_add bits (x / 2) (x % 2), Nat.pow_succ]
    ring

theorem reverseBitsLen_go_mod :
    ∀ (bits x acc : Nat),
      reverseBitsLen.go bits (x % 2 ^ bits) acc = reverseBitsLen.go bits x acc
  | 0, _, _ => rfl
  | bits + 1, x, acc => by
    simp only [reverseBitsLen.go]
    have hmod : x % 2 ^ (bits + 1) % 2 = x % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm]
      have hdvd : 2 ∣ 2 * 2 ^ bits := Nat.dvd_mul_right 2 (2 ^ bits)
      exact Nat.mod_mod_of_dvd x hdvd
    have hdiv : x % 2 ^ (bits + 1) / 2 = (x / 2) % 2 ^ bits := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ bits) 2]
      have hdm := (Nat.div_add_mod x (2 * 2 ^ bits)).symm
      have hrm : x % (2 * 2 ^ bits) < 2 * 2 ^ bits := Nat.mod_lt _ (by positivity)
      conv_rhs => rw [hdm]
      rw [show 2 * 2 ^ bits * (x / (2 * 2 ^ bits)) = 2 * (2 ^ bits * (x / (2 * 2 ^ bits))) by ring,
          Nat.mul_add_div (by decide : 0 < 2), Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega : x % (2 * 2 ^ bits) / 2 < 2 ^ bits)]
    rw [hmod, hdiv, reverseBitsLen_go_mod bits (x / 2)]

theorem reverseBitsLen_go_split :
    ∀ (k lb x acc : Nat),
      reverseBitsLen.go (k + lb) x acc =
        reverseBitsLen.go lb (x / 2 ^ k) (reverseBitsLen.go k x acc)
  | 0, _, _, _ => by simp [reverseBitsLen.go]
  | k + 1, lb, x, acc => by
    rw [show k + 1 + lb = (k + lb) + 1 by omega]
    simp only [reverseBitsLen.go]
    rw [reverseBitsLen_go_split k lb (x / 2), Nat.div_div_eq_div_mul, ← Nat.pow_succ']

/-- **The algebraic bit-reversal splitting identity:** reversing a `(k + lb)`-bit integer
`q * 2 ^ k + r` (`r < 2 ^ k`) swaps its low `k` bits and high `lb` bits. -/
theorem reverseBitsLen_split (k lb q r : Nat) (hr : r < 2 ^ k) :
    reverseBitsLen (q * 2 ^ k + r) (k + lb) =
      reverseBitsLen r k * 2 ^ lb + reverseBitsLen q lb := by
  unfold reverseBitsLen
  rw [reverseBitsLen_go_split k lb (q * 2 ^ k + r) 0]
  have hdiv : (q * 2 ^ k + r) / 2 ^ k = q := by
    rw [Nat.mul_comm q (2 ^ k), Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : (q * 2 ^ k + r) % 2 ^ k = r := by
    rw [Nat.mul_comm q (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [hdiv, ← reverseBitsLen_go_mod k (q * 2 ^ k + r) 0, hmod, reverseBitsLen_go_add]

theorem reverseBitsLen_lt (x bits : Nat) : reverseBitsLen x bits < 2 ^ bits := by
  unfold reverseBitsLen
  suffices ∀ (b y acc : Nat), reverseBitsLen.go b y acc < (acc + 1) * 2 ^ b by
    simpa using this bits x 0
  intro b
  induction b with
  | zero => intro y acc; simp [reverseBitsLen.go]
  | succ b ih =>
    intro y acc
    simp only [reverseBitsLen.go, Nat.pow_succ]
    have h1 := ih (y / 2) (2 * acc + y % 2)
    have h2 : y % 2 ≤ 1 := by omega
    have h3 : 2 * acc + y % 2 + 1 ≤ 2 * (acc + 1) := by omega
    calc reverseBitsLen.go b (y / 2) (2 * acc + y % 2)
        < (2 * acc + y % 2 + 1) * 2 ^ b := h1
      _ ≤ (2 * (acc + 1)) * 2 ^ b := Nat.mul_le_mul_right _ h3
      _ = (acc + 1) * (2 ^ b * 2) := by ring

theorem reverseBitsLen_succ_low (m r : Nat) (hr : r < 2 ^ m) :
    reverseBitsLen r (m + 1) = 2 * reverseBitsLen r m := by
  have h := reverseBitsLen_split m 1 0 r hr
  have h0 : reverseBitsLen 0 1 = 0 := rfl
  rw [Nat.zero_mul, Nat.zero_add, pow_one, h0, Nat.add_zero] at h
  omega

theorem reverseBitsLen_succ_high (m r : Nat) (hr : r < 2 ^ m) :
    reverseBitsLen (2 ^ m + r) (m + 1) = 2 * reverseBitsLen r m + 1 := by
  have h := reverseBitsLen_split m 1 1 r hr
  have h1 : reverseBitsLen 1 1 = 1 := rfl
  rw [Nat.one_mul, pow_one, h1] at h
  omega

theorem reverseBitsLen_involutive :
    ∀ (bits x : Nat), x < 2 ^ bits → reverseBitsLen (reverseBitsLen x bits) bits = x
  | 0, x, hx => by
    have : x = 0 := by simp at hx; omega
    subst this; rfl
  | bits + 1, x, hx => by
    have hlo : x % 2 < 2 ^ 1 := by omega
    have hsplit : reverseBitsLen x (1 + bits) =
        reverseBitsLen (x % 2) 1 * 2 ^ bits + reverseBitsLen (x / 2) bits := by
      have hx' : x = (x / 2) * 2 ^ 1 + x % 2 := by omega
      conv_lhs => rw [hx']
      exact reverseBitsLen_split 1 bits (x / 2) (x % 2) hlo
    rw [show bits + 1 = 1 + bits by omega, hsplit]
    have h1 : reverseBitsLen (x % 2) 1 = x % 2 := by
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h | h <;> simp [h, reverseBitsLen, reverseBitsLen.go]
    rw [h1, show 1 + bits = bits + 1 by omega]
    rw [reverseBitsLen_split bits 1 (x % 2) (reverseBitsLen (x / 2) bits)
      (reverseBitsLen_lt (x / 2) bits)]
    rw [reverseBitsLen_involutive bits (x / 2) (by rw [Nat.pow_succ] at hx; omega), h1]
    omega

/-! ## Canonical `ByteArray` invariant, tables, packing & DIF NTT correctness -/

/-- A `ByteArray` holds `N` canonical Goldilocks `UInt64` words (exact size `8 * N`). -/
def AllCanonical (b : ByteArray) (N : Nat) : Prop :=
  b.size = 8 * N ∧ ∀ i < N, getWord b i < goldP64

theorem powersU64Go_spec (ω : Goldilocks) :
    ∀ (rem k : Nat) (cur : Goldilocks) (acc : ByteArray),
      acc.size = 8 * k →
      (∀ i < k, getWord acc i < goldP64) →
      let out := powersU64Go ω.val rem cur.val acc
      out.size = 8 * (k + rem) ∧
      (∀ i < k, getWord out i = getWord acc i) ∧
      (∀ j < rem, getWord out (k + j) < goldP64 ∧
        wordToZMod (getWord out (k + j)) = Goldilocks.toZMod cur * (Goldilocks.toZMod ω) ^ j)
  | 0, k, _, acc, hsz, _ => by
    refine ⟨by simpa [powersU64Go] using hsz, fun i _ => rfl, fun j hj => by omega⟩
  | rem + 1, k, cur, acc, hsz, hcan => by
    unfold powersU64Go
    have hmul : gMul cur.val ω.val = (cur * ω).val := gMul_eq cur ω
    rw [hmul]
    have hsz1 : (LittleEndian.pushWord64 acc cur.val).size = 8 * (k + 1) := by
      rw [pushWord64_size, hsz]; omega
    have hcan1 : ∀ i < k + 1, getWord (LittleEndian.pushWord64 acc cur.val) i < goldP64 := by
      intro i hi
      by_cases hlt : i < k
      · unfold getWord
        rw [word64_pushWord64_lt _ _ (by omega)]
        exact hcan i hlt
      · obtain rfl : i = k := by omega
        unfold getWord
        rw [← hsz, word64_pushWord64_self]
        exact cur.canonical
    have ih := powersU64Go_spec ω rem (k + 1) (cur * ω) (LittleEndian.pushWord64 acc cur.val)
      hsz1 hcan1
    refine ⟨by rw [show k + (rem + 1) = k + 1 + rem by omega]; exact ih.1, ?_, ?_⟩
    · intro i hi
      rw [ih.2.1 i (by omega)]
      unfold getWord
      exact word64_pushWord64_lt _ _ (by omega)
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, ih.2.1 k (by omega)]
        unfold getWord
        rw [← hsz, word64_pushWord64_self]
        exact ⟨cur.canonical, by simp [wordToZMod, Goldilocks.toZMod]⟩
      | succ j' =>
        have hstep := ih.2.2 j' (by omega)
        rw [show k + (j' + 1) = (k + 1) + j' by omega]
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2, Goldilocks.toZMod_mul, pow_succ']
        ring

theorem powersU64_spec (ω : Goldilocks) (n : Nat) :
    AllCanonical (powersU64 ω.val n) n ∧
    ∀ j < n, wordToZMod (getWord (powersU64 ω.val n) j) = (Goldilocks.toZMod ω) ^ j := by
  have h := powersU64Go_spec ω n 0 1 (ByteArray.emptyWithCapacity (8 * n))
    (by simp) (fun _ hi => by omega)
  have h1val : (1 : Goldilocks).val = (1 : UInt64) := rfl
  rw [h1val, Nat.zero_add] at h
  unfold powersU64
  refine ⟨⟨h.1, fun i hi => by simpa [Nat.zero_add] using (h.2.2 i hi).1⟩,
    fun j hj => ?_⟩
  have hj' := (h.2.2 j hj).2
  simpa [Nat.zero_add, Goldilocks.toZMod_one] using hj'

theorem twiddleLevels_spec (gen : Nat → Goldilocks) (maxK : Nat) {m : Nat}
    (hm1 : 1 ≤ m) (hm2 : m ≤ maxK) :
    let tw := (twiddleLevels gen maxK).getD m ByteArray.empty
    AllCanonical tw (2 ^ (m - 1)) ∧
    ∀ j < 2 ^ (m - 1), wordToZMod (getWord tw j) = (Goldilocks.toZMod (gen m)) ^ j := by
  have hlt : m < maxK + 1 := by omega
  have hne : m ≠ 0 := by omega
  dsimp only
  simp only [twiddleLevels, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hlt, ↓reduceDIte,
    Option.getD_some, hne, ↓reduceIte]
  exact powersU64_spec (gen m) (2 ^ (m - 1))

theorem packColumnGo_spec (v : Array Goldilocks) :
    ∀ (rem k : Nat) (acc : ByteArray),
      acc.size = 8 * k →
      (∀ i < k, getWord acc i = (v.getD i 0).val) →
      let out := packColumnGo v rem k acc
      out.size = 8 * (k + rem) ∧
      ∀ i < k + rem, getWord out i = (v.getD i 0).val
  | 0, k, acc, hsz, hget => ⟨by simpa [packColumnGo] using hsz, by simpa [packColumnGo] using hget⟩
  | rem + 1, k, acc, hsz, hget => by
    unfold packColumnGo
    have hsz1 : (LittleEndian.pushWord64 acc (v.getD k 0).val).size = 8 * (k + 1) := by
      rw [pushWord64_size, hsz]; omega
    have hget1 : ∀ i < k + 1, getWord (LittleEndian.pushWord64 acc (v.getD k 0).val) i = (v.getD i 0).val := by
      intro i hi
      by_cases hlt : i < k
      · unfold getWord; rw [word64_pushWord64_lt _ _ (by omega)]; exact hget i hlt
      · obtain rfl : i = k := by omega
        unfold getWord; rw [← hsz, word64_pushWord64_self]
    have ih := packColumnGo_spec v rem (k + 1) _ hsz1 hget1
    rw [show k + 1 + rem = k + (rem + 1) by omega] at ih
    exact ih

theorem packColumn_spec (v : Array Goldilocks) (k : Nat) :
    AllCanonical (packColumn v k) (2 ^ k) ∧
    ∀ i < 2 ^ k, getWord (packColumn v k) i = (v.getD i 0).val := by
  have h := packColumnGo_spec v (2 ^ k) 0 (ByteArray.emptyWithCapacity (8 * 2 ^ k))
    (by simp) (fun _ hi => by omega)
  simp only [Nat.zero_add] at h
  unfold packColumn
  refine ⟨⟨h.1, fun i hi => by rw [h.2 i hi]; exact (v.getD i 0).canonical⟩, h.2⟩

/-! ### Butterfly stages & recursive DIF NTT -/

theorem difStageFastLoop_spec (tw : ByteArray) (htwSz : tw.size < USize.size) (N : Nat)
    (htwCan : ∀ j, 8 * j + 8 ≤ tw.size → getWord tw j < goldP64) :
    ∀ (rem j0 off1 off2 : Nat) (twOff b1 b2 : USize) (buf : ByteArray)
      (hbufSz : buf.size < USize.size) (htw hb1 hb2),
      AllCanonical buf N →
      twOff.toNat = 8 * j0 → b1.toNat = 8 * off1 → b2.toNat = 8 * off2 →
      off1 + rem ≤ off2 → off2 + rem ≤ N →
      let out := difStageFastLoop tw htwSz rem twOff b1 b2 buf hbufSz htw hb1 hb2
      AllCanonical out N ∧
      (∀ i < N, (i < off1 ∨ (off1 + rem ≤ i ∧ i < off2) ∨ off2 + rem ≤ i) →
        getWord out i = getWord buf i) ∧
      (∀ d < rem,
        getWord out (off1 + d) = gAdd (getWord buf (off1 + d)) (getWord buf (off2 + d)) ∧
        getWord out (off2 + d) =
          gMul (gSub (getWord buf (off1 + d)) (getWord buf (off2 + d))) (getWord tw (j0 + d)))
  | 0, j0, off1, off2, twOff, b1, b2, buf, hbufSz, htw, hb1, hb2, hcan, _, _, _, _, _ => by
    refine ⟨hcan, fun _ _ _ => rfl, fun d hd => by omega⟩
  | rem + 1, j0, off1, off2, twOff, b1, b2, buf, hbufSz, htw, hb1, hb2, hcan,
      htw0, hb10, hb20, hoff12, hoff2N => by
    unfold difStageFastLoop
    have hu : ugetU64 buf b1 (by omega) hbufSz = getWord buf off1 :=
      ugetU64_eq_getWord buf b1 off1 hb10 (by omega) hbufSz
    have hv : ugetU64 buf b2 (by omega) hbufSz = getWord buf off2 :=
      ugetU64_eq_getWord buf b2 off2 hb20 (by omega) hbufSz
    have hw : ugetU64 tw twOff (by omega) htwSz = getWord tw j0 :=
      ugetU64_eq_getWord tw twOff j0 htw0 (by omega) htwSz
    have hcu : getWord buf off1 < goldP64 := hcan.2 off1 (by omega)
    have hcv : getWord buf off2 < goldP64 := hcan.2 off2 (by omega)
    have hcw : getWord tw j0 < goldP64 := htwCan j0 (by omega)
    let s := gAdd (ugetU64 buf b1 (by omega) hbufSz) (ugetU64 buf b2 (by omega) hbufSz)
    let dval := gMul (gSub (ugetU64 buf b1 (by omega) hbufSz) (ugetU64 buf b2 (by omega) hbufSz))
      (ugetU64 tw twOff (by omega) htwSz)
    have hsEq : s = gAdd (getWord buf off1) (getWord buf off2) := by
      show gAdd _ _ = _; rw [hu, hv]
    have hdEq : dval = gMul (gSub (getWord buf off1) (getWord buf off2)) (getWord tw j0) := by
      show gMul (gSub _ _) _ = _; rw [hu, hv, hw]
    let buf1 := usetU64 buf b1 s (by omega) hbufSz
    let buf2 := usetU64 buf1 b2 dval (by rw [usetU64_size]; omega) (by rw [usetU64_size]; exact hbufSz)
    have hget2 : ∀ i < N, getWord buf2 i =
        if i = off2 then dval else if i = off1 then s else getWord buf i := by
      intro i hi
      by_cases h2 : i = off2
      · rw [h2]
        simp only [↓reduceIte, getWord, buf2]
        conv_lhs => rw [← hb20]
        exact word64_usetU64_self ..
      · simp only [h2, ↓reduceIte, getWord, buf2]
        rw [word64_usetU64_disjoint _ _ _ _ _ (by omega)]
        by_cases h1 : i = off1
        · rw [h1]
          simp only [↓reduceIte, buf1]
          conv_lhs => rw [← hb10]
          exact word64_usetU64_self ..
        · simp only [h1, ↓reduceIte, buf1]
          exact word64_usetU64_disjoint _ _ _ _ _ (by omega)
    have hcan2 : AllCanonical buf2 N := by
      refine ⟨by rw [usetU64_size, usetU64_size, hcan.1], fun i hi => ?_⟩
      rw [hget2 i hi]
      split_ifs
      · rw [hdEq]; exact gMul_lt (gSub_lt hcu hcv) hcw
      · rw [hsEq]; exact gAdd_lt hcu hcv
      · exact hcan.2 i hi
    have ih := difStageFastLoop_spec tw htwSz N htwCan rem (j0 + 1) (off1 + 1) (off2 + 1)
      (twOff + 8) (b1 + 8) (b2 + 8) buf2
      (by rw [usetU64_size, usetU64_size]; exact hbufSz)
      (by rw [usize_toNat_add_nat twOff (d := 8) (by omega)]; omega)
      (by rw [usize_toNat_add_nat b1 (d := 8) (by omega),
              usize_toNat_add_nat b2 (d := 8) (by omega)]; omega)
      (by rw [usetU64_size, usetU64_size, usize_toNat_add_nat b2 (d := 8) (by omega)]; omega)
      hcan2
      (by rw [usize_toNat_add_nat twOff (d := 8) (by omega), htw0]; omega)
      (by rw [usize_toNat_add_nat b1 (d := 8) (by omega), hb10]; omega)
      (by rw [usize_toNat_add_nat b2 (d := 8) (by omega), hb20]; omega)
      (by omega) (by omega)
    refine ⟨ih.1, ?_, ?_⟩
    · intro i hi hout
      rw [ih.2.1 i hi (by omega), hget2 i hi]
      split_ifs <;> first | omega | rfl
    · intro d hd
      cases d with
      | zero =>
        simp only [Nat.add_zero]
        rw [ih.2.1 off1 (by omega) (by omega), ih.2.1 off2 (by omega) (by omega),
          hget2 off1 (by omega), hget2 off2 (by omega)]
        simp only [show off1 ≠ off2 by omega, ↓reduceIte, hsEq, hdEq, and_self]
      | succ d' =>
        have hrec := ih.2.2 d' (by omega)
        rw [show off1 + (d' + 1) = (off1 + 1) + d' by omega,
            show off2 + (d' + 1) = (off2 + 1) + d' by omega,
            show j0 + (d' + 1) = (j0 + 1) + d' by omega]
        rw [hrec.1, hrec.2, hget2 (off1 + 1 + d') (by omega), hget2 (off2 + 1 + d') (by omega)]
        simp only [show off1 + 1 + d' ≠ off2 by omega, show off1 + 1 + d' ≠ off1 by omega,
              show off2 + 1 + d' ≠ off2 by omega, show off2 + 1 + d' ≠ off1 by omega,
              ↓reduceIte, and_self]

theorem difStageSafeLoop_spec (tw : ByteArray) (N : Nat)
    (htwCan : ∀ j, 8 * j + 8 ≤ tw.size → getWord tw j < goldP64) :
    ∀ (rem j0 off half : Nat) (buf : ByteArray),
      AllCanonical buf N →
      8 * (j0 + rem) ≤ tw.size →
      j0 + rem ≤ half →
      off + half + j0 + rem ≤ N →
      let out := difStageSafeLoop tw rem j0 off half buf
      AllCanonical out N ∧
      (∀ i < N, (i < off + j0 ∨ (off + j0 + rem ≤ i ∧ i < off + half + j0) ∨
        off + half + j0 + rem ≤ i) → getWord out i = getWord buf i) ∧
      (∀ d < rem,
        getWord out (off + j0 + d) =
          gAdd (getWord buf (off + j0 + d)) (getWord buf (off + half + j0 + d)) ∧
        getWord out (off + half + j0 + d) =
          gMul (gSub (getWord buf (off + j0 + d)) (getWord buf (off + half + j0 + d)))
            (getWord tw (j0 + d)))
  | 0, _, _, _, buf, hcan, _, _, _ => ⟨hcan, fun _ _ _ => rfl, fun d hd => by omega⟩
  | rem + 1, j0, off, half, buf, hcan, htw, hjh, hN => by
    unfold difStageSafeLoop
    dsimp only
    have hcu : getWord buf (off + j0) < goldP64 := hcan.2 (off + j0) (by omega)
    have hcv : getWord buf (off + half + j0) < goldP64 := hcan.2 (off + half + j0) (by omega)
    have hcw : getWord tw j0 < goldP64 := htwCan j0 (by omega)
    let s := gAdd (getWord buf (off + j0)) (getWord buf (off + half + j0))
    let dval := gMul (gSub (getWord buf (off + j0)) (getWord buf (off + half + j0))) (getWord tw j0)
    let buf1 := setU64At buf (8 * (off + j0)) s
    let buf2 := setU64At buf1 (8 * (off + half + j0)) dval
    have hget2 : ∀ i < N, getWord buf2 i =
        if i = off + half + j0 then dval else if i = off + j0 then s else getWord buf i := by
      intro i hi
      by_cases h2 : i = off + half + j0
      · subst h2
        simp only [↓reduceIte, getWord, buf2]
        exact word64_setU64At_self _ _ _ (by rw [setU64At_size, hcan.1]; omega)
      · simp only [h2, ↓reduceIte, getWord, buf2]
        rw [word64_setU64At_disjoint _ _ _ (by rw [setU64At_size, hcan.1]; omega) (by omega)]
        by_cases h1 : i = off + j0
        · subst h1
          simp only [↓reduceIte, buf1]
          exact word64_setU64At_self _ _ _ (by rw [hcan.1]; omega)
        · simp only [h1, ↓reduceIte, buf1]
          exact word64_setU64At_disjoint _ _ _ (by rw [hcan.1]; omega) (by omega)
    have hcan2 : AllCanonical buf2 N := by
      refine ⟨by rw [setU64At_size, setU64At_size, hcan.1], fun i hi => ?_⟩
      rw [hget2 i hi]
      split_ifs
      · exact gMul_lt (gSub_lt hcu hcv) hcw
      · exact gAdd_lt hcu hcv
      · exact hcan.2 i hi
    have ih := difStageSafeLoop_spec tw N htwCan rem (j0 + 1) off half buf2 hcan2
      (by omega) (by omega) (by omega)
    refine ⟨ih.1, ?_, ?_⟩
    · intro i hi hout
      rw [ih.2.1 i hi (by omega), hget2 i hi]
      split_ifs <;> first | omega | rfl
    · intro d hd
      cases d with
      | zero =>
        simp only [Nat.add_zero]
        rw [ih.2.1 (off + j0) (by omega) (by omega),
          ih.2.1 (off + half + j0) (by omega) (by omega),
          hget2 (off + j0) (by omega), hget2 (off + half + j0) (by omega)]
        simp only [show off + j0 ≠ off + half + j0 by omega, ↓reduceIte, s, dval, and_self]
      | succ d' =>
        have hrec := ih.2.2 d' (by omega)
        rw [show off + j0 + (d' + 1) = off + (j0 + 1) + d' by omega,
            show off + half + j0 + (d' + 1) = off + half + (j0 + 1) + d' by omega,
            show j0 + (d' + 1) = (j0 + 1) + d' by omega]
        rw [hrec.1, hrec.2, hget2 (off + (j0 + 1) + d') (by omega),
          hget2 (off + half + (j0 + 1) + d') (by omega)]
        simp only [show off + (j0 + 1) + d' ≠ off + half + j0 by omega,
              show off + (j0 + 1) + d' ≠ off + j0 by omega,
              show off + half + (j0 + 1) + d' ≠ off + half + j0 by omega,
              show off + half + (j0 + 1) + d' ≠ off + j0 by omega,
              ↓reduceIte, and_self]

/-- Algebraic DIF induction step in `ZMod Goldilocks.order`: combining even/odd halves. -/
theorem dif_step_low {m : Nat} (a : Nat → ZMod Goldilocks.order) (ω : ZMod Goldilocks.order)
    (hneg : ω ^ (2 ^ m) = -1) (r : Nat) (hr : r < 2 ^ m) :
    ∑ j ∈ Finset.range (2 ^ m), (a j + a (j + 2 ^ m)) * (ω ^ 2) ^ (j * reverseBitsLen r m) =
      ∑ i ∈ Finset.range (2 ^ (m + 1)), a i * ω ^ (i * reverseBitsLen r (m + 1)) := by
  rw [Nat.pow_succ, Nat.mul_two, Finset.sum_range_add, reverseBitsLen_succ_low m r hr]
  rw [Finset.sum_congr rfl fun j _ => add_mul (a j) (a (j + 2 ^ m)) _, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, show 2 * (j * reverseBitsLen r m) = j * (2 * reverseBitsLen r m) by ring]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : ω ^ (2 ^ m * (2 * reverseBitsLen r m)) = 1 := by
      rw [pow_mul, hneg, pow_mul, neg_one_sq, one_pow]
    rw [show 2 ^ m + j = j + 2 ^ m by omega, ← pow_mul,
      show (j + 2 ^ m) * (2 * reverseBitsLen r m) =
        2 * (j * reverseBitsLen r m) + 2 ^ m * (2 * reverseBitsLen r m) by ring,
      pow_add, hmul, mul_one]

theorem dif_step_high {m : Nat} (a : Nat → ZMod Goldilocks.order) (ω : ZMod Goldilocks.order)
    (hneg : ω ^ (2 ^ m) = -1) (r : Nat) (hr : r < 2 ^ m) :
    ∑ j ∈ Finset.range (2 ^ m),
        ((a j - a (j + 2 ^ m)) * ω ^ j) * (ω ^ 2) ^ (j * reverseBitsLen r m) =
      ∑ i ∈ Finset.range (2 ^ (m + 1)), a i * ω ^ (i * reverseBitsLen (2 ^ m + r) (m + 1)) := by
  rw [Nat.pow_succ, Nat.mul_two, Finset.sum_range_add, reverseBitsLen_succ_high m r hr]
  have hrew : ∀ j, ((a j - a (j + 2 ^ m)) * ω ^ j) * (ω ^ 2) ^ (j * reverseBitsLen r m) =
      a j * ω ^ (j * (2 * reverseBitsLen r m + 1)) +
        a (2 ^ m + j) * ω ^ ((2 ^ m + j) * (2 * reverseBitsLen r m + 1)) := by
    intro j
    rw [show 2 ^ m + j = j + 2 ^ m by omega]
    have h1 : ω ^ j * (ω ^ 2) ^ (j * reverseBitsLen r m) =
        ω ^ (j * (2 * reverseBitsLen r m + 1)) := by
      rw [← pow_mul, ← pow_add]
      congr 1; ring
    have hmul : ω ^ (2 ^ m * (2 * reverseBitsLen r m + 1)) = -1 := by
      rw [pow_mul, hneg, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    have h2 : ω ^ ((j + 2 ^ m) * (2 * reverseBitsLen r m + 1)) =
        -(ω ^ (j * (2 * reverseBitsLen r m + 1))) := by
      rw [show (j + 2 ^ m) * (2 * reverseBitsLen r m + 1) =
            j * (2 * reverseBitsLen r m + 1) + 2 ^ m * (2 * reverseBitsLen r m + 1) by ring,
          pow_add, hmul, mul_neg_one]
    rw [h2, mul_assoc, h1]
    ring
  rw [Finset.sum_congr rfl fun j _ => hrew j, Finset.sum_add_distrib]

theorem difBase1_getWord (boff : USize) (off N : Nat) (buf : ByteArray)
    (hbufSz : buf.size < USize.size) (hboff : boff.toNat + 16 ≤ buf.size)
    (hboffEq : boff.toNat = 8 * off) (_hsz : buf.size = 8 * N) (i : Nat) :
    getWord (difBase1 boff buf hbufSz hboff) i =
      if i = off + 1 then gSub (getWord buf off) (getWord buf (off + 1))
      else if i = off then gAdd (getWord buf off) (getWord buf (off + 1))
      else getWord buf i := by
  unfold difBase1
  dsimp only
  have hb8 : (boff + 8).toNat = 8 * (off + 1) := by
    rw [usize_toNat_add_nat boff (d := 8) (by omega), hboffEq]; omega
  by_cases h2 : i = off + 1
  · rw [h2]
    simp only [↓reduceIte, getWord]
    conv_lhs => rw [← hb8]
    rw [word64_usetU64_self,
      ugetU64_eq_getWord buf boff off hboffEq (by omega) hbufSz,
      ugetU64_eq_getWord buf (boff + 8) (off + 1) hb8 (by omega) hbufSz]
    rfl
  · simp only [h2, ↓reduceIte, getWord]
    rw [word64_usetU64_disjoint _ _ _ _ _ (by omega)]
    by_cases h1 : i = off
    · rw [h1]
      simp only [↓reduceIte]
      conv_lhs => rw [← hboffEq]
      rw [word64_usetU64_self,
        ugetU64_eq_getWord buf boff off hboffEq (by omega) hbufSz,
        ugetU64_eq_getWord buf (boff + 8) (off + 1) hb8 (by omega) hbufSz]
      rfl
    · simp only [h1, ↓reduceIte]
      exact word64_usetU64_disjoint _ _ _ _ _ (by omega)

theorem difBase2_getWord (w1 : UInt64) (boff : USize) (off N : Nat) (buf : ByteArray)
    (hbufSz : buf.size < USize.size) (hboff : boff.toNat + 32 ≤ buf.size)
    (hboffEq : boff.toNat = 8 * off) (_hsz : buf.size = 8 * N) (i : Nat) :
    let s0 := gAdd (getWord buf off) (getWord buf (off + 2))
    let d0 := gSub (getWord buf off) (getWord buf (off + 2))
    let s1 := gAdd (getWord buf (off + 1)) (getWord buf (off + 3))
    let d1 := gMul (gSub (getWord buf (off + 1)) (getWord buf (off + 3))) w1
    getWord (difBase2 w1 boff buf hbufSz hboff) i =
      if i = off + 3 then gSub d0 d1
      else if i = off + 2 then gAdd d0 d1
      else if i = off + 1 then gSub s0 s1
      else if i = off then gAdd s0 s1
      else getWord buf i := by
  dsimp only
  unfold difBase2
  dsimp only
  have hb8 : (boff + 8).toNat = 8 * (off + 1) := by
    rw [usize_toNat_add_nat boff (d := 8) (by omega), hboffEq]; omega
  have hb16 : (boff + 16).toNat = 8 * (off + 2) := by
    rw [usize_toNat_add_nat boff (d := 16) (by omega), hboffEq]; omega
  have hb24 : (boff + 24).toNat = 8 * (off + 3) := by
    rw [usize_toNat_add_nat boff (d := 24) (by omega), hboffEq]; omega
  by_cases h3 : i = off + 3
  · rw [h3]; simp only [↓reduceIte, getWord]
    conv_lhs => rw [← hb24]
    rw [word64_usetU64_self,
      ugetU64_eq_getWord buf boff off hboffEq (by omega) hbufSz,
      ugetU64_eq_getWord buf (boff + 8) (off + 1) hb8 (by omega) hbufSz,
      ugetU64_eq_getWord buf (boff + 16) (off + 2) hb16 (by omega) hbufSz,
      ugetU64_eq_getWord buf (boff + 24) (off + 3) hb24 (by omega) hbufSz]
    rfl
  · simp only [h3, ↓reduceIte, getWord]
    rw [word64_usetU64_disjoint _ _ _ _ _ (by omega)]
    by_cases h2 : i = off + 2
    · rw [h2]; simp only [↓reduceIte]
      conv_lhs => rw [← hb16]
      rw [word64_usetU64_self,
        ugetU64_eq_getWord buf boff off hboffEq (by omega) hbufSz,
        ugetU64_eq_getWord buf (boff + 8) (off + 1) hb8 (by omega) hbufSz,
        ugetU64_eq_getWord buf (boff + 16) (off + 2) hb16 (by omega) hbufSz,
        ugetU64_eq_getWord buf (boff + 24) (off + 3) hb24 (by omega) hbufSz]
      rfl
    · simp only [h2, ↓reduceIte]
      rw [word64_usetU64_disjoint _ _ _ _ _ (by omega)]
      by_cases h1 : i = off + 1
      · rw [h1]; simp only [↓reduceIte]
        conv_lhs => rw [← hb8]
        rw [word64_usetU64_self,
          ugetU64_eq_getWord buf boff off hboffEq (by omega) hbufSz,
          ugetU64_eq_getWord buf (boff + 8) (off + 1) hb8 (by omega) hbufSz,
          ugetU64_eq_getWord buf (boff + 16) (off + 2) hb16 (by omega) hbufSz,
          ugetU64_eq_getWord buf (boff + 24) (off + 3) hb24 (by omega) hbufSz]
        rfl
      · simp only [h1, ↓reduceIte]
        rw [word64_usetU64_disjoint _ _ _ _ _ (by omega)]
        by_cases h0 : i = off
        · rw [h0]; simp only [↓reduceIte]
          conv_lhs => rw [← hboffEq]
          rw [word64_usetU64_self,
            ugetU64_eq_getWord buf boff off hboffEq (by omega) hbufSz,
            ugetU64_eq_getWord buf (boff + 8) (off + 1) hb8 (by omega) hbufSz,
            ugetU64_eq_getWord buf (boff + 16) (off + 2) hb16 (by omega) hbufSz,
            ugetU64_eq_getWord buf (boff + 24) (off + 3) hb24 (by omega) hbufSz]
          rfl
        · simp only [h0, ↓reduceIte]
          exact word64_usetU64_disjoint _ _ _ _ _ (by omega)

theorem nttDifRecFast_spec (gen : Nat → Goldilocks) (maxK N : Nat)
    (hneg : ∀ m, 1 ≤ m → m ≤ maxK → (Goldilocks.toZMod (gen m)) ^ (2 ^ (m - 1)) = -1)
    (hsq : ∀ m, 1 ≤ m → m < maxK →
      (Goldilocks.toZMod (gen (m + 1))) ^ 2 = Goldilocks.toZMod (gen m))
    (tws : Array ByteArray) (htwsSize : tws.size = maxK + 1)
    (htwsSpec : ∀ m, 1 ≤ m → m ≤ maxK →
      AllCanonical (tws.getD m ByteArray.empty) (2 ^ (m - 1)) ∧
      ∀ j < 2 ^ (m - 1),
        wordToZMod (getWord (tws.getD m ByteArray.empty) j) = (Goldilocks.toZMod (gen m)) ^ j)
    (htw : ∀ j : Fin tws.size, 1 ≤ j.val →
      (tws.getD j.val ByteArray.empty).size = 8 * 2 ^ (j.val - 1))
    (hbufSz : 8 * N < USize.size) :
    ∀ (m : Nat) (hm : m < tws.size) (off : Nat) (boff : USize)
      (hboff : boff.toNat + 8 * 2 ^ m ≤ 8 * N) (buf : { b : ByteArray // b.size = 8 * N }),
      boff.toNat = 8 * off →
      AllCanonical buf.val N →
      let out := (nttDifRecFast tws htw (8 * N) hbufSz m hm boff hboff buf).val
      AllCanonical out N ∧
      (∀ i < N, (i < off ∨ off + 2 ^ m ≤ i) → getWord out i = getWord buf.val i) ∧
      (∀ r < 2 ^ m,
        wordToZMod (getWord out (off + r)) =
          ∑ i ∈ Finset.range (2 ^ m),
            wordToZMod (getWord buf.val (off + i)) *
              (Goldilocks.toZMod (gen m)) ^ (i * reverseBitsLen r m))
  | 0, _, off, boff, _, ⟨buf, hsz⟩, _, hcan => by
    refine ⟨hcan, fun _ _ _ => rfl, fun r hr => ?_⟩
    obtain rfl : r = 0 := by simp at hr; omega
    simp [nttDifRecFast, reverseBitsLen, reverseBitsLen.go]
  | m + 1, hm, off, boff, hboff, ⟨buf, hsz⟩, hboffEq, hcan => by
    have hmle : m + 1 ≤ maxK := by omega
    unfold nttDifRecFast
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceDIte]
      have h16 : boff.toNat + 16 ≤ buf.size := by omega
      have hbufLt : buf.size < USize.size := hsz ▸ hbufSz
      have hcu : getWord buf off < goldP64 := hcan.2 off (by omega)
      have hcv : getWord buf (off + 1) < goldP64 := hcan.2 (off + 1) (by omega)
      have hget : ∀ i, getWord (difBase1 boff buf hbufLt h16) i =
          if i = off + 1 then gSub (getWord buf off) (getWord buf (off + 1))
          else if i = off then gAdd (getWord buf off) (getWord buf (off + 1))
          else getWord buf i :=
        fun i => difBase1_getWord boff off N buf hbufLt h16 hboffEq hsz i
      have hneg1 : Goldilocks.toZMod (gen 1) = -1 := by
        have h := hneg 1 (by omega) hmle; simpa using h
      refine ⟨⟨(difBase1_size ..).trans hsz, fun i hi => ?_⟩, ?_, ?_⟩
      · rw [hget i]; split_ifs
        · exact gSub_lt hcu hcv
        · exact gAdd_lt hcu hcv
        · exact hcan.2 i hi
      · intro i _ hout
        rw [hget i]; split_ifs <;> first | omega | rfl
      · intro r hr
        rw [hget (off + r)]
        have hr01 : r = 0 ∨ r = 1 := by simp at hr; omega
        rcases hr01 with rfl | rfl
        · simp [wordToZMod_gAdd hcu hcv, reverseBitsLen, reverseBitsLen.go, Finset.sum_range_succ]
        · simp [wordToZMod_gSub hcu hcv, hneg1, reverseBitsLen, reverseBitsLen.go,
            Finset.sum_range_succ, sub_eq_add_neg]
    · simp only [hm0, ↓reduceDIte]
      by_cases hm1 : m = 1
      · subst hm1
        simp only [↓reduceDIte]
        have h32 : boff.toNat + 32 ≤ buf.size := by omega
        have hbufLt : buf.size < USize.size := hsz ▸ hbufSz
        have htw2 := htwsSpec 2 (by omega) hmle
        have htw2sz : (tws.getD 2 ByteArray.empty).size = 16 := htw ⟨2, by omega⟩ (by simp)
        have h8val : (8 : USize).toNat = 8 := usize_toNat_ofNat_of_lt (lt_usize_of_lt_pow32 (by decide))
        have hw1Eq : ugetU64 (tws.getD 2 ByteArray.empty) 8
            (by rw [htw2sz, h8val])
            (lt_usize_of_lt_pow32 (by rw [htw2sz]; omega)) =
            getWord (tws.getD 2 ByteArray.empty) 1 :=
          ugetU64_eq_getWord _ 8 1 (by rw [h8val]) _ _
        have ha0 : getWord buf off < goldP64 := hcan.2 off (by omega)
        have ha1 : getWord buf (off + 1) < goldP64 := hcan.2 (off + 1) (by omega)
        have ha2 : getWord buf (off + 2) < goldP64 := hcan.2 (off + 2) (by omega)
        have ha3 : getWord buf (off + 3) < goldP64 := hcan.2 (off + 3) (by omega)
        have hcw1 : getWord (tws.getD 2 ByteArray.empty) 1 < goldP64 := htw2.1.2 1 (by decide)
        have hw1Z : wordToZMod (getWord (tws.getD 2 ByteArray.empty) 1) = Goldilocks.toZMod (gen 2) := by
          simpa using htw2.2 1 (by decide)
        have hneg2 : (Goldilocks.toZMod (gen 2)) ^ 2 = -1 := by
          have h := hneg 2 (by omega) hmle; simpa using h
        let w1 := getWord (tws.getD 2 ByteArray.empty) 1
        let s0 := gAdd (getWord buf off) (getWord buf (off + 2))
        let d0 := gSub (getWord buf off) (getWord buf (off + 2))
        let s1 := gAdd (getWord buf (off + 1)) (getWord buf (off + 3))
        let d1 := gMul (gSub (getWord buf (off + 1)) (getWord buf (off + 3))) w1
        have hcs0 : s0 < goldP64 := gAdd_lt ha0 ha2
        have hcd0 : d0 < goldP64 := gSub_lt ha0 ha2
        have hcs1 : s1 < goldP64 := gAdd_lt ha1 ha3
        have hcd1 : d1 < goldP64 := gMul_lt (gSub_lt ha1 ha3) hcw1
        have hget : ∀ i, getWord (difBase2 w1 boff buf hbufLt h32) i =
            if i = off + 3 then gSub d0 d1
            else if i = off + 2 then gAdd d0 d1
            else if i = off + 1 then gSub s0 s1
            else if i = off then gAdd s0 s1
            else getWord buf i :=
          fun i => difBase2_getWord w1 boff off N buf hbufLt h32 hboffEq hsz i
        rw [hw1Eq]
        refine ⟨⟨(difBase2_size ..).trans hsz, fun i hi => ?_⟩, ?_, ?_⟩
        · rw [hget i]; split_ifs
          · exact gSub_lt hcd0 hcd1
          · exact gAdd_lt hcd0 hcd1
          · exact gSub_lt hcs0 hcs1
          · exact gAdd_lt hcs0 hcs1
          · exact hcan.2 i hi
        · intro i _ hout
          rw [hget i]; split_ifs <;> first | omega | rfl
        · intro r hr
          rw [hget (off + r)]
          have hsum4 : ∀ f : Nat → ZMod Goldilocks.order,
              ∑ i ∈ Finset.range (2 ^ (1 + 1)), f i = f 0 + f 1 + f 2 + f 3 := fun f => by
            rw [show (2 ^ (1 + 1) : Nat) = 4 by decide]
            simp [Finset.sum_range_succ]
          rw [hsum4]
          have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by simp at hr; omega
          rcases hr4 with rfl | rfl | rfl | rfl
          · rw [Nat.add_zero, show reverseBitsLen 0 (1 + 1) = 0 by decide]
            simp only [show ¬ off = off + 3 by omega, show ¬ off = off + 2 by omega,
              show ¬ off = off + 1 by omega, ↓reduceIte, Nat.mul_zero,
              pow_zero, mul_one, wordToZMod_gAdd hcs0 hcs1, s0, s1,
              wordToZMod_gAdd ha0 ha2, wordToZMod_gAdd ha1 ha3]
            ring
          · rw [show reverseBitsLen 1 (1 + 1) = 2 by decide, show (1 + 1 : Nat) = 2 by decide]
            simp only [show ¬ off + 1 = off + 3 by omega, show ¬ off + 1 = off + 2 by omega,
              ↓reduceIte, Nat.add_zero,
              wordToZMod_gSub hcs0 hcs1, s0, s1, wordToZMod_gAdd ha0 ha2, wordToZMod_gAdd ha1 ha3]
            have hp4 : (Goldilocks.toZMod (gen 2)) ^ 4 = 1 := by
              rw [show (4 : Nat) = 2 * 2 by decide, pow_mul, hneg2]; ring
            have hp6 : (Goldilocks.toZMod (gen 2)) ^ 6 = -1 := by
              rw [show (6 : Nat) = 2 * 3 by decide, pow_mul, hneg2]; ring
            rw [show (1 * 2 : Nat) = 2 by decide, show (2 * 2 : Nat) = 4 by decide,
              show (3 * 2 : Nat) = 6 by decide, hneg2, hp4, hp6]; ring
          · rw [show reverseBitsLen 2 (1 + 1) = 1 by decide, show (1 + 1 : Nat) = 2 by decide]
            simp only [show ¬ off + 2 = off + 3 by omega, ↓reduceIte, Nat.add_zero,
              pow_zero, pow_one, mul_one,
              wordToZMod_gAdd hcd0 hcd1, d0, d1, w1, wordToZMod_gSub ha0 ha2,
              wordToZMod_gMul (gSub_lt ha1 ha3) hcw1, wordToZMod_gSub ha1 ha3, hw1Z]
            have hp3 : (Goldilocks.toZMod (gen 2)) ^ 3 = -Goldilocks.toZMod (gen 2) := by
              rw [show (3 : Nat) = 2 + 1 by decide, pow_add, hneg2]; ring
            rw [hneg2, hp3]; ring
          · rw [show reverseBitsLen 3 (1 + 1) = 3 by decide, show (1 + 1 : Nat) = 2 by decide]
            simp only [↓reduceIte, Nat.add_zero,
              wordToZMod_gSub hcd0 hcd1, d0, d1, w1, wordToZMod_gSub ha0 ha2,
              wordToZMod_gMul (gSub_lt ha1 ha3) hcw1, wordToZMod_gSub ha1 ha3, hw1Z]
            have hp3 : (Goldilocks.toZMod (gen 2)) ^ 3 = -Goldilocks.toZMod (gen 2) := by
              rw [show (3 : Nat) = 2 + 1 by decide, pow_add, hneg2]; ring
            have hp6 : (Goldilocks.toZMod (gen 2)) ^ 6 = -1 := by
              rw [show (6 : Nat) = 2 * 3 by decide, pow_mul, hneg2]; ring
            have hp9 : (Goldilocks.toZMod (gen 2)) ^ 9 = Goldilocks.toZMod (gen 2) := by
              rw [show (9 : Nat) = 2 * 4 + 1 by decide, pow_add, pow_mul, hneg2]; ring
            rw [show (1 * 3 : Nat) = 3 by decide, show (2 * 3 : Nat) = 6 by decide,
              show (3 * 3 : Nat) = 9 by decide, hp3, hp6, hp9]; ring
      · simp only [hm1, ↓reduceDIte]
        have hmpos : 1 ≤ m := by omega
        have htwm := htwsSpec (m + 1) (by omega) hmle
        have htwmSz : (tws.getD (m + 1) ByteArray.empty).size = 8 * 2 ^ m := by
          simpa using htwm.1.1
        have htwmCan : ∀ j, 8 * j + 8 ≤ (tws.getD (m + 1) ByteArray.empty).size →
            getWord (tws.getD (m + 1) ByteArray.empty) j < goldP64 := by
          intro j hj
          exact htwm.1.2 j (by rw [htwmSz] at hj; simpa using (show j < 2 ^ m by omega))
        have hbhalfEq : 8 * 2 ^ (m + 1) = 8 * 2 ^ m + 8 * 2 ^ m := by rw [Nat.pow_succ]; omega
        have hbhalfVal : (USize.ofNat (8 * 2 ^ m)).toNat = 8 * 2 ^ m :=
          usize_toNat_ofNat_of_lt (by omega)
        have hboffHalf : (boff + USize.ofNat (8 * 2 ^ m)).toNat = 8 * (off + 2 ^ m) := by
          have hdef : USize.size = 2 ^ System.Platform.numBits := rfl
          rw [USize.toNat_add, hbhalfVal, hboffEq, Nat.mod_eq_of_lt (by omega)]; omega
        have hst := difStageFastLoop_spec (tws.getD (m + 1) ByteArray.empty)
          (by rw [htwmSz]; omega) N htwmCan (2 ^ m) 0 off (off + 2 ^ m) 0 boff
          (boff + USize.ofNat (8 * 2 ^ m)) buf (hsz ▸ hbufSz)
          (by rw [USize.toNat_zero, htwmSz]; omega)
          (by omega) (by omega) hcan
          (by rw [USize.toNat_zero]) hboffEq hboffHalf (by omega) (by omega)
        let buf1 := difStageFastLoop (tws.getD (m + 1) ByteArray.empty) (by rw [htwmSz]; omega)
          (2 ^ m) 0 boff (boff + USize.ofNat (8 * 2 ^ m)) buf (hsz ▸ hbufSz)
          (by rw [USize.toNat_zero, htwmSz]; omega) (by omega) (by omega)
        have hsz1 : buf1.size = 8 * N := hst.1.1
        have ihL := nttDifRecFast_spec gen maxK N hneg hsq tws htwsSize htwsSpec htw hbufSz
          m (by omega) off boff (by omega) ⟨buf1, hsz1⟩ hboffEq hst.1
        let res2 := nttDifRecFast tws htw (8 * N) hbufSz m (by omega) boff (by omega) ⟨buf1, hsz1⟩
        have ihR := nttDifRecFast_spec gen maxK N hneg hsq tws htwsSize htwsSpec htw hbufSz
          m (by omega) (off + 2 ^ m) (boff + USize.ofNat (8 * 2 ^ m)) (by omega) res2 hboffHalf ihL.1
        refine ⟨ihR.1, ?_, ?_⟩
        · intro i hi hout
          rw [ihR.2.1 i hi (by omega), ihL.2.1 i hi (by omega), hst.2.1 i hi (by omega)]
        · intro r hr
          have hnegm : (Goldilocks.toZMod (gen (m + 1))) ^ (2 ^ m) = -1 := by
            have h := hneg (m + 1) (by omega) hmle; simpa using h
          have hsqm : (Goldilocks.toZMod (gen (m + 1))) ^ 2 = Goldilocks.toZMod (gen m) :=
            hsq m hmpos (by omega)
          by_cases hlo : r < 2 ^ m
          · rw [ihR.2.1 (off + r) (by omega) (by omega), ihL.2.2 r hlo, ← hsqm]
            rw [← dif_step_low (fun i => wordToZMod (getWord buf (off + i)))
              (Goldilocks.toZMod (gen (m + 1))) hnegm r hlo]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j < 2 ^ m := Finset.mem_range.mp hj
            rw [(hst.2.2 j hj').1, wordToZMod_gAdd (hcan.2 _ (by omega)) (hcan.2 _ (by omega)),
              show off + 2 ^ m + j = off + (j + 2 ^ m) by omega]
          · obtain ⟨r', rfl⟩ : ∃ r', r = 2 ^ m + r' := ⟨r - 2 ^ m, by omega⟩
            have hr' : r' < 2 ^ m := by rw [Nat.pow_succ] at hr; omega
            rw [show off + (2 ^ m + r') = (off + 2 ^ m) + r' by omega, ihR.2.2 r' hr', ← hsqm]
            rw [← dif_step_high (fun i => wordToZMod (getWord buf (off + i)))
              (Goldilocks.toZMod (gen (m + 1))) hnegm r' hr']
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j < 2 ^ m := Finset.mem_range.mp hj
            rw [ihL.2.1 (off + 2 ^ m + j) (by omega) (by omega), (hst.2.2 j hj').2, Nat.zero_add,
              wordToZMod_gMul (gSub_lt (hcan.2 _ (by omega)) (hcan.2 _ (by omega)))
                (htwm.1.2 j (by simpa using hj')),
              wordToZMod_gSub (hcan.2 _ (by omega)) (hcan.2 _ (by omega)),
              htwm.2 j (by simpa using hj'), show off + 2 ^ m + j = off + (j + 2 ^ m) by omega]

theorem nttDifRecSafe_spec (gen : Nat → Goldilocks) (maxK N : Nat)
    (hneg : ∀ m, 1 ≤ m → m ≤ maxK → (Goldilocks.toZMod (gen m)) ^ (2 ^ (m - 1)) = -1)
    (hsq : ∀ m, 1 ≤ m → m < maxK →
      (Goldilocks.toZMod (gen (m + 1))) ^ 2 = Goldilocks.toZMod (gen m))
    (tws : Array ByteArray)
    (htwsSpec : ∀ m, 1 ≤ m → m ≤ maxK →
      AllCanonical (tws.getD m ByteArray.empty) (2 ^ (m - 1)) ∧
      ∀ j < 2 ^ (m - 1),
        wordToZMod (getWord (tws.getD m ByteArray.empty) j) = (Goldilocks.toZMod (gen m)) ^ j) :
    ∀ (m : Nat), m ≤ maxK → ∀ (off : Nat) (buf : ByteArray),
      AllCanonical buf N → off + 2 ^ m ≤ N →
      let out := nttDifRecSafe tws m off buf
      AllCanonical out N ∧
      (∀ i < N, (i < off ∨ off + 2 ^ m ≤ i) → getWord out i = getWord buf i) ∧
      (∀ r < 2 ^ m,
        wordToZMod (getWord out (off + r)) =
          ∑ i ∈ Finset.range (2 ^ m),
            wordToZMod (getWord buf (off + i)) *
              (Goldilocks.toZMod (gen m)) ^ (i * reverseBitsLen r m))
  | 0, _, off, buf, hcan, _ => by
    refine ⟨hcan, fun _ _ _ => rfl, fun r hr => ?_⟩
    obtain rfl : r = 0 := by simp at hr; omega
    simp [nttDifRecSafe, reverseBitsLen, reverseBitsLen.go]
  | m + 1, hmle, off, buf, hcan, hoffN => by
    unfold nttDifRecSafe
    dsimp only
    have htwm := htwsSpec (m + 1) (by omega) hmle
    have htwmCan : ∀ j, 8 * j + 8 ≤ (tws.getD (m + 1) ByteArray.empty).size →
        getWord (tws.getD (m + 1) ByteArray.empty) j < goldP64 := fun j hj =>
      htwm.1.2 j (by rw [htwm.1.1] at hj; omega)
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hst := difStageSafeLoop_spec (tws.getD (m + 1) ByteArray.empty) N htwmCan
      (2 ^ m) 0 off (2 ^ m) buf hcan (by rw [htwm.1.1]; simp) (by omega) (by omega)
    let buf1 := difStageSafeLoop (tws.getD (m + 1) ByteArray.empty) (2 ^ m) 0 off (2 ^ m) buf
    have ihL := nttDifRecSafe_spec gen maxK N hneg hsq tws htwsSpec m (by omega) off buf1
      hst.1 (by omega)
    let buf2 := nttDifRecSafe tws m off buf1
    have ihR := nttDifRecSafe_spec gen maxK N hneg hsq tws htwsSpec m (by omega) (off + 2 ^ m) buf2
      ihL.1 (by omega)
    refine ⟨ihR.1, ?_, ?_⟩
    · intro i hi hout
      rw [ihR.2.1 i hi (by omega), ihL.2.1 i hi (by omega), hst.2.1 i hi (by omega)]
    · intro r hr
      have hnegm : (Goldilocks.toZMod (gen (m + 1))) ^ (2 ^ m) = -1 := by
        have h := hneg (m + 1) (by omega) hmle; simpa using h
      by_cases hm0 : m = 0
      · subst hm0
        have hr01 : r = 0 ∨ r = 1 := by simp at hr; omega
        have hneg1 : Goldilocks.toZMod (gen 1) = -1 := by simpa using hnegm
        have hsum2 : ∀ f : Nat → ZMod Goldilocks.order,
            ∑ i ∈ Finset.range (2 ^ (0 + 1)), f i = f 0 + f 1 := fun f => by
          rw [show (2 ^ (0 + 1) : Nat) = 2 by decide]
          simp [Finset.sum_range_succ]
        rcases hr01 with rfl | rfl
        · have hrR : getWord (nttDifRecSafe tws 0 (off + 1) buf2) off = getWord buf2 off := by
            simpa only [pow_zero] using ihR.2.1 off (by omega) (by simp)
          have hl0 : wordToZMod (getWord buf2 off) = wordToZMod (getWord buf1 off) := by
            have h := ihL.2.2 0 (by decide)
            simpa only [Nat.add_zero, pow_zero, Finset.sum_range_one, reverseBitsLen,
              reverseBitsLen.go, Nat.mul_zero, mul_one] using h
          have h0 : getWord buf1 off = gAdd (getWord buf off) (getWord buf (off + 1)) := by
            have h : getWord buf1 (off + 0 + 0) =
                gAdd (getWord buf (off + 0 + 0)) (getWord buf (off + 2 ^ 0 + 0 + 0)) :=
              (hst.2.2 0 (by decide)).1
            simpa only [Nat.add_zero, pow_zero] using h
          change wordToZMod (getWord (nttDifRecSafe tws 0 (off + 1) buf2) off) = _
          rw [hrR, hl0, h0, hsum2, show reverseBitsLen 0 (0 + 1) = 0 by decide]
          simp only [Nat.add_zero, Nat.mul_zero, pow_zero, mul_one,
            wordToZMod_gAdd (hcan.2 off (by omega)) (hcan.2 (off + 1) (by omega))]
        · have hr1 : wordToZMod (getWord (nttDifRecSafe tws 0 (off + 1) buf2) (off + 1)) =
              wordToZMod (getWord buf2 (off + 1)) := by
            have h := ihR.2.2 0 (by decide)
            simpa only [Nat.add_zero, pow_zero, Finset.sum_range_one, reverseBitsLen,
              reverseBitsLen.go, Nat.mul_zero, mul_one] using h
          have hL1 : getWord buf2 (off + 1) = getWord buf1 (off + 1) :=
            ihL.2.1 (off + 1) (by omega) (by simp)
          have h0 : getWord buf1 (off + 1) =
              gMul (gSub (getWord buf off) (getWord buf (off + 1)))
                (getWord (tws.getD 1 ByteArray.empty) 0) := by
            have h : getWord buf1 (off + 2 ^ 0 + 0 + 0) =
                gMul (gSub (getWord buf (off + 0 + 0)) (getWord buf (off + 2 ^ 0 + 0 + 0)))
                  (getWord (tws.getD (0 + 1) ByteArray.empty) (0 + 0)) :=
              (hst.2.2 0 (by decide)).2
            simpa only [Nat.add_zero, Nat.zero_add, pow_zero] using h
          have htw0 : wordToZMod (getWord (tws.getD 1 ByteArray.empty) 0) = 1 := by
            simpa using htwm.2 0 (by decide)
          change wordToZMod (getWord (nttDifRecSafe tws 0 (off + 1) buf2) (off + 1)) = _
          rw [hr1, hL1, h0, hsum2, show reverseBitsLen 1 (0 + 1) = 1 by decide,
            show (0 + 1 : Nat) = 1 by decide]
          simp only [Nat.add_zero, pow_zero, pow_one, mul_one,
            wordToZMod_gMul (gSub_lt (hcan.2 off (by omega)) (hcan.2 (off + 1) (by omega)))
              (htwm.1.2 0 (by decide)),
            wordToZMod_gSub (hcan.2 off (by omega)) (hcan.2 (off + 1) (by omega)),
            htw0, hneg1, mul_neg_one, sub_eq_add_neg]
      · have hsqm : (Goldilocks.toZMod (gen (m + 1))) ^ 2 = Goldilocks.toZMod (gen m) :=
          hsq m (by omega) (by omega)
        by_cases hlo : r < 2 ^ m
        · rw [ihR.2.1 (off + r) (by omega) (by omega), ihL.2.2 r hlo, ← hsqm]
          rw [← dif_step_low (fun i => wordToZMod (getWord buf (off + i)))
            (Goldilocks.toZMod (gen (m + 1))) hnegm r hlo]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < 2 ^ m := Finset.mem_range.mp hj
          have hs := (hst.2.2 j hj').1
          simp only [Nat.add_zero] at hs
          rw [hs, wordToZMod_gAdd (hcan.2 _ (by omega)) (hcan.2 _ (by omega)),
            show off + 2 ^ m + j = off + (j + 2 ^ m) by omega]
        · obtain ⟨r', rfl⟩ : ∃ r', r = 2 ^ m + r' := ⟨r - 2 ^ m, by omega⟩
          have hr' : r' < 2 ^ m := by omega
          rw [show off + (2 ^ m + r') = (off + 2 ^ m) + r' by omega, ihR.2.2 r' hr', ← hsqm]
          rw [← dif_step_high (fun i => wordToZMod (getWord buf (off + i)))
            (Goldilocks.toZMod (gen (m + 1))) hnegm r' hr']
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < 2 ^ m := Finset.mem_range.mp hj
          have hd := (hst.2.2 j hj').2
          simp only [Nat.add_zero, Nat.zero_add] at hd
          rw [ihL.2.1 (off + 2 ^ m + j) (by omega) (by omega), hd,
            wordToZMod_gMul (gSub_lt (hcan.2 _ (by omega)) (hcan.2 _ (by omega)))
              (htwm.1.2 j (by simpa using hj')),
            wordToZMod_gSub (hcan.2 _ (by omega)) (hcan.2 _ (by omega)),
            htwm.2 j (by simpa using hj'), show off + 2 ^ m + j = off + (j + 2 ^ m) by omega]

private theorem nttDifRecFast_bufSize_eq (tws : Array ByteArray)
    (htw : ∀ j : Fin tws.size, 1 ≤ j.val → (tws.getD j.val ByteArray.empty).size = 8 * 2 ^ (j.val - 1))
    {n1 n2 : Nat} (heq : n1 = n2) (h1 : n1 < USize.size) (h2 : n2 < USize.size)
    (m : Nat) (hm : m < tws.size) (boff : USize)
    (hb1 : boff.toNat + 8 * 2 ^ m ≤ n1) (hb2 : boff.toNat + 8 * 2 ^ m ≤ n2)
    (buf : ByteArray) (hs1 : buf.size = n1) (hs2 : buf.size = n2) :
    (nttDifRecFast tws htw n1 h1 m hm boff hb1 ⟨buf, hs1⟩).val =
      (nttDifRecFast tws htw n2 h2 m hm boff hb2 ⟨buf, hs2⟩).val := by
  subst heq; rfl

theorem nttDifInPlace_spec (gen : Nat → Goldilocks) (maxK k : Nat) (hk : k ≤ maxK)
    (hneg : ∀ m, 1 ≤ m → m ≤ maxK → (Goldilocks.toZMod (gen m)) ^ (2 ^ (m - 1)) = -1)
    (hsq : ∀ m, 1 ≤ m → m < maxK →
      (Goldilocks.toZMod (gen (m + 1))) ^ 2 = Goldilocks.toZMod (gen m))
    (buf : ByteArray) (hcan : AllCanonical buf (2 ^ k)) :
    let out := nttDifInPlace (twiddleLevels gen maxK) k buf
    AllCanonical out (2 ^ k) ∧
    ∀ r < 2 ^ k,
      wordToZMod (getWord out r) =
        ∑ i ∈ Finset.range (2 ^ k),
          wordToZMod (getWord buf i) *
            (Goldilocks.toZMod (gen k)) ^ (i * reverseBitsLen r k) := by
  have htwsSpec : ∀ m, 1 ≤ m → m ≤ maxK →
      AllCanonical ((twiddleLevels gen maxK).getD m ByteArray.empty) (2 ^ (m - 1)) ∧
      ∀ j < 2 ^ (m - 1),
        wordToZMod (getWord ((twiddleLevels gen maxK).getD m ByteArray.empty) j) =
          (Goldilocks.toZMod (gen m)) ^ j :=
    fun m hm1 hm2 => twiddleLevels_spec gen maxK hm1 hm2
  unfold nttDifInPlace
  split_ifs with h
  · have hres := nttDifRecFast_spec gen maxK (2 ^ k) hneg hsq (twiddleLevels gen maxK)
      (twiddleLevels_size gen maxK) htwsSpec h.2.2.2
      (lt_usize_of_lt_pow32 (by
        have hle : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by omega) h.1; omega))
      k h.2.1 0 0 (by rw [USize.toNat_zero]; omega) ⟨buf, hcan.1⟩ (by rw [USize.toNat_zero]) hcan
    rw [nttDifRecFast_bufSize_eq (twiddleLevels gen maxK) h.2.2.2 hcan.1 _ _ k h.2.1 0 _ _ buf rfl hcan.1]
    exact ⟨hres.1, fun r hr => by simpa [Nat.zero_add] using hres.2.2 r hr⟩
  · have hres := nttDifRecSafe_spec gen maxK (2 ^ k) hneg hsq (twiddleLevels gen maxK) htwsSpec
      k hk 0 buf hcan (by omega)
    exact ⟨hres.1, fun r hr => by simpa [Nat.zero_add] using hres.2.2 r hr⟩

/-! ## Coset factorization (`colToCoeffs` + `cosetEvalCol` = `cosetLde`) -/

private theorem twoAdicGen_eq (m : Nat) :
    TwoAdicOps.twoAdicGenerator (F := Goldilocks) m = Goldilocks.twoAdicGenerator m := rfl

theorem goldilocks_gen_half_neg_one {m : Nat} (hm1 : 1 ≤ m) (hm32 : m ≤ 32) :
    (Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)) ^ (2 ^ (m - 1)) = -1 := by
  have hpr := goldilocks_twoAdicGenerator_isPrimitiveRoot m hm32
  have hm : m = (m - 1) + 1 := by omega
  exact Cryptix.CertiFRI.Ntt.neg_one_of_primitive (hm ▸ hpr)

theorem goldilocks_gen_inv_half_neg_one {m : Nat} (hm1 : 1 ≤ m) (hm32 : m ≤ 32) :
    (Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) ^ (2 ^ (m - 1)) = -1 := by
  rw [Goldilocks.toZMod_inv]
  have hpr := (goldilocks_twoAdicGenerator_isPrimitiveRoot m hm32).inv
  have hm : m = (m - 1) + 1 := by omega
  exact Cryptix.CertiFRI.Ntt.neg_one_of_primitive (hm ▸ hpr)

theorem goldilocks_gen_inv_sq {m : Nat} (hm32 : m < 32) :
    (Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (m + 1))⁻¹) ^ 2 =
      Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹ := by
  rw [twoAdicGen_eq, twoAdicGen_eq, Goldilocks.toZMod_inv, Goldilocks.toZMod_inv, inv_pow,
    goldilocks_twoAdicGenerator_sq m hm32]

theorem goldilocks_gen_pow_blowup (k lb : Nat) (h32 : k + lb ≤ 32) :
    (Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb))) ^ (2 ^ lb) =
      Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k) := by
  induction lb with
  | zero => simp
  | succ lb ih =>
    rw [Nat.pow_succ', pow_mul, show k + (lb + 1) = (k + lb) + 1 by omega,
      twoAdicGen_eq, goldilocks_twoAdicGenerator_sq (k + lb) (by omega)]
    exact ih (by omega)

theorem toZMod_npow (x : Goldilocks) :
    ∀ n, Goldilocks.toZMod (npow x n) = (Goldilocks.toZMod x) ^ n
  | 0 => by rw [npow, Goldilocks.toZMod_one, pow_zero]
  | n + 1 => by rw [npow, Goldilocks.toZMod_mul, toZMod_npow x n, pow_succ]

theorem scaleBitRevFastLoop_spec (buf : ByteArray) (k : Nat) (shift : Goldilocks)
    (hbufSz : buf.size < USize.size) (hbufLen : 8 * 2 ^ k ≤ buf.size)
    (hbufCan : ∀ r < 2 ^ k, getWord buf r < goldP64) :
    ∀ (rem i : Nat) (cur : Goldilocks) (acc : ByteArray),
      acc.size = 8 * i →
      (∀ t < i, getWord acc t < goldP64) →
      let out := scaleBitRevFastLoop buf k shift.val hbufSz hbufLen rem i cur.val acc
      out.size = 8 * (i + rem) ∧
      (∀ t < i, getWord out t = getWord acc t) ∧
      (∀ d < rem, getWord out (i + d) < goldP64 ∧
        wordToZMod (getWord out (i + d)) =
          wordToZMod (getWord buf (reverseBitsLen (i + d) k)) *
            (Goldilocks.toZMod cur * (Goldilocks.toZMod shift) ^ d))
  | 0, i, _, acc, hsz, _ => ⟨by simpa [scaleBitRevFastLoop] using hsz, fun _ _ => rfl, fun d hd => by omega⟩
  | rem + 1, i, cur, acc, hsz, hcan => by
    unfold scaleBitRevFastLoop
    dsimp only
    have hrev : reverseBitsLen i k < 2 ^ k := reverseBitsLen_lt i k
    simp only [hrev, ↓reduceDIte]
    have hoff : (USize.ofNat (8 * reverseBitsLen i k)).toNat = 8 * reverseBitsLen i k :=
      usize_toNat_ofNat_of_lt (by omega)
    have hwEq : ugetU64 buf (USize.ofNat (8 * reverseBitsLen i k)) (by omega) hbufSz =
        getWord buf (reverseBitsLen i k) :=
      ugetU64_eq_getWord buf _ _ hoff (by omega) hbufSz
    rw [hwEq, gMul_eq cur shift]
    have hcw : getWord buf (reverseBitsLen i k) < goldP64 := hbufCan _ hrev
    let vword := gMul (getWord buf (reverseBitsLen i k)) cur.val
    have hvalCan : vword < goldP64 := gMul_lt hcw cur.canonical
    have hsz1 : (LittleEndian.pushWord64 acc vword).size = 8 * (i + 1) := by
      rw [pushWord64_size, hsz]; omega
    have hcan1 : ∀ t < i + 1, getWord (LittleEndian.pushWord64 acc vword) t < goldP64 := by
      intro t ht
      by_cases hlt : t < i
      · unfold getWord; rw [word64_pushWord64_lt _ _ (by omega)]; exact hcan t hlt
      · obtain rfl : t = i := by omega
        unfold getWord; rw [← hsz, word64_pushWord64_self]; exact hvalCan
    have ih := scaleBitRevFastLoop_spec buf k shift hbufSz hbufLen hbufCan
      rem (i + 1) (cur * shift) (LittleEndian.pushWord64 acc vword) hsz1 hcan1
    refine ⟨by rw [show i + (rem + 1) = i + 1 + rem by omega]; exact ih.1, ?_, ?_⟩
    · intro t ht
      rw [ih.2.1 t (by omega)]
      unfold getWord; exact word64_pushWord64_lt _ _ (by omega)
    · intro d hd
      cases d with
      | zero =>
        simp only [Nat.add_zero]
        have hpush : getWord (LittleEndian.pushWord64 acc vword) i = vword := by
          unfold getWord; rw [← hsz, word64_pushWord64_self]
        rw [ih.2.1 i (by omega), hpush]
        refine ⟨hvalCan, ?_⟩
        dsimp only [vword]
        rw [wordToZMod_gMul hcw cur.canonical, pow_zero, mul_one]; rfl
      | succ d' =>
        have hstep := ih.2.2 d' (by omega)
        rw [show i + (d' + 1) = (i + 1) + d' by omega]
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2, Goldilocks.toZMod_mul, pow_succ']; ring

theorem scaleBitRevSafeLoop_spec (buf : ByteArray) (k : Nat) (shift : Goldilocks)
    (hbufCan : ∀ r < 2 ^ k, getWord buf r < goldP64) :
    ∀ (rem i : Nat) (cur : Goldilocks) (acc : ByteArray),
      acc.size = 8 * i →
      (∀ t < i, getWord acc t < goldP64) →
      let out := scaleBitRevSafeLoop buf k shift.val rem i cur.val acc
      out.size = 8 * (i + rem) ∧
      (∀ t < i, getWord out t = getWord acc t) ∧
      (∀ d < rem, getWord out (i + d) < goldP64 ∧
        wordToZMod (getWord out (i + d)) =
          wordToZMod (getWord buf (reverseBitsLen (i + d) k)) *
            (Goldilocks.toZMod cur * (Goldilocks.toZMod shift) ^ d))
  | 0, i, _, acc, hsz, _ => ⟨by simpa [scaleBitRevSafeLoop] using hsz, fun _ _ => rfl, fun d hd => by omega⟩
  | rem + 1, i, cur, acc, hsz, hcan => by
    unfold scaleBitRevSafeLoop
    dsimp only
    rw [gMul_eq cur shift]
    have hcw : getWord buf (reverseBitsLen i k) < goldP64 := hbufCan _ (reverseBitsLen_lt i k)
    let vword := gMul (getWord buf (reverseBitsLen i k)) cur.val
    have hvalCan : vword < goldP64 := gMul_lt hcw cur.canonical
    have hsz1 : (LittleEndian.pushWord64 acc vword).size = 8 * (i + 1) := by
      rw [pushWord64_size, hsz]; omega
    have hcan1 : ∀ t < i + 1, getWord (LittleEndian.pushWord64 acc vword) t < goldP64 := by
      intro t ht
      by_cases hlt : t < i
      · unfold getWord; rw [word64_pushWord64_lt _ _ (by omega)]; exact hcan t hlt
      · obtain rfl : t = i := by omega
        unfold getWord; rw [← hsz, word64_pushWord64_self]; exact hvalCan
    have ih := scaleBitRevSafeLoop_spec buf k shift hbufCan
      rem (i + 1) (cur * shift) (LittleEndian.pushWord64 acc vword) hsz1 hcan1
    refine ⟨by rw [show i + (rem + 1) = i + 1 + rem by omega]; exact ih.1, ?_, ?_⟩
    · intro t ht
      rw [ih.2.1 t (by omega)]
      unfold getWord; exact word64_pushWord64_lt _ _ (by omega)
    · intro d hd
      cases d with
      | zero =>
        simp only [Nat.add_zero]
        have hpush : getWord (LittleEndian.pushWord64 acc vword) i = vword := by
          unfold getWord; rw [← hsz, word64_pushWord64_self]
        rw [ih.2.1 i (by omega), hpush]
        refine ⟨hvalCan, ?_⟩
        dsimp only [vword]
        rw [wordToZMod_gMul hcw cur.canonical, pow_zero, mul_one]; rfl
      | succ d' =>
        have hstep := ih.2.2 d' (by omega)
        rw [show i + (d' + 1) = (i + 1) + d' by omega]
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2, Goldilocks.toZMod_mul, pow_succ']; ring

theorem twistCopyFastLoop_spec (coeff : ByteArray) (step : Goldilocks)
    (hsz : coeff.size < USize.size) (hcan : ∀ i, 8 * i + 8 ≤ coeff.size → getWord coeff i < goldP64) :
    ∀ (rem i : Nat) (off : USize) (cur : Goldilocks) (hoff : off.toNat + 8 * rem ≤ coeff.size)
      (acc : ByteArray),
      off.toNat = 8 * i → acc.size = 8 * i →
      (∀ t < i, getWord acc t < goldP64) →
      let out := twistCopyFastLoop coeff step.val hsz rem off cur.val hoff acc
      out.size = 8 * (i + rem) ∧
      (∀ t < i, getWord out t = getWord acc t) ∧
      (∀ d < rem, getWord out (i + d) < goldP64 ∧
        wordToZMod (getWord out (i + d)) =
          wordToZMod (getWord coeff (i + d)) * (Goldilocks.toZMod cur * (Goldilocks.toZMod step) ^ d))
  | 0, i, _, _, _, acc, _, hacc, _ =>
    ⟨by simpa [twistCopyFastLoop] using hacc, fun _ _ => rfl, fun d hd => by omega⟩
  | rem + 1, i, off, cur, hoff, acc, hoffEq, hacc, haccCan => by
    unfold twistCopyFastLoop
    dsimp only
    have haEq : ugetU64 coeff off (by omega) hsz = getWord coeff i := by
      rw [ugetU64_eq, hoffEq]; rfl
    rw [haEq, gMul_eq cur step]
    have hca : getWord coeff i < goldP64 := hcan i (by omega)
    let vword := gMul (getWord coeff i) cur.val
    have hvalCan : vword < goldP64 := gMul_lt hca cur.canonical
    have hsz1 : (LittleEndian.pushWord64 acc vword).size = 8 * (i + 1) := by
      rw [pushWord64_size, hacc]; omega
    have hcan1 : ∀ t < i + 1, getWord (LittleEndian.pushWord64 acc vword) t < goldP64 := by
      intro t ht
      by_cases hlt : t < i
      · unfold getWord; rw [word64_pushWord64_lt _ _ (by omega)]; exact haccCan t hlt
      · obtain rfl : t = i := by omega
        unfold getWord; rw [← hacc, word64_pushWord64_self]; exact hvalCan
    have ih := twistCopyFastLoop_spec coeff step hsz hcan rem (i + 1) (off + 8) (cur * step)
      (by rw [usize_toNat_add_nat off (d := 8) (by omega)]; omega)
      (LittleEndian.pushWord64 acc vword)
      (by rw [usize_toNat_add_nat off (d := 8) (by omega), hoffEq]; omega) hsz1 hcan1
    refine ⟨by rw [show i + (rem + 1) = i + 1 + rem by omega]; exact ih.1, ?_, ?_⟩
    · intro t ht
      rw [ih.2.1 t (by omega)]
      unfold getWord; exact word64_pushWord64_lt _ _ (by omega)
    · intro d hd
      cases d with
      | zero =>
        simp only [Nat.add_zero]
        have hpush : getWord (LittleEndian.pushWord64 acc vword) i = vword := by
          unfold getWord; rw [← hacc, word64_pushWord64_self]
        rw [ih.2.1 i (by omega), hpush]
        refine ⟨hvalCan, ?_⟩
        dsimp only [vword]
        rw [wordToZMod_gMul hca cur.canonical, pow_zero, mul_one]; rfl
      | succ d' =>
        have hstep := ih.2.2 d' (by omega)
        rw [show i + (d' + 1) = (i + 1) + d' by omega]
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2, Goldilocks.toZMod_mul, pow_succ']; ring

theorem twistCopySafeLoop_spec (coeff : ByteArray) (step : Goldilocks)
    (hcan : ∀ i, 8 * i + 8 ≤ coeff.size → getWord coeff i < goldP64) :
    ∀ (rem i : Nat) (cur : Goldilocks) (acc : ByteArray),
      8 * (i + rem) ≤ coeff.size → acc.size = 8 * i →
      (∀ t < i, getWord acc t < goldP64) →
      let out := twistCopySafeLoop coeff step.val rem i cur.val acc
      out.size = 8 * (i + rem) ∧
      (∀ t < i, getWord out t = getWord acc t) ∧
      (∀ d < rem, getWord out (i + d) < goldP64 ∧
        wordToZMod (getWord out (i + d)) =
          wordToZMod (getWord coeff (i + d)) * (Goldilocks.toZMod cur * (Goldilocks.toZMod step) ^ d))
  | 0, i, _, acc, _, hacc, _ =>
    ⟨by simpa [twistCopySafeLoop] using hacc, fun _ _ => rfl, fun d hd => by omega⟩
  | rem + 1, i, cur, acc, hlen, hacc, haccCan => by
    unfold twistCopySafeLoop
    dsimp only
    rw [gMul_eq cur step]
    have hca : getWord coeff i < goldP64 := hcan i (by omega)
    let vword := gMul (getWord coeff i) cur.val
    have hvalCan : vword < goldP64 := gMul_lt hca cur.canonical
    have hsz1 : (LittleEndian.pushWord64 acc vword).size = 8 * (i + 1) := by
      rw [pushWord64_size, hacc]; omega
    have hcan1 : ∀ t < i + 1, getWord (LittleEndian.pushWord64 acc vword) t < goldP64 := by
      intro t ht
      by_cases hlt : t < i
      · unfold getWord; rw [word64_pushWord64_lt _ _ (by omega)]; exact haccCan t hlt
      · obtain rfl : t = i := by omega
        unfold getWord; rw [← hacc, word64_pushWord64_self]; exact hvalCan
    have ih := twistCopySafeLoop_spec coeff step hcan rem (i + 1) (cur * step)
      (LittleEndian.pushWord64 acc vword) (by omega) hsz1 hcan1
    refine ⟨by rw [show i + (rem + 1) = i + 1 + rem by omega]; exact ih.1, ?_, ?_⟩
    · intro t ht
      rw [ih.2.1 t (by omega)]
      unfold getWord; exact word64_pushWord64_lt _ _ (by omega)
    · intro d hd
      cases d with
      | zero =>
        simp only [Nat.add_zero]
        have hpush : getWord (LittleEndian.pushWord64 acc vword) i = vword := by
          unfold getWord; rw [← hacc, word64_pushWord64_self]
        rw [ih.2.1 i (by omega), hpush]
        refine ⟨hvalCan, ?_⟩
        dsimp only [vword]
        rw [wordToZMod_gMul hca cur.canonical, pow_zero, mul_one]; rfl
      | succ d' =>
        have hstep := ih.2.2 d' (by omega)
        rw [show i + (d' + 1) = (i + 1) + d' by omega]
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2, Goldilocks.toZMod_mul, pow_succ']; ring

/-- **Phase 1 + Phase 2 equals `FixedKeygen.cosetLde` at every bit-reversed leaf index.** -/
theorem cosetEvalCol_colToCoeffs_spec (maxK k lb : Nat) (hk : k ≤ maxK)
    (h32 : k + lb ≤ 32) (hmax32 : maxK ≤ 32) (v : Array Goldilocks)
    (q : Nat) (_hq : q < 2 ^ lb) :
    let twInv := twiddleLevels (fun m => (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) maxK
    let twFwd := twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK
    let nInv := ((fieldOfNat (2 ^ k) : Goldilocks)⁻¹).val
    let shift := (TwoAdicOps.cosetShift (F := Goldilocks)).val
    let coeff := colToCoeffs twInv k nInv shift v
    let u := reverseBitsLen q lb
    let cosetStep := (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) u).val
    let out := cosetEvalCol twFwd k cosetStep coeff
    AllCanonical out (2 ^ k) ∧
    ∀ r < 2 ^ k,
      getWord out r =
        (entryAt (extend 0 k lb (ldeTables k lb) v) (reverseBitsLen (q * 2 ^ k + r) (k + lb))).val := by
  dsimp only
  set twInv := twiddleLevels (fun m => (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) maxK
  set twFwd := twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK
  set nInvG : Goldilocks := (fieldOfNat (2 ^ k) : Goldilocks)⁻¹
  set shiftG : Goldilocks := TwoAdicOps.cosetShift (F := Goldilocks)
  -- Step 1: packColumn + inverse DIF NTT
  have hpack := packColumn_spec v k
  have hinv := nttDifInPlace_spec
    (fun m => (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) maxK k hk
    (fun m hm1 hm2 => goldilocks_gen_inv_half_neg_one hm1 (by omega))
    (fun m _ hm2 => goldilocks_gen_inv_sq (by omega))
    (packColumn v k) hpack.1
  set invBuf := nttDifInPlace twInv k (packColumn v k)
  -- Step 2: scaleBitRev -> coeff
  have hcoeff : AllCanonical (colToCoeffs twInv k nInvG.val shiftG.val v) (2 ^ k) ∧
      ∀ i < 2 ^ k,
        wordToZMod (getWord (colToCoeffs twInv k nInvG.val shiftG.val v) i) =
          Goldilocks.toZMod nInvG *
            (∑ l ∈ Finset.range (2 ^ k),
              Goldilocks.toZMod (v.getD l 0) *
                (Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹) ^ (l * i)) *
            (Goldilocks.toZMod shiftG) ^ i := by
    unfold colToCoeffs
    dsimp only
    have hinvSpec : ∀ i < 2 ^ k,
        wordToZMod (getWord invBuf (reverseBitsLen i k)) =
          ∑ l ∈ Finset.range (2 ^ k),
            Goldilocks.toZMod (v.getD l 0) *
              (Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹) ^ (l * i) := by
      intro i hi
      rw [hinv.2 (reverseBitsLen i k) (reverseBitsLen_lt i k), reverseBitsLen_involutive k i hi]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [hpack.2 l (Finset.mem_range.mp hl)]; rfl
    split_ifs with h
    · have hinvSz : invBuf.size = 8 * 2 ^ k := hinv.1.1
      have hsc := scaleBitRevFastLoop_spec invBuf k shiftG
        (lt_usize_of_lt_pow32 (by
          have hle : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by omega) h.1; omega))
        (by omega) hinv.1.2 (2 ^ k) 0 nInvG (ByteArray.emptyWithCapacity (8 * 2 ^ k))
        (by simp) (fun _ ht => by omega)
      refine ⟨⟨by simpa using hsc.1, fun i hi => by simpa using (hsc.2.2 i hi).1⟩, fun i hi => ?_⟩
      have hsc_i := (hsc.2.2 i hi).2
      simp only [Nat.zero_add] at hsc_i
      rw [hsc_i, hinvSpec i hi]; ring
    · have hsc := scaleBitRevSafeLoop_spec invBuf k shiftG hinv.1.2 (2 ^ k) 0 nInvG
        (ByteArray.emptyWithCapacity (8 * 2 ^ k)) (by simp) (fun _ ht => by omega)
      refine ⟨⟨by simpa using hsc.1, fun i hi => by simpa using (hsc.2.2 i hi).1⟩, fun i hi => ?_⟩
      have hsc_i := (hsc.2.2 i hi).2
      simp only [Nat.zero_add] at hsc_i
      rw [hsc_i, hinvSpec i hi]; ring
  set coeff := colToCoeffs twInv k nInvG.val shiftG.val v
  -- Step 3: twistCopy + forward DIF NTT
  set u := reverseBitsLen q lb
  set stepG : Goldilocks := npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) u
  have htwCan : ∀ i, 8 * i + 8 ≤ coeff.size → getWord coeff i < goldP64 := fun i hi =>
    hcoeff.1.2 i (by rw [hcoeff.1.1] at hi; omega)
  have h1val : (1 : Goldilocks).val = (1 : UInt64) := rfl
  let twisted : ByteArray :=
    if h : k ≤ 28 ∧ coeff.size = 8 * 2 ^ k then
      twistCopyFastLoop coeff stepG.val
        (by have hle : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by omega) h.1
            have := USize.le_size; omega)
        (2 ^ k) 0 1 (by rw [USize.toNat_zero]; omega) (ByteArray.emptyWithCapacity (8 * 2 ^ k))
    else
      twistCopySafeLoop coeff stepG.val (2 ^ k) 0 1 (ByteArray.emptyWithCapacity (8 * 2 ^ k))
  have htwisted : AllCanonical twisted (2 ^ k) ∧
      ∀ i < 2 ^ k, wordToZMod (getWord twisted i) = wordToZMod (getWord coeff i) * (Goldilocks.toZMod stepG) ^ i := by
    dsimp only [twisted]
    split_ifs with h
    · have htc := twistCopyFastLoop_spec coeff stepG
        (by have hle : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by omega) h.1
            have := USize.le_size; omega)
        htwCan (2 ^ k) 0 0 1 (by rw [USize.toNat_zero]; omega)
        (ByteArray.emptyWithCapacity (8 * 2 ^ k)) (by rw [USize.toNat_zero]) (by simp)
        (fun _ ht => by omega)
      rw [h1val] at htc
      refine ⟨⟨by simpa [Nat.zero_add] using htc.1, fun i hi => by simpa [Nat.zero_add] using (htc.2.2 i hi).1⟩, fun i hi => ?_⟩
      simpa [Nat.zero_add, Goldilocks.toZMod_one] using (htc.2.2 i hi).2
    · have htc := twistCopySafeLoop_spec coeff stepG htwCan (2 ^ k) 0 1
        (ByteArray.emptyWithCapacity (8 * 2 ^ k)) (by rw [hcoeff.1.1]; omega) (by simp)
        (fun _ ht => by omega)
      rw [h1val] at htc
      refine ⟨⟨by simpa [Nat.zero_add] using htc.1, fun i hi => by simpa [Nat.zero_add] using (htc.2.2 i hi).1⟩, fun i hi => ?_⟩
      simpa [Nat.zero_add, Goldilocks.toZMod_one] using (htc.2.2 i hi).2
  have hfwd := nttDifInPlace_spec
    (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK k hk
    (fun m hm1 hm2 => goldilocks_gen_half_neg_one hm1 (by omega))
    (fun m _ hm2 => goldilocks_twoAdicGenerator_sq m (by omega))
    twisted htwisted.1
  have hcosetEq : cosetEvalCol twFwd k stepG.val coeff = nttDifInPlace twFwd k twisted := rfl
  rw [hcosetEq]
  refine ⟨hfwd.1, fun r hr => ?_⟩
  apply wordToZMod_inj (hfwd.1.2 r hr)
    (entryAt (extend 0 k lb (ldeTables k lb) v) (reverseBitsLen (q * 2 ^ k + r) (k + lb))).canonical
  change wordToZMod (getWord (nttDifInPlace twFwd k twisted) r) =
    Goldilocks.toZMod (entryAt (extend 0 k lb (ldeTables k lb) v) (reverseBitsLen (q * 2 ^ k + r) (k + lb)))
  rw [hfwd.2 r hr]
  -- Evaluate the RHS (`cosetLde`) in `ZMod Goldilocks.order` via `FixedKeygenFast.toModel_nttGo`
  unfold entryAt extend
  rw [cosetLdePar_eq]
  unfold cosetLde ldeTables
  dsimp only
  have he : reverseBitsLen (q * 2 ^ k + r) (k + lb) < 2 ^ (k + lb) :=
    reverseBitsLen_lt (q * 2 ^ k + r) (k + lb)
  let padded : Array Goldilocks := Array.ofFn (n := 2 ^ (k + lb)) fun i =>
    if i.val < 2 ^ k then
      nInvG * (nttGo (powers (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹ (2 ^ k)) k 1 v).getD i.val 0 *
        (powers shiftG (2 ^ k)).getD i.val 0
    else 0
  have hnttFwd := Cryptix.CertiFRI.P3.FixedKeygenFast.toModel_nttGo goldilocks_refines
    (powers (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) (2 ^ (k + lb)))
    (k + lb) 1 (Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)))
    padded (fun j hj => by
        rw [mul_one]
        exact Cryptix.CertiFRI.P3.FixedKeygenFast.toModel_powers goldilocks_refines _ hj.le)
    (fun m' hm => by
      have hpr := goldilocks_twoAdicGenerator_isPrimitiveRoot (k + lb) h32
      exact Cryptix.CertiFRI.Ntt.neg_one_of_primitive (hm ▸ hpr))
    (reverseBitsLen (q * 2 ^ k + r) (k + lb)) he
  have hnttInv : ∀ i < 2 ^ k,
      Goldilocks.toZMod ((nttGo (powers (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹ (2 ^ k)) k 1 v).getD i 0) =
        ∑ l ∈ Finset.range (2 ^ k),
          Goldilocks.toZMod (v.getD l 0) *
            (Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹) ^ (l * i) :=
    fun i hi =>
      Cryptix.CertiFRI.P3.FixedKeygenFast.toModel_nttGo goldilocks_refines
        (powers (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹ (2 ^ k))
        k 1 (Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹)
        v (fun j hj => by
            rw [mul_one]
            exact Cryptix.CertiFRI.P3.FixedKeygenFast.toModel_powers goldilocks_refines _ hj.le)
        (fun m' hm => by
          have h1 := goldilocks_gen_inv_half_neg_one (m := k) (by omega) (by omega)
          simpa [hm] using h1)
        i hi
  change _ = goldilocks_refines.toModel _
  rw [hnttFwd]
  have hle : 2 ^ k ≤ 2 ^ (k + lb) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [show 2 ^ (k + lb) = 2 ^ k + (2 ^ (k + lb) - 2 ^ k) by omega, Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range (2 ^ (k + lb) - 2 ^ k),
      goldilocks_refines.toModel (padded.getD (2 ^ k + x) 0) *
        (Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb))) ^
          ((2 ^ k + x) * reverseBitsLen (q * 2 ^ k + r) (k + lb)) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hlt : 2 ^ k + x < 2 ^ (k + lb) := by
      have := Finset.mem_range.mp hx; omega
    dsimp only [padded]
    rw [getD_ofFn _ _ _ hlt]
    simp [show ¬ 2 ^ k + x < 2 ^ k by omega, goldilocks_refines.map_zero]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < 2 ^ k := Finset.mem_range.mp hi
  dsimp only [padded]
  rw [htwisted.2 i hi', hcoeff.2 i hi', getD_ofFn _ _ _ (by omega)]
  simp only [hi', ↓reduceIte]
  have htoM : ∀ x : Goldilocks, goldilocks_refines.toModel x = x.toZMod := fun _ => rfl
  rw [goldilocks_refines.map_mul, goldilocks_refines.map_mul,
    Cryptix.CertiFRI.P3.FixedKeygenFast.toModel_powers goldilocks_refines shiftG hi'.le,
    htoM, htoM, hnttInv i hi']
  rw [reverseBitsLen_split k lb q r hr, toZMod_npow, ← goldilocks_gen_pow_blowup k lb h32]
  conv_lhs => rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  congr 1
  dsimp only [u]
  ring

/-! ## Flat `CvTree` BLAKE3 & Merkle frontier correctness -/

theorem streamState_stack_nil (key : Digest) (flags : UInt32) (block : Nat → Block) :
    ∀ b < 16, (streamState key flags block b).stack = []
  | 0, _ => rfl
  | b + 1, hb => by
    unfold streamState absorbBlock
    rw [ite_eq_right (show ¬ b % 16 = 15 by omega)]
    exact streamState_stack_nil key flags block b (by omega)

theorem finishSingleChunk_eq (key : Digest) (flags : UInt32) (len b : Nat) (cv : Digest) (m : Block) :
    finishSingleChunk flags len b cv m = finishBlock key flags len b ⟨[], cv⟩ m := by
  unfold finishSingleChunk finishBlock Blake3.finishNodeWith Blake3.Node.rootDigest
  exact compressFast_eq ..

theorem initCvBufGo_spec (key : Digest) :
    ∀ (n k : Nat) (acc : ByteArray),
      acc.size = 32 * k →
      (∀ i < k, getDigestAt acc i = key) →
      let out := initCvBufGo key n acc
      out.size = 32 * (k + n) ∧ ∀ i < k + n, getDigestAt out i = key
  | 0, k, acc, hsz, hget => ⟨by simpa [initCvBufGo] using hsz, by simpa [initCvBufGo] using hget⟩
  | n + 1, k, acc, hsz, hget => by
    unfold initCvBufGo
    have hsz1 : (pushDigest acc key).size = 32 * (k + 1) := by rw [pushDigest_size, hsz]; omega
    have hget1 : ∀ i < k + 1, getDigestAt (pushDigest acc key) i = key := by
      intro i hi
      by_cases hlt : i < k
      · rw [getDigestAt_pushDigest_lt _ _ (by omega)]; exact hget i hlt
      · obtain rfl : i = k := by omega
        exact getDigestAt_pushDigest_self _ _ _ hsz
    have ih := initCvBufGo_spec key n (k + 1) _ hsz1 hget1
    rw [show k + 1 + n = k + (n + 1) by omega] at ih
    exact ih

theorem initCvBuf_spec (key : Digest) (n : Nat) :
    (initCvBuf key n).size = 32 * n ∧ ∀ i < n, getDigestAt (initCvBuf key n) i = key := by
  have h := initCvBufGo_spec key n 0 (ByteArray.emptyWithCapacity (32 * n))
    (by simp) (fun _ hi => by omega)
  simpa [initCvBuf] using h

theorem absorbCvFastLoop_spec (p0 p1 p2 p3 p4 p5 p6 p7 : ByteArray) (flags : UInt32) (b n : Nat)
    (hn : 8 * n < USize.size)
    (hp0 : p0.size = 8 * n) (hp1 : p1.size = 8 * n) (hp2 : p2.size = 8 * n) (hp3 : p3.size = 8 * n)
    (hp4 : p4.size = 8 * n) (hp5 : p5.size = 8 * n) (hp6 : p6.size = 8 * n) (hp7 : p7.size = 8 * n)
    (M : Nat) :
    ∀ (rem row loc : Nat) (rowOff cvOff : USize) (cvBuf : ByteArray)
      (hcvSz : cvBuf.size < USize.size) (hrow hcv),
      cvBuf.size = 32 * M → rowOff.toNat = 8 * row → cvOff.toNat = 32 * loc →
      loc + rem ≤ M →
      let out := absorbCvFastLoop p0 p1 p2 p3 p4 p5 p6 p7 flags b n hn
        hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 rem rowOff cvOff cvBuf hcvSz hrow hcv
      out.size = 32 * M ∧
      (∀ i < M, (i < loc ∨ loc + rem ≤ i) → getDigestAt out i = getDigestAt cvBuf i) ∧
      (∀ d < rem, getDigestAt out (loc + d) =
        Blake3.compress (getDigestAt cvBuf (loc + d))
          (Hashers.wordsBlock (getWord p0 (row + d)) (getWord p1 (row + d))
            (getWord p2 (row + d)) (getWord p3 (row + d)) (getWord p4 (row + d))
            (getWord p5 (row + d)) (getWord p6 (row + d)) (getWord p7 (row + d)))
          (b / 16).toUInt64 64 (flags ||| if b % 16 = 0 then Blake3.flagChunkStart else 0))
  | 0, _, _, _, _, cvBuf, _, _, _, hsz, _, _, _ => ⟨hsz, fun _ _ _ => rfl, fun d hd => by omega⟩
  | rem + 1, row, loc, rowOff, cvOff, cvBuf, hcvSz, hrow, hcv, hsz, hrowEq, hcvEq, hlocM => by
    unfold absorbCvFastLoop
    have e0 : ugetU64 p0 rowOff (by omega) (by omega) = getWord p0 row :=
      ugetU64_eq_getWord p0 rowOff row hrowEq (by omega) (by omega)
    have e1 : ugetU64 p1 rowOff (by omega) (by omega) = getWord p1 row :=
      ugetU64_eq_getWord p1 rowOff row hrowEq (by omega) (by omega)
    have e2 : ugetU64 p2 rowOff (by omega) (by omega) = getWord p2 row :=
      ugetU64_eq_getWord p2 rowOff row hrowEq (by omega) (by omega)
    have e3 : ugetU64 p3 rowOff (by omega) (by omega) = getWord p3 row :=
      ugetU64_eq_getWord p3 rowOff row hrowEq (by omega) (by omega)
    have e4 : ugetU64 p4 rowOff (by omega) (by omega) = getWord p4 row :=
      ugetU64_eq_getWord p4 rowOff row hrowEq (by omega) (by omega)
    have e5 : ugetU64 p5 rowOff (by omega) (by omega) = getWord p5 row :=
      ugetU64_eq_getWord p5 rowOff row hrowEq (by omega) (by omega)
    have e6 : ugetU64 p6 rowOff (by omega) (by omega) = getWord p6 row :=
      ugetU64_eq_getWord p6 rowOff row hrowEq (by omega) (by omega)
    have e7 : ugetU64 p7 rowOff (by omega) (by omega) = getWord p7 row :=
      ugetU64_eq_getWord p7 rowOff row hrowEq (by omega) (by omega)
    have hdg : ugetDigest cvBuf cvOff (by omega) hcvSz = getDigestAt cvBuf loc :=
      ugetDigest_eq_getDigestAt cvBuf cvOff loc hcvEq (by omega) hcvSz
    let cv' := compressFast (ugetDigest cvBuf cvOff (by omega) hcvSz)
      (Hashers.wordsBlock
        (ugetU64 p0 rowOff (by omega) (by omega)) (ugetU64 p1 rowOff (by omega) (by omega))
        (ugetU64 p2 rowOff (by omega) (by omega)) (ugetU64 p3 rowOff (by omega) (by omega))
        (ugetU64 p4 rowOff (by omega) (by omega)) (ugetU64 p5 rowOff (by omega) (by omega))
        (ugetU64 p6 rowOff (by omega) (by omega)) (ugetU64 p7 rowOff (by omega) (by omega)))
      (b / 16).toUInt64 64 (flags ||| if b % 16 = 0 then Blake3.flagChunkStart else 0)
    have hcv'Eq : cv' = Blake3.compress (getDigestAt cvBuf loc)
        (Hashers.wordsBlock (getWord p0 row) (getWord p1 row) (getWord p2 row) (getWord p3 row)
          (getWord p4 row) (getWord p5 row) (getWord p6 row) (getWord p7 row))
        (b / 16).toUInt64 64 (flags ||| if b % 16 = 0 then Blake3.flagChunkStart else 0) := by
      show compressFast _ _ _ _ _ = _
      rw [compressFast_eq, hdg, e0, e1, e2, e3, e4, e5, e6, e7]
    let cvBuf1 := usetDigest cvBuf cvOff cv' (by omega) hcvSz
    have hsz1 : cvBuf1.size = 32 * M := (usetDigest_size ..).trans hsz
    have ih := absorbCvFastLoop_spec p0 p1 p2 p3 p4 p5 p6 p7 flags b n hn
      hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 M rem (row + 1) (loc + 1)
      (rowOff + 8) (cvOff + 32) cvBuf1 (by rw [usetDigest_size]; exact hcvSz)
      (by rw [usize_toNat_add_nat rowOff (d := 8) (by omega)]; omega)
      (by rw [usetDigest_size, usize_toNat_add_nat cvOff (d := 32) (by omega)]; omega)
      hsz1
      (by rw [usize_toNat_add_nat rowOff (d := 8) (by omega), hrowEq]; omega)
      (by rw [usize_toNat_add_nat cvOff (d := 32) (by omega), hcvEq]; omega)
      (by omega)
    refine ⟨ih.1, ?_, ?_⟩
    · intro i hi hout
      rw [ih.2.1 i hi (by omega)]
      exact getDigestAt_usetDigest_ne cvBuf loc i cvOff cv' hcvEq _ hcvSz (by omega)
    · intro d hd
      cases d with
      | zero =>
        simp only [Nat.add_zero]
        rw [ih.2.1 loc (by omega) (by omega),
          getDigestAt_usetDigest_self cvBuf loc cvOff cv' hcvEq _ hcvSz]
        exact hcv'Eq
      | succ d' =>
        have hstep := ih.2.2 d' (by omega)
        rw [show loc + (d' + 1) = (loc + 1) + d' by omega,
            show row + (d' + 1) = (row + 1) + d' by omega, hstep]
        rw [getDigestAt_usetDigest_ne cvBuf loc (loc + 1 + d') cvOff cv' hcvEq _ hcvSz (by omega)]

theorem absorbCvSafeLoop_spec (p0 p1 p2 p3 p4 p5 p6 p7 : ByteArray) (flags : UInt32) (b M : Nat) :
    ∀ (rem row loc : Nat) (cvBuf : ByteArray),
      cvBuf.size = 32 * M → loc + rem ≤ M →
      let out := absorbCvSafeLoop p0 p1 p2 p3 p4 p5 p6 p7 flags b rem row loc cvBuf
      out.size = 32 * M ∧
      (∀ i < M, (i < loc ∨ loc + rem ≤ i) → getDigestAt out i = getDigestAt cvBuf i) ∧
      (∀ d < rem, getDigestAt out (loc + d) =
        Blake3.compress (getDigestAt cvBuf (loc + d))
          (Hashers.wordsBlock (getWord p0 (row + d)) (getWord p1 (row + d))
            (getWord p2 (row + d)) (getWord p3 (row + d)) (getWord p4 (row + d))
            (getWord p5 (row + d)) (getWord p6 (row + d)) (getWord p7 (row + d)))
          (b / 16).toUInt64 64 (flags ||| if b % 16 = 0 then Blake3.flagChunkStart else 0))
  | 0, _, _, cvBuf, hsz, _ => ⟨hsz, fun _ _ _ => rfl, fun d hd => by omega⟩
  | rem + 1, row, loc, cvBuf, hsz, hlocM => by
    unfold absorbCvSafeLoop
    dsimp only
    let cv' := compressFast (getDigestAt cvBuf loc)
      (Hashers.wordsBlock (getWord p0 row) (getWord p1 row) (getWord p2 row) (getWord p3 row)
        (getWord p4 row) (getWord p5 row) (getWord p6 row) (getWord p7 row))
      (b / 16).toUInt64 64 (flags ||| if b % 16 = 0 then Blake3.flagChunkStart else 0)
    let cvBuf1 := setDigestAt cvBuf loc cv'
    have hsz1 : cvBuf1.size = 32 * M := (setDigestAt_size ..).trans hsz
    have ih := absorbCvSafeLoop_spec p0 p1 p2 p3 p4 p5 p6 p7 flags b M rem (row + 1) (loc + 1)
      cvBuf1 hsz1 (by omega)
    refine ⟨ih.1, ?_, ?_⟩
    · intro i hi hout
      rw [ih.2.1 i hi (by omega)]
      exact getDigestAt_setDigestAt_ne cvBuf loc i cv' (by omega) (by omega)
    · intro d hd
      cases d with
      | zero =>
        simp only [Nat.add_zero]
        rw [ih.2.1 loc (by omega) (by omega),
          getDigestAt_setDigestAt_self cvBuf loc cv' (by omega)]
        exact compressFast_eq ..
      | succ d' =>
        have hstep := ih.2.2 d' (by omega)
        rw [show loc + (d' + 1) = (loc + 1) + d' by omega,
            show row + (d' + 1) = (row + 1) + d' by omega, hstep]
        rw [getDigestAt_setDigestAt_ne cvBuf loc (loc + 1 + d') cv' (by omega) (by omega)]

theorem absorbCvChunk_spec (c8 : Array ByteArray) (flags : UInt32) (b n startRow chunkRows : Nat)
    (cvBuf : ByteArray) (hsz : cvBuf.size = 32 * chunkRows) :
    let out := absorbCvChunk c8 flags b n startRow chunkRows cvBuf
    out.size = 32 * chunkRows ∧
    ∀ d < chunkRows, getDigestAt out d =
      Blake3.compress (getDigestAt cvBuf d)
        (Hashers.wordsBlock
          (getWord (c8.getD 0 ByteArray.empty) (startRow + d))
          (getWord (c8.getD 1 ByteArray.empty) (startRow + d))
          (getWord (c8.getD 2 ByteArray.empty) (startRow + d))
          (getWord (c8.getD 3 ByteArray.empty) (startRow + d))
          (getWord (c8.getD 4 ByteArray.empty) (startRow + d))
          (getWord (c8.getD 5 ByteArray.empty) (startRow + d))
          (getWord (c8.getD 6 ByteArray.empty) (startRow + d))
          (getWord (c8.getD 7 ByteArray.empty) (startRow + d)))
        (b / 16).toUInt64 64 (flags ||| if b % 16 = 0 then Blake3.flagChunkStart else 0) := by
  unfold absorbCvChunk
  dsimp only
  let p0 := c8.getD 0 ByteArray.empty
  let p1 := c8.getD 1 ByteArray.empty
  let p2 := c8.getD 2 ByteArray.empty
  let p3 := c8.getD 3 ByteArray.empty
  let p4 := c8.getD 4 ByteArray.empty
  let p5 := c8.getD 5 ByteArray.empty
  let p6 := c8.getD 6 ByteArray.empty
  let p7 := c8.getD 7 ByteArray.empty
  split
  · rename_i h
    have husz := USize.le_size
    have hres := absorbCvFastLoop_spec p0 p1 p2 p3 p4 p5 p6 p7 flags b n (by omega)
      h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2
      chunkRows chunkRows startRow 0 (USize.ofNat (8 * startRow)) 0 cvBuf (by omega)
      (by rw [usize_toNat_ofNat_of_lt (by omega)]; omega) (by rw [USize.toNat_zero]; omega)
      hsz (usize_toNat_ofNat_of_lt (by omega)) (by rw [USize.toNat_zero]) (by omega)
    refine ⟨hres.1, fun d hd => ?_⟩
    have hstep := hres.2.2 d hd
    simp only [Nat.zero_add] at hstep
    exact hstep
  · have hres := absorbCvSafeLoop_spec p0 p1 p2 p3 p4 p5 p6 p7 flags b chunkRows chunkRows startRow 0 cvBuf
      hsz (by omega)
    refine ⟨hres.1, fun d hd => ?_⟩
    have hstep := hres.2.2 d hd
    simp only [Nat.zero_add] at hstep
    exact hstep

/-- Folding a leaf stream into `pushFrontier` over `[start, start + count)`. -/
def frontierFold (compress : Digest → Digest → Digest) (subLvls : Array (Option (Array Digest)))
    (maxK : Nat) (leaf : Nat → Digest) : (rem r : Nat) → List Digest → List Digest
  | 0, _, st => st
  | rem + 1, r, st =>
    frontierFold compress subLvls maxK leaf rem (r + 1)
      (pushFrontier compress subLvls maxK maxK r st (leaf r))

theorem frontierFold_add (compress : Digest → Digest → Digest)
    (subLvls : Array (Option (Array Digest))) (maxK : Nat) (leaf : Nat → Digest) :
    ∀ (a b r : Nat) (st : List Digest),
      frontierFold compress subLvls maxK leaf (a + b) r st =
        frontierFold compress subLvls maxK leaf b (r + a)
          (frontierFold compress subLvls maxK leaf a r st)
  | 0, b, r, st => by simp [frontierFold]
  | a + 1, b, r, st => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show frontierFold compress subLvls maxK leaf (a + b) (r + 1)
        (pushFrontier compress subLvls maxK maxK r st (leaf r)) =
      frontierFold compress subLvls maxK leaf b (r + (a + 1))
        (frontierFold compress subLvls maxK leaf a (r + 1)
          (pushFrontier compress subLvls maxK maxK r st (leaf r)))
    rw [frontierFold_add compress subLvls maxK leaf a b (r + 1),
      show r + 1 + a = r + (a + 1) by omega]

/-- Subtree node specification inside a single coset subtree (matching `nodeFromLevels`). -/
def subNodeSpec (compress : Digest → Digest → Digest) (subLvls : Array (Option (Array Digest)))
    (leaf : Nat → Digest) : (dist d idx : Nat) → Digest
  | 0, _, idx => leaf idx
  | dist + 1, d, idx =>
    let p := compress (subNodeSpec compress subLvls leaf dist (d + 1) (2 * idx))
      (subNodeSpec compress subLvls leaf dist (d + 1) (2 * idx + 1))
    if lvlHas subLvls d then compress p (lvlGet subLvls d idx) else p

/-- **Power-of-two Merkle frontier fold theorem:** folding `2 ^ dist` consecutive leaves
`[idx * 2 ^ dist, (idx + 1) * 2 ^ dist)` into `pushFrontier` is equivalent to pushing the
single merged subtree root `subNodeSpec dist d idx` at level `(d, idx)`. -/
theorem frontierFold_pow2 (compress : Digest → Digest → Digest)
    (subLvls : Array (Option (Array Digest))) (maxK : Nat) (leaf : Nat → Digest) :
    ∀ (dist d idx : Nat) (st : List Digest),
      d + dist = maxK →
      frontierFold compress subLvls maxK leaf (2 ^ dist) (idx * 2 ^ dist) st =
        pushFrontier compress subLvls d d idx st (subNodeSpec compress subLvls leaf dist d idx)
  | 0, d, idx, st, hd => by
    subst hd
    simp [frontierFold, subNodeSpec]
  | dist + 1, d, idx, st, hd => by
    have hd1 : (d + 1) + dist = maxK := by omega
    rw [Nat.pow_succ, Nat.mul_two, frontierFold_add]
    have e1 : idx * (2 ^ dist + 2 ^ dist) = (2 * idx) * 2 ^ dist := by ring
    have e2 : idx * (2 ^ dist + 2 ^ dist) + 2 ^ dist = (2 * idx + 1) * 2 ^ dist := by ring
    rw [e1, frontierFold_pow2 compress subLvls maxK leaf dist (d + 1) (2 * idx) st hd1]
    have heven : (2 * idx) % 2 = 0 := by omega
    have hpushL : pushFrontier compress subLvls (d + 1) (d + 1) (2 * idx) st
        (subNodeSpec compress subLvls leaf dist (d + 1) (2 * idx)) =
        subNodeSpec compress subLvls leaf dist (d + 1) (2 * idx) :: st := by
      cases st with
      | nil => rfl
      | cons _ _ => simp [pushFrontier, heven]
    rw [hpushL, ← e1, e2,
      frontierFold_pow2 compress subLvls maxK leaf dist (d + 1) (2 * idx + 1) _ hd1]
    have hodd : (2 * idx + 1) % 2 = 1 := by omega
    have hdiv : (2 * idx + 1) / 2 = idx := by omega
    simp [pushFrontier, hodd, hdiv, subNodeSpec]

theorem finishCvFrontierFastLoop_eq (compress : Digest → Digest → Digest)
    (subLvls : Array (Option (Array Digest))) (maxK : Nat)
    (p0 p1 p2 p3 p4 p5 p6 p7 : ByteArray) (flags : UInt32) (len b n : Nat)
    (hn : 8 * n < USize.size) (cvBuf : ByteArray) (hcvSz : cvBuf.size < USize.size)
    (hp0 : p0.size = 8 * n ∨ p0.size = 0) (hp1 : p1.size = 8 * n ∨ p1.size = 0)
    (hp2 : p2.size = 8 * n ∨ p2.size = 0) (hp3 : p3.size = 8 * n ∨ p3.size = 0)
    (hp4 : p4.size = 8 * n ∨ p4.size = 0) (hp5 : p5.size = 8 * n ∨ p5.size = 0)
    (hp6 : p6.size = 8 * n ∨ p6.size = 0) (hp7 : p7.size = 8 * n ∨ p7.size = 0)
    (leaf : Nat → Digest) :
    ∀ (rem row loc : Nat) (rowOff cvOff : USize) (hrow hcv) (st : List Digest),
      rowOff.toNat = 8 * row → cvOff.toNat = 32 * loc →
      (∀ d < rem, finishSingleChunk flags len b (getDigestAt cvBuf (loc + d))
          (Hashers.wordsBlock (getWord p0 (row + d)) (getWord p1 (row + d))
            (getWord p2 (row + d)) (getWord p3 (row + d)) (getWord p4 (row + d))
            (getWord p5 (row + d)) (getWord p6 (row + d)) (getWord p7 (row + d))) =
          leaf (row + d)) →
      finishCvFrontierFastLoop compress subLvls maxK p0 p1 p2 p3 p4 p5 p6 p7 flags len b n hn
        cvBuf hcvSz rem row rowOff cvOff hrow hcv st =
        frontierFold compress subLvls maxK leaf rem row st
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | rem + 1, row, loc, rowOff, cvOff, hrow, hcv, st, hrowEq, hcvEq, hleaf => by
    unfold finishCvFrontierFastLoop frontierFold
    dsimp only
    rw [optUgetU64_eq p0 rowOff n row hrowEq _ hn hp0,
        optUgetU64_eq p1 rowOff n row hrowEq _ hn hp1,
        optUgetU64_eq p2 rowOff n row hrowEq _ hn hp2,
        optUgetU64_eq p3 rowOff n row hrowEq _ hn hp3,
        optUgetU64_eq p4 rowOff n row hrowEq _ hn hp4,
        optUgetU64_eq p5 rowOff n row hrowEq _ hn hp5,
        optUgetU64_eq p6 rowOff n row hrowEq _ hn hp6,
        optUgetU64_eq p7 rowOff n row hrowEq _ hn hp7]
    have hdg : ugetDigest cvBuf cvOff (by omega) hcvSz = getDigestAt cvBuf loc := by
      rw [ugetDigest_eq, hcvEq]; rfl
    rw [hdg]
    have h0 := hleaf 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0]
    exact finishCvFrontierFastLoop_eq compress subLvls maxK p0 p1 p2 p3 p4 p5 p6 p7 flags len b n hn
      cvBuf hcvSz hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 leaf rem (row + 1) (loc + 1)
      (rowOff + 8) (cvOff + 32) _ _ _
      (by rw [usize_toNat_add_nat rowOff (d := 8) (by omega), hrowEq]; omega)
      (by rw [usize_toNat_add_nat cvOff (d := 32) (by omega), hcvEq]; omega)
      (fun d hd => by
        have h' := hleaf (d + 1) (by omega)
        rw [show loc + (d + 1) = (loc + 1) + d by omega,
            show row + (d + 1) = (row + 1) + d by omega] at h'
        exact h')

theorem finishCvFrontierSafeLoop_eq (compress : Digest → Digest → Digest)
    (subLvls : Array (Option (Array Digest))) (maxK : Nat)
    (p0 p1 p2 p3 p4 p5 p6 p7 : ByteArray) (flags : UInt32) (len b : Nat) (cvBuf : ByteArray)
    (leaf : Nat → Digest) :
    ∀ (rem row loc : Nat) (st : List Digest),
      (∀ d < rem, finishSingleChunk flags len b (getDigestAt cvBuf (loc + d))
          (Hashers.wordsBlock (getWord p0 (row + d)) (getWord p1 (row + d))
            (getWord p2 (row + d)) (getWord p3 (row + d)) (getWord p4 (row + d))
            (getWord p5 (row + d)) (getWord p6 (row + d)) (getWord p7 (row + d))) =
          leaf (row + d)) →
      finishCvFrontierSafeLoop compress subLvls maxK p0 p1 p2 p3 p4 p5 p6 p7 flags len b cvBuf
        rem row loc st =
        frontierFold compress subLvls maxK leaf rem row st
  | 0, _, _, _, _ => rfl
  | rem + 1, row, loc, st, hleaf => by
    unfold finishCvFrontierSafeLoop frontierFold
    dsimp only
    have h0 := hleaf 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0]
    exact finishCvFrontierSafeLoop_eq compress subLvls maxK p0 p1 p2 p3 p4 p5 p6 p7 flags len b cvBuf
      leaf rem (row + 1) (loc + 1) _ fun d hd => by
        have h' := hleaf (d + 1) (by omega)
        rw [show loc + (d + 1) = (loc + 1) + d by omega,
            show row + (d + 1) = (row + 1) + d by omega] at h'
        exact h'

theorem finishCvChunkFrontier_eq (compress : Digest → Digest → Digest)
    (subLvls : Array (Option (Array Digest))) (maxK rowDepth idx : Nat) (hrd : rowDepth ≤ maxK)
    (c8 : Array ByteArray) (flags : UInt32) (len b : Nat) (cvBuf : ByteArray)
    (leaf : Nat → Digest)
    (hleaf : ∀ d < 2 ^ (maxK - rowDepth),
      finishSingleChunk flags len b (getDigestAt cvBuf d)
        (Hashers.wordsBlock
          (getWord (c8.getD 0 ByteArray.empty) (idx * 2 ^ (maxK - rowDepth) + d))
          (getWord (c8.getD 1 ByteArray.empty) (idx * 2 ^ (maxK - rowDepth) + d))
          (getWord (c8.getD 2 ByteArray.empty) (idx * 2 ^ (maxK - rowDepth) + d))
          (getWord (c8.getD 3 ByteArray.empty) (idx * 2 ^ (maxK - rowDepth) + d))
          (getWord (c8.getD 4 ByteArray.empty) (idx * 2 ^ (maxK - rowDepth) + d))
          (getWord (c8.getD 5 ByteArray.empty) (idx * 2 ^ (maxK - rowDepth) + d))
          (getWord (c8.getD 6 ByteArray.empty) (idx * 2 ^ (maxK - rowDepth) + d))
          (getWord (c8.getD 7 ByteArray.empty) (idx * 2 ^ (maxK - rowDepth) + d))) =
        leaf (idx * 2 ^ (maxK - rowDepth) + d)) :
    finishCvChunkFrontier compress subLvls maxK c8 flags len b (2 ^ maxK)
      (idx * 2 ^ (maxK - rowDepth)) (2 ^ (maxK - rowDepth)) cvBuf =
      subNodeSpec compress subLvls leaf (maxK - rowDepth) rowDepth idx := by
  unfold finishCvChunkFrontier
  dsimp only
  split_ifs with h
  · rw [finishCvFrontierFastLoop_eq compress subLvls maxK _ _ _ _ _ _ _ _ flags len b (2 ^ maxK)
      _ cvBuf _ h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2
      leaf (2 ^ (maxK - rowDepth)) (idx * 2 ^ (maxK - rowDepth)) 0
      (USize.ofNat (8 * (idx * 2 ^ (maxK - rowDepth)))) 0 _ _ []
      (usize_toNat_ofNat_of_lt (by have := USize.le_size; omega))
      (by rw [USize.toNat_zero]) (by simpa [Nat.zero_add] using hleaf)]
    rw [frontierFold_pow2 compress subLvls maxK leaf (maxK - rowDepth) rowDepth idx [] (by omega)]
    cases rowDepth <;> rfl
  · rw [finishCvFrontierSafeLoop_eq compress subLvls maxK _ _ _ _ _ _ _ _ flags len b cvBuf
      leaf (2 ^ (maxK - rowDepth)) (idx * 2 ^ (maxK - rowDepth)) 0 []
      (by simpa [Nat.zero_add] using hleaf)]
    rw [frontierFold_pow2 compress subLvls maxK leaf (maxK - rowDepth) rowDepth idx [] (by omega)]
    cases rowDepth <;> rfl

theorem finishCvArrayFastLoop_spec (p0 p1 p2 p3 p4 p5 p6 p7 : ByteArray) (flags : UInt32) (len b n : Nat)
    (hn : 8 * n < USize.size) (cvBuf : ByteArray) (hcvSz : cvBuf.size < USize.size)
    (hp0 : p0.size = 8 * n ∨ p0.size = 0) (hp1 : p1.size = 8 * n ∨ p1.size = 0)
    (hp2 : p2.size = 8 * n ∨ p2.size = 0) (hp3 : p3.size = 8 * n ∨ p3.size = 0)
    (hp4 : p4.size = 8 * n ∨ p4.size = 0) (hp5 : p5.size = 8 * n ∨ p5.size = 0)
    (hp6 : p6.size = 8 * n ∨ p6.size = 0) (hp7 : p7.size = 8 * n ∨ p7.size = 0) :
    ∀ (rem i : Nat) (rowOff cvOff : USize) (hrow hcv) (acc : Array Digest),
      acc.size = i → rowOff.toNat = 8 * i → cvOff.toNat = 32 * i →
      let out := finishCvArrayFastLoop p0 p1 p2 p3 p4 p5 p6 p7 flags len b n hn cvBuf hcvSz
        rem rowOff cvOff hrow hcv acc
      out.size = i + rem ∧
      (∀ t < i, out.getD t default = acc.getD t default) ∧
      (∀ d < rem, out.getD (i + d) default =
        finishSingleChunk flags len b (getDigestAt cvBuf (i + d))
          (Hashers.wordsBlock (getWord p0 (i + d)) (getWord p1 (i + d))
            (getWord p2 (i + d)) (getWord p3 (i + d)) (getWord p4 (i + d))
            (getWord p5 (i + d)) (getWord p6 (i + d)) (getWord p7 (i + d))))
  | 0, i, _, _, _, _, acc, hsz, _, _ => ⟨by simpa [finishCvArrayFastLoop] using hsz, fun _ _ => rfl, fun d hd => by omega⟩
  | rem + 1, i, rowOff, cvOff, hrow, hcv, acc, hsz, hrowEq, hcvEq => by
    unfold finishCvArrayFastLoop
    dsimp only
    rw [optUgetU64_eq p0 rowOff n i hrowEq _ hn hp0,
        optUgetU64_eq p1 rowOff n i hrowEq _ hn hp1,
        optUgetU64_eq p2 rowOff n i hrowEq _ hn hp2,
        optUgetU64_eq p3 rowOff n i hrowEq _ hn hp3,
        optUgetU64_eq p4 rowOff n i hrowEq _ hn hp4,
        optUgetU64_eq p5 rowOff n i hrowEq _ hn hp5,
        optUgetU64_eq p6 rowOff n i hrowEq _ hn hp6,
        optUgetU64_eq p7 rowOff n i hrowEq _ hn hp7,
        ugetDigest_eq_getDigestAt cvBuf cvOff i hcvEq _ hcvSz]
    let d0 := finishSingleChunk flags len b (getDigestAt cvBuf i)
      (Hashers.wordsBlock (getWord p0 i) (getWord p1 i) (getWord p2 i) (getWord p3 i)
        (getWord p4 i) (getWord p5 i) (getWord p6 i) (getWord p7 i))
    have ih := finishCvArrayFastLoop_spec p0 p1 p2 p3 p4 p5 p6 p7 flags len b n hn cvBuf hcvSz
      hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 rem (i + 1) (rowOff + 8) (cvOff + 32)
      (by rw [usize_toNat_add_nat rowOff (d := 8) (by omega)]; omega)
      (by rw [usize_toNat_add_nat cvOff (d := 32) (by omega)]; omega)
      (acc.push d0)
      (by simp [hsz])
      (by rw [usize_toNat_add_nat rowOff (d := 8) (by omega), hrowEq]; omega)
      (by rw [usize_toNat_add_nat cvOff (d := 32) (by omega), hcvEq]; omega)
    refine ⟨by rw [show i + (rem + 1) = i + 1 + rem by omega]; exact ih.1, ?_, ?_⟩
    · intro t ht
      rw [ih.2.1 t (by omega)]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsz, show t < i by omega, show t ≠ i by omega]
    · intro d hd
      cases d with
      | zero =>
        simp only [Nat.add_zero]
        rw [ih.2.1 i (by omega)]
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsz, ↓reduceIte,
          Option.getD_some]
        rfl
      | succ d' =>
        have hstep := ih.2.2 d' (by omega)
        rw [show i + (d' + 1) = (i + 1) + d' by omega]
        exact hstep

theorem finishCvArraySafeLoop_spec (p0 p1 p2 p3 p4 p5 p6 p7 : ByteArray) (flags : UInt32) (len b : Nat)
    (cvBuf : ByteArray) :
    ∀ (rem i : Nat) (acc : Array Digest),
      acc.size = i →
      let out := finishCvArraySafeLoop p0 p1 p2 p3 p4 p5 p6 p7 flags len b cvBuf rem i acc
      out.size = i + rem ∧
      (∀ t < i, out.getD t default = acc.getD t default) ∧
      (∀ d < rem, out.getD (i + d) default =
        finishSingleChunk flags len b (getDigestAt cvBuf (i + d))
          (Hashers.wordsBlock (getWord p0 (i + d)) (getWord p1 (i + d))
            (getWord p2 (i + d)) (getWord p3 (i + d)) (getWord p4 (i + d))
            (getWord p5 (i + d)) (getWord p6 (i + d)) (getWord p7 (i + d))))
  | 0, i, acc, hsz => ⟨by simpa [finishCvArraySafeLoop] using hsz, fun _ _ => rfl, fun d hd => by omega⟩
  | rem + 1, i, acc, hsz => by
    unfold finishCvArraySafeLoop
    dsimp only
    let d0 := finishSingleChunk flags len b (getDigestAt cvBuf i)
      (Hashers.wordsBlock (getWord p0 i) (getWord p1 i) (getWord p2 i) (getWord p3 i)
        (getWord p4 i) (getWord p5 i) (getWord p6 i) (getWord p7 i))
    have ih := finishCvArraySafeLoop_spec p0 p1 p2 p3 p4 p5 p6 p7 flags len b cvBuf
      rem (i + 1) (acc.push d0) (by simp [hsz])
    refine ⟨by rw [show i + (rem + 1) = i + 1 + rem by omega]; exact ih.1, ?_, ?_⟩
    · intro t ht
      rw [ih.2.1 t (by omega)]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsz, show t < i by omega, show t ≠ i by omega]
    · intro d hd
      cases d with
      | zero =>
        simp only [Nat.add_zero]
        rw [ih.2.1 i (by omega)]
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsz, ↓reduceIte,
          Option.getD_some]
        rfl
      | succ d' =>
        have hstep := ih.2.2 d' (by omega)
        rw [show i + (d' + 1) = (i + 1) + d' by omega]
        exact hstep

theorem finishCvArray_getD (c8 : Array ByteArray) (flags : UInt32) (len b n : Nat)
    (cvBuf : ByteArray) (r : Nat) (hr : r < n) :
    (finishCvArray c8 flags len b n cvBuf).getD r default =
      finishSingleChunk flags len b (getDigestAt cvBuf r)
        (Hashers.wordsBlock
          (getWord (c8.getD 0 ByteArray.empty) r)
          (getWord (c8.getD 1 ByteArray.empty) r)
          (getWord (c8.getD 2 ByteArray.empty) r)
          (getWord (c8.getD 3 ByteArray.empty) r)
          (getWord (c8.getD 4 ByteArray.empty) r)
          (getWord (c8.getD 5 ByteArray.empty) r)
          (getWord (c8.getD 6 ByteArray.empty) r)
          (getWord (c8.getD 7 ByteArray.empty) r)) := by
  unfold finishCvArray
  dsimp only
  let p0 := c8.getD 0 ByteArray.empty
  let p1 := c8.getD 1 ByteArray.empty
  let p2 := c8.getD 2 ByteArray.empty
  let p3 := c8.getD 3 ByteArray.empty
  let p4 := c8.getD 4 ByteArray.empty
  let p5 := c8.getD 5 ByteArray.empty
  let p6 := c8.getD 6 ByteArray.empty
  let p7 := c8.getD 7 ByteArray.empty
  split_ifs with h
  · have husz := USize.le_size
    have hres := finishCvArrayFastLoop_spec p0 p1 p2 p3 p4 p5 p6 p7 flags len b n (by omega) cvBuf (by omega)
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2
      n 0 0 0 (by rw [USize.toNat_zero]; omega) (by rw [USize.toNat_zero]; omega)
      (Array.emptyWithCapacity n) (by simp)
      (by rw [USize.toNat_zero]) (by rw [USize.toNat_zero])
    have hstep := hres.2.2 r hr
    simp only [Nat.zero_add] at hstep
    exact hstep
  · have hres := finishCvArraySafeLoop_spec p0 p1 p2 p3 p4 p5 p6 p7 flags len b cvBuf
      n 0 (Array.emptyWithCapacity n) (by simp)
    have hstep := hres.2.2 r hr
    simp only [Nat.zero_add] at hstep
    exact hstep

/-- Predicate: `cvTree` is a balanced tree of depth `depth` whose leaf `(idx, d)` holds
the chaining value of row `idx * chunkRows + d` after `b` blocks (`b < 16`). -/
def CvTreeOk (key : Digest) (flags : UInt32) (rowBlk : Nat → Nat → Block) (b chunkRows : Nat) :
    (depth idx : Nat) → CvTree → Prop
  | 0, idx, .leaf cvBuf =>
    cvBuf.size = 32 * chunkRows ∧
    ∀ d < chunkRows, getDigestAt cvBuf d = (streamState key flags (rowBlk (idx * chunkRows + d)) b).cv
  | d + 1, idx, .node l r =>
    CvTreeOk key flags rowBlk b chunkRows d (2 * idx) l ∧
    CvTreeOk key flags rowBlk b chunkRows d (2 * idx + 1) r
  | _, _, _ => False

theorem CvTree_mk_ok (key : Digest) (flags : UInt32) (rowBlk : Nat → Nat → Block) (chunkRows : Nat) :
    ∀ (depth idx : Nat), CvTreeOk key flags rowBlk 0 chunkRows depth idx (CvTree.mk depth chunkRows key)
  | 0, idx => by
    unfold CvTree.mk CvTreeOk
    have h := initCvBuf_spec key chunkRows
    exact ⟨h.1, fun d hd => by rw [h.2 d hd]; rfl⟩
  | d + 1, idx => by
    unfold CvTree.mk CvTreeOk
    exact ⟨CvTree_mk_ok key flags rowBlk chunkRows d (2 * idx),
           CvTree_mk_ok key flags rowBlk chunkRows d (2 * idx + 1)⟩

theorem CvTree_mapPar_absorb (key : Digest) (flags : UInt32) (rowBlk : Nat → Nat → Block)
    (c8 : Array ByteArray) (b n chunkRows : Nat) (hb15 : b % 16 ≠ 15)
    (hc8 : ∀ r < n,
      Hashers.wordsBlock
        (getWord (c8.getD 0 ByteArray.empty) r) (getWord (c8.getD 1 ByteArray.empty) r)
        (getWord (c8.getD 2 ByteArray.empty) r) (getWord (c8.getD 3 ByteArray.empty) r)
        (getWord (c8.getD 4 ByteArray.empty) r) (getWord (c8.getD 5 ByteArray.empty) r)
        (getWord (c8.getD 6 ByteArray.empty) r) (getWord (c8.getD 7 ByteArray.empty) r) =
      rowBlk r b) :
    ∀ (depth idx : Nat) (t : CvTree),
      (idx + 1) * 2 ^ depth * chunkRows ≤ n →
      CvTreeOk key flags rowBlk b chunkRows depth idx t →
      CvTreeOk key flags rowBlk (b + 1) chunkRows depth idx
        (t.mapPar (fun i cvBuf => absorbCvChunk c8 flags b n (i * chunkRows) chunkRows cvBuf) idx)
  | 0, idx, .leaf cvBuf, hbd, ⟨hsz, hget⟩ => by
    unfold CvTree.mapPar CvTreeOk
    have hres := absorbCvChunk_spec c8 flags b n (idx * chunkRows) chunkRows cvBuf hsz
    refine ⟨hres.1, fun d hd => ?_⟩
    have hlt : idx * chunkRows + d < n := by
      have h1 : (idx + 1) * chunkRows ≤ n := by simpa using hbd
      have h2 : idx * chunkRows + chunkRows = (idx + 1) * chunkRows := by ring
      omega
    rw [hres.2 d hd, hget d hd, hc8 (idx * chunkRows + d) hlt]
    conv_rhs => unfold streamState absorbBlock
    rw [ite_eq_right hb15]
    dsimp only
    rw [compressFast_eq]
  | d + 1, idx, .node l r, hbd, ⟨hl, hr⟩ => by
    unfold CvTree.mapPar CvTreeOk
    have hbdL : (2 * idx + 1) * 2 ^ d * chunkRows ≤ n := by
      rw [Nat.pow_succ] at hbd
      have hle : (2 * idx + 1) * 2 ^ d ≤ (idx + 1) * (2 ^ d * 2) := by
        have : (idx + 1) * (2 ^ d * 2) = (2 * idx + 2) * 2 ^ d := by ring
        rw [this]; exact Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_trans (Nat.mul_le_mul_right _ hle) hbd
    have hbdR : (2 * idx + 2) * 2 ^ d * chunkRows ≤ n := by
      rw [Nat.pow_succ] at hbd
      have heq : (2 * idx + 2) * 2 ^ d = (idx + 1) * (2 ^ d * 2) := by ring
      rw [heq]; exact hbd
    exact ⟨CvTree_mapPar_absorb key flags rowBlk c8 b n chunkRows hb15 hc8 d (2 * idx) l hbdL hl,
           CvTree_mapPar_absorb key flags rowBlk c8 b n chunkRows hb15 hc8 d (2 * idx + 1) r hbdR hr⟩
  | 0, _, .node _ _, _, h => False.elim h
  | _ + 1, _, .leaf _, _, h => False.elim h

/-- Generic leaf-predicate lift across a balanced `CvTree` of depth `rem`. -/
def CvTreeAll (P : Nat → ByteArray → Prop) : (rem idx : Nat) → CvTree → Prop
  | 0, idx, .leaf cv => P idx cv
  | r + 1, idx, .node l r' => CvTreeAll P r (2 * idx) l ∧ CvTreeAll P r (2 * idx + 1) r'
  | _, _, _ => False

theorem CvTree_finishPar_eq (compress : Digest → Digest → Digest)
    (subLvls : Array (Option (Array Digest))) (maxK rowDepth : Nat) (hrd : rowDepth ≤ maxK)
    (leaf : Nat → Digest) (finishChunk : Nat → ByteArray → Digest) :
    ∀ (d rem idx : Nat) (t : CvTree) (P : Nat → ByteArray → Prop),
      d + rem = rowDepth →
      (∀ idx' cv, P idx' cv → finishChunk idx' cv = subNodeSpec compress subLvls leaf (maxK - rowDepth) rowDepth idx') →
      CvTreeAll P rem idx t →
      t.finishPar compress subLvls finishChunk d idx =
        subNodeSpec compress subLvls leaf (maxK - d) d idx := by
  intro d rem
  induction rem generalizing d with
  | zero =>
    intro idx t P hd hfin hok
    cases t with
    | leaf cv =>
      subst hd
      unfold CvTree.finishPar
      exact hfin idx cv hok
    | node _ _ => exact False.elim hok
  | succ rem ih =>
    intro idx t P hd hfin hok
    cases t with
    | leaf _ => exact False.elim hok
    | node l r =>
      unfold CvTree.finishPar
      dsimp only
      have hL := ih (d + 1) (2 * idx) l P (by omega) hfin hok.1
      have hR := ih (d + 1) (2 * idx + 1) r P (by omega) hfin hok.2
      rw [hL, hR]
      have hsub : maxK - d = (maxK - (d + 1)) + 1 := by omega
      rw [hsub]
      rfl

/-! ### Block matching for `cosetBlockCols` -/

theorem cosetBlockCols_spec (par : Nat) (twFwd : Array ByteArray) (maxK k lb u : Nat)
    (hk : k ≤ maxK) (h32 : k + lb ≤ 32) (hmax32 : maxK ≤ 32) (q : Nat) (hq : q < 2 ^ lb)
    (hu : u = reverseBitsLen q lb)
    (g : List (Nat × Nat)) (col : Nat → Nat → Array Goldilocks)
    (coeffs : Array ByteArray)
    (hcoeffsSz : coeffs.size = g.length)
    (hcoeffs : ∀ i (hi : i < g.length),
      coeffs.getD i ByteArray.empty =
        colToCoeffs (twiddleLevels (fun m => (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) maxK)
          k ((fieldOfNat (2 ^ k) : Goldilocks)⁻¹).val (TwoAdicOps.cosetShift (F := Goldilocks)).val
          (col (g[i]'hi).1 (g[i]'hi).2))
    (htwFwd : twFwd = twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK)
    (b r : Nat) (hr : r < 2 ^ k) :
    let cosetStep := (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) u).val
    let c8 := cosetBlockCols par twFwd k cosetStep coeffs b
    Hashers.wordsBlock
      (getWord (c8.getD 0 ByteArray.empty) r) (getWord (c8.getD 1 ByteArray.empty) r)
      (getWord (c8.getD 2 ByteArray.empty) r) (getWord (c8.getD 3 ByteArray.empty) r)
      (getWord (c8.getD 4 ByteArray.empty) r) (getWord (c8.getD 5 ByteArray.empty) r)
      (getWord (c8.getD 6 ByteArray.empty) r) (getWord (c8.getD 7 ByteArray.empty) r) =
      Hashers.rowBlock
        (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
          g (reverseBitsLen (q * 2 ^ k + r) (k + lb))) b := by
  dsimp only
  have hcol : ∀ d < 8,
      getWord ((cosetBlockCols par twFwd k
        (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) u).val coeffs b).getD d ByteArray.empty) r =
        wordAt (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
          g (reverseBitsLen (q * 2 ^ k + r) (k + lb)) (8 * b + d) := by
    intro d hd
    unfold cosetBlockCols
    dsimp only
    rw [parMap_eq]
    by_cases hlt : 8 * b + d < g.length
    · have hcnt : d < min 8 (coeffs.size - 8 * b) := by omega
      simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
        List.getElem?_range hcnt, Option.map_some, Option.getD_some]
      rw [← Array.getD_eq_getD_getElem?, hcoeffs (8 * b + d) hlt, htwFwd, hu]
      have heval := (cosetEvalCol_colToCoeffs_spec maxK k lb hk h32 hmax32
        (col (g[8 * b + d]'hlt).1 (g[8 * b + d]'hlt).2) q hq).2 r hr
      rw [heval]
      unfold wordAt
      rw [List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, wordOrZero_entryAt]
    · have hcnt : ¬ d < min 8 (coeffs.size - 8 * b) := by omega
      have hnone : (List.range (min 8 (coeffs.size - 8 * b)))[d]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, hnone,
        Option.map_none, Option.getD_none]
      have hgnone : g[8 * b + d]? = none := List.getElem?_eq_none (by omega)
      unfold wordAt getWord LittleEndian.word64 LittleEndian.byteOrZero Hashers.wordOrZero
      simp [hgnone]
  unfold Hashers.rowBlock
  have h0 := hcol 0 (by decide); rw [Nat.add_zero] at h0
  rw [h0, hcol 1 (by decide), hcol 2 (by decide), hcol 3 (by decide),
      hcol 4 (by decide), hcol 5 (by decide), hcol 6 (by decide), hcol 7 (by decide)]
  simp only [wordOrZero_groupRow]

theorem cosetSmallSingleLoop_spec (par : Nat) (key : Digest) (flags : UInt32)
    (twFwd : Array ByteArray) (maxK k lb u : Nat)
    (hk : k ≤ maxK) (h32 : k + lb ≤ 32) (hmax32 : maxK ≤ 32) (q : Nat) (hq : q < 2 ^ lb)
    (hu : u = reverseBitsLen q lb)
    (g : List (Nat × Nat)) (col : Nat → Nat → Array Goldilocks)
    (coeffs : Array ByteArray) (hcoeffsSz : coeffs.size = g.length)
    (hcoeffs : ∀ i (hi : i < g.length),
      coeffs.getD i ByteArray.empty =
        colToCoeffs (twiddleLevels (fun m => (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) maxK)
          k ((fieldOfNat (2 ^ k) : Goldilocks)⁻¹).val (TwoAdicOps.cosetShift (F := Goldilocks)).val
          (col (g[i]'hi).1 (g[i]'hi).2))
    (htwFwd : twFwd = twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK)
    (hsingle : g.length ≤ 128) :
    ∀ (fuel b : Nat) (cvBuf : ByteArray),
      b + fuel < 16 →
      cvBuf.size = 32 * 2 ^ k →
      (∀ r < 2 ^ k, getDigestAt cvBuf r =
        (streamState key flags
          (Hashers.rowBlock (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
            g (reverseBitsLen (q * 2 ^ k + r) (k + lb)))) b).cv) →
      ∀ r < 2 ^ k,
        (cosetSmallSingleLoop par flags twFwd k
          (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) u).val coeffs fuel b cvBuf).getD r default =
          finishBlock key flags (8 * g.length) (b + fuel)
            (streamState key flags
              (Hashers.rowBlock (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
                g (reverseBitsLen (q * 2 ^ k + r) (k + lb)))) (b + fuel))
            (Hashers.rowBlock (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
              g (reverseBitsLen (q * 2 ^ k + r) (k + lb))) (b + fuel))
  | 0, b, cvBuf, hlt16, _, hcv, r, hr => by
    unfold cosetSmallSingleLoop
    rw [Nat.add_zero, hcoeffsSz, finishCvArray_getD _ _ _ _ _ _ r hr, hcv r hr,
      cosetBlockCols_spec par twFwd maxK k lb u hk h32 hmax32 q hq hu g col coeffs hcoeffsSz hcoeffs htwFwd b r hr]
    rw [finishSingleChunk_eq key]
    have hnil := streamState_stack_nil key flags
      (Hashers.rowBlock (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
        g (reverseBitsLen (q * 2 ^ k + r) (k + lb)))) b (by omega)
    cases hst : streamState key flags
        (Hashers.rowBlock (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
          g (reverseBitsLen (q * 2 ^ k + r) (k + lb)))) b with
    | mk stk cv =>
      rw [hst] at hnil; dsimp only at hnil; subst hnil; rfl
  | fuel + 1, b, cvBuf, hlt16, hsz, hcv, r, hr => by
    unfold cosetSmallSingleLoop
    dsimp only
    let c8 := cosetBlockCols par twFwd k (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) u).val coeffs b
    have habs := absorbCvChunk_spec c8 flags b (2 ^ k) 0 (2 ^ k) cvBuf hsz
    have hcv' : ∀ r' < 2 ^ k, getDigestAt (absorbCvChunk c8 flags b (2 ^ k) 0 (2 ^ k) cvBuf) r' =
        (streamState key flags
          (Hashers.rowBlock (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
            g (reverseBitsLen (q * 2 ^ k + r') (k + lb)))) (b + 1)).cv := by
      intro r' hr'
      rw [habs.2 r' hr', Nat.zero_add, hcv r' hr',
        cosetBlockCols_spec par twFwd maxK k lb u hk h32 hmax32 q hq hu g col coeffs hcoeffsSz hcoeffs htwFwd b r' hr']
      conv_rhs => unfold streamState absorbBlock
      rw [ite_eq_right (show ¬ b % 16 = 15 by omega)]
      dsimp only
      rw [compressFast_eq]
    have hrec := cosetSmallSingleLoop_spec par key flags twFwd maxK k lb u hk h32 hmax32 q hq hu
      g col coeffs hcoeffsSz hcoeffs htwFwd hsingle fuel (b + 1)
      (absorbCvChunk c8 flags b (2 ^ k) 0 (2 ^ k) cvBuf) (by omega) habs.1 hcv' r hr
    rw [show b + 1 + fuel = b + (fuel + 1) by omega] at hrec
    exact hrec

theorem absorbRowsNatural_eq (rows : Nat) (key : Digest) (flags : UInt32) (n : Nat)
    (c8 : Array ByteArray) (b : Nat) (st : Array RowState) :
    absorbRowsNatural rows key flags n c8 b st =
      parRange (fun r => absorbBlock key flags b (st.getD r default)
        (Hashers.wordsBlock
          (getWord (c8.getD 0 ByteArray.empty) r) (getWord (c8.getD 1 ByteArray.empty) r)
          (getWord (c8.getD 2 ByteArray.empty) r) (getWord (c8.getD 3 ByteArray.empty) r)
          (getWord (c8.getD 4 ByteArray.empty) r) (getWord (c8.getD 5 ByteArray.empty) r)
          (getWord (c8.getD 6 ByteArray.empty) r) (getWord (c8.getD 7 ByteArray.empty) r)))
        rows 0 n := by
  unfold absorbRowsNatural
  by_cases hb : b % 16 = 15
  · simp [hb]
  · simp only [hb, ↓reduceIte]
    congr 1; funext r
    exact (absorbBlock_mid key flags hb _ _).symm

theorem cosetSmallMultiLoop_spec (p : StreamPar) (key : Digest) (flags : UInt32)
    (twFwd : Array ByteArray) (maxK k lb u : Nat)
    (hk : k ≤ maxK) (h32 : k + lb ≤ 32) (hmax32 : maxK ≤ 32) (q : Nat) (hq : q < 2 ^ lb)
    (hu : u = reverseBitsLen q lb)
    (g : List (Nat × Nat)) (col : Nat → Nat → Array Goldilocks)
    (coeffs : Array ByteArray) (hcoeffsSz : coeffs.size = g.length)
    (hcoeffs : ∀ i (hi : i < g.length),
      coeffs.getD i ByteArray.empty =
        colToCoeffs (twiddleLevels (fun m => (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) maxK)
          k ((fieldOfNat (2 ^ k) : Goldilocks)⁻¹).val (TwoAdicOps.cosetShift (F := Goldilocks)).val
          (col (g[i]'hi).1 (g[i]'hi).2))
    (htwFwd : twFwd = twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK) :
    ∀ (fuel b : Nat) (st : Array RowState),
      (∀ r < 2 ^ k, st.getD r default =
        streamState key flags
          (Hashers.rowBlock (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
            g (reverseBitsLen (q * 2 ^ k + r) (k + lb)))) b) →
      ∀ r < 2 ^ k,
        (cosetSmallMultiLoop p key flags twFwd k
          (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) u).val coeffs fuel b st).getD r default =
          finishBlock key flags (8 * g.length) (b + fuel)
            (streamState key flags
              (Hashers.rowBlock (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
                g (reverseBitsLen (q * 2 ^ k + r) (k + lb)))) (b + fuel))
            (Hashers.rowBlock (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
              g (reverseBitsLen (q * 2 ^ k + r) (k + lb))) (b + fuel))
  | 0, b, st, hst, r, hr => by
    unfold cosetSmallMultiLoop finishRowsNatural
    rw [Nat.add_zero, hcoeffsSz, parRange_getD _ _ _ _ _ hr, hst r hr,
      cosetBlockCols_spec p.cols twFwd maxK k lb u hk h32 hmax32 q hq hu g col coeffs hcoeffsSz hcoeffs htwFwd b r hr]
  | fuel + 1, b, st, hst, r, hr => by
    unfold cosetSmallMultiLoop
    have hst' : ∀ r' < 2 ^ k,
        (absorbRowsNatural p.rows key flags (2 ^ k)
          (cosetBlockCols p.cols twFwd k (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (k + lb)) u).val coeffs b)
          b st).getD r' default =
          streamState key flags
            (Hashers.rowBlock (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
              g (reverseBitsLen (q * 2 ^ k + r') (k + lb)))) (b + 1) := by
      intro r' hr'
      rw [absorbRowsNatural_eq, parRange_getD _ _ _ _ _ hr', hst r' hr',
        cosetBlockCols_spec p.cols twFwd maxK k lb u hk h32 hmax32 q hq hu g col coeffs hcoeffsSz hcoeffs htwFwd b r' hr']
      rfl
    have hrec := cosetSmallMultiLoop_spec p key flags twFwd maxK k lb u hk h32 hmax32 q hq hu
      g col coeffs hcoeffsSz hcoeffs htwFwd fuel (b + 1) _ hst' r hr
    rw [show b + 1 + fuel = b + (fuel + 1) by omega] at hrec
    exact hrec

theorem cosetGroupDigests_getD (p : StreamPar) (key : Digest) (flags : UInt32)
    (twFwd : Array ByteArray) (maxK k lb u : Nat)
    (hk : k ≤ maxK) (h32 : k + lb ≤ 32) (hmax32 : maxK ≤ 32) (q : Nat) (hq : q < 2 ^ lb)
    (hu : u = reverseBitsLen q lb)
    (g : List (Nat × Nat)) (col : Nat → Nat → Array Goldilocks)
    (coeffs : Array ByteArray) (hcoeffsSz : coeffs.size = g.length)
    (hcoeffs : ∀ i (hi : i < g.length),
      coeffs.getD i ByteArray.empty =
        colToCoeffs (twiddleLevels (fun m => (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) maxK)
          k ((fieldOfNat (2 ^ k) : Goldilocks)⁻¹).val (TwoAdicOps.cosetShift (F := Goldilocks)).val
          (col (g[i]'hi).1 (g[i]'hi).2))
    (htwFwd : twFwd = twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK)
    (r : Nat) (hr : r < 2 ^ k) :
    (cosetGroupDigests p key flags twFwd k lb u coeffs).getD r default =
      Blake3.hashBlocksWith key flags (8 * g.length)
        (Hashers.rowBlock (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
          g (reverseBitsLen (q * 2 ^ k + r) (k + lb)))) := by
  unfold cosetGroupDigests
  dsimp only
  rw [hcoeffsSz, hashBlocksWith_eq_stream]
  split_ifs with hsingle
  · have hinit := initCvBuf_spec key (2 ^ k)
    have hrec := cosetSmallSingleLoop_spec p.cols key flags twFwd maxK k lb u hk h32 hmax32 q hq hu
      g col coeffs hcoeffsSz hcoeffs htwFwd hsingle
      (max 1 ((8 * g.length + 63) / 64) - 1) 0 (initCvBuf key (2 ^ k))
      (by omega) hinit.1 (fun r' hr' => by rw [hinit.2 r' hr']; rfl) r hr
    simpa [Nat.zero_add] using hrec
  · have h0 : ∀ r' < 2 ^ k, (Array.replicate (2 ^ k) (⟨[], key⟩ : RowState)).getD r' default =
        streamState key flags
          (Hashers.rowBlock (groupRow (fun qc => extend 0 k lb (ldeTables k lb) (col qc.1 qc.2))
            g (reverseBitsLen (q * 2 ^ k + r') (k + lb)))) 0 := by
      intro r' hr'; simp [Array.getD_eq_getD_getElem?, hr', streamState]
    have hrec := cosetSmallMultiLoop_spec p key flags twFwd maxK k lb u hk h32 hmax32 q hq hu
      g col coeffs hcoeffsSz hcoeffs htwFwd (max 1 ((8 * g.length + 63) / 64) - 1) 0 _ h0 r hr
    simpa [Nat.zero_add] using hrec

theorem cosetBottomSingleLoop_eq (p : StreamPar) (compress : Digest → Digest → Digest)
    (subLvls : Array (Option (Array Digest))) (key : Digest) (flags : UInt32)
    (twFwd : Array ByteArray) (maxK rowDepth lb u : Nat)
    (hrd : rowDepth ≤ maxK) (h32 : maxK + lb ≤ 32) (q : Nat) (hq : q < 2 ^ lb)
    (hu : u = reverseBitsLen q lb)
    (g : List (Nat × Nat)) (col : Nat → Nat → Array Goldilocks)
    (coeffs : Array ByteArray) (hcoeffsSz : coeffs.size = g.length)
    (hcoeffs : ∀ i (hi : i < g.length),
      coeffs.getD i ByteArray.empty =
        colToCoeffs (twiddleLevels (fun m => (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) maxK)
          maxK ((fieldOfNat (2 ^ maxK) : Goldilocks)⁻¹).val (TwoAdicOps.cosetShift (F := Goldilocks)).val
          (col (g[i]'hi).1 (g[i]'hi).2))
    (htwFwd : twFwd = twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK)
    (hsingle : g.length ≤ 128) :
    ∀ (fuel b : Nat) (cvTree : CvTree),
      b + fuel = max 1 ((8 * g.length + 63) / 64) - 1 →
      CvTreeOk key flags
        (fun r => Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
          g (reverseBitsLen (q * 2 ^ maxK + r) (maxK + lb))))
        b (2 ^ (maxK - rowDepth)) rowDepth 0 cvTree →
      cosetBottomSingleLoop p compress subLvls flags twFwd maxK rowDepth
        (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (maxK + lb)) u).val coeffs fuel b cvTree =
        subNodeSpec compress subLvls
          (fun r => Blake3.hashBlocksWith key flags (8 * g.length)
            (Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
              g (reverseBitsLen (q * 2 ^ maxK + r) (maxK + lb)))))
          maxK 0 0
  | 0, b, cvTree, hbf, hok => by
    unfold cosetBottomSingleLoop
    dsimp only
    rw [Nat.add_zero] at hbf
    have hlt16 : b < 16 := by omega
    let c8 := cosetBlockCols p.cols twFwd maxK
      (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (maxK + lb)) u).val coeffs b
    have hrowBlk : ∀ r < 2 ^ maxK,
        Hashers.wordsBlock
          (getWord (c8.getD 0 ByteArray.empty) r) (getWord (c8.getD 1 ByteArray.empty) r)
          (getWord (c8.getD 2 ByteArray.empty) r) (getWord (c8.getD 3 ByteArray.empty) r)
          (getWord (c8.getD 4 ByteArray.empty) r) (getWord (c8.getD 5 ByteArray.empty) r)
          (getWord (c8.getD 6 ByteArray.empty) r) (getWord (c8.getD 7 ByteArray.empty) r) =
        Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
          g (reverseBitsLen (q * 2 ^ maxK + r) (maxK + lb))) b :=
      fun r hr => cosetBlockCols_spec p.cols twFwd maxK maxK lb u le_rfl h32 (by omega)
        q hq hu g col coeffs hcoeffsSz hcoeffs htwFwd b r hr
    let leaf := fun r => Blake3.hashBlocksWith key flags (8 * g.length)
      (Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
        g (reverseBitsLen (q * 2 ^ maxK + r) (maxK + lb))))
    let P : Nat → ByteArray → Prop := fun idx cv =>
      (idx + 1) * 2 ^ (maxK - rowDepth) ≤ 2 ^ maxK ∧
      ∀ d < 2 ^ (maxK - rowDepth), getDigestAt cv d =
        (streamState key flags
          (Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
            g (reverseBitsLen (q * 2 ^ maxK + (idx * 2 ^ (maxK - rowDepth) + d)) (maxK + lb)))) b).cv
    have hP : ∀ (rem idx : Nat) (t : CvTree),
        (idx + 1) * 2 ^ rem * 2 ^ (maxK - rowDepth) ≤ 2 ^ maxK →
        CvTreeOk key flags
          (fun r => Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
            g (reverseBitsLen (q * 2 ^ maxK + r) (maxK + lb))))
          b (2 ^ (maxK - rowDepth)) rem idx t →
        CvTreeAll P rem idx t := by
      intro rem
      induction rem with
      | zero =>
        intro idx t hbd ht
        cases t with
        | leaf cv => exact ⟨by simpa using hbd, ht.2⟩
        | node _ _ => exact False.elim ht
      | succ rem ih =>
        intro idx t hbd ht
        cases t with
        | leaf _ => exact False.elim ht
        | node l r =>
          have hbdL : (2 * idx + 1) * 2 ^ rem * 2 ^ (maxK - rowDepth) ≤ 2 ^ maxK := by
            rw [Nat.pow_succ] at hbd
            have hle : (2 * idx + 1) * 2 ^ rem ≤ (idx + 1) * (2 ^ rem * 2) := by
              have : (idx + 1) * (2 ^ rem * 2) = (2 * idx + 2) * 2 ^ rem := by ring
              rw [this]; exact Nat.mul_le_mul_right _ (by omega)
            exact Nat.le_trans (Nat.mul_le_mul_right _ hle) hbd
          have hbdR : (2 * idx + 2) * 2 ^ rem * 2 ^ (maxK - rowDepth) ≤ 2 ^ maxK := by
            rw [Nat.pow_succ] at hbd
            have heq : (2 * idx + 2) * 2 ^ rem = (idx + 1) * (2 ^ rem * 2) := by ring
            rw [heq]; exact hbd
          exact ⟨ih (2 * idx) l hbdL ht.1, ih (2 * idx + 1) r hbdR ht.2⟩
    have hpowEq : 1 * 2 ^ rowDepth * 2 ^ (maxK - rowDepth) ≤ 2 ^ maxK := by
      rw [Nat.one_mul, ← Nat.pow_add, Nat.add_sub_cancel' hrd]
    have hfin := CvTree_finishPar_eq compress subLvls maxK rowDepth hrd leaf
      (fun idx cvBuf => finishCvChunkFrontier compress subLvls maxK c8 flags (8 * coeffs.size) b
        (2 ^ maxK) (idx * 2 ^ (maxK - rowDepth)) (2 ^ (maxK - rowDepth)) cvBuf)
      0 rowDepth 0 cvTree P (Nat.zero_add _)
      (fun idx' cv ⟨hbd', hget'⟩ => by
        rw [hcoeffsSz]
        refine finishCvChunkFrontier_eq compress subLvls maxK rowDepth idx' hrd c8 flags
          (8 * g.length) b cv leaf fun d hd => ?_
        have hrlt : idx' * 2 ^ (maxK - rowDepth) + d < 2 ^ maxK := by
          have : idx' * 2 ^ (maxK - rowDepth) + 2 ^ (maxK - rowDepth) =
              (idx' + 1) * 2 ^ (maxK - rowDepth) := by ring
          omega
        rw [hget' d hd, hrowBlk _ hrlt, finishSingleChunk_eq key]
        dsimp only [leaf]
        rw [hashBlocksWith_eq_stream, ← hbf]
        have hnil := streamState_stack_nil key flags
          (Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
            g (reverseBitsLen (q * 2 ^ maxK + (idx' * 2 ^ (maxK - rowDepth) + d)) (maxK + lb)))) b hlt16
        cases hst : streamState key flags
            (Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
              g (reverseBitsLen (q * 2 ^ maxK + (idx' * 2 ^ (maxK - rowDepth) + d)) (maxK + lb)))) b with
        | mk stk cv0 =>
          rw [hst] at hnil; dsimp only at hnil; subst hnil; rfl)
      (hP rowDepth 0 cvTree hpowEq hok)
    simpa [Nat.sub_zero] using hfin
  | fuel + 1, b, cvTree, hbf, hok => by
    unfold cosetBottomSingleLoop
    dsimp only
    have hb15 : b % 16 ≠ 15 := by omega
    have hrowBlk : ∀ r < 2 ^ maxK,
        Hashers.wordsBlock
          (getWord ((cosetBlockCols p.cols twFwd maxK _ coeffs b).getD 0 ByteArray.empty) r)
          (getWord ((cosetBlockCols p.cols twFwd maxK _ coeffs b).getD 1 ByteArray.empty) r)
          (getWord ((cosetBlockCols p.cols twFwd maxK _ coeffs b).getD 2 ByteArray.empty) r)
          (getWord ((cosetBlockCols p.cols twFwd maxK _ coeffs b).getD 3 ByteArray.empty) r)
          (getWord ((cosetBlockCols p.cols twFwd maxK _ coeffs b).getD 4 ByteArray.empty) r)
          (getWord ((cosetBlockCols p.cols twFwd maxK _ coeffs b).getD 5 ByteArray.empty) r)
          (getWord ((cosetBlockCols p.cols twFwd maxK _ coeffs b).getD 6 ByteArray.empty) r)
          (getWord ((cosetBlockCols p.cols twFwd maxK _ coeffs b).getD 7 ByteArray.empty) r) =
        Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
          g (reverseBitsLen (q * 2 ^ maxK + r) (maxK + lb))) b :=
      fun r hr => cosetBlockCols_spec p.cols twFwd maxK maxK lb u le_rfl h32 (by omega)
        q hq hu g col coeffs hcoeffsSz hcoeffs htwFwd b r hr
    have hpowEq : (0 + 1) * 2 ^ rowDepth * 2 ^ (maxK - rowDepth) ≤ 2 ^ maxK := by
      rw [Nat.zero_add, Nat.one_mul, ← Nat.pow_add, Nat.add_sub_cancel' hrd]
    have hok' := CvTree_mapPar_absorb key flags
      (fun r => Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
        g (reverseBitsLen (q * 2 ^ maxK + r) (maxK + lb))))
      _ b (2 ^ maxK) (2 ^ (maxK - rowDepth)) hb15 hrowBlk rowDepth 0 cvTree hpowEq hok
    exact cosetBottomSingleLoop_eq p compress subLvls key flags twFwd maxK rowDepth lb u hrd h32
      q hq hu g col coeffs hcoeffsSz hcoeffs htwFwd hsingle fuel (b + 1) _ (by omega) hok'

theorem finishMultiFrontierLoop_eq (compress : Digest → Digest → Digest)
    (subLvls : Array (Option (Array Digest))) (maxK : Nat) (key : Digest) (flags : UInt32)
    (len b : Nat) (p0 p1 p2 p3 p4 p5 p6 p7 : ByteArray) (st : Array RowState)
    (leaf : Nat → Digest) :
    ∀ (rem r : Nat) (f : List Digest),
      (∀ d < rem, finishBlock key flags len b (st.getD (r + d) default)
          (Hashers.wordsBlock (getWord p0 (r + d)) (getWord p1 (r + d))
            (getWord p2 (r + d)) (getWord p3 (r + d)) (getWord p4 (r + d))
            (getWord p5 (r + d)) (getWord p6 (r + d)) (getWord p7 (r + d))) = leaf (r + d)) →
      finishMultiFrontierLoop compress subLvls maxK key flags len b p0 p1 p2 p3 p4 p5 p6 p7 st
        rem r f = frontierFold compress subLvls maxK leaf rem r f
  | 0, _, _, _ => rfl
  | rem + 1, r, f, hleaf => by
    unfold finishMultiFrontierLoop frontierFold
    dsimp only
    have h0 := hleaf 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0]
    exact finishMultiFrontierLoop_eq compress subLvls maxK key flags len b p0 p1 p2 p3 p4 p5 p6 p7 st
      leaf rem (r + 1) _ fun d hd => by
        have h' := hleaf (d + 1) (by omega)
        rw [show r + (d + 1) = (r + 1) + d by omega] at h'
        exact h'

theorem cosetBottomMultiLoop_eq (p : StreamPar) (compress : Digest → Digest → Digest)
    (subLvls : Array (Option (Array Digest))) (key : Digest) (flags : UInt32)
    (twFwd : Array ByteArray) (maxK lb u : Nat) (h32 : maxK + lb ≤ 32) (q : Nat) (hq : q < 2 ^ lb)
    (hu : u = reverseBitsLen q lb)
    (g : List (Nat × Nat)) (col : Nat → Nat → Array Goldilocks)
    (coeffs : Array ByteArray) (hcoeffsSz : coeffs.size = g.length)
    (hcoeffs : ∀ i (hi : i < g.length),
      coeffs.getD i ByteArray.empty =
        colToCoeffs (twiddleLevels (fun m => (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) maxK)
          maxK ((fieldOfNat (2 ^ maxK) : Goldilocks)⁻¹).val (TwoAdicOps.cosetShift (F := Goldilocks)).val
          (col (g[i]'hi).1 (g[i]'hi).2))
    (htwFwd : twFwd = twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK) :
    ∀ (fuel b : Nat) (st : Array RowState),
      b + fuel = max 1 ((8 * g.length + 63) / 64) - 1 →
      (∀ r < 2 ^ maxK, st.getD r default =
        streamState key flags
          (Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
            g (reverseBitsLen (q * 2 ^ maxK + r) (maxK + lb)))) b) →
      cosetBottomMultiLoop p compress subLvls key flags twFwd maxK
        (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (maxK + lb)) u).val coeffs fuel b st =
        subNodeSpec compress subLvls
          (fun r => Blake3.hashBlocksWith key flags (8 * g.length)
            (Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
              g (reverseBitsLen (q * 2 ^ maxK + r) (maxK + lb)))))
          maxK 0 0
  | 0, b, st, hbf, hst => by
    unfold cosetBottomMultiLoop
    dsimp only
    rw [Nat.add_zero] at hbf
    rw [hcoeffsSz]
    rw [finishMultiFrontierLoop_eq compress subLvls maxK key flags (8 * g.length) b
      _ _ _ _ _ _ _ _ st
      (fun r => Blake3.hashBlocksWith key flags (8 * g.length)
        (Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
          g (reverseBitsLen (q * 2 ^ maxK + r) (maxK + lb)))))
      (2 ^ maxK) 0 [] (fun d hd => by
        rw [Nat.zero_add, hst d hd,
          cosetBlockCols_spec p.cols twFwd maxK maxK lb u le_rfl h32 (by omega)
            q hq hu g col coeffs hcoeffsSz hcoeffs htwFwd b d hd,
          hashBlocksWith_eq_stream, ← hbf])]
    have hfold := frontierFold_pow2 compress subLvls maxK
      (fun r => Blake3.hashBlocksWith key flags (8 * g.length)
        (Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
          g (reverseBitsLen (q * 2 ^ maxK + r) (maxK + lb)))))
      maxK 0 0 [] (Nat.zero_add _)
    simp only [Nat.zero_mul] at hfold
    rw [hfold]; rfl
  | fuel + 1, b, st, hbf, hst => by
    unfold cosetBottomMultiLoop
    dsimp only
    let c8 := cosetBlockCols p.cols twFwd maxK
      (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (maxK + lb)) u).val coeffs b
    have hst' : ∀ r' < 2 ^ maxK,
        (absorbRowsNatural p.rows key flags (2 ^ maxK) c8 b st).getD r' default =
          streamState key flags
            (Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
              g (reverseBitsLen (q * 2 ^ maxK + r') (maxK + lb)))) (b + 1) := by
      intro r' hr'
      rw [absorbRowsNatural_eq, parRange_getD _ _ _ _ _ hr', hst r' hr',
        cosetBlockCols_spec p.cols twFwd maxK maxK lb u le_rfl h32 (by omega)
          q hq hu g col coeffs hcoeffsSz hcoeffs htwFwd b r' hr']
      rfl
    exact cosetBottomMultiLoop_eq p compress subLvls key flags twFwd maxK lb u h32 q hq hu
      g col coeffs hcoeffsSz hcoeffs htwFwd fuel (b + 1)
      (absorbRowsNatural p.rows key flags (2 ^ maxK) c8 b st) (by omega) hst'

/-! ### Linking `subNodeSpec` and `foldTopTree` to `Tree.nodeFrom` -/

theorem subNodeSpec_eq_nodeFrom (H : MerkleHasher Goldilocks Digest) (ms : List (RowsMatrix Goldilocks))
    (subLvls : Array (Option (Array Digest))) (lb maxK q : Nat) (leaf : Nat → Digest)
    (hhas : ∀ d < maxK, lvlHas subLvls d = ms.any fun M => decide (M.logHeight = d + lb))
    (hget : ∀ d < maxK, ∀ r < 2 ^ d, lvlHas subLvls d = true →
      lvlGet subLvls d r = H.hashRows (FixedKeygen.Tree.groupAt ms (d + lb) (q * 2 ^ d + r)).toArray)
    (hleaf : ∀ r < 2 ^ maxK,
      leaf r = H.hashRows (FixedKeygen.Tree.groupAt ms (maxK + lb) (q * 2 ^ maxK + r)).toArray) :
    ∀ (dist d r : Nat), d + dist = maxK → r < 2 ^ d →
      subNodeSpec H.compress subLvls leaf dist d r =
        FixedKeygen.Tree.nodeFrom H ms dist (d + lb) (q * 2 ^ d + r)
  | 0, d, r, hd, hr => by
    subst hd
    simpa [subNodeSpec, FixedKeygen.Tree.nodeFrom] using hleaf r hr
  | dist + 1, d, r, hd, hr => by
    have hdlt : d < maxK := by omega
    have eL : 2 * (q * 2 ^ d + r) = q * 2 ^ (d + 1) + 2 * r := by rw [Nat.pow_succ]; ring
    have eR : 2 * (q * 2 ^ d + r) + 1 = q * 2 ^ (d + 1) + (2 * r + 1) := by rw [Nat.pow_succ]; ring
    have hL := subNodeSpec_eq_nodeFrom H ms subLvls lb maxK q leaf hhas hget hleaf
      dist (d + 1) (2 * r) (by omega) (by rw [Nat.pow_succ]; omega)
    have hR := subNodeSpec_eq_nodeFrom H ms subLvls lb maxK q leaf hhas hget hleaf
      dist (d + 1) (2 * r + 1) (by omega) (by rw [Nat.pow_succ]; omega)
    unfold subNodeSpec FixedKeygen.Tree.nodeFrom FixedKeygen.Tree.injectAt
    dsimp only
    rw [show d + lb + 1 = (d + 1) + lb by omega, eR, eL, hL, hR, ← hhas d hdlt]
    by_cases hh : lvlHas subLvls d = true
    · rw [ite_eq_left hh, ite_eq_left hh, hget d hdlt r hr hh]
    · rw [ite_eq_right hh, ite_eq_right hh]

theorem foldTopTree_eq_nodeFrom (H : MerkleHasher Goldilocks Digest) (ms : List (RowsMatrix Goldilocks))
    (roots : Array Digest) (lb maxK : Nat)
    (hno : ∀ h < lb, (ms.any fun M => decide (M.logHeight = h)) = false)
    (hroots : ∀ q < 2 ^ lb, roots.getD q default = FixedKeygen.Tree.nodeFrom H ms maxK lb q) :
    ∀ (dist h j : Nat), dist + h = lb → j < 2 ^ h →
      foldTopTree H.compress roots dist j =
        FixedKeygen.Tree.nodeFrom H ms (maxK + dist) h j
  | 0, h, j, hd, hj => by
    rw [Nat.zero_add] at hd
    subst hd
    simpa [foldTopTree] using hroots j hj
  | dist + 1, h, j, hd, hj => by
    have hL := foldTopTree_eq_nodeFrom H ms roots lb maxK hno hroots dist (h + 1) (2 * j)
      (by omega) (by rw [Nat.pow_succ]; omega)
    have hR := foldTopTree_eq_nodeFrom H ms roots lb maxK hno hroots dist (h + 1) (2 * j + 1)
      (by omega) (by rw [Nat.pow_succ]; omega)
    unfold foldTopTree
    rw [show maxK + (dist + 1) = (maxK + dist) + 1 by omega]
    unfold FixedKeygen.Tree.nodeFrom FixedKeygen.Tree.injectAt
    rw [hL, hR, hno h (by omega)]
    rfl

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

private theorem maxLogHeight_spec_of_nonempty :
    ∀ {ds : List Dimensions}, ds ≠ [] →
      (∀ d ∈ ds, d.logHeight ≤ maxLogHeight ds) ∧
      ∃ d ∈ ds, d.logHeight = maxLogHeight ds
  | [], h => absurd rfl h
  | [d], _ => ⟨fun x hx => by simp at hx; subst hx; simp [maxLogHeight],
      ⟨d, List.mem_cons_self .., by simp [maxLogHeight]⟩⟩
  | d1 :: d2 :: ds, _ => by
    have ih := maxLogHeight_spec_of_nonempty (ds := d2 :: ds) (by simp)
    have hfold : maxLogHeight (d1 :: d2 :: ds) = max d1.logHeight (maxLogHeight (d2 :: ds)) := rfl
    rw [hfold]
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih.1 x hmem) (Nat.le_max_right ..)
    · by_cases hle : d1.logHeight ≤ maxLogHeight (d2 :: ds)
      · obtain ⟨d, hd, heq⟩ := ih.2
        exact ⟨d, List.mem_cons_of_mem _ hd, by omega⟩
      · exact ⟨d1, List.mem_cons_self .., by omega⟩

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
  cases ha : (List.range sys.circuits.size).any (fun ci => !(sys.preprocessedIndices.getD ci none).isNone)
  · -- Empty fixed batch: no circuit has a preprocessed matrix
    simp only [Bool.not_false, ↓reduceIte]
    have hnone : ∀ ci < sys.circuits.size, (sys.preprocessedIndices.getD ci none).isNone = true := by
      intro ci hci
      have h := List.any_eq_false.mp ha ci (List.mem_range.mpr hci)
      cases hpre : (sys.preprocessedIndices.getD ci none).isNone
      · rw [hpre] at h; exact absurd h (by decide)
      · rfl
    have hdm : heightDims sys logRows = [] := by
      unfold heightDims
      rw [List.filterMap_eq_nil_iff]
      intro ci hci
      simp only [hnone ci (List.mem_range.mp hci), ↓reduceIte]
    have hfm : fixedMats sys T = [] := by
      unfold fixedMats
      rw [List.filterMap_eq_nil_iff]
      intro ci hci
      simp only [hnone ci (List.mem_range.mp hci), ↓reduceIte]
    rw [hdm, hfm]
    rfl
  · -- Non-empty fixed batch: every matrix has `logHeight = k_i + lb ≥ lb`
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set lb := sys.fri.logBlowup
    set maxH := maxLogHeight (heightDims sys logRows)
    set maxK := maxH - lb
    have hneDims : heightDims sys logRows ≠ [] := by
      obtain ⟨ci, hci, hpre⟩ := List.any_eq_true.mp ha
      intro hemp
      have hfm : (if (sys.preprocessedIndices.getD ci none).isNone then none
          else some ({ width := (sys.circuits.getD ci default).preprocessedWidth
                       logHeight := logRows ci + lb } : Dimensions)) = none := by
        have h := (List.filterMap_eq_nil_iff.mp hemp) ci hci
        exact h
      cases hpr : (sys.preprocessedIndices.getD ci none).isNone
      · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hfm
        cases hfm
      · simp only [hpr, Bool.not_true, Bool.false_eq_true] at hpre
    obtain ⟨hmaxLe, ⟨dMax, hdMaxMem, hdMaxEq⟩⟩ := maxLogHeight_spec_of_nonempty hneDims
    -- Extract the witness circuit achieving `maxH`
    have hdMaxInfo : ∃ ci < sys.circuits.size,
        (sys.preprocessedIndices.getD ci none).isNone = false ∧
        logRows ci + lb = maxH := by
      unfold heightDims at hdMaxMem
      obtain ⟨ci, hci, hsome⟩ := List.mem_filterMap.mp hdMaxMem
      cases hpr : (sys.preprocessedIndices.getD ci none).isNone
      · simp only [hpr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome
        refine ⟨ci, List.mem_range.mp hci, hpr, ?_⟩
        dsimp only [maxH, lb]
        rw [← hdMaxEq, ← hsome]
      · simp only [hpr, ↓reduceIte] at hsome
        cases hsome
    obtain ⟨ciMax, hciMax, hpreMax, hlogMax⟩ := hdMaxInfo
    have hlbLeMaxH : lb ≤ maxH := by omega
    have hmaxKAdd : maxK + lb = maxH := by omega
    have hmaxH32 : maxH ≤ 32 := by
      have hta := hc.twoAdic ciMax hciMax hpreMax
      rw [hc.log ciMax hciMax] at hlogMax
      have h2a : TwoAdicOps.twoAdicity (F := Goldilocks) = 32 := rfl
      omega
    have hmaxK32 : maxK + lb ≤ 32 := by omega
    have hanyMax : (List.range sys.circuits.size).any (inGroup sys logRows (maxK + lb)) = true := by
      rw [List.any_eq_true]
      exact ⟨ciMax, List.mem_range.mpr hciMax, by
        rw [inGroup_of_not_isNone hpreMax, hmaxKAdd, hlogMax]; exact decide_eq_true rfl⟩
    -- No matrix has `logHeight < lb`
    have hnoLow : ∀ h < lb, ((fixedMats sys T).any fun M => decide (M.logHeight = h)) = false := by
      intro h hh
      rw [hany h, List.any_eq_false]
      intro ci _
      unfold inGroup
      have hne : ¬ (logRows ci + sys.fri.logBlowup = h) := by dsimp only [lb] at hh; omega
      simp only [hne, decide_false, Bool.and_false, Bool.false_eq_true, not_false_eq_true]
    -- Characterize `fixedCoeffGroups`
    set coeffGroups := fixedCoeffGroups p sys logRows col lb maxK
    set twFwd := twiddleLevels (TwoAdicOps.twoAdicGenerator (F := Goldilocks)) maxK
    set twInv := twiddleLevels (fun m => (TwoAdicOps.twoAdicGenerator (F := Goldilocks) m)⁻¹) maxK
    have hcgSpec : ∀ k ≤ maxK,
        coeffGroups.getD k none =
          if (List.range sys.circuits.size).any (inGroup sys logRows (k + lb)) then
            some ((groupCols sys logRows (k + lb)).map fun qc =>
              colToCoeffs twInv k ((fieldOfNat (2 ^ k) : Goldilocks)⁻¹).val
                (TwoAdicOps.cosetShift (F := Goldilocks)).val (col qc.1 qc.2)).toArray
          else none := by
      intro k hk
      unfold coeffGroups fixedCoeffGroups
      dsimp only
      rw [getD_ofFn _ _ _ (by omega)]
      simp only [parMap_eq]
      rfl
    -- Show each coset subtree `q < 2 ^ lb` matches `Tree.nodeFrom (baseHasherSep sep) (fixedMats sys T) maxK lb q`
    have hsub : ∀ q < 2 ^ lb,
        ((parMap p.cosets (fun q => cosetSubtreeRoot p sep lb maxK twFwd coeffGroups q)
          (List.range (2 ^ lb))).toArray).getD q default =
          FixedKeygen.Tree.nodeFrom (baseHasherSep sep) (fixedMats sys T) maxK lb q := by
      intro q hq
      rw [parMap_eq]
      simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
        List.getElem?_range hq, Option.map_some, Option.getD_some]
      unfold cosetSubtreeRoot
      dsimp only
      set u := reverseBitsLen q lb
      set subLvls : Array (Option (Array Digest)) := Array.ofFn (n := maxK) fun k =>
        match coeffGroups.getD k.val none with
        | none => none
        | some coeffs =>
          some (cosetGroupDigests p sep.leafKey Blake3.flagDeriveKeyMaterial twFwd k.val lb u coeffs)
      have hhasSub : ∀ d < maxK,
          lvlHas subLvls d = (fixedMats sys T).any fun M => decide (M.logHeight = d + lb) := by
        intro d hd
        rw [hany (d + lb)]
        unfold lvlHas subLvls
        rw [getD_ofFn _ _ _ hd, hcgSpec d (by omega)]
        cases (List.range sys.circuits.size).any (inGroup sys logRows (d + lb)) <;> rfl
      have hgetSub : ∀ d < maxK, ∀ r < 2 ^ d, lvlHas subLvls d = true →
          lvlGet subLvls d r =
            (baseHasherSep sep).hashRows
              (FixedKeygen.Tree.groupAt (fixedMats sys T) (d + lb) (q * 2 ^ d + r)).toArray := by
        intro d hd r hr hhas
        have hg : (List.range sys.circuits.size).any (inGroup sys logRows (d + lb)) = true := by
          rw [hhasSub d hd, hany (d + lb)] at hhas; exact hhas
        unfold lvlGet subLvls
        rw [getD_ofFn _ _ _ hd, hcgSpec d (by omega)]
        simp only [hg, ↓reduceIte, Option.getD_some]
        set g := groupCols sys logRows (d + lb)
        set cs := (g.map fun qc =>
          colToCoeffs twInv d ((fieldOfNat (2 ^ d) : Goldilocks)⁻¹).val
            (TwoAdicOps.cosetShift (F := Goldilocks)).val (col qc.1 qc.2)).toArray
        have hcsSz : cs.size = g.length := by simp [cs]
        have hcsGet : ∀ i (hi : i < g.length), cs.getD i ByteArray.empty =
            colToCoeffs twInv d ((fieldOfNat (2 ^ d) : Goldilocks)⁻¹).val
              (TwoAdicOps.cosetShift (F := Goldilocks)).val (col (g[i]'hi).1 (g[i]'hi).2) := by
          intro i hi
          simp [cs, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
            List.getElem?_eq_getElem hi]
        rw [cosetGroupDigests_getD p sep.leafKey Blake3.flagDeriveKeyMaterial twFwd maxK d lb u
          (by omega) (by omega) (by omega) q hq rfl g col cs hcsSz hcsGet rfl r hr]
        rw [groupAt_fixedMats 0 hc (d + lb) (q * 2 ^ d + r), Nat.add_sub_cancel]
        rw [← groupRow_size (fun qc => extend 0 d lb (ldeTables d lb) (col qc.1 qc.2))
          g (reverseBitsLen (q * 2 ^ d + r) (d + lb))]
        rfl
      -- Bottom height `maxK` is present (`hanyMax = true`)
      rw [hcgSpec maxK le_rfl]
      simp only [hanyMax, ↓reduceIte]
      set gM := groupCols sys logRows (maxK + lb)
      set csM := (gM.map fun qc =>
        colToCoeffs twInv maxK ((fieldOfNat (2 ^ maxK) : Goldilocks)⁻¹).val
          (TwoAdicOps.cosetShift (F := Goldilocks)).val (col qc.1 qc.2)).toArray
      have hcsMSz : csM.size = gM.length := by simp [csM]
      have hcsMGet : ∀ i (hi : i < gM.length), csM.getD i ByteArray.empty =
          colToCoeffs twInv maxK ((fieldOfNat (2 ^ maxK) : Goldilocks)⁻¹).val
            (TwoAdicOps.cosetShift (F := Goldilocks)).val (col (gM[i]'hi).1 (gM[i]'hi).2) := by
        intro i hi
        simp [csM, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
          List.getElem?_eq_getElem hi]
      have hleafEq : ∀ r < 2 ^ maxK,
          Blake3.hashBlocksWith sep.leafKey Blake3.flagDeriveKeyMaterial (8 * gM.length)
            (Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
              gM (reverseBitsLen (q * 2 ^ maxK + r) (maxK + lb)))) =
          (baseHasherSep sep).hashRows
            (FixedKeygen.Tree.groupAt (fixedMats sys T) (maxK + lb) (q * 2 ^ maxK + r)).toArray := by
        intro r _
        rw [groupAt_fixedMats 0 hc (maxK + lb) (q * 2 ^ maxK + r), Nat.add_sub_cancel]
        rw [← groupRow_size (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
          gM (reverseBitsLen (q * 2 ^ maxK + r) (maxK + lb))]
        rfl
      have hcompEq : compressPairFast sep.compressKey = (baseHasherSep sep).compress := by
        funext a b; exact compressPairFast_eq sep.compressKey a b
      rw [hcompEq]
      split_ifs with hsingle
      · have hsingle' : gM.length ≤ 128 := by simpa [hcsMSz] using hsingle
        have hrd : min p.rows maxK ≤ maxK := Nat.min_le_right ..
        rw [hcsMSz]
        change cosetBottomSingleLoop p (baseHasherSep sep).compress subLvls Blake3.flagDeriveKeyMaterial
          twFwd maxK (min p.rows maxK)
          (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (maxK + lb)) u).val csM
          (max 1 ((8 * gM.length + 63) / 64) - 1) 0
          (CvTree.mk (min p.rows maxK) (2 ^ (maxK - min p.rows maxK)) sep.leafKey) = _
        rw [cosetBottomSingleLoop_eq p (baseHasherSep sep).compress subLvls sep.leafKey
          Blake3.flagDeriveKeyMaterial twFwd maxK (min p.rows maxK) lb u hrd hmaxK32
          q hq rfl gM col csM hcsMSz hcsMGet rfl hsingle'
          (max 1 ((8 * gM.length + 63) / 64) - 1) 0 _
          (by rw [Nat.zero_add]) (CvTree_mk_ok ..)]
        have hnode := subNodeSpec_eq_nodeFrom (baseHasherSep sep) (fixedMats sys T) subLvls lb maxK q
          (fun r => Blake3.hashBlocksWith sep.leafKey Blake3.flagDeriveKeyMaterial (8 * gM.length)
            (Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
              gM (reverseBitsLen (q * 2 ^ maxK + r) (maxK + lb)))))
          hhasSub hgetSub hleafEq maxK 0 0 (Nat.zero_add _) (by decide)
        simpa using hnode
      · have h0 : ∀ r' < 2 ^ maxK, (Array.replicate (2 ^ maxK) (⟨[], sep.leafKey⟩ : RowState)).getD r' default =
            streamState sep.leafKey Blake3.flagDeriveKeyMaterial
              (Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
                gM (reverseBitsLen (q * 2 ^ maxK + r') (maxK + lb)))) 0 := by
          intro r' hr'; simp [Array.getD_eq_getD_getElem?, hr', streamState]
        rw [hcsMSz]
        change cosetBottomMultiLoop p (baseHasherSep sep).compress subLvls sep.leafKey
          Blake3.flagDeriveKeyMaterial twFwd maxK
          (npow (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (maxK + lb)) u).val csM
          (max 1 ((8 * gM.length + 63) / 64) - 1) 0
          (Array.replicate (2 ^ maxK) ⟨[], sep.leafKey⟩) = _
        rw [cosetBottomMultiLoop_eq p (baseHasherSep sep).compress subLvls sep.leafKey
          Blake3.flagDeriveKeyMaterial twFwd maxK lb u hmaxK32 q hq rfl gM col csM hcsMSz hcsMGet rfl
          (max 1 ((8 * gM.length + 63) / 64) - 1) 0 _ (by rw [Nat.zero_add]) h0]
        have hnode := subNodeSpec_eq_nodeFrom (baseHasherSep sep) (fixedMats sys T) subLvls lb maxK q
          (fun r => Blake3.hashBlocksWith sep.leafKey Blake3.flagDeriveKeyMaterial (8 * gM.length)
            (Hashers.rowBlock (groupRow (fun qc => extend 0 maxK lb (ldeTables maxK lb) (col qc.1 qc.2))
              gM (reverseBitsLen (q * 2 ^ maxK + r) (maxK + lb)))))
          hhasSub hgetSub hleafEq maxK 0 0 (Nat.zero_add _) (by decide)
        simpa using hnode
    -- Finally fold the top `lb` levels
    have hcompEq : compressPairFast sep.compressKey = (baseHasherSep sep).compress := by
      funext a b; exact compressPairFast_eq sep.compressKey a b
    rw [hcompEq]
    have htop := foldTopTree_eq_nodeFrom (baseHasherSep sep) (fixedMats sys T) _ lb maxK
      hnoLow hsub lb 0 0 (Nat.add_zero _) (by decide)
    rw [hmaxKAdd] at htop
    exact htop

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

open Cryptix.CertiFRI.P3.Wire in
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

/-- info: 'Ix.Cert.ProgramBridge.keyChecksPinnedImported_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyChecksPinnedImported_of_parts

end Ix.Cert.ProgramBridge
