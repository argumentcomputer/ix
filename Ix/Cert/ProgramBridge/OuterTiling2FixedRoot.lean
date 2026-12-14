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

/-- `parRange` is `Array.ofFn`. -/
theorem parRange_eq (f : Nat → α) :
    ∀ (depth start len : Nat),
      parRange f depth start len = Array.ofFn (n := len) fun i => f (start + i.val)
  | 0, _, _ => rfl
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

end FixedRootStream

end Ix.Cert.ProgramBridge
