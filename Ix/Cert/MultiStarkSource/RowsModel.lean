import Ix.Cert.MultiStarkSource.Blake3KeyedHashModel
import IxVM_A_Refinement.Ingress.Compress

set_option autoImplicit false

/-! # The bytes of a row of field elements

`StarkHash::b3_rows` hashes the elements of its rows as the concatenation of their eight
little-endian bytes (`flatBytes`), eight elements to a BLAKE3 block. A block of eight elements is
the block of their 64 bytes; a last block of `k < 8` elements is the block of their `8k` bytes,
zero-padded. On these byte strings the keyed block loop `hashBlocksK` steps one block of eight
elements at a time:

* `hashBlocksK_rows_more`: more than eight elements;
* `hashBlocksK_rows_last`: one to eight elements, the last block;
* `hashBlocksK_rows_nil`: no element, the empty input's single block. -/

namespace MultiStarkSource.Keyed

open _root_.Blake3.Pure (CV compress blockWords)
open IxVM.Refinement.Ingress (u64b)

/-- The eight little-endian bytes of a word. -/
def u64Bytes (x : UInt64) : List UInt8 :=
  [u64b x 0, u64b x 1, u64b x 2, u64b x 3, u64b x 4, u64b x 5, u64b x 6, u64b x 7]

/-- The bytes of a list of words, each little-endian. -/
def flatBytes (xs : List UInt64) : List UInt8 := xs.flatMap u64Bytes

theorem flatBytes_nil : flatBytes [] = [] := rfl

theorem flatBytes_cons (x : UInt64) (xs : List UInt64) :
    flatBytes (x :: xs) = u64Bytes x ++ flatBytes xs := by
  simp [flatBytes]

theorem flatBytes_append (xs ys : List UInt64) :
    flatBytes (xs ++ ys) = flatBytes xs ++ flatBytes ys := by
  simp [flatBytes]

theorem flatBytes_length (xs : List UInt64) : (flatBytes xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [flatBytes_cons, List.length_append, ih]
    simp [u64Bytes]
    ring

theorem flatBytes_take : ∀ (k : Nat) (xs : List UInt64),
    (flatBytes xs).take (8 * k) = flatBytes (xs.take k)
  | 0, xs => by simp [flatBytes_nil]
  | k + 1, [] => by simp [flatBytes_nil]
  | k + 1, x :: xs => by
    rw [flatBytes_cons, List.take_succ_cons, flatBytes_cons,
      show 8 * (k + 1) = (u64Bytes x).length + 8 * k by simp [u64Bytes]; ring,
      List.take_length_add_append, flatBytes_take k xs]

theorem flatBytes_drop : ∀ (k : Nat) (xs : List UInt64),
    (flatBytes xs).drop (8 * k) = flatBytes (xs.drop k)
  | 0, xs => by simp
  | k + 1, [] => by simp [flatBytes_nil]
  | k + 1, x :: xs => by
    rw [flatBytes_cons, List.drop_succ_cons,
      show 8 * (k + 1) = (u64Bytes x).length + 8 * k by simp [u64Bytes]; ring,
      List.drop_length_add_append, flatBytes_drop k xs]

theorem flatBytes_eq_nil {xs : List UInt64} : flatBytes xs = [] ↔ xs = [] := by
  constructor
  · intro h
    have := congrArg List.length h
    rw [flatBytes_length] at this
    simpa using this
  · rintro rfl
    rfl

theorem u64Bytes_zero : u64Bytes 0 = List.replicate 8 0 := by decide

/-- Zero bytes after a block's bytes do not change the block. -/
theorem blockWords_pad (bs : List UInt8) (n : Nat) :
    blockWords (bs ++ List.replicate n 0) = blockWords bs := by
  have key : ∀ i : Nat, (bs ++ List.replicate n 0).toArray[i]?.getD 0 = bs.toArray[i]?.getD 0 := by
    intro i
    rw [List.getElem?_toArray, List.getElem?_toArray]
    by_cases hi : i < bs.length
    · rw [List.getElem?_append_left hi]
    · have hn : bs[i]? = none := List.getElem?_eq_none (by omega)
      rw [List.getElem?_append_right (by omega), hn, List.getElem?_replicate]
      split <;> rfl
  simp only [blockWords, key]

/-! ## Steps of the block loop on element bytes -/

/-- More than eight elements: one block of the first eight, the loop going on with the rest. -/
theorem hashBlocksK_rows_more (key : CV) (xs : List UInt64) (n : Nat) (c : UInt64) (cv : CV)
    (layer : List CV) (long : 8 < xs.length) :
    hashBlocksK key (flatBytes xs) n c cv layer =
      if n = 15 then
        hashBlocksK key (flatBytes (xs.drop 8)) 0 (c + 1) key
          (layer ++ [compress cv (blockWords (flatBytes (xs.take 8))) c 64
            (kFlags false true false)])
      else
        hashBlocksK key (flatBytes (xs.drop 8)) (n + 1) c
          (compress cv (blockWords (flatBytes (xs.take 8))) c 64
            (kFlags (decide (n = 0)) false false)) layer := by
  have hlen : 64 < (flatBytes xs).length := by rw [flatBytes_length]; omega
  have ht : (flatBytes xs).take 64 = flatBytes (xs.take 8) := flatBytes_take 8 xs
  have hd : (flatBytes xs).drop 64 = flatBytes (xs.drop 8) := flatBytes_drop 8 xs
  split
  · subst n
    rw [hashBlocksK_chunk_end key _ c cv layer hlen, ht, hd]
  · rw [hashBlocksK_step key _ n c cv layer hlen (by assumption), ht, hd]

/-- One to eight elements: the last block, of their `8k` bytes. -/
theorem hashBlocksK_rows_last (key : CV) (xs : List UInt64) (n : Nat) (c : UInt64) (cv : CV)
    (layer : List CV) (pos : 0 < xs.length) (short : xs.length ≤ 8) :
    hashBlocksK key (flatBytes xs) n c cv layer =
      layer ++ [compress cv (blockWords (flatBytes xs)) c (8 * xs.length).toUInt32
        (kFlags (decide (n = 0)) true (decide (c = 0)))] := by
  by_cases h8 : xs.length = 8
  · rw [hashBlocksK_last_block key _ n c cv layer (by rw [flatBytes_length, h8]), h8]
    rfl
  · have hs : (flatBytes xs).length < 64 := by rw [flatBytes_length]; omega
    rw [hashBlocksK_short key _ n c cv layer hs,
      finishK_tail (flatBytes xs) n c cv layer (by rw [flatBytes_length]; omega),
      flatBytes_length]

/-- No element at the start of the input: the empty input's single block, which is the root. -/
theorem hashBlocksK_rows_nil (key : CV) (c : UInt64) (cv : CV) (layer : List CV) :
    hashBlocksK key (flatBytes []) 0 c cv layer =
      if c = 0 then layer ++ [compress cv (blockWords []) c 0 (kFlags true true true)]
      else layer := by
  rw [flatBytes_nil, hashBlocksK_short key [] 0 c cv layer (by decide)]
  rfl


/-- More than eight elements at the sixteenth block of a chunk: the block ends the chunk, and the
next chunk starts from the key, in the form the gadget computes the block's chaining value. -/
theorem hashBlocksK_rows_end15 (key : CV) (xs : List UInt64) (c : UInt64) (cv : CV)
    (layer : List CV) (long : 8 < xs.length) :
    hashBlocksK key (flatBytes xs) 15 c cv layer =
      hashBlocksK key (flatBytes (xs.drop 8)) 0 (c + 1) key
        (layer ++ [compress cv (blockWords (flatBytes (xs.take 8))) c
          (8 * min 8 xs.length).toUInt32
          (kFlags (decide (15 = 0)) (decide (xs.drop 8 = []) || decide (15 = 15))
            (decide (xs.drop 8 = []) && decide (c = 0)))]) := by
  have hlen : 64 < (flatBytes xs).length := by rw [flatBytes_length]; omega
  have ht : (flatBytes xs).take 64 = flatBytes (xs.take 8) := flatBytes_take 8 xs
  have hd : (flatBytes xs).drop 64 = flatBytes (xs.drop 8) := flatBytes_drop 8 xs
  have he : decide (xs.drop 8 = []) = false := by
    rw [decide_eq_false_iff_not, List.drop_eq_nil_iff]
    omega
  have hm : min 8 xs.length = 8 := by omega
  rw [he, hm, hashBlocksK_chunk_end key _ c cv layer hlen, ht, hd]
  rfl

/-- More than eight elements inside a chunk: the block's chaining value, in the form the gadget
computes it, carries the loop. -/
theorem hashBlocksK_rows_mid (key : CV) (xs : List UInt64) (n : Nat) (c : UInt64) (cv : CV)
    (layer : List CV) (long : 8 < xs.length) (notLast : n ≠ 15) :
    hashBlocksK key (flatBytes xs) n c cv layer =
      hashBlocksK key (flatBytes (xs.drop 8)) (n + 1) c
        (compress cv (blockWords (flatBytes (xs.take 8))) c (8 * min 8 xs.length).toUInt32
          (kFlags (decide (n = 0)) (decide (xs.drop 8 = []) || decide (n = 15))
            (decide (xs.drop 8 = []) && decide (c = 0)))) layer := by
  have hlen : 64 < (flatBytes xs).length := by rw [flatBytes_length]; omega
  have ht : (flatBytes xs).take 64 = flatBytes (xs.take 8) := flatBytes_take 8 xs
  have hd : (flatBytes xs).drop 64 = flatBytes (xs.drop 8) := flatBytes_drop 8 xs
  have he : decide (xs.drop 8 = []) = false := by
    rw [decide_eq_false_iff_not, List.drop_eq_nil_iff]
    omega
  have hm : min 8 xs.length = 8 := by omega
  rw [he, hm, decide_eq_false notLast, hashBlocksK_step key _ n c cv layer hlen notLast, ht, hd]
  rfl

end MultiStarkSource.Keyed
