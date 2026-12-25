import Ix.Cert.MultiStarkSource.Blake3KeyedModel
import Ix.Cert.MultiStark.Blake3Parity

set_option autoImplicit false

/-! # The model of `StarkHash::b3_dk_hash`, proved against keyed BLAKE3

`StarkHash::b3_dk_hash(key_cv, input)` is `Blake3::hash` in `derive_key` material mode: every
compression starts a chunk from the key `key` in place of the IV and carries the flag
`DERIVE_KEY_MATERIAL = 64` beside the chunk and tree flags. Its block loop
(`b3_dk_hash_blocks`), byte loop (`b3_dk_compress_chunks`, `b3_dk_finish`) and tree reduction
(`b3_dk_compress_layer`) are modeled here by `hashBlocksK`, `finishK` and `clM`, as
`Aiur.Library.Blake3` models the plain hash (`hashBlocks`, `finish`, `compressLayer`). A layer
is a list whose head is the bottom of the stack (`LayerNode::Push(layer, cv)` is
`layer ++ [cv]`); `clM` reads the stack top first, so the root is `clM key layer.reverse`.

`hashModelK_spec` proves that the model computes `Ix.Cert.MultiStark.digestCVWith key 64`,
the root chaining value of BLAKE3 under the initial chaining value `key` and the domain flag
`64`, the form `derive_key`'s second pass and the `v6` domains of `Cryptix.CertiFRI.P3.Blake3Domain`
take:
* within a chunk the model's blocks are those of `chunkLoopWith 64` (`hashBlocksK_last`,
  `hashBlocksK_chunk`), so the layer holds the chunk chaining values (`hashBlocksK_chunks`);
* `clM` of those is the root of `mergeLevelsWith key 64` (`clM_mergeLevelsWith`): a pass of
  `b3_dk_next_layer` without `ROOT` pairs the values in order (`nlM_false_spec`), and `ROOT`
  only reaches the last pair (`nlM_root`). -/

namespace MultiStarkSource.Keyed

open _root_.Blake3.Pure (CV Output compress blockWords)
open Aiur.Library.Blake3 (blockFlags)
open Ix.Cert.MultiStark (chunkLoopWith chunkLoopWith_of_le chunkLoopWith_of_gt chunkOutputWith
  chunkOutputsWith parentOutputWith pairOutputsWith mergeLevelsWith subtreeWith subtreeWith_of_le
  digestCVWith digestWith digestCVWith_eq_mergeLevelsWith digestWith_eq_cvBytes_digestCVWith)

/-! ## The model -/

/-- The flags of a chunk block in `derive_key` material mode:
`64 + CHUNK_START * start + CHUNK_END * end + ROOT * root`. -/
def kFlags (start finish root : Bool) : UInt32 := 64 ||| blockFlags start finish root

theorem kFlags_nat (s e r : Bool) :
    (kFlags s e r).toNat = 64 + (if s then 1 else 0) + 2 * (if e then 1 else 0) +
      8 * (if r then 1 else 0) := by
  cases s <;> cases e <;> cases r <;> decide

theorem kFlags_lt (s e r : Bool) : (kFlags s e r).toNat < 256 := by
  cases s <;> cases e <;> cases r <;> decide

theorem kFlags_step (s : Bool) : kFlags s false false = 64 ||| (if s then 1 else 0) := by
  cases s <;> decide

theorem kFlags_end (s : Bool) : kFlags s true false = 64 ||| ((if s then 1 else 0) ||| 2) := by
  cases s <;> decide

theorem kFlags_root (s : Bool) :
    kFlags s true true = (64 ||| ((if s then 1 else 0) ||| 2)) ||| 8 := by
  cases s <;> decide

/-- **`StarkHash::b3_dk_finish(byte_acc, block_index, chunk_index, chunk_count, block_digest,
layer)`**: `byte_acc` holds the last block's `blockIndex` bytes, last first, and `chunkIndex`
counts the chunk's bytes. -/
def finishK (byteAcc : List UInt8) (blockIndex chunkIndex : Nat) (chunkCount : UInt64)
    (blockDigest : CV) (layer : List CV) : List CV :=
  if blockIndex = 0 then
    if chunkIndex = 0 then
      if chunkCount = 0 then
        layer ++ [compress blockDigest (blockWords []) chunkCount 0 (kFlags true true true)]
      else layer
    else layer ++ [blockDigest]
  else
    layer ++ [compress blockDigest (blockWords byteAcc.reverse) chunkCount blockIndex.toUInt32
      (kFlags (decide (chunkIndex - blockIndex = 0)) true (decide (chunkCount = 0)))]

/-- **`StarkHash::b3_dk_hash_blocks(key_cv, input, block_no, chunk_count, cv, layer)`**: a block
per step while 64 bytes are left, a new chunk from `key` after the sixteenth; the last 0 to 63
bytes go to the byte loop, which ends in `finishK`. -/
def hashBlocksK (key : CV) (input : List UInt8) (blockNo : Nat) (chunkCount : UInt64) (cv : CV)
    (layer : List CV) : List CV :=
  if _full : 64 ≤ input.length then
    let empty := (input.drop 64).isEmpty
    let digest := compress cv (blockWords (input.take 64)) chunkCount 64
      (kFlags (decide (blockNo = 0)) (empty || decide (blockNo = 15))
        (empty && decide (chunkCount = 0)))
    if empty then layer ++ [digest]
    else if blockNo = 15 then
      hashBlocksK key (input.drop 64) 0 (chunkCount + 1) key (layer ++ [digest])
    else hashBlocksK key (input.drop 64) (blockNo + 1) chunkCount digest layer
  else finishK input.reverse input.length (64 * blockNo + input.length) chunkCount cv layer
termination_by input.length
decreasing_by all_goals (simp only [List.length_drop]; omega)

/-- **`StarkHash::b3_dk_hash(key_cv, input)`**. -/
def hashModelK (key : CV) (input : List UInt8) : CV :=
  clM key (hashBlocksK key input 0 0 key []).reverse

/-! ## Steps of the block loop -/

/-- The chaining value an output adds to the tree: its root form (counter 0, `ROOT`) when
`root`. -/
def outputCVK (root : Bool) (output : Output) : CV :=
  if root then compress output.cv output.block 0 output.blockLen (output.flags ||| 8)
  else output.chainingValue

theorem outputCVK_of_ne {count : UInt64} (nonzero : count ≠ 0) (output : Output) :
    outputCVK (decide (count = 0)) output = output.chainingValue := by
  rw [decide_eq_false nonzero]
  rfl

/-- A chunk's last block, as `chunkLoopWith 64` leaves it, gives the model's chaining value. -/
theorem outputCVK_last (count : UInt64) (cv : CV) (block : _root_.Blake3.Pure.Block)
    (len : UInt32) (start : Bool) :
    outputCVK (decide (count = 0)) ⟨cv, block, len, count, 64 ||| ((if start then 1 else 0) ||| 2)⟩ =
      compress cv block count len (kFlags start true (decide (count = 0))) := by
  by_cases zero : count = 0
  · subst zero
    rw [decide_eq_true (rfl : (0 : UInt64) = 0), kFlags_root]
    rfl
  · rw [decide_eq_false zero, kFlags_end]
    rfl

theorem chunkLoopWith_full_last (count : UInt64) (cv : CV) (start : Bool) (bytes : List UInt8)
    (full : bytes.length = 64) :
    (chunkLoopWith 64 count cv start bytes).chainingValue =
      compress cv (blockWords bytes) count 64 (kFlags start true false) := by
  rw [chunkLoopWith_of_le 64 count cv start bytes (by omega), kFlags_end]
  show compress cv (blockWords bytes) count bytes.length.toUInt32 _ = _
  rw [show bytes.length.toUInt32 = 64 from (congrArg Nat.toUInt32 full).trans rfl]

theorem hashBlocksK_short (key : CV) (input : List UInt8) (blockNo : Nat) (count : UInt64)
    (cv : CV) (layer : List CV) (short : input.length < 64) :
    hashBlocksK key input blockNo count cv layer =
      finishK input.reverse input.length (64 * blockNo + input.length) count cv layer := by
  rw [hashBlocksK, dite_eq_right (by omega)]

theorem hashBlocksK_last_block (key : CV) (input : List UInt8) (blockNo : Nat) (count : UInt64)
    (cv : CV) (layer : List CV) (sixtyFour : input.length = 64) :
    hashBlocksK key input blockNo count cv layer =
      layer ++ [compress cv (blockWords input) count 64
        (kFlags (decide (blockNo = 0)) true (decide (count = 0)))] := by
  have empty : (input.drop 64).isEmpty = true := by
    rw [List.isEmpty_iff, List.drop_eq_nil_iff]; omega
  have whole : input.take 64 = input := List.take_of_length_le (by omega)
  rw [hashBlocksK, dite_eq_left (by omega)]
  simp [empty, whole]

theorem hashBlocksK_chunk_end (key : CV) (input : List UInt8) (count : UInt64) (cv : CV)
    (layer : List CV) (long : 64 < input.length) :
    hashBlocksK key input 15 count cv layer =
      hashBlocksK key (input.drop 64) 0 (count + 1) key
        (layer ++ [compress cv (blockWords (input.take 64)) count 64
          (kFlags false true false)]) := by
  have more : (input.drop 64).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff]; omega
  rw [hashBlocksK, dite_eq_left (by omega)]
  simp [more]

theorem hashBlocksK_step (key : CV) (input : List UInt8) (blockNo : Nat) (count : UInt64)
    (cv : CV) (layer : List CV) (long : 64 < input.length) (notLast : blockNo ≠ 15) :
    hashBlocksK key input blockNo count cv layer =
      hashBlocksK key (input.drop 64) (blockNo + 1) count
        (compress cv (blockWords (input.take 64)) count 64
          (kFlags (decide (blockNo = 0)) false false)) layer := by
  have more : (input.drop 64).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff]; omega
  rw [hashBlocksK, dite_eq_left (by omega)]
  simp [more, notLast]

theorem finishK_tail (tail : List UInt8) (blockNo : Nat) (count : UInt64) (cv : CV)
    (layer : List CV) (positive : 0 < tail.length) :
    finishK tail.reverse tail.length (64 * blockNo + tail.length) count cv layer =
      layer ++ [compress cv (blockWords tail) count tail.length.toUInt32
        (kFlags (decide (blockNo = 0)) true (decide (count = 0)))] := by
  have start : (64 * blockNo + tail.length - tail.length = 0) ↔ (blockNo = 0) := by omega
  rw [finishK, ite_eq_right (by omega), List.reverse_reverse]
  simp only [start]

theorem kFlags_empty : kFlags true true true = (64 ||| ((if true then 1 else 0) ||| 2)) ||| 8 :=
  kFlags_root true

/-- The empty input: one empty block, the root. -/
theorem hashBlocksK_nil (key cv : CV) (layer : List CV) :
    hashBlocksK key [] 0 0 cv layer = layer ++ [outputCVK true (chunkLoopWith 64 0 cv true [])] := by
  rw [hashBlocksK_short key [] 0 0 cv layer (by decide), chunkLoopWith_of_le 64 0 cv true [] (by decide)]
  show finishK [] 0 0 0 cv layer = _
  rw [finishK, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, kFlags_empty]
  rfl

/-! ## Chunks -/

/-- A chunk's last bytes (`0 < input.length ≤` what is left of the chunk after `blockNo` blocks):
the model adds the chaining value of `chunkLoopWith 64`'s output, as the root if the chunk is
the first. -/
theorem hashBlocksK_last (key : CV) (input : List UInt8) (blockNo : Nat) (count : UInt64)
    (cv : CV) (layer : List CV) (positive : 0 < input.length)
    (within : input.length ≤ 64 * (16 - blockNo)) :
    hashBlocksK key input blockNo count cv layer =
      layer ++ [outputCVK (decide (count = 0))
        (chunkLoopWith 64 count cv (decide (blockNo = 0)) input)] := by
  by_cases short : input.length < 64
  · rw [hashBlocksK_short key input blockNo count cv layer short,
      finishK_tail input blockNo count cv layer positive,
      chunkLoopWith_of_le 64 count cv _ input (by omega), outputCVK_last]
  · by_cases sixtyFour : input.length = 64
    · rw [hashBlocksK_last_block key input blockNo count cv layer sixtyFour,
        chunkLoopWith_of_le 64 count cv _ input (by omega), outputCVK_last,
        show input.length.toUInt32 = 64 from (congrArg Nat.toUInt32 sixtyFour).trans rfl]
    · have long : 64 < input.length := by omega
      rw [hashBlocksK_step key input blockNo count cv layer long (by omega),
        hashBlocksK_last key (input.drop 64) (blockNo + 1) count _ layer
          (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega),
        chunkLoopWith_of_gt 64 count cv _ input long, kFlags_step,
        show decide (blockNo + 1 = 0) = false from decide_eq_false (by omega)]
termination_by input.length
decreasing_by rw [List.length_drop]; omega

/-- A chunk followed by more input: after its last block the model adds the chaining value of
`chunkLoopWith 64`'s output and starts the next chunk from `key`. -/
theorem hashBlocksK_chunk (key : CV) (input : List UInt8) (blockNo : Nat) (count : UInt64)
    (cv : CV) (layer : List CV) (inChunk : blockNo ≤ 15)
    (more : 64 * (16 - blockNo) < input.length) :
    hashBlocksK key input blockNo count cv layer =
      hashBlocksK key (input.drop (64 * (16 - blockNo))) 0 (count + 1) key
        (layer ++ [(chunkLoopWith 64 count cv (decide (blockNo = 0))
          (input.take (64 * (16 - blockNo)))).chainingValue]) := by
  have long : 64 < input.length := by omega
  by_cases last : blockNo = 15
  · subst last
    rw [hashBlocksK_chunk_end key input count cv layer long, show 64 * (16 - 15) = 64 from rfl,
      chunkLoopWith_full_last count cv _ (input.take 64) (by rw [List.length_take]; omega),
      show decide (15 = 0) = false from rfl]
  · rw [hashBlocksK_step key input blockNo count cv layer long last,
      hashBlocksK_chunk key (input.drop 64) (blockNo + 1) count _ layer (by omega)
        (by rw [List.length_drop]; omega),
      chunkLoopWith_of_gt 64 count cv _ (input.take (64 * (16 - blockNo)))
        (by rw [List.length_take]; omega),
      List.take_take, List.drop_take, List.drop_drop, kFlags_step,
      show min 64 (64 * (16 - blockNo)) = 64 by omega,
      show 64 * (16 - blockNo) - 64 = 64 * (16 - (blockNo + 1)) by omega,
      show 64 + 64 * (16 - (blockNo + 1)) = 64 * (16 - blockNo) by omega,
      show decide (blockNo + 1 = 0) = false from decide_eq_false (by omega)]
termination_by input.length
decreasing_by rw [List.length_drop]; omega

theorem chunkOutputsWith_of_le (key : CV) (flags : UInt32) (counter : Nat) (input : List UInt8)
    (small : input.length ≤ 1024) :
    chunkOutputsWith key flags counter input = [chunkOutputWith key flags counter.toUInt64 input] := by
  rw [chunkOutputsWith, dite_eq_left small]

theorem chunkOutputsWith_of_gt (key : CV) (flags : UInt32) (counter : Nat) (input : List UInt8)
    (large : 1024 < input.length) :
    chunkOutputsWith key flags counter input =
      chunkOutputWith key flags counter.toUInt64 (input.take 1024) ::
        chunkOutputsWith key flags (counter + 1) (input.drop 1024) := by
  rw [chunkOutputsWith, dite_eq_right (by omega)]

theorem chunkOutputsWith_length_of_gt (key : CV) (flags : UInt32) (counter : Nat)
    (input : List UInt8) (large : 1024 < input.length) :
    2 ≤ (chunkOutputsWith key flags counter input).length := by
  rw [chunkOutputsWith_of_gt key flags counter input large, List.length_cons]
  by_cases small : (input.drop 1024).length ≤ 1024
  · rw [chunkOutputsWith_of_le key flags (counter + 1) _ small]
    simp
  · rw [chunkOutputsWith_of_gt key flags (counter + 1) _ (by omega)]
    simp

/-- From a chunk's start, the model adds the chaining values of the input's chunks, numbered
from `c`, provided the last one's counter is not 0 (so none is the root). -/
theorem hashBlocksK_chunks (key : CV) (input : List UInt8) (c : Nat) (layer : List CV)
    (positive : 0 < input.length) (nonzero : 0 < c + (input.length - 1) / 1024)
    (bounded : c + (input.length - 1) / 1024 < 2 ^ 64) :
    hashBlocksK key input 0 c.toUInt64 key layer =
      layer ++ (chunkOutputsWith key 64 c input).map Output.chainingValue := by
  by_cases small : input.length ≤ 1024
  · rw [hashBlocksK_last key input 0 c.toUInt64 key layer positive (by omega),
      outputCVK_of_ne (Aiur.Library.Blake3.toUInt64_ne_zero (by omega) (by omega)),
      chunkOutputsWith_of_le key 64 c input small]
    rfl
  · rw [hashBlocksK_chunk key input 0 c.toUInt64 key layer (by omega) (by omega),
      show 64 * (16 - 0) = 1024 from rfl, Aiur.Library.Blake3.toUInt64_succ,
      hashBlocksK_chunks key (input.drop 1024) (c + 1) _ (by rw [List.length_drop]; omega)
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega),
      chunkOutputsWith_of_gt key 64 c input (by omega), List.map_cons, List.append_assoc,
      List.singleton_append]
    rfl
termination_by input.length
decreasing_by rw [List.length_drop]; omega

/-! ## The tree -/

/-- One level of the tree on chaining values: adjacent values paired, an odd last one carried
up. -/
def pairCVs (key : CV) : List CV → List CV
  | [] => []
  | [x] => [x]
  | l :: r :: rest => parentCV key false l r :: pairCVs key rest

theorem pairCVs_append (key : CV) : ∀ (Z V : List CV), Z.length % 2 = 0 →
    pairCVs key (Z ++ V) = pairCVs key Z ++ pairCVs key V
  | [], V, _ => by simp [pairCVs]
  | [_], _, hz => by simp at hz
  | a :: b :: Z, V, hz => by
    have ih := pairCVs_append key Z V (by simp at hz; omega)
    simp only [List.cons_append, pairCVs, ih]

theorem pairCVs_single (key x : CV) : pairCVs key [x] = [x] := rfl

theorem pairCVs_pair (key l r : CV) : pairCVs key [l, r] = [parentCV key false l r] := rfl

/-- **Without `ROOT`, a pass of `b3_dk_next_layer` is `pairCVs`** of the values in order. -/
theorem nlM_false_spec (key : CV) : ∀ (st : List CV) (d : CV),
    (resM (nlM key false st d)).reverse = pairCVs key (st.reverse ++ [d])
  | [], d => by simp [nlM, resM, pairCVs]
  | other :: rest, d => by
    have ih := nlM_false_spec key rest other
    have sh := (nlM_shape key rest other false).1
    rcases hr : nlM key false rest other with ⟨_ | last, nl⟩
    · rw [hr] at ih sh
      have hodd : rest.length % 2 = 1 := sh.mp rfl
      rw [nlM_none_eq hr]
      have ih' : nl.reverse = pairCVs key (rest.reverse ++ [other]) := by simpa [resM] using ih
      show (d :: nl).reverse = _
      simp only [List.reverse_cons]
      rw [ih', pairCVs_append key (rest.reverse ++ [other]) [d] (by simp; omega),
        pairCVs_single]
    · rw [hr] at ih sh
      have heven : rest.length % 2 = 0 := by simp at sh; omega
      rw [nlM_some_eq hr, Bool.false_and]
      show (parentCV key false last d :: nl).reverse = _
      have h2 : pairCVs key (rest.reverse ++ [other]) = pairCVs key rest.reverse ++ [other] := by
        rw [pairCVs_append key _ _ (by simp; omega), pairCVs_single]
      have ih' : nl.reverse ++ [last] = pairCVs key rest.reverse ++ [other] := by
        rw [← h2, ← ih]
        simp [resM]
      obtain ⟨e1, e2⟩ := List.append_inj' ih' rfl
      obtain rfl : last = other := by simpa using e2
      simp only [List.reverse_cons]
      rw [e1, List.append_assoc, List.singleton_append,
        pairCVs_append key _ [last, d] (by simp; omega), pairCVs_pair]

/-- **`ROOT` is never used on three values or more**: the top pair then has values below it. -/
theorem nlM_root (key other : CV) (rest : List CV) (d : CV) (hne : rest ≠ []) :
    nlM key true (other :: rest) d = nlM key false (other :: rest) d := by
  have sh := (nlM_shape key rest other false).2
  rcases hr : nlM key false rest other with ⟨_ | last, nl⟩
  · rw [nlM_none_eq hr, nlM_none_eq hr]
  · have hnl : nl ≠ [] := by
      rw [hr] at sh
      intro e
      subst e
      have := List.length_pos_iff.mpr hne
      simp at sh
      omega
    have he : nl.isEmpty = false := List.isEmpty_eq_false_iff.mpr hnl
    simp only [nlM_some_eq hr, he, Bool.and_false]

theorem parentOutputWith_chainingValue (key l r : CV) :
    (parentOutputWith key 64 l r).chainingValue = parentCV key false l r := by
  show compress key (l ++ r) 0 64 ((64 : UInt32) ||| 4) = compress key (l ++ r) 0 64 (parentFlags false)
  rw [show ((64 : UInt32) ||| 4) = parentFlags false by decide]

theorem pairOutputsWith_map (key : CV) : ∀ outs : List Output,
    (pairOutputsWith key 64 outs).map Output.chainingValue =
      pairCVs key (outs.map Output.chainingValue)
  | [] => rfl
  | [_] => rfl
  | l :: r :: rest => by
    simp only [pairOutputsWith, List.map_cons, pairCVs, parentOutputWith_chainingValue,
      pairOutputsWith_map key rest]

theorem pairOutputsWith_length' (key : CV) (flags : UInt32) : ∀ outs : List Output,
    (pairOutputsWith key flags outs).length = (outs.length + 1) / 2
  | [] => by simp [pairOutputsWith]
  | [_] => by simp [pairOutputsWith]
  | _ :: _ :: rest => by
    simp only [pairOutputsWith, List.length_cons, pairOutputsWith_length' key flags rest]
    omega

theorem mergeLevelsWith_single (key : CV) (flags : UInt32) (o : Output) :
    mergeLevelsWith key flags [o] = o := by
  rw [mergeLevelsWith]

theorem mergeLevelsWith_cons_cons (key : CV) (flags : UInt32) (l r : Output) (rest : List Output) :
    mergeLevelsWith key flags (l :: r :: rest) =
      mergeLevelsWith key flags (pairOutputsWith key flags (l :: r :: rest)) := by
  conv => lhs; rw [mergeLevelsWith]

/-- The root chaining value of an output: counter 0 and `ROOT`. -/
def rootCV (o : Output) : CV := compress o.cv o.block 0 o.blockLen (o.flags ||| 8)

theorem clM_pair (key a b : CV) : clM key [b, a] = parentCV key true a b := by
  rw [clM_step key b [a] (by simp)]
  show clM key [parentCV key (true && ([] : List CV).isEmpty) a b] = _
  rw [clM_single]
  rfl

theorem clM_mergeLevelsWith_le (key : CV) (N : Nat) : ∀ outs : List Output,
    outs.length ≤ N → 2 ≤ outs.length →
    clM key (outs.map Output.chainingValue).reverse = rootCV (mergeLevelsWith key 64 outs) := by
  induction N with
  | zero => intro outs h1 h2; omega
  | succ N ih =>
    intro outs h1 h2
    match outs, h1, h2 with
    | [a, b], _, _ =>
      rw [mergeLevelsWith_cons_cons, show pairOutputsWith key 64 [a, b] =
        [parentOutputWith key 64 a.chainingValue b.chainingValue] from rfl,
        mergeLevelsWith_single]
      show clM key [b.chainingValue, a.chainingValue] = _
      rw [clM_pair]
      show compress key (a.chainingValue ++ b.chainingValue) 0 64 (parentFlags true) =
        compress key (a.chainingValue ++ b.chainingValue) 0 64 (((64 : UInt32) ||| 4) ||| 8)
      rw [show parentFlags true = ((64 : UInt32) ||| 4) ||| 8 by decide]
    | a :: b :: c :: rest, h1, _ =>
      have hpl := pairOutputsWith_length' key 64 (a :: b :: c :: rest)
      simp only [List.length_cons] at hpl h1
      obtain ⟨d, R, hR⟩ : ∃ d R, ((a :: b :: c :: rest).map Output.chainingValue).reverse =
          d :: R := by
        rcases h : ((a :: b :: c :: rest).map Output.chainingValue).reverse with _ | ⟨d, R⟩
        · simp at h
        · exact ⟨d, R, rfl⟩
      have hRlen : R.length = rest.length + 2 := by
        have := congrArg List.length hR
        simp at this
        omega
      obtain ⟨o, R', rfl⟩ : ∃ o R', R = o :: R' := by
        rcases R with _ | ⟨o, R'⟩
        · simp at hRlen
        · exact ⟨o, R', rfl⟩
      have hR'ne : R' ≠ [] := by
        intro e
        subst e
        simp at hRlen
      have hL : (a :: b :: c :: rest).map Output.chainingValue = (o :: R').reverse ++ [d] := by
        rw [← List.reverse_reverse ((a :: b :: c :: rest).map Output.chainingValue), hR]
        simp
      rw [hR, clM_step key d (o :: R') (by simp), nlM_root key o R' d hR'ne,
        ← List.reverse_reverse (resM (nlM key false (o :: R') d)), nlM_false_spec key, ← hL,
        ← pairOutputsWith_map key, mergeLevelsWith_cons_cons]
      exact ih _ (by omega) (by omega)

/-- **The keyed tree reduction is the root of the level-by-level merge**: on the chaining
values of two outputs or more, `clM` computes the root chaining value of
`mergeLevelsWith key 64`. -/
theorem clM_mergeLevelsWith (key : CV) (outs : List Output) (two : 2 ≤ outs.length) :
    clM key (outs.map Output.chainingValue).reverse = rootCV (mergeLevelsWith key 64 outs) :=
  clM_mergeLevelsWith_le key outs.length outs (Nat.le_refl _) two

/-! ## The hash -/

/-- **The model of `StarkHash::b3_dk_hash` computes keyed BLAKE3**: on fewer than `2^64` bytes it
is `digestCVWith key 64`, the root chaining value of BLAKE3 from the initial chaining value
`key` with the domain flag `DERIVE_KEY_MATERIAL`. -/
theorem hashModelK_spec (key : CV) (input : List UInt8)
    (native : _root_.Blake3.Pure.NativeInput input) :
    hashModelK key input = digestCVWith key 64 input := by
  have bounded : input.length < 2 ^ 64 := native
  by_cases small : input.length ≤ 1024
  · have single : hashBlocksK key input 0 0 key [] =
        [outputCVK true (chunkLoopWith 64 0 key true input)] := by
      by_cases empty : input = []
      · subst empty
        exact hashBlocksK_nil key key []
      · rw [hashBlocksK_last key input 0 0 key [] (List.length_pos_iff.mpr empty) (by omega)]
        rfl
    show clM key (hashBlocksK key input 0 0 key []).reverse = _
    rw [single, List.reverse_singleton, clM_single, digestCVWith, subtreeWith_of_le key 64 0 input small]
    rfl
  · have chunks := hashBlocksK_chunks key input 0 [] (by omega) (by omega) (by omega)
    show clM key (hashBlocksK key input 0 (0 : Nat).toUInt64 key []).reverse = _
    rw [chunks, List.nil_append,
      clM_mergeLevelsWith key _ (chunkOutputsWith_length_of_gt key 64 0 input (by omega)),
      digestCVWith_eq_mergeLevelsWith]
    rfl

/-- The bytes of the model are `digestWith key 64`. -/
theorem hashModelK_bytes (key : CV) (input : List UInt8)
    (native : _root_.Blake3.Pure.NativeInput input) :
    _root_.Blake3.Pure.cvBytes (hashModelK key input) = digestWith key 64 input := by
  rw [hashModelK_spec key input native, digestWith_eq_cvBytes_digestCVWith]

end MultiStarkSource.Keyed
