import IxCCAiur.Compression.Refine.Core

/-! # Reading a byte stream back off the heap (`Refine.Aggr.Decode`)

`streamBytes h v` follows the deployed byte stream `v` (`Bytes::Stream`, nodes of the enum
`byteStreamEnum`) through the heap `h` and returns its bytes, or `none` when `v` is not a
well-formed stream within `h.length + 1` nodes. It is the decoder of the representation
`Leaf.Stream`: a stream holding `l` decodes to `l` (`streamBytes_of_stream`). The bound on the
nodes is no restriction: the cons cells of a represented stream are pairwise distinct heap
cells (a repeated cell would represent two lists of different lengths at one pointer, and a
pointer represents at most one list, `stream_unique`), so a stream has at most `h.length`
bytes (`stream_length_le`). -/

set_option autoImplicit false

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open IxVM.Refinement (byteStreamEnum)
open MultiStarkSource.Aggregate.Leaf (Stream)

/-- A byte as a field element below `256`. -/
def decodeByte : SourceValue F → Option UInt8
  | .field x => if x.val < 256 then some (UInt8.ofNat x.val) else none
  | _ => none

/-- The bytes of the stream `v` in `h`, following at most `n` nodes. -/
def streamFuel (h : Heap F) : Nat → SourceValue F → Option (List UInt8)
  | 0, _ => none
  | n + 1, .ptr (.enum e) a =>
    if e = byteStreamEnum then
      match h[a]? with
      | some (.construct e' "Nil" []) => if e' = byteStreamEnum then some [] else none
      | some (.construct e' "Cons" [b, t]) =>
        if e' = byteStreamEnum then
          match decodeByte b, streamFuel h n t with
          | some x, some r => some (x :: r)
          | _, _ => none
        else none
      | _ => none
    else none
  | _ + 1, _ => none

/-- **The bytes of the deployed stream `v` in the heap `h`.** -/
def streamBytes (h : Heap F) (v : SourceValue F) : Option (List UInt8) :=
  streamFuel h (h.length + 1) v

theorem decodeByte_byteV (b : UInt8) : decodeByte (.field (b.toNat : F)) = some b := by
  have hb := b.toNat_lt
  have hv : ((b.toNat : F)).val = b.toNat := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    exact lt_of_lt_of_le hb (by decide)
  simp only [decodeByte, hv, hb, ↓reduceIte]
  exact congrArg some (UInt8.toNat_inj.mp (by simp))

theorem byte_inj {a b : UInt8} (h : (Value.field (a.toNat : F) : SourceValue F) =
    .field (b.toNat : F)) : a = b := by
  have := congrArg decodeByte h
  rw [decodeByte_byteV, decodeByte_byteV] at this
  exact Option.some.inj this

/-- A pointer holds at most one stream. -/
theorem stream_unique {h : Heap F} {l : List UInt8} {v : SourceValue F} (hs : Stream h l v) :
    ∀ {l' : List UInt8}, Stream h l' v → l = l' := by
  induction hs with
  | nil cell =>
    intro l' hs'
    cases hs' with
    | nil => rfl
    | cons cell' => rw [cell] at cell'; simp at cell'
  | cons cell headRep _ ih =>
    intro l' hs'
    cases hs' with
    | nil cell' => rw [cell] at cell'; simp at cell'
    | cons cell' headRep' tailRep' =>
      rw [cell] at cell'
      simp only [Option.some.injEq, Value.construct.injEq, List.cons.injEq, and_true,
        true_and] at cell'
      obtain ⟨rfl, rfl⟩ := cell'
      have hx := byte_inj (headRep.symm.trans headRep')
      rw [hx, ih tailRep']

/-- The cells of a stream: one address per byte, each a heap cell, the stream from the `i`-th
cell holding the bytes after the first `i`. -/
theorem stream_cells {h : Heap F} {l : List UInt8} {v : SourceValue F} (hs : Stream h l v) :
    ∃ as : List Nat, as.length = l.length ∧ (∀ a ∈ as, a < h.length) ∧
      ∀ (i : Nat) (hi : i < as.length), Stream h (l.drop i) (.ptr (.enum byteStreamEnum) as[i]) := by
  induction hs with
  | nil cell => exact ⟨[], rfl, by simp, fun i hi => absurd hi (by simp)⟩
  | @cons x xs addr _ _ cell headRep tailRep ih =>
    obtain ⟨as, hlen, hlt, hrep⟩ := ih
    refine ⟨addr :: as, by simp [hlen], ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact (List.getElem?_eq_some_iff.1 cell).1
      · exact hlt a ha
    · intro i hi
      cases i with
      | zero => exact .cons cell headRep tailRep
      | succ i => simpa using hrep i (by simpa using hi)

/-- **A stream has at most as many bytes as the heap has cells.** -/
theorem stream_length_le {h : Heap F} {l : List UInt8} {v : SourceValue F} (hs : Stream h l v) :
    l.length ≤ h.length := by
  obtain ⟨as, hlen, hlt, hrep⟩ := stream_cells hs
  have hnd : as.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [List.get_eq_getElem] at hij
    have hi' := hrep i hi
    have hj' := hrep j hj
    rw [hij] at hi'
    have := congrArg List.length (stream_unique hi' hj')
    simp only [List.length_drop] at this
    have : i = j := by omega
    exact Fin.ext this
  rw [← hlen]
  have hsub : as.Subperm (List.range h.length) :=
    hnd.subperm fun a ha => List.mem_range.2 (hlt a ha)
  simpa using hsub.length_le

theorem streamFuel_of_stream {h : Heap F} {l : List UInt8} {v : SourceValue F}
    (hs : Stream h l v) : ∀ n, l.length < n → streamFuel h n v = some l := by
  induction hs with
  | nil cell =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp [streamFuel, cell]
  | cons cell headRep _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [headRep] at cell
    simp only [List.length_cons] at hn
    simp [streamFuel, cell, decodeByte_byteV, ih n (by omega)]

/-- **A stream holding `l` decodes to `l`.** -/
theorem streamBytes_of_stream {h : Heap F} {l : List UInt8} {v : SourceValue F}
    (hs : Stream h l v) : streamBytes h v = some l :=
  streamFuel_of_stream hs _ (Nat.lt_succ_of_le (stream_length_le hs))

/-- A stream decodes alike in every extension of the heap. -/
theorem streamBytes_mono {h h' : Heap F} {l : List UInt8} {v : SourceValue F}
    (ext : Heap.Extends h h') (hs : Stream h l v) : streamBytes h' v = some l :=
  streamBytes_of_stream (Aiur.Library.Bytes.repByteStream_heapMono₂ _ ext hs)

end Refine.Aggr
