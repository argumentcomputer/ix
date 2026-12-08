import IxCCAiur.Compression.Refine.ProofDes.Leaves

/-! # The list readers of `ProofDeserialize` (`Refine.ProofDes.Lists`)

Each `read_x_vec(i)` reads a count with `read_count_at` and runs the counted loop
`read_x_vec_n`; each loop is an instance of `Loop.loop_shape` with the element reader's shape.
The result: a mirror list of fewer than `2^56` elements, each well formed, represented in the
heap, and the cursor after its bytes (`sz…`).

* `ElemShape`: the shape of an element reader `read_x(i)`;
* `std_nil`, `std_cons`: the two paths of a loop whose element is the value the element reader
  returns (`std_cons_digest`: stored behind a pointer; `std_cons_active`: a byte converted to a
  field element);
* `vec_of_loop`: a count followed by a loop. -/

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Refine.ProofDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire
open MultiStark (F)
open Aiur.Library.List (RepList)

/-! ## Mirror lists from element lists -/

def mkNats : List Nat → NatList
  | [] => .nil
  | x :: xs => .cons x (mkNats xs)
def mkWords : List U64Bytes → U64List
  | [] => .nil
  | x :: xs => .cons x (mkWords xs)
def mkWordss : List U64List → U64ListList
  | [] => .nil
  | x :: xs => .cons x (mkWordss xs)
def mkWords3 : List U64ListList → U64List3
  | [] => .nil
  | x :: xs => .cons x (mkWords3 xs)
def mkExts : List ExtGl → ExtGlList
  | [] => .nil
  | x :: xs => .cons x (mkExts xs)
def mkExtss : List ExtGlList → ExtGlListList
  | [] => .nil
  | x :: xs => .cons x (mkExtss xs)
def mkRound : List ExtGlListList → OpenedRound
  | [] => .nil
  | x :: xs => .cons x (mkRound xs)
def mkDigests : List DigestBytes → DigestBytesList
  | [] => .nil
  | x :: xs => .cons x (mkDigests xs)
def mkCaps : List DigestBytesList → MerkleCapList
  | [] => .nil
  | x :: xs => .cons x (mkCaps xs)
def mkOpenings : List BatchMultiOpening → BatchMultiOpeningList
  | [] => .nil
  | x :: xs => .cons x (mkOpenings xs)
def mkSteps : List CommitPhaseMultiStep → CommitPhaseMultiStepList
  | [] => .nil
  | x :: xs => .cons x (mkSteps xs)
def mkHeaders : List ShardHeader → ShardHeaderList
  | [] => .nil
  | x :: xs => .cons x (mkHeaders xs)
def mkMessages : List BatchMessage → BatchMessageList
  | [] => .nil
  | x :: xs => .cons x (mkMessages xs)
def mkProofs : List ShardProof → ShardProofList
  | [] => .nil
  | x :: xs => .cons x (mkProofs xs)

@[simp] theorem toL_mkNats : ∀ l, (mkNats l).toL = l
  | [] => rfl
  | x :: xs => by simp [mkNats, NatList.toL, toL_mkNats xs]
@[simp] theorem toL_mkWords : ∀ l, (mkWords l).toL = l
  | [] => rfl
  | x :: xs => by simp [mkWords, U64List.toL, toL_mkWords xs]
@[simp] theorem toL_mkWordss : ∀ l, (mkWordss l).toL = l
  | [] => rfl
  | x :: xs => by simp [mkWordss, U64ListList.toL, toL_mkWordss xs]
@[simp] theorem toL_mkWords3 : ∀ l, u64sssL (mkWords3 l) = l
  | [] => rfl
  | x :: xs => by simp [mkWords3, u64sssL, toL_mkWords3 xs]
@[simp] theorem toL_mkExts : ∀ l, extsL (mkExts l) = l
  | [] => rfl
  | x :: xs => by simp [mkExts, extsL, toL_mkExts xs]
@[simp] theorem toL_mkExtss : ∀ l, extssL (mkExtss l) = l
  | [] => rfl
  | x :: xs => by simp [mkExtss, extssL, toL_mkExtss xs]
@[simp] theorem toL_mkRound : ∀ l, roundL (mkRound l) = l
  | [] => rfl
  | x :: xs => by simp [mkRound, roundL, toL_mkRound xs]
@[simp] theorem toL_mkDigests : ∀ l, digestsL (mkDigests l) = l
  | [] => rfl
  | x :: xs => by simp [mkDigests, digestsL, toL_mkDigests xs]
@[simp] theorem toL_mkCaps : ∀ l, capsL (mkCaps l) = l
  | [] => rfl
  | x :: xs => by simp [mkCaps, capsL, toL_mkCaps xs]
@[simp] theorem toL_mkOpenings : ∀ l, openingsL (mkOpenings l) = l
  | [] => rfl
  | x :: xs => by simp [mkOpenings, openingsL, toL_mkOpenings xs]
@[simp] theorem toL_mkSteps : ∀ l, stepsL (mkSteps l) = l
  | [] => rfl
  | x :: xs => by simp [mkSteps, stepsL, toL_mkSteps xs]
@[simp] theorem toL_mkHeaders : ∀ l, headersL (mkHeaders l) = l
  | [] => rfl
  | x :: xs => by simp [mkHeaders, headersL, toL_mkHeaders xs]
@[simp] theorem toL_mkMessages : ∀ l, messagesL (mkMessages l) = l
  | [] => rfl
  | x :: xs => by simp [mkMessages, messagesL, toL_mkMessages xs]
@[simp] theorem toL_mkProofs : ∀ l, proofsL (mkProofs l) = l
  | [] => rfl
  | x :: xs => by simp [mkProofs, proofsL, toL_mkProofs xs]

/-! ## Loops -/

/-- **The shape of an element reader** `E(i)`: an element `x` satisfying `P`, represented by `R`
in an extension of the heap, and the cursor after its `sz x` bytes. -/
def ElemShape {α : Type} (E : String) (R : Heap F → α → SourceValue F → Prop) (P : α → Prop)
    (sz : α → Nat) : Prop :=
  ∀ {i : F} {h h' : Heap F} {r : SourceValue F}, EvalFn W E [.field i] h r h' →
    Heap.Extends h h' ∧ ∃ (x : α) (v : SourceValue F), P x ∧ R h' x v ∧
      r = .tuple [v, .field (i + (sz x : F))]

theorem field_ne {n : F} (hn : (.field n : SourceValue F) ≠ .field 0) : n ≠ 0 :=
  fun h0 => hn (by rw [h0])

/-- The empty path of a loop. -/
theorem std_nil {enm : String} {i n : F} {h h' m : Heap F} {r : SourceValue F}
    (hn : (.field n : SourceValue F) = .field 0)
    (hr : r = .tuple [.ptr (.enum enm) h.length, .field i])
    (hm : m = h ++ [.construct enm "Nil" []]) (hh : h' = m) :
    n = 0 ∧ r = .tuple [.ptr (.enum enm) h.length, .field i] ∧
      h' = h ++ [.construct enm "Nil" []] :=
  ⟨Value.field.inj hn, hr, hh.trans hm⟩

theorem tup_eq {v : SourceValue F} {a b : F} (h : a = b) :
    (Value.tuple [v, .field a] : SourceValue F) = .tuple [v, .field b] := by
  rw [h]

theorem calls_lt {a b : Call F} {cs cs1 cs2 : List (Call F)} (hc : cs = a :: (cs1 ++ b :: cs2)) :
    cs2.length < cs.length := by
  subst hc
  simp only [List.length_cons, List.length_append]
  omega

/-- The step of a loop whose element is the value the element reader returns. -/
theorem std_cons {α : Type} {E fname enm : String} {R : Heap F → α → SourceValue F → Prop}
    {P : α → Prop} {sz : α → Nat} (hR : HeapMono₂ R) (el : ElemShape E R P sz)
    {i n : F} {h h' m m2 m3 : Heap F} {r xx xj vs rest j2 : SourceValue F}
    {cs cs1 cs2 : List (Call F)}
    (hn : (.field n : SourceValue F) ≠ .field 0)
    (e1 : ObsFn W E [.field i] h (.tuple [xx, xj]) m cs1)
    (sub : evalBinOp .sub (.field n) (.field 1) = .ok vs)
    (e2 : ObsFn W fname [xj, vs] m (.tuple [rest, j2]) m2 cs2)
    (hr : r = .tuple [.ptr (.enum enm) m2.length, j2])
    (hm : m3 = m2 ++ [.construct enm "Cons" [xx, rest]]) (hh : h' = m3)
    (hc : cs = ⟨E, [.field i], h⟩ :: (cs1 ++ ⟨fname, [xj, vs], m⟩ :: cs2)) :
    n ≠ 0 ∧ ∃ (x : α) (m : Heap F) (res rest j2 : SourceValue F) (m2 : Heap F)
        (cs2 : List (Call F)) (m3 : Heap F) (v : SourceValue F),
      Heap.Extends h m ∧ P x ∧
      ObsFn W fname [.field (i + (sz x : F)), .field (n - 1)] m res m2 cs2 ∧
      cs2.length < cs.length ∧ res = .tuple [rest, j2] ∧ Heap.Extends m2 m3 ∧ R m3 x v ∧
      r = .tuple [.ptr (.enum enm) m3.length, j2] ∧
      h' = m3 ++ [.construct enm "Cons" [v, rest]] := by
  obtain ⟨ext, x, v, hx, hv, hres⟩ := el e1.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
  obtain ⟨rfl, rfl⟩ := hres
  obtain rfl := sub_ok sub
  subst hr hh hm
  exact ⟨field_ne hn, x, m, _, rest, j2, m2, cs2, m2, _, ext, hx, e2, calls_lt hc, rfl,
    Heap.Extends.refl _, hR e2.heap_extends hv, rfl, rfl⟩

/-- The step of `read_digest_vec_at_n`: the digest is stored behind a pointer after the
recursive call. -/
theorem std_cons_digest {fname : String}
    {i n : F} {h h' m m2 m3 m4 : Heap F} {r xx xj vs rest j2 : SourceValue F}
    {cs cs1 cs2 : List (Call F)}
    (hn : (.field n : SourceValue F) ≠ .field 0)
    (e1 : ObsFn W "ProofDeserialize::read_digest_at" [.field i] h (.tuple [xx, xj]) m cs1)
    (sub : evalBinOp .sub (.field n) (.field 1) = .ok vs)
    (e2 : ObsFn W fname [xj, vs] m (.tuple [rest, j2]) m2 cs2)
    (hr : r = .tuple [.ptr (.enum Enum.digest) m3.length, j2])
    (hm : m4 = m3 ++ [.construct Enum.digest "Cons" [.ptr xx.type m2.length, rest]])
    (hm3 : m3 = m2 ++ [xx]) (hh : h' = m4)
    (hc : cs = ⟨"ProofDeserialize::read_digest_at", [.field i], h⟩ ::
      (cs1 ++ ⟨fname, [xj, vs], m⟩ :: cs2)) :
    n ≠ 0 ∧ ∃ (x : DigestBytes) (m : Heap F) (res rest j2 : SourceValue F) (m2 : Heap F)
        (cs2 : List (Call F)) (m3 : Heap F) (v : SourceValue F),
      Heap.Extends h m ∧ DigestOk x ∧
      ObsFn W fname [.field (i + ((32 : Nat) : F)), .field (n - 1)] m res m2 cs2 ∧
      cs2.length < cs.length ∧ res = .tuple [rest, j2] ∧ Heap.Extends m2 m3 ∧
      RepDigestP m3 x v ∧
      r = .tuple [.ptr (.enum Enum.digest) m3.length, j2] ∧
      h' = m3 ++ [.construct Enum.digest "Cons" [v, rest]] := by
  obtain ⟨rfl, d, hd, hres⟩ := read_digest_at_shape e1.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
  obtain ⟨rfl, rfl⟩ := hres
  obtain rfl := sub_ok sub
  subst hr hh hm hm3
  refine ⟨field_ne hn, d, _, _, rest, j2, m2, cs2, m2 ++ [digestV d], _, Heap.Extends.refl _, hd,
    by simpa using e2, calls_lt hc, rfl, Heap.Extends.snoc _ _, ⟨hd, m2.length, rfl, by simp⟩,
    rfl, rfl⟩

/-- The step of `read_active_n`: the byte is converted to a field element after the recursive
call. -/
theorem std_cons_active {fname : String}
    {i n : F} {h h' m m2 m3 m4 : Heap F} {r xx xj vs rest j2 vt : SourceValue F}
    {cs cs1 cs2 cs3 : List (Call F)}
    (hn : (.field n : SourceValue F) ≠ .field 0)
    (e1 : ObsFn W "ProofDeserialize::read_u8_at" [.field i] h (.tuple [xx, xj]) m cs1)
    (sub : evalBinOp .sub (.field n) (.field 1) = .ok vs)
    (e2 : ObsFn W fname [xj, vs] m (.tuple [rest, j2]) m2 cs2)
    (hr : r = .tuple [.ptr (.enum Enum.field) m3.length, j2])
    (hm : m4 = m3 ++ [.construct Enum.field "Cons" [vt, rest]])
    (etf : ObsFn W "UInt8::to_field" [xx] m2 vt m3 cs3) (hh : h' = m4)
    (hc : cs = ⟨"ProofDeserialize::read_u8_at", [.field i], h⟩ ::
      (cs1 ++ ⟨fname, [xj, vs], m⟩ :: (cs2 ++ ⟨"UInt8::to_field", [xx], m2⟩ :: cs3))) :
    n ≠ 0 ∧ ∃ (x : Nat) (m : Heap F) (res rest j2 : SourceValue F) (m2 : Heap F)
        (cs2 : List (Call F)) (m3 : Heap F) (v : SourceValue F),
      Heap.Extends h m ∧ x < 256 ∧
      ObsFn W fname [.field (i + ((1 : Nat) : F)), .field (n - 1)] m res m2 cs2 ∧
      cs2.length < cs.length ∧ res = .tuple [rest, j2] ∧ Heap.Extends m2 m3 ∧
      RepByte m3 x v ∧
      r = .tuple [.ptr (.enum Enum.field) m3.length, j2] ∧
      h' = m3 ++ [.construct Enum.field "Cons" [v, rest]] := by
  obtain ⟨rfl, b, hb, hres⟩ := read_u8_at_shape e1.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
  obtain ⟨rfl, rfl⟩ := hres
  obtain rfl := sub_ok sub
  obtain ⟨rfl, rfl⟩ := toField etf
  subst hr hh hm
  have hlt : cs2.length < cs.length := by
    subst hc
    simp only [List.length_cons, List.length_append]
    omega
  exact ⟨field_ne hn, b, _, _, rest, j2, _, cs2, _, _, Heap.Extends.refl _, hb,
    by simpa using e2, hlt, rfl, Heap.Extends.refl _, ⟨rfl, hb⟩, rfl, rfl⟩

/-- **A count followed by a counted loop**: fewer than `2^56` elements, each satisfying `P`,
represented in the final heap, and the cursor after the count and the elements. -/
theorem vec_of_loop {α : Type} {fname enm : String} {R : Heap F → α → SourceValue F → Prop}
    {P : α → Prop} {sz : α → Nat} (hR : HeapMono₂ R) (step : LoopStep fname enm R P sz)
    {i : F} {h h' m : Heap F} {r xn xj : SourceValue F} {cs1 cs2 : List (Call F)}
    (ec : ObsFn W "ProofDeserialize::read_count_at" [.field i] h (.tuple [xn, xj]) m cs1)
    (el : ObsFn W fname [xj, xn] m r h' cs2) :
    Heap.Extends h h' ∧ ∃ (xs : List α) (ptr : SourceValue F), xs.length < countBound ∧
      (∀ x ∈ xs, P x) ∧ r = .tuple [ptr, .field (i + ((8 + sumSz sz xs : Nat) : F))] ∧
      RepList enm R h' xs ptr := by
  obtain ⟨rfl, c, hc, hres⟩ := read_count_at_shape ec.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
  obtain ⟨rfl, rfl⟩ := hres
  obtain ⟨ext, xs, ptr, hlen, hxs, hr, hrep⟩ := loop_shape hR step _ (le_refl _) el
  have hcv : ((c : F)).val = c := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    exact lt_trans hc (by decide)
  refine ⟨ext, xs, ptr, by omega, hxs, ?_, hrep⟩
  rw [hr]
  exact tup_eq (by push_cast; ring)

/-! ## Element readers -/

theorem u8_elem :
    ElemShape "ProofDeserialize::read_u8_at" RepByte (fun b => b < 256) (fun _ => 1) := by
  intro i h h' r ev
  obtain ⟨rfl, b, hb, rfl⟩ := read_u8_at_shape ev
  exact ⟨Heap.Extends.refl _, b, _, hb, ⟨rfl, hb⟩, by simp⟩

theorem u64_elem :
    ElemShape "ProofDeserialize::read_u64_at" RepU64 U64Ok (fun _ => 8) := by
  intro i h h' r ev
  obtain ⟨rfl, x, hx, rfl⟩ := read_u64_at_shape ev
  exact ⟨Heap.Extends.refl _, x, _, hx, ⟨rfl, hx⟩, by simp⟩

theorem ext_elem :
    ElemShape "ProofDeserialize::read_ext_at" RepExt ExtOk (fun _ => 24) := by
  intro i h h' r ev
  obtain ⟨rfl, e, he, rfl⟩ := read_ext_at_shape ev
  exact ⟨Heap.Extends.refl _, e, _, he, ⟨rfl, he⟩, by simp⟩

/-! ## Byte lists and active flags -/

theorem u8_step : LoopStep "ProofDeserialize::read_u8_vec_n" Enum.field RepByte
    (fun b => b < 256) (fun _ => 1) := by
  intro i n h h' r cs ev
  rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_u8_vec_n».obs ev with
    ⟨_, hn, hr, hm, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hn, e1, sub, e2, hr, hm, hh, hc⟩
  · exact .inl (std_nil hn hr hm hh)
  · exact .inr (std_cons repByte_mono u8_elem hn e1 sub e2 hr hm hh hc)

theorem active_step : LoopStep "ProofDeserialize::read_active_n" Enum.field RepByte
    (fun b => b < 256) (fun _ => 1) := by
  intro i n h h' r cs ev
  rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_active_n».obs ev with
    ⟨_, hn, hr, hm, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hn, e1, sub, e2, hr, hm, etf, hh, hc⟩
  · exact .inl (std_nil hn hr hm hh)
  · exact .inr (std_cons_active hn e1 sub e2 hr hm etf hh hc)

/-- **`read_u8_vec(i)`**: a byte list. -/
theorem read_u8_vec_shape :
    ElemShape "ProofDeserialize::read_u8_vec" RepU8s (U8ListWf countBound) szU8s := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, ec, el, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_u8_vec».obs ob
  obtain ⟨ext, xs, ptr, hl, hP, hr, hrep⟩ := vec_of_loop repByte_mono u8_step ec el
  exact ⟨ext, mkNats xs, ptr, ⟨by simpa using hl, by simpa using hP⟩,
    by simpa [RepU8s] using hrep, by simpa [szU8s] using hr⟩

/-- **`read_active(i)`**: the active flags, a byte list as field elements. -/
theorem read_active_shape :
    ElemShape "ProofDeserialize::read_active" RepU8s (U8ListWf countBound) szU8s := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, ec, el, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_active».obs ob
  obtain ⟨ext, xs, ptr, hl, hP, hr, hrep⟩ := vec_of_loop repByte_mono active_step ec el
  exact ⟨ext, mkNats xs, ptr, ⟨by simpa using hl, by simpa using hP⟩,
    by simpa [RepU8s] using hrep, by simpa [szU8s] using hr⟩

/-! ## Extension lists and digest lists -/

theorem ext_step : LoopStep "ProofDeserialize::read_ext_vec_n" Enum.ext RepExt ExtOk
    (fun _ => 24) := by
  intro i n h h' r cs ev
  rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_ext_vec_n».obs ev with
    ⟨_, hn, hr, hm, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hn, e1, sub, e2, hr, hm, hh, hc⟩
  · exact .inl (std_nil hn hr hm hh)
  · exact .inr (std_cons repExt_mono ext_elem hn e1 sub e2 hr hm hh hc)

/-- **`read_ext_vec(i)`**: an extension list. -/
theorem read_ext_vec_shape :
    ElemShape "ProofDeserialize::read_ext_vec" RepExts (ExtListWf countBound) szExts := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, ec, el, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_ext_vec».obs ob
  obtain ⟨ext, xs, ptr, hl, hP, hr, hrep⟩ := vec_of_loop repExt_mono ext_step ec el
  exact ⟨ext, mkExts xs, ptr, ⟨by simpa using hl, by simpa using hP⟩,
    by simpa [RepExts] using hrep, by simpa [szExts] using hr⟩

theorem digest_step : LoopStep "ProofDeserialize::read_digest_vec_at_n" Enum.digest RepDigestP
    DigestOk (fun _ => 32) := by
  intro i n h h' r cs ev
  rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_digest_vec_at_n».obs ev with
    ⟨_, hn, hr, hm, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hn, e1, sub, e2, hr, hm, hm3, hh, hc⟩
  · exact .inl (std_nil hn hr hm hh)
  · exact .inr (std_cons_digest hn e1 sub e2 hr hm hm3 hh hc)

/-- **`read_digest_vec_at(i)`**: a digest list (a Merkle opening path). -/
theorem read_digest_vec_at_shape :
    ElemShape "ProofDeserialize::read_digest_vec_at" RepDigests (DigestListWf countBound)
      szDigests := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, ec, el, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_digest_vec_at».obs ob
  obtain ⟨ext, xs, ptr, hl, hP, hr, hrep⟩ := vec_of_loop repDigestP_mono digest_step ec el
  exact ⟨ext, mkDigests xs, ptr, ⟨by simpa using hl, by simpa using hP⟩,
    by simpa [RepDigests] using hrep, by simpa [szDigests] using hr⟩

/-! ## Word lists

`read_u64_vec_n` reads two words per step (arms `0`, `1`, `_`). -/

theorem val_sub_two {n : F} (h0 : n ≠ 0) (h1 : n ≠ 1) : (n - 2).val = n.val - 2 := by
  have h2 : (2 : F).val = 2 := by
    rw [show (2 : F) = ((2 : Nat) : F) by norm_num, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by decide)
  have hv0 : n.val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero n).mp h)
  have hv1 : n.val ≠ 1 := fun h => h1 (by
    rw [← ZMod.natCast_zmod_val n, h]
    simp)
  rw [ZMod.val_sub (by omega), h2]

theorem u64_loop : ∀ (k : Nat) {i n : F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}, cs.length ≤ k →
    ObsFn W "ProofDeserialize::read_u64_vec_n" [.field i, .field n] h r h' cs →
    Heap.Extends h h' ∧ ∃ (xs : List U64Bytes) (ptr : SourceValue F), xs.length = n.val ∧
      (∀ x ∈ xs, U64Ok x) ∧ r = .tuple [ptr, .field (i + (sumSz (fun _ => 8) xs : F))] ∧
      RepList Enum.word RepU64 h' xs ptr := by
  intro k
  induction k with
  | zero =>
    intro i n h h' r cs hk ev
    rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_u64_vec_n».obs ev with
      ⟨_, hn, hr, hm, hh, hc⟩ | ⟨_, _, _, _, _, _, hn0, hn1, e1, hr, hm, hm2, hh, hc⟩ |
      ⟨_, c0, _, _, _, c1, _, _, mu, c2, _, rest, j2, _, _, hn0, hn1, e0, e1, sub, e2, hr, hm, hm2,
        hh, hc⟩
    · obtain ⟨rfl, rfl, rfl⟩ := std_nil hn hr hm hh
      exact ⟨Heap.Extends.snoc h _, [], .ptr (.enum Enum.word) h.length, by simp, by simp,
        by simp [sumSz], RepLinkedList.nil (addr := h.length) (by simp)⟩
    · subst hc; simp at hk
    · subst hc; simp at hk
  | succ k ih =>
    intro i n h h' r cs hk ev
    rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_u64_vec_n».obs ev with
      ⟨_, hn, hr, hm, hh, hc⟩ | ⟨m1, _, _, _, _, _, hn0, hn1, e1, hr, hm, hm2, hh, hc⟩ |
      ⟨_, c0, _, _, _, c1, _, _, mu, c2, _, rest, j2, _, _, hn0, hn1, e0, e1, sub, e2, hr, hm, hm2,
        hh, hc⟩
    · obtain ⟨rfl, rfl, rfl⟩ := std_nil hn hr hm hh
      exact ⟨Heap.Extends.snoc h _, [], .ptr (.enum Enum.word) h.length, by simp, by simp,
        by simp [sumSz], RepLinkedList.nil (addr := h.length) (by simp)⟩
    · obtain rfl := Value.field.inj hn1
      obtain ⟨ext, x, v, hx, hv, hres⟩ := u64_elem e1.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨hxv, hj⟩ := hres
      subst hj hr hh hm hm2 hxv
      refine ⟨ext.trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)), [x],
        .ptr (.enum Enum.word) (m1 ++ [(Value.construct Enum.word "Nil" [] : SourceValue F)]).length, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_singleton]
        exact (ZMod.val_one _).symm
      · simpa using hx
      · simp [sumSz]
      · exact RepLinkedList.cons (by simp) hv (RepLinkedList.nil (addr := m1.length) (by simp))
    · have h0 := field_ne hn0
      have h1 : n ≠ 1 := fun e => hn1 (by rw [e])
      obtain ⟨ext0, x0, v0, hx0, hv0, hres0⟩ := u64_elem e0.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres0
      obtain ⟨rfl, rfl⟩ := hres0
      obtain ⟨ext1, x1, v1, hx1, hv1, hres1⟩ := u64_elem e1.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres1
      obtain ⟨rfl, rfl⟩ := hres1
      obtain rfl := sub_ok sub
      have hlt : c2.length ≤ k := by
        subst hc
        simp only [List.length_cons, List.length_append] at hk
        omega
      obtain ⟨ext2, xs, ptr, hlen, hxs, hres, hrep⟩ := ih hlt e2
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨hp, hj⟩ := hres
      subst hp hj hr hh hm hm2
      refine ⟨ext0.trans (ext1.trans (ext2.trans
        ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)))), x0 :: x1 :: xs, _, ?_, ?_,
        tup_eq ?_, ?_⟩
      · rw [List.length_cons, List.length_cons, hlen, val_sub_two h0 h1]
        have : n.val ≠ 0 := fun e => h0 ((ZMod.val_eq_zero n).mp e)
        have : n.val ≠ 1 := fun e => h1 (by rw [← ZMod.natCast_zmod_val n, e]; simp)
        omega
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | rfl | hy
        · exact hx0
        · exact hx1
        · exact hxs y hy
      · simp only [sumSz, List.map_cons, List.sum_cons, Nat.cast_add]
        push_cast
        ring
      · exact RepLinkedList.cons (by simp) hv0 (RepLinkedList.cons (addr := mu.length) (by simp) hv1
          (RepLinkedList.mono repWord_mono
            ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)) hrep))

/-- **`read_u64_vec(i)`**: a word list. -/
theorem read_u64_vec_shape :
    ElemShape "ProofDeserialize::read_u64_vec" RepWords (U64ListWf countBound) szWords := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, ec, el, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_u64_vec».obs ob
  obtain ⟨rfl, c, hc, hres⟩ := read_count_at_shape ec.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
  obtain ⟨rfl, rfl⟩ := hres
  obtain ⟨ext, xs, ptr, hlen, hxs, hr, hrep⟩ := u64_loop _ (le_refl _) el
  have hcv : ((c : F)).val = c := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    exact lt_trans hc (by decide)
  refine ⟨ext, mkWords xs, ptr, ⟨by simp; omega, by simpa using hxs⟩,
    by simpa [RepWords] using hrep, ?_⟩
  rw [hr]
  simp only [szWords, toL_mkWords]
  push_cast
  ring_nf

/-! ## Nested lists -/

theorem wordss_step : LoopStep "ProofDeserialize::read_u64_vec_vec_n" Enum.words RepWords
    (U64ListWf countBound) szWords := by
  intro i n h h' r cs ev
  rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_u64_vec_vec_n».obs ev with
    ⟨_, hn, hr, hm, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hn, e1, sub, e2, hr, hm, hh, hc⟩
  · exact .inl (std_nil hn hr hm hh)
  · exact .inr (std_cons repWords_mono read_u64_vec_shape hn e1 sub e2 hr hm hh hc)

/-- **`read_u64_vec_vec(i)`**: a list of word lists. -/
theorem read_u64_vec_vec_shape :
    ElemShape "ProofDeserialize::read_u64_vec_vec" RepWordss (U64ListListWf countBound)
      szWordss := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, ec, el, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_u64_vec_vec».obs ob
  obtain ⟨ext, xs, ptr, hl, hP, hr, hrep⟩ := vec_of_loop repWords_mono wordss_step ec el
  exact ⟨ext, mkWordss xs, ptr, ⟨by simpa using hl, by simpa using hP⟩,
    by simpa [RepWordss] using hrep, by simpa [szWordss] using hr⟩

theorem words3_step : LoopStep "ProofDeserialize::read_u64_vec_vec_vec_n" Enum.words3 RepWordss
    (U64ListListWf countBound) szWordss := by
  intro i n h h' r cs ev
  rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_u64_vec_vec_vec_n».obs ev with
    ⟨_, hn, hr, hm, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hn, e1, sub, e2, hr, hm, hh, hc⟩
  · exact .inl (std_nil hn hr hm hh)
  · exact .inr (std_cons repWordss_mono read_u64_vec_vec_shape hn e1 sub e2 hr hm hh hc)

/-- **`read_u64_vec_vec_vec(i)`**: opened rows per query. -/
theorem read_u64_vec_vec_vec_shape :
    ElemShape "ProofDeserialize::read_u64_vec_vec_vec" RepWords3 (U64List3Wf countBound)
      szWords3 := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, ec, el, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_u64_vec_vec_vec».obs ob
  obtain ⟨ext, xs, ptr, hl, hP, hr, hrep⟩ := vec_of_loop repWordss_mono words3_step ec el
  exact ⟨ext, mkWords3 xs, ptr, ⟨by simpa using hl, by simpa using hP⟩,
    by simpa [RepWords3] using hrep, by simpa [szWords3] using hr⟩

theorem extss_step : LoopStep "ProofDeserialize::read_ext_vec_vec_n" Enum.exts RepExts
    (ExtListWf countBound) szExts := by
  intro i n h h' r cs ev
  rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_ext_vec_vec_n».obs ev with
    ⟨_, hn, hr, hm, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hn, e1, sub, e2, hr, hm, hh, hc⟩
  · exact .inl (std_nil hn hr hm hh)
  · exact .inr (std_cons repExts_mono read_ext_vec_shape hn e1 sub e2 hr hm hh hc)

/-- **`read_ext_vec_vec(i)`**: a list of extension lists. -/
theorem read_ext_vec_vec_shape :
    ElemShape "ProofDeserialize::read_ext_vec_vec" RepExtss (ExtListListWf countBound)
      szExtss := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, ec, el, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_ext_vec_vec».obs ob
  obtain ⟨ext, xs, ptr, hl, hP, hr, hrep⟩ := vec_of_loop repExts_mono extss_step ec el
  exact ⟨ext, mkExtss xs, ptr, ⟨by simpa using hl, by simpa using hP⟩,
    by simpa [RepExtss] using hrep, by simpa [szExtss] using hr⟩

theorem round_step : LoopStep "ProofDeserialize::read_opened_round_n" Enum.round RepExtss
    (ExtListListWf countBound) szExtss := by
  intro i n h h' r cs ev
  rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_opened_round_n».obs ev with
    ⟨_, hn, hr, hm, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hn, e1, sub, e2, hr, hm, hh, hc⟩
  · exact .inl (std_nil hn hr hm hh)
  · exact .inr (std_cons repExtss_mono read_ext_vec_vec_shape hn e1 sub e2 hr hm hh hc)

/-- **`read_opened_round(i)`**: an opened round. -/
theorem read_opened_round_shape :
    ElemShape "ProofDeserialize::read_opened_round" RepRound (OpenedRoundWf countBound)
      szRound := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, ec, el, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_opened_round».obs ob
  obtain ⟨ext, xs, ptr, hl, hP, hr, hrep⟩ := vec_of_loop repExtss_mono round_step ec el
  exact ⟨ext, mkRound xs, ptr, ⟨by simpa using hl, by simpa using hP⟩,
    by simpa [RepRound] using hrep, by simpa [szRound] using hr⟩

end Refine.ProofDes
