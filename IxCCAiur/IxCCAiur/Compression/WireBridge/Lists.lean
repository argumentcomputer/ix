import IxCCAiur.Compression.WireBridge.Claims

/-! # Vectors of the two wire decoders (`WireBridge.Lists`)

Every `n`-element reader of `StarkWire` (`readU64VecN`, `readExtVecN`, `readShardProofVecN`, ...)
has one shape: `n = 0` accepts and returns the empty list; otherwise it reads one element, fails
if the element fails, and conses the element onto the remaining `n - 1`. `NReader` records that
shape, and `NReader.many_of_ok` proves, once for all of them, that an accepted read of `n`
elements is CertiFRI's `many p n` whenever each accepted element is `p` (under a side condition
`C` on the element: the mirror reads some fields more permissively than CertiFRI, e.g. any byte
where CertiFRI reads a `bool`). `vec_of_ok` does the same for the length-prefixed readers.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder

/-- Two lists related elementwise by `R`. -/
def LRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ LRel R as bs
  | _, _ => False

theorem LRel.length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, LRel R as bs → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [List.length_cons, h.2.length_eq]

/-! ## The monomorphic lists of `StarkWire` as lists -/

def natListToList : NatList → List Nat
  | .nil => []
  | .cons x xs => x :: natListToList xs

def u64ListToList : U64List → List U64Bytes
  | .nil => []
  | .cons x xs => x :: u64ListToList xs

def u64ListListToList : U64ListList → List U64List
  | .nil => []
  | .cons x xs => x :: u64ListListToList xs

def u64List3ToList : U64List3 → List U64ListList
  | .nil => []
  | .cons x xs => x :: u64List3ToList xs

def extGlListToList : ExtGlList → List ExtGl
  | .nil => []
  | .cons x xs => x :: extGlListToList xs

def extGlListListToList : ExtGlListList → List ExtGlList
  | .nil => []
  | .cons x xs => x :: extGlListListToList xs

def openedRoundToList : OpenedRound → List ExtGlListList
  | .nil => []
  | .cons x xs => x :: openedRoundToList xs

def digestBytesListToList : DigestBytesList → List DigestBytes
  | .nil => []
  | .cons x xs => x :: digestBytesListToList xs

def merkleCapListToList : MerkleCapList → List DigestBytesList
  | .nil => []
  | .cons x xs => x :: merkleCapListToList xs

/-! ## Value relations -/

/-- Cubic-extension elements with the same canonical coordinates. -/
def ExtRel (x : ExtGl) (a : GoldilocksExt3) : Prop := x = extGlOf a

/-- A list of cubic-extension elements, elementwise. -/
def ExtListRel (x : ExtGlList) (a : Array GoldilocksExt3) : Prop :=
  LRel ExtRel (extGlListToList x) a.toList

/-- Two levels of cubic-extension elements. -/
def ExtListListRel (x : ExtGlListList) (a : Array (Array GoldilocksExt3)) : Prop :=
  LRel ExtListRel (extGlListListToList x) a.toList

/-- An opened round (matrix, point, column), elementwise. -/
def RoundRel (x : OpenedRound) (a : Array (Array (Array GoldilocksExt3))) : Prop :=
  LRel ExtListListRel (openedRoundToList x) a.toList

/-- Digests with the same bytes. -/
def DigestRel (x : DigestBytes) (d : Digest) : Prop := x = digestBytesOf d

/-! ## The generic `n`-element reader -/

/-- The common shape of `StarkWire`'s `n`-element readers, as functions of the input and `n`. -/
structure NReader (E L : Type) where
  elemOk : ByteList → Nat
  elemVal : ByteList → E
  elemRest : ByteList → ByteList
  ok : ByteList → Nat → Nat
  val : ByteList → Nat → L
  rest : ByteList → Nat → ByteList
  toList : L → List E
  ok_zero : ∀ s, ok s 0 = 1
  val_zero : ∀ s, toList (val s 0) = []
  rest_zero : ∀ s, rest s 0 = s
  ok_bad : ∀ s n, elemOk s = 0 → ok s (n + 1) = 0
  step : ∀ s n, elemOk s ≠ 0 →
    ok s (n + 1) = ok (elemRest s) n ∧
    toList (val s (n + 1)) = elemVal s :: toList (val (elemRest s) n) ∧
    rest s (n + 1) = rest (elemRest s) n

theorem NReader.ok01 {E L : Type} (R : NReader E L) :
    ∀ (s : ByteList) (n : Nat), R.ok s n = 0 ∨ R.ok s n = 1
  | s, 0 => Or.inr (R.ok_zero s)
  | s, n + 1 => by
    by_cases he : R.elemOk s = 0
    · exact Or.inl (R.ok_bad s n he)
    · rw [(R.step s n he).1]; exact NReader.ok01 R _ n

/-- An accepted element is a CertiFRI value (under the side condition `C`). -/
def ElemBridge {E A : Type} (elemOk : ByteList → Nat) (elemVal : ByteList → E)
    (elemRest : ByteList → ByteList) (p : Decoder A) (C : E → Prop) (Rel : E → A → Prop) :
    Prop :=
  ∀ bs : List UInt8, elemOk (ofBytes bs) ≠ 0 → C (elemVal (ofBytes bs)) →
    ∃ a r, p bs = some (a, r) ∧ Rel (elemVal (ofBytes bs)) a ∧ elemRest (ofBytes bs) = ofBytes r

/-- **The `n`-element readers are `many`**: an accepted read of `n` elements whose elements meet
`C` is CertiFRI's `many p n`, elementwise related. -/
theorem NReader.many_of_ok {E L A : Type} (R : NReader E L) {p : Decoder A} {C : E → Prop}
    {Rel : E → A → Prop} (hE : ElemBridge R.elemOk R.elemVal R.elemRest p C Rel) :
    ∀ (n : Nat) (bs : List UInt8), R.ok (ofBytes bs) n = 1 →
      (∀ e ∈ R.toList (R.val (ofBytes bs) n), C e) →
      ∃ xs r, many p n bs = some (xs, r) ∧ R.rest (ofBytes bs) n = ofBytes r ∧
        LRel Rel (R.toList (R.val (ofBytes bs) n)) xs.toList
  | 0, bs, _, _ => ⟨#[], bs, rfl, R.rest_zero _, by rw [R.val_zero]; trivial⟩
  | n + 1, bs, h, hC => by
    by_cases he : R.elemOk (ofBytes bs) = 0
    · rw [R.ok_bad _ _ he] at h; cases h
    · obtain ⟨hok, hval, hrest⟩ := R.step (ofBytes bs) n he
      rw [hval] at hC
      obtain ⟨a, r1, hp, hrel, hr1⟩ := hE bs he (hC _ (List.mem_cons_self ..))
      rw [hok, hr1] at h
      have hC' : ∀ e ∈ R.toList (R.val (ofBytes r1) n), C e := by
        intro e he'; rw [← hr1] at he'; exact hC e (List.mem_cons_of_mem _ he')
      obtain ⟨xs, r, hm, hr, hxs⟩ := NReader.many_of_ok R hE n r1 h hC'
      refine ⟨#[a] ++ xs, r, ?_, ?_, ?_⟩
      · rw [many_succ, hp]; simp only [hm, Option.map_some]
      · rw [hrest, hr1, hr]
      · rw [hval, hr1]
        simp only [LRel, toList_singleton_append]
        exact ⟨hrel, hxs⟩

/-- `readCount`'s acceptance as `ok ≠ 0`. -/
theorem readCount_ok_ne {bs : List UInt8} (h : (readCount (ofBytes bs)).ok ≠ 0) :
    (readCount (ofBytes bs)).ok = 1 := by
  have := readCount_ofBytes bs
  split at this
  · split at this
    · exact this.1
    · exact absurd this h
  · exact absurd this h

/-- **The length-prefixed readers are `vec`**: a reader that reads a length with `readCount`
and then that many elements with `R` is CertiFRI's `vec p`. -/
theorem vec_of_ok {E L A : Type} (R : NReader E L) {p : Decoder A} {C : E → Prop}
    {Rel : E → A → Prop} (hE : ElemBridge R.elemOk R.elemVal R.elemRest p C Rel)
    (okV : ByteList → Nat) (valV : ByteList → L) (restV : ByteList → ByteList)
    (hbad : ∀ s, (readCount s).ok = 0 → okV s = 0)
    (hgood : ∀ s, (readCount s).ok ≠ 0 →
      okV s = R.ok (readCount s).rest (readCount s).val ∧
      valV s = R.val (readCount s).rest (readCount s).val ∧
      restV s = R.rest (readCount s).rest (readCount s).val) :
    ∀ bs : List UInt8, okV (ofBytes bs) = 1 → (∀ e ∈ R.toList (valV (ofBytes bs)), C e) →
      ∃ xs r, vec p bs = some (xs, r) ∧ restV (ofBytes bs) = ofBytes r ∧
        LRel Rel (R.toList (valV (ofBytes bs))) xs.toList := by
  intro bs h hC
  by_cases hc : (readCount (ofBytes bs)).ok = 0
  · rw [hbad _ hc] at h; cases h
  · obtain ⟨hok, hval, hrest⟩ := hgood _ hc
    obtain ⟨r1, hu, hr1, _⟩ := readCount_ok_ofBytes (readCount_ok_ne hc)
    rw [hok, hr1] at h
    rw [hval, hr1] at hC
    obtain ⟨xs, r, hm, hr, hxs⟩ := R.many_of_ok hE _ r1 h hC
    refine ⟨xs, r, ?_, ?_, ?_⟩
    · rw [vec_eq, hu]; exact hm
    · rw [hrest, hr1, hr]
    · rw [hval, hr1]; exact hxs

/-- `vec_of_ok` as an `ElemBridge`, for nesting. -/
theorem vec_elemBridge {E L A : Type} (R : NReader E L) {p : Decoder A} {C : E → Prop}
    {Rel : E → A → Prop} (hE : ElemBridge R.elemOk R.elemVal R.elemRest p C Rel)
    (okV : ByteList → Nat) (valV : ByteList → L) (restV : ByteList → ByteList)
    (hbad : ∀ s, (readCount s).ok = 0 → okV s = 0)
    (hgood : ∀ s, (readCount s).ok ≠ 0 →
      okV s = R.ok (readCount s).rest (readCount s).val ∧
      valV s = R.val (readCount s).rest (readCount s).val ∧
      restV s = R.rest (readCount s).rest (readCount s).val) :
    ElemBridge okV valV restV (vec p) (fun v => ∀ e ∈ R.toList v, C e)
      (fun v xs => LRel Rel (R.toList v) xs.toList) := by
  intro bs h hC
  have h1 : okV (ofBytes bs) = 1 := by
    by_cases hc : (readCount (ofBytes bs)).ok = 0
    · exact absurd (hbad _ hc) h
    · rw [(hgood _ hc).1] at h ⊢
      exact (R.ok01 _ _).resolve_left h
  obtain ⟨xs, r, hp, hr, hrel⟩ := vec_of_ok R hE okV valV restV hbad hgood bs h1 hC
  exact ⟨xs, r, hp, hrel, hr⟩

end WireBridge
