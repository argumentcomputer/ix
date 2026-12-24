import IxCC.Rt.Layout
import IxCC.Rt.Rc.Array.Kind
import IxCC.X86.State

/-! # Readback (the Phase 1 fragment)

`Rt.readback` is the observation of the top theorem: a type-directed Lean
function from a result word and the final memory to `Sem.Obs`. Phase 1
reads first-order results: `Nat`, `Bool` and other enumerations, and
constructor trees in the region.

* `nat`: an odd word `2n + 1` is `n` (an even one would be a bignat, Phase 4:
  `none`).
* `ind i`: an odd word `2k + 1` is the field-less constructor with tag `k`;
  an even word is a cell whose header (`read64?`, so an unreadable address
  is `none`) gives the tag and the field count, which must match the
  constructor's field types in `sig`; the fields are the words at `8 + 8j`,
  read back at their types. `fuel` bounds the depth (`(limit − base)/8`).
* `arr t`: an array of `t`s (a `ByteArray` is `arr nat`), read as Fir reads an
  array value: the list of its elements, `Obs.arr`. An odd word is a field-less
  array, `[]` (the empty array is the immediate `1`; Fir's array observation
  ignores the constructor tag, and so does this one). An even word is either an
  array cell whose header tag names its element kind (`Rc.Array.ElemKind`), with
  the size at `+8` and the elements from `+24`, or a constructor-layout cell
  (any other tag) whose `scan` fields at `8 + 8j` are the elements. Boxed
  elements, and constructor-layout fields, are read back at `t`; packed elements
  are raw values, read only at `t = nat`. Any element kind reads back, since an
  erased `ByteArray` and an `Array UInt8` share one value. As at `ind`, this is a
  reading of the word at the given type: whether the value has that type is
  decided by the typing and view judgments (`Rt.Proof.Typed`, the tree view), not
  by the readback.

The header's `rc` and `cls` are not observed: immortal cells and
the plain-RC route's counted cells read back the same way.

`Rt.observe` maps a `cx_result` (status and value) to an outcome, and the
text forms below (`FoTy.encode`, `Sig.encode`, `renderObs`) are how a result
type, a signature and an observation are written outside the compiler
(`ixcc compile --signatures`, the native suites). -/

namespace IxCC.Rt

open IxCC.Lir (Word)
open IxCC.Sem (Obs)

/-- First-order types, as far as Phase 1 reads them. -/
inductive FoTy where
  | nat
  /-- An inductive of the signature (`Bool` and other enumerations too). -/
  | ind (i : Nat)
  /-- An array of `elem`s, observed as its element list; a `ByteArray` is `arr nat`. -/
  | arr (elem : FoTy)
  deriving DecidableEq, Repr, Inhabited

/-- The inductives a result may contain: for each, its constructors by tag,
each with its field types in `Obs` order. -/
structure Sig where
  inds : List (List (List FoTy)) := []
  deriving DecidableEq, Repr, Inhabited

def Sig.ctor? (sig : Sig) (i tag : Nat) : Option (List FoTy) := (sig.inds[i]?).bind (·[tag]?)

/-- The element kind an array cell header tag names. -/
def arrayKindOfTag (tag : Nat) : Option Rc.Array.ElemKind :=
  [Rc.Array.ElemKind.boxed, .packed .w8, .packed .w16, .packed .w32, .packed .w64].find?
    (·.tag == tag)

/-- Packed elements `j, …, j + n - 1` of width `width` of the array cell at `a`, as their raw
values. -/
def packedElems (m : X86.Memory) (a : Word) (width : X86.Width) : Nat → Nat → Option (List Obs)
  | _, 0 => some []
  | j, n + 1 =>
    match m.read? width (a + UInt64.ofNat (Rc.Array.arrayPayloadOffset + width.bytes * j)) with
    | .ok x => (packedElems m a width (j + 1) n).map (.nat x.toNat :: ·)
    | .error _ => none

/-- The elements `tys` of the cell at `a`, one word each from `a + off`, each read back by `rd`
at its type. -/
def wordElems (m : X86.Memory) (a : Word) (off : Nat) (rd : FoTy → Word → Option Obs)
    (tys : List FoTy) : Option (List Obs) :=
  tys.zipIdx.mapM fun (t, j) =>
    match m.read64? (a + UInt64.ofNat (off + 8 * j)) with
    | .ok v => rd t v
    | .error _ => none

/-- The array of `t`s in the cell at `a` with header `h`: boxed elements and constructor-layout
fields are read back by `rd` (see the module note). -/
def arrCell (m : X86.Memory) (a h : Word) (t : FoTy) (rd : FoTy → Word → Option Obs) :
    Option Obs :=
  match arrayKindOfTag ((h >>> 16) &&& 0xFFFF).toNat with
  | some k =>
    match m.read64? (a + 8) with
    | .error _ => none
    | .ok size =>
      match k with
      | .boxed =>
        (wordElems m a Rc.Array.arrayPayloadOffset rd (List.replicate size.toNat t)).map .arr
      | .packed width =>
        match t with
        | .nat => (packedElems m a width 0 size.toNat).map .arr
        | _ => none
  | none => (wordElems m a 8 rd (List.replicate (h &&& 0xFF).toNat t)).map .arr

/-- The observation of a result word (see the module note). -/
def readback (sig : Sig) : Nat → X86.Memory → FoTy → Word → Option Obs
  | _, _, .nat, w => if w &&& 1 == 1 then some (.nat (w >>> 1).toNat) else none
  | fuel, m, .ind i, w =>
    if w &&& 1 == 1 then
      let tag := (w >>> 1).toNat
      match sig.ctor? i tag with
      | some [] => some (.ctor tag [])
      | _ => none
    else
      match fuel with
      | 0 => none
      | fuel + 1 =>
        match m.read64? w with
        | .error _ => none
        | .ok h =>
          let tag := ((h >>> 16) &&& 0xFFFF).toNat
          let scan := (h &&& 0xFF).toNat
          match sig.ctor? i tag with
          | some tys =>
            if tys.length == scan && 0 < scan then
              (tys.zipIdx.mapM fun (t, j) =>
                match m.read64? (w + UInt64.ofNat (8 + 8 * j)) with
                | .ok v => readback sig fuel m t v
                | .error _ => none).map (.ctor tag)
            else none
          | none => none
  | fuel, m, .arr t, w =>
    if w &&& 1 == 1 then some (.arr [])
    else
      match fuel with
      | 0 => none
      | fuel + 1 =>
        match m.read64? w with
        | .error _ => none
        | .ok h => arrCell m w h t (fun t' v => readback sig fuel m t' v)

/-- A `cx_result` as an outcome: status 0 reads the value back; 1–3 are the
resource failures and 4 a trap; anything else is `none`. -/
def observe (sig : Sig) (fuel : Nat) (m : X86.Memory) (ty : FoTy) (status value : Word) :
    Option (Sem.Result Obs) :=
  match status.toNat with
  | 0 => (readback sig fuel m ty value).map .ok
  | 1 => some (.resource .heap)
  | 2 => some (.resource .stack)
  | 3 => some (.resource .natOverflow)
  | 4 => some .trap
  | _ => none

/-! ## Text forms (the driver's contract) -/

/-- `n` for `Nat`, `i<k>` for inductive `k`, `a<t>` for an array of `t`s. -/
def FoTy.encode : FoTy → String
  | .nat => "n"
  | .ind i => s!"i{i}"
  | .arr t => "a" ++ t.encode

/-- Inductives separated by `/`, each a run of constructors (by tag) in
parentheses with their field types separated by `,`: `Bool`, `Nat × Nat`
and `Option Nat` are `()()/(n,n)/()(n)`. -/
def Sig.encode (sig : Sig) : String :=
  "/".intercalate (sig.inds.map fun cs =>
    String.join (cs.map fun fs => "(" ++ ",".intercalate (fs.map FoTy.encode) ++ ")"))

mutual

/-- `n` for a `Nat`, `#t` for a field-less constructor, `#t(f,…)` for a
cell, `[e,…]` for an array; other observations are not first-order results
here. -/
def renderObs : Obs → String
  | .nat n => toString n
  | .ctor t [] => s!"#{t}"
  | .ctor t (f :: fs) => s!"#{t}(" ++ renderObs f ++ renderFields fs ++ ")"
  | .word w => s!"w{w.toNat}"
  | .bytes _ => "bytes"
  | .arr [] => "[]"
  | .arr (e :: es) => "[" ++ renderObs e ++ renderFields es ++ "]"

def renderFields : List Obs → String
  | [] => ""
  | f :: fs => "," ++ renderObs f ++ renderFields fs

end

/-! ## Readback lemmas

The cases of `Rt.readback_sound` that need no heap invariant: a
`Nat`'s word and a field-less constructor's word read back as themselves,
and an immortal cell unfolds to its fields' readbacks. -/

theorem readback_nat {sig : Sig} {fuel : Nat} {m : X86.Memory} {n : Nat} {w : Word}
    (h : natWord n = some w) : readback sig fuel m .nat w = some (.nat n) := by
  obtain ⟨h1, h2⟩ := odd_word (natWord_toNat h)
  unfold readback
  simp [h1, h2]

theorem readback_ctor0 {sig : Sig} {fuel : Nat} {m : X86.Memory} {i tag : Nat}
    (ht : tag < natLimit) (hc : sig.ctor? i tag = some []) :
    readback sig fuel m (.ind i) (ctor0Word tag) = some (.ctor tag []) := by
  obtain ⟨h1, h2⟩ := odd_word (ctor0Word_toNat ht)
  unfold readback
  simp [h1, h2, hc]

/-- A cell with the immortal header of a constructor of the expected type
reads back as that constructor over its fields' readbacks. -/
theorem readback_cell {sig : Sig} {fuel : Nat} {m : X86.Memory} {i n tag : Nat} {w : Word}
    {tys : List FoTy} (hw : w &&& 1 ≠ 1) (hh : m.read64? w = .ok (immortalHeader n tag))
    (hn : n ≤ maxFields) (ht : tag ≤ maxTag) (hc : sig.ctor? i tag = some tys) (hl : tys.length = n)
    (hpos : 0 < n) :
    readback sig (fuel + 1) m (.ind i) w =
      (tys.zipIdx.mapM fun (t, j) =>
        match m.read64? (w + UInt64.ofNat (8 + 8 * j)) with
        | .ok v => readback sig fuel m t v
        | .error _ => none).map (.ctor tag) := by
  conv => lhs; unfold readback
  simp [hw, hh, immortalHeader_scan hn ht, immortalHeader_tag hn ht, hc, hl, hpos]

/-- A constructor tag is never an array-cell tag. -/
theorem arrayKindOfTag_ctor {tag : Nat} (ht : tag ≤ maxTag) : arrayKindOfTag tag = none := by
  unfold maxTag at ht
  simp only [arrayKindOfTag, List.find?, Rc.Array.ElemKind.tag, X86.ELFRodata.tagBoxedArray,
    X86.ELFRodata.tagByteArray, Rc.Array.tagU16Array, Rc.Array.tagU32Array,
    X86.ELFRodata.tagLimbArray]
  have h1 : (0x7F01 == tag) = false := by simp; omega
  have h2 : (0x7F02 == tag) = false := by simp; omega
  have h3 : (0x7F05 == tag) = false := by simp; omega
  have h4 : (0x7F04 == tag) = false := by simp; omega
  have h5 : (0x7F03 == tag) = false := by simp; omega
  simp [h1, h2, h3, h4, h5]

/-- A cell whose header tag names no element kind reads as a constructor-layout array. -/
theorem arrCell_ctor {m : X86.Memory} {a h : Word} {t : FoTy} {rd : FoTy → Word → Option Obs}
    (hk : arrayKindOfTag ((h >>> 16) &&& 0xFFFF).toNat = none) :
    arrCell m a h t rd = (wordElems m a 8 rd (List.replicate (h &&& 0xFF).toNat t)).map .arr := by
  unfold arrCell
  rw [hk]

/-- Every element kind's header tag names that kind. -/
theorem arrayKindOfTag_tag (k : Rc.Array.ElemKind) : arrayKindOfTag k.tag = some k := by
  cases k with
  | boxed => rfl
  | packed w => cases w <;> rfl

/-- A boxed array cell: its `size` elements, one tagged word each from the payload. -/
theorem arrCell_boxed {m : X86.Memory} {a h size : Word} {t : FoTy}
    {rd : FoTy → Word → Option Obs}
    (hk : arrayKindOfTag ((h >>> 16) &&& 0xFFFF).toNat = some .boxed)
    (hs : m.read64? (a + 8) = .ok size) :
    arrCell m a h t rd =
      (wordElems m a Rc.Array.arrayPayloadOffset rd (List.replicate size.toNat t)).map .arr := by
  unfold arrCell
  rw [hk]
  simp only [hs]

/-- A packed array cell read at `Nat` elements: its `size` raw values. -/
theorem arrCell_packed {m : X86.Memory} {a h size : Word} {width : X86.Width}
    {rd : FoTy → Word → Option Obs}
    (hk : arrayKindOfTag ((h >>> 16) &&& 0xFFFF).toNat = some (.packed width))
    (hs : m.read64? (a + 8) = .ok size) :
    arrCell m a h .nat rd = (packedElems m a width 0 size.toNat).map .arr := by
  unfold arrCell
  rw [hk]
  simp only [hs]

/-- Packed elements from `j` on are the raw values the reads return. -/
theorem packedElems_of_reads {m : X86.Memory} {a : Word} {width : X86.Width} :
    ∀ (xs : List Word) (j : Nat),
      (∀ (i : Nat) (hi : i < xs.length),
        m.read? width (a + UInt64.ofNat (Rc.Array.arrayPayloadOffset + width.bytes * (j + i))) =
          .ok xs[i]) →
      packedElems m a width j xs.length = some (xs.map fun x => .nat x.toNat)
  | [], _, _ => rfl
  | x :: xs, j, h => by
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have rest := packedElems_of_reads xs (j + 1) fun i hi => by
      rw [show j + 1 + i = j + (i + 1) by omega]
      have hh := h (i + 1) (by simp; omega)
      rwa [List.getElem_cons_succ] at hh
    simp only [List.length_cons, packedElems, h0, rest, Option.map_some, List.map_cons]

/-- A field-less array (an odd word) reads back as the empty array. -/
theorem readback_arr_odd {sig : Sig} {fuel : Nat} {m : X86.Memory} {t : FoTy} {w : Word}
    (hw : w &&& 1 = 1) : readback sig fuel m (.arr t) w = some (.arr []) := by
  unfold readback
  simp [hw]

/-- An array cell (an even word) reads back as nothing without fuel. -/
theorem readback_arr_zero {sig : Sig} {m : X86.Memory} {t : FoTy} {w : Word}
    (hw : w &&& 1 ≠ 1) : readback sig 0 m (.arr t) w = none := by
  unfold readback
  simp [hw]

/-- An array cell (an even word with fuel) reads back through `arrCell` at its header. -/
theorem readback_arr_even {sig : Sig} {fuel : Nat} {m : X86.Memory} {t : FoTy} {w h : Word}
    (hw : w &&& 1 ≠ 1) (hh : m.read64? w = .ok h) :
    readback sig (fuel + 1) m (.arr t) w = arrCell m w h t (fun t' v => readback sig fuel m t' v) := by
  have hodd : (w &&& 1 == 1) = false := by simpa using hw
  rw [readback.eq_def]
  simp only [hodd, Bool.false_eq_true, ↓reduceIte, hh]

/-- A constructor-layout cell read at an array type: its `n` fields are the elements, read back
at the element type. -/
theorem readback_arr_cell {sig : Sig} {fuel : Nat} {m : X86.Memory} {n tag : Nat} {w : Word}
    {t : FoTy} (hw : w &&& 1 ≠ 1) (hh : m.read64? w = .ok (immortalHeader n tag))
    (hn : n ≤ maxFields) (ht : tag ≤ maxTag) :
    readback sig (fuel + 1) m (.arr t) w =
      ((List.replicate n t).zipIdx.mapM fun (t', j) =>
        match m.read64? (w + UInt64.ofNat (8 + 8 * j)) with
        | .ok v => readback sig fuel m t' v
        | .error _ => none).map .arr := by
  have hodd : (w &&& 1 == 1) = false := by simpa using hw
  have hk : arrayKindOfTag ((immortalHeader n tag >>> 16) &&& 0xFFFF).toNat = none := by
    rw [immortalHeader_tag hn ht]; exact arrayKindOfTag_ctor ht
  rw [readback.eq_def]
  simp only [hodd, Bool.false_eq_true, ↓reduceIte, hh]
  rw [arrCell_ctor hk, immortalHeader_scan hn ht]
  rfl

/-! ## DR2 Stage W2: Raw 64-bit Word & Scalar-Tail Readback

Extends readback without altering Phase 1's `FoTy` (preserving all existing exhaustive matches):
* `WordTy.word64`: raw unboxed 64-bit word `[0, 2^64)` observed directly as `Obs.word w`;
* `WordTy.boxedWord64`: uniform `.obj` word (either odd tagged immediate `2n + 1` or even
  pointer to a 1-scalar-word cell `⟨nobj = 0, nscalar = 1, tag = 0⟩` with raw payload at `+8`);
* `WordTy.scalarCell tag nobj nscalar`: constructor cell with `nobj` object fields (read back at
  `tys`) followed by `nscalar` raw 64-bit scalar fields (read back as `Obs.word`). -/

/-- Stage W2 word-aware result shapes. -/
inductive WordTy where
  | word64
  | boxedWord64
  | scalarCell (tag : Nat) (objTys : List FoTy) (nscalar : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Read back a raw 64-bit word, a boxed 1-scalar-word cell, or a scalar-tail constructor cell. -/
def readbackWord (sig : Sig) (fuel : Nat) (m : X86.Memory) : WordTy → Word → Option Obs
  | .word64, w => some (.word w)
  | .boxedWord64, w =>
    if w &&& 1 == 1 then some (.word (w >>> 1))
    else
      match m.read64? w, m.read64? (w + 8) with
      | .ok h, .ok v =>
        let tag := ((h >>> 16) &&& 0xFFFF).toNat
        let scan := (h &&& 0xFF).toNat
        if tag == 0 && scan == 0 then some (.word v) else none
      | _, _ => none
  | .scalarCell tag objTys nscalar, w =>
    if w &&& 1 == 1 then none
    else
      match m.read64? w with
      | .error _ => none
      | .ok h =>
        let htag := ((h >>> 16) &&& 0xFFFF).toNat
        let scan := (h &&& 0xFF).toNat
        if htag == tag && scan == objTys.length && 0 < objTys.length + nscalar then
          match objTys.zipIdx.mapM fun (t, j) =>
            match m.read64? (w + UInt64.ofNat (8 + 8 * j)) with
            | .ok v => readback sig fuel m t v
            | .error _ => none with
          | none => none
          | some objObs =>
            match (List.range nscalar).mapM fun k =>
              match m.read64? (w + UInt64.ofNat (8 + 8 * (objTys.length + k))) with
              | .ok v => some (Obs.word v)
              | .error _ => none with
            | none => none
            | some scObs => some (.ctor tag (objObs ++ scObs))
        else none

/-- Observe a `cx_result` at a Stage W2 `WordTy`. -/
def observeWord (sig : Sig) (fuel : Nat) (m : X86.Memory) (ty : WordTy) (status value : Word) :
    Option (Sem.Result Obs) :=
  match status.toNat with
  | 0 => (readbackWord sig fuel m ty value).map .ok
  | 1 => some (.resource .heap)
  | 2 => some (.resource .stack)
  | 3 => some (.resource .natOverflow)
  | 4 => some .trap
  | _ => none

theorem readbackWord_raw {sig : Sig} {fuel : Nat} {m : X86.Memory} (w : Word) :
    readbackWord sig fuel m .word64 w = some (.word w) := rfl

theorem readbackWord_boxed_imm {sig : Sig} {fuel : Nat} {m : X86.Memory} {n : Nat} {w : Word}
    (h : natWord n = some w) :
    readbackWord sig fuel m .boxedWord64 w = some (.word (UInt64.ofNat n)) := by
  have hw := natWord_toNat h
  obtain ⟨h1, h2⟩ := odd_word hw
  have hshift : w >>> 1 = UInt64.ofNat n := by
    apply UInt64.toNat_inj.mp
    rw [h2, UInt64.toNat_ofNat']
    have hwlt := w.toNat_lt_size
    simp only [UInt64.size] at hwlt
    exact (Nat.mod_eq_of_lt (by omega)).symm
  simp [readbackWord, h1, hshift]

theorem readbackWord_boxed_cell {sig : Sig} {fuel : Nat} {m : X86.Memory} {w v : Word}
    (hw : w &&& 1 ≠ 1) (hh : m.read64? w = .ok (immortalHeader 0 0))
    (hv : m.read64? (w + 8) = .ok v) :
    readbackWord sig fuel m .boxedWord64 w = some (.word v) := by
  have hscan : ((immortalHeader 0 0) &&& 0xFF).toNat = 0 :=
    immortalHeader_scan (by decide) (by decide)
  have htag : (((immortalHeader 0 0) >>> 16) &&& 0xFFFF).toNat = 0 :=
    immortalHeader_tag (by decide) (by decide)
  simp [readbackWord, hw, hh, hv, hscan, htag]

theorem readbackWord_scalarCell_words {sig : Sig} {fuel : Nat} {m : X86.Memory}
    {tag nscalar : Nat} {w : Word} (hw : w &&& 1 ≠ 1)
    (hh : m.read64? w = .ok (immortalHeader 0 tag))
    (ht : tag ≤ maxTag) (hpos : 0 < nscalar) :
    readbackWord sig fuel m (.scalarCell tag [] nscalar) w =
      ((List.range nscalar).mapM fun k =>
        match m.read64? (w + UInt64.ofNat (8 + 8 * k)) with
        | .ok v => some (Obs.word v)
        | .error _ => none).map (.ctor tag) := by
  have hscan : ((immortalHeader 0 tag) &&& 0xFF).toNat = 0 :=
    immortalHeader_scan (by decide) ht
  have htag : (((immortalHeader 0 tag) >>> 16) &&& 0xFFFF).toNat = tag :=
    immortalHeader_tag (by decide) ht
  simp only [readbackWord, hw, beq_iff_eq, ↓reduceIte, hh, hscan, htag, beq_self_eq_true,
    List.length_nil, Nat.zero_add, hpos, decide_true, Bool.and_self, List.zipIdx_nil,
    List.mapM_nil, Option.pure_def, List.nil_append]
  cases ((List.range nscalar).mapM fun k =>
    match m.read64? (w + UInt64.ofNat (8 + 8 * k)) with
    | .ok v => some (Obs.word v)
    | .error _ => none) <;> rfl

/-! ## Phase 4 Arbitrary-Precision `Nat` Readback (`readbackBig`, `observeBig`)

Extends `Rt.readback` to arbitrary-precision `Nat` values while keeping `Rt.readback`
unchanged for every existing Phase 1 / `Recheck.Proof.RootShape` / `ReadbackCongr` theorem:

* `.nat`: handles BOTH odd tagged immediates `2n + 1` (`n < 2^63`) AND even pointers to
  canonical `BigNat` `LimbArray` cells (`scan = 0`, `tag = 0x7F03`, `0 < size ≤ cap`,
  little-endian base-`2^64` limbs in canonical normal form `top ≠ 0 ∧ val ≥ 2^63`),
  living either in the dynamic counted heap or in read-only ELF `.rodata`.
* `.ind i`: identical to `Rt.readback` except constructor fields are recursively read
  back via `readbackBig`, so `Nat × Nat`, `List Nat`, `Option Nat`, etc. all carry
  arbitrary-precision `Nat` values.
* `.arr t`: identical to `Rt.readback` except boxed elements and constructor-layout fields are
  read back via `readbackBig`, so an `Array Nat` element may be a limb cell; packed elements are
  raw values, as there.

Wherever `Rt.readback` is defined, `readbackBig` is defined and equal (`readbackBig_of_readback`). -/

/-- Object-kind tag for `BigNat` `LimbArray` cells (`0x7F03`, matching `X86.ELFRodata.tagLimbArray`). -/
def natCellTag : Nat := 0x7F03

/-- Value of a little-endian base-`2^64` limb list. -/
def limbsToNatList : List Word → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 64 * limbsToNatList ws

/-- Read `n` consecutive 64-bit limbs starting at `addr + 24 + 8 * off`. -/
def readWordsList (m : X86.Memory) (addr : Word) : Nat → Nat → Option (List Word)
  | _, 0 => some []
  | off, n + 1 =>
    match m.read64? (addr + UInt64.ofNat (24 + 8 * off)) with
    | .ok w => (readWordsList m addr (off + 1) n).map (w :: ·)
    | .error _ => none

/-- Canonical `BigNat` limb-list predicate: non-empty, nonzero top limb, and value `≥ 2^63`. -/
def isCanonicalLimbsList : List Word → Bool
  | [] => false
  | [w] => decide (natLimit ≤ w.toNat)
  | _ :: rest =>
    match rest.getLast? with
    | some top => top != 0
    | none => false

/-- Unified Phase 4 `Nat` word readback: odd immediate `2n + 1` (`< 2^63`) OR even pointer
to a canonical `BigNat` `LimbArray` cell (`≥ 2^63`, dynamic heap or static `.rodata`). -/
def readbackNatWord (m : X86.Memory) (w : Word) : Option Nat :=
  if w &&& 1 == 1 then
    some (w >>> 1).toNat
  else
    match m.read64? w, m.read64? (w + 8), m.read64? (w + 16) with
    | .ok h, .ok sz, .ok cap =>
      let scan := (h &&& 0xFF).toNat
      let tag := ((h >>> 16) &&& 0xFFFF).toNat
      if scan == 0 && tag == natCellTag && sz.toNat ≤ cap.toNat then
        match readWordsList m w 0 sz.toNat with
        | some limbs =>
          if isCanonicalLimbsList limbs then some (limbsToNatList limbs) else none
        | none => none
      else none
    | _, _, _ => none

/-- Phase 4 arbitrary-precision first-order observation readback. An array reads as `readback`
reads it, with its boxed elements and constructor-layout fields read back by `readbackBig`. -/
def readbackBig (sig : Sig) : Nat → X86.Memory → FoTy → Word → Option Obs
  | _, m, .nat, w => (readbackNatWord m w).map .nat
  | fuel, m, .ind i, w =>
    if w &&& 1 == 1 then
      let tag := (w >>> 1).toNat
      match sig.ctor? i tag with
      | some [] => some (.ctor tag [])
      | _ => none
    else
      match fuel with
      | 0 => none
      | fuel + 1 =>
        match m.read64? w with
        | .error _ => none
        | .ok h =>
          let tag := ((h >>> 16) &&& 0xFFFF).toNat
          let scan := (h &&& 0xFF).toNat
          match sig.ctor? i tag with
          | some tys =>
            if tys.length == scan && 0 < scan then
              (tys.zipIdx.mapM fun (t, j) =>
                match m.read64? (w + UInt64.ofNat (8 + 8 * j)) with
                | .ok v => readbackBig sig fuel m t v
                | .error _ => none).map (.ctor tag)
            else none
          | none => none
  | fuel, m, .arr t, w =>
    if w &&& 1 == 1 then some (.arr [])
    else
      match fuel with
      | 0 => none
      | fuel + 1 =>
        match m.read64? w with
        | .error _ => none
        | .ok h => arrCell m w h t (fun t' v => readbackBig sig fuel m t' v)

/-- Observe a `cx_result` using Phase 4 arbitrary-precision `readbackBig`. -/
def observeBig (sig : Sig) (fuel : Nat) (m : X86.Memory) (ty : FoTy) (status value : Word) :
    Option (Sem.Result Obs) :=
  match status.toNat with
  | 0 => (readbackBig sig fuel m ty value).map .ok
  | 1 => some (.resource .heap)
  | 2 => some (.resource .stack)
  | 3 => some (.resource .natOverflow)
  | 4 => some .trap
  | _ => none

theorem readbackNatWord_small {m : X86.Memory} {n : Nat} {w : Word}
    (h : natWord n = some w) : readbackNatWord m w = some n := by
  obtain ⟨h1, h2⟩ := odd_word (natWord_toNat h)
  unfold readbackNatWord
  simp [h1, h2]

theorem readbackBig_nat_small {sig : Sig} {fuel : Nat} {m : X86.Memory} {n : Nat} {w : Word}
    (h : natWord n = some w) : readbackBig sig fuel m .nat w = some (.nat n) := by
  unfold readbackBig
  rw [readbackNatWord_small h]
  rfl

theorem readbackBig_ctor0 {sig : Sig} {fuel : Nat} {m : X86.Memory} {i tag : Nat}
    (ht : tag < natLimit) (hc : sig.ctor? i tag = some []) :
    readbackBig sig fuel m (.ind i) (ctor0Word tag) = some (.ctor tag []) := by
  obtain ⟨h1, h2⟩ := odd_word (ctor0Word_toNat ht)
  unfold readbackBig
  simp [h1, h2, hc]

theorem readbackBig_cell {sig : Sig} {fuel : Nat} {m : X86.Memory} {i n tag : Nat} {w : Word}
    {tys : List FoTy} (hw : w &&& 1 ≠ 1) (hh : m.read64? w = .ok (immortalHeader n tag))
    (hn : n ≤ maxFields) (ht : tag ≤ maxTag) (hc : sig.ctor? i tag = some tys) (hl : tys.length = n)
    (hpos : 0 < n) :
    readbackBig sig (fuel + 1) m (.ind i) w =
      (tys.zipIdx.mapM fun (t, j) =>
        match m.read64? (w + UInt64.ofNat (8 + 8 * j)) with
        | .ok v => readbackBig sig fuel m t v
        | .error _ => none).map (.ctor tag) := by
  conv => lhs; unfold readbackBig
  simp [hw, hh, immortalHeader_scan hn ht, immortalHeader_tag hn ht, hc, hl, hpos]

theorem readbackBig_nat_eq_readback_of_odd {sig : Sig} {fuel : Nat} {m : X86.Memory} {w : Word}
    (hodd : w &&& 1 = 1) :
    readbackBig sig fuel m .nat w = readback sig fuel m .nat w := by
  unfold readbackBig readbackNatWord readback
  simp [hodd]

theorem readWordsList_congr {m₁ m₂ : X86.Memory} (hr : ∀ a, m₁.read64? a = m₂.read64? a)
    (addr : Word) : ∀ (off n : Nat), readWordsList m₁ addr off n = readWordsList m₂ addr off n
  | _, 0 => rfl
  | off, n + 1 => by
    unfold readWordsList
    rw [hr, readWordsList_congr hr addr (off + 1) n]

theorem readbackNatWord_congr_read64 {m₁ m₂ : X86.Memory} (hr : ∀ a, m₁.read64? a = m₂.read64? a)
    (w : Word) : readbackNatWord m₁ w = readbackNatWord m₂ w := by
  unfold readbackNatWord
  split
  · rfl
  · rw [hr w, hr (w + 8), hr (w + 16)]
    cases m₂.read64? w <;> cases m₂.read64? (w + 8) <;> cases m₂.read64? (w + 16) <;> try rfl
    dsimp only
    split
    · rw [readWordsList_congr hr w 0 _]
    · rfl

theorem readbackBig_arr_odd {sig : Sig} {fuel : Nat} {m : X86.Memory} {t : FoTy} {w : Word}
    (hw : w &&& 1 = 1) : readbackBig sig fuel m (.arr t) w = some (.arr []) := by
  have hodd : (w &&& 1 == 1) = true := by rw [hw]; rfl
  rw [readbackBig.eq_def]
  simp only [hodd, ↓reduceIte]

theorem readbackBig_arr_zero {sig : Sig} {m : X86.Memory} {t : FoTy} {w : Word}
    (hw : w &&& 1 ≠ 1) : readbackBig sig 0 m (.arr t) w = none := by
  unfold readbackBig
  simp [hw]

/-- An array cell (an even word with fuel) reads back through `arrCell` at its header, with
`readbackBig` for the elements. -/
theorem readbackBig_arr_even {sig : Sig} {fuel : Nat} {m : X86.Memory} {t : FoTy} {w h : Word}
    (hw : w &&& 1 ≠ 1) (hh : m.read64? w = .ok h) :
    readbackBig sig (fuel + 1) m (.arr t) w =
      arrCell m w h t (fun t' v => readbackBig sig fuel m t' v) := by
  have hodd : (w &&& 1 == 1) = false := by simpa using hw
  rw [readbackBig.eq_def]
  simp only [hodd, Bool.false_eq_true, ↓reduceIte, hh]

private theorem readbackBig_arr_error {sig : Sig} {fuel : Nat} {m : X86.Memory} {t : FoTy}
    {w : Word} {e : X86.MemoryFault} (hw : w &&& 1 ≠ 1) (hh : m.read64? w = .error e) :
    readbackBig sig (fuel + 1) m (.arr t) w = none := by
  have hodd : (w &&& 1 == 1) = false := by simpa using hw
  rw [readbackBig.eq_def]
  simp only [hodd, Bool.false_eq_true, ↓reduceIte, hh]

private theorem readback_arr_error {sig : Sig} {fuel : Nat} {m : X86.Memory} {t : FoTy}
    {w : Word} {e : X86.MemoryFault} (hw : w &&& 1 ≠ 1) (hh : m.read64? w = .error e) :
    readback sig (fuel + 1) m (.arr t) w = none := by
  have hodd : (w &&& 1 == 1) = false := by simpa using hw
  rw [readback.eq_def]
  simp only [hodd, Bool.false_eq_true, ↓reduceIte, hh]

/-- A packed array cell does not read its elements through the element readback. -/
theorem arrCell_packed_indep {m : X86.Memory} {a h : Word} {t : FoTy} {width : X86.Width}
    (hk : arrayKindOfTag ((h >>> 16) &&& 0xFFFF).toNat = some (.packed width))
    (rd rd' : FoTy → Word → Option Obs) : arrCell m a h t rd = arrCell m a h t rd' := by
  unfold arrCell
  rw [hk]

theorem wordElems_congr {m₁ m₂ : X86.Memory} (hr : ∀ a, m₁.read64? a = m₂.read64? a)
    {a : Word} {off : Nat} {rd₁ rd₂ : FoTy → Word → Option Obs}
    (hrd : ∀ t v, rd₁ t v = rd₂ t v) (tys : List FoTy) :
    wordElems m₁ a off rd₁ tys = wordElems m₂ a off rd₂ tys := by
  unfold wordElems
  congr 1
  funext p
  obtain ⟨t, j⟩ := p
  dsimp only
  rw [hr]
  cases m₂.read64? (a + UInt64.ofNat (off + 8 * j)) with
  | error _ => rfl
  | ok v => exact hrd t v

theorem readbackBig_congr_read64 {m₁ m₂ : X86.Memory} (hr : ∀ a, m₁.read64? a = m₂.read64? a)
    (sig : Sig)
    (harr : ∀ fuel t w, readback sig fuel m₁ (.arr t) w = readback sig fuel m₂ (.arr t) w) : ∀ (fuel : Nat) (ty : FoTy) (w : Word),
      readbackBig sig fuel m₁ ty w = readbackBig sig fuel m₂ ty w
  | _, .nat, w => by
    unfold readbackBig
    rw [readbackNatWord_congr_read64 hr w]
  | 0, .ind i, w => by
    unfold readbackBig
    rfl
  | fuel + 1, .ind i, w => by
    unfold readbackBig
    split
    · rfl
    · rw [hr w]
      cases m₂.read64? w with
      | error _ => rfl
      | ok hd =>
        dsimp only
        cases sig.ctor? i (((hd >>> 16) &&& 0xFFFF).toNat) with
        | none => rfl
        | some tys =>
          dsimp only
          split
          · congr 2
            funext p
            rw [hr (w + UInt64.ofNat (8 + 8 * p.2))]
            cases m₂.read64? (w + UInt64.ofNat (8 + 8 * p.2)) with
            | error _ => rfl
            | ok v => exact readbackBig_congr_read64 hr sig harr fuel p.1 v
          · rfl
  | 0, .arr t, w => by
    by_cases hw : w &&& 1 = 1
    · rw [readbackBig_arr_odd hw, readbackBig_arr_odd hw]
    · rw [readbackBig_arr_zero hw, readbackBig_arr_zero hw]
  | fuel + 1, .arr t, w => by
    by_cases hw : w &&& 1 = 1
    · rw [readbackBig_arr_odd hw, readbackBig_arr_odd hw]
    · cases hh : m₂.read64? w with
      | error e =>
        rw [readbackBig_arr_error hw ((hr w).trans hh), readbackBig_arr_error hw hh]
      | ok hd =>
        have hh1 : m₁.read64? w = .ok hd := (hr w).trans hh
        rw [readbackBig_arr_even hw hh1, readbackBig_arr_even hw hh]
        have hel : ∀ t' v, readbackBig sig fuel m₁ t' v = readbackBig sig fuel m₂ t' v :=
          fun t' v => readbackBig_congr_read64 hr sig harr fuel t' v
        cases hk : arrayKindOfTag ((hd >>> 16) &&& 0xFFFF).toNat with
        | none =>
          unfold arrCell
          rw [hk]
          exact congrArg (Option.map Obs.arr) (wordElems_congr hr hel _)
        | some k =>
          cases k with
          | packed width =>
            have e1 : arrCell m₁ w hd t (fun t' v => readbackBig sig fuel m₁ t' v) =
                arrCell m₁ w hd t (fun t' v => readback sig fuel m₁ t' v) :=
              arrCell_packed_indep hk _ _
            have e2 : arrCell m₂ w hd t (fun t' v => readbackBig sig fuel m₂ t' v) =
                arrCell m₂ w hd t (fun t' v => readback sig fuel m₂ t' v) :=
              arrCell_packed_indep hk _ _
            rw [e1, e2, ← readback_arr_even hw hh1, ← readback_arr_even hw hh]
            exact harr (fuel + 1) t w
          | boxed =>
            unfold arrCell
            rw [hk, hr (w + 8)]
            cases m₂.read64? (w + 8) with
            | error _ => rfl
            | ok size => exact congrArg (Option.map Obs.arr) (wordElems_congr hr hel _)

private theorem mapM_some_of_some {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α} {ys : List β}, (∀ x ∈ xs, ∀ y, f x = some y → g x = some y) →
      xs.mapM f = some ys → xs.mapM g = some ys
  | [], _, _, h => h
  | x :: xs, ys, hfg, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h ⊢
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some zs =>
        simp only [hx, hxs, Option.bind_some] at h
        rw [hfg x List.mem_cons_self y hx,
          mapM_some_of_some (fun x' hx' => hfg x' (List.mem_cons_of_mem _ hx')) hxs]
        exact h

/-- `readbackBig` extends `readback`: wherever the small-`Nat` observation is
defined, the arbitrary-precision one is defined and equal. -/
theorem readbackBig_of_readback (sig : Sig) (m : X86.Memory) :
    ∀ (fuel : Nat) (ty : FoTy) (w : Word) (o : Obs),
      readback sig fuel m ty w = some o → readbackBig sig fuel m ty w = some o
  | fuel, .nat, w, o, h => by
    have hodd : w &&& 1 = 1 := by
      unfold readback at h
      split at h
      · exact beq_iff_eq.mp ‹_›
      · contradiction
    rw [readbackBig_nat_eq_readback_of_odd hodd]
    exact h
  | 0, .ind i, w, o, h => by
    unfold readback at h
    unfold readbackBig
    split
    · split at h
      · exact h
      · contradiction
    · split at h
      · contradiction
      · exact h
  | fuel + 1, .ind i, w, o, h => by
    unfold readback at h
    unfold readbackBig
    split
    · split at h
      · exact h
      · contradiction
    · split at h
      · contradiction
      · revert h
        cases m.read64? w with
        | error _ => exact id
        | ok hd =>
          dsimp only
          cases sig.ctor? i (((hd >>> 16) &&& 0xFFFF).toNat) with
          | none => exact id
          | some tys =>
            dsimp only
            split
            · intro h
              obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h
              rw [mapM_some_of_some (ys := vs) (fun p _ y hy => by
                revert hy
                cases m.read64? (w + UInt64.ofNat (8 + 8 * p.2)) with
                | error _ => exact id
                | ok v => exact readbackBig_of_readback sig m fuel p.1 v y) hvs]
              rfl
            · exact id
  | 0, .arr t, w, o, h => by
    by_cases hw : w &&& 1 = 1
    · rw [readbackBig_arr_odd hw]; rw [readback_arr_odd hw] at h; exact h
    · rw [readback_arr_zero hw] at h; cases h
  | fuel + 1, .arr t, w, o, h => by
    by_cases hw : w &&& 1 = 1
    · rw [readbackBig_arr_odd hw]; rw [readback_arr_odd hw] at h; exact h
    · cases hh : m.read64? w with
      | error e => rw [readback_arr_error hw hh] at h; cases h
      | ok hd =>
        rw [readback_arr_even hw hh] at h
        rw [readbackBig_arr_even hw hh]
        have hel : ∀ (t' : FoTy) (v : Word) (o' : Obs), readback sig fuel m t' v = some o' →
            readbackBig sig fuel m t' v = some o' :=
          fun t' v o' hro => readbackBig_of_readback sig m fuel t' v o' hro
        have hwe : ∀ {off : Nat} {tys : List FoTy} {vs : List Obs},
            wordElems m w off (fun t' v => readback sig fuel m t' v) tys = some vs →
            wordElems m w off (fun t' v => readbackBig sig fuel m t' v) tys = some vs := by
          intro off tys vs hv
          unfold wordElems at hv ⊢
          exact mapM_some_of_some (fun p _ y hy => by
            obtain ⟨t', j⟩ := p
            revert hy
            dsimp only
            cases m.read64? (w + UInt64.ofNat (off + 8 * j)) with
            | error _ => exact id
            | ok v => exact hel t' v y) hv
        unfold arrCell at h ⊢
        cases hk : arrayKindOfTag ((hd >>> 16) &&& 0xFFFF).toNat with
        | none =>
          rw [hk] at h
          dsimp only at h ⊢
          obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h
          rw [hwe hvs]
          rfl
        | some k =>
          rw [hk] at h
          dsimp only at h ⊢
          cases hs : m.read64? (w + 8) with
          | error _ => rw [hs] at h; simp at h
          | ok size =>
            rw [hs] at h
            dsimp only at h ⊢
            cases k with
            | packed width => exact h
            | boxed =>
              obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h
              rw [hwe hvs]
              rfl

end IxCC.Rt
