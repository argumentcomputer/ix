import IxCC.Rt.Rc.Array.Proof.OpsStatic
import IxCC.Rt.Rc.Array.Proof.OpsShared

/-! # `copySlice` of packed arrays, specified

`Ops.copySlice t k` builds `ArraySpec.copySliceList src srcOff dest destOff len` in a fresh cell
from three copies (the destination's prefix, the source's run, the destination's suffix), stores
its size, and releases the destination by the one release. The source is read, never written.

`copySlice_packed_run` is the path up to the release, for any source and destination that the
copies can read (`RunSrc`: a live cell, `ArrCell.runSrc`, or a static one,
`StaticArrCell.runSrc`) and that lie apart from the allocator (`SrcApart`: an allocated cell,
`Allocated.srcApart`, or a static cell apart from it, `StaticApart.srcApart`); it concludes for
every specification of the release. The source and the destination may be the same array. The
three paths of the release then close it:

| destination | theorem | charges |
| --- | --- | --- |
| shared live cell | `copySlice_packed_shared` | `C + 7` |
| static cell | `copySlice_packed_static` | `C + 7` |
| unique live cell (recycled) | `copySlice_packed_unique` | `C + 8` |

where `N = csNew …` is the result's size and `C = csCopyCharges …` the charges of its three copies
(`copyCharges` of each run; `N` when every word holds one element). A result the arena cannot hold
is the heap failure
(`copySlice_packed_refuses`). -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Rt.Proof (WordAt addr_toNat write?_ok wordAt_write64)
open IxCC.Rt.Rc (maxClass classBytes classWords maxCount)
open IxCC.Rt.Rc.Procs (v i to cellAddr storeCount freeHeadAddress recycleParent)
open IxCC.X86 (Memory)
open Ops

/-! ## The quantities and the list -/

/-- The source's run: `min len (|src| − srcOff)` elements. -/
def csN (srcLen srcOff len : Nat) : Nat := min len (srcLen - srcOff)

/-- The source's run starts at `srcOff`, or at `0` when the offset is past the end (and the run
is empty). -/
def csS0 (srcLen srcOff : Nat) : Nat := if srcOff < srcLen then srcOff else 0

/-- The destination's prefix: `min destOff |dest|` elements. -/
def csD0 (destLen destOff : Nat) : Nat := min destOff destLen

/-- The destination's suffix starts at `min (d₀ + n) |dest|`. -/
def csS3 (srcLen destLen srcOff destOff len : Nat) : Nat :=
  min (csD0 destLen destOff + csN srcLen srcOff len) destLen

/-- The result's size: `max |dest| (d₀ + n)`. -/
def csNew (srcLen destLen srcOff destOff len : Nat) : Nat :=
  max destLen (csD0 destLen destOff + csN srcLen srcOff len)

/-- The charges of the three copies of a `copySlice` of kind `k`: the destination's prefix, the
source's run and the destination's suffix. -/
def csCopyCharges (k : ElemKind) (srcLen destLen srcOff destOff len : Nat) : Nat :=
  copyCharges k (csD0 destLen destOff) + copyCharges k (csN srcLen srcOff len) +
    copyCharges k (destLen - csS3 srcLen destLen srcOff destOff len)

/-- `copySliceList` as the three runs the copies make. -/
theorem copySliceList_pieces (src dest : List Word) (srcOff destOff len : Nat) :
    IxCC.Src.ArraySpec.copySliceList src srcOff dest destOff len =
      dest.take (csD0 dest.length destOff) ++
      (src.drop (csS0 src.length srcOff)).take (csN src.length srcOff len) ++
      (dest.drop (csS3 src.length dest.length srcOff destOff len)).take
        (dest.length - csS3 src.length dest.length srcOff destOff len) := by
  have hB : (src.drop srcOff).take (min (srcOff + len) src.length - srcOff) =
      (src.drop (csS0 src.length srcOff)).take (csN src.length srcOff len) := by
    unfold csS0 csN
    by_cases h : srcOff < src.length
    · simp only [h, ↓reduceIte]
      rw [show min (srcOff + len) src.length - srcOff = min len (src.length - srcOff) by omega]
    · simp only [h, ↓reduceIte]
      rw [List.drop_eq_nil_of_le (by omega), show src.length - srcOff = 0 by omega,
        Nat.min_zero, List.take_zero, List.take_nil]
  have hC : (dest.drop (destOff + min len (src.length - srcOff))).take
        (min dest.length dest.length - (destOff + min len (src.length - srcOff))) =
      (dest.drop (csS3 src.length dest.length srcOff destOff len)).take
        (dest.length - csS3 src.length dest.length srcOff destOff len) := by
    unfold csS3 csD0 csN
    rw [List.take_of_length_le (by simp only [List.length_drop]; omega),
      List.take_of_length_le (by simp only [List.length_drop]; omega)]
    by_cases hle : destOff + min len (src.length - srcOff) ≤ dest.length
    · rw [show min (min destOff dest.length + min len (src.length - srcOff)) dest.length =
        destOff + min len (src.length - srcOff) by omega]
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
  unfold IxCC.Src.ArraySpec.copySliceList IxCC.Src.ArraySpec.extractList
  simp only [List.drop_zero, Nat.sub_zero]
  rw [hB, hC]
  rfl

/-! ## What the copies read, and where -/

/-- What the copies read of a cell at `a` whose bytes are `[a, a + span)`: its size word and its
elements. -/
structure RunSrc (mem : Memory) (a : Word) (span : Nat) (k : ElemKind) (xs : List Word) : Prop where
  span_ge : arrayPayloadOffset + k.bytes * xs.length ≤ span
  fit : a.toNat + span < 2 ^ 63
  size_word : WordAt mem (a + 8) (UInt64.ofNat xs.length)
  elems : Elems mem a k xs
  fits : ElemsFit k xs

theorem ArrCell.runSrc {mem : Memory} {a : Word} {refs cls cap : Nat} {k : ElemKind}
    {xs : List Word} (h : ArrCell mem a refs cls cap k xs) : RunSrc mem a (classBytes cls) k xs :=
  ⟨by have := h.shell.payload_le; have := Nat.mul_le_mul_left k.bytes h.shell.size_le; omega,
    h.shell.fit, h.shell.size_word, h.elems, h.fits⟩

theorem StaticArrCell.runSrc {mem : Memory} {a : Word} {cap : Nat} {k : ElemKind}
    {xs : List Word} (h : StaticArrCell mem a cap k xs) :
    RunSrc mem a (arrayPayloadOffset + k.bytes * cap) k xs :=
  ⟨by have := Nat.mul_le_mul_left k.bytes h.size_le; omega, h.fit, h.size_word, h.elems, h.fits⟩

theorem RunSrc.len_lt {mem : Memory} {a : Word} {span : Nat} {k : ElemKind} {xs : List Word}
    (h : RunSrc mem a span k xs) : xs.length < 2 ^ 63 := by
  have := h.span_ge; have := h.fit; have := Nat.le_mul_of_pos_left xs.length k.bytes_pos; omega

/-- A source none of whose bytes past the header word is touched. -/
theorem MemFrame.runSrc {m m' : Memory} {t : Nat → Prop} (h : MemFrame m m' t) {a : Word}
    {span : Nat} {k : ElemKind} {xs : List Word} (hc : RunSrc m a span k xs)
    (hout : ∀ x, a.toNat + 8 ≤ x → x < a.toNat + span → ¬ t x) : RunSrc m' a span k xs := by
  have hsg := hc.span_ge
  have hfit := hc.fit
  have hbw : k.width.bytes = k.bytes := rfl
  unfold arrayPayloadOffset at hsg
  have h8 : (a + 8).toNat = a.toNat + 8 := addr_toNat (a := a) (i := 8) (by omega)
  refine ⟨hc.span_ge, hc.fit, ?_, ?_, hc.fits⟩
  · exact h.wordAt hc.size_word (by rw [h8]; omega)
      (fun x h1 h2 => hout x (by rw [h8] at h1; omega) (by rw [h8] at h2; omega))
  · intro j hj
    have hm : k.bytes * (j + 1) ≤ k.bytes * xs.length := Nat.mul_le_mul_left _ hj
    rw [Nat.mul_succ] at hm
    have hja : (elemAddr a k j).toNat = a.toNat + (arrayPayloadOffset + k.bytes * j) :=
      addr_toNat (by unfold arrayPayloadOffset; omega)
    unfold arrayPayloadOffset at hja
    exact h.valAt (hc.elems j hj) (by rw [hja, hbw]; omega)
      (fun x h1 h2 => hout x (by rw [hja] at h1; omega) (by rw [hja, hbw] at h2; omega))

/-- The bytes `[a, a + span)` of a source are apart from the allocator's bytes and from every
cell the allocator can hand out. -/
structure SrcApart (ctx base bump limit : Word) (lists : Nat → List Word) (a : Word) (span : Nat) :
    Prop where
  not_alloc : ∀ x, a.toNat ≤ x → x < a.toNat + span → ¬ AllocBytes ctx lists x
  fresh : ∀ (b : Word) (n : Nat), (∀ c m, Allocated base bump lists c m →
      c.toNat + m ≤ b.toNat ∨ b.toNat + n ≤ c.toNat) → base.toNat ≤ b.toNat →
      b.toNat + n ≤ limit.toNat → a.toNat + span ≤ b.toNat ∨ b.toNat + n ≤ a.toNat

theorem Allocated.srcApart {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word} {n : Nat}
    (ha : Allocated base bump lists a n) : SrcApart ctx base bump limit lists a n :=
  ⟨ha.not_allocBytes halloc, fun _ _ hk _ _ => hk a n ha⟩

theorem StaticApart.srcApart {mem : Memory} {ctx base bump limit : Word}
    {lists : Nat → List Word} (halloc : ArrayAllocator mem ctx base bump limit lists) {a : Word}
    {k : ElemKind} {cap : Nat} (hs : StaticApart ctx limit a k cap) :
    SrcApart ctx base bump limit lists a (arrayPayloadOffset + k.bytes * cap) :=
  ⟨fun x h1 h2 => hs.not_allocBytes halloc x ⟨h1, h2⟩, fun b n _ hb1 hb2 => by
    have hcb := halloc.context_before
    have hcl := halloc.context_lower
    unfold StaticApart at hs
    rcases hs with hs | hs
    · left; omega
    · right; omega⟩

/-- A source is apart from the cell an allocation hands out. -/
theorem SrcApart.after {mem m1 : Memory} {ctx base bump limit : Word}
    {lists lists' : Nat → List Word} {k : ElemKind} {cls' : Nat} {b bump' : Word}
    {a : Word} {span : Nat} (hX : SrcApart ctx base bump limit lists a span)
    (hd : AllocDone mem m1 ctx base bump limit lists k cls' b bump' lists') :
    a.toNat + span ≤ b.toNat ∨ b.toNat + classBytes cls' ≤ a.toNat :=
  hX.fresh b _ (fun c m hc => (hd.keeps c m hc).2) hd.allocated.1
    (by have := hd.allocated.2.1; have := hd.alloc.bump_le_limit; omega)

/-! ## Elements, frames and the fresh cell -/

/-- Elements none of whose bytes is touched. -/
theorem MemFrame.elemsAt {m m' : Memory} {t : Nat → Prop} (h : MemFrame m m' t) {a : Word}
    {k : ElemKind} {off : Nat} {ys : List Word} (he : ElemsAt m a k off ys)
    (hfit : a.toNat + (arrayPayloadOffset + k.bytes * (off + ys.length)) < 2 ^ 63)
    (hout : ∀ x, ElemRange a k off (off + ys.length) x → ¬ t x) : ElemsAt m' a k off ys := by
  intro j hj
  have hm : k.bytes * (off + j + 1) ≤ k.bytes * (off + ys.length) :=
    Nat.mul_le_mul_left _ (by omega)
  have hm2 : k.bytes * off ≤ k.bytes * (off + j) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at hm
  have hbw : k.width.bytes = k.bytes := rfl
  have hja : (elemAddr a k (off + j)).toNat = a.toNat + (arrayPayloadOffset + k.bytes * (off + j)) :=
    addr_toNat (by omega)
  exact h.valAt (he j hj) (by rw [hja, hbw]; omega)
    (fun x h1 h2 => hout x ⟨by rw [hja] at h1; omega, by rw [hja, hbw] at h2; omega⟩)

theorem ElemsAt.append {m : Memory} {a : Word} {k : ElemKind} {off : Nat} {xs ys : List Word}
    (h1 : ElemsAt m a k off xs) (h2 : ElemsAt m a k (off + xs.length) ys) :
    ElemsAt m a k off (xs ++ ys) := by
  intro j hj
  by_cases hjx : j < xs.length
  · rw [List.getElem_append_left hjx]; exact h1 j hjx
  · rw [List.getElem_append_right (by omega)]
    have := h2 (j - xs.length) (by simp at hj; omega)
    rwa [show off + xs.length + (j - xs.length) = off + j by omega] at this

/-- Positions `lo ..< lo + n` of a cell's capacity are readable and writable. -/
theorem ArrShell.elem_access {m : Memory} {b : Word} {refs cls cap : Nat} {k : ElemKind}
    {size : Nat} (hb : ArrShell m b refs cls cap k size) {lo n : Nat} (h : lo + n ≤ cap) :
    ∀ j < n, ∀ c < k.bytes,
      m.readable (elemAddr b k (lo + j) + UInt64.ofNat c) = true ∧
        m.writable (elemAddr b k (lo + j) + UInt64.ofNat c) = true := by
  intro j hj c hc
  have hbfit := hb.fit
  obtain ⟨hja, hjb⟩ := hb.elem_toNat (j := lo + j) (by omega)
  have := hb.access (arrayPayloadOffset + k.bytes * (lo + j) + c) (by omega)
  have hadd : elemAddr b k (lo + j) + UInt64.ofNat c =
      b + UInt64.ofNat (arrayPayloadOffset + k.bytes * (lo + j) + c) := by
    apply UInt64.toNat_inj.mp
    rw [addr_toNat (by rw [hja]; omega), hja, addr_toNat (by omega)]; omega
  rw [hadd]; exact this

/-- The element ranges of two cells apart are apart. -/
theorem elemRange_apart {b a : Word} {k : ElemKind} {lo hi off top span cb : Nat}
    (hb : arrayPayloadOffset + k.bytes * hi ≤ cb) (ha : arrayPayloadOffset + k.bytes * top ≤ span)
    (hsep : a.toNat + span ≤ b.toNat ∨ b.toNat + cb ≤ a.toNat) :
    ∀ x, ElemRange b k lo hi x → ¬ ElemRange a k off top x := by
  intro x hx hx'
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hx'
  rcases hsep with h | h <;> omega

/-- The size stored into a shell whose elements are in place: the cell. -/
theorem ArrShell.fill {m : Memory} {b : Word} {refs cls cap : Nat} {k : ElemKind} {size : Nat}
    (hb : ArrShell m b refs cls cap k size) {xs : List Word} (hel : Elems m b k xs)
    (hfits : ElemsFit k xs) (hlen : xs.length ≤ cap) {n : Nat} (hn : xs.length = n) :
    m.write? .w64 (b + 8) (UInt64.ofNat n) = .ok (m.write .w64 (b + 8) (UInt64.ofNat n)) ∧
    ArrCell (m.write .w64 (b + 8) (UInt64.ofNat n)) b refs cls cap k xs ∧
    MemFrame m (m.write .w64 (b + 8) (UInt64.ofNat n)) (Span (b + 8).toNat X86.Width.w64.bytes) := by
  subst hn
  have h24 := hb.classBytes_ge_24
  have hfit := hb.fit
  have h8 := hb.off8
  have hw := hb.write_ok (off := 8) (w := .w64) (by simp [X86.Width.bytes]; omega)
    (UInt64.ofNat xs.length)
  have hfw := MemFrame.write m .w64 (b + 8) (UInt64.ofNat xs.length)
    (by rw [h8]; simp [X86.Width.bytes]; omega)
  refine ⟨hw, ⟨⟨hb.aligned, hb.nonzero, hb.cls_lo, hb.cls_hi, hb.refs_pos, hb.refs_le, hb.fit,
    hlen, hb.cap_fit, ?_, ?_, ?_, ?_⟩, ?_, hfits⟩, hfw⟩
  · intro j hj; simpa [Memory.write] using hb.access j hj
  · exact hfw.wordAt hb.header_word (by omega) (fun x x1 x2 hx => by
      unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx; omega)
  · exact wordAt_write64 (fun c hc => hb.size_word.readable c hc)
  · exact hfw.wordAt hb.cap_word (by rw [hb.off16]; omega) (fun x x1 x2 hx => by
      unfold Span at hx; rw [h8] at hx; rw [hb.off16] at x1 x2; simp [X86.Width.bytes] at hx
      omega)
  · exact hfw.elems hb hel hlen (fun x x1 x2 hx => by
      unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx
      unfold arrayPayloadOffset at x1
      omega)

/-! ## Block 0 -/

/-- The registers of `copySlice` at its entry. -/
def copySliceEnv (s : Word) (srcOff : Nat) (d : Word) (destOff len : Nat) : Env :=
  (((((({} : Env).insert 0 s).insert 1 (UInt64.ofNat srcOff)).insert 2 d).insert 3
    (UInt64.ofNat destOff)).insert 4 (UInt64.ofNat len))

theorem sel_ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (x y : Word) :
    (if Cond.holds .ult .w64 (UInt64.ofNat a) (UInt64.ofNat b) then x else y) =
      if a < b then x else y := by
  rw [cond_ult_w64, u64_toNat_ofNat_lt ha, u64_toNat_ofNat_lt hb]
  simp only [decide_eq_true_eq]

/-- Block 0 of `copySlice` (any kind): the quantities, in registers, on to block 1. -/
theorem copySlice_head {P : Program} {fn : FunId} {t : Fns} {k : ElemKind}
    (hfn : P.funcs[fn]? = some (copySlice t k)) {mem : Memory} {ctx s d : Word}
    {ys zs : List Word} (hsz : WordAt mem (s + 8) (UInt64.ofNat ys.length))
    (hdz : WordAt mem (d + 8) (UInt64.ofNat zs.length)) (hS : ys.length < 2 ^ 63)
    (hL : zs.length < 2 ^ 63) {srcOff destOff len : Nat} (ho1 : srcOff < 2 ^ 64)
    (ho3 : destOff < 2 ^ 64) (ho4 : len < 2 ^ 64) :
    ∃ e : Env, e[0]? = some s ∧ e[2]? = some d ∧ e[6]? = some (UInt64.ofNat zs.length) ∧
      e[9]? = some (UInt64.ofNat (csN ys.length srcOff len)) ∧
      e[10]? = some (UInt64.ofNat (csD0 zs.length destOff)) ∧
      e[12]? = some (UInt64.ofNat (csNew ys.length zs.length srcOff destOff len)) ∧
      e[13]? = some (UInt64.ofNat (zs.length - csS3 ys.length zs.length srcOff destOff len)) ∧
      e[15]? = some (UInt64.ofNat (csS0 ys.length srcOff)) ∧
      e[16]? = some (UInt64.ofNat (csS3 ys.length zs.length srcOff destOff len)) ∧
      e[17]? = some (UInt64.ofNat (csS0 ys.length srcOff + csN ys.length srcOff len)) ∧
      ∀ rest : List Frame, Sem.Star (semStep P)
        (State.mk mem ctx
          ({ fn, label := 0, pos := 0, env := copySliceEnv s srcOff d destOff len } :: rest)) 0
        (State.mk mem ctx ({ fn, label := 1, pos := 0, env := e } :: rest)) := by
  have hN : csN ys.length srcOff len ≤ ys.length - srcOff := by unfold csN; omega
  have hD : csD0 zs.length destOff ≤ zs.length := by unfold csD0; omega
  have hS3 : csS3 ys.length zs.length srcOff destOff len ≤ zs.length := by unfold csS3; omega
  have hS0 : csS0 ys.length srcOff ≤ ys.length := by unfold csS0; split <;> omega
  have hsub7 : BinOp.eval .sub .w64 (UInt64.ofNat ys.length) (UInt64.ofNat srcOff) =
      some (UInt64.ofNat ys.length - UInt64.ofNat srcOff) := by
    simp only [BinOp.eval, w64_trunc]
  have h8 : (if Cond.holds .ult .w64 (UInt64.ofNat srcOff) (UInt64.ofNat ys.length) then
      UInt64.ofNat ys.length - UInt64.ofNat srcOff else UInt64.ofNat 0) =
      UInt64.ofNat (ys.length - srcOff) := by
    rw [sel_ult_ofNat ho1 (by omega)]
    by_cases hc : srcOff < ys.length
    · simp only [hc, ↓reduceIte]; exact u64_sub_ofNat (by omega) (by omega)
    · simp only [hc, ↓reduceIte]; rw [show ys.length - srcOff = 0 by omega]
  have h9 : (if Cond.holds .ult .w64 (UInt64.ofNat len) (UInt64.ofNat (ys.length - srcOff)) then
      UInt64.ofNat len else UInt64.ofNat (ys.length - srcOff)) =
      UInt64.ofNat (csN ys.length srcOff len) := by
    rw [sel_ult_ofNat ho4 (by omega)]
    unfold csN
    by_cases hc : len < ys.length - srcOff
    · simp only [hc, ↓reduceIte]; congr 1; omega
    · simp only [hc, ↓reduceIte]; congr 1; omega
  have h15 : (if Cond.holds .ult .w64 (UInt64.ofNat srcOff) (UInt64.ofNat ys.length) then
      UInt64.ofNat srcOff else UInt64.ofNat 0) = UInt64.ofNat (csS0 ys.length srcOff) := by
    rw [sel_ult_ofNat ho1 (by omega)]
    unfold csS0
    by_cases hc : srcOff < ys.length <;> simp only [hc, ↓reduceIte]
  have h10 : (if Cond.holds .ult .w64 (UInt64.ofNat destOff) (UInt64.ofNat zs.length) then
      UInt64.ofNat destOff else UInt64.ofNat zs.length) = UInt64.ofNat (csD0 zs.length destOff) := by
    rw [sel_ult_ofNat ho3 (by omega)]
    unfold csD0
    by_cases hc : destOff < zs.length
    · simp only [hc, ↓reduceIte]; congr 1; omega
    · simp only [hc, ↓reduceIte]; congr 1; omega
  have h11 : BinOp.eval .add .w64 (UInt64.ofNat (csD0 zs.length destOff))
      (UInt64.ofNat (csN ys.length srcOff len)) =
      some (UInt64.ofNat (csD0 zs.length destOff + csN ys.length srcOff len)) :=
    binOp_add64 _ _ (by omega)
  have h12 : (if Cond.holds .ult .w64
      (UInt64.ofNat (csD0 zs.length destOff + csN ys.length srcOff len))
      (UInt64.ofNat zs.length) then UInt64.ofNat zs.length else
      UInt64.ofNat (csD0 zs.length destOff + csN ys.length srcOff len)) =
      UInt64.ofNat (csNew ys.length zs.length srcOff destOff len) := by
    rw [sel_ult_ofNat (by omega) (by omega)]
    unfold csNew
    by_cases hc : csD0 zs.length destOff + csN ys.length srcOff len < zs.length
    · simp only [hc, ↓reduceIte]; congr 1; omega
    · simp only [hc, ↓reduceIte]; congr 1; omega
  have h16 : (if Cond.holds .ult .w64
      (UInt64.ofNat (csD0 zs.length destOff + csN ys.length srcOff len))
      (UInt64.ofNat zs.length) then
      UInt64.ofNat (csD0 zs.length destOff + csN ys.length srcOff len) else
      UInt64.ofNat zs.length) = UInt64.ofNat (csS3 ys.length zs.length srcOff destOff len) := by
    rw [sel_ult_ofNat (by omega) (by omega)]
    unfold csS3
    by_cases hc : csD0 zs.length destOff + csN ys.length srcOff len < zs.length
    · simp only [hc, ↓reduceIte]; congr 1; omega
    · simp only [hc, ↓reduceIte]; congr 1; omega
  have h13 : BinOp.eval .sub .w64 (UInt64.ofNat zs.length)
      (UInt64.ofNat (csS3 ys.length zs.length srcOff destOff len)) =
      some (UInt64.ofNat (zs.length - csS3 ys.length zs.length srcOff destOff len)) :=
    binOp_sub64 _ _ hS3 (by omega)
  have h17 : BinOp.eval .add .w64 (UInt64.ofNat (csS0 ys.length srcOff))
      (UInt64.ofNat (csN ys.length srcOff len)) =
      some (UInt64.ofNat (csS0 ys.length srcOff + csN ys.length srcOff len)) :=
    binOp_add64 _ _ (by omega)
  refine ⟨?e, ?h0, ?h2, ?h6, ?h9, ?h10, ?h12, ?h13, ?h15, ?h16, ?h17, fun rest => ?run⟩
  case run =>
    unfold copySliceEnv
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      (wordAt_load64 hsz)) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_8 (by env_lookup))
      (wordAt_load64 hdz)) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hsub7) ?_
    refine star_assign (val := UInt64.ofNat (ys.length - srcOff)) hfn rfl (by body_pos) rfl (by
      rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
      exact congrArg some h8) ?_
    refine star_assign (val := UInt64.ofNat (csN ys.length srcOff len)) hfn rfl (by body_pos) rfl
      (by
      rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
      exact congrArg some h9) ?_
    refine star_assign (val := UInt64.ofNat (csS0 ys.length srcOff)) hfn rfl (by body_pos) rfl (by
      rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
      exact congrArg some h15) ?_
    refine star_assign (val := UInt64.ofNat (csD0 zs.length destOff)) hfn rfl (by body_pos) rfl (by
      rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
      exact congrArg some h10) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) h11) ?_
    refine star_assign (val := UInt64.ofNat (csNew ys.length zs.length srcOff destOff len)) hfn rfl
      (by body_pos) rfl (by
      rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
      exact congrArg some h12) ?_
    refine star_assign (val := UInt64.ofNat (csS3 ys.length zs.length srcOff destOff len)) hfn rfl
      (by body_pos) rfl (by
      rw [rhs_select_eval (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
      exact congrArg some h16) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) h13) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) h17) ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case h0 => env_lookup
  case h2 => env_lookup
  case h6 => env_lookup
  case h9 => env_lookup
  case h10 => env_lookup
  case h12 => env_lookup
  case h13 => env_lookup
  case h15 => env_lookup
  case h16 => env_lookup
  case h17 => env_lookup

/-! ## The path up to the release -/

/-- **`copySlice`, packed, up to the release.** The fresh cell holds `copySliceList`, the
allocator is kept, the source and the destination are apart from the fresh cell and untouched;
and for every run of the release of the destination from there, the procedure returns the fresh
cell. -/
theorem copySlice_packed_run_step {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (copySlice t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {s d : Word} {spanS spanD : Nat} {ys zs : List Word}
    (hs : RunSrc mem s spanS (.packed w) ys) (hsA : SrcApart ctx base bump limit lists s spanS)
    (hd : RunSrc mem d spanD (.packed w) zs) (hdA : SrcApart ctx base bump limit lists d spanD)
    {srcOff destOff len : Nat} (ho1 : srcOff < 2 ^ 64) (ho3 : destOff < 2 ^ 64)
    (ho4 : len < 2 ^ 64)
    (hN : csNew ys.length zs.length srcOff destOff len ≤ (ElemKind.packed w).maxCap)
    (hroom : AllocRoom bump limit lists (.packed w) (csNew ys.length zs.length srcOff destOff len)) :
    ∃ b mem3 bump' lists',
      ArrCell mem3 b 1 (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len))
        ((ElemKind.packed w).capOfClass
          (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len))) (.packed w)
        (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) ∧
      ArrayAllocator mem3 ctx base bump' limit lists' ∧
      Allocated base bump' lists' b
        (classBytes (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len))) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m ∧
        (c.toNat + m ≤ b.toNat ∨ b.toNat + classBytes (allocClass (.packed w)
          (csNew ys.length zs.length srcOff destOff len)) ≤ c.toNat)) ∧
      (s.toNat + spanS ≤ b.toNat ∨ b.toNat + classBytes (allocClass (.packed w)
          (csNew ys.length zs.length srcOff destOff len)) ≤ s.toNat) ∧
      (d.toNat + spanD ≤ b.toNat ∨ b.toNat + classBytes (allocClass (.packed w)
          (csNew ys.length zs.length srcOff destOff len)) ≤ d.toNat) ∧
      MemFrame mem mem3 (fun x => AllocBytes ctx lists x ∨ CellBytes b
        (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len)) x) ∧
      AllocStep bump lists
        (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len)) b bump' lists' ∧
      ∀ (cd : Nat) (mem4 : Memory), Returns0 P t.dec (decArrEnv d) mem3 ctx cd mem4 →
        Returns1 P fn (copySliceEnv s srcOff d destOff len) mem ctx
          (csCopyCharges (.packed w) ys.length zs.length srcOff destOff len + 7 + cd) b mem4 := by
  unfold csCopyCharges
  rw [copySliceList_pieces]
  have hSlt := hs.len_lt
  have hLlt := hd.len_lt
  obtain ⟨e, h0, h2, _, h9, h10, h12, h13, h15, h16, h17, hhead⟩ :=
    copySlice_head (ctx := ctx) hfn hs.size_word hd.size_word hSlt hLlt ho1 ho3 ho4
  -- the quantities
  have hn0 : csS0 ys.length srcOff + csN ys.length srcOff len ≤ ys.length := by
    unfold csS0 csN; split <;> omega
  have hd0 : csD0 zs.length destOff ≤ zs.length := by unfold csD0; omega
  have hd0s3 : csD0 zs.length destOff ≤ csS3 ys.length zs.length srcOff destOff len := by
    unfold csS3; omega
  have hs3L : csS3 ys.length zs.length srcOff destOff len ≤ zs.length := by unfold csS3; omega
  have hsum : csD0 zs.length destOff + csN ys.length srcOff len +
      (zs.length - csS3 ys.length zs.length srcOff destOff len) =
      csNew ys.length zs.length srcOff destOff len := by
    unfold csS3 csNew; omega
  have hc3 : zs.length - csS3 ys.length zs.length srcOff destOff len = 0 ∨
      csS3 ys.length zs.length srcOff destOff len =
        csD0 zs.length destOff + csN ys.length srcOff len := by
    unfold csS3; omega
  have hLN : zs.length ≤ csNew ys.length zs.length srcOff destOff len := by unfold csNew; omega
  have hDN : csD0 zs.length destOff + csN ys.length srcOff len ≤
      csNew ys.length zs.length srcOff destOff len := by unfold csNew; omega
  generalize csNew ys.length zs.length srcOff destOff len = N at *
  generalize csS3 ys.length zs.length srcOff destOff len = s3 at *
  generalize csN ys.length srcOff len = n at *
  generalize csD0 zs.length destOff = d0 at *
  generalize csS0 ys.length srcOff = s0 at *
  -- the allocation
  obtain ⟨hlo, hhi, hcap⟩ := allocClass_spec (.packed w) hN
  obtain ⟨b, m1, bump', lists', hret, hD⟩ := alloc_returns hf.alloc hf.classFor hf.classWords
    halloc hN hroom
  generalize allocClass (.packed w) N = cls' at *
  have hsepS := hsA.after hD
  have hsepD := hdA.after hD
  have hb1 : ArrShell m1 b 1 cls' ((ElemKind.packed w).capOfClass cls') (.packed w) 0 := by
    simpa using hD.cell.shell
  have hbfit := hb1.fit
  have hbpl := hb1.payload_le
  have hb24 := hb1.classBytes_ge_24
  have hssg := hs.span_ge
  have hdsg := hd.span_ge
  have hsfit := hs.fit
  have hdfit := hd.fit
  have hal1 := hD.alloc
  -- the bytes of the fresh cell are apart from both sources' bytes
  have hoS : ∀ x, s.toNat + 8 ≤ x → x < s.toNat + spanS → ¬ CellBytes b cls' x := by
    intro x h1 h2 hc; obtain ⟨h3, h4⟩ := hc; rcases hsepS with h | h <;> omega
  have hoD : ∀ x, d.toNat + 8 ≤ x → x < d.toNat + spanD → ¬ CellBytes b cls' x := by
    intro x h1 h2 hc; obtain ⟨h3, h4⟩ := hc; rcases hsepD with h | h <;> omega
  have hs1 : RunSrc m1 s spanS (.packed w) ys := hD.frame.runSrc hs (fun x h1 h2 ht => by
    rcases ht with ht | ht
    · exact hsA.not_alloc x (by omega) h2 ht
    · exact hoS x h1 h2 ht)
  have hd1 : RunSrc m1 d spanD (.packed w) zs := hD.frame.runSrc hd (fun x h1 h2 ht => by
    rcases ht with ht | ht
    · exact hdA.not_alloc x (by omega) h2 ht
    · exact hoD x h1 h2 ht)
  -- monotone facts about the payload offsets
  have mono : ∀ p q : Nat, p ≤ q →
      (ElemKind.packed w).bytes * p ≤ (ElemKind.packed w).bytes * q :=
    fun p q h => Nat.mul_le_mul_left _ h
  have hRb : ∀ lo hi, hi ≤ N → ∀ x, ElemRange b (.packed w) lo hi x → CellBytes b cls' x := by
    intro lo hi hh x hx
    obtain ⟨h1, h2⟩ := hx
    have := mono _ _ (Nat.le_trans hh hcap)
    unfold arrayPayloadOffset at h1 h2 hbpl
    exact ⟨by omega, by omega⟩
  have hRb8 : ∀ lo hi, hi ≤ N → ∀ x, ElemRange b (.packed w) lo hi x → b.toNat + 24 ≤ x := by
    intro lo hi _ x hx
    obtain ⟨h1, _⟩ := hx
    unfold arrayPayloadOffset at h1; omega
  have hpay : ∀ q, q ≤ N →
      b.toNat + (arrayPayloadOffset + (ElemKind.packed w).bytes * q) < 2 ^ 63 :=
    fun q hq => by have := mono q _ (Nat.le_trans hq hcap); omega
  have hpayle : ∀ q, q ≤ N →
      arrayPayloadOffset + (ElemKind.packed w).bytes * q ≤ classBytes cls' :=
    fun q hq => by have := mono q _ (Nat.le_trans hq hcap); omega
  -- a frame inside the fresh cell's elements keeps the shell, the sources and the allocator
  have keepShell : ∀ {m m' : Memory} {lo hi : Nat}, hi ≤ N →
      ArrShell m b 1 cls' ((ElemKind.packed w).capOfClass cls') (.packed w) 0 →
      MemFrame m m' (ElemRange b (.packed w) lo hi) →
      ArrShell m' b 1 cls' ((ElemKind.packed w).capOfClass cls') (.packed w) 0 :=
    fun hh hsh hfr => hfr.arrShell hsh (fun x _ h2 hx => by have := hRb8 _ _ hh x hx; omega)
  have keepSrc : ∀ {m m' : Memory} {lo hi : Nat} {a : Word} {span : Nat} {xs : List Word},
      hi ≤ N → (∀ x, a.toNat + 8 ≤ x → x < a.toNat + span → ¬ CellBytes b cls' x) →
      RunSrc m a span (.packed w) xs → MemFrame m m' (ElemRange b (.packed w) lo hi) →
      RunSrc m' a span (.packed w) xs :=
    fun hh ho hsrc hfr => hfr.runSrc hsrc (fun x h1 h2 hx => ho x h1 h2 (hRb _ _ hh x hx))
  have keepAlloc : ∀ {m m' : Memory} {lo hi : Nat}, hi ≤ N →
      ArrayAllocator m ctx base bump' limit lists' →
      MemFrame m m' (ElemRange b (.packed w) lo hi) →
      ArrayAllocator m' ctx base bump' limit lists' :=
    fun hh hal hfr => hal.frame hfr (fun x hx => by
      have := hRb _ _ hh x hx
      exact hD.allocated.not_allocBytes hal x this.1 this.2)
  -- copy 1: the destination's prefix
  obtain ⟨m2, hcopy1, hel1, hfr1⟩ := copy_returns (srcOff := 0) (dstOff := 0) (n := d0)
    hf.copy hd1.fits hd0 (by have := mono (0 + d0) zs.length (by omega); omega)
    (hpay _ (by omega)) hd1.elems.elemsAt (hb1.elem_access (by omega))
    (elemRange_apart (hpayle _ (by omega))
      (by have := mono (0 + d0) zs.length (by omega); omega) hsepD)
  have hb2 := keepShell (by omega) hb1 hfr1
  have hs2 := keepSrc (by omega) hoS hs1 hfr1
  have hd2 := keepSrc (by omega) hoD hd1 hfr1
  have hal2 := keepAlloc (by omega) hal1 hfr1
  -- copy 2: the source's run
  obtain ⟨m3, hcopy2, hel2, hfr2⟩ := copy_returns (srcOff := s0) (dstOff := d0) (n := n)
    (xs := ys.drop s0) hf.copy (fun y hy => hs2.fits y (List.mem_of_mem_drop hy))
    (by simp; omega) (by have := mono (s0 + n) ys.length hn0; omega)
    (hpay _ (by omega)) (hs2.elems.drop s0) (hb2.elem_access (by omega))
    (elemRange_apart (hpayle _ (by omega))
      (by have := mono (s0 + n) ys.length hn0; omega) hsepS)
  have hb3 := keepShell (by omega) hb2 hfr2
  have hd3 := keepSrc (by omega) hoD hd2 hfr2
  have hal3 := keepAlloc (by omega) hal2 hfr2
  -- copy 3: the destination's suffix
  obtain ⟨m4, hcopy3, hel3, hfr3⟩ := copy_returns (srcOff := s3) (dstOff := s3)
    (n := zs.length - s3) (xs := zs.drop s3) hf.copy
    (fun y hy => hd3.fits y (List.mem_of_mem_drop hy)) (by simp)
    (by have := mono (s3 + (zs.length - s3)) zs.length (by omega); omega)
    (hpay _ (by omega)) (hd3.elems.drop s3) (hb3.elem_access (by omega))
    (elemRange_apart (hpayle _ (by omega))
      (by have := mono (s3 + (zs.length - s3)) zs.length (by omega); omega) hsepD)
  have hb4 := keepShell (by omega) hb3 hfr3
  have hal4 := keepAlloc (by omega) hal3 hfr3
  -- the three runs, in place
  have hl1 : (zs.take d0).length = d0 := by simp; omega
  have hl2 : ((ys.drop s0).take n).length = n := by simp; omega
  have hl3 : ((zs.drop s3).take (zs.length - s3)).length = zs.length - s3 := by simp
  have e1 : ElemsAt m4 b (.packed w) 0 (zs.take d0) := by
    refine hfr3.elemsAt (hfr2.elemsAt hel1 (by rw [hl1]; exact hpay _ (by omega)) ?_)
      (by rw [hl1]; exact hpay _ (by omega)) ?_
    · intro x hx hx'
      obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hx'
      rw [hl1, Nat.zero_add] at h2; omega
    · intro x hx hx'
      obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hx'
      rw [hl1, Nat.zero_add] at h2
      have := mono _ _ hd0s3; omega
  have e2 : ElemsAt m4 b (.packed w) d0 ((ys.drop s0).take n) := by
    refine hfr3.elemsAt hel2 (by rw [hl2]; exact hpay _ (by omega)) ?_
    intro x hx hx'
    obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hx'
    rw [hl2] at h2
    rcases hc3 with h0 | h0
    · rw [h0, Nat.add_zero] at h4; omega
    · rw [h0] at h3; omega
  have e3 : ElemsAt m4 b (.packed w) (d0 + n) ((zs.drop s3).take (zs.length - s3)) := by
    rcases hc3 with h0 | h0
    · intro j hj; rw [hl3, h0] at hj; omega
    · rw [← h0]; exact hel3
  have hall : ElemsAt m4 b (.packed w) 0
      (zs.take d0 ++ (ys.drop s0).take n ++ (zs.drop s3).take (zs.length - s3)) := by
    refine ElemsAt.append (ElemsAt.append e1 (by rw [hl1, Nat.zero_add]; exact e2)) ?_
    rw [List.length_append, hl1, hl2, Nat.zero_add]; exact e3
  have hlen : (zs.take d0 ++ (ys.drop s0).take n ++ (zs.drop s3).take (zs.length - s3)).length =
      N := by
    simp only [List.length_append, hl1, hl2, hl3]; omega
  have hfits : ElemsFit (.packed w)
      (zs.take d0 ++ (ys.drop s0).take n ++ (zs.drop s3).take (zs.length - s3)) := by
    intro y hy
    simp only [List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact hd1.fits y (List.mem_of_mem_take hy)
    · exact hs1.fits y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
    · exact hd1.fits y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
  obtain ⟨hw5, hcell5, hfw5⟩ := hb4.fill hall.elems hfits (by omega) hlen
  have h8 := hb4.off8
  have hal5 : ArrayAllocator (m4.write .w64 (b + 8) (UInt64.ofNat N)) ctx base bump' limit lists' :=
    hal4.frame hfw5 (fun x hx => by
      unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx
      exact hD.allocated.not_allocBytes hal4 x (by omega) (by omega))
  have hframe : MemFrame mem (m4.write .w64 (b + 8) (UInt64.ofNat N))
      (fun x => AllocBytes ctx lists x ∨ CellBytes b cls' x) :=
    (((hD.frame.trans (hfr1.mono (fun x hx => Or.inr (hRb _ _ (by omega) x hx)))).trans
      (hfr2.mono (fun x hx => Or.inr (hRb _ _ (by omega) x hx)))).trans
      (hfr3.mono (fun x hx => Or.inr (hRb _ _ (by omega) x hx)))).trans
      (hfw5.mono (fun x hx => Or.inr (by
        unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx
        exact ⟨by omega, by omega⟩)))
  refine ⟨b, m4.write .w64 (b + 8) (UInt64.ofNat N), bump', lists', hcell5, hal5, hD.allocated,
    hD.keeps, hsepS, hsepD, hframe, hD.step, fun cd m6 hdec => ?_⟩
  refine returns1_of_star (lbl := 2) (env' := ?env) hfn rfl rfl ?ha (fun rest => ?run)
  case run =>
    refine star_trans0 (hhead rest) ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    refine star_call1_eq (c' := copyCharges (.packed w) d0 + copyCharges (.packed w) n + copyCharges (.packed w) (zs.length - s3) + 4 + cd) hfn rfl (by body_pos) rfl
      (evalArgs1 (by arg_eval)) hf.alloc rfl hret ?_ (by omega)
    refine star_call0_eq (c' := copyCharges (.packed w) n + copyCharges (.packed w) (zs.length - s3) + 3 + cd) hfn rfl (by body_pos) rfl
      (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)) hf.copy
      rfl hcopy1 ?_ (by omega)
    refine star_call0_eq (c' := copyCharges (.packed w) (zs.length - s3) + 2 + cd) hfn rfl (by body_pos) rfl
      (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)) hf.copy
      rfl hcopy2 ?_ (by omega)
    refine star_call0_eq (c' := cd + 1) hfn rfl (by body_pos) rfl
      (evalArgs5 (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)) hf.copy
      rfl hcopy3 ?_ (by omega)
    refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 (by env_lookup)) (by arg_eval)
      hw5 ?_
    refine star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.dec rfl
      hdec ?_ (by omega)
    exact .refl _
  case ha => arg_eval

theorem copySlice_packed_run {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (copySlice t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {s d : Word} {spanS spanD : Nat} {ys zs : List Word}
    (hs : RunSrc mem s spanS (.packed w) ys) (hsA : SrcApart ctx base bump limit lists s spanS)
    (hd : RunSrc mem d spanD (.packed w) zs) (hdA : SrcApart ctx base bump limit lists d spanD)
    {srcOff destOff len : Nat} (ho1 : srcOff < 2 ^ 64) (ho3 : destOff < 2 ^ 64)
    (ho4 : len < 2 ^ 64)
    (hN : csNew ys.length zs.length srcOff destOff len ≤ (ElemKind.packed w).maxCap)
    (hroom : AllocRoom bump limit lists (.packed w) (csNew ys.length zs.length srcOff destOff len)) :
    ∃ b mem3 bump' lists',
      ArrCell mem3 b 1 (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len))
        ((ElemKind.packed w).capOfClass
          (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len))) (.packed w)
        (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) ∧
      ArrayAllocator mem3 ctx base bump' limit lists' ∧
      Allocated base bump' lists' b
        (classBytes (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len))) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m ∧
        (c.toNat + m ≤ b.toNat ∨ b.toNat + classBytes (allocClass (.packed w)
          (csNew ys.length zs.length srcOff destOff len)) ≤ c.toNat)) ∧
      (s.toNat + spanS ≤ b.toNat ∨ b.toNat + classBytes (allocClass (.packed w)
          (csNew ys.length zs.length srcOff destOff len)) ≤ s.toNat) ∧
      (d.toNat + spanD ≤ b.toNat ∨ b.toNat + classBytes (allocClass (.packed w)
          (csNew ys.length zs.length srcOff destOff len)) ≤ d.toNat) ∧
      MemFrame mem mem3 (fun x => AllocBytes ctx lists x ∨ CellBytes b
        (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len)) x) ∧
      ∀ (cd : Nat) (mem4 : Memory), Returns0 P t.dec (decArrEnv d) mem3 ctx cd mem4 →
        Returns1 P fn (copySliceEnv s srcOff d destOff len) mem ctx
          (csCopyCharges (.packed w) ys.length zs.length srcOff destOff len + 7 + cd) b mem4 := by
  obtain ⟨b, mem3, bump', lists', h1, h2, h3, h4, h5, h6, h7, _, h8⟩ :=
    copySlice_packed_run_step hfn hf halloc hs hsA hd hdA ho1 ho3 ho4 hN hroom
  exact ⟨b, mem3, bump', lists', h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ## The release closes the path -/

private theorem countFrameCS {mem : Memory} {a : Word} (hfit : a.toNat + 8 ≤ 2 ^ 64) (c : Word) :
    MemFrame mem (storeCount mem a c) (CountWord a) := by
  have hf := IxCC.Rt.Rc.Procs.storeCount_frame mem a c hfit
  exact ⟨hf.readable, hf.writable, fun x hx => hf.outside x (by unfold CountWord at hx; omega)⟩

/-- **`copySlice`, packed, shared destination**: the fresh cell holds `copySliceList`; the
destination keeps its elements with one reference fewer. -/
theorem copySlice_packed_shared {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (copySlice t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {s d : Word} {spanS : Nat} {ys zs : List Word} {refs cls cap : Nat}
    (hs : RunSrc mem s spanS (.packed w) ys) (hsA : SrcApart ctx base bump limit lists s spanS)
    (hd : ArrCell mem d refs cls cap (.packed w) zs) (hsh : 1 < refs)
    (ha : Allocated base bump lists d (classBytes cls))
    {srcOff destOff len : Nat} (ho1 : srcOff < 2 ^ 64) (ho3 : destOff < 2 ^ 64)
    (ho4 : len < 2 ^ 64)
    (hN : csNew ys.length zs.length srcOff destOff len ≤ (ElemKind.packed w).maxCap)
    (hroom : AllocRoom bump limit lists (.packed w) (csNew ys.length zs.length srcOff destOff len)) :
    ∃ b mem' bump' lists',
      Returns1 P fn (copySliceEnv s srcOff d destOff len) mem ctx
        (csCopyCharges (.packed w) ys.length zs.length srcOff destOff len + 7) b mem' ∧
      ArrCell mem' b 1 (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len))
        ((ElemKind.packed w).capOfClass
          (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len))) (.packed w)
        (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) ∧
      ArrCell mem' d (refs - 1) cls cap (.packed w) zs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b
        (classBytes (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len))) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨ CellBytes b
        (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len)) y ∨
        CountWord d y) := by
  obtain ⟨b, m3, bump', lists', hb3, hal3, hA, hkeep, _, hsepD, hfr3, hrun⟩ :=
    copySlice_packed_run hfn hf halloc hs hsA hd.runSrc (ha.srcApart halloc) ho1 ho3 ho4 hN hroom
  have h24 := hd.shell.classBytes_ge_24
  have hdfit := hd.shell.fit
  have hd3 : ArrCell m3 d refs cls cap (.packed w) zs := hfr3.arrCell hd (fun y y1 y2 hy => by
    rcases hy with hy | hy
    · exact ha.not_allocBytes halloc y y1 y2 hy
    · obtain ⟨h1, h2⟩ := hy; rcases hsepD with h | h <;> omega)
  obtain ⟨hdec, _⟩ := hd3.shell.decArr_returns_shared hf.dec hsh ctx
  have hfr4 : MemFrame m3 (storeCount m3 d (UInt64.ofNat (refs - 2))) (CountWord d) :=
    countFrameCS (by omega) _
  have hd4 : ArrCell (storeCount m3 d (UInt64.ofNat (refs - 2))) d (refs - 1) cls cap (.packed w)
      zs := by
    have := hd3.withCount (refs' := refs - 1) (by omega) (by have := hd3.shell.refs_le; omega)
    rwa [show refs - 1 - 1 = refs - 2 by omega] at this
  have hb4 := hfr4.arrCell hb3 (fun y y1 y2 hy => by
    unfold CountWord at hy; rcases hsepD with h | h <;> omega)
  have hal4 : ArrayAllocator (storeCount m3 d (UInt64.ofNat (refs - 2))) ctx base bump' limit
      lists' := hal3.frame hfr4 (fun y hy => by
    unfold CountWord at hy
    exact (hkeep d _ ha).1.not_allocBytes hal3 y (by omega) (by omega))
  refine ⟨b, _, bump', lists', hrun 0 _ hdec, hb4, hd4, hal4, hA, fun c m hc => (hkeep c m hc).1,
    ?_⟩
  exact (hfr3.mono (fun y hy => by
      rcases hy with hy | hy; exact Or.inl hy; exact Or.inr (Or.inl hy))).trans
    (hfr4.mono (fun y hy => Or.inr (Or.inr hy)))

/-- **`copySlice`, packed, static destination**: the fresh cell holds `copySliceList`; the
destination is left as it is. -/
theorem copySlice_packed_static {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (copySlice t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {s d : Word} {spanS : Nat} {ys zs : List Word} {cap : Nat}
    (hs : RunSrc mem s spanS (.packed w) ys) (hsA : SrcApart ctx base bump limit lists s spanS)
    (hd : StaticArrCell mem d cap (.packed w) zs) (hap : StaticApart ctx limit d (.packed w) cap)
    {srcOff destOff len : Nat} (ho1 : srcOff < 2 ^ 64) (ho3 : destOff < 2 ^ 64)
    (ho4 : len < 2 ^ 64)
    (hN : csNew ys.length zs.length srcOff destOff len ≤ (ElemKind.packed w).maxCap)
    (hroom : AllocRoom bump limit lists (.packed w) (csNew ys.length zs.length srcOff destOff len)) :
    ∃ b mem' bump' lists',
      Returns1 P fn (copySliceEnv s srcOff d destOff len) mem ctx
        (csCopyCharges (.packed w) ys.length zs.length srcOff destOff len + 7) b mem' ∧
      ArrCell mem' b 1 (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len))
        ((ElemKind.packed w).capOfClass
          (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len))) (.packed w)
        (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) ∧
      StaticArrCell mem' d cap (.packed w) zs ∧
      ArrayAllocator mem' ctx base bump' limit lists' ∧
      Allocated base bump' lists' b
        (classBytes (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len))) ∧
      (∀ c m, Allocated base bump lists c m → Allocated base bump' lists' c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨ CellBytes b
        (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len)) y) := by
  obtain ⟨b, m3, bump', lists', hb3, hal3, hA, hkeep, _, hsepD, hfr3, hrun⟩ :=
    copySlice_packed_run hfn hf halloc hs hsA hd.runSrc (hap.srcApart halloc) ho1 ho3 ho4 hN hroom
  have hd3 : StaticArrCell m3 d cap (.packed w) zs := hfr3.staticArrCell hd (fun y hy ht => by
    rcases ht with ht | ht
    · exact hap.not_allocBytes halloc y hy ht
    · obtain ⟨h1, h2⟩ := hy; obtain ⟨h3, h4⟩ := ht; rcases hsepD with h | h <;> omega)
  exact ⟨b, m3, bump', lists', hrun 0 m3 (hd3.decArr_returns hf.dec ctx), hb3, hd3, hal3, hA,
    fun c m hc => (hkeep c m hc).1, hfr3⟩

/-- **`copySlice`, packed, unique destination**: the fresh cell holds `copySliceList`; the
destination's cell is recycled onto its free list. -/
theorem copySlice_packed_unique {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (copySlice t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {s d : Word} {spanS : Nat} {ys zs : List Word} {cls cap : Nat}
    (hs : RunSrc mem s spanS (.packed w) ys) (hsA : SrcApart ctx base bump limit lists s spanS)
    (hd : ArrCell mem d 1 cls cap (.packed w) zs)
    (ha : Allocated base bump lists d (classBytes cls))
    {srcOff destOff len : Nat} (ho1 : srcOff < 2 ^ 64) (ho3 : destOff < 2 ^ 64)
    (ho4 : len < 2 ^ 64)
    (hN : csNew ys.length zs.length srcOff destOff len ≤ (ElemKind.packed w).maxCap)
    (hroom : AllocRoom bump limit lists (.packed w) (csNew ys.length zs.length srcOff destOff len)) :
    ∃ b mem' bump' lists',
      Returns1 P fn (copySliceEnv s srcOff d destOff len) mem ctx
        (csCopyCharges (.packed w) ys.length zs.length srcOff destOff len + 8) b mem' ∧
      ArrCell mem' b 1 (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len))
        ((ElemKind.packed w).capOfClass
          (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len))) (.packed w)
        (IxCC.Src.ArraySpec.copySliceList ys srcOff zs destOff len) ∧
      ArrayAllocator mem' ctx base bump' limit (pushFree lists' cls d) ∧
      Allocated base bump' (pushFree lists' cls d) b
        (classBytes (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len))) ∧
      (∀ c m, Allocated base bump lists c m →
        (c.toNat + m ≤ d.toNat ∨ d.toNat + classBytes cls ≤ c.toNat) →
        Allocated base bump' (pushFree lists' cls d) c m) ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨ CellBytes b
        (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len)) y ∨
        CellBytes d cls y ∨ AllocBytes ctx lists' y) := by
  obtain ⟨b, m3, bump', lists', hb3, hal3, hA, hkeep, _, hsepD, hfr3, hrun⟩ :=
    copySlice_packed_run hfn hf halloc hs hsA hd.runSrc (ha.srcApart halloc) ho1 ho3 ho4 hN hroom
  have h24a := hd.shell.classBytes_ge_24
  have hafit := hd.shell.fit
  have hd3 : ArrCell m3 d 1 cls cap (.packed w) zs := hfr3.arrCell hd (fun y y1 y2 hy => by
    rcases hy with hy | hy
    · exact ha.not_allocBytes halloc y y1 y2 hy
    · obtain ⟨h1, h2⟩ := hy; rcases hsepD with h | h <;> omega)
  have hA3d := (hkeep d _ ha).1
  obtain ⟨hdec, hal4⟩ := hd3.shell.decArr_returns_packed hf.dec hal3 hA3d
  -- the recycle touches the destination's cell and the allocator's bytes
  have has := hd3.shell
  have hhn := hal3.freeHead_toNat has.cls_hi
  have hcb := hal3.context_before
  have hcf := hal3.context_fit
  have hcl := hal3.context_lower
  have hch := has.cls_hi
  have hmc71 : maxClass = 71 := rfl
  have hfr4 : MemFrame m3 (recycleParent m3 ctx (UInt64.ofNat cls) d ((lists' cls).headD 0))
      (fun y => CellBytes d cls y ∨ AllocBytes ctx lists' y) := by
    have f1 := MemFrame.write m3 .w64 d ((lists' cls).headD 0) (by simp [X86.Width.bytes]; omega)
    have f2 := MemFrame.write (m3.write .w64 d ((lists' cls).headD 0)) .w64
      (freeHeadAddress ctx (UInt64.ofNat cls)) d (by simp [X86.Width.bytes]; omega)
    have g1 : MemFrame m3 (m3.write .w64 d ((lists' cls).headD 0))
        (fun y => CellBytes d cls y ∨ AllocBytes ctx lists' y) := by
      refine f1.mono ?_
      intro y hy
      unfold Span at hy; simp [X86.Width.bytes] at hy
      exact Or.inl ⟨by omega, by omega⟩
    have g2 : MemFrame (m3.write .w64 d ((lists' cls).headD 0))
        (recycleParent m3 ctx (UInt64.ofNat cls) d ((lists' cls).headD 0))
        (fun y => CellBytes d cls y ∨ AllocBytes ctx lists' y) := by
      refine f2.mono ?_
      intro y hy
      unfold Span at hy; simp [X86.Width.bytes] at hy
      refine Or.inr (Or.inl ⟨by omega, ?_⟩)
      omega
    exact g1.trans g2
  have hb4 := hfr4.arrCell hb3 (fun y y1 y2 hy => by
    rcases hy with hy | hy
    · unfold CellBytes at hy; rcases hsepD with hs' | hs' <;> omega
    · exact hA.not_allocBytes hal3 y y1 y2 hy)
  have hA4 : Allocated base bump' (pushFree lists' cls d) b
      (classBytes (allocClass (.packed w) (csNew ys.length zs.length srcOff destOff len))) := by
    refine ⟨hA.1, hA.2.1, fun c e hem => ?_⟩
    by_cases hce : c = cls
    · subst hce
      simp only [pushFree, ite_true, List.mem_cons] at hem
      rcases hem with rfl | hem
      · rcases hsepD with hs' | hs'
        · exact Or.inl hs'
        · exact Or.inr hs'
      · exact hA.2.2 c e hem
    · simp only [pushFree, hce, ite_false] at hem; exact hA.2.2 c e hem
  refine ⟨b, _, bump', lists', (hrun 1 _ hdec).cast (by omega), hb4, hal4, hA4, ?_, ?_⟩
  · intro c m hc hcd
    obtain ⟨hc', _⟩ := hkeep c m hc
    refine ⟨hc'.1, hc'.2.1, fun c2 e hem => ?_⟩
    by_cases hce : c2 = cls
    · subst hce
      simp only [pushFree, ite_true, List.mem_cons] at hem
      rcases hem with rfl | hem
      · rcases hcd with h | h
        · exact Or.inr h
        · exact Or.inl h
      · exact hc'.2.2 c2 e hem
    · simp only [pushFree, hce, ite_false] at hem; exact hc'.2.2 c2 e hem
  · exact (hfr3.mono (fun y hy => by
        rcases hy with hy | hy; exact Or.inl hy; exact Or.inr (Or.inl hy))).trans
      (hfr4.mono (fun y hy => by
        rcases hy with hy | hy; exact Or.inr (Or.inr (Or.inl hy)); exact Or.inr (Or.inr (Or.inr hy))))

/-- **`copySlice`, packed, refused**: a result the arena cannot hold (or longer than the largest
capacity). The sources are only read (their size words). -/
theorem copySlice_packed_refuses {P : Program} {fn : FunId} {t : Fns} {w : X86.Width}
    (hfn : P.funcs[fn]? = some (copySlice t (.packed w))) (hf : FnsOk P t (.packed w))
    {mem : Memory} {ctx base bump limit : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {s d : Word} {spanS spanD : Nat} {ys zs : List Word}
    (hs : RunSrc mem s spanS (.packed w) ys) (hd : RunSrc mem d spanD (.packed w) zs)
    {srcOff destOff len : Nat} (ho1 : srcOff < 2 ^ 64) (ho3 : destOff < 2 ^ 64)
    (ho4 : len < 2 ^ 64)
    (hno : Refused bump limit lists (.packed w) (csNew ys.length zs.length srcOff destOff len))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P) (State.mk mem ctx
      ({ fn, label := 0, pos := 0, env := copySliceEnv s srcOff d destOff len } :: rest))
      (clock + 2 + 1) (.resource .heap) := by
  have hSlt := hs.len_lt
  have hLlt := hd.len_lt
  obtain ⟨e, _, _, _, _, _, h12, _, _, _, _, hhead⟩ :=
    copySlice_head (ctx := ctx) hfn hs.size_word hd.size_word hSlt hLlt ho1 ho3 ho4
  have hN64 : csNew ys.length zs.length srcOff destOff len < 2 ^ 64 := by
    unfold csNew csD0 csN; omega
  refine Sem.Reaches.star (c := 0) (k := clock + 2 + 1) (s' := ?mid) ?pre ?post
  case pre =>
    refine star_trans0 (hhead rest) ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs_nil _) rfl rfl ?_
    exact .refl _
  case post =>
    exact reaches_call hfn rfl (by body_pos) rfl (evalArgs1 (by arg_eval)) hf.alloc rfl
      (alloc_refuses hf.alloc hf.classFor hf.classWords halloc hN64 hno _ clock)

end IxCC.Rt.Rc.Array
