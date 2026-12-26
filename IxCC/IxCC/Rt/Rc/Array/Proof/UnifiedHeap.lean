import IxCC.Rt.Rc.Array.Proof.Allocator
import IxCC.Rt.Rc.Array.Proof.DecArrCell
import IxCC.Rt.NatCells.LeafCell
import IxCC.Rt.Rc.Gen.Proof.AllocatorReady
import IxCC.Rt.Rc.Gen.Proof.ProtectedFrame
import IxCC.Rt.Rc.Gen.Proof.LiveHeader
import IxCC.Rt.Proof.Heap
import IxCC.Own.Rc.Release
import IxCC.Fir.Semantics

/-! # Unified Counted-Heap Invariant for Constructors and Boxed Arrays

Extends the 71-class counted-heap invariant (`Rt.Rc.Gen.ReleaseInvariant`,
`Rt.Rc.Gen.AllocatorReady`) so that live cells and suspended iterative-release
parents may be EITHER:
* ordinary constructor cells (`body.ctor.key ≠ .arr`, scan byte `≤ 254`,
  represented by `Gen.LiveCell` / `Gen.PendingCursor`), OR
* non-empty boxed array cells (`body.ctor = Fir.arrInfo n` with `n > 0`, scan
  byte `255 = arrayScan`, represented by `ArrCell ... .boxed xs`).

Empty arrays are represented by the field-less immediate `.ctor0 (Fir.arrInfo 0)`,
whose `valueWord` is already `ctor0Word 0 = 1`.

Every `UnifiedAllocatorReady` state projects directly to `ArrayAllocator`
(`toArrayAllocator`), enabling every certified array runtime theorem in
`IxCC.Rt.Rc.Array.Proof.Ops*` to compose directly with the unified counted heap.
Likewise, any initial or array-free `Gen.AllocatorReady maxClass` state embeds
into `UnifiedAllocatorReady` (`Gen.AllocatorReady.toUnified`). -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

variable {nc : Bool}

open Lir
open IxCC.Own (RVal Heap Body OMode Cell)
open IxCC.Own.Rc (Balance refsIn dynCount setCell dropAll releaseOne)
open IxCC.Rt.Proof (WordAt ListRel addr_toNat write?_ok read?_ok wordAt_write64 toUInt8_toNat)
open IxCC.Rt (maxFields maxTag)
open IxCC.Rt.Rc (maxClass maxCount classWords classBytes classWords_pos classWords_le_max)
open IxCC.Rt.Rc.Gen (arrayScan ProtectedFrame)
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot SlotKind FreeChain freeHeadAddress
  bumpAddress limitAddress storeCount countAddress storeCount_frame storeCount_word
  recycleParent cell_offset4)
open IxCC.X86 (Memory Width)

private theorem memFrame_read {m m' : Memory} {t : Nat → Prop} (hf : MemFrame m m' t)
    (w : X86.Width) (a : Word) (hfit : a.toNat + w.bytes ≤ 2 ^ 64)
    (hout : ∀ x, a.toNat ≤ x → x < a.toNat + w.bytes → ¬ t x) :
    m'.read w a = m.read w a := by
  simp only [Memory.read]
  apply X86.Memory.readLittle_congr
  intro i hi
  have hia : (a + UInt64.ofNat i).toNat = a.toNat + i := addr_toNat (by omega)
  exact hf.bytes _ (hout _ (by rw [hia]; omega) (by rw [hia]; omega))

private theorem memFrame_loadWord {m m' : Memory} {t : Nat → Prop} (hf : MemFrame m m' t)
    {w : X86.Width} {a v : Word} (hfit : a.toNat + w.bytes ≤ 2 ^ 64)
    (hacc : ∀ i < w.bytes, m.readable (a + UInt64.ofNat i) = true)
    (hout : ∀ x, a.toNat ≤ x → x < a.toNat + w.bytes → ¬ t x)
    (hload : loadWord m w .zero a = some v) :
    loadWord m' w .zero a = some v := by
  unfold loadWord at hload ⊢
  rw [read?_ok (fun i hi => by rw [hf.readable]; exact hacc i hi),
    memFrame_read hf w a hfit hout]
  rwa [read?_ok hacc] at hload

/-! ## Supported element kinds & element value relation -/

/-- All 5 element kinds (`.boxed`, `.packed .w8`, `.packed .w16`, `.packed .w32`, `.packed .w64`)
are supported on the certified static-kind RC array route. -/
def SupportedKind (_ : ElemKind) : Prop := True

/-- Value-to-element relation for element kind `k`:
* `.boxed`: exact tagged machine word `valueWord addresses v = some w`;
* `.packed pw`: `v` is a `Nat` literal `n < 2 ^ pw.bits` stored as the raw word `UInt64.ofNat n`. -/
def arrElemRel (addresses : AddressMap) (k : ElemKind) (v : RVal) (w : Word) : Prop :=
  match k with
  | .boxed => valueWord addresses v = some w
  | .packed pw => ∃ n, v = .lit (.nat n) ∧ n < 2 ^ pw.bits ∧ w = UInt64.ofNat n

theorem arrElemRel_packed_not_loc {addresses : AddressMap} {w : X86.Width} {v : RVal} {x : Word}
    (h : arrElemRel addresses (.packed w) v x) : ∀ l, v ≠ .loc l := by
  rcases h with ⟨_, rfl, _, _⟩
  intro l hc; cases hc

theorem arrElemRel_packed_fits {addresses : AddressMap} {w : X86.Width} {v : RVal} {x : Word}
    (h : arrElemRel addresses (.packed w) v x) : (ElemKind.packed w).Fits x := by
  rcases h with ⟨n, _, hlt, rfl⟩
  simp only [ElemKind.Fits, ElemKind.width]
  have hle : 2 ^ w.bits ≤ 2 ^ 64 := by cases w <;> decide
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hle)]
  exact hlt

theorem arrElemRel_packed_word_lt {addresses : AddressMap} {w : X86.Width} {v : RVal} {x : Word}
    (h : arrElemRel addresses (.packed w) v x) (h63 : x.toNat < 2 ^ 63) :
    valueWord addresses v = some ((x <<< 1) ||| 1) := by
  rcases h with ⟨n, rfl, hlt, rfl⟩
  have hle : 2 ^ w.bits ≤ 2 ^ 64 := by cases w <;> decide
  have hn : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hle)]
  have hn63 : n < 2 ^ 63 := by omega
  simp only [valueWord, Rt.natWord, Rt.natLimit, hn63, ↓reduceIte, Option.some.injEq]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (1 : Word).toNat % 64 = 1 from rfl,
    show (1 : Word).toNat = 1 from rfl, hn, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hdisj : (n * 2 ^ 1) ||| 1 = n * 2 ^ 1 + 1 := by
    have ha := Nat.shiftLeft_add_eq_or_of_lt (a := n) (b := 1) (i := 1) (by omega)
    simpa [Nat.shiftLeft_eq] using ha.symm
  rw [hdisj]; omega

theorem arrElemRel_packed_refsIn {addresses : AddressMap} {w : X86.Width} :
    ∀ {vs : List RVal} {xs : List Word},
      ListRel (arrElemRel addresses (.packed w)) vs xs → ∀ l, refsIn l vs = 0
  | [], [], .nil, _ => rfl
  | v :: vs, x :: xs, .cons h hr, l => by
    simp [refsIn, arrElemRel_packed_not_loc h l, arrElemRel_packed_refsIn hr l]

theorem arrElemRel_packed_dropAll {addresses : AddressMap} {w : X86.Width} :
    ∀ {H : Heap nc} {vs : List RVal} {xs : List Word},
      ListRel (arrElemRel addresses (.packed w)) vs xs → dropAll H vs = some H
  | _, [], [], .nil => by simp [dropAll]
  | H, v :: vs, x :: xs, .cons h hr => by
    rcases h with ⟨n, rfl, _, _⟩
    rw [dropAll]
    exact arrElemRel_packed_dropAll hr

theorem arrElemRel_congr {addresses addresses' : AddressMap} {k : ElemKind} {v : RVal} {x : Word}
    (h : arrElemRel addresses k v x) (heq : valueWord addresses' v = valueWord addresses v) :
    arrElemRel addresses' k v x := by
  cases k with
  | boxed => simpa [arrElemRel, heq] using h
  | packed _ => exact h

theorem arrShell_tag_load {mem : Memory} {addr : Word} {refs cls cap : Nat} {k : ElemKind} {size : Nat}
    (h : ArrShell mem addr refs cls cap k size) :
    loadWord mem .w16 .zero (addr + 2) = some (UInt64.ofNat k.tag) := by
  have h24 := h.classBytes_ge_24
  have hfit := h.fit
  have h2 : (addr + 2).toNat = addr.toNat + 2 := by
    simpa using addr_toNat (a := addr) (i := 2) (by omega)
  have hadd : ∀ i < 2, addr + 2 + UInt64.ofNat i = addr + UInt64.ofNat (2 + i) := by
    intro i hi
    apply UInt64.toNat_inj.mp
    rw [addr_toNat (by rw [h2]; omega), h2, addr_toNat (by omega)]
    omega
  have hacc : ∀ i < Width.w16.bytes, mem.readable (addr + 2 + UInt64.ofNat i) = true := by
    intro i hi
    have hi2 : i < 2 := by simpa [Width.bytes] using hi
    rw [hadd i hi2]
    exact (h.access (2 + i) (by omega)).1
  have hb0 := wordAt_read8_at h.header_word (k := 2) (by decide)
  have hb1 := wordAt_read8_at h.header_word (k := 3) (by decide)
  have hbyteEq : ∀ (a v : Word), mem.read? .w8 a = .ok v → (mem.bytes a).toUInt64 = v := by
    intro a v hr
    unfold Memory.read? at hr
    split at hr
    · simp only [Except.ok.injEq, Memory.read, Width.bytes, X86.Memory.readLittle] at hr
      simpa using hr
    · cases hr
  have h0e := hbyteEq _ _ hb0
  have h1e := hbyteEq _ _ hb1
  have hread : mem.read .w16 (addr + 2) = (k.header cls refs >>> 16) &&& 0xFFFF := by
    simp only [Memory.read, Width.bytes, X86.Memory.readLittle]
    rw [hadd 0 (by omega), hadd 1 (by omega)]
    change 0 ||| (mem.bytes (addr + UInt64.ofNat 2)).toUInt64 <<< UInt64.ofNat (8 * 0) |||
        (mem.bytes (addr + UInt64.ofNat 3)).toUInt64 <<< UInt64.ofNat (8 * 1) = _
    rw [h0e, h1e]
    apply UInt64.toNat_inj.mp
    have h0n : (((k.header cls refs >>> 16).toUInt8).toUInt64).toNat =
        ((k.header cls refs >>> 16).toNat) % 256 := by
      rw [UInt8.toNat_toUInt64, toUInt8_toNat]
    have h1n : (((k.header cls refs >>> 24).toUInt8).toUInt64).toNat =
        ((k.header cls refs >>> 16).toNat / 256) % 256 := by
      rw [UInt8.toNat_toUInt64, toUInt8_toNat, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight]
      simp only [show (24 : Word).toNat % 64 = 24 from rfl,
        show (16 : Word).toNat % 64 = 16 from rfl, Nat.shiftRight_eq_div_pow]
      rw [Nat.div_div_eq_div_mul]
    have hlt0 : (k.header cls refs >>> 16).toNat % 256 < 256 := Nat.mod_lt _ (by omega)
    have hlt1 : (k.header cls refs >>> 16).toNat / 256 % 256 < 256 := Nat.mod_lt _ (by omega)
    simp only [show (8 * 0 : Nat) = 0 from rfl, show (8 * 1 : Nat) = 8 from rfl,
      show (8 * 2 : Nat) = 16 from rfl, show (8 * 3 : Nat) = 24 from rfl,
      show (UInt64.ofNat 0 : Word) = 0 from rfl, show (UInt64.ofNat 8 : Word) = 8 from rfl,
      show (UInt64.ofNat 16 : Word) = 16 from rfl, show (UInt64.ofNat 24 : Word) = 24 from rfl,
      UInt64.toNat_or, UInt64.toNat_shiftLeft, show (8 : Word).toNat % 64 = 8 from rfl,
      UInt64.toNat_zero, Nat.zero_or, UInt64.toNat_and,
      show (UInt64.toNat 0xFFFF) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [h0n, h1n]
    rw [show (0 % 64 : Nat) = 0 from rfl, Nat.shiftLeft_zero,
      Nat.mod_eq_of_lt (a := (k.header cls refs >>> 16).toNat % 256) (b := 2 ^ 64) (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]
    have hdisj : ((k.header cls refs >>> 16).toNat / 256 % 256 * 2 ^ 8) |||
        ((k.header cls refs >>> 16).toNat % 256) =
        (k.header cls refs >>> 16).toNat / 256 % 256 * 2 ^ 8 +
        (k.header cls refs >>> 16).toNat % 256 := by
      have ha := Nat.shiftLeft_add_eq_or_of_lt (a := (k.header cls refs >>> 16).toNat / 256 % 256)
        (b := (k.header cls refs >>> 16).toNat % 256) (i := 8) (by omega)
      simpa [Nat.shiftLeft_eq] using ha.symm
    rw [Nat.or_comm, hdisj]
    omega
  have ht := (k.header_fields h.cls_hi h.refs_pos h.refs_le).2.2.1
  have heq : ((k.header cls refs >>> 16) &&& 0xFFFF) = UInt64.ofNat k.tag := by
    apply UInt64.toNat_inj.mp
    rw [ht, UInt64.toNat_ofNat']
    have := k.tag_lt
    exact (Nat.mod_eq_of_lt (by omega)).symm
  unfold loadWord
  rw [read?_ok hacc, hread, heq]

/-! ## Unified live cell -/

/-- A live dynamic cell in the unified counted heap: an ordinary constructor cell
(`body.ctor.key ≠ .arr`), a non-empty array cell (`body.ctor = Fir.arrInfo body.fields.length`,
`0 < body.fields.length`, of any element kind), or a natural's leaf cell (`body = Own.natBody n`,
stored as the `.packed .w64` array of the canonical limbs of `n`, `NatCells.NatLeafCell`). The
three are told apart by `body.ctor`: `natInfo` has key `.arr` but tag 1, an array tag 0. A leaf
cell exists only in the big-`Nat` mode (`nc = true`): in the default mode a cell under `natInfo` would
read as an array (`Own.RVal.asArr`), so the heap index `nc` of the invariant that holds this cell
is a parameter here. -/
inductive UnifiedLiveCell {nc : Bool} (addresses : AddressMap) (mem : Memory)
    (addr : Word) (refs cls : Nat) (body : Body) : Prop where
  | ctor
      (hkey : body.ctor.key ≠ .arr)
      (hcls : cls = Gen.classOf body.ctor)
      (hcell : Gen.LiveCell addresses mem addr refs body)
  | arr
      (hctor : body.ctor = Fir.arrInfo body.fields.length)
      (hne : 0 < body.fields.length)
      (k : ElemKind) (hk : SupportedKind k)
      (cap : Nat) (xs : List Word)
      (hcell : ArrCell mem addr refs cls cap k xs)
      (hwords : ListRel (arrElemRel addresses k) body.fields xs)
  | nat (n : Nat) (hbody : body = Own.natBody n) (cap : Nat) (limbs : List Word)
      (hcell : NatCells.NatLeafCell mem addr refs cls cap limbs n)
      (hnc : nc = true)

namespace UnifiedLiveCell

variable {addresses : AddressMap} {mem : Memory} {addr : Word} {refs cls : Nat} {body : Body}

theorem positive (h : UnifiedLiveCell (nc := nc) addresses mem addr refs cls body) : 0 < refs := by
  cases h with
  | ctor _ _ hc => exact hc.positive
  | arr _ _ _ _ _ _ hc _ => exact hc.shell.refs_pos
  | nat _ _ _ _ hc _ => exact hc.cell.shell.refs_pos

theorem bounded (h : UnifiedLiveCell (nc := nc) addresses mem addr refs cls body) : refs ≤ maxCount := by
  cases h with
  | ctor _ _ hc => exact hc.bounded
  | arr _ _ _ _ _ _ hc _ => exact hc.shell.refs_le
  | nat _ _ _ _ hc _ => exact hc.cell.shell.refs_le

theorem nonzero (h : UnifiedLiveCell (nc := nc) addresses mem addr refs cls body) : addr ≠ 0 := by
  cases h with
  | ctor _ _ hc => exact hc.nonzero
  | arr _ _ _ _ _ _ hc _ => exact hc.shell.nonzero
  | nat _ _ _ _ hc _ => exact hc.cell.shell.nonzero

theorem aligned (h : UnifiedLiveCell (nc := nc) addresses mem addr refs cls body) : addr.toNat % 8 = 0 := by
  cases h with
  | ctor _ _ hc => exact hc.aligned
  | arr _ _ _ _ _ _ hc _ => exact hc.shell.aligned
  | nat _ _ _ _ hc _ => exact hc.cell.shell.aligned

theorem classBytes_ge_16 (h : UnifiedLiveCell (nc := nc) addresses mem addr refs cls body) :
    16 ≤ classBytes cls := by
  cases h with
  | ctor _ hcls hc =>
    subst hcls
    exact hc.bytes.1
  | arr _ _ _ _ _ _ hc _ =>
    have := hc.shell.classBytes_ge_24
    omega
  | nat _ _ _ _ hc _ =>
    have := hc.cell.shell.classBytes_ge_24
    omega

theorem fit (h : UnifiedLiveCell (nc := nc) addresses mem addr refs cls body) :
    addr.toNat + classBytes cls < 2 ^ 63 := by
  cases h with
  | ctor _ hcls hc =>
    subst hcls
    exact hc.fit
  | arr _ _ _ _ _ _ hc _ => exact hc.shell.fit
  | nat _ _ _ _ hc _ => exact hc.cell.shell.fit

theorem access (h : UnifiedLiveCell (nc := nc) addresses mem addr refs cls body) :
    ∀ j < classBytes cls,
      mem.readable (addr + UInt64.ofNat j) = true ∧ mem.writable (addr + UInt64.ofNat j) = true := by
  cases h with
  | ctor _ hcls hc =>
    subst hcls
    intro j hj
    exact ⟨hc.readable j hj, hc.writable j hj⟩
  | arr _ _ _ _ _ _ hc _ => exact hc.shell.access
  | nat _ _ _ _ hc _ => exact hc.cell.shell.access

theorem pointer_branch (h : UnifiedLiveCell (nc := nc) addresses mem addr refs cls body) :
    Cond.holds .tnz .w64 addr 1 = false := by
  have hbit : (addr &&& 1).toNat = 0 := by
    rw [UInt64.toNat_and, show (UInt64.toNat 1) = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    have := h.aligned
    omega
  have hzero : addr &&& 1 = 0 := UInt64.toNat_inj.mp hbit
  simp [Cond.holds, Width.truncate, Width.mask, hzero]

theorem count_load (h : UnifiedLiveCell (nc := nc) addresses mem addr refs cls body) :
    loadWord mem .w32 .zero (addr + 4) = some (UInt64.ofNat (refs - 1)) := by
  cases h with
  | ctor _ _ hc => exact hc.count_load
  | arr _ _ _ _ _ _ hc _ => exact hc.shell.count_load
  | nat _ _ _ _ hc _ => exact hc.cell.shell.count_load

theorem rc_not_slt_zero (h : UnifiedLiveCell (nc := nc) addresses mem addr refs cls body) :
    Cond.holds .slt .w32 (UInt64.ofNat (refs - 1)) 0 = false := by
  have hmax := h.bounded
  unfold maxCount at hmax
  have hr : (UInt64.ofNat (refs - 1)).toNat = refs - 1 := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have htr : Width.truncate .w32 (UInt64.ofNat (refs - 1)) = UInt64.ofNat (refs - 1) := by
    apply UInt64.toNat_inj.mp
    simp only [Width.truncate, Width.mask, UInt64.toNat_and, hr]
    rw [show (UInt64.toNat 0xffffffff) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hsv : Width.signedValue .w32 (UInt64.ofNat (refs - 1)) = Int.ofNat (refs - 1) := by
    unfold Width.signedValue Width.bits
    rw [htr, hr]
    have : ¬ (2 ^ (32 - 1) ≤ refs - 1) := by omega
    simp [this]
  have hzero : Width.signedValue .w32 0 = 0 := by decide
  simp [Cond.holds, hsv, hzero]

theorem class_load (h : UnifiedLiveCell (nc := nc) addresses mem addr refs cls body) :
    loadWord mem .w8 .zero (addr + 1) = some (UInt64.ofNat cls) := by
  cases h with
  | ctor _ hcls hc =>
    subst hcls
    have h8 := hc.bytes.1
    have hcl := Gen.classOf_lt hc.layout
    have hbr := Gen.LiveCell.class_byte hc
    have hhr : mem.readable (addr + 1) = true := by
      have := hc.readable 1 (by omega)
      simpa using this
    have hb : ByteAt mem (addr + 1) (UInt64.ofNat (Gen.classOf body.ctor)).toUInt8 := ⟨hbr, hhr⟩
    have hload := hb.load8
    rw [hload]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt8.toNat_toUInt64, toUInt8_toNat, u64_toNat_ofNat_lt (by omega)]
    exact Nat.mod_eq_of_lt hcl.1
  | arr _ _ _ _ _ _ hc _ => exact hc.shell.class_load
  | nat _ _ _ _ hc _ => exact hc.cell.shell.class_load

/-- Frame across any memory write disjoint from the cell's bytes. -/
theorem frame {m' : Memory} {t : Nat → Prop} (h : UnifiedLiveCell (nc := nc) addresses mem addr refs cls body)
    (hf : MemFrame mem m' t)
    (hout : ∀ x, addr.toNat ≤ x → x < addr.toNat + classBytes cls → ¬ t x) :
    UnifiedLiveCell (nc := nc) addresses m' addr refs cls body := by
  cases h with
  | ctor hkey hcls hc =>
    subst hcls
    have hfit := hc.fit
    have h16 := hc.bytes.1
    have h8f := hc.bytes.2
    have hcb : classBytes (Gen.classOf body.ctor) = Gen.cellBytesOf body.ctor := rfl
    refine .ctor hkey rfl ?_
    refine ⟨hc.positive, hc.bounded, hc.layout, hc.arity, hc.shared, hc.nonzero, hc.aligned,
      hc.fit, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj; rw [hf.readable]; exact hc.readable j hj
    · intro j hj; rw [hf.writable]; exact hc.writable j hj
    · have h0 := memFrame_read hf .w32 addr (by simp [Width.bytes]; omega)
        (fun x h1 h2 => hout x h1 (by simp [Width.bytes] at h2; omega))
      rw [h0]; exact hc.header
    · have h4a : (addr + 4).toNat = addr.toNat + 4 := countAddress (by omega)
      have h4 := memFrame_read hf .w32 (addr + 4) (by rw [h4a]; simp [Width.bytes]; omega)
        (fun x h1 h2 => hout x (by rw [h4a] at h1; omega) (by rw [h4a] at h2; simp [Width.bytes] at h2; omega))
      rw [h4]; exact hc.count
    · intro j v hj
      obtain ⟨w, hvw, hat⟩ := hc.fields j v hj
      have hjlt : j < body.fields.length := (List.getElem?_eq_some_iff.mp hj).1
      have hja : (addr + UInt64.ofNat (8 + 8 * j)).toNat = addr.toNat + (8 + 8 * j) :=
        addr_toNat (by omega)
      refine ⟨w, hvw, hf.wordAt hat (by rw [hja]; omega)
        (fun x h1 h2 => hout x (by rw [hja] at h1; omega) (by rw [hja] at h2; omega))⟩
  | arr hctor hne k hk cap xs hc hwords =>
    exact .arr hctor hne k hk cap xs (hf.arrCell hc hout) hwords
  | nat n hbody cap limbs hc hnc =>
    exact .nat n hbody cap limbs (hc.frame hf hout) hnc

/-- Updating the count word at `addr + 4` to `refs'` keeps `UnifiedLiveCell`. -/
theorem withCount (h : UnifiedLiveCell (nc := nc) addresses mem addr refs cls body)
    {refs' : Nat} (hpos' : 0 < refs') (hmax' : refs' ≤ maxCount) :
    UnifiedLiveCell (nc := nc) addresses (storeCount mem addr (UInt64.ofNat (refs' - 1))) addr refs' cls body := by
  cases h with
  | ctor hkey hcls hc =>
    subst hcls
    have hfit := hc.fit
    have h16 := hc.bytes.1
    have h8f := hc.bytes.2
    have hfr := storeCount_frame mem addr (UInt64.ofNat (refs' - 1)) (by omega)
    have hmf : MemFrame mem (storeCount mem addr (UInt64.ofNat (refs' - 1)))
        (Span (addr.toNat + 4) 4) :=
      ⟨hfr.readable, hfr.writable, fun a ha => hfr.outside a (by unfold Span at ha; omega)⟩
    refine .ctor hkey rfl ?_
    refine ⟨hpos', hmax', hc.layout, hc.arity, hc.shared, hc.nonzero, hc.aligned, hc.fit,
      fun j hj => by rw [hfr.readable]; exact hc.readable j hj,
      fun j hj => by rw [hfr.writable]; exact hc.writable j hj, ?_, ?_, ?_⟩
    · rw [memFrame_read hmf .w32 addr (by simp [Width.bytes]; omega)
        (fun x h1 h2 hx => by unfold Span at hx; simp [Width.bytes] at h2; omega)]
      exact hc.header
    · have hrc' : (UInt64.ofNat (refs' - 1)).toNat < 2 ^ 32 := by
        rw [UInt64.toNat_ofNat']
        unfold maxCount at hmax'
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have hwr : (storeCount mem addr (UInt64.ofNat (refs' - 1))).read .w32 (addr + 4) =
          Width.truncate .w32 (UInt64.ofNat (refs' - 1)) := by
        simpa [storeCount] using X86.MemWord.read_write_same mem .w32 (addr + 4) (UInt64.ofNat (refs' - 1))
      rw [hwr, truncate_of_lt hrc']
    · intro j v hj
      obtain ⟨w, hvw, hat⟩ := hc.fields j v hj
      have hjlt : j < body.fields.length := (List.getElem?_eq_some_iff.mp hj).1
      have hja : (addr + UInt64.ofNat (8 + 8 * j)).toNat = addr.toNat + (8 + 8 * j) :=
        addr_toNat (by omega)
      exact ⟨w, hvw, storeCount_word hat (by omega) (by rw [hja]; omega) (by rw [hja]; omega)⟩
  | arr hctor hne k hk cap xs hc hwords =>
    exact .arr hctor hne k hk cap xs (hc.withCount hpos' hmax') hwords
  | nat n hbody cap limbs hc hnc =>
    exact .nat n hbody cap limbs (hc.withCount hpos' hmax') hnc

/-- Address map updates at a fresh location (`≥ bound`) leave any cell whose
fields are all bounded below `bound` unchanged. -/
theorem map_congr {addresses' : AddressMap} (h : UnifiedLiveCell (nc := nc) addresses mem addr refs cls body)
    (heq : ∀ v ∈ body.fields, valueWord addresses' v = valueWord addresses v) :
    UnifiedLiveCell (nc := nc) addresses' mem addr refs cls body := by
  cases h with
  | ctor hkey hcls hc =>
    refine .ctor hkey hcls ⟨hc.positive, hc.bounded, hc.layout, hc.arity, hc.shared,
      hc.nonzero, hc.aligned, hc.fit, hc.readable, hc.writable, hc.header, hc.count, ?_⟩
    intro j v hj
    obtain ⟨w, hvw, hat⟩ := hc.fields j v hj
    refine ⟨w, ?_, hat⟩
    unfold Gen.fieldWord at hvw ⊢
    by_cases hlt : j < body.ctor.nobj
    · simp only [hlt, ite_true] at hvw ⊢
      rw [heq v (List.mem_of_getElem? hj)]; exact hvw
    · simp only [hlt, ite_false] at hvw ⊢
      exact hvw
  | arr hctor hne k hk cap xs hc hwords =>
    refine .arr hctor hne k hk cap xs hc ?_
    exact listRel_mono hwords (fun v w hmem hvw => arrElemRel_congr hvw (heq v hmem))
  | nat n hbody cap limbs hc hnc => exact .nat n hbody cap limbs hc hnc
where
  listRel_mono {α β : Type} {R S : α → β → Prop} {as : List α} {bs : List β}
      (h : ListRel R as bs) (himp : ∀ a b, a ∈ as → R a b → S a b) : ListRel S as bs := by
    induction h with
    | nil => exact .nil
    | cons hab _ ih =>
      exact .cons (himp _ _ List.mem_cons_self hab)
        (ih (fun a b hm hr => himp a b (List.mem_cons_of_mem _ hm) hr))

end UnifiedLiveCell

/-! ## Unified suspended-parent cursor (constructors and boxed arrays) -/

/-- Kind and progress of a suspended parent frame in `Gen.decArr`. -/
inductive UnifiedCursorKind where
  /-- Constructor parent (`scan = original.ctor.nobj ≤ 254`): `visited` fields
  (`1 ≤ visited ≤ nobj`) have already been dispatched; `nobj - visited` remain at
  indices `visited ..< nobj`. -/
  | ctor (visited : Nat)
  /-- Boxed array parent (`scan = 255 = arrayScan`): `rem` elements
  (`rem < original.fields.length`) remain to be dispatched, backwards from `rem - 1`
  down to `0`. -/
  | arr (rem : Nat)
  deriving Repr, DecidableEq

/-- A suspended parent on `Gen.decArr`'s intrusive pointer-reversal stack. -/
structure UnifiedCursorFrame where
  location : Nat
  address : Word
  cls : Nat
  original : Body
  kind : UnifiedCursorKind

/-- The unvisited abstract field/element tokens owned by a suspended parent. -/
def UnifiedCursorFrame.suffix (f : UnifiedCursorFrame) : List RVal :=
  match f.kind with
  | .ctor visited => f.original.fields.drop visited
  | .arr rem => f.original.fields.take rem

/-- Head address of the suspended parent chain (`0` when empty). -/
def unifiedCursorHead : List UnifiedCursorFrame → Word
  | [] => 0
  | f :: _ => f.address

/-- All pending tokens across a chain of suspended parents. -/
def unifiedCursorTokens (frames : List UnifiedCursorFrame) : List RVal :=
  (frames.map UnifiedCursorFrame.suffix).flatten

/-- Physical memory invariant for one suspended parent in `Gen.decArr`. -/
inductive UnifiedPendingCursor (addresses : AddressMap) (mem : Memory)
    (addr pred : Word) (original : Body) (cls : Nat) : UnifiedCursorKind → Prop where
  | ctor {visited : Nat}
      (hkey : original.ctor.key ≠ .arr)
      (hcls : cls = Gen.classOf original.ctor)
      (hpos : 0 < visited)
      (hle : visited ≤ original.ctor.nobj)
      (hlay : (Gen.layoutOf original.ctor).ok = true)
      (harity : original.fields.length = original.ctor.nobj + original.ctor.nscalar)
      (hscalars : ∀ j value, original.fields[j]? = some value → original.ctor.nobj ≤ j →
        ∃ n, value = .lit (.nat n))
      (haligned : addr.toNat % 8 = 0)
      (hnonzero : addr ≠ 0)
      (hfit : addr.toNat + classBytes cls < 2 ^ 63)
      (haccess : ∀ j < classBytes cls,
        mem.readable (addr + UInt64.ofNat j) = true ∧ mem.writable (addr + UInt64.ofNat j) = true)
      (hscan : loadWord mem .w8 .zero addr = some (UInt64.ofNat original.ctor.nobj))
      (hclsLoad : loadWord mem .w8 .zero (addr + 1) = some (UInt64.ofNat cls))
      (hrem : loadWord mem .w32 .zero (addr + 4) = some (UInt64.ofNat (original.ctor.nobj - visited)))
      (hlink : WordAt mem (addr + 8) pred)
      (hsuffix : ∀ j value, original.fields[j]? = some value → visited ≤ j → j < original.ctor.nobj →
        ∃ word, valueWord addresses value = some word ∧
          WordAt mem (addr + UInt64.ofNat (8 + 8 * j)) word) :
      UnifiedPendingCursor addresses mem addr pred original cls (.ctor visited)
  | arr {rem : Nat}
      (hctor : original.ctor = Fir.arrInfo original.fields.length)
      (hne : 0 < original.fields.length)
      (hlt : rem < original.fields.length)
      (hclsLo : minArrayClass ≤ cls)
      (hclsHi : cls ≤ maxClass)
      (hcapFit : original.fields.length ≤ wordCapOfClass cls)
      (haligned : addr.toNat % 8 = 0)
      (hnonzero : addr ≠ 0)
      (hfit : addr.toNat + classBytes cls < 2 ^ 63)
      (haccess : ∀ j < classBytes cls,
        mem.readable (addr + UInt64.ofNat j) = true ∧ mem.writable (addr + UInt64.ofNat j) = true)
      (hscan : loadWord mem .w8 .zero addr = some (UInt64.ofNat arrayScan))
      (hclsLoad : loadWord mem .w8 .zero (addr + 1) = some (UInt64.ofNat cls))
      (hrem : loadWord mem .w32 .zero (addr + 4) = some (UInt64.ofNat rem))
      (hlink : WordAt mem (addr + 8) pred)
      (hsuffix : ∀ (j : Nat), j < rem →
        ∃ value word, original.fields[j]? = some value ∧ valueWord addresses value = some word ∧
          WordAt mem (addr + UInt64.ofNat (arrayPayloadOffset + 8 * j)) word) :
      UnifiedPendingCursor addresses mem addr pred original cls (.arr rem)

namespace UnifiedPendingCursor

theorem frame {addresses : AddressMap} {m m' : Memory} {t : Nat → Prop}
    {addr pred : Word} {original : Body} {cls : Nat} {kind : UnifiedCursorKind}
    (h : UnifiedPendingCursor addresses m addr pred original cls kind)
    (hf : MemFrame m m' t)
    (hout : ∀ x, addr.toNat ≤ x → x < addr.toNat + classBytes cls → ¬ t x) :
    UnifiedPendingCursor addresses m' addr pred original cls kind := by
  cases h with
  | ctor hkey hcls hpos hle hlay harity hsc hal hnz hfit hacc hscan hcl hrem hlink hsuf =>
    have h16 : 16 ≤ classBytes cls := by
      rw [hcls]; exact (Gen.cellBytesOf_le hlay).1
    have h8f : 8 * (1 + original.fields.length) ≤ classBytes cls := by
      have := (Gen.cellBytesOf_le hlay).2.1
      rw [hcls, harity]
      change _ ≤ Gen.cellBytesOf original.ctor
      omega
    have h4a : (addr + 4).toNat = addr.toNat + 4 := countAddress (by omega)
    have h8a : (addr + 8).toNat = addr.toNat + 8 := by
      simpa using addr_toNat (a := addr) (i := 8) (by omega)
    have h1a : (addr + 1).toNat = addr.toNat + 1 := by
      simpa using addr_toNat (a := addr) (i := 1) (by omega)
    refine .ctor hkey hcls hpos hle hlay harity hsc hal hnz hfit
      (fun j hj => by rw [hf.readable, hf.writable]; exact hacc j hj)
      ?_ ?_ ?_ ?_ ?_
    · exact memFrame_loadWord hf (by simp [Width.bytes]; omega)
        (fun j hj => by
          have : j = 0 := by simp [Width.bytes] at hj; omega
          subst this; simpa using (hacc 0 (by omega)).1)
        (fun x h1 h2 => hout x h1 (by simp [Width.bytes] at h2; omega)) hscan
    · exact memFrame_loadWord hf (by rw [h1a]; simp [Width.bytes]; omega)
        (fun j hj => by
          have : j = 0 := by simp [Width.bytes] at hj; omega
          subst this; simpa using (hacc 1 (by omega)).1)
        (fun x h1 h2 => hout x (by rw [h1a] at h1; omega) (by rw [h1a] at h2; simp [Width.bytes] at h2; omega)) hcl
    · exact memFrame_loadWord hf (by rw [h4a]; simp [Width.bytes]; omega)
        (fun j hj => by
          have hj4 : j < 4 := by simpa [Width.bytes] using hj
          rw [cell_offset4]; exact (hacc (4 + j) (by omega)).1)
        (fun x h1 h2 => hout x (by rw [h4a] at h1; omega) (by rw [h4a] at h2; simp [Width.bytes] at h2; omega)) hrem
    · exact hf.wordAt hlink (by rw [h8a]; omega)
        (fun x h1 h2 => hout x (by rw [h8a] at h1; omega) (by rw [h8a] at h2; omega))
    · intro j v hj hv hlt
      obtain ⟨w, hvw, hat⟩ := hsuf j v hj hv hlt
      have hjlt : j < original.fields.length := (List.getElem?_eq_some_iff.mp hj).1
      have hja : (addr + UInt64.ofNat (8 + 8 * j)).toNat = addr.toNat + (8 + 8 * j) :=
        addr_toNat (by omega)
      exact ⟨w, hvw, hf.wordAt hat (by rw [hja]; omega)
        (fun x h1 h2 => hout x (by rw [hja] at h1; omega) (by rw [hja] at h2; omega))⟩
  | arr hctor hne hlt hclsLo hclsHi hcap hal hnz hfit hacc hscan hcl hrem hlink hsuf =>
    have h24 : 24 ≤ classBytes cls := by
      have := classWords_ge_three hclsLo hclsHi; unfold classBytes; omega
    have hbytes := (arrayBytes_eq_classBytes hclsLo hclsHi).1
    have h4a : (addr + 4).toNat = addr.toNat + 4 := countAddress (by omega)
    have h8a : (addr + 8).toNat = addr.toNat + 8 := by
      simpa using addr_toNat (a := addr) (i := 8) (by omega)
    have h1a : (addr + 1).toNat = addr.toNat + 1 := by
      simpa using addr_toNat (a := addr) (i := 1) (by omega)
    refine .arr hctor hne hlt hclsLo hclsHi hcap hal hnz hfit
      (fun j hj => by rw [hf.readable, hf.writable]; exact hacc j hj)
      ?_ ?_ ?_ ?_ ?_
    · exact memFrame_loadWord hf (by simp [Width.bytes]; omega)
        (fun j hj => by
          have : j = 0 := by simp [Width.bytes] at hj; omega
          subst this; simpa using (hacc 0 (by omega)).1)
        (fun x h1 h2 => hout x h1 (by simp [Width.bytes] at h2; omega)) hscan
    · exact memFrame_loadWord hf (by rw [h1a]; simp [Width.bytes]; omega)
        (fun j hj => by
          have : j = 0 := by simp [Width.bytes] at hj; omega
          subst this; simpa using (hacc 1 (by omega)).1)
        (fun x h1 h2 => hout x (by rw [h1a] at h1; omega) (by rw [h1a] at h2; simp [Width.bytes] at h2; omega)) hcl
    · exact memFrame_loadWord hf (by rw [h4a]; simp [Width.bytes]; omega)
        (fun j hj => by
          have hj4 : j < 4 := by simpa [Width.bytes] using hj
          rw [cell_offset4]; exact (hacc (4 + j) (by omega)).1)
        (fun x h1 h2 => hout x (by rw [h4a] at h1; omega) (by rw [h4a] at h2; simp [Width.bytes] at h2; omega)) hrem
    · exact hf.wordAt hlink (by rw [h8a]; omega)
        (fun x h1 h2 => hout x (by rw [h8a] at h1; omega) (by rw [h8a] at h2; omega))
    · intro j hj
      obtain ⟨v, w, hfj, hvw, hat⟩ := hsuf j hj
      have hja : (addr + UInt64.ofNat (arrayPayloadOffset + 8 * j)).toNat =
          addr.toNat + (arrayPayloadOffset + 8 * j) := addr_toNat (by omega)
      exact ⟨v, w, hfj, hvw, hf.wordAt hat (by rw [hja]; omega)
        (fun x h1 h2 => hout x (by rw [hja] at h1; omega) (by rw [hja] at h2; omega))⟩

end UnifiedPendingCursor

def UnifiedCursorChain (addresses : AddressMap) (heap : Heap nc) (mem : Memory) :
    List UnifiedCursorFrame → Prop
  | [] => True
  | frame :: tail =>
    heap.cell? frame.location = some .dead ∧
    UnifiedPendingCursor addresses mem frame.address (unifiedCursorHead tail)
      frame.original frame.cls frame.kind ∧
    UnifiedCursorChain addresses heap mem tail

/-! ## Reserved slots across allocator steps -/

/-- Every `.reserved` slot of `slots` is still a slot of `slots'`. Allocation and release only
rewrite free, live and pending slots or append new ones, so a reserved slot outlives them. -/
def ReservedKept (slots slots' : List Slot) : Prop :=
  ∀ s ∈ slots, s.kind = .reserved → s ∈ slots'

theorem ReservedKept.refl (slots : List Slot) : ReservedKept slots slots :=
  fun _ hs _ => hs

theorem ReservedKept.trans {s₁ s₂ s₃ : List Slot} (h₁ : ReservedKept s₁ s₂)
    (h₂ : ReservedKept s₂ s₃) : ReservedKept s₁ s₃ :=
  fun s hs hk => h₂ s (h₁ s hs hk) hk

theorem ReservedKept.append (slots extra : List Slot) : ReservedKept slots (slots ++ extra) :=
  fun _ hs _ => List.mem_append_left _ hs

/-- Overwriting a slot that is not reserved keeps every reserved slot. -/
theorem ReservedKept.set {slots : List Slot} {idx : Nat} {s : Slot}
    (hidx : slots[idx]? = some s) (hs : s.kind = .reserved → False) (s' : Slot) :
    ReservedKept slots (slots.set idx s') := by
  intro x hx hk
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hji : j ≠ idx := fun e => by
    subst e
    have := (List.getElem?_eq_getElem hj).symm.trans hidx
    exact hs (Option.some.inj this ▸ hk)
  have hlt : j < (slots.set idx s').length := by simpa using hj
  have : (slots.set idx s')[j]'hlt = slots[j] := List.getElem_set_ne (Ne.symm hji) _
  rw [← this]; exact List.getElem_mem _

/-! ## Unified release invariant and allocator-ready state -/

/-- Cutpoint invariant of `Gen.decArr` over a counted heap containing both
ordinary constructor cells and non-empty boxed array cells. -/
structure UnifiedReleaseInvariant (heap : Heap nc) (addresses : AddressMap) (mem : Memory)
    (external : Nat → Nat) (current : Option RVal) (frames : List UnifiedCursorFrame)
    (context base bump limit : Word) (slots : List Slot) (freeLists : Nat → List Word) : Prop where
  balance : Balance heap external (current.toList ++ unifiedCursorTokens frames)
  fields_live : ∀ location refs body child,
    heap.cell? location = some (.live refs .dyn body) → .loc child ∈ body.fields →
    ∃ childRefs childBody, heap.cell? child = some (.live childRefs .dyn childBody)
  bounds : base.toNat ≤ bump.toNat ∧ bump.toNat ≤ limit.toNat ∧ limit.toNat < 2 ^ 63
  slot_valid : ∀ slot ∈ slots, 1 ≤ slot.cls ∧ slot.cls ≤ maxClass ∧
    slot.address.toNat % 8 = 0 ∧ slot.address ≠ 0 ∧
    base.toNat ≤ slot.address.toNat ∧
    slot.address.toNat + classBytes slot.cls ≤ bump.toNat
  slot_disjoint : ∀ (i j : Nat) (si sj : Slot),
    slots[i]? = some si → slots[j]? = some sj → i ≠ j →
    si.address.toNat + classBytes si.cls ≤ sj.address.toNat ∨
      sj.address.toNat + classBytes sj.cls ≤ si.address.toNat
  slot_accounted : ∀ n, base.toNat ≤ n → n < bump.toNat →
    ∃ slot ∈ slots, slot.address.toNat ≤ n ∧ n < slot.address.toNat + classBytes slot.cls
  slot_live : ∀ slot ∈ slots, ∀ location, slot.kind = .live location →
    ∃ refs body, heap.cell? location = some (.live refs .dyn body) ∧
      addresses location = some slot.address ∧
      UnifiedLiveCell (nc := nc) addresses mem slot.address refs slot.cls body
  placed : ∀ location refs mode body, heap.cell? location = some (.live refs mode body) →
    mode = .dyn ∧ ∃ slot ∈ slots, slot.kind = .live location
  slot_pending : ∀ slot ∈ slots, ∀ location suffix pred,
    slot.kind = .pending location suffix pred → heap.cell? location = some .dead
  cursors : UnifiedCursorChain addresses heap mem frames
  cursor_distinct : (frames.map UnifiedCursorFrame.address).Nodup
  cursors_placed : ∀ earlier frame tail, frames = earlier ++ frame :: tail →
    ∃ slot ∈ slots, slot.address = frame.address ∧ slot.cls = frame.cls ∧
      slot.kind = .pending frame.location frame.suffix (unifiedCursorHead tail)
  pending_exact : ∀ slot ∈ slots, ∀ location suffix pred,
    slot.kind = .pending location suffix pred ↔
      ∃ earlier frame tail, frames = earlier ++ frame :: tail ∧
        frame.location = location ∧ frame.address = slot.address ∧
        slot.cls = frame.cls ∧ frame.suffix = suffix ∧ pred = unifiedCursorHead tail
  free_exact : ∀ slot ∈ slots,
    slot.kind = .free ↔ slot.address ∈ freeLists slot.cls
  free_distinct : ∀ cls, (freeLists cls).Nodup
  free_placed : ∀ cls address, address ∈ freeLists cls →
    ∃ slot ∈ slots, slot.address = address ∧ slot.cls = cls ∧ slot.kind = .free
  free_chains : ∀ cls, FreeChain mem (freeLists cls)
  free_heads : ∀ cls, 1 ≤ cls → cls ≤ maxClass →
    WordAt mem (freeHeadAddress context (UInt64.ofNat cls)) ((freeLists cls).headD 0)
  head_writable : ∀ cls, 1 ≤ cls → cls ≤ maxClass → ∀ j < 8,
    mem.writable (freeHeadAddress context (UInt64.ofNat cls) + UInt64.ofNat j) = true
  context_lower : 40 ≤ context.toNat
  context_fit : context.toNat + 8 * (maxClass + 1) < 2 ^ 63
  context_before : context.toNat + 8 * (maxClass + 1) ≤ base.toNat

/-- Allocator-ready unified counted-heap state (idle release invariant plus
allocator control words and arena permissions). -/
structure UnifiedAllocatorReady (heap : Heap nc) (addresses : AddressMap) (mem : Memory)
    (external : Nat → Nat) (context base bump limit : Word) (slots : List Slot)
    (lists : Nat → List Word) : Prop where
  idle : UnifiedReleaseInvariant heap addresses mem external none []
    context base bump limit slots lists
  bump_aligned : bump.toNat % 8 = 0
  bump_word : WordAt mem (bumpAddress context) bump
  limit_word : WordAt mem (limitAddress context) limit
  bump_writable : ∀ j < 8, mem.writable (bumpAddress context + UInt64.ofNat j) = true
  arena_access : ∀ address : Word, base.toNat ≤ address.toNat → address.toNat < limit.toNat →
    mem.readable address = true ∧ mem.writable address = true

/-! ## Basic slot and cell projections -/

namespace UnifiedReleaseInvariant

variable {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
  {current : Option RVal} {frames : List UnifiedCursorFrame}
  {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}

theorem head_fit (h : UnifiedReleaseInvariant heap addresses mem external current frames
    context base bump limit slots lists) {cls : Nat} (hhi : cls ≤ maxClass) :
    (freeHeadAddress context (UInt64.ofNat cls)).toNat + 8 ≤ 2 ^ 64 := by
  have hcf := h.context_fit
  have hhn := Gen.freeHead_toNat hcf hhi
  omega

theorem slot_bytes_pos (h : UnifiedReleaseInvariant heap addresses mem external current frames
    context base bump limit slots lists) {slot : Slot} (hs : slot ∈ slots) :
    8 ≤ classBytes slot.cls := by
  have h1 := (h.slot_valid slot hs).1
  have hw := classWords_pos h1
  unfold classBytes; omega

theorem slots_eq_of_address (h : UnifiedReleaseInvariant heap addresses mem external current frames
    context base bump limit slots lists) {i j : Nat} {si sj : Slot}
    (hi : slots[i]? = some si) (hj : slots[j]? = some sj) (heq : si.address = sj.address) :
    i = j := by
  by_cases hne : i = j
  · exact hne
  · exfalso
    have hdisj := h.slot_disjoint i j si sj hi hj hne
    have hpi := h.slot_bytes_pos (List.mem_of_getElem? hi)
    have hpj := h.slot_bytes_pos (List.mem_of_getElem? hj)
    rw [heq] at hdisj
    omega

theorem slot_unique_by_address (h : UnifiedReleaseInvariant heap addresses mem external current frames
    context base bump limit slots lists) {s₁ s₂ : Slot}
    (h₁ : s₁ ∈ slots) (h₂ : s₂ ∈ slots) (heq : s₁.address = s₂.address) : s₁ = s₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  have hij := h.slots_eq_of_address (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) heq
  subst hij; rfl

theorem slot_disjoint_of_ne (h : UnifiedReleaseInvariant heap addresses mem external current frames
    context base bump limit slots lists) {s₁ s₂ : Slot}
    (h₁ : s₁ ∈ slots) (h₂ : s₂ ∈ slots) (hne : s₁.address ≠ s₂.address) :
    s₁.address.toNat + classBytes s₁.cls ≤ s₂.address.toNat ∨
      s₂.address.toNat + classBytes s₂.cls ≤ s₁.address.toNat := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  have hij : i ≠ j := fun e => by subst e; exact hne rfl
  exact h.slot_disjoint i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij

/-- Every non-free slot is `Allocated` (in `[base, bump)` and disjoint from all free cells). -/
theorem slot_allocated (h : UnifiedReleaseInvariant heap addresses mem external current frames
    context base bump limit slots lists) {slot : Slot} (hs : slot ∈ slots)
    (hnf : slot.kind ≠ .free) :
    Allocated base bump lists slot.address (classBytes slot.cls) := by
  have hv := h.slot_valid slot hs
  refine ⟨hv.2.2.2.2.1, hv.2.2.2.2.2, ?_⟩
  intro c a ha
  obtain ⟨sf, hsf, rfl, rfl, hfk⟩ := h.free_placed c a ha
  have hne : sf.address ≠ slot.address := fun heq => by
    have := h.slot_unique_by_address hsf hs heq
    subst this; exact hnf hfk
  exact h.slot_disjoint_of_ne hsf hs hne

/-- Look up the slot and `UnifiedLiveCell` of any live location. -/
theorem live_slot (h : UnifiedReleaseInvariant heap addresses mem external current frames
    context base bump limit slots lists) {l refs : Nat} {mode : OMode} {body : Body}
    (hc : heap.cell? l = some (.live refs mode body)) :
    mode = .dyn ∧ ∃ slot ∈ slots, slot.kind = .live l ∧ addresses l = some slot.address ∧
      UnifiedLiveCell (nc := nc) addresses mem slot.address refs slot.cls body := by
  obtain ⟨rfl, slot, hsm, hsk⟩ := h.placed l refs mode body hc
  obtain ⟨refs', body', hc', ha', hcell⟩ := h.slot_live slot hsm l hsk
  rw [hc] at hc'
  cases hc'
  exact ⟨rfl, slot, hsm, hsk, ha', hcell⟩

/-- Look up a live location's `ArrCell` when `body.ctor = Fir.arrInfo m` (then `m = body.fields.length`). -/
theorem live_arr (h : UnifiedReleaseInvariant heap addresses mem external current frames
    context base bump limit slots lists) {l refs m : Nat} {mode : OMode} {body : Body}
    (hc : heap.cell? l = some (.live refs mode body)) (harr : body.ctor = Fir.arrInfo m) :
    mode = .dyn ∧ ∃ slot ∈ slots, slot.kind = .live l ∧ addresses l = some slot.address ∧
      body.ctor = Fir.arrInfo body.fields.length ∧ 0 < body.fields.length ∧
      ∃ k cap xs, SupportedKind k ∧ ArrCell mem slot.address refs slot.cls cap k xs ∧
        ListRel (arrElemRel addresses k) body.fields xs := by
  obtain ⟨rfl, slot, hsm, hsk, ha, hcell⟩ := h.live_slot hc
  cases hcell with
  | ctor hne _ _ => rw [harr] at hne; exact absurd rfl hne
  | arr hctor hne k hk cap xs hac hw =>
    exact ⟨rfl, slot, hsm, hsk, ha, hctor, hne, k, cap, xs, hk, hac, hw⟩
  | nat n hbody _ _ _ _ =>
    subst hbody
    have ht := congrArg Fir.CtorInfo.tag harr
    simp [Own.natBody, Own.natInfo, Fir.arrInfo] at ht

/-- `live_arr` from the reserved key alone, in the default mode (`nc = false`), where no leaf cell
shares the key `.arr` with the arrays. -/
theorem live_arrKey {heap : Heap} (h : UnifiedReleaseInvariant heap addresses mem external current
    frames context base bump limit slots lists) {l refs : Nat} {mode : OMode} {body : Body}
    (hc : heap.cell? l = some (.live refs mode body)) (hkey : body.ctor.key = .arr) :
    mode = .dyn ∧ ∃ slot ∈ slots, slot.kind = .live l ∧ addresses l = some slot.address ∧
      body.ctor = Fir.arrInfo body.fields.length ∧ 0 < body.fields.length ∧
      ∃ k cap xs, SupportedKind k ∧ ArrCell mem slot.address refs slot.cls cap k xs ∧
        ListRel (arrElemRel addresses k) body.fields xs := by
  obtain ⟨rfl, slot, hsm, hsk, ha, hcell⟩ := h.live_slot hc
  cases hcell with
  | ctor hne _ _ => exact absurd hkey hne
  | arr hctor hne k hk cap xs hac hw =>
    exact ⟨rfl, slot, hsm, hsk, ha, hctor, hne, k, cap, xs, hk, hac, hw⟩
  | nat _ _ _ _ _ hnc => cases hnc

/-- Look up a live location's `Gen.LiveCell` when `body.ctor.key ≠ .arr`. -/
theorem live_ctor (h : UnifiedReleaseInvariant heap addresses mem external current frames
    context base bump limit slots lists) {l refs : Nat} {mode : OMode} {body : Body}
    (hc : heap.cell? l = some (.live refs mode body)) (hkey : body.ctor.key ≠ .arr) :
    mode = .dyn ∧ ∃ slot ∈ slots, slot.kind = .live l ∧ addresses l = some slot.address ∧
      slot.cls = Gen.classOf body.ctor ∧ Gen.LiveCell addresses mem slot.address refs body := by
  obtain ⟨rfl, slot, hsm, hsk, ha, hcell⟩ := h.live_slot hc
  cases hcell with
  | ctor _ hcls hgc => exact ⟨rfl, slot, hsm, hsk, ha, hcls, hgc⟩
  | arr hctor _ _ _ _ _ _ _ =>
    rw [hctor] at hkey
    exact absurd rfl hkey
  | nat n hbody _ _ _ _ =>
    subst hbody
    exact absurd rfl hkey

/-- Look up a live location's leaf cell when `body.ctor = Own.natInfo`. -/
theorem live_nat (h : UnifiedReleaseInvariant heap addresses mem external current frames
    context base bump limit slots lists) {l refs : Nat} {mode : OMode} {body : Body}
    (hc : heap.cell? l = some (.live refs mode body)) (hnat : body.ctor = Own.natInfo) :
    mode = .dyn ∧ ∃ slot ∈ slots, slot.kind = .live l ∧ addresses l = some slot.address ∧
      ∃ n cap limbs, body = Own.natBody n ∧
        NatCells.NatLeafCell mem slot.address refs slot.cls cap limbs n ∧ nc = true := by
  obtain ⟨rfl, slot, hsm, hsk, ha, hcell⟩ := h.live_slot hc
  cases hcell with
  | ctor hne _ _ => rw [hnat] at hne; exact absurd rfl hne
  | arr hctor _ _ _ _ _ _ _ =>
    have ht := congrArg Fir.CtorInfo.tag (hnat.symm.trans hctor)
    simp [Own.natInfo, Fir.arrInfo] at ht
  | nat n hbody cap limbs hlc hnc => exact ⟨rfl, slot, hsm, hsk, ha, n, cap, limbs, hbody, hlc, hnc⟩

/-- Different live locations have disjoint physical slots. -/
theorem live_disjoint (h : UnifiedReleaseInvariant heap addresses mem external current frames
    context base bump limit slots lists) {s₁ s₂ : Slot} {l₁ l₂ : Nat}
    (h₁ : s₁ ∈ slots) (h₂ : s₂ ∈ slots)
    (hk₁ : s₁.kind = .live l₁) (hk₂ : s₂.kind = .live l₂) (hne : l₁ ≠ l₂) :
    s₁.address.toNat + classBytes s₁.cls ≤ s₂.address.toNat ∨
      s₂.address.toNat + classBytes s₂.cls ≤ s₁.address.toNat := by
  have ha : s₁.address ≠ s₂.address := fun heq => by
    have := h.slot_unique_by_address h₁ h₂ heq
    subst this; rw [hk₁] at hk₂; cases hk₂; exact hne rfl
  exact h.slot_disjoint_of_ne h₁ h₂ ha

end UnifiedReleaseInvariant

/-! ## Projections to `ArrayAllocator` and embeddings from `Gen.AllocatorReady` -/

/-- Every `UnifiedAllocatorReady` state directly provides an `ArrayAllocator`,
connecting to all certified array runtime proofs in `Ops*.lean`. -/
theorem UnifiedAllocatorReady.toArrayAllocator
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists) :
    ArrayAllocator mem context base bump limit lists where
  context_lower := h.idle.context_lower
  context_fit := h.idle.context_fit
  context_before := h.idle.context_before
  base_le_bump := h.idle.bounds.1
  bump_le_limit := h.idle.bounds.2.1
  limit_fit := h.idle.bounds.2.2
  bump_aligned := h.bump_aligned
  bump_word := h.bump_word
  limit_word := h.limit_word
  bump_writable := h.bump_writable
  arena_access := h.arena_access
  free_heads := h.idle.free_heads
  head_writable := h.idle.head_writable
  free_chains := h.idle.free_chains
  free_distinct := h.idle.free_distinct
  free_cls_pos := fun c a ha => by
    obtain ⟨s, hs, _, rfl, _⟩ := h.idle.free_placed c a ha
    exact ⟨(h.idle.slot_valid s hs).1, (h.idle.slot_valid s hs).2.1⟩
  free_in_arena := fun c a ha => by
    obtain ⟨s, hs, rfl, rfl, _⟩ := h.idle.free_placed c a ha
    have hv := h.idle.slot_valid s hs
    exact ⟨hv.2.2.2.2.1, hv.2.2.2.2.2, hv.2.2.1, hv.2.2.2.1⟩
  free_disjoint := fun c₁ c₂ a₁ a₂ h₁ h₂ => by
    obtain ⟨s₁, hs₁, rfl, rfl, _⟩ := h.idle.free_placed c₁ a₁ h₁
    obtain ⟨s₂, hs₂, rfl, rfl, _⟩ := h.idle.free_placed c₂ a₂ h₂
    by_cases heq : s₁.address = s₂.address
    · have hs := h.idle.slot_unique_by_address hs₁ hs₂ heq
      subst hs; exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (h.idle.slot_disjoint_of_ne hs₁ hs₂ heq)

/-- Reconstructing `UnifiedAllocatorReady` after any `ProtectedFrame` preserving
the idle release invariant (such as `Gen.decArr` or `Procs.inc`). -/
theorem UnifiedAllocatorReady.after_protected
    {heap heap' : Heap nc} {addresses : AddressMap} {mem mem' : Memory}
    {external external' : Nat → Nat} {context base bump limit : Word}
    {slots slots' : List Slot} {lists lists' : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists)
    (hf : ProtectedFrame mem mem' context base bump)
    (idle' : UnifiedReleaseInvariant heap' addresses mem' external' none []
      context base bump limit slots' lists') :
    UnifiedAllocatorReady heap' addresses mem' external' context base bump limit slots' lists' where
  idle := idle'
  bump_aligned := h.bump_aligned
  bump_word := by
    have hcl := h.idle.context_lower
    have hcb := h.idle.context_before
    have hcf := h.idle.context_fit
    have hba : (bumpAddress context).toNat = context.toNat - 40 := by
      simpa [bumpAddress] using h.toArrayAllocator.bump_toNat
    exact hf.word h.bump_word
      (fun j hj => Or.inl (by rw [addr_toNat (by omega), hba]; omega))
      (fun j hj => Or.inl (by rw [addr_toNat (by omega), hba]; omega))
  limit_word := by
    have hcl := h.idle.context_lower
    have hcb := h.idle.context_before
    have hcf := h.idle.context_fit
    have hla : (limitAddress context).toNat = context.toNat - 32 := by
      simpa [limitAddress] using h.toArrayAllocator.limit_toNat
    exact hf.word h.limit_word
      (fun j hj => Or.inl (by rw [addr_toNat (by omega), hla]; omega))
      (fun j hj => Or.inl (by rw [addr_toNat (by omega), hla]; omega))
  bump_writable := fun j hj => by rw [hf.writable]; exact h.bump_writable j hj
  arena_access := fun a ha1 ha2 => by rw [hf.readable, hf.writable]; exact h.arena_access a ha1 ha2

/-- Any array-free `Gen.AllocatorReady maxClass` state (in particular the freshly
initialized empty heap from `cx_init`) embeds directly into `UnifiedAllocatorReady`. -/
theorem _root_.IxCC.Rt.Rc.Gen.AllocatorReady.toUnified
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : Gen.AllocatorReady maxClass heap addresses mem external context base bump limit slots lists)
    (hnoArr : ∀ l rc m b, heap.cell? l = some (.live rc m b) → b.ctor.key ≠ .arr) :
    UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists where
  idle := {
    balance := by simpa [unifiedCursorTokens, Procs.cursorTokens, Procs.flattenPending] using h.idle.balance
    fields_live := h.idle.live.fields_live
    bounds := h.idle.partition.bounds
    slot_valid := fun s hs => by
      have hv := h.idle.partition.valid s hs
      have hcb := h.context_before
      have hcl := h.context_lower
      have hnz : s.address ≠ 0 := fun hz => by
        rw [hz] at hv
        simp only [UInt64.toNat_zero] at hv
        unfold maxClass at hcb; omega
      exact ⟨hv.1, hv.2.1, hv.2.2.1, hnz, hv.2.2.2.1, hv.2.2.2.2.1⟩
    slot_disjoint := h.idle.partition.disjoint
    slot_accounted := h.idle.partition.accounted
    slot_live := fun s hs l hk => by
      obtain ⟨refs, body, hc, ha, hcls⟩ := h.idle.partition.live s hs l hk
      obtain ⟨_, a', ha', hlc⟩ := h.idle.live.cell l refs .dyn body hc
      rw [ha] at ha'; cases ha'
      exact ⟨refs, body, hc, ha, .ctor (hnoArr l refs .dyn body hc) hcls hlc⟩
    placed := fun l refs m body hc => by
      obtain ⟨rfl, _⟩ := h.idle.live.cell l refs m body hc
      exact ⟨rfl, h.idle.partition.placed l refs body hc⟩
    slot_pending := h.idle.partition.pending
    cursors := trivial
    cursor_distinct := List.nodup_nil
    cursors_placed := fun _ _ _ heq => by simp at heq
    pending_exact := fun s hs l suf pred => by
      constructor
      · intro hk
        obtain ⟨_, _, _, heq, _⟩ := (h.idle.pending_exact s hs l suf pred).mp hk
        simp at heq
      · rintro ⟨_, _, _, heq, _⟩; simp at heq
    free_exact := h.idle.free_exact
    free_distinct := h.idle.free_distinct
    free_placed := h.idle.free_placed
    free_chains := h.idle.free_chains
    free_heads := h.idle.free_heads
    head_writable := h.idle.head_writable
    context_lower := h.context_lower
    context_fit := h.idle.context_fit
    context_before := h.context_before
  }
  bump_aligned := h.bump_aligned
  bump_word := h.bump_word
  limit_word := h.limit_word
  bump_writable := h.bump_writable
  arena_access := h.arena_access

/-- Updating `external` to a pointwise-equal function preserves `UnifiedAllocatorReady`. -/
theorem UnifiedAllocatorReady.congr_external
    {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external external' : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady heap addresses mem external context base bump limit slots lists)
    (heq : external = external') :
    UnifiedAllocatorReady heap addresses mem external' context base bump limit slots lists :=
  heq ▸ h

/-- Writing into a memory region outside `AllocBytes` and every other slot
preserves all other live cells, free chains, and allocator metadata. -/
theorem UnifiedReleaseInvariant.freeChains_frame
    {heap : Heap nc} {addresses : AddressMap} {mem m' : Memory} {external : Nat → Nat}
    {current : Option RVal} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external current frames
      context base bump limit slots lists)
    {t : Nat → Prop} (hf : MemFrame mem m' t)
    (hout : ∀ s ∈ slots, s.kind = .free → ∀ k, s.address.toNat ≤ k → k < s.address.toNat + 8 → ¬ t k) :
    ∀ cls, FreeChain m' (lists cls) := by
  intro cls
  exact hf.freeChain (lists cls) (h.free_chains cls) (fun a ha => by
    obtain ⟨s, hs, rfl, rfl, hfk⟩ := h.free_placed cls a ha
    have hv := h.slot_valid s hs
    have h8 := h.slot_bytes_pos hs
    have hlf := h.bounds.2.2
    have hbl := h.bounds.2.1
    exact ⟨by omega, hout s hs hfk⟩)

theorem UnifiedReleaseInvariant.freeHeads_frame
    {heap : Heap nc} {addresses : AddressMap} {mem m' : Memory} {external : Nat → Nat}
    {current : Option RVal} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant heap addresses mem external current frames
      context base bump limit slots lists)
    {t : Nat → Prop} (hf : MemFrame mem m' t)
    (hout : ∀ k, context.toNat + 8 ≤ k → k < context.toNat + 8 * (maxClass + 1) → ¬ t k) :
    ∀ cls, 1 ≤ cls → cls ≤ maxClass →
      WordAt m' (freeHeadAddress context (UInt64.ofNat cls)) ((lists cls).headD 0) := by
  intro cls hc1 hc2
  have hhn := Gen.freeHead_toNat h.context_fit hc2
  have hcf := h.context_fit
  exact hf.wordAt (h.free_heads cls hc1 hc2) (by omega)
    (fun k h1 h2 => hout k (by rw [hhn] at h1; omega) (by rw [hhn] at h2; omega))

theorem UnifiedCursorChain.frame {addresses : AddressMap} {heap : Heap nc} {m m' : Memory}
    {t : Nat → Prop} {frames : List UnifiedCursorFrame}
    (hc : UnifiedCursorChain addresses heap m frames)
    (hf : MemFrame m m' t)
    (hout : ∀ f ∈ frames, ∀ k, f.address.toNat ≤ k → k < f.address.toNat + classBytes f.cls → ¬ t k) :
    UnifiedCursorChain addresses heap m' frames := by
  induction frames with
  | nil => trivial
  | cons f tail ih =>
    obtain ⟨hdead, hcur, htail⟩ := hc
    exact ⟨hdead, hcur.frame hf (hout f List.mem_cons_self),
      ih htail (fun g hg => hout g (List.mem_cons_of_mem _ hg))⟩

/-! ## Live Cell Header Tag Preservation (`LiveTagPreserved`) -/

/-- Every cell that remains live in `heap'` keeps its 16-bit header tag word at `addr + 2`. -/
def LiveTagPreserved (heap' : Heap nc) (addresses : AddressMap) (mem mem' : Memory) : Prop :=
  ∀ l refs mode body addr,
    heap'.cell? l = some (.live refs mode body) →
    addresses l = some addr →
    loadWord mem' .w16 .zero (addr + 2) = loadWord mem .w16 .zero (addr + 2)

theorem LiveTagPreserved.refl (heap : Heap nc) (addresses : AddressMap) (mem : Memory) :
    LiveTagPreserved heap addresses mem mem :=
  fun _ _ _ _ _ _ _ => rfl

theorem memFrame_loadTag_eq {mem mem' : Memory} {t : Nat → Prop} (hf : MemFrame mem mem' t)
    {addr : Word} (hfit : addr.toNat + 4 ≤ 2 ^ 64)
    (hout : ∀ x, addr.toNat + 2 ≤ x → x < addr.toNat + 4 → ¬ t x) :
    loadWord mem' .w16 .zero (addr + 2) = loadWord mem .w16 .zero (addr + 2) := by
  have h2 : (addr + 2).toNat = addr.toNat + 2 := by
    simpa using addr_toNat (a := addr) (i := 2) (by omega)
  unfold loadWord Memory.read?
  rw [hf.readable]
  by_cases hr : Memory.rangeAllowed mem.readable (addr + 2) X86.Width.w16.bytes = true
  · simp only [hr, ↓reduceIte]
    congr 1
    simp only [X86.Memory.read]
    apply X86.Memory.readLittle_congr
    intro i hi
    have hi2 : i < 2 := by simpa [X86.Width.bytes] using hi
    have hia : (addr + 2 + UInt64.ofNat i).toNat = addr.toNat + 2 + i := by
      rw [addr_toNat (by rw [h2]; omega), h2]
    exact hf.bytes _ (hout _ (by rw [hia]; omega) (by rw [hia]; omega))
  · simp only [hr, Bool.false_eq_true, ↓reduceIte]

theorem releaseOne_live_of_live {H H' : Heap nc} {v : RVal} {ps ps' : List RVal}
    (hr : releaseOne H v ps = some (H', ps')) {l refs mode body}
    (hc' : H'.cell? l = some (.live refs mode body)) :
    ∃ r0, H.cell? l = some (.live r0 mode body) := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [releaseOne, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr; exact ⟨refs, hc'⟩
  | loc k =>
    cases hck : H.cell? k with
    | none => simp [releaseOne, hck] at hr
    | some c =>
      cases c with
      | dead => simp [releaseOne, hck] at hr
      | live rc m bd =>
        cases m with
        | static =>
          simp only [releaseOne, hck, Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, _⟩ := hr; exact ⟨refs, hc'⟩
        | dyn =>
          cases rc with
          | zero => simp [releaseOne, hck] at hr
          | succ rc =>
            have hk : k < H.size := (Array.getElem?_eq_some_iff.mp hck).1
            cases rc with
            | zero =>
              simp only [releaseOne, hck, Option.some.injEq, Prod.mk.injEq] at hr
              obtain ⟨rfl, _⟩ := hr
              rw [Own.Rc.setCell_cell H k .dead hk l] at hc'
              split at hc'
              · cases hc'
              · exact ⟨refs, hc'⟩
            | succ rc =>
              simp only [releaseOne, hck, Option.some.injEq, Prod.mk.injEq] at hr
              obtain ⟨rfl, _⟩ := hr
              rw [Own.Rc.setCell_cell H k (.live (rc + 1) .dyn bd) hk l] at hc'
              split at hc'
              · rename_i heq; subst heq; cases hc'; exact ⟨rc + 2, hck⟩
              · exact ⟨refs, hc'⟩

theorem dropAll_live_of_live : ∀ {H H' : Heap nc} {ps : List RVal},
    dropAll H ps = some H' → ∀ {l refs mode body},
    H'.cell? l = some (.live refs mode body) →
    ∃ r0, H.cell? l = some (.live r0 mode body) := by
  intro H H' ps hd
  match ps with
  | [] =>
    simp only [dropAll, Option.some.injEq] at hd; subst hd
    intro _ refs _ _ hc; exact ⟨refs, hc⟩
  | v :: rest =>
    rw [dropAll] at hd
    cases hr : releaseOne H v rest with
    | none => rw [hr] at hd; cases hd
    | some p =>
      rw [hr] at hd
      intro l refs mode body hc'
      obtain ⟨r1, hc1⟩ := dropAll_live_of_live hd hc'
      exact releaseOne_live_of_live hr hc1
termination_by H _ ps => (Own.Rc.mass H, ps.length)
decreasing_by exact Own.Rc.releaseOne_decreases hr

theorem LiveTagPreserved.trans_drop {H₁ H₂ : Heap nc} {addresses : AddressMap} {m0 m1 m2 : Memory}
    (hlive : ∀ l refs mode body, H₂.cell? l = some (.live refs mode body) →
      ∃ r0, H₁.cell? l = some (.live r0 mode body))
    (h1 : LiveTagPreserved H₁ addresses m0 m1)
    (h2 : LiveTagPreserved H₂ addresses m1 m2) :
    LiveTagPreserved H₂ addresses m0 m2 := by
  intro l refs mode body addr hc2 ha
  obtain ⟨r0, hc1⟩ := hlive l refs mode body hc2
  exact (h2 l refs mode body addr hc2 ha).trans (h1 l r0 mode body addr hc1 ha)

theorem LiveTagPreserved.of_setCell_dead {H : Heap nc} {addresses : AddressMap} {mem mem' : Memory}
    {external : Nat → Nat} {current : Option RVal} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant H addresses mem external current frames
      context base bump limit slots lists)
    {l0 : Nat} (hl0 : l0 < H.size) {t : Nat → Prop} (hf : MemFrame mem mem' t)
    (hout : ∀ s ∈ slots, ∀ loc, s.kind = .live loc → loc ≠ l0 →
      ∀ x, s.address.toNat + 2 ≤ x → x < s.address.toNat + 4 → ¬ t x) :
    LiveTagPreserved (setCell H l0 .dead) addresses mem mem' := by
  intro l refs mode body addr hc' ha
  rw [Own.Rc.setCell_cell H l0 .dead hl0 l] at hc'
  by_cases hne : l0 = l
  · simp [hne] at hc'
  · rw [ite_eq_right hne] at hc'
    obtain ⟨_, s, hsm, hsk, hsa, hcell⟩ := h.live_slot hc'
    rw [hsa] at ha; cases ha
    have hfit : s.address.toNat + 4 ≤ 2 ^ 64 := by
      have := hcell.fit; have := hcell.classBytes_ge_16; omega
    exact memFrame_loadTag_eq hf hfit (hout s hsm l hsk (Ne.symm hne))

theorem LiveTagPreserved.of_same_live {H H' : Heap nc} {addresses : AddressMap} {mem mem' : Memory}
    {external : Nat → Nat} {current : Option RVal} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedReleaseInvariant H addresses mem external current frames
      context base bump limit slots lists)
    (hlive : ∀ l refs mode body, H'.cell? l = some (.live refs mode body) →
      ∃ r0 m0 b0, H.cell? l = some (.live r0 m0 b0))
    {t : Nat → Prop} (hf : MemFrame mem mem' t)
    (hout : ∀ s ∈ slots, ∀ loc, s.kind = .live loc →
      ∀ x, s.address.toNat + 2 ≤ x → x < s.address.toNat + 4 → ¬ t x) :
    LiveTagPreserved H' addresses mem mem' := by
  intro l refs mode body addr hc' ha
  obtain ⟨r0, m0, b0, hc0⟩ := hlive l refs mode body hc'
  obtain ⟨_, s, hsm, hsk, hsa, hcell⟩ := h.live_slot hc0
  rw [hsa] at ha; cases ha
  have hfit : s.address.toNat + 4 ≤ 2 ^ 64 := by
    have := hcell.fit; have := hcell.classBytes_ge_16; omega
  exact memFrame_loadTag_eq hf hfit (hout s hsm l hsk)

end IxCC.Rt.Rc.Array
