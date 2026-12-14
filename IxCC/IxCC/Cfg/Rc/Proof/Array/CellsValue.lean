import IxCC.Rt.NatCells.LowerRaw
import IxCC.Cfg.Rc.Proof.Physical.Bridge.RawSlots
import IxCC.Rt.Rc.Array.Proof.UnifiedHeap
import IxCC.Rt.BigNat.LeafCell
import IxCC.Own.Proof.Heap
import IxCC.Fir.Proof.Shape
import IxCC.Own.Plain.Semantics

/-! # Values of the cell layout (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Under `Own.Heap true` a natural has three machine forms in the cell layout
(`Rt.NatCells.LowerRaw`):

* the immediate `2n + 1` of a literal `.lit (.nat n)` below `2^63`;
* the address of a counted leaf cell (`BigNat.NatLeafCell`) of a `.loc` holding `natBody n`, a
  live cell of the owned heap (`UnifiedReleaseInvariant`);
* the address of a static leaf cell (`StaticNatCell`) of a literal `.lit (.nat n)` from `2^63`
  on. Such a cell is outside the owned heap: its count word is the immortal count, so no
  increment, release or allocation writes it, and nothing in the source heap stands for it.

`CellWord` relates a value to its word: `valueWord` for the first two forms, membership in a
static set `S` (an address and the natural its cell holds) for the third. `StaticNatCells mem S`
is the memory side of `S`, kept by every step that does not touch the static cells' bytes
(`StaticNatCells.frame`). `NatCellView` is what code reads of either kind of cell, and `NatRep`
the one form the code lemmas consume.

The second part is the static analysis of operands known to be immediates (`Rt.NatCells.argKnown`,
`immResult`, `immVarsOf`) against the source semantics at `Heap true` (`Own.Plain.evalPrim`). The
code of the tag test and of untagging is in `IxCC.Cfg.Rc.Proof.Array.CellsCode`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array (UnifiedReleaseInvariant UnifiedCursorFrame elemAddr Elems ValAt MemFrame
  ElemKind)
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)

/-! ## Static leaf cells -/

/-- **A static leaf cell of the natural `n` at `addr`**: a `.packed .w64` array cell whose count
word is the immortal count (`Rt.immortalRc`, negative as a 32-bit count, so the increment and
release procedures leave it alone), whose size word and limbs are `limbs`, canonical and denoting
`n ≥ 2^63`. The size class is not constrained: a cell made static in the arena and a read-only
cell of class `0` are both static leaf cells. -/
structure StaticNatCell (mem : Memory) (addr : Word) (limbs : List Word) (n : Nat) : Prop where
  aligned : addr.toNat % 8 = 0
  nonzero : addr ≠ 0
  fit : addr.toNat + (Rc.Array.arrayPayloadOffset + 8 * limbs.length) < 2 ^ 63
  count : ValAt mem (addr + 4) .w32 (UInt64.ofNat Rt.immortalRc)
  size_word : WordAt mem (addr + 8) (UInt64.ofNat limbs.length)
  elems : Elems mem addr (.packed .w64) limbs
  wf : IxCC.BigNat.WF limbs.toArray
  val : IxCC.BigNat.toNat limbs.toArray = n
  ge : Own.natCellMin ≤ n
  /-- The whole header word: scan `0`, the limb cells' tag, any size class, and the immortal count
  (the count half is `count`). -/
  header_word : ∃ cls, cls < 256 ∧
    WordAt mem addr (IxCC.Rt.header 0 cls IxCC.Rt.bigNatTag IxCC.Rt.immortalRc)
  /-- The capacity word at `+16`, at least the size. -/
  cap_word : ∃ cap : Word, limbs.length ≤ cap.toNat ∧ WordAt mem (addr + 16) cap

/-- Static leaf cells by address, with the natural each holds. -/
abbrev StaticSet := Word → Nat → Prop

/-- `S` with the static cell of `n` at `a` added. -/
def StaticSet.insert (S : StaticSet) (a : Word) (n : Nat) : StaticSet :=
  fun a' n' => (a' = a ∧ n' = n) ∨ S a' n'

/-- **The memory side of a static set**: every address of `S` holds a static leaf cell of its
natural. -/
def StaticNatCells (mem : Memory) (S : StaticSet) : Prop :=
  ∀ a n, S a n → ∃ limbs, StaticNatCell mem a limbs n

/-- **A value's word in the cell layout**: `valueWord` (an immediate, or the address of an owned
cell), or for a literal from `2^63` on the address of a static leaf cell of it in `S`. -/
def CellWord (addresses : AddressMap) (S : StaticSet) (v : Own.RVal) (w : Word) : Prop :=
  valueWord addresses v = some w ∨ ∃ n, v = .lit (.nat n) ∧ Own.natCellMin ≤ n ∧ S w n

theorem CellWord.of_valueWord {addresses : AddressMap} {S : StaticSet} {v : Own.RVal} {w : Word}
    (h : valueWord addresses v = some w) : CellWord addresses S v w := .inl h

theorem CellWord.mono {addresses : AddressMap} {S S' : StaticSet} (hS : ∀ a n, S a n → S' a n)
    {v : Own.RVal} {w : Word} (h : CellWord addresses S v w) : CellWord addresses S' v w := by
  rcases h with h | ⟨n, hv, hge, hs⟩
  · exact .inl h
  · exact .inr ⟨n, hv, hge, hS _ _ hs⟩

/-- **What code reads of a natural's leaf cell**, counted or static: an even address, the size
word at `+8`, and the canonical limbs from `+24` on. -/
structure NatCellView (mem : Memory) (addr : Word) (limbs : List Word) (n : Nat) : Prop where
  even : addr &&& 1 = 0
  size : Lir.loadWord mem .w64 .zero (addr + 8) = some (UInt64.ofNat limbs.length)
  elems : ∀ (j : Nat) (hj : j < limbs.length),
    Lir.loadWord mem .w64 .zero (elemAddr addr (.packed .w64) j) = some limbs[j]
  small : limbs.length < 2 ^ 63
  wf : IxCC.BigNat.WF limbs.toArray
  val : IxCC.BigNat.toNat limbs.toArray = n
  ge : Own.natCellMin ≤ n

/-- **The word `w` of the natural `n`**, as code sees it: the immediate below `2^63`, the address
of a leaf cell from `2^63` on. -/
def NatRep (mem : Memory) (n : Nat) (w : Word) : Prop :=
  (n < 2 ^ 63 ∧ w = UInt64.ofNat (2 * n + 1)) ∨ (2 ^ 63 ≤ n ∧ ∃ limbs, NatCellView mem w limbs n)

theorem even_of_aligned {a : Word} (h : a.toNat % 8 = 0) : a &&& 1 = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, show (UInt64.toNat 1) = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (0 : Word).toNat = 0 from rfl]
  omega

theorem NatLeafCell.view {mem : Memory} {addr : Word} {refs cls cap n : Nat} {limbs : List Word}
    (h : IxCC.Rt.BigNat.NatLeafCell mem addr refs cls cap limbs n) :
    NatCellView mem addr limbs n where
  even := h.even
  size := h.cell.shell.size_load
  elems _ hj := h.cell.elem_load hj
  small := Nat.lt_of_le_of_lt h.cell.shell.size_le h.cell.shell.cap_lt
  wf := h.wf
  val := h.val
  ge := h.ge

theorem StaticNatCell.view {mem : Memory} {addr : Word} {limbs : List Word} {n : Nat}
    (h : StaticNatCell mem addr limbs n) : NatCellView mem addr limbs n where
  even := even_of_aligned h.aligned
  size := Rc.Array.wordAt_load64 h.size_word
  elems j hj := (h.elems j hj).load (UInt64.toNat_lt _)
  small := by have := h.fit; unfold Rc.Array.arrayPayloadOffset at this; omega
  wf := h.wf
  val := h.val
  ge := h.ge

/-- A static leaf cell none of whose bytes a memory change touches. -/
theorem StaticNatCell.frame {mem mem' : Memory} {t : Nat → Prop} {addr : Word}
    {limbs : List Word} {n : Nat} (h : StaticNatCell mem addr limbs n) (hf : MemFrame mem mem' t)
    (hout : ∀ k, addr.toNat ≤ k →
      k < addr.toNat + (Rc.Array.arrayPayloadOffset + 8 * limbs.length) →
      ¬ t k) :
    StaticNatCell mem' addr limbs n := by
  have hfit := h.fit
  unfold Rc.Array.arrayPayloadOffset at hfit hout
  have h4 : (addr + 4).toNat = addr.toNat + 4 := addr_toNat (i := 4) (by omega)
  have h8 : (addr + 8).toNat = addr.toNat + 8 := addr_toNat (i := 8) (by omega)
  have h16 : (addr + 16).toNat = addr.toNat + 16 := addr_toNat (i := 16) (by omega)
  refine ⟨h.aligned, h.nonzero, h.fit, ?_, ?_, ?_, h.wf, h.val, h.ge, ?_, ?_⟩
  · exact hf.valAt h.count (by rw [h4]; simp [X86.Width.bytes]; omega)
      (fun k h1 h2 => hout k (by omega) (by rw [h4] at h1 h2; simp [X86.Width.bytes] at h2; omega))
  · exact (hf.valAt (ValAt.of_wordAt h.size_word) (by rw [h8]; simp [X86.Width.bytes]; omega)
      (fun k h1 h2 => hout k (by omega) (by
        rw [h8] at h1 h2; simp [X86.Width.bytes] at h2
        have : 1 ≤ limbs.length ∨ limbs.length = 0 := by omega
        omega))).toWordAt
  · intro j hj
    have hkb : (ElemKind.packed .w64).bytes = 8 := rfl
    have hj' : (elemAddr addr (.packed .w64) j).toNat = addr.toNat + (24 + 8 * j) := by
      unfold elemAddr Rc.Array.arrayPayloadOffset
      rw [hkb]
      exact addr_toNat (by omega)
    have hb : (ElemKind.packed .w64).width = .w64 := rfl
    have hv := h.elems j hj
    rw [hb] at hv ⊢
    exact hf.valAt hv (by rw [hj']; simp [X86.Width.bytes]; omega)
      (fun k h1 h2 => hout k (by omega) (by rw [hj'] at h1 h2; simp [X86.Width.bytes] at h2; omega))
  · obtain ⟨cls, hcls, hw⟩ := h.header_word
    exact ⟨cls, hcls, (hf.valAt (ValAt.of_wordAt hw) (by simp [X86.Width.bytes]; omega)
      (fun k h1 h2 => hout k h1 (by simp [X86.Width.bytes] at h2; omega))).toWordAt⟩
  · obtain ⟨cap, hle, hw⟩ := h.cap_word
    exact ⟨cap, hle, (hf.valAt (ValAt.of_wordAt hw) (by rw [h16]; simp [X86.Width.bytes]; omega)
      (fun k h1 h2 => hout k (by omega) (by
        rw [h16] at h1 h2; simp [X86.Width.bytes] at h2; omega))).toWordAt⟩

/-- A static leaf cell reads back as its natural (`Rt.readbackNatWord`, the `Nat` case of
`Rt.readbackBig`). -/
theorem StaticNatCell.readbackNatWord {mem : Memory} {addr : Word} {limbs : List Word} {n : Nat}
    (h : StaticNatCell mem addr limbs n) : IxCC.Rt.readbackNatWord mem addr = some n := by
  obtain ⟨cls, hcls, hhw⟩ := h.header_word
  obtain ⟨cap, hle, hcw⟩ := h.cap_word
  have hfit := h.fit
  unfold Rc.Array.arrayPayloadOffset at hfit
  have hev : (addr &&& 1 == 1) = false := by rw [even_of_aligned h.aligned]; rfl
  have hsz : (UInt64.ofNat limbs.length).toNat = limbs.length := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hpay : IxCC.Rt.Rc.Array.ArrayPayload mem addr (.limbs limbs) := fun j hj =>
    ValAt.toWordAt (h.elems j hj)
  have htag : IxCC.Rt.bigNatTag < 65536 := by unfold IxCC.Rt.bigNatTag; omega
  have hrc : IxCC.Rt.immortalRc < 2 ^ 32 := by unfold IxCC.Rt.immortalRc; omega
  have hlimb : IxCC.Rt.Readback.readbackLimbArray mem addr = some limbs.toArray := by
    unfold IxCC.Rt.Readback.readbackLimbArray
    have r0 : mem.read64? addr = .ok (IxCC.Rt.header 0 cls IxCC.Rt.bigNatTag IxCC.Rt.immortalRc) :=
      hhw.read64
    have r8 : mem.read64? (addr + 8) = .ok (UInt64.ofNat limbs.length) := h.size_word.read64
    have r16 : mem.read64? (addr + 16) = .ok cap := hcw.read64
    rw [hev, ite_eq_right (fun h => absurd h Bool.false_ne_true), r0, r8, r16]
    have hs0 := IxCC.Rt.Rc.header_scan (scan := 0) (by omega) hcls htag hrc
    have ht0 := IxCC.Rt.Rc.header_tag (scan := 0) (by omega) hcls htag hrc
    simp only [hs0, ht0, hsz, decide_eq_true hle, IxCC.Rt.Readback.readWordsRange_of_limbs hpay,
      Option.map_some]
    simp only [IxCC.Rt.Rc.Array.ArrayKind.scan, IxCC.Rt.Rc.Array.ArrayKind.tag, IxCC.Rt.bigNatTag,
      IxCC.X86.ELFRodata.tagLimbArray]
    rfl
  rw [IxCC.Rt.BigNat.readbackNatWord_eq_readbackBigNat]
  unfold IxCC.Rt.Readback.readbackBigNat
  rw [hev, ite_eq_right (fun h => absurd h Bool.false_ne_true), hlimb]
  have hcan := (IxCC.Rt.Readback.isCanonicalBigNat_iff limbs.toArray).mpr
    ⟨h.wf, by rw [h.val]; exact h.ge⟩
  simp [hcan, h.val]

/-- Every static leaf cell of `S` reads back as its natural. -/
theorem StaticNatCells.readbackNatWord {mem : Memory} {S : StaticSet} (h : StaticNatCells mem S)
    {a : Word} {n : Nat} (hs : S a n) : IxCC.Rt.readbackNatWord mem a = some n :=
  let ⟨_, hc⟩ := h a n hs
  hc.readbackNatWord

/-- Static leaf cells none of whose bytes a memory change touches. -/
theorem StaticNatCells.frame {mem mem' : Memory} {t : Nat → Prop} {S : StaticSet}
    (h : StaticNatCells mem S) (hf : MemFrame mem mem' t)
    (hout : ∀ a n limbs, S a n → StaticNatCell mem a limbs n → ∀ k, a.toNat ≤ k →
      k < a.toNat + (Rc.Array.arrayPayloadOffset + 8 * limbs.length) → ¬ t k) :
    StaticNatCells mem' S := fun a n hs =>
  let ⟨limbs, hc⟩ := h a n hs
  ⟨limbs, hc.frame hf (hout a n limbs hs hc)⟩

theorem StaticNatCells.insert {mem : Memory} {S : StaticSet} (h : StaticNatCells mem S)
    {a : Word} {limbs : List Word} {n : Nat} (hc : StaticNatCell mem a limbs n) :
    StaticNatCells mem (S.insert a n) := by
  rintro a' n' (⟨rfl, rfl⟩ | hs)
  · exact ⟨limbs, hc⟩
  · exact h a' n' hs

/-! ## The value relation -/

/-- **A value of a shape below `natLt b` at `Heap true`** is a natural below `b`: a literal (an
immediate below `2^63`, static from there on), or a live leaf cell of it. -/
theorem ValOk_of_den_natLt_cells {cert : Fir.Shape.ShapeCert} {H : Own.Heap true}
    {v : Own.RVal} {w : Fir.Val} {σ : Shape.Shape} {b : Nat}
    (hden : Own.Proof.Den H v w) (hv : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ w)
    (hle : σ.le (.natLt b) = true) :
    ∃ n, n < b ∧ v.natIn H = some n ∧
      (v = .lit (.nat n) ∨
        (Own.natCellMin ≤ n ∧ ∃ l refs m, v = .loc l ∧
          H.cell? l = some (.live refs m (Own.natBody n)))) := by
  have hnat : Fir.Shape.ValOk cert Fir.Shape.arrEnc (.natLt b) w :=
    Fir.Proof.Shape.leSound Fir.Shape.arrEnc cert σ (.natLt b) w hle hv
  obtain ⟨n, rfl, hn⟩ := Fir.Proof.Shape.valOk_natLt_inv hnat
  cases v with
  | lit l =>
    cases l with
    | nat m =>
      simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, Option.some.injEq,
        Fir.Val.lit.injEq, Lam.Lit.nat.injEq] at hden
      subst hden
      exact ⟨m, hn, rfl, .inl rfl⟩
    | str _ =>
      simp [Own.Proof.Den, Own.Heap.value?, Own.toFir] at hden
  | ctor0 _ | erased =>
    simp [Own.Proof.Den, Own.Heap.value?, Own.toFir] at hden
  | loc l =>
    obtain ⟨r, m, bd, hc, hcase⟩ := Own.Proof.den_locN hden
    rcases hcase with ⟨k, hk, hw⟩ | ⟨_, ws, hw, _⟩
    · simp only [Fir.Val.lit.injEq, Lam.Lit.nat.injEq] at hw
      subst hw
      rw [Own.natCellAt_true] at hk
      obtain ⟨rfl, hge⟩ := Own.natCell?_eq_some hk
      refine ⟨_, hn, ?_, .inr ⟨hge, l, r, m, rfl, hc⟩⟩
      simp only [Own.RVal.natIn, hc]
      exact hk
    · cases hw

/-- **The word of a natural at `Heap true`**: the immediate of a literal below `2^63`; the address
of a static leaf cell of a literal from `2^63` on; the address of the owned leaf cell of a
`.loc`. -/
theorem natWord_cells {H : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {external : Nat → Nat} {current : Option Own.RVal} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (inv : UnifiedReleaseInvariant H addresses mem external current frames context base bump limit
      slots lists)
    {S : StaticSet} (hS : StaticNatCells mem S) {v : Own.RVal} {n : Nat} {w : Word}
    (hn : v.natIn H = some n) (hw : CellWord addresses S v w) :
    (n < 2 ^ 63 ∧ v = .lit (.nat n) ∧ w = UInt64.ofNat (2 * n + 1)) ∨
    (2 ^ 63 ≤ n ∧ v = .lit (.nat n) ∧ ∃ limbs, StaticNatCell mem w limbs n) ∨
    (2 ^ 63 ≤ n ∧ ∃ l, v = .loc l ∧
      ∃ refs cls cap limbs, IxCC.Rt.BigNat.NatLeafCell mem w refs cls cap limbs n) := by
  cases v with
  | lit l =>
    cases l with
    | nat m =>
      simp only [Own.RVal.natIn, Option.some.injEq] at hn
      subst hn
      rcases hw with hw | ⟨k, hk, hge, hSk⟩
      · have hw' : natWord m = some w := hw
        have hlt := natWord_lt hw'
        rw [natWord_of_lt hlt, Option.some.injEq] at hw'
        exact .inl ⟨hlt, rfl, hw'.symm⟩
      · simp only [Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at hk
        subst hk
        obtain ⟨limbs, hc⟩ := hS w m hSk
        exact .inr (.inl ⟨hge, rfl, limbs, hc⟩)
    | str s => simp [Own.RVal.natIn] at hn
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [Own.RVal.natIn, hc] at hn
    | some c =>
      cases c with
      | dead => simp [Own.RVal.natIn, hc] at hn
      | live r m bd =>
        simp only [Own.RVal.natIn, hc] at hn
        obtain ⟨rfl, hge⟩ := Own.natCell?_eq_some hn
        obtain ⟨_, slot, _, _, ha, k, cap, limbs, hbody, hcell, _⟩ := inv.live_nat hc rfl
        have hkn : k = n := by
          have := congrArg Own.Body.fields hbody
          simp [Own.natBody] at this
          omega
        subst hkn
        rcases hw with hw | ⟨_, hk, _, _⟩
        · have hw' : addresses l = some w := hw
          rw [ha, Option.some.injEq] at hw'
          subst hw'
          exact .inr (.inr ⟨hge, l, rfl, r, slot.cls, cap, limbs, hcell⟩)
        · cases hk
  | ctor0 _ => simp [Own.RVal.natIn] at hn
  | erased => simp [Own.RVal.natIn] at hn

/-- The word of a natural at `Heap true` in the form code reads. -/
theorem natWord_cells_rep {H : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {external : Nat → Nat} {current : Option Own.RVal} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (inv : UnifiedReleaseInvariant H addresses mem external current frames context base bump limit
      slots lists)
    {S : StaticSet} (hS : StaticNatCells mem S) {v : Own.RVal} {n : Nat} {w : Word}
    (hn : v.natIn H = some n) (hw : CellWord addresses S v w) : NatRep mem n w := by
  rcases natWord_cells inv hS hn hw with ⟨hlt, _, rfl⟩ | ⟨hge, _, limbs, hc⟩ |
      ⟨hge, _, _, _, _, _, limbs, hc⟩
  · exact .inl ⟨hlt, rfl⟩
  · exact .inr ⟨hge, limbs, hc.view⟩
  · exact .inr ⟨hge, limbs, NatLeafCell.view hc⟩

/-- The low bit of a natural's word tells an immediate from a cell. -/
theorem NatRep.odd_iff {mem : Memory} {n : Nat} {w : Word} (h : NatRep mem n w) :
    w &&& 1 = 1 ↔ n < 2 ^ 63 := by
  rcases h with ⟨hlt, rfl⟩ | ⟨hge, limbs, hv⟩
  · exact ⟨fun _ => hlt, fun _ => IxCC.Rt.BigNat.natWord_low_bit (natWord_of_lt hlt)⟩
  · rw [hv.even]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by omega)⟩

theorem NatRep.even_iff {mem : Memory} {n : Nat} {w : Word} (h : NatRep mem n w) :
    w &&& 1 = 0 ↔ 2 ^ 63 ≤ n := by
  rcases h with ⟨hlt, rfl⟩ | ⟨hge, limbs, hv⟩
  · rw [IxCC.Rt.BigNat.natWord_low_bit (natWord_of_lt hlt)]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by omega)⟩
  · exact ⟨fun _ => hge, fun _ => hv.even⟩

/-- Corollary used by every tag test: the low bit of a natural's word at `Heap true`. -/
theorem natWord_cells_odd_iff {H : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {external : Nat → Nat} {current : Option Own.RVal} {frames : List UnifiedCursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (inv : UnifiedReleaseInvariant H addresses mem external current frames context base bump limit
      slots lists)
    {S : StaticSet} (hS : StaticNatCells mem S) {v : Own.RVal} {n : Nat} {w : Word}
    (hn : v.natIn H = some n) (hw : CellWord addresses S v w) : w &&& 1 = 1 ↔ n < 2 ^ 63 :=
  (natWord_cells_rep inv hS hn hw).odd_iff


/-! ## Operands statically known to be immediates -/

/-- A value whose tagged word is odd: a natural below `2^63` or a field-less constructor. -/
def ImmVal (v : Own.RVal) : Prop :=
  (∃ n, n < 2 ^ 63 ∧ v = .lit (.nat n)) ∨ ∃ c, v = .ctor0 c

/-- An immediate read as a natural is a literal below `2^63`. -/
theorem ImmVal.nat {nc : Bool} {H : Own.Heap nc} {v : Own.RVal} {n : Nat} (h : ImmVal v)
    (hn : v.natIn H = some n) : n < 2 ^ 63 ∧ v = .lit (.nat n) := by
  rcases h with ⟨m, hm, rfl⟩ | ⟨c, rfl⟩
  · simp only [Own.RVal.natIn, Option.some.injEq] at hn
    subst hn
    exact ⟨hm, rfl⟩
  · simp [Own.RVal.natIn] at hn

/-- **The registers of `imm` hold immediates.** -/
def ImmEnv (imm : Src.NatSet) (ρ : Own.Env) : Prop :=
  ∀ x v, imm.contains x = true → ρ.get? x = some v → ImmVal v

theorem natSet_contains_insert (s : Src.NatSet) (k x : Nat) :
    (Src.NatSet.insert s k).contains x = (decide (x = k) || s.contains x) := by
  simp only [Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]
  by_cases h : x = k <;> simp [h]

theorem natSet_contains_leaf (x : Nat) : (Src.NatMap.leaf : Src.NatSet).contains x = false := by
  cases x <;> rfl

/-- **`argKnown` is sound**: an operand it accepts evaluates to an immediate. -/
theorem argKnown_sound {raw : VReg → Option Src.Width} {imm : Src.NatSet} {ρ : Own.Env}
    {ρl : Lir.Env} (hraw : RawWordsW raw ρ ρl) (himm : ImmEnv imm ρ) {a : Fir.Arg}
    (hk : Rt.NatCells.argKnown raw imm.contains a = true) {v : Own.RVal}
    (hv : Own.evalArg ρ a = some v) : ImmVal v := by
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      simp only [Rt.NatCells.argKnown, decide_eq_true_eq] at hk
      simp only [Own.evalArg, Option.some.injEq] at hv
      exact .inl ⟨n, hk, hv.symm⟩
    | str s => simp [Rt.NatCells.argKnown] at hk
  | var y =>
    simp only [Own.evalArg] at hv
    simp only [Rt.NatCells.argKnown] at hk
    cases hw : raw y with
    | none => rw [hw] at hk; exact himm y v hk hv
    | some w =>
      rw [hw] at hk
      obtain ⟨word, _, hrw⟩ := hraw.word hv hw
      obtain ⟨n, rfl, hlt, _⟩ := hrw.lit
      refine .inl ⟨n, ?_, rfl⟩
      cases w <;> simp [Src.Width.size, Src.Width.bits] at hk hlt ⊢ <;> omega
  | erased => simp [Rt.NatCells.argKnown] at hk

/-- `argKnown` grows with the set of known registers. -/
theorem argKnown_mono {raw : VReg → Option Src.Width} {imm imm' : VReg → Bool}
    (h : ∀ y, imm y = true → imm' y = true) {a : Fir.Arg}
    (hk : Rt.NatCells.argKnown raw imm a = true) : Rt.NatCells.argKnown raw imm' a = true := by
  cases a with
  | var y =>
    cases hw : raw y with
    | none => simp only [Rt.NatCells.argKnown, hw] at hk ⊢; exact h y hk
    | some w => simp only [Rt.NatCells.argKnown, hw] at hk ⊢; exact hk
  | lit l => cases l <;> exact hk
  | erased => exact hk

/-- `immResult` grows with the operands known. -/
theorem immResult_mono {op : Lam.Prim} {α : Type} {as : List α} {f g : α → Bool}
    (h : ∀ a, f a = true → g a = true)
    (hk : Rt.NatCells.immResult op (as.map f) = true) :
    Rt.NatCells.immResult op (as.map g) = true := by
  cases op <;> rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    simp only [List.map_nil, List.map_cons, Rt.NatCells.immResult] at hk ⊢ <;>
    first
    | exact hk
    | exact h _ hk
    | (simp only [Bool.or_eq_true] at hk ⊢
       exact hk.elim (fun h1 => .inl (h _ h1)) (fun h2 => .inr (h _ h2)))

theorem natArgsIn_get {nc : Bool} {H : Own.Heap nc} :
    ∀ {vs : List Own.RVal} {ns : List Nat}, Own.Plain.natArgsIn H vs = some ns →
      ∀ {i : Nat} {v : Own.RVal}, vs[i]? = some v → ∃ m, ns[i]? = some m ∧ v.natIn H = some m
  | [], _, _, _, _, hv => by simp at hv
  | v :: vs, ns, h, i, w, hv => by
    simp only [Own.Plain.natArgsIn] at h
    cases h1 : v.natIn H with
    | none => simp [h1] at h
    | some n =>
      cases h2 : Own.Plain.natArgsIn H vs with
      | none => simp [h1, h2] at h
      | some ns' =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
          subst hv
          exact ⟨n, rfl, h1⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at hv ⊢
          exact natArgsIn_get h2 hv

theorem evalArgs_get {ρ : Own.Env} :
    ∀ {as : List Fir.Arg} {vs : List Own.RVal}, Own.evalArgs ρ as = some vs →
      ∀ {i : Nat} {a : Fir.Arg}, as[i]? = some a → ∃ v, vs[i]? = some v ∧ Own.evalArg ρ a = some v
  | [], _, _, _, _, ha => by simp at ha
  | a :: as, vs, h, i, b, ha => by
    simp only [Own.evalArgs] at h
    cases h1 : Own.evalArg ρ a with
    | none => simp [h1] at h
    | some v =>
      cases h2 : Own.evalArgs ρ as with
      | none => simp [h1, h2] at h
      | some vs' =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
          subst ha
          exact ⟨v, rfl, h1⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at ha ⊢
          exact evalArgs_get h2 ha

/-- What `Own.Plain.evalPrim` returns: a natural (a literal, the heap unchanged, when below
`natCellMin`) or a `Bool` constructor (the heap unchanged). -/
theorem evalPrim_ok {nc : Bool} {T : Own.Tables} {H H' : Own.Heap nc} {op : Lam.Prim}
    {vs : List Own.RVal} {r : Own.RVal}
    (he : Own.Plain.evalPrim T H op vs = .ok (r, H')) :
    ∃ ns, Own.Plain.natArgsIn H vs = some ns ∧
      ((∃ n, op.sem ns = some (.nat n) ∧ (n < Own.natCellMin → r = .lit (.nat n) ∧ H' = H)) ∨
        ∃ c, r = .ctor0 c ∧ H' = H) := by
  unfold Own.Plain.evalPrim at he
  cases hns : Own.Plain.natArgsIn H vs with
  | none => simp [hns] at he
  | some ns =>
    simp only [hns] at he
    cases hs : op.sem ns with
    | none => simp [hs] at he
    | some pr =>
      simp only [hs] at he
      cases pr with
      | nat n =>
        simp only at he
        split at he
        · simp only [Sem.Result.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨ns, rfl, .inl ⟨n, hs, fun _ => ⟨rfl, rfl⟩⟩⟩
        · refine ⟨ns, rfl, .inl ⟨n, hs, fun hlt => ?_⟩⟩
          unfold Own.Plain.placeNat at he
          rw [ite_eq_left hlt] at he
          simp only [Sem.Result.ok.injEq, Prod.mk.injEq] at he
          exact ⟨he.1.symm, he.2.symm⟩
      | bool b =>
        simp only at he
        split at he
        · unfold Own.ctor0Of at he
          split at he
          · split at he
            · simp [Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at he
              obtain ⟨rfl, rfl⟩ := he
              exact ⟨ns, rfl, .inr ⟨_, rfl, rfl⟩⟩
            · simp [Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at he
          · simp [Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at he
        · cases he

/-- The primitives whose natural result is at most their first operand. -/
theorem sem_le_first {op : Lam.Prim}
    (hop : op = .natSub ∨ op = .natDiv ∨ op = .natMod ∨ op = .natShr ∨ op = .natPred ∨
      op = .natLand)
    {a n : Nat} {rest : List Nat} (hs : op.sem (a :: rest) = some (.nat n)) : n ≤ a := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases rest with _ | ⟨b, _ | ⟨c, rest⟩⟩ <;>
    simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at hs <;>
    rw [← hs] <;>
    first
    | exact Nat.sub_le _ _
    | exact Nat.and_le_left
    | (split <;> first
        | exact Nat.zero_le _ | exact Nat.le_refl _ | exact Nat.div_le_self _ _
        | exact Nat.mod_le _ _)

/-- `natLand`'s result is at most its second operand. -/
theorem sem_land_le_second {a b n : Nat} {rest : List Nat}
    (hs : Lam.Prim.natLand.sem (a :: b :: rest) = some (.nat n)) : n ≤ b := by
  rcases rest with _ | ⟨c, rest⟩ <;>
    simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at hs
  rw [← hs]
  exact Nat.and_le_right

/-- **What `immResult` promises, on numbers**: a natural result of `op` on operands of which those
flagged are below `2^63` is below `2^63`. -/
theorem immResult_lt {op : Lam.Prim} {ks : List Bool} {ns : List Nat} {n : Nat}
    (hk : Rt.NatCells.immResult op ks = true)
    (known : ∀ i : Nat, ks[i]? = some true → ∃ m, ns[i]? = some m ∧ m < 2 ^ 63)
    (hs : op.sem ns = some (.nat n)) : n < 2 ^ 63 := by
  have first : ∀ (kt : List Bool), ks = true :: kt →
      (op = .natSub ∨ op = .natDiv ∨ op = .natMod ∨ op = .natShr ∨ op = .natPred ∨
        op = .natLand) → n < 2 ^ 63 := by
    rintro kt rfl hop
    obtain ⟨m, hm, hlt⟩ := known 0 rfl
    rcases ns with _ | ⟨a, rest⟩
    · simp at hm
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm
      exact Nat.lt_of_le_of_lt (sem_le_first hop hs) hlt
  cases op with
  | word w wop =>
    simp only [Rt.NatCells.immResult, bne_iff_ne, ne_eq] at hk
    obtain ⟨m, hm, hlt⟩ := Fir.Proof.Shape.wordSem_lt ns _ hs
    cases hm
    revert hk hlt
    cases wop.resultWidth w <;> simp [Src.Width.size, Src.Width.bits] <;> omega
  | natLand =>
    rcases ks with _ | ⟨ka, _ | ⟨kb, _ | ⟨kc, rest⟩⟩⟩
    · simp [Rt.NatCells.immResult] at hk
    · simp [Rt.NatCells.immResult] at hk
    · simp only [Rt.NatCells.immResult, Bool.or_eq_true] at hk
      rcases hk with h | h
      · subst h; exact first _ rfl (by simp)
      · obtain ⟨m, hm, hlt⟩ := known 1 (by simp [h])
        rcases ns with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at hm
        subst hm
        exact Nat.lt_of_le_of_lt (sem_land_le_second hs) hlt
    · simp [Rt.NatCells.immResult] at hk
  | natSub | natDiv | natMod | natShr | natPred =>
    rcases ks with _ | ⟨ka, kt⟩
    · simp [Rt.NatCells.immResult] at hk
    · simp only [Rt.NatCells.immResult] at hk
      subst hk
      exact first _ rfl (by simp)
  | natBeq | natBle | natBlt =>
    rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
      simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at hs
  | _ => simp [Rt.NatCells.immResult] at hk

/-- **`immResult` is sound for the source semantics**: on operands of which those it is told are
immediates are, a primitive's result is an immediate and the heap is unchanged. -/
theorem immResult_sound {nc : Bool} {T : Own.Tables} {H H' : Own.Heap nc} {op : Lam.Prim}
    {vs : List Own.RVal} {ks : List Bool} (hk : Rt.NatCells.immResult op ks = true)
    (hks : ∀ i : Nat, ks[i]? = some true → ∃ v, vs[i]? = some v ∧ ImmVal v) {r : Own.RVal}
    (he : Own.Plain.evalPrim T H op vs = .ok (r, H')) : ImmVal r ∧ H' = H := by
  obtain ⟨ns, hns, hres⟩ := evalPrim_ok he
  rcases hres with ⟨n, hs, hlit⟩ | ⟨c, rfl, rfl⟩
  · have known : ∀ i : Nat, ks[i]? = some true → ∃ m, ns[i]? = some m ∧ m < 2 ^ 63 := fun i hi => by
      obtain ⟨v, hv, himm⟩ := hks i hi
      obtain ⟨m, hm, hvm⟩ := natArgsIn_get hns hv
      exact ⟨m, hm, (himm.nat hvm).1⟩
    have hlt := immResult_lt hk known hs
    obtain ⟨rfl, rfl⟩ := hlit hlt
    exact ⟨.inl ⟨n, hlt, rfl⟩, rfl⟩
  · exact ⟨.inr ⟨c, rfl⟩, rfl⟩

/-! ### The one-pass analysis `immVarsOf` -/

/-- One instruction of `immVarsOf`. -/
def immStep (raw : VReg → Option Src.Width) (s : Src.NatSet) : Cfg.Instr → Src.NatSet
  | .bind x (.fir (.prim op as)) =>
    if Rt.NatCells.immResult op (as.map (Rt.NatCells.argKnown raw s.contains)) then
      Src.NatSet.insert s x
    else s
  | .bind x (.fir (.arg a)) =>
    if Rt.NatCells.argKnown raw s.contains a then Src.NatSet.insert s x else s
  | _ => s

theorem immVarsOf_eq (raw : VReg → Option Src.Width) (fd : Cfg.Fun) :
    Rt.NatCells.immVarsOf raw fd = (fd.blocks.flatMap (·.body)).foldl (immStep raw) .leaf := by
  suffices h : ∀ (bs : List Cfg.Block) (s : Src.NatSet),
      bs.foldl (fun s b => b.body.foldl (immStep raw) s) s =
        (bs.flatMap (·.body)).foldl (immStep raw) s from h _ _
  intro bs
  induction bs with
  | nil => intro s; rfl
  | cons b bs ih =>
    intro s; simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append]; exact ih _

/-- An instruction that puts `x` in a set of known registers `S`: a primitive `immResult` accepts,
or a copy of an operand `argKnown` accepts. -/
def RhsKnown (raw : VReg → Option Src.Width) (S : Src.NatSet) : Fir.Rhs → Prop
  | .prim op as => Rt.NatCells.immResult op (as.map (Rt.NatCells.argKnown raw S.contains)) = true
  | .arg a => Rt.NatCells.argKnown raw S.contains a = true
  | _ => False

theorem RhsKnown.mono {raw : VReg → Option Src.Width} {S S' : Src.NatSet}
    (hS : ∀ y, S.contains y = true → S'.contains y = true) {r : Fir.Rhs}
    (h : RhsKnown raw S r) : RhsKnown raw S' r := by
  cases r <;> simp only [RhsKnown] at h ⊢
  · exact argKnown_mono hS h
  · exact immResult_mono (fun _ => argKnown_mono hS) h

theorem immStep_mono {raw : VReg → Option Src.Width} {s : Src.NatSet} {i : Cfg.Instr} {y : Nat}
    (h : s.contains y = true) : (immStep raw s i).contains y = true := by
  unfold immStep
  split
  · split
    · rw [natSet_contains_insert, h, Bool.or_true]
    · exact h
  · split
    · rw [natSet_contains_insert, h, Bool.or_true]
    · exact h
  · exact h

theorem foldl_immStep_mono {raw : VReg → Option Src.Width} :
    ∀ (is : List Cfg.Instr) {s : Src.NatSet} {y : Nat}, s.contains y = true →
      (is.foldl (immStep raw) s).contains y = true
  | [], _, _, h => h
  | _ :: is, _, _, h => foldl_immStep_mono is (immStep_mono h)

theorem immStep_mem {raw : VReg → Option Src.Width} {s : Src.NatSet} {i : Cfg.Instr} {x : Nat}
    (h : (immStep raw s i).contains x = true) :
    s.contains x = true ∨ ∃ r, i = .bind x (.fir r) ∧ RhsKnown raw s r := by
  unfold immStep at h
  split at h
  · next y op as =>
    split at h
    · next hk =>
      rw [natSet_contains_insert] at h
      by_cases hx : x = y
      · subst hx; exact .inr ⟨.prim op as, rfl, hk⟩
      · simp only [hx, decide_false, Bool.false_or] at h; exact .inl h
    · exact .inl h
  · next y a =>
    split at h
    · next hk =>
      rw [natSet_contains_insert] at h
      by_cases hx : x = y
      · subst hx; exact .inr ⟨.arg a, rfl, hk⟩
      · simp only [hx, decide_false, Bool.false_or] at h; exact .inl h
    · exact .inl h
  · exact .inl h

theorem foldl_immStep_mem {raw : VReg → Option Src.Width} :
    ∀ (is : List Cfg.Instr) (s : Src.NatSet) (x : Nat),
      (is.foldl (immStep raw) s).contains x = true →
      s.contains x = true ∨
        ∃ r, Cfg.Instr.bind x (.fir r) ∈ is ∧ RhsKnown raw (is.foldl (immStep raw) s) r
  | [], _, _, h => .inl h
  | i :: is, s, x, h => by
    rcases foldl_immStep_mem is (immStep raw s i) x h with h1 | ⟨r, hr, hd⟩
    · rcases immStep_mem h1 with h2 | ⟨r, rfl, hd⟩
      · exact .inl h2
      · exact .inr ⟨r, List.mem_cons_self .., hd.mono fun y hy =>
          foldl_immStep_mono is (immStep_mono hy)⟩
    · exact .inr ⟨r, List.mem_cons_of_mem _ hr, hd⟩

/-- **Every register `immVarsOf` knows** is bound by an instruction that its own result accepts. -/
theorem immVarsOf_mem {raw : VReg → Option Src.Width} {fd : Cfg.Fun} {x : Nat}
    (h : (Rt.NatCells.immVarsOf raw fd).contains x = true) :
    ∃ b ∈ fd.blocks, ∃ r, Cfg.Instr.bind x (.fir r) ∈ b.body ∧
      RhsKnown raw (Rt.NatCells.immVarsOf raw fd) r := by
  rw [immVarsOf_eq] at h ⊢
  rcases foldl_immStep_mem _ _ x h with h0 | ⟨r, hr, hd⟩
  · rw [natSet_contains_leaf] at h0; cases h0
  · obtain ⟨b, hb, hbr⟩ := List.mem_flatMap.mp hr
    exact ⟨b, hb, r, hbr, hd⟩

/-- Within a list of blocks whose bound registers are distinct, a register has one binding. -/
theorem bind_unique : ∀ {bs : List Cfg.Block}, (bs.flatMap Cfg.Check.instrDefs).Nodup →
    ∀ {b b' : Cfg.Block}, b ∈ bs → b' ∈ bs → ∀ {x : Nat} {r r' : Own.Rhs},
      Cfg.Instr.bind x r ∈ b.body → Cfg.Instr.bind x r' ∈ b'.body → r = r'
  | [], _, _, _, hb, _, _, _, _, _, _ => by cases hb
  | b0 :: bs, h, b, b', hb, hb', x, r, r', hi, hi' => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨h0, hrest, hdisj⟩ := h
    have inOne : ∀ {is : List Cfg.Instr}, (is.map fun | .bind x _ => x).Nodup →
        ∀ {r r' : Own.Rhs}, Cfg.Instr.bind x r ∈ is → Cfg.Instr.bind x r' ∈ is → r = r' := by
      intro is
      induction is with
      | nil => intro _ _ _ h; cases h
      | cons i is ih =>
        intro hn r r' h1 h2
        rw [List.map_cons, List.nodup_cons] at hn
        obtain ⟨hni, hn⟩ := hn
        rcases List.mem_cons.mp h1 with h1e | h1t <;> rcases List.mem_cons.mp h2 with h2e | h2t
        · subst h1e; cases h2e; rfl
        · subst h1e; exact (hni (List.mem_map.mpr ⟨Cfg.Instr.bind x r', h2t, rfl⟩)).elim
        · subst h2e; exact (hni (List.mem_map.mpr ⟨Cfg.Instr.bind x r, h1t, rfl⟩)).elim
        · exact ih hn h1t h2t
    have defOf : ∀ {c : Cfg.Block} {r : Own.Rhs}, Cfg.Instr.bind x r ∈ c.body →
        x ∈ Cfg.Check.instrDefs c := fun hi => List.mem_map.mpr ⟨_, hi, rfl⟩
    have inRest : ∀ {c : Cfg.Block} {r : Own.Rhs}, c ∈ bs → Cfg.Instr.bind x r ∈ c.body →
        x ∈ bs.flatMap Cfg.Check.instrDefs := fun hc hi => List.mem_flatMap.mpr ⟨_, hc, defOf hi⟩
    rcases List.mem_cons.mp hb with h0b | hb1 <;> rcases List.mem_cons.mp hb' with h0b' | hb1'
    · subst h0b h0b'; exact inOne h0 hi hi'
    · subst h0b; exact absurd (inRest hb1' hi') (fun hx => hdisj _ (defOf hi) _ hx rfl)
    · subst h0b'; exact absurd (inRest hb1 hi) (fun hx => hdisj _ (defOf hi') _ hx rfl)
    · exact bind_unique hrest hb1 hb1' hi hi'

/-- What binding `x := rhs` puts in `x` at `Heap true` (`Cfg.Rc.step`): an operand copy its
value; a scalar primitive `Own.Plain.evalPrim`'s result. -/
def BindsVal (T : Own.Tables) (ρ : Own.Env) (H : Own.Heap true) : Own.Rhs → Own.RVal → Prop
  | .fir (.arg a), v => Own.evalArg ρ a = some v
  | .fir (.prim op as), v => op.isArr = false →
      ∃ vs H', Own.evalArgs ρ as = some vs ∧ Own.Plain.evalPrim T H op vs = .ok (v, H')
  | _, _ => True

/-- **`immVarsOf` is an invariant of every binding** of a function whose bound registers are
distinct: binding an instruction's value keeps `ImmEnv`. -/
theorem immVarsOf_bind {raw : VReg → Option Src.Width} {fd : Cfg.Fun} {T : Own.Tables}
    {H : Own.Heap true} {ρ : Own.Env} {ρl : Lir.Env}
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (hraw : RawWordsW raw ρ ρl) (himm : ImmEnv (Rt.NatCells.immVarsOf raw fd) ρ)
    {b : Cfg.Block} (hb : b ∈ fd.blocks) {x : Nat} {rhs : Own.Rhs}
    (hi : Cfg.Instr.bind x rhs ∈ b.body) {v : Own.RVal} (hval : BindsVal T ρ H rhs v) :
    ImmEnv (Rt.NatCells.immVarsOf raw fd) (ρ.insert x v) := by
  intro y w hy hget
  rw [Src.NatMap.get?_insert] at hget
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true, Option.some.injEq] at hget
    subst hget
    obtain ⟨b', hb', r, hr, hd⟩ := immVarsOf_mem hy
    have heq := bind_unique hdefs hb hb' hi hr
    subst heq
    cases r with
    | arg a =>
      simp only [BindsVal] at hval
      simp only [RhsKnown] at hd
      exact argKnown_sound hraw himm hd hval
    | prim op as =>
      have hnarr : op.isArr = false := by
        cases op with
        | arr _ => simp [RhsKnown, Rt.NatCells.immResult] at hd
        | _ => rfl
      simp only [BindsVal] at hval
      simp only [RhsKnown] at hd
      obtain ⟨vs, H', hvs, he⟩ := hval hnarr
      refine (immResult_sound hd (fun i hi => ?_) he).1
      rw [List.getElem?_map] at hi
      cases ha : as[i]? with
      | none => rw [ha] at hi; cases hi
      | some a =>
        rw [ha] at hi
        simp only [Option.map_some, Option.some.injEq] at hi
        obtain ⟨u, hu, hau⟩ := evalArgs_get hvs ha
        exact ⟨u, hu, argKnown_sound hraw himm hi hau⟩
    | _ => exact hd.elim
  · simp only [hyx, ite_false] at hget
    exact himm y w hy hget

end IxCC.Cfg.Rc.Proof.Array.Cells
