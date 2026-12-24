import IxCC.Rt.Rc.Array.Proof.UnifiedHeap

/-! # Release frames over reserved slots (`IxCC.Rt.Rc.Array.Proof.UnifiedReleaseFrame`)

`ReservedFrame slots mem mem'`: `mem'` has `mem`'s permissions, and `mem`'s bytes at every address
inside a `.reserved` slot of `slots`. Reserved slots hold cells outside the owned heap (static leaf
cells of literals), which `ProtectedFrame` does not cover: that frame names only bytes outside
`[base, bump)` and the class-head table. A step of the allocator or of a release writes bytes of
live, pending or free slots and of the class-head table below `base`; with the invariant's slot
disjointness each such write is a `ReservedFrame` (`UnifiedReleaseInvariant.reservedFrame_of`).
Frames compose across steps that keep every reserved slot (`ReservedFrame.trans`). -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

variable {nc : Bool}

open IxCC.Own (RVal Heap)
open IxCC.Rt.Rc (maxClass classBytes)
open IxCC.Rt.Rc.Procs (AddressMap Slot SlotKind freeHeadAddress)
open IxCC.Lir (Word)
open IxCC.X86 (Memory)

/-- The byte `k` lies inside some `.reserved` slot of `slots`. -/
def InReserved (slots : List Slot) (k : Nat) : Prop :=
  ∃ s ∈ slots, s.kind = .reserved ∧ s.address.toNat ≤ k ∧ k < s.address.toNat + classBytes s.cls

/-- `mem'` is `mem` with the same permissions and the same bytes inside every reserved slot of
`slots`. -/
def ReservedFrame (slots : List Slot) (mem mem' : Memory) : Prop :=
  MemFrame mem mem' (fun k => ¬ InReserved slots k)

theorem ReservedFrame.refl (slots : List Slot) (mem : Memory) : ReservedFrame slots mem mem :=
  MemFrame.refl mem _

/-- Two frames compose when the second step's slots keep every reserved slot of the first's. -/
theorem ReservedFrame.trans {slots slots' : List Slot} {m₁ m₂ m₃ : Memory}
    (h₁ : ReservedFrame slots m₁ m₂) (hk : ReservedKept slots slots')
    (h₂ : ReservedFrame slots' m₂ m₃) : ReservedFrame slots m₁ m₃ :=
  MemFrame.trans h₁ (MemFrame.mono h₂ (fun k hk' hres => hk' (by
    obtain ⟨s, hs, hsk, h1, h2⟩ := hres
    exact ⟨s, hk s hs hsk, hsk, h1, h2⟩)))

/-- A frame over the same slots, chained. -/
theorem ReservedFrame.trans_same {slots : List Slot} {m₁ m₂ m₃ : Memory}
    (h₁ : ReservedFrame slots m₁ m₂) (h₂ : ReservedFrame slots m₂ m₃) :
    ReservedFrame slots m₁ m₃ :=
  h₁.trans (ReservedKept.refl slots) h₂

namespace UnifiedReleaseInvariant

variable {heap : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
  {current : Option RVal} {frames : List UnifiedCursorFrame}
  {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}

/-- **A write of non-reserved slot bytes and of bytes below `base` is a reserved frame.** -/
theorem reservedFrame_of (h : UnifiedReleaseInvariant heap addresses mem external current frames
    context base bump limit slots lists) {m m' : Memory} {t : Nat → Prop} (hmf : MemFrame m m' t)
    (ht : ∀ k, t k → (∃ s ∈ slots, s.kind ≠ .reserved ∧ s.address.toNat ≤ k ∧
      k < s.address.toNat + classBytes s.cls) ∨ k < base.toNat) :
    ReservedFrame slots m m' :=
  MemFrame.mono hmf (fun k hk hres => by
    obtain ⟨r, hr, hrk, hr1, hr2⟩ := hres
    have hrv := (h.slot_valid r hr).2.2.2.2.1
    rcases ht k hk with ⟨s, hs, hsk, hs1, hs2⟩ | hlt
    · by_cases he : s.address = r.address
      · have := h.slot_unique_by_address hs hr he
        subst this; exact hsk hrk
      · rcases h.slot_disjoint_of_ne hs hr he with hd | hd <;> omega
    · omega)

/-- A write inside one non-reserved slot is a reserved frame. -/
theorem reservedFrame_span (h : UnifiedReleaseInvariant heap addresses mem external current frames
    context base bump limit slots lists) {slot : Slot} (hs : slot ∈ slots)
    (hk : slot.kind ≠ .reserved) {m m' : Memory} {off len : Nat}
    (hmf : MemFrame m m' (Span (slot.address.toNat + off) len))
    (hlen : off + len ≤ classBytes slot.cls) : ReservedFrame slots m m' :=
  h.reservedFrame_of hmf (fun k hk' => by
    unfold Span at hk'
    exact .inl ⟨slot, hs, hk, by omega, by omega⟩)

/-- The two writes of a free-list push (the slot's first word, its class's head) are a reserved
frame. -/
theorem reservedFrame_push (h : UnifiedReleaseInvariant heap addresses mem external current frames
    context base bump limit slots lists) {slot : Slot} (hs : slot ∈ slots)
    (hk : slot.kind ≠ .reserved) {m m' : Memory}
    (hmf : MemFrame m m' (fun k => (slot.address.toNat ≤ k ∧ k < slot.address.toNat + 8) ∨
      ((freeHeadAddress context (UInt64.ofNat slot.cls)).toNat ≤ k ∧
       k < (freeHeadAddress context (UInt64.ofNat slot.cls)).toNat + 8))) :
    ReservedFrame slots m m' := by
  have hv := h.slot_valid slot hs
  have h8 := h.slot_bytes_pos hs
  have hhn := Gen.freeHead_toNat h.context_fit hv.2.1
  have hcb := h.context_before
  refine h.reservedFrame_of hmf (fun k hk' => ?_)
  rcases hk' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨slot, hs, hk, h1, by omega⟩
  · right; rw [hhn] at h1 h2; omega

end UnifiedReleaseInvariant

end IxCC.Rt.Rc.Array
