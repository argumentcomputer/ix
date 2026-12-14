import IxCC.Cfg.Rc.Proof.Array.CellsSlow
import IxCC.Cfg.Rc.Proof.NatCells.PackedLits
import IxCC.Rt.Rc.Array.Proof.UnifiedOpsHelpers

/-! # The heap state around a library entry (`CellsSlowHeap`)

What a `Nat` primitive's slow edge and the library entry it calls keep of the whole heap, as one
bundle (`SlowHeap`), and what a run from one such state to another keeps across it (`SlowStep`).

`SlowHeap ok H …` is the heap half of the cells simulation's relation with every frame's
references counted in `ext`: the allocator invariant, the heap's order, the reference balance,
every live body admitted by `ok` (the program's constructor tables), the arena's extent, the static
leaf cells `S` of program literals, each in a reserved slot, and the packed-literal clause
`PackedLitsAt`. A library entry is simulated from it (it is what the entry's own step lemmas
need) and must give it back (it is what the caller's next step needs). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array (UnifiedAllocatorReady LiveArrKind ArrKindsPreserved)
open IxCC.Cfg.Rc.NatCells.PackedLits (BodyLits widthBound)
open IxCC.Lir (Word)
open IxCC.X86 (Memory)

/-- **The packed-literal clause.** Every live array body (`Fir.arrInfo`) whose machine header
records the packed kind of width `w` holds literals below `2 ^ w.bits`. A natural's leaf cell is
not an array body and is not constrained. -/
def PackedLitsAt (H : Own.Heap true) (addresses : AddressMap) (mem : Memory) : Prop :=
  ∀ ℓ w rc m (b : Own.Body), H.cell? ℓ = some (.live rc m b) →
    b.ctor = Fir.arrInfo b.fields.length →
    LiveArrKind addresses mem ℓ (.packed w) → BodyLits (widthBound w) b

/-- A heap with no live array body satisfies the packed-literal clause. -/
theorem PackedLitsAt.of_noArr {H : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    (h : ∀ ℓ rc m (b : Own.Body), H.cell? ℓ = some (.live rc m b) →
      b.ctor ≠ Fir.arrInfo b.fields.length) :
    PackedLitsAt H addresses mem :=
  fun ℓ _ rc m b hc harr _ => absurd harr (h ℓ rc m b hc)

/-- A live cell records one array kind. -/
theorem LiveArrKind.unique {addresses : AddressMap} {mem : Memory} {l : Nat}
    {k k' : Rt.Rc.Array.ElemKind} (h : LiveArrKind addresses mem l k)
    (h' : LiveArrKind addresses mem l k') : k = k' := by
  obtain ⟨addr, ha, ht⟩ := h
  obtain ⟨addr', ha', ht'⟩ := h'
  rw [ha] at ha'; cases ha'
  rw [ht] at ht'
  have hu : (UInt64.ofNat k.tag).toNat = (UInt64.ofNat k'.tag).toNat :=
    congrArg UInt64.toNat (Option.some.inj ht')
  have hlt1 := k.tag_lt
  have hlt2 := k'.tag_lt
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hu
  exact Rt.Rc.Array.SupportedKind.eq_of_tag trivial trivial hu

/-- Under the allocator invariant every live array body's cell records an array kind. -/
theorem liveArrKind_of_ready {H : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {ext : Nat → Nat} {ctx base bump limit : Word} {slots : List Slot}
    {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    {ℓ rc : Nat} {m : Own.OMode} {b : Own.Body} (hc : H.cell? ℓ = some (.live rc m b))
    (harr : b.ctor = Fir.arrInfo b.fields.length) :
    ∃ k, LiveArrKind addresses mem ℓ k := by
  obtain ⟨_, slot, -, -, hsa, hlc⟩ := ready.idle.live_slot hc
  cases hlc with
  | ctor hkey _ _ => exact (hkey (by rw [harr]; rfl)).elim
  | arr _ _ k _ _ _ hcell _ => exact ⟨k, LiveArrKind.of_arrCell hsa hcell⟩
  | nat n hbody _ _ _ =>
    subst hbody
    simp [Own.natBody, Own.natInfo, Fir.arrInfo] at harr

/-- **The packed-literal clause across a run.** If every live array body after the run was live
with the same body before it, and every kind recorded before is recorded after, the clause
carries over. -/
theorem PackedLitsAt.transfer {H H' : Own.Heap true} {addresses addresses' : AddressMap}
    {mem mem' : Memory} {ext : Nat → Nat} {ctx base bump limit : Word} {slots : List Slot}
    {lists : Nat → List Word}
    (hp : PackedLitsAt H addresses mem)
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    (hk : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hback : ∀ ℓ rc m (b : Own.Body), H'.cell? ℓ = some (.live rc m b) →
      b.ctor = Fir.arrInfo b.fields.length → ∃ rc0 m0, H.cell? ℓ = some (.live rc0 m0 b)) :
    PackedLitsAt H' addresses' mem' := by
  intro ℓ w rc m b hc harr hkind
  obtain ⟨rc0, m0, hc0⟩ := hback ℓ rc m b hc harr
  obtain ⟨k, hk0⟩ := liveArrKind_of_ready ready hc0 harr
  have hsz : ℓ < H.size := Own.Proof.cell?_some hc0
  have hk1 := hk ℓ rc m b k hsz hc hk0
  rw [LiveArrKind.unique hk1 hkind] at hk0
  exact hp ℓ w rc0 m0 b hc0 harr hk0

/-- The reference balance of an idle allocator state, every reference held outside. -/
theorem balance_of_ready {H : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {ext : Nat → Nat} {ctx base bump limit : Word} {slots : List Slot}
    {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists) :
    Own.Rc.Balance H ext [] := by
  simpa [Rt.Rc.Array.unifiedCursorTokens] using ready.idle.balance

/-- **The heap state at a library entry's boundary**, with every reference held outside the heap
counted in `ext`. -/
structure SlowHeap (ok : Own.Body → Prop) (H : Own.Heap true) (addresses : AddressMap)
    (mem : Memory) (ext : Nat → Nat) (ctx base bump limit : Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Word) (S : StaticSet) : Prop where
  ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists
  ordered : Own.Rc.HeapOk H
  balance : Own.Rc.Balance H ext []
  bodies : ∀ ℓ rc m b, H.cell? ℓ = some (.live rc m b) → ok b
  extent : limit.toNat - base.toNat ≤ regionBytes
  statics : StaticNatCells mem S
  home : StaticHome slots S
  packed : PackedLitsAt H addresses mem

/-- **A run from the heap `H0` to a `SlowHeap` state**: the state after is a `SlowHeap` state,
every live cell of `H0` keeps its address and its array kind, and the static set only grows. -/
structure SlowStep (ok : Own.Body → Prop) (H0 : Own.Heap true) (addresses : AddressMap)
    (mem : Memory) (S : StaticSet) (H' : Own.Heap true) (addresses' : AddressMap)
    (mem' : Memory) (ext' : Nat → Nat) (ctx base bump' limit : Word) (regionBytes : Nat)
    (slots' : List Slot) (lists' : Nat → List Word) (S' : StaticSet) : Prop where
  inv : SlowHeap ok H' addresses' mem' ext' ctx base bump' limit regionBytes slots' lists' S'
  addrs : ∀ l rc m b, H0.cell? l = some (.live rc m b) → addresses' l = addresses l
  kinds : ArrKindsPreserved H0 H' addresses addresses' mem mem'
  statics : ∀ a n, S a n → S' a n

/-- A state is a step from itself. -/
theorem SlowStep.refl {ok : Own.Body → Prop} {H : Own.Heap true} {addresses : AddressMap}
    {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Word} {S : StaticSet}
    (h : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S) :
    SlowStep ok H addresses mem S H addresses mem ext ctx base bump limit regionBytes slots
      lists S :=
  ⟨h, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ hk => hk, fun _ _ hs => hs⟩

end IxCC.Cfg.Rc.Proof.Array.Cells
