import IxCC.Rt.Rc.Array.Proof.UnifiedListOps

/-! # Static-Kind Packed Raw-ABI Wrapper Proofs (`IxCC.Rt.Rc.Array.Proof.UnifiedPackedOps`)

Parametric unified-heap specifications for all 8 static packed raw-ABI array wrappers over ANY
`pw : X86.Width` (`.w8`, `.w16`, `.w32`, `.w64`):
* `wrapGetRawK_spec_ok` & `wrapGetRawK_spec_trap`
* `wrapSetRawK_spec_trap` & `wrapSetRawK_spec_ok`
* `wrapPushRawK_spec`
* `wrapPopK_packed_spec`
* `wrapReplicateRawK_spec`
* `wrapExtractRawK_spec`
* `wrapCopySliceRawK_spec`
* `wrapAppend_packed_spec`

Every spec runs on `UnifiedAllocatorReady`, preserves `ArrKindsPreserved` across all surviving
live cells `< H.size`, establishes `ArrResKindOk` on any fresh/reused array result, and performs
zero dynamic tag loads, zero 3-way dispatch, zero widening/promotion, and zero element RC calls. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

variable {nc : Bool}

open Lir
open IxCC.Own (RVal Heap Body OMode Cell)
open IxCC.Own.Rc (Balance refsIn dynCount setCell dropAll releaseOne CanDup HeapOk BodyOk
  edgeCount reuseCell)
open IxCC.Rt.Proof (WordAt ListRel addr_toNat write?_ok read?_ok wordAt_write64)
open IxCC.Rt.Rc (maxClass classBytes classWords maxCount)
open IxCC.Rt.Rc.Procs (AddressMap valueWord v i to cellAddr storeCount Slot SlotKind)
open IxCC.X86 (Memory)
open Ops

/-! ## Section 1: Static-Kind ABI Parameter Widths & Shared `ArrKindsPreserved` Helpers -/

/-- Expected raw-ness ABI of arguments to the static-kind array wrapper for `(k, op)`. -/
def arrOpParamWidths (k : ElemKind) (op : Src.ArrOp) : List (Option X86.Width) :=
  match k, op with
  | .boxed, .empty | .packed _, .empty => [none]
  | .boxed, .size | .packed _, .size => [none]
  | .boxed, .replicate => [none, none]
  | .boxed, .get => [none, none]
  | .boxed, .set => [none, none, none]
  | .boxed, .push => [none, none]
  | .boxed, .pop => [none]
  | .boxed, .append => [none, none]
  | .boxed, .extract => [none, none, none]
  | .boxed, .copySlice => [none, none, none, none, none]
  | .boxed, .ofList => [none]
  | .boxed, .toList => [none]
  | .packed pw, .replicate => [some .w64, some pw]
  | .packed _, .get => [none, some .w64]
  | .packed pw, .set => [none, some .w64, some pw]
  | .packed pw, .push => [none, some pw]
  | .packed _, .pop => [none]
  | .packed _, .append => [none, none]
  | .packed _, .extract => [none, some .w64, some .w64]
  | .packed _, .copySlice => [none, some .w64, none, some .w64, some .w64]
  | .packed _, .ofList => [none]
  | .packed _, .toList => [none]
  | _, .toLimbs | _, .ofLimbs => [none]

/-- Argument-list relation matching `vs` against machine words `ws` under expected widths `ows`. -/
inductive ArrArgsRel (addresses : AddressMap) :
    List (Option X86.Width) → List RVal → List Word → Prop where
  | nil : ArrArgsRel addresses [] [] []
  | cons {ow : Option X86.Width} {v : RVal} {w : Word}
      {ows : List (Option X86.Width)} {vs : List RVal} {ws : List Word}
      (h : ArrResRel addresses ow v w)
      (ht : ArrArgsRel addresses ows vs ws) :
      ArrArgsRel addresses (ow :: ows) (v :: vs) (w :: ws)

/-- Static-kind input array invariant for `(k, op)` on arguments `vs` in `(H, addresses, mem)`. -/
def ArrInputsKindOk (H : Heap nc) (lc : Option (Fir.CtorInfo × Fir.CtorInfo))
    (addresses : AddressMap) (mem : Memory) (k : ElemKind) (op : Src.ArrOp)
    (vs : List RVal) : Prop :=
  match op, vs with
  | .get, a :: _ | .set, a :: _ | .push, a :: _ | .pop, a :: _ | .extract, a :: _ | .toList, a :: _ =>
    ∀ l, a = .loc l → LiveArrKind addresses mem l k
  | .append, [a, b] =>
    (∀ l, a = .loc l → LiveArrKind addresses mem l k) ∧
    (∀ l, b = .loc l → LiveArrKind addresses mem l k)
  | .copySlice, [src, _, dst, _, _] =>
    (∀ l, src = .loc l → LiveArrKind addresses mem l k) ∧
    (∀ l, dst = .loc l → LiveArrKind addresses mem l k)
  | .ofList, [vL] =>
    ∀ pw, k = .packed pw → ∀ (fs : List RVal),
      (Own.pmodel H lc).asList (.val vL) = some (fs.map .val) →
      ∀ v ∈ fs, ∃ n, v = .lit (.nat n) ∧ n < 2 ^ pw.bits
  | _, _ => True

/-- Shared `ArrKindsPreserved` for a fresh-cell allocation + count decrement of `slotA`
(`AllocBytes ∨ CellBytes b cls' ∨ CountWord slotA.address`). -/
theorem UnifiedAllocatorReady.allocStep_dec_arrKindsPreserved
    {H H' : Heap nc} {addresses : AddressMap} {mem mem' : Memory} {external : Nat → Nat}
    {context base bump bump' limit : Word} {slots : List Slot} {lists lists' : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {slotA : Slot} (hsmA : slotA ∈ slots)
    {cls : Nat} {b : Word}
    (hstep : AllocStep bump lists cls b bump' lists')
    (hpost : MemFrame mem mem'
      (fun y => AllocBytes context lists y ∨ CellBytes b cls y ∨ CountWord slotA.address y))
    (hlive : ∀ l refs mode body, l < H.size → H'.cell? l = some (.live refs mode body) →
      ∃ r0 m0 b0, H.cell? l = some (.live r0 m0 b0)) :
    ArrKindsPreserved H H' addresses (placeAddr addresses H.size b) mem mem' := by
  refine memFrame_arrKindsPreserved_of_live h
    (fun l hl => by simp [placeAddr, Nat.ne_of_lt hl]) hpost hlive ?_
  intro slot l hsm hsk _ x hx1 hx2 ht
  have halloc := h.idle.slot_allocated hsm (by rw [hsk]; intro hc; cases hc)
  have h16 := h.idle.slot_bytes_pos hsm
  rcases ht with hal | hcb | hcw
  · exact halloc.not_allocBytes h.toArrayAllocator x (by omega) (by omega) hal
  · obtain ⟨hcb1, hcb2⟩ := hcb
    have hdisj : slot.address.toNat + classBytes slot.cls ≤ b.toNat ∨
        b.toNat + classBytes cls ≤ slot.address.toNat := by
      rcases hstep with ⟨hhead, _, rfl⟩ | ⟨_, rfl, rfl, rfl⟩
      · obtain ⟨sb, hsbM, rfl, rfl, hsbFree⟩ :=
          h.idle.free_placed cls b (by rw [hhead]; exact List.mem_cons_self)
        obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hsm
        obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hsbM
        have hneIdx : i1 ≠ i2 := by intro e; subst e; rw [hsbFree] at hsk; cases hsk
        exact h.idle.slot_disjoint i1 i2 slots[i1] slots[i2]
          (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi2) hneIdx
      · left; exact (h.idle.slot_valid slot hsm).2.2.2.2.2
    rcases hdisj with hd | hd <;> omega
  · obtain ⟨hcw1, hcw2⟩ := hcw
    by_cases hsame : slot.address = slotA.address
    · rw [hsame] at hx1 hx2; omega
    · have h16A := h.idle.slot_bytes_pos hsmA
      rcases h.idle.slot_disjoint_of_ne hsm hsmA hsame with hd | hd <;> omega

/-- Shared `ArrKindsPreserved` for in-place unique cell mutation (`Span (slotA.address + 8) ...`),
preserving `+2..+3` of every live cell including `slotA` itself! -/
theorem UnifiedAllocatorReady.unique_inplace_arrKindsPreserved
    {H H' : Heap nc} {addresses : AddressMap} {mem mem' : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {lA : Nat} {slotA : Slot} (hsmA : slotA ∈ slots) (_hskA : slotA.kind = .live lA)
    (hpost : MemFrame mem mem'
      (fun y => slotA.address.toNat + 8 ≤ y ∧ y < slotA.address.toNat + classBytes slotA.cls))
    (hlive : ∀ l refs mode body, l < H.size → H'.cell? l = some (.live refs mode body) →
      ∃ r0 m0 b0, H.cell? l = some (.live r0 m0 b0)) :
    ArrKindsPreserved H H' addresses (placeAddr addresses H.size slotA.address) mem mem' := by
  refine memFrame_arrKindsPreserved_of_live h
    (fun l hl => by simp [placeAddr, Nat.ne_of_lt hl]) hpost hlive ?_
  intro slot l hsm _ _ x hx1 hx2 ⟨h1, h2⟩
  by_cases hsame : slot.address = slotA.address
  · rw [hsame] at hx1 hx2; omega
  · have h16 := h.idle.slot_bytes_pos hsm
    rcases h.idle.slot_disjoint_of_ne hsm hsmA hsame with hd | hd <;> omega

/-- Shared `ArrKindsPreserved` for unique array growth (`AllocBytes ctx lists ∨ CellBytes b cls' ∨
CellBytes slotA.address slotA.cls ∨ AllocBytes ctx lists'`), where `lA` is dead in `reusedHeap`. -/
theorem UnifiedAllocatorReady.grow_unique_arrKindsPreserved
    {H : Heap nc} {addresses : AddressMap} {mem mem' : Memory} {external : Nat → Nat}
    {context base bump bump' limit : Word} {slots : List Slot} {lists lists' : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {lA : Nat} {slotA : Slot} (hsmA : slotA ∈ slots) (hskA : slotA.kind = .live lA)
    (hlALt : lA < H.size) {newBody : Body} {cls' : Nat} {b : Word}
    (hstep : AllocStep bump lists cls' b bump' lists')
    (hal' : ArrayAllocator mem' context base bump' limit (pushFree lists' slotA.cls slotA.address))
    (hkeep : ∀ c m, Allocated base bump lists c m →
      (c.toNat + m ≤ slotA.address.toNat ∨ slotA.address.toNat + classBytes slotA.cls ≤ c.toNat) →
      Allocated base bump' (pushFree lists' slotA.cls slotA.address) c m)
    (hpost : MemFrame mem mem' (fun y => AllocBytes context lists y ∨
      CellBytes b cls' y ∨ CellBytes slotA.address slotA.cls y ∨ AllocBytes context lists' y)) :
    ArrKindsPreserved H (Own.Rc.reusedHeap H lA newBody) addresses
      (placeAddr addresses H.size b) mem mem' := by
  have hlive : ∀ l refs mode body, l < H.size →
      (Own.Rc.reusedHeap H lA newBody).cell? l = some (.live refs mode body) →
      ∃ r0 m0 b0, H.cell? l = some (.live r0 m0 b0) := by
    intro l refs mode body hl hc'
    rw [Own.Rc.reusedHeap_cell hlALt] at hc'
    by_cases heq : l = lA
    · subst heq; simp [Nat.ne_of_lt hl] at hc'
    · simp only [Nat.ne_of_lt hl, ↓reduceIte, Ne.symm heq] at hc'
      exact ⟨refs, mode, body, hc'⟩
  refine memFrame_arrKindsPreserved_of_live h
    (fun l hl => by simp [placeAddr, Nat.ne_of_lt hl]) hpost hlive ?_
  intro slot l hsm hsk ⟨refs, mode, body, hc'⟩ x hx1 hx2 ht
  have hneL : l ≠ lA := by
    intro heq; subst heq
    rw [Own.Rc.reusedHeap_cell hlALt] at hc'
    simp [Nat.ne_of_lt hlALt] at hc'
  have halloc := h.idle.slot_allocated hsm (by rw [hsk]; intro hc; cases hc)
  have h16 := h.idle.slot_bytes_pos hsm
  have hdisjA : slot.address.toNat + classBytes slot.cls ≤ slotA.address.toNat ∨
      slotA.address.toNat + classBytes slotA.cls ≤ slot.address.toNat := by
    obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hsm
    obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hsmA
    have hneIdx : i1 ≠ i2 := by intro e; subst e; rw [hskA] at hsk; cases hsk; exact hneL rfl
    exact h.idle.slot_disjoint i1 i2 slots[i1] slots[i2]
      (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi2) hneIdx
  rcases ht with hal | hcb | hca | hal2
  · exact halloc.not_allocBytes h.toArrayAllocator x (by omega) (by omega) hal
  · obtain ⟨hcb1, hcb2⟩ := hcb
    have hdisjB : slot.address.toNat + classBytes slot.cls ≤ b.toNat ∨
        b.toNat + classBytes cls' ≤ slot.address.toNat := by
      rcases hstep with ⟨hhead, _, rfl⟩ | ⟨_, rfl, rfl, rfl⟩
      · obtain ⟨sb, hsbM, rfl, rfl, hsbFree⟩ :=
          h.idle.free_placed cls' b (by rw [hhead]; exact List.mem_cons_self)
        obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hsm
        obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hsbM
        have hneIdx : i1 ≠ i2 := by intro e; subst e; rw [hsbFree] at hsk; cases hsk
        exact h.idle.slot_disjoint i1 i2 slots[i1] slots[i2]
          (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi2) hneIdx
      · left; exact (h.idle.slot_valid slot hsm).2.2.2.2.2
    rcases hdisjB with hd | hd <;> omega
  · obtain ⟨hca1, hca2⟩ := hca
    rcases hdisjA with hd | hd <;> omega
  · -- `AllocBytes context lists' x` implies `AllocBytes context (pushFree lists' slotA.cls slotA.address) x`
    have halloc' := hkeep slot.address (classBytes slot.cls) halloc hdisjA
    have hal2' : AllocBytes context (pushFree lists' slotA.cls slotA.address) x := by
      rcases hal2 with hc | ⟨cls0, a0, hmem0, hx0⟩
      · exact Or.inl hc
      · right; refine ⟨cls0, a0, ?_, hx0⟩
        unfold pushFree
        by_cases hc : cls0 = slotA.cls
        · subst hc; simp [hmem0]
        · simp [hc, hmem0]
    exact halloc'.not_allocBytes hal' x (by omega) (by omega) hal2'

private theorem reusedHeap_cell_at' {H : Heap nc} {l : Nat} {b : Body} (hl : l < H.size) (k : Nat) :
    (Own.Rc.reusedHeap H l b).cell? k =
      if k = H.size then some (.live 1 .dyn b)
      else if k = l then some .dead
      else H.cell? k := by
  rw [Own.Rc.reusedHeap_cell hl]
  by_cases h1 : k = H.size
  · simp [h1]
  · by_cases h2 : k = l
    · subst h2; simp [h1]
    · simp [h1, h2, Ne.symm h2]

private theorem dynCount_reusedHeap' {H : Heap nc} {l : Nat} {b : Body} (hl : l < H.size) (k : Nat) :
    dynCount (Own.Rc.reusedHeap H l b) k =
      if k = H.size then 1
      else if k = l then 0
      else dynCount H k := by
  unfold dynCount
  rw [reusedHeap_cell_at' hl k]
  by_cases h1 : k = H.size
  · simp [h1]
  · by_cases h2 : k = l
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem edgeCount_reusedHeap' {H : Heap nc} {l : Nat} {body b : Body}
    (hc : H.cell? l = some (.live 1 .dyn body)) (k : Nat) :
    edgeCount (Own.Rc.reusedHeap H l b) k + refsIn k body.fields =
      edgeCount H k + refsIn k b.fields := by
  have hl : l < H.size := Own.Proof.cell?_some hc
  have h1 : Own.Rc.reusedHeap H l b = ((setCell H l .dead).alloc .rc b).2 := rfl
  rw [h1, Own.Rc.edgeCount_alloc]
  have h2 := Own.Rc.edgeCount_free hc k
  omega

private theorem unique_edgeCount_zero' {H : Heap nc} {external : Nat → Nat} {l : Nat} {body : Body}
    (hbal : Balance H external []) (hc : H.cell? l = some (.live 1 .dyn body))
    (hext : 1 ≤ external l) : edgeCount H l = 0 ∧ external l = 1 := by
  have hb := hbal l
  simp only [dynCount, hc, refsIn, Nat.add_zero] at hb
  omega

private theorem refused_of_not_room' {bump limit : Word} {lists : Nat → List Word} {k : ElemKind} {n : Nat}
    (hcap : n ≤ k.maxCap) (hno : ¬ AllocRoom bump limit lists k n) : Refused bump limit lists k n := by
  right; refine ⟨hcap, ?_⟩
  unfold AllocRoom at hno
  cases hl : lists (allocClass k n) with
  | nil => exact ⟨rfl, Nat.lt_of_not_ge (fun hle => hno (Or.inr hle))⟩
  | cons a as => exact absurd (Or.inl (by simp [hl])) hno

theorem refused_of_not_can {bump limit : Word} {lists : Nat → List Word} {k : ElemKind} {n : Nat}
    (hno : ¬ (n ≤ k.maxCap ∧ AllocRoom bump limit lists k n)) : Refused bump limit lists k n := by
  by_cases hcap : k.maxCap < n
  · exact Or.inl hcap
  · exact refused_of_not_room' (by omega) (fun hr => hno ⟨by omega, hr⟩)

private theorem packed_arr_eq_kind {H : Heap nc} {addresses : AddressMap} {mem : Memory}
    {external : Nat → Nat} {context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {pw : X86.Width} {a : RVal} {wA : Word} {vs : List RVal}
    (hc0 : ∀ c, a = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hwA : valueWord addresses a = some wA)
    (has : a.asArr H = some vs)
    (hkA : ∀ l, a = .loc l → LiveArrKind addresses mem l (.packed pw)) :
    (a = .ctor0 (Fir.arrInfo 0) ∧ vs = [] ∧ wA = 1 ∧ Cond.holds .tnz .w64 wA 1 = true) ∨
    (∃ l refs cap bodyA slotA xs,
      a = .loc l ∧ H.cell? l = some (.live refs .dyn bodyA) ∧
      bodyA.ctor = Fir.arrInfo bodyA.fields.length ∧ vs = bodyA.fields ∧ 0 < bodyA.fields.length ∧
      slotA ∈ slots ∧ slotA.kind = .live l ∧ addresses l = some slotA.address ∧
      wA = slotA.address ∧ Cond.holds .tnz .w64 wA 1 = false ∧
      ArrCell mem slotA.address refs slotA.cls cap (.packed pw) xs ∧
      ListRel (arrElemRel addresses (.packed pw)) bodyA.fields xs) := by
  rcases arrCell_of_asArr h hHok hc0 hwA has with
    h0 | ⟨l, refs, cap, k0, bodyA, slotA, xs, _, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, heven, hacA, hrelA⟩
  · exact Or.inl h0
  · have hkEq : k0 = .packed pw := LiveArrKind.eq_of_arrCell haA hacA (hkA l rfl)
    subst hkEq
    exact Or.inr ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl,
      heven, hacA, hrelA⟩

private theorem packed_reuse_balance {H : Heap nc} {external : Nat → Nat}
    {l : Nat} {bodyA : Body} {us : List RVal} {pw : X86.Width} {addresses : AddressMap} {ws : List Word}
    (hbal : Balance H external [])
    (hcA : H.cell? l = some (.live 1 .dyn bodyA))
    (hextL : 1 ≤ external l)
    (hrelA : ∀ k, refsIn k bodyA.fields = 0)
    (hrelU : ListRel (arrElemRel addresses (.packed pw)) us ws) :
    Balance (Own.Rc.reusedHeap H l (Own.Plain.arrBody us))
      (fun k => external k - refsIn k [.loc l] + refsIn k [.loc H.size]) [] := by
  have hlLt : l < H.size := Own.Proof.cell?_some hcA
  obtain ⟨hedgeL, hext1⟩ := unique_edgeCount_zero' hbal hcA hextL
  intro k
  have hb0 := hbal k
  simp only [refsIn, Nat.add_zero] at hb0 ⊢
  rw [dynCount_reusedHeap' hlLt k]
  have hru := listRel_arrElemRel_packed_refsIn hrelU k
  have hra := hrelA k
  have hedge : edgeCount (Own.Rc.reusedHeap H l (Own.Plain.arrBody us)) k = edgeCount H k := by
    have h0 := edgeCount_reusedHeap' (b := Own.Plain.arrBody us) hcA k
    simp only [Own.Plain.arrBody, hru, hra, Nat.add_zero] at h0
    exact h0
  rw [hedge]
  by_cases hk : k = H.size
  · subst hk
    rw [Own.Rc.dynCount_fresh H] at hb0
    have hneL : ¬ RVal.loc l = RVal.loc H.size := fun e => by cases e; omega
    simp only [↓reduceIte, hneL] at hb0 ⊢; omega
  · by_cases hkl : k = l
    · subst hkl
      have hneSz : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
      simp only [hk, ↓reduceIte, hneSz, Nat.add_zero] at hb0 ⊢; omega
    · have hneSz : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
      have hneL : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hkl rfl
      simp only [hk, hkl, ↓reduceIte, hneSz, hneL, Nat.add_zero] at hb0 ⊢; omega

/-! ## Section 2: `wrapGetRawK` (`.ok` and `.trap`) -/

theorem wrapGetRawK_spec_ok
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width}
    {fn : FunId} (hfn : P.funcs[fn]? = some (wrapGetRawK (t.forKind (.packed pw)) (.packed pw)))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed pw) .get) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem (.packed pw) .get vs)
    (heval : Own.Plain.evalArr H .get vs = .ok (res, H')) :
    ∃ w0 w1, ws = [w0, w1] ∧
      ArrCallOutcomeK P fn (env2 w0 w1) (.packed pw) .get H H' res addresses mem
        (arrNextExternal external .get vs res) context base bump limit slots := by
  match vs, heval with
  | [a, idx], heval =>
    cases hargs with
    | cons hwA h1 => cases h1 with
    | cons hwIdx h2 => cases h2 with | nil =>
      rename_i wA wIdx
      obtain ⟨j, rfl, hj64, rfl⟩ := hwIdx
      cases has : a.asArr H with
      | none =>
        simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat, Own.PVal.asArr, has] at heval
      | some fs =>
        simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat,
          Own.PVal.asArr, has, Option.map_some] at heval
        cases hget : fs[j]? with
        | none =>
          have hgetM : (fs.map Own.PVal.val)[j]? = none := by simp [hget]
          simp [hgetM] at heval
        | some v =>
          have hgetM : (fs.map Own.PVal.val)[j]? = some (.val v) := by simp [hget]
          simp only [hgetM, Own.Plain.consumedVals, Own.Plain.arrSig, Own.Plain.placeVal, dropAll,
            Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          rcases packed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hwA has hkIn with
            ⟨_, rfl, _, _⟩ |
            ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, _, _, _, _, rfl, heven, hacA, hrelA⟩
          · simp at hget
          · have hjLt : j < bodyA.fields.length := (List.getElem?_eq_some_iff.mp hget).1
            have hvEq : bodyA.fields[j] = v := (List.getElem?_eq_some_iff.mp hget).2
            have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
            have hjX : j < xs.length := by omega
            have hrelJ : arrElemRel addresses (.packed pw) v xs[j] := by
              rw [← hvEq]; exact listRel_get hrelA j hjLt hjX
            have hgetR := get_returns (ctx := context) (hok.packedGet pw) hacA.arrRead hjX
            have hext : arrNextExternal external .get [.loc l, .lit (.nat j)] v = external := by
              funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
            refine ⟨slotA.address, UInt64.ofNat j, rfl, Or.inl ⟨xs[j], mem, bump, addresses, slots, lists, 1,
              ?_, h.congr_external hext.symm, ReservedKept.refl slots, hrelJ, fun _ _ => rfl,
              ArrKindsPreserved.refl H addresses mem, trivial, rfl, rfl⟩⟩
            refine returns1_of_star (lbl := 2) (env' := (env2 slotA.address (UInt64.ofNat j)).insert 2 xs[j])
              hfn rfl rfl (by arg_eval) (fun rest => ?_)
            refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval)
              heven (evalArgs_nil _) rfl rfl ?_
            exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
              (evalArgs2 (by unfold env2; arg_eval) (by unfold env2; arg_eval))
              (hok.packedGet pw) rfl hgetR (.refl _) rfl
  | [], heval | [_], heval | _ :: _ :: _ :: _, heval =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

theorem wrapGetRawK_spec_trap
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width}
    {fn : FunId} (hfn : P.funcs[fn]? = some (wrapGetRawK (t.forKind (.packed pw)) (.packed pw)))
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed pw) .get) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem (.packed pw) .get vs)
    (htrap : Own.Plain.evalArr H .get vs = .trap) :
    ∃ w0 w1, ws = [w0, w1] ∧ ArrTrapOutcome P fn (env2 w0 w1) mem context := by
  match vs, htrap with
  | [a, idx], htrap =>
    cases hargs with
    | cons hwA h1 => cases h1 with
    | cons hwIdx h2 => cases h2 with | nil =>
      rename_i wA wIdx
      obtain ⟨j, rfl, hj64, rfl⟩ := hwIdx
      cases has : a.asArr H with
      | none =>
        simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat, Own.PVal.asArr, has] at htrap
      | some fs =>
        simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat,
          Own.PVal.asArr, has, Option.map_some] at htrap
        cases hget : fs[j]? with
        | some v =>
          have hgetM : (fs.map Own.PVal.val)[j]? = some (.val v) := by simp [hget]
          simp [hgetM, Own.Plain.consumedVals, Own.Plain.arrSig, dropAll, Sem.Result.ofOption] at htrap
        | none =>
          have hjGe : fs.length ≤ j := List.getElem?_eq_none_iff.mp hget
          rcases packed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hwA has hkIn with
            ⟨rfl, rfl, rfl, hodd⟩ |
            ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, _, _, _, _, rfl, heven, hacA, hrelA⟩
          · refine ⟨1, UInt64.ofNat j, rfl, fun rest => ⟨0, fun clock => ?_⟩⟩
            exact Sem.Reaches.star
              (star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval)
                hodd (evalArgs_nil _) rfl rfl (.refl _))
              (reaches_trap_blk hfn rfl rfl rfl)
          · have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
            have hjGeX : xs.length ≤ j := by omega
            refine ⟨slotA.address, UInt64.ofNat j, rfl, fun rest => ⟨1, fun clock => ?_⟩⟩
            have hpre : Sem.Star (semStep P)
                (State.mk mem context ({ fn, label := 0, pos := 0, env := env2 slotA.address (UInt64.ofNat j) } :: rest)) 0
                (State.mk mem context ({ fn, label := 2, pos := 0, env := env2 slotA.address (UInt64.ofNat j) } :: rest)) :=
              star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval)
                heven (evalArgs_nil _) rfl rfl (.refl _)
            have hcall := reaches_call (context := context) (lbl := 2) (pos := 0) (env := env2 slotA.address (UInt64.ofNat j))
              (rest := rest) (k := clock) hfn rfl (by body_pos) rfl
              (evalArgs2 (by unfold env2; arg_eval) (by unfold env2; arg_eval))
              (hok.packedGet pw) rfl (get_traps (ctx := context) (hok.packedGet pw) hacA.arrRead hjGeX hj64 _ clock)
            have hcomb := Sem.Reaches.star hpre hcall
            rwa [show clock + 1 + 0 = clock + 1 by omega] at hcomb
  | [], htrap | [_], htrap | _ :: _ :: _ :: _, htrap =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at htrap

/-! ## Section 3: `wrapSetRawK` (`.trap` and `.ok`) -/

theorem wrapSetRawK_spec_trap
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width}
    {fn : FunId} (hfn : P.funcs[fn]? = some (wrapSetRawK (t.forKind (.packed pw)) (.packed pw)))
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed pw) .set) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem (.packed pw) .set vs)
    (htrap : Own.Plain.evalArr H .set vs = .trap) :
    ∃ w0 w1 w2, ws = [w0, w1, w2] ∧ ArrTrapOutcome P fn (env3 w0 w1 w2) mem context := by
  match vs, htrap with
  | [a, idx, v], htrap =>
    cases hargs with
    | cons hwA h1 => cases h1 with
    | cons hwIdx h2 => cases h2 with
    | cons hwV h3 => cases h3 with | nil =>
      rename_i wA wIdx wV
      obtain ⟨j, rfl, hj64, rfl⟩ := hwIdx
      cases has : a.asArr H with
      | none => simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat, Own.PVal.asArr, has] at htrap
      | some fs =>
        have hge : fs.length ≤ j := by
          by_cases hlt : j < fs.length
          · exfalso
            simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat,
              Own.PVal.asArr, has, Option.map_some, List.length_map, hlt, ↓reduceIte,
              ← List.map_set, Own.Plain.pvals_map, Own.Plain.placeArr] at htrap
            cases hu : fs.set j v with
            | nil =>
              have hlen0 : (fs.set j v).length = 0 := by rw [hu]; rfl
              rw [List.length_set] at hlen0; omega
            | cons u us =>
              simp only [hu] at htrap
              cases hin : Own.Plain.inPlace H .set [a, .lit (.nat j), v] with
              | some p =>
                simp only [hin, Own.Plain.placeInPlace] at htrap
                cases hre : reuseCell H p.1 (Own.Plain.arrBody (u :: us)) with
                | none => simp [hre] at htrap
                | some q =>
                  rw [hre] at htrap
                  cases hd : dropAll q.2 p.2 <;> simp [hd, Sem.Result.ofOption] at htrap
              | none =>
                simp only [hin, Own.Plain.placeCopy] at htrap
                cases hi : Own.Plain.incList H (u :: us) with
                | none => simp [hi] at htrap
                | some H₁ =>
                  rw [hi] at htrap
                  cases hd : dropAll (H₁.alloc .rc (Own.Plain.arrBody (u :: us))).2
                    (Own.Plain.consumedVals (Own.Plain.arrSig .set).args [a, .lit (.nat j), v]) <;>
                    simp [hd, Sem.Result.ofOption] at htrap
          · omega
        rcases packed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hwA has hkIn with
          ⟨rfl, rfl, rfl, hodd⟩ |
          ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, _, _, _, _, rfl, heven, hacA, hrelA⟩
        · refine ⟨1, UInt64.ofNat j, wV, rfl, fun rest => ⟨0, fun clock => ?_⟩⟩
          exact Sem.Reaches.star
            (star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval)
              hodd (evalArgs_nil _) rfl rfl (.refl _))
            (reaches_trap_blk hfn rfl rfl rfl)
        · have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
          refine ⟨slotA.address, UInt64.ofNat j, wV, rfl, fun rest => ⟨1, fun clock => ?_⟩⟩
          have hpre : Sem.Star (semStep P)
              (State.mk mem context ({ fn, label := 0, pos := 0, env := env3 slotA.address (UInt64.ofNat j) wV } :: rest)) 0
              (State.mk mem context ({ fn, label := 2, pos := 0, env := env3 slotA.address (UInt64.ofNat j) wV } :: rest)) :=
            star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval)
              heven (evalArgs_nil _) rfl rfl (.refl _)
          have hcall := reaches_call (context := context) (lbl := 2) (pos := 0) (env := env3 slotA.address (UInt64.ofNat j) wV)
            (rest := rest) (k := clock) hfn rfl (by body_pos) rfl
            (evalArgs3 (by unfold env3; arg_eval) (by unfold env3; arg_eval) (by unfold env3; arg_eval))
            (hok.packedSet pw) rfl (set_traps (ctx := context) (hok.packedSet pw) hacA.arrRead (by omega) hj64 _ clock)
          have hcomb := Sem.Reaches.star hpre hcall
          rwa [show clock + 1 + 0 = clock + 1 by omega] at hcomb
  | [], htrap | [_], htrap | [_, _], htrap | _ :: _ :: _ :: _ :: _, htrap =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at htrap

theorem wrapSetRawK_spec_ok
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width}
    {fn : FunId} (hfn : P.funcs[fn]? = some (wrapSetRawK (t.forKind (.packed pw)) (.packed pw)))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig .set).args vs) ≤ external k)
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed pw) .set) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem (.packed pw) .set vs)
    (heval : Own.Plain.evalArr H .set vs = .ok (res, H')) :
    ∃ w0 w1 w2, ws = [w0, w1, w2] ∧
      ArrCallOutcomeK P fn (env3 w0 w1 w2) (.packed pw) .set H H' res addresses mem
        (arrNextExternal external .set vs res) context base bump limit slots := by
  match vs, heval with
  | [a, idx, v], heval =>
    cases hargs with
    | cons hwA h1 => cases h1 with
    | cons hwIdx h2 => cases h2 with
    | cons hwV h3 => cases h3 with | nil =>
      rename_i wA wIdx wV
      obtain ⟨j, rfl, hj64, rfl⟩ := hwIdx
      dsimp only [ArrResRel] at hwV
      have hfitsV : (ElemKind.packed pw).Fits wV := arrElemRel_packed_fits hwV
      have hnlV : ∀ l, v ≠ .loc l := arrElemRel_packed_not_loc hwV
      cases has : a.asArr H with
      | none => simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat, Own.PVal.asArr, has] at heval
      | some fs =>
        have hjLt : j < fs.length := by
          by_cases hlt : j < fs.length
          · exact hlt
          · exfalso
            simp [Own.Plain.evalArr, List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat,
              Own.PVal.asArr, has, hlt] at heval
        have hplace : Own.Plain.placeArr H .set [a, .lit (.nat j), v] (fs.set j v) = .ok (res, H') := by
          simpa [Own.Plain.evalArr, List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat, Own.PVal.asArr,
            has, hjLt, ← List.map_set, Own.Plain.pvals_map] using heval
        rcases packed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hwA has hkIn with
          ⟨_, rfl, _, _⟩ |
          ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, heven, hacA, hrelA⟩
        · simp at hjLt
        · have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
          have hjX : j < xs.length := by omega
          have hrelSet : ListRel (arrElemRel addresses (.packed pw)) (bodyA.fields.set j v) (xs.set j wV) :=
            listRel_set hrelA hwV
          have hnlSet := listRel_arrElemRel_packed_nonloc hrelSet
          have hvbSet : ∀ u ∈ bodyA.fields.set j v, Own.Plain.Bounded H.size u := fun u hu => by
            cases hu_eq : u with
            | loc ch => exact absurd hu_eq (hnlSet u hu ch)
            | lit _ | ctor0 _ | erased => trivial
          have hflSet : ∀ ch, .loc ch ∈ bodyA.fields.set j v → ∃ cr cb, H.cell? ch = some (.live cr .dyn cb) :=
            fun ch hm => absurd rfl (hnlSet (.loc ch) hm ch)
          have hneSet : 0 < (bodyA.fields.set j v).length := by simp; omega
          have hextL : 1 ≤ external l := by
            have := hcons l; simp [Own.Plain.consumedVals, Own.Plain.arrSig, refsIn] at this; omega
          have hrefsV : ∀ k, refsIn k [v] = 0 := fun k => by
            cases hv : v with | loc ch => exact absurd hv (hnlV ch) | lit _ | ctor0 _ | erased => simp [refsIn]
          have hto2 : ∀ rest : List Frame, Sem.Star (semStep P)
              (State.mk mem context ({ fn, label := 0, pos := 0, env := env3 slotA.address (UInt64.ofNat j) wV } :: rest)) 0
              (State.mk mem context ({ fn, label := 2, pos := 0, env := env3 slotA.address (UInt64.ofNat j) wV } :: rest)) :=
            fun rest => star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval)
              heven (evalArgs_nil _) rfl rfl (.refl _)
          have hrefsPos := (hHok l refs .dyn bodyA hcA).2.1
          by_cases huniq : refs = 1
          · subst huniq
            have hconsInPlace : Own.Plain.inPlace H .set [.loc l, .lit (.nat j), v] =
                some (l, [bodyA.fields[j]]) := by
              simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, List.getElem?_eq_getElem hjLt]
            obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := bodyA.fields.set j v)
              (by intro e; rw [e] at hneSet; simp at hneSet)
            rw [husEq] at hplace; simp only [Own.Plain.placeArr] at hplace
            simp only [← husEq, hconsInPlace, Own.Plain.placeInPlace] at hplace
            have hreEq : reuseCell H l (Own.Plain.arrBody (bodyA.fields.set j v)) =
                some (.loc H.size, Own.Rc.reusedHeap H l (Own.Plain.arrBody (bodyA.fields.set j v))) := by
              simp [reuseCell, Own.Rc.reusedHeap, hcA, Own.Heap.alloc]; exact Own.Rc.setCell_size H l .dead
            rw [hreEq] at hplace
            have hdropOld : dropAll (Own.Rc.reusedHeap H l (Own.Plain.arrBody (bodyA.fields.set j v)))
                [bodyA.fields[j]] = some (Own.Rc.reusedHeap H l (Own.Plain.arrBody (bodyA.fields.set j v))) :=
              dropAll_nonloc (arrElemRel_packed_not_loc (listRel_get hrelA j hjLt hjX))
            simp only [hdropOld, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
            obtain ⟨rfl, rfl⟩ := hplace
            obtain ⟨hsetRet, hac'⟩ := set_unique_packed (ctx := context) (hok.packedSet pw) hacA hjX hfitsV
            let mem' := mem.write pw (elemAddr slotA.address (.packed pw) j) wV
            have hfr : MemFrame mem mem'
                (fun y => slotA.address.toNat + 8 ≤ y ∧ y < slotA.address.toNat + classBytes slotA.cls) := by
              have hs := hacA.shell
              obtain ⟨hja, hjb⟩ := hs.elem_toNat (show j < cap by have := hs.size_le; omega)
              have hbw : pw.bytes = (ElemKind.packed pw).bytes := rfl
              have hfit := hs.fit; have hpl := hs.payload_le
              refine (MemFrame.write mem pw (elemAddr slotA.address (.packed pw) j) wV (by rw [hja]; omega)).mono ?_
              intro y hy; unfold Span at hy; rw [hja] at hy
              have : arrayPayloadOffset = 24 := rfl; omega
            have hbal' := packed_reuse_balance h.idle.balance hcA hextL
              (listRel_arrElemRel_packed_refsIn hrelA) hrelSet
            obtain ⟨sIdx, hsIdx, hsEq⟩ := List.getElem_of_mem hsmA
            have hready' := (h.replace_unique_arr hHok hcA trivial hneSet hreEq
              (hsEq ▸ List.getElem?_eq_getElem hsIdx) hskA haA hac' hrelSet hvbSet
              (fun u hu => hnlSet u hu l) (hfr.mono (fun y ⟨h1, h2⟩ => ⟨by omega, h2⟩))
              (fun ch hm => absurd rfl (hnlSet (.loc ch) hm ch)) hbal').1
            have hlive' : ∀ l' r' m' b', l' < H.size →
                (Own.Rc.reusedHeap H l (Own.Plain.arrBody (bodyA.fields.set j v))).cell? l' = some (.live r' m' b') →
                ∃ r0 m0 b0, H.cell? l' = some (.live r0 m0 b0) := by
              intro l' r' m' b' hl' hc'
              rw [reusedHeap_cell_at' (Own.Proof.cell?_some hcA) l'] at hc'
              by_cases heq : l' = l
              · subst heq; simp [Nat.ne_of_lt hl'] at hc'
              · simp only [Nat.ne_of_lt hl', heq, ↓reduceIte] at hc'; exact ⟨r', m', b', hc'⟩
            have hak' := h.unique_inplace_arrKindsPreserved hsmA hskA hfr hlive'
            have hnewKind : LiveArrKind (placeAddr addresses H.size slotA.address) mem' H.size (.packed pw) :=
              LiveArrKind.of_arrCell (placeAddr_new addresses H.size slotA.address) hac'
            have hext : (fun k => external k - refsIn k [.loc l] + refsIn k [.loc H.size]) =
                arrNextExternal external .set [.loc l, .lit (.nat j), v] (.loc H.size) := by
              funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn, hnlV k]
            refine ⟨slotA.address, UInt64.ofNat j, wV, rfl, Or.inl ⟨slotA.address, mem', bump,
              placeAddr addresses H.size slotA.address, _, lists, 1, ?_, hready'.congr_external hext, (ReservedKept.set (slots := slots) (idx := sIdx) (s := slotA) (hsEq ▸ List.getElem?_eq_getElem hsIdx) (fun hk => by rw [hskA] at hk; cases hk) _),
              placeAddr_new addresses H.size slotA.address,
              fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind, hfr.readable, hfr.writable⟩⟩
            refine returns1_of_star (lbl := 2)
              (env' := (env3 slotA.address (UInt64.ofNat j) wV).insert 3 slotA.address)
              hfn rfl rfl (by arg_eval) (fun rest => ?_)
            refine star_cast ((hto2 rest).trans (c' := 1) ?_) (by omega)
            exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
              (evalArgs3 (by unfold env3; arg_eval) (by unfold env3; arg_eval) (by unfold env3; arg_eval))
              (hok.packedSet pw) rfl hsetRet (.refl _) rfl
          · -- Shared (`refs > 1`)
            have hsh : 1 < refs := by omega
            have hnoInPlace : Own.Plain.inPlace H .set [.loc l, .lit (.nat j), v] = none := by
              simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, show refs ≠ 1 by omega]
            obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := bodyA.fields.set j v)
              (by intro e; rw [e] at hneSet; simp at hneSet)
            rw [husEq] at hplace; simp only [Own.Plain.placeArr] at hplace
            simp only [← husEq, hnoInPlace, Own.Plain.placeCopy] at hplace
            have hinc0 : Own.Plain.incList H (bodyA.fields.set j v) = some H :=
              listRel_arrElemRel_packed_incList hrelSet
            have hdropSh : dropAll (H.alloc .rc (Own.Plain.arrBody (bodyA.fields.set j v))).2 [.loc l, v] =
                some (setCell (H.alloc .rc (Own.Plain.arrBody (bodyA.fields.set j v))).2 l (.live (refs - 1) .dyn bodyA)) := by
              have hlLt : l < H.size := Own.Proof.cell?_some hcA
              have hcA1 : (H.alloc .rc (Own.Plain.arrBody (bodyA.fields.set j v))).2.cell? l =
                  some (.live refs .dyn bodyA) := by
                rw [(Own.Proof.Ext.alloc .rc H _).2 l hlLt]; exact hcA
              rw [dropAll_shared_cons hcA1 hsh, dropAll_nonloc hnlV]
            simp only [hinc0, Own.Plain.consumedVals, Own.Plain.arrSig, hdropSh, Option.map_some,
              Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
            obtain ⟨rfl, rfl⟩ := hplace
            by_cases hroom : AllocRoom bump limit lists (.packed pw) xs.length
            · have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
              obtain ⟨b, mem', bump', lists', hsetRet, hcb, hacA', halloc', _, _, _, hpost, hstep⟩ :=
                set_shared_packed_step (hok.packedSet pw) (hok.packedFns pw) h.toArrayAllocator
                  hacA hsh hallocA hjX hfitsV hroom
              have hbal' : Balance (setCell (H.alloc .rc (Own.Plain.arrBody (bodyA.fields.set j v))).2 l
                  (.live (refs - 1) .dyn bodyA))
                  (fun k => external k - refsIn k [.loc l] + refsIn k [.loc H.size]) [] := by
                have hlLt : l < H.size := Own.Proof.cell?_some hcA
                intro k
                have hb0 := h.idle.balance k
                simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
                  List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
                have hhl : l < (H.alloc .rc (Own.Plain.arrBody (bodyA.fields.set j v))).2.size := by
                  rw [Own.Proof.alloc_size]; omega
                have hdy : dynCount (setCell (H.alloc .rc (Own.Plain.arrBody (bodyA.fields.set j v))).2 l
                    (.live (refs - 1) .dyn bodyA)) k =
                    if k = H.size then 1 else if k = l then refs - 1 else dynCount H k := by
                  unfold dynCount; rw [Own.Rc.setCell_cell _ l _ hhl k]
                  by_cases hkl : l = k
                  · subst hkl; simp [Nat.ne_of_lt hlLt]
                  · simp only [hkl, ↓reduceIte, Ne.symm hkl]
                    by_cases hks : k = H.size
                    · subst hks; simp [Own.Proof.alloc_cell, Own.AllocPol.mode]
                    · by_cases hlt : k < H.size
                      · rw [(Own.Proof.Ext.alloc .rc H _).2 k hlt]; simp [hks]
                      · have hnone : H.cell? k = none := Array.getElem?_eq_none (by unfold Own.Heap.size at *; omega)
                        rw [alloc_cell_none (by omega), hnone]; simp [hks]
                have hed : edgeCount (setCell (H.alloc .rc (Own.Plain.arrBody (bodyA.fields.set j v))).2 l
                    (.live (refs - 1) .dyn bodyA)) k = edgeCount H k := by
                  have hcA1 : (H.alloc .rc (Own.Plain.arrBody (bodyA.fields.set j v))).2.cell? l =
                      some (.live refs .dyn bodyA) := by
                    rw [(Own.Proof.Ext.alloc .rc H _).2 l hlLt]; exact hcA
                  rw [Own.Rc.edgeCount_set_count hcA1, Own.Rc.edgeCount_alloc]
                  simp [Own.Plain.arrBody, listRel_arrElemRel_packed_refsIn hrelSet k]
                rw [hdy, hed]
                by_cases hks : k = H.size
                · subst hks; rw [Own.Rc.dynCount_fresh H] at hb0
                  have hneL : ¬ RVal.loc l = RVal.loc H.size := fun e => by cases e; omega
                  simp only [↓reduceIte, hneL] at hb0 ⊢; omega
                · by_cases hkl : k = l
                  · subst hkl
                    have hneS : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hks rfl
                    simp only [hks, ↓reduceIte, hneS, dynCount, hcA, Nat.add_zero] at hb0 ⊢; omega
                  · have hneS : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hks rfl
                    have hneL : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hkl rfl
                    simp only [hks, hkl, ↓reduceIte, hneS, hneL, Nat.add_zero] at hb0 ⊢; omega
              obtain ⟨slots', hkept', hready'⟩ := h.install_fresh_arr_dec_kept hHok trivial hcA hsh haA hacA'
                ⟨hctorA, hneA, hrelA⟩ trivial hneSet hstep halloc' hcb hrelSet hvbSet hpost hflSet hbal'
              have hak' := h.allocStep_dec_arrKindsPreserved hsmA hstep hpost (fun l' r' m' b' hl' hc' => by
                have hlLt : l < H.size := Own.Proof.cell?_some hcA
                have hhl : l < (H.alloc .rc (Own.Plain.arrBody (bodyA.fields.set j v))).2.size := by
                  rw [Own.Proof.alloc_size]; omega
                rw [Own.Rc.setCell_cell _ l (.live (refs - 1) .dyn bodyA) hhl l'] at hc'
                by_cases hll : l = l'
                · subst hll; exact ⟨refs, .dyn, bodyA, hcA⟩
                · simp only [hll, ↓reduceIte] at hc'
                  rw [(Own.Proof.Ext.alloc .rc H _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩)
              have hnewKind : LiveArrKind (placeAddr addresses H.size b) mem' H.size (.packed pw) :=
                LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcb
              have hext : (fun k => external k - refsIn k [.loc l] + refsIn k [.loc H.size]) =
                  arrNextExternal external .set [.loc l, .lit (.nat j), v] (.loc H.size) := by
                funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn, hnlV k]
              refine ⟨slotA.address, UInt64.ofNat j, wV, rfl, Or.inl ⟨b, mem', bump',
                placeAddr addresses H.size b, slots', lists', copyCharges (.packed pw) xs.length + 6, ?_, hready'.congr_external hext, hkept',
                placeAddr_new addresses H.size b, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
                hak', hnewKind, hpost.readable, hpost.writable⟩⟩
              refine returns1_of_star (lbl := 2)
                (env' := (env3 slotA.address (UInt64.ofNat j) wV).insert 3 b)
                hfn rfl rfl (by arg_eval) (fun rest => ?_)
              refine star_cast ((hto2 rest).trans (c' := copyCharges (.packed pw) xs.length + 6) ?_) (by omega)
              exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                (evalArgs3 (by unfold env3; arg_eval) (by unfold env3; arg_eval) (by unfold env3; arg_eval))
                (hok.packedSet pw) rfl hsetRet (.refl _) (by omega)
            · have href := refused_of_not_room' hacA.len_le_maxCap hroom
              refine ⟨slotA.address, UInt64.ofNat j, wV, rfl, ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ⟨4, fun clock => ?_⟩)⟩
              have hcall := reaches_call (lbl := 2) (pos := 0) (env := env3 slotA.address (UInt64.ofNat j) wV)
                (rest := rest) (k := clock + 2 + 1) hfn rfl (by body_pos) rfl
                (evalArgs3 (by unfold env3; arg_eval) (by unfold env3; arg_eval) (by unfold env3; arg_eval))
                (hok.packedSet pw) rfl
                (set_shared_packed_refuses (hok.packedSet pw) (hok.packedFns pw) h.toArrayAllocator hacA hsh hjX href _ clock)
              have hcomb := Sem.Reaches.star (hto2 rest) hcall
              rwa [show clock + 2 + 1 + 1 + 0 = clock + 4 by omega] at hcomb
  | [], heval | [_], heval | [_, _], heval | _ :: _ :: _ :: _ :: _, heval =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-! ## Section 4: `wrapPushRawK` -/

theorem wrapPushRawK_spec
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width}
    {fn : FunId} (hfn : P.funcs[fn]? = some (wrapPushRawK (t.forKind (.packed pw)) (.packed pw)))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig .push).args vs) ≤ external k)
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed pw) .push) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem (.packed pw) .push vs)
    (heval : Own.Plain.evalArr H .push vs = .ok (res, H')) :
    ∃ w0 w1, ws = [w0, w1] ∧
      ArrCallOutcomeK P fn (env2 w0 w1) (.packed pw) .push H H' res addresses mem
        (arrNextExternal external .push vs res) context base bump limit slots := by
  match vs, heval with
  | [a, v], heval =>
    cases hargs with
    | cons hwA h1 => cases h1 with
    | cons hwV h2 => cases h2 with | nil =>
      rename_i wA wV
      dsimp only [ArrResRel] at hwV
      have hfitsV : (ElemKind.packed pw).Fits wV := arrElemRel_packed_fits hwV
      have hnlV : ∀ l, v ≠ .loc l := arrElemRel_packed_not_loc hwV
      have hrefsV : ∀ k, refsIn k [v] = 0 := fun k => by
        cases hv : v with | loc ch => exact absurd hv (hnlV ch) | lit _ | ctor0 _ | erased => simp [refsIn]
      cases has : a.asArr H with
      | none => simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, has] at heval
      | some fs =>
        have hplace : Own.Plain.placeArr H .push [a, v] (fs ++ [v]) = .ok (res, H') := by
          simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, has,
            Option.map_some] at heval
          rw [show List.map Own.PVal.val fs ++ [Own.PVal.val v] = (fs ++ [v]).map Own.PVal.val by simp,
            Own.Plain.pvals_map] at heval
          exact heval
        have hfn' : P.funcs[fn]? = some
            { name := s!"rt_rc_arr_push{wrapKindSuffix (.packed pw)}"
              params := [0, 1]
              results := 1
              blocks := #[
                { term := .br .tnz .w64 (IxCC.Rt.Rc.Procs.v 0) (i 1) (to 1) (to 2) },
                { body := #[
                    .call [2] (t.forKind (.packed pw)).ops.alloc [i 1],
                    .store pw (cellAddr 2 24) (IxCC.Rt.Rc.Procs.v 1),
                    .store .w64 (cellAddr 2 8) (i 1)]
                  term := .ret [IxCC.Rt.Rc.Procs.v 2] },
                { body := #[.call [3] (t.forKind (.packed pw)).push [IxCC.Rt.Rc.Procs.v 0, IxCC.Rt.Rc.Procs.v 1]]
                  term := .ret [IxCC.Rt.Rc.Procs.v 3] }] } := by
          simpa [wrapPushRawK, wrapPushK, ElemKind.isBoxed, ElemKind.width] using hfn
        rcases packed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hwA has hkIn with
          ⟨rfl, rfl, rfl, hodd⟩ |
          ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, heven, hacA, hrelA⟩
        · -- Empty array `1` → block 1: alloc 1, store pw at +24, store 1 at +8
          have hnoInPlace : Own.Plain.inPlace H .push [.ctor0 (Fir.arrInfo 0), v] = none := rfl
          simp only [List.nil_append, Own.Plain.placeArr, hnoInPlace, Own.Plain.placeCopy] at hplace
          have hinc0 : Own.Plain.incList H [v] = some H :=
            listRel_arrElemRel_packed_incList (ListRel.cons hwV .nil)
          have hdrop0 : dropAll (H.alloc .rc (Own.Plain.arrBody [v])).2 [.ctor0 (Fir.arrInfo 0), v] =
              some (H.alloc .rc (Own.Plain.arrBody [v])).2 := by
            rw [dropAll_nonloc_cons (fun _ hc => by cases hc), dropAll_nonloc hnlV]
          simp only [hinc0, Own.Plain.consumedVals, Own.Plain.arrSig, hdrop0, Option.map_some,
            Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
          obtain ⟨rfl, rfl⟩ := hplace
          have h1cap : 1 ≤ (ElemKind.packed pw).maxCap := by cases pw <;> decide
          have hto1 : ∀ rest : List Frame, Sem.Star (semStep P)
              (State.mk mem context ({ fn, label := 0, pos := 0, env := env2 1 wV } :: rest)) 0
              (State.mk mem context ({ fn, label := 1, pos := 0, env := env2 1 wV } :: rest)) := fun rest =>
            star_br_true_fwd hfn' rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) hodd
              (evalArgs_nil _) rfl rfl (.refl _)
          by_cases hroom : AllocRoom bump limit lists (.packed pw) 1
          · obtain ⟨b, m1, bump', lists', hallocRet, hD⟩ :=
              alloc_returns (hok.packedFns pw).alloc (hok.packedFns pw).classFor
                (hok.packedFns pw).classWords h.toArrayAllocator h1cap hroom
            have hcap1 : 0 < (ElemKind.packed pw).capOfClass (allocClass (.packed pw) 1) :=
              Nat.lt_of_lt_of_le (by omega) (allocClass_spec (.packed pw) h1cap).2.2
            obtain ⟨hw1, hw2, _⟩ := hD.cell.push_writes hcap1 wV
            have hcb := hD.cell.pushElem hcap1 hfitsV
            simp only [List.nil_append] at hcb
            have h24 : elemAddr b (.packed pw) 0 = b + 24 := by
              unfold elemAddr arrayPayloadOffset; simp
            simp only [List.length_nil, Nat.zero_add, ElemKind.width] at hw1 hw2 hcb
            rw [h24] at hw1 hw2 hcb
            let m2 := m1.write pw (b + 24) wV
            let m3 := m2.write .w64 (b + 8) 1
            have hcls1 := allocClass_spec (.packed pw) h1cap
            have hbs := hD.cell.shell
            have hbfit := hbs.fit; have hb24 := hbs.classBytes_ge_24; have hpl := hbs.payload_le
            have hbw : pw.bytes = (ElemKind.packed pw).bytes := rfl
            have h1bytes : (ElemKind.packed pw).bytes ≤
                (ElemKind.packed pw).bytes * ((ElemKind.packed pw).capOfClass (allocClass (.packed pw) 1)) :=
              Nat.le_mul_of_pos_right _ hcap1
            have hb24' : (b + 24).toNat = b.toNat + 24 := by simpa using addr_toNat (a := b) (i := 24) (by omega)
            have hfr1 : MemFrame m1 m2 (CellBytes b (allocClass (.packed pw) 1)) := by
              refine (MemFrame.write m1 pw (b + 24) wV (by rw [hb24']; unfold arrayPayloadOffset at hpl; omega)).mono ?_
              intro y hy; unfold Span at hy; rw [hb24'] at hy; unfold arrayPayloadOffset at hpl
              exact ⟨by omega, by omega⟩
            have hfr2 : MemFrame m2 m3 (CellBytes b (allocClass (.packed pw) 1)) := by
              refine (MemFrame.write m2 .w64 (b + 8) 1 (by rw [hbs.off8]; simp [X86.Width.bytes]; omega)).mono ?_
              intro y hy; unfold Span at hy; rw [hbs.off8] at hy; simp [X86.Width.bytes] at hy
              exact ⟨by omega, by omega⟩
            have hpost : MemFrame mem m3 (fun y => AllocBytes context lists y ∨
                CellBytes b (allocClass (.packed pw) 1) y) :=
              hD.frame.trans ((hfr1.trans hfr2).mono (fun y hy => Or.inr hy))
            have hal3 : ArrayAllocator m3 context base bump' limit lists' :=
              hD.alloc.frame (hfr1.trans hfr2) (fun y hy => hD.allocated.not_allocBytes hD.alloc y hy.1 hy.2)
            have hrel1 : ListRel (arrElemRel addresses (.packed pw)) [v] [wV] := .cons hwV .nil
            have hbal' : Balance (H.alloc .rc (Own.Plain.arrBody [v])).2
                (fun k => external k + refsIn k [.loc H.size]) [] := by
              intro k; have hb0 := h.idle.balance k
              simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
                List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
              rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
              by_cases hk : k = H.size
              · subst hk; rw [Own.Rc.dynCount_fresh H] at hb0; simp [Own.Plain.arrBody, hrefsV]; omega
              · have hne' : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
                simp [hk, hne', Own.Plain.arrBody, hrefsV]; omega
            obtain ⟨slots', hkept', hready'⟩ := h.install_fresh_arr_kept hHok trivial (by simp) hD.step hal3 hcb hrel1
              (fun u hu => by rw [List.mem_singleton] at hu; subst hu; cases hu_eq : u with | loc ch => exact absurd hu_eq (hnlV ch) | _ => trivial)
              hpost (fun ch hm => by simp at hm; exact absurd hm.symm (hnlV ch)) hbal'
            have hak' := h.allocStep_arrKindsPreserved (H' := (H.alloc .rc (Own.Plain.arrBody [v])).2) hD.step hpost
              (fun l' r' m' b' hl' hc' => by
                rw [(Own.Proof.Ext.alloc .rc H _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩)
            have hnewKind : LiveArrKind (placeAddr addresses H.size b) m3 H.size (.packed pw) :=
              LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcb
            have hext : (fun k => external k + refsIn k [.loc H.size]) =
                arrNextExternal external .push [.ctor0 (Fir.arrInfo 0), v] (.loc H.size) := by
              funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn, hnlV k]
            refine ⟨1, wV, rfl, Or.inl ⟨b, m3, bump', placeAddr addresses H.size b, slots', lists', 3, ?_,
              hready'.congr_external hext, hkept', placeAddr_new addresses H.size b,
              fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind, hpost.readable, hpost.writable⟩⟩
            refine returns1_of_star (lbl := 1) (env' := (env2 1 wV).insert 2 b) hfn' rfl rfl (by arg_eval) (fun rest => ?_)
            refine star_cast ((hto1 rest).trans (c' := 3) ?_) (by omega)
            refine star_call1_wrap (c' := 0) hfn' rfl (by body_pos) rfl (evalArgs1 (by arg_eval))
              (hok.packedFns pw).alloc rfl hallocRet ?_ (by omega)
            refine star_store hfn' rfl (by body_pos) rfl
              (by simp [cellAddr, Addr.eval, dispWord]) (by unfold env2; arg_eval) hw1 ?_
            exact star_store hfn' rfl (by body_pos) rfl
              (cellAddr_eval_8 (by env_lookup)) (by arg_eval) hw2 (.refl _)
          · have href := refused_of_not_room' h1cap hroom
            refine ⟨1, wV, rfl, ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ⟨3, fun clock => ?_⟩)⟩
            have hcall := reaches_call (lbl := 1) (pos := 0) (env := env2 1 wV) (rest := rest)
              (k := clock + 2) hfn' rfl (by body_pos) rfl (evalArgs1 (by arg_eval))
              (hok.packedFns pw).alloc rfl
              (alloc_refuses (hok.packedFns pw).alloc (hok.packedFns pw).classFor
                (hok.packedFns pw).classWords h.toArrayAllocator (by decide) href _ clock)
            have hcomb := Sem.Reaches.star (hto1 rest) hcall
            rwa [show clock + 2 + 1 + 0 = clock + 3 by omega] at hcomb
        · -- Non-empty array `l` → block 2: call `Ops.push (.packed pw)`
          have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
          have hrelPush : ListRel (arrElemRel addresses (.packed pw)) (bodyA.fields ++ [v]) (xs ++ [wV]) :=
            listRel_append hrelA (.cons hwV .nil)
          have hnlPush := listRel_arrElemRel_packed_nonloc hrelPush
          have hvbPush : ∀ u ∈ bodyA.fields ++ [v], Own.Plain.Bounded H.size u := fun u hu => by
            cases hu_eq : u with
            | loc ch => exact absurd hu_eq (hnlPush u hu ch)
            | lit _ | ctor0 _ | erased => trivial
          have hflPush : ∀ ch, .loc ch ∈ bodyA.fields ++ [v] → ∃ cr cb, H.cell? ch = some (.live cr .dyn cb) :=
            fun ch hm => absurd rfl (hnlPush (.loc ch) hm ch)
          have hnePush : 0 < (bodyA.fields ++ [v]).length := by simp
          have hextL : 1 ≤ external l := by
            have := hcons l; simp [Own.Plain.consumedVals, Own.Plain.arrSig, refsIn] at this; omega
          have hto2 : ∀ rest : List Frame, Sem.Star (semStep P)
              (State.mk mem context ({ fn, label := 0, pos := 0, env := env2 slotA.address wV } :: rest)) 0
              (State.mk mem context ({ fn, label := 2, pos := 0, env := env2 slotA.address wV } :: rest)) := fun rest =>
            star_br_false_fwd hfn' rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval) heven
              (evalArgs_nil _) rfl rfl (.refl _)
          have hrefsPos := (hHok l refs .dyn bodyA hcA).2.1
          by_cases huniq : refs = 1
          · subst huniq
            have hconsInPlace : Own.Plain.inPlace H .push [.loc l, v] = some (l, []) := by
              simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA]
            obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := bodyA.fields ++ [v]) (by simp)
            rw [husEq] at hplace; simp only [Own.Plain.placeArr] at hplace
            have hreEq : reuseCell H l (Own.Plain.arrBody (bodyA.fields ++ [v])) =
                some (.loc H.size, Own.Rc.reusedHeap H l (Own.Plain.arrBody (bodyA.fields ++ [v]))) := by
              simp [reuseCell, Own.Rc.reusedHeap, hcA, Own.Heap.alloc]; exact Own.Rc.setCell_size H l .dead
            simp only [← husEq, hconsInPlace, Own.Plain.placeInPlace, hreEq, dropAll, Option.map_some,
              Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
            obtain ⟨rfl, rfl⟩ := hplace
            have hbal' := packed_reuse_balance h.idle.balance hcA hextL
              (listRel_arrElemRel_packed_refsIn hrelA) hrelPush
            have hext : (fun k => external k - refsIn k [.loc l] + refsIn k [.loc H.size]) =
                arrNextExternal external .push [.loc l, v] (.loc H.size) := by
              funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn, hnlV k]
            by_cases hroomCap : xs.length < cap
            · -- Unique in-place push!
              obtain ⟨hpushRet, hac'⟩ := push_unique_room (ctx := context) (hok.packedPush pw) hacA hroomCap hfitsV
              let mem' := (mem.write pw (elemAddr slotA.address (.packed pw) xs.length) wV).write .w64
                (slotA.address + 8) (UInt64.ofNat (xs.length + 1))
              have hfr : MemFrame mem mem'
                  (fun y => slotA.address.toNat + 8 ≤ y ∧ y < slotA.address.toNat + classBytes slotA.cls) := by
                have hs := hacA.shell
                obtain ⟨hja, hjb⟩ := hs.elem_toNat hroomCap
                have hbw : pw.bytes = (ElemKind.packed pw).bytes := rfl
                have hfit := hs.fit; have hpl := hs.payload_le; have h24 := hs.classBytes_ge_24
                have hf1 : MemFrame mem (mem.write pw (elemAddr slotA.address (.packed pw) xs.length) wV)
                    (fun y => slotA.address.toNat + 8 ≤ y ∧ y < slotA.address.toNat + classBytes slotA.cls) := by
                  refine (MemFrame.write mem pw (elemAddr slotA.address (.packed pw) xs.length) wV (by rw [hja]; omega)).mono ?_
                  intro y hy; unfold Span at hy; rw [hja] at hy; have : arrayPayloadOffset = 24 := rfl; omega
                have hf2 : MemFrame (mem.write pw (elemAddr slotA.address (.packed pw) xs.length) wV) mem'
                    (fun y => slotA.address.toNat + 8 ≤ y ∧ y < slotA.address.toNat + classBytes slotA.cls) := by
                  refine (MemFrame.write _ .w64 (slotA.address + 8) (UInt64.ofNat (xs.length + 1))
                    (by rw [hs.off8]; simp [X86.Width.bytes]; omega)).mono ?_
                  intro y hy; unfold Span at hy; rw [hs.off8] at hy; simp [X86.Width.bytes] at hy; omega
                exact hf1.trans hf2
              obtain ⟨sIdx, hsIdx, hsEq⟩ := List.getElem_of_mem hsmA
              have hready' := (h.replace_unique_arr hHok hcA trivial hnePush hreEq
                (hsEq ▸ List.getElem?_eq_getElem hsIdx) hskA haA hac' hrelPush hvbPush
                (fun u hu => hnlPush u hu l) (hfr.mono (fun y ⟨h1, h2⟩ => ⟨by omega, h2⟩))
                (fun ch hm => absurd rfl (hnlPush (.loc ch) hm ch)) hbal').1
              have hlive' : ∀ l' r' m' b', l' < H.size →
                  (Own.Rc.reusedHeap H l (Own.Plain.arrBody (bodyA.fields ++ [v]))).cell? l' = some (.live r' m' b') →
                  ∃ r0 m0 b0, H.cell? l' = some (.live r0 m0 b0) := by
                intro l' r' m' b' hl' hc'
                rw [reusedHeap_cell_at' (Own.Proof.cell?_some hcA) l'] at hc'
                by_cases heq : l' = l
                · subst heq; simp [Nat.ne_of_lt hl'] at hc'
                · simp only [Nat.ne_of_lt hl', heq, ↓reduceIte] at hc'; exact ⟨r', m', b', hc'⟩
              have hak' := h.unique_inplace_arrKindsPreserved hsmA hskA hfr hlive'
              have hnewKind : LiveArrKind (placeAddr addresses H.size slotA.address) mem' H.size (.packed pw) :=
                LiveArrKind.of_arrCell (placeAddr_new addresses H.size slotA.address) hac'
              refine ⟨slotA.address, wV, rfl, Or.inl ⟨slotA.address, mem', bump,
                placeAddr addresses H.size slotA.address, _, lists, 1, ?_, hready'.congr_external hext, (ReservedKept.set (slots := slots) (idx := sIdx) (s := slotA) (hsEq ▸ List.getElem?_eq_getElem hsIdx) (fun hk => by rw [hskA] at hk; cases hk) _),
                placeAddr_new addresses H.size slotA.address,
                fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind, hfr.readable, hfr.writable⟩⟩
              refine returns1_of_star (lbl := 2) (env' := (env2 slotA.address wV).insert 3 slotA.address)
                hfn' rfl rfl (by arg_eval) (fun rest => ?_)
              refine star_cast ((hto2 rest).trans (c' := 1) ?_) (by omega)
              exact star_call1_wrap (c' := 0) hfn' rfl (by body_pos) rfl
                (evalArgs2 (by unfold env2; arg_eval) (by unfold env2; arg_eval))
                (hok.packedPush pw) rfl hpushRet (.refl _) rfl
            · -- Unique full (`xs.length = cap`) → grow or refuse!
              have hcapEq : cap = xs.length := by have := hacA.shell.size_le; omega
              subst hcapEq
              by_cases hcan : xs.length < (ElemKind.packed pw).maxCap ∧
                  AllocRoom bump limit lists (.packed pw) (growCap (.packed pw) xs.length)
              · obtain ⟨hltMax, hroomG⟩ := hcan
                have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
                obtain ⟨b, mem', bump', lists', hpushRet, hcb, hal', _, hkeep, hpost, hstep⟩ :=
                  push_grow_step (hok.packedPush pw) (hok.packedFns pw) h.toArrayAllocator
                    hacA hallocA hltMax hfitsV hroomG
                obtain ⟨slots', hkept', hready'⟩ := h.grow_unique_arr_kept hHok hcA hsmA hskA haA trivial hnePush
                  hreEq hstep hal' hcb hrelPush hvbPush hpost
                  (fun ch hm => absurd rfl (hnlPush (.loc ch) hm ch)) hbal'
                have hak' := h.grow_unique_arrKindsPreserved (newBody := Own.Plain.arrBody (bodyA.fields ++ [v]))
                  hsmA hskA (Own.Proof.cell?_some hcA) hstep hal' hkeep hpost
                have hnewKind : LiveArrKind (placeAddr addresses H.size b) mem' H.size (.packed pw) :=
                  LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcb
                refine ⟨slotA.address, wV, rfl, Or.inl ⟨b, mem', bump',
                  placeAddr addresses H.size b, slots', pushFree lists' slotA.cls slotA.address,
                  copyCharges (.packed pw) xs.length + 5, ?_, hready'.congr_external hext, hkept', placeAddr_new addresses H.size b,
                  fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind,
                  hpost.readable, hpost.writable⟩⟩
                refine returns1_of_star (lbl := 2) (env' := (env2 slotA.address wV).insert 3 b)
                  hfn' rfl rfl (by arg_eval) (fun rest => ?_)
                refine star_cast ((hto2 rest).trans (c' := copyCharges (.packed pw) xs.length + 5) ?_) (by omega)
                exact star_call1_wrap (c' := 0) hfn' rfl (by body_pos) rfl
                  (evalArgs2 (by unfold env2; arg_eval) (by unfold env2; arg_eval))
                  (hok.packedPush pw) rfl hpushRet (.refl _) (by omega)
              · have href : Refused bump limit lists (.packed pw) (growCap (.packed pw) xs.length) := by
                  by_cases hltMax : xs.length < (ElemKind.packed pw).maxCap
                  · exact refused_of_not_room' (growCap_spec (.packed pw) hltMax).2
                      (fun hr => hcan ⟨hltMax, hr⟩)
                  · left
                    have heqMax : xs.length = (ElemKind.packed pw).maxCap := by
                      have := hacA.len_le_maxCap; omega
                    rw [heqMax]; cases pw <;> decide
                refine ⟨slotA.address, wV, rfl, ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ⟨4, fun clock => ?_⟩)⟩
                have hcall := reaches_call (lbl := 2) (pos := 0) (env := env2 slotA.address wV) (rest := rest)
                  (k := clock + 2 + 1) hfn' rfl (by body_pos) rfl
                  (evalArgs2 (by unfold env2; arg_eval) (by unfold env2; arg_eval))
                  (hok.packedPush pw) rfl
                  (push_grow_refuses (hok.packedPush pw) (hok.packedFns pw) h.toArrayAllocator hacA href _ clock)
                have hcomb := Sem.Reaches.star (hto2 rest) hcall
                rwa [show clock + 2 + 1 + 1 + 0 = clock + 4 by omega] at hcomb
          · -- Shared (`refs > 1`)
            have hsh : 1 < refs := by omega
            have hnoInPlace : Own.Plain.inPlace H .push [.loc l, v] = none := by
              simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, show refs ≠ 1 by omega]
            obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := bodyA.fields ++ [v]) (by simp)
            rw [husEq] at hplace; simp only [Own.Plain.placeArr] at hplace
            simp only [← husEq, hnoInPlace, Own.Plain.placeCopy] at hplace
            have hinc0 : Own.Plain.incList H (bodyA.fields ++ [v]) = some H :=
              listRel_arrElemRel_packed_incList hrelPush
            have hdropSh : dropAll (H.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [v]))).2 [.loc l, v] =
                some (setCell (H.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [v]))).2 l (.live (refs - 1) .dyn bodyA)) := by
              have hlLt : l < H.size := Own.Proof.cell?_some hcA
              have hcA1 : (H.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [v]))).2.cell? l =
                  some (.live refs .dyn bodyA) := by
                rw [(Own.Proof.Ext.alloc .rc H _).2 l hlLt]; exact hcA
              rw [dropAll_shared_cons hcA1 hsh, dropAll_nonloc hnlV]
            simp only [hinc0, Own.Plain.consumedVals, Own.Plain.arrSig, hdropSh, Option.map_some,
              Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
            obtain ⟨rfl, rfl⟩ := hplace
            by_cases hcan : xs.length < (ElemKind.packed pw).maxCap ∧
                AllocRoom bump limit lists (.packed pw) (xs.length + 1)
            · obtain ⟨hltMax, hroom⟩ := hcan
              have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
              obtain ⟨b, mem', bump', lists', hpushRet, hcb, hacA', halloc', _, _, _, hpost, hstep⟩ :=
                push_shared_packed_step (hok.packedPush pw) (hok.packedFns pw) h.toArrayAllocator
                  hacA hsh hallocA hltMax hfitsV hroom
              have hbal' : Balance (setCell (H.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [v]))).2 l
                  (.live (refs - 1) .dyn bodyA))
                  (fun k => external k - refsIn k [.loc l] + refsIn k [.loc H.size]) [] := by
                have hlLt : l < H.size := Own.Proof.cell?_some hcA
                intro k
                have hb0 := h.idle.balance k
                simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
                  List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
                have hhl : l < (H.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [v]))).2.size := by
                  rw [Own.Proof.alloc_size]; omega
                have hdy : dynCount (setCell (H.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [v]))).2 l
                    (.live (refs - 1) .dyn bodyA)) k =
                    if k = H.size then 1 else if k = l then refs - 1 else dynCount H k := by
                  unfold dynCount; rw [Own.Rc.setCell_cell _ l _ hhl k]
                  by_cases hkl : l = k
                  · subst hkl; simp [Nat.ne_of_lt hlLt]
                  · simp only [hkl, ↓reduceIte, Ne.symm hkl]
                    by_cases hks : k = H.size
                    · subst hks; simp [Own.Proof.alloc_cell, Own.AllocPol.mode]
                    · by_cases hlt : k < H.size
                      · rw [(Own.Proof.Ext.alloc .rc H _).2 k hlt]; simp [hks]
                      · have hnone : H.cell? k = none := Array.getElem?_eq_none (by unfold Own.Heap.size at *; omega)
                        rw [alloc_cell_none (by omega), hnone]; simp [hks]
                have hed : edgeCount (setCell (H.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [v]))).2 l
                    (.live (refs - 1) .dyn bodyA)) k = edgeCount H k := by
                  have hcA1 : (H.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [v]))).2.cell? l =
                      some (.live refs .dyn bodyA) := by
                    rw [(Own.Proof.Ext.alloc .rc H _).2 l hlLt]; exact hcA
                  rw [Own.Rc.edgeCount_set_count hcA1, Own.Rc.edgeCount_alloc]
                  simp [Own.Plain.arrBody, listRel_arrElemRel_packed_refsIn hrelPush k]
                rw [hdy, hed]
                by_cases hks : k = H.size
                · subst hks; rw [Own.Rc.dynCount_fresh H] at hb0
                  have hneL : ¬ RVal.loc l = RVal.loc H.size := fun e => by cases e; omega
                  simp only [↓reduceIte, hneL] at hb0 ⊢; omega
                · by_cases hkl : k = l
                  · subst hkl
                    have hneS : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hks rfl
                    simp only [hks, ↓reduceIte, hneS, dynCount, hcA, Nat.add_zero] at hb0 ⊢; omega
                  · have hneS : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hks rfl
                    have hneL : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hkl rfl
                    simp only [hks, hkl, ↓reduceIte, hneS, hneL, Nat.add_zero] at hb0 ⊢; omega
              obtain ⟨slots', hkept', hready'⟩ := h.install_fresh_arr_dec_kept hHok trivial hcA hsh haA hacA'
                ⟨hctorA, hneA, hrelA⟩ trivial hnePush hstep halloc' hcb hrelPush hvbPush hpost hflPush hbal'
              have hak' := h.allocStep_dec_arrKindsPreserved hsmA hstep hpost (fun l' r' m' b' hl' hc' => by
                have hlLt : l < H.size := Own.Proof.cell?_some hcA
                have hhl : l < (H.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [v]))).2.size := by
                  rw [Own.Proof.alloc_size]; omega
                rw [Own.Rc.setCell_cell _ l (.live (refs - 1) .dyn bodyA) hhl l'] at hc'
                by_cases hll : l = l'
                · subst hll; exact ⟨refs, .dyn, bodyA, hcA⟩
                · simp only [hll, ↓reduceIte] at hc'
                  rw [(Own.Proof.Ext.alloc .rc H _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩)
              have hnewKind : LiveArrKind (placeAddr addresses H.size b) mem' H.size (.packed pw) :=
                LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcb
              have hext : (fun k => external k - refsIn k [.loc l] + refsIn k [.loc H.size]) =
                  arrNextExternal external .push [.loc l, v] (.loc H.size) := by
                funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn, hnlV k]
              refine ⟨slotA.address, wV, rfl, Or.inl ⟨b, mem', bump',
                placeAddr addresses H.size b, slots', lists', copyCharges (.packed pw) xs.length + 6, ?_, hready'.congr_external hext, hkept',
                placeAddr_new addresses H.size b, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
                hak', hnewKind, hpost.readable, hpost.writable⟩⟩
              refine returns1_of_star (lbl := 2) (env' := (env2 slotA.address wV).insert 3 b)
                hfn' rfl rfl (by arg_eval) (fun rest => ?_)
              refine star_cast ((hto2 rest).trans (c' := copyCharges (.packed pw) xs.length + 6) ?_) (by omega)
              exact star_call1_wrap (c' := 0) hfn' rfl (by body_pos) rfl
                (evalArgs2 (by unfold env2; arg_eval) (by unfold env2; arg_eval))
                (hok.packedPush pw) rfl hpushRet (.refl _) (by omega)
            · have href := refused_of_not_can (k := .packed pw) (n := xs.length + 1) (fun ⟨hc, hr⟩ => hcan ⟨by omega, hr⟩)
              refine ⟨slotA.address, wV, rfl, ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ⟨4, fun clock => ?_⟩)⟩
              have hcall := reaches_call (lbl := 2) (pos := 0) (env := env2 slotA.address wV) (rest := rest)
                (k := clock + 2 + 1) hfn' rfl (by body_pos) rfl
                (evalArgs2 (by unfold env2; arg_eval) (by unfold env2; arg_eval))
                (hok.packedPush pw) rfl
                (push_shared_packed_refuses (hok.packedPush pw) (hok.packedFns pw) h.toArrayAllocator hacA hsh href _ clock)
              have hcomb := Sem.Reaches.star (hto2 rest) hcall
              rwa [show clock + 2 + 1 + 1 + 0 = clock + 4 by omega] at hcomb
  | [], heval | [_], heval | _ :: _ :: _ :: _, heval =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-! ## Section 5: `wrapPopK` (Packed) -/

theorem wrapPopK_packed_spec
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width}
    {fn : FunId} (hfn : P.funcs[fn]? = some (wrapPopK (t.forKind (.packed pw)) (.packed pw)))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig .pop).args vs) ≤ external k)
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed pw) .pop) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem (.packed pw) .pop vs)
    (heval : Own.Plain.evalArr H .pop vs = .ok (res, H')) :
    ∃ w0, ws = [w0] ∧
      ArrCallOutcomeK P fn (env1 w0) (.packed pw) .pop H H' res addresses mem
        (arrNextExternal external .pop vs res) context base bump limit slots := by
  match vs, heval with
  | [a], heval =>
    cases hargs with
    | cons hwA h1 => cases h1 with | nil =>
      rename_i wA
      cases has : a.asArr H with
      | none => simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, has] at heval
      | some fs =>
        have hplace : Own.Plain.placeArr H .pop [a] fs.dropLast = .ok (res, H') := by
          have hmap : (fs.map Own.PVal.val).dropLast = fs.dropLast.map Own.PVal.val := by
            rw [List.dropLast_eq_take, List.dropLast_eq_take, List.length_map, List.map_take]
          simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, has,
            Option.map_some] at heval
          rw [hmap, Own.Plain.pvals_map] at heval
          exact heval
        have hfn' : P.funcs[fn]? = some
            { name := s!"rt_rc_arr_pop{wrapKindSuffix (.packed pw)}"
              params := [0]
              results := 1
              blocks := #[
                { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
                { term := .ret [i 1] },
                { body := #[.call [1] (t.forKind (.packed pw)).size [v 0]]
                  term := .br .eq .w64 (v 1) (i 1) (to 3) (to 4) },
                { body := #[.call [] (t.forKind (.packed pw)).ops.dec [v 0]]
                  term := .ret [i 1] },
                { body := #[.call [2] (t.forKind (.packed pw)).pop [v 0]]
                  term := .ret [v 2] }] } := by
          simpa [wrapPopK, ElemKind.isBoxed] using hfn
        rcases packed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hwA has hkIn with
          ⟨rfl, rfl, rfl, hodd⟩ |
          ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, heven, hacA, hrelA⟩
        · -- Empty `1` → block 1 returns `1`
          simp only [List.dropLast_nil, Own.Plain.placeArr, Own.Plain.consumedVals, Own.Plain.arrSig,
            dropAll_nonloc (v := .ctor0 (Fir.arrInfo 0)) (fun _ hc => by cases hc), Option.map_some,
            Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
          obtain ⟨rfl, rfl⟩ := hplace
          have hext : arrNextExternal external .pop [.ctor0 (Fir.arrInfo 0)] (.ctor0 (Fir.arrInfo 0)) = external := by
            funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
          refine ⟨1, rfl, Or.inl ⟨1, mem, bump, addresses, slots, lists, 0, ?_, h.congr_external hext.symm, ReservedKept.refl slots,
            valueWord_emptyArr addresses, fun _ _ => rfl, ArrKindsPreserved.refl H addresses mem, trivial, rfl, rfl⟩⟩
          refine returns1_of_star (lbl := 1) (env' := env1 1) hfn' rfl rfl (by arg_eval) (fun rest => ?_)
          exact star_br_true_fwd hfn' rfl rfl rfl rfl
            (by unfold env1; arg_eval) (by arg_eval) hodd (evalArgs_nil _) rfl rfl (.refl _)
        · -- Non-empty `l` → block 2 calls `Ops.size`
          have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
          have hszRet := size_returns (ctx := context) hok.size hacA.arrRead
          have hextL : 1 ≤ external l := by
            have := hcons l; simp [Own.Plain.consumedVals, Own.Plain.arrSig, refsIn] at this; omega
          have hto2 : ∀ rest : List Frame, Sem.Star (semStep P)
              (State.mk mem context (Frame.mk fn 0 0 (env1 slotA.address) [] :: rest)) 1
              (State.mk mem context (Frame.mk fn 2 1
                ((env1 slotA.address).insert 1 (UInt64.ofNat xs.length)) [] :: rest)) := fun rest => by
            refine star_br_false_fwd hfn' rfl rfl rfl rfl
              (by unfold env1; arg_eval) (by arg_eval) heven (evalArgs_nil _) rfl rfl ?_
            exact star_call1_wrap (c' := 0) hfn' rfl (by body_pos) rfl (evalArgs1 (by unfold env1; arg_eval))
              hok.size rfl hszRet (.refl _) rfl
          by_cases h1 : xs.length = 1
          · -- Size 1 → block 3: `decArr`, return `1`
            have hdropNil : bodyA.fields.dropLast = [] := by
              cases hbf : bodyA.fields with
              | nil => simp [hbf] at hneA
              | cons u us =>
                have : us.length = 0 := by rw [hbf] at hlenEq; simp at hlenEq; omega
                cases us with | nil => rfl | cons _ _ => simp at this
            rw [hdropNil] at hplace
            simp only [Own.Plain.placeArr, Own.Plain.consumedVals, Own.Plain.arrSig] at hplace
            have hready' := h.congr_external (external' := fun k => (external k - refsIn k [.loc l]) + refsIn k [.loc l]) (by
              funext k; by_cases hk : l = k
              · subst hk; simp [refsIn]; omega
              · have hne : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hk rfl
                simp [refsIn, hne])
            have hdecP : P.funcs[(t.forKind (.packed pw)).ops.dec]? = some Gen.decArr := by
              change P.funcs[(t.packed pw).ops.dec]? = _; rw [hok.packedDec pw]; exact hok.dec
            obtain ⟨H₁, mem', slots', lists', cd, hkept1, hd1, hready1, hprot1, htag1, hdecRet⟩ :=
              decArr_release_unified_tags_kept hdecP hready' haA
            simp only [hd1, Sem.Result.ofOption, Option.map_some, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
            obtain ⟨rfl, rfl⟩ := hplace
            have heq1 : Cond.holds .eq .w64 (UInt64.ofNat xs.length) (UInt64.ofNat 1) = true := by
              rw [h1]; decide
            have hext : (fun k => external k - refsIn k [.loc l]) =
                arrNextExternal external .pop [.loc l] (.ctor0 (Fir.arrInfo 0)) := by
              funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
            refine ⟨slotA.address, rfl, Or.inl ⟨1, mem', bump, addresses, slots', lists', 1 + (cd + 1), ?_,
              hready1.congr_external hext, hkept1, valueWord_emptyArr addresses, fun _ _ => rfl,
              TagPreserved.to_arrKindsPreserved (fun _ _ => rfl) htag1, trivial,
              hprot1.readable, hprot1.writable⟩⟩
            refine returns1_of_star (lbl := 3)
              (env' := (env1 slotA.address).insert 1 (UInt64.ofNat xs.length)) hfn'
              rfl rfl (by arg_eval) (fun rest => ?_)
            refine star_cast ((hto2 rest).trans (c' := cd + 1) ?_) (by omega)
            refine star_br_true_fwd hfn' rfl rfl rfl rfl (by arg_eval) (by arg_eval)
              heq1 (evalArgs_nil _) rfl rfl ?_
            exact star_call0_eq (c' := 0) hfn' rfl (by body_pos) rfl (evalArgs1 (by unfold env1; arg_eval))
              hdecP rfl hdecRet (.refl _) (by omega)
          · -- Size ≥ 2 → block 4: 1-result `Ops.pop (.packed pw)`
            have hge2 : 2 ≤ xs.length := by omega
            have hneDrop : 0 < bodyA.fields.dropLast.length := by simp; omega
            have hneXs : xs ≠ [] := by intro e; rw [e] at hge2; simp at hge2
            have hne1 : Cond.holds .eq .w64 (UInt64.ofNat xs.length) (UInt64.ofNat 1) = false := by
              have hlt := hacA.arrRead.len_lt
              rw [cond_eq_w64]
              exact beq_false_of_ne (fun hq => by
                have := congrArg UInt64.toNat hq
                rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)] at this; omega)
            have hto4 : ∀ rest : List Frame, Sem.Star (semStep P)
                (State.mk mem context (Frame.mk fn 0 0 (env1 slotA.address) [] :: rest)) 1
                (State.mk mem context (Frame.mk fn 4 0
                  ((env1 slotA.address).insert 1 (UInt64.ofNat xs.length)) [] :: rest)) := fun rest =>
              (hto2 rest).trans (c' := 0)
                (star_br_false_fwd hfn' rfl rfl rfl rfl (by arg_eval) (by arg_eval)
                  hne1 (evalArgs_nil _) rfl rfl (.refl _))
            have hrelDrop : ListRel (arrElemRel addresses (.packed pw)) bodyA.fields.dropLast xs.dropLast := by
              rw [List.dropLast_eq_take, List.dropLast_eq_take, hlenEq]; exact listRel_take hrelA (xs.length - 1)
            have hnlDrop := listRel_arrElemRel_packed_nonloc hrelDrop
            have hvbDrop : ∀ u ∈ bodyA.fields.dropLast, Own.Plain.Bounded H.size u := fun u hu => by
              cases hu_eq : u with
              | loc ch => exact absurd hu_eq (hnlDrop u hu ch)
              | lit _ | ctor0 _ | erased => trivial
            have hflDrop : ∀ ch, .loc ch ∈ bodyA.fields.dropLast → ∃ cr cb, H.cell? ch = some (.live cr .dyn cb) :=
              fun ch hm => absurd rfl (hnlDrop (.loc ch) hm ch)
            have hrefsPos := (hHok l refs .dyn bodyA hcA).2.1
            have hext : (fun k => external k - refsIn k [.loc l] + refsIn k [.loc H.size]) =
                arrNextExternal external .pop [.loc l] (.loc H.size) := by
              funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
            by_cases huniq : refs = 1
            · subst huniq
              have hconsInPlace : Own.Plain.inPlace H .pop [.loc l] = some (l, [bodyA.fields.getLast (by intro e; rw [e] at hneA; simp at hneA)]) := by
                have hgl : bodyA.fields.getLast? = some (bodyA.fields.getLast (by intro e; rw [e] at hneA; simp at hneA)) :=
                  List.getLast?_eq_some_getLast _
                simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, hgl]
              obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := bodyA.fields.dropLast)
                (by intro e; rw [e] at hneDrop; simp at hneDrop)
              rw [husEq] at hplace; simp only [Own.Plain.placeArr] at hplace
              simp only [← husEq, hconsInPlace, Own.Plain.placeInPlace] at hplace
              have hreEq : reuseCell H l (Own.Plain.arrBody bodyA.fields.dropLast) =
                  some (.loc H.size, Own.Rc.reusedHeap H l (Own.Plain.arrBody bodyA.fields.dropLast)) := by
                simp [reuseCell, Own.Rc.reusedHeap, hcA, Own.Heap.alloc]; exact Own.Rc.setCell_size H l .dead
              rw [hreEq] at hplace
              have hlastMem : bodyA.fields.getLast (by intro e; rw [e] at hneA; simp at hneA) ∈ bodyA.fields :=
                List.getLast_mem _
              have hdropLast : dropAll (Own.Rc.reusedHeap H l (Own.Plain.arrBody bodyA.fields.dropLast))
                  [bodyA.fields.getLast (by intro e; rw [e] at hneA; simp at hneA)] =
                  some (Own.Rc.reusedHeap H l (Own.Plain.arrBody bodyA.fields.dropLast)) :=
                dropAll_nonloc (listRel_arrElemRel_packed_nonloc hrelA _ hlastMem)
              simp only [hdropLast, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
              obtain ⟨rfl, rfl⟩ := hplace
              obtain ⟨hpopRet, hac'⟩ := pop_unique_packed (ctx := context) (hok.packedPop pw) hacA hneXs
              let mem' := mem.write .w64 (slotA.address + 8) (UInt64.ofNat (xs.length - 1))
              have hfr : MemFrame mem mem'
                  (fun y => slotA.address.toNat + 8 ≤ y ∧ y < slotA.address.toNat + classBytes slotA.cls) := by
                have hs := hacA.shell; have hfit := hs.fit; have h24 := hs.classBytes_ge_24
                refine (MemFrame.write mem .w64 (slotA.address + 8) (UInt64.ofNat (xs.length - 1))
                  (by rw [hs.off8]; simp [X86.Width.bytes]; omega)).mono ?_
                intro y hy; unfold Span at hy; rw [hs.off8] at hy; simp [X86.Width.bytes] at hy; omega
              have hbal' := packed_reuse_balance h.idle.balance hcA hextL
                (listRel_arrElemRel_packed_refsIn hrelA) hrelDrop
              obtain ⟨sIdx, hsIdx, hsEq⟩ := List.getElem_of_mem hsmA
              have hready' := (h.replace_unique_arr hHok hcA trivial hneDrop hreEq
                (hsEq ▸ List.getElem?_eq_getElem hsIdx) hskA haA hac' hrelDrop hvbDrop
                (fun u hu => hnlDrop u hu l) (hfr.mono (fun y ⟨h1, h2⟩ => ⟨by omega, h2⟩))
                (fun ch hm => absurd rfl (hnlDrop (.loc ch) hm ch)) hbal').1
              have hlive' : ∀ l' r' m' b', l' < H.size →
                  (Own.Rc.reusedHeap H l (Own.Plain.arrBody bodyA.fields.dropLast)).cell? l' = some (.live r' m' b') →
                  ∃ r0 m0 b0, H.cell? l' = some (.live r0 m0 b0) := by
                intro l' r' m' b' hl' hc'
                rw [reusedHeap_cell_at' (Own.Proof.cell?_some hcA) l'] at hc'
                by_cases heq : l' = l
                · subst heq; simp [Nat.ne_of_lt hl'] at hc'
                · simp only [Nat.ne_of_lt hl', heq, ↓reduceIte] at hc'; exact ⟨r', m', b', hc'⟩
              have hak' := h.unique_inplace_arrKindsPreserved hsmA hskA hfr hlive'
              have hnewKind : LiveArrKind (placeAddr addresses H.size slotA.address) mem' H.size (.packed pw) :=
                LiveArrKind.of_arrCell (placeAddr_new addresses H.size slotA.address) hac'
              refine ⟨slotA.address, rfl, Or.inl ⟨slotA.address, mem', bump,
                placeAddr addresses H.size slotA.address, _, lists, 2, ?_, hready'.congr_external hext, (ReservedKept.set (slots := slots) (idx := sIdx) (s := slotA) (hsEq ▸ List.getElem?_eq_getElem hsIdx) (fun hk => by rw [hskA] at hk; cases hk) _),
                placeAddr_new addresses H.size slotA.address,
                fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind, hfr.readable, hfr.writable⟩⟩
              refine returns1_of_star (lbl := 4)
                (env' := ((env1 slotA.address).insert 1 (UInt64.ofNat xs.length)).insert 2 slotA.address) hfn'
                rfl rfl (by arg_eval) (fun rest => ?_)
              refine star_cast ((hto4 rest).trans (c' := 1) ?_) (by omega)
              exact star_call1_wrap (c' := 0) hfn' rfl (by body_pos) rfl (evalArgs1 (by unfold env1; arg_eval))
                (hok.packedPop pw) rfl hpopRet (.refl _) rfl
            · -- Shared (`refs > 1`)
              have hsh : 1 < refs := by omega
              have hnoInPlace : Own.Plain.inPlace H .pop [.loc l] = none := by
                simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, show refs ≠ 1 by omega]
              obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := bodyA.fields.dropLast)
                (by intro e; rw [e] at hneDrop; simp at hneDrop)
              rw [husEq] at hplace; simp only [Own.Plain.placeArr] at hplace
              simp only [← husEq, hnoInPlace, Own.Plain.placeCopy] at hplace
              have hinc0 : Own.Plain.incList H bodyA.fields.dropLast = some H :=
                listRel_arrElemRel_packed_incList hrelDrop
              have hdropSh : dropAll (H.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2 [.loc l] =
                  some (setCell (H.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2 l (.live (refs - 1) .dyn bodyA)) := by
                have hlLt : l < H.size := Own.Proof.cell?_some hcA
                have hcA1 : (H.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2.cell? l =
                    some (.live refs .dyn bodyA) := by
                  rw [(Own.Proof.Ext.alloc .rc H _).2 l hlLt]; exact hcA
                exact dropAll_shared_loc hcA1 hsh
              simp only [hinc0, Own.Plain.consumedVals, Own.Plain.arrSig, hdropSh, Option.map_some,
                Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
              obtain ⟨rfl, rfl⟩ := hplace
              by_cases hroom : AllocRoom bump limit lists (.packed pw) (xs.length - 1)
              · have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
                obtain ⟨b, mem', bump', lists', hpopRet, hcb, hacA', halloc', _, _, _, hpost, hstep⟩ :=
                  pop_shared_packed_step (hok.packedPop pw) (hok.packedFns pw) h.toArrayAllocator
                    hacA hsh hallocA hneXs hroom
                have hbal' : Balance (setCell (H.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2 l
                    (.live (refs - 1) .dyn bodyA))
                    (fun k => external k - refsIn k [.loc l] + refsIn k [.loc H.size]) [] := by
                  have hlLt : l < H.size := Own.Proof.cell?_some hcA
                  intro k; have hb0 := h.idle.balance k
                  simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
                    List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
                  have hhl : l < (H.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2.size := by
                    rw [Own.Proof.alloc_size]; omega
                  have hdy : dynCount (setCell (H.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2 l
                      (.live (refs - 1) .dyn bodyA)) k =
                      if k = H.size then 1 else if k = l then refs - 1 else dynCount H k := by
                    unfold dynCount; rw [Own.Rc.setCell_cell _ l _ hhl k]
                    by_cases hkl : l = k
                    · subst hkl; simp [Nat.ne_of_lt hlLt]
                    · simp only [hkl, ↓reduceIte, Ne.symm hkl]
                      by_cases hks : k = H.size
                      · subst hks; simp [Own.Proof.alloc_cell, Own.AllocPol.mode]
                      · by_cases hlt : k < H.size
                        · rw [(Own.Proof.Ext.alloc .rc H _).2 k hlt]; simp [hks]
                        · have hnone : H.cell? k = none := Array.getElem?_eq_none (by unfold Own.Heap.size at *; omega)
                          rw [alloc_cell_none (by omega), hnone]; simp [hks]
                  have hed : edgeCount (setCell (H.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2 l
                      (.live (refs - 1) .dyn bodyA)) k = edgeCount H k := by
                    have hcA1 : (H.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2.cell? l =
                        some (.live refs .dyn bodyA) := by
                      rw [(Own.Proof.Ext.alloc .rc H _).2 l hlLt]; exact hcA
                    rw [Own.Rc.edgeCount_set_count hcA1, Own.Rc.edgeCount_alloc]
                    simp [Own.Plain.arrBody, listRel_arrElemRel_packed_refsIn hrelDrop k]
                  rw [hdy, hed]
                  by_cases hks : k = H.size
                  · subst hks; rw [Own.Rc.dynCount_fresh H] at hb0
                    have hneL : ¬ RVal.loc l = RVal.loc H.size := fun e => by cases e; omega
                    simp only [↓reduceIte, hneL] at hb0 ⊢; omega
                  · by_cases hkl : k = l
                    · subst hkl
                      have hneS : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hks rfl
                      simp only [hks, ↓reduceIte, hneS, dynCount, hcA, Nat.add_zero] at hb0 ⊢; omega
                    · have hneS : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hks rfl
                      have hneL : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hkl rfl
                      simp only [hks, hkl, ↓reduceIte, hneS, hneL, Nat.add_zero] at hb0 ⊢; omega
                obtain ⟨slots', hkept', hready'⟩ := h.install_fresh_arr_dec_kept hHok trivial hcA hsh haA hacA'
                  ⟨hctorA, hneA, hrelA⟩ trivial hneDrop hstep halloc' hcb hrelDrop hvbDrop hpost hflDrop hbal'
                have hak' := h.allocStep_dec_arrKindsPreserved hsmA hstep hpost (fun l' r' m' b' hl' hc' => by
                  have hlLt : l < H.size := Own.Proof.cell?_some hcA
                  have hhl : l < (H.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2.size := by
                    rw [Own.Proof.alloc_size]; omega
                  rw [Own.Rc.setCell_cell _ l (.live (refs - 1) .dyn bodyA) hhl l'] at hc'
                  by_cases hll : l = l'
                  · subst hll; exact ⟨refs, .dyn, bodyA, hcA⟩
                  · simp only [hll, ↓reduceIte] at hc'
                    rw [(Own.Proof.Ext.alloc .rc H _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩)
                have hnewKind : LiveArrKind (placeAddr addresses H.size b) mem' H.size (.packed pw) :=
                  LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcb
                refine ⟨slotA.address, rfl, Or.inl ⟨b, mem', bump', placeAddr addresses H.size b,
                  slots', lists', copyCharges (.packed pw) (xs.length - 1) + 7, ?_, hready'.congr_external hext, hkept',
                  placeAddr_new addresses H.size b, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
                  hak', hnewKind, hpost.readable, hpost.writable⟩⟩
                refine returns1_of_star (lbl := 4)
                  (env' := ((env1 slotA.address).insert 1 (UInt64.ofNat xs.length)).insert 2 b) hfn'
                  rfl rfl (by arg_eval) (fun rest => ?_)
                refine star_cast ((hto4 rest).trans (c' := copyCharges (.packed pw) (xs.length - 1) + 6) ?_) (by omega)
                exact star_call1_wrap (c' := 0) hfn' rfl (by body_pos) rfl (evalArgs1 (by unfold env1; arg_eval))
                  (hok.packedPop pw) rfl hpopRet (.refl _) (by omega)
              · have href := refused_of_not_room' (by have := hacA.len_le_maxCap; omega) hroom
                refine ⟨slotA.address, rfl, ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ⟨5, fun clock => ?_⟩)⟩
                have hcall := reaches_call (lbl := 4) (pos := 0)
                  (env := (env1 slotA.address).insert 1 (UInt64.ofNat xs.length)) (rest := rest)
                  (k := clock + 2 + 1) hfn' rfl (by body_pos) rfl (evalArgs1 (by unfold env1; arg_eval))
                  (hok.packedPop pw) rfl
                  (pop_shared_packed_refuses (hok.packedPop pw) (hok.packedFns pw) h.toArrayAllocator hacA hsh hneXs href _ clock)
                have hcomb := Sem.Reaches.star (hto4 rest) hcall
                rwa [show clock + 2 + 1 + 1 + 1 = clock + 5 by omega] at hcomb
  | [], heval | _ :: _ :: _, heval => simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-! ## Section 6: `wrapReplicateRawK` -/

private theorem wrapReplicateRawK_loop
    {P : Program} {t : ArrStaticFns} {pw : X86.Width} {fn : FunId}
    (hfn : P.funcs[fn]? = some (wrapReplicateRawK (t.forKind (.packed pw)) (.packed pw)))
    {ctx b wV : Word} {cls cap n : Nat} (hnCap : n ≤ cap) (_hfits : (ElemKind.packed pw).Fits wV) :
    ∀ (rem : Nat) (j : Nat), j + rem = n →
      ∀ {mem : Memory} {e : Env},
        ArrShell mem b 1 cls cap (.packed pw) 0 →
        Elems mem b (.packed pw) (List.replicate j wV) →
        e[0]? = some (UInt64.ofNat n) →
        e[1]? = some wV →
        e[2]? = some b →
        e[3]? = some (UInt64.ofNat j) →
        ∃ (mem' : Memory) (e' : Env),
          ArrShell mem' b 1 cls cap (.packed pw) 0 ∧
          Elems mem' b (.packed pw) (List.replicate n wV) ∧
          MemFrame mem mem' (CellBytes b cls) ∧
          e'[0]? = some (UInt64.ofNat n) ∧
          e'[2]? = some b ∧
          ∀ rest : List Frame, Sem.Star (semStep P)
            (State.mk mem ctx ({ fn, label := 3, pos := 0, env := e } :: rest)) rem
            (State.mk mem' ctx ({ fn, label := 5, pos := 0, env := e' } :: rest)) := by
  intro rem
  induction rem with
  | zero =>
    intro j hjn mem e hsh hel h0 h1 h2 h3
    have hj : j = n := by omega
    subst hj
    have hge : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat j) = false := by
      rw [cond_ult_w64]; simp
    exact ⟨mem, e, hsh, hel, MemFrame.refl mem _, h0, h2, fun rest =>
      star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hge (evalArgs_nil _) rfl rfl (.refl _)⟩
  | succ rem ih =>
    intro j hjn mem e hsh hel h0 h1 h2 h3
    have hjLt : j < n := by omega
    have hjCap : j < cap := by omega
    have hcapLt := hsh.cap_lt
    have hfit := hsh.fit; have hpl := hsh.payload_le
    have hbw : pw.bytes = (ElemKind.packed pw).bytes := rfl
    obtain ⟨hja, hjb⟩ := hsh.elem_toNat hjCap
    have hult : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat n) = true := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
      exact decide_eq_true hjLt
    have hwr : mem.write? pw (elemAddr b (.packed pw) j) wV =
        .ok (mem.write pw (elemAddr b (.packed pw) j) wV) := write?_ok (fun c hc => by
      have := hsh.access (arrayPayloadOffset + (ElemKind.packed pw).bytes * j + c) (by omega)
      have hadd : elemAddr b (.packed pw) j + UInt64.ofNat c =
          b + UInt64.ofNat (arrayPayloadOffset + (ElemKind.packed pw).bytes * j + c) := by
        apply UInt64.toNat_inj.mp; rw [addr_toNat (by rw [hja]; omega), hja, addr_toNat (by omega)]; omega
      rw [hadd]; exact this.2)
    let mem1 := mem.write pw (elemAddr b (.packed pw) j) wV
    have hsp := MemFrame.write mem pw (elemAddr b (.packed pw) j) wV (by rw [hja]; omega)
    have hfr1 : MemFrame mem mem1 (CellBytes b cls) := by
      refine hsp.mono ?_
      intro y hy; unfold Span at hy; rw [hja] at hy
      have : arrayPayloadOffset = 24 := rfl
      exact ⟨by omega, by omega⟩
    have hsh1' : ArrShell mem1 b 1 cls cap (.packed pw) 0 := by
      refine hsp.arrShell hsh (fun x _ hx2 hsp' => ?_)
      unfold Span at hsp'; rw [hja] at hsp'; have : arrayPayloadOffset = 24 := rfl; omega
    have hel1 : Elems mem1 b (.packed pw) (List.replicate (j + 1) wV) := by
      rw [List.replicate_succ']
      have hold : Elems mem1 b (.packed pw) (List.replicate j wV) := by
        intro idx hidx
        have hidxJ : idx < j := by simpa using hidx
        obtain ⟨hia, hib⟩ := hsh.elem_toNat (show idx < cap by omega)
        exact hsp.valAt (hel idx hidx) (by rw [hia]; change _ + pw.bytes ≤ _; rw [hbw]; omega)
          (fun y hy1 hy2 hsp' => by
          unfold Span at hsp'; rw [hja] at hsp'; rw [hia] at hy1 hy2
          change y < _ + pw.bytes at hy2; rw [hbw] at hy2
          have : arrayPayloadOffset = 24 := rfl
          have hmul : (ElemKind.packed pw).bytes * (idx + 1) ≤ (ElemKind.packed pw).bytes * j :=
            Nat.mul_le_mul_left _ hidxJ
          rw [Nat.mul_add, Nat.mul_one] at hmul; omega)
      intro idx hidx
      simp only [List.length_append, List.length_replicate, List.length_singleton] at hidx
      by_cases hlt : idx < j
      · have heq : (List.replicate j wV ++ [wV])[idx] = (List.replicate j wV)[idx]'(by simp; omega) :=
          List.getElem_append_left (by simp; omega)
        rw [heq]; exact hold idx (by simp; omega)
      · have heqIdx : idx = j := by omega
        subst heqIdx
        have heq : (List.replicate idx wV ++ [wV])[idx] = wV := by simp
        rw [heq]
        apply valAt_write
        intro c hc
        have := hsh.access (arrayPayloadOffset + (ElemKind.packed pw).bytes * idx + c) (by omega)
        have hadd : elemAddr b (.packed pw) idx + UInt64.ofNat c =
            b + UInt64.ofNat (arrayPayloadOffset + (ElemKind.packed pw).bytes * idx + c) := by
          apply UInt64.toNat_inj.mp; rw [addr_toNat (by rw [hja]; omega), hja, addr_toNat (by omega)]; omega
        rw [hadd]; exact this.1
    let e1 := (e.insert 4 (UInt64.ofNat (j + 1))).insert 3 (UInt64.ofNat (j + 1))
    have hstep1 : ∀ rest : List Frame, Sem.Star (semStep P)
        (State.mk mem ctx ({ fn, label := 3, pos := 0, env := e } :: rest)) 1
        (State.mk mem1 ctx ({ fn, label := 3, pos := 0, env := e1 } :: rest)) := fun rest => by
      refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hult (evalArgs_nil _) rfl rfl ?_
      refine star_store hfn rfl (by body_pos) rfl (elemAt_eval (by env_lookup) (by env_lookup) (by omega))
        (by arg_eval) hwr ?_
      refine star_assign hfn rfl (by body_pos) rfl
        (rhs_bin_eval (by arg_eval) (by arg_eval) (binOp_add64 j 1 (by omega))) ?_
      exact star_jump_back hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl (.refl _)
    obtain ⟨mem', e', hsh', hel', hfrRest, h0', h2', hrunRest⟩ :=
      ih (j + 1) (by omega) (mem := mem1) (e := e1) hsh1' hel1
        (by unfold e1; env_lookup) (by unfold e1; env_lookup)
        (by unfold e1; env_lookup) (by unfold e1; env_lookup)
    exact ⟨mem', e', hsh', hel', hfr1.trans hfrRest, h0', h2', fun rest =>
      star_cast ((hstep1 rest).trans (hrunRest rest)) (by omega)⟩

theorem wrapReplicateRawK_spec
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width}
    {fn : FunId} (hfn : P.funcs[fn]? = some (wrapReplicateRawK (t.forKind (.packed pw)) (.packed pw)))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed pw) .replicate) vs ws)
    (heval : Own.Plain.evalArr H .replicate vs = .ok (res, H')) :
    ∃ w0 w1, ws = [w0, w1] ∧
      ArrCallOutcomeK P fn (env2 w0 w1) (.packed pw) .replicate H H' res addresses mem
        (arrNextExternal external .replicate vs res) context base bump limit slots := by
  match vs, heval with
  | [vn, v], heval =>
    cases hargs with
    | cons hwN h1 => cases h1 with
    | cons hwV h2 => cases h2 with | nil =>
      rename_i wN wV
      obtain ⟨n, rfl, hn64, rfl⟩ := hwN
      dsimp only [ArrResRel] at hwV
      have hfitsV : (ElemKind.packed pw).Fits wV := arrElemRel_packed_fits hwV
      have hnlV : ∀ l, v ≠ .loc l := arrElemRel_packed_not_loc hwV
      have hrefsV : ∀ k, refsIn k [v] = 0 := fun k => by
        cases hv : v with | loc ch => exact absurd hv (hnlV ch) | lit _ | ctor0 _ | erased => simp [refsIn]
      have hplace : Own.Plain.placeArr H .replicate [.lit (.nat n), v] (List.replicate n v) = .ok (res, H') := by
        simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat] at heval
        rw [show List.replicate n (Own.PVal.val v) = (List.replicate n v).map Own.PVal.val by simp,
          Own.Plain.pvals_map] at heval
        exact heval
      by_cases hn0 : n = 0
      · subst hn0
        simp only [List.replicate_zero, Own.Plain.placeArr, Own.Plain.consumedVals, Own.Plain.arrSig,
          dropAll_nonloc hnlV, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
        obtain ⟨rfl, rfl⟩ := hplace
        have hext : arrNextExternal external .replicate [.lit (.nat 0), v] (.ctor0 (Fir.arrInfo 0)) = external := by
          funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn, hrefsV]
        refine ⟨0, wV, rfl, Or.inl ⟨1, mem, bump, addresses, slots, lists, 0, ?_, h.congr_external hext.symm, ReservedKept.refl slots,
          valueWord_emptyArr addresses, fun _ _ => rfl, ArrKindsPreserved.refl H addresses mem, trivial, rfl, rfl⟩⟩
        refine returns1_of_star (lbl := 1) (env' := env2 0 wV) hfn rfl rfl (by arg_eval) (fun rest => ?_)
        exact star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval)
          (by decide) (evalArgs_nil _) rfl rfl (.refl _)
      · have hnPos : 0 < n := by omega
        have hrelRep : ListRel (arrElemRel addresses (.packed pw)) (List.replicate n v) (List.replicate n wV) := by
          clear hplace heval hn64 hn0 hnPos; induction n with
          | zero => exact .nil
          | succ m ih => exact .cons hwV ih
        obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := List.replicate n v)
          (by intro e; have := congrArg List.length e; simp [hn0] at this)
        rw [husEq] at hplace; simp only [Own.Plain.placeArr] at hplace
        simp only [← husEq, Own.Plain.inPlace, Own.Plain.placeCopy,
          listRel_arrElemRel_packed_incList hrelRep, Own.Plain.consumedVals, Own.Plain.arrSig,
          dropAll_nonloc hnlV, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
        obtain ⟨rfl, rfl⟩ := hplace
        have hne0 : Cond.holds .eq .w64 (UInt64.ofNat n) (UInt64.ofNat 0) = false := by
          rw [cond_eq_w64]; exact beq_false_of_ne (fun hq => by
            have := congrArg UInt64.toNat hq
            rw [u64_toNat_ofNat_lt hn64, u64_toNat_ofNat_lt (by decide)] at this; omega)
        have hto2 : ∀ rest : List Frame, Sem.Star (semStep P)
            (State.mk mem context (Frame.mk fn 0 0 (env2 (UInt64.ofNat n) wV) [] :: rest)) 0
            (State.mk mem context (Frame.mk fn 2 0 (env2 (UInt64.ofNat n) wV) [] :: rest)) := fun rest =>
          star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval)
            hne0 (evalArgs_nil _) rfl rfl (.refl _)
        by_cases hcan : n ≤ (ElemKind.packed pw).maxCap ∧ AllocRoom bump limit lists (.packed pw) n
        · obtain ⟨hmaxCap, hroom⟩ := hcan
          obtain ⟨b, m1, bump', lists', hallocRet, hD⟩ :=
            alloc_returns (hok.packedFns pw).alloc (hok.packedFns pw).classFor
              (hok.packedFns pw).classWords h.toArrayAllocator hmaxCap hroom
          have hclsSpec := allocClass_spec (.packed pw) hmaxCap
          let eLoop0 := ((env2 (UInt64.ofNat n) wV).insert 2 b).insert 3 (UInt64.ofNat 0)
          obtain ⟨m2, e5, hsh2, hel2, hfrLoop, he50, he52, hrunLoop⟩ :=
            wrapReplicateRawK_loop hfn hclsSpec.2.2 hfitsV n 0 (by omega)
              (mem := m1) (e := eLoop0)
              hD.cell.shell (fun j hj => by simp at hj)
              (by unfold eLoop0 env2; env_lookup) (by unfold eLoop0 env2; env_lookup)
              (by unfold eLoop0; env_lookup) (by unfold eLoop0; env_lookup)
          obtain ⟨hwrSz, hcb, hfrSz0⟩ := hsh2.fill hel2
            (fun y hy => by rw [List.mem_replicate] at hy; exact hy.2 ▸ hfitsV)
            (by rw [List.length_replicate]; exact hclsSpec.2.2) List.length_replicate
          let m3 := m2.write .w64 (b + 8) (UInt64.ofNat n)
          have hfrSz : MemFrame m2 m3 (CellBytes b (allocClass (.packed pw) n)) :=
            hfrSz0.mono (fun y hy => by
              unfold Span at hy; rw [hsh2.off8] at hy; simp [X86.Width.bytes] at hy
              have := hsh2.classBytes_ge_24; exact ⟨by omega, by omega⟩)
          have hpost : MemFrame mem m3 (fun y => AllocBytes context lists y ∨
              CellBytes b (allocClass (.packed pw) n) y) :=
            hD.frame.trans ((hfrLoop.trans hfrSz).mono (fun y hy => Or.inr hy))
          have hal3 : ArrayAllocator m3 context base bump' limit lists' :=
            hD.alloc.frame (hfrLoop.trans hfrSz) (fun y hy => hD.allocated.not_allocBytes hD.alloc y hy.1 hy.2)
          have hnlRep := listRel_arrElemRel_packed_nonloc hrelRep
          have hbal' : Balance (H.alloc .rc (Own.Plain.arrBody (List.replicate n v))).2
              (fun k => external k + refsIn k [.loc H.size]) [] := by
            intro k; have hb0 := h.idle.balance k
            simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
              List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
            rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
            have hru := listRel_arrElemRel_packed_refsIn hrelRep k
            by_cases hk : k = H.size
            · subst hk; rw [Own.Rc.dynCount_fresh H] at hb0; simp [Own.Plain.arrBody, hru]; omega
            · have hne' : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
              simp [hk, hne', Own.Plain.arrBody, hru]; omega
          obtain ⟨slots', hkept', hready'⟩ := h.install_fresh_arr_kept hHok trivial (by simp [hnPos]) hD.step hal3 hcb hrelRep
            (fun u hu => by cases hu_eq : u with | loc ch => exact absurd hu_eq (hnlRep u hu ch) | _ => trivial)
            hpost (fun ch hm => absurd rfl (hnlRep (.loc ch) hm ch)) hbal'
          have hak' := h.allocStep_arrKindsPreserved (H' := (H.alloc .rc (Own.Plain.arrBody (List.replicate n v))).2)
            hD.step hpost (fun l' r' m' b' hl' hc' => by
              rw [(Own.Proof.Ext.alloc .rc H _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩)
          have hnewKind : LiveArrKind (placeAddr addresses H.size b) m3 H.size (.packed pw) :=
            LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcb
          have hext : (fun k => external k + refsIn k [.loc H.size]) =
              arrNextExternal external .replicate [.lit (.nat n), v] (.loc H.size) := by
            funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn, hnlV k]
          refine ⟨UInt64.ofNat n, wV, rfl, Or.inl ⟨b, m3, bump', placeAddr addresses H.size b,
            slots', lists', n + 3, ?_, hready'.congr_external hext, hkept', placeAddr_new addresses H.size b,
            fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind, hpost.readable, hpost.writable⟩⟩
          refine returns1_of_star (lbl := 5) (env' := e5) hfn rfl rfl (by arg_eval) (fun rest => ?_)
          refine star_cast ((hto2 rest).trans (c' := n + 3) ?_) (by omega)
          refine star_call1_wrap (c' := n) hfn rfl (by body_pos) rfl
            (evalArgs1 (by unfold env2; arg_eval)) (hok.packedFns pw).alloc rfl hallocRet ?_ (by omega)
          refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl ?_
          refine (hrunLoop rest).trans (c' := 0) ?_
          exact star_store hfn rfl (by body_pos) rfl (cellAddr_eval_8 he52) (by arg_eval) hwrSz (.refl _)
        · have href := refused_of_not_can hcan
          refine ⟨UInt64.ofNat n, wV, rfl, ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ⟨3, fun clock => ?_⟩)⟩
          have hcall := reaches_call (lbl := 2) (pos := 0) (env := env2 (UInt64.ofNat n) wV) (rest := rest)
            (k := clock + 2) hfn rfl (by body_pos) rfl (evalArgs1 (by unfold env2; arg_eval))
            (hok.packedFns pw).alloc rfl
            (alloc_refuses (hok.packedFns pw).alloc (hok.packedFns pw).classFor
              (hok.packedFns pw).classWords h.toArrayAllocator hn64 href _ clock)
          have hcomb := Sem.Reaches.star (hto2 rest) hcall
          rwa [show clock + 2 + 1 + 0 = clock + 3 by omega] at hcomb
  | [], heval | [_], heval | _ :: _ :: _ :: _, heval =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

/-! ## Section 7: `wrapExtractRawK`, `wrapCopySliceRawK`, and `wrapAppend` (Packed) -/

theorem wrapExtractRawK_spec
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width}
    {fn : FunId} (hfn : P.funcs[fn]? = some (wrapExtractRawK (t.forKind (.packed pw)) (.packed pw)))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed pw) .extract) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem (.packed pw) .extract vs)
    (heval : Own.Plain.evalArr H .extract vs = .ok (res, H')) :
    ∃ w0 w1 w2, ws = [w0, w1, w2] ∧
      ArrCallOutcomeK P fn (env3 w0 w1 w2) (.packed pw) .extract H H' res addresses mem
        (arrNextExternal external .extract vs res) context base bump limit slots := by
  match vs, heval with
  | [a, vs0, vt0], heval =>
    cases hargs with
    | cons hwA h1 => cases h1 with
    | cons hwS h2 => cases h2 with
    | cons hwT h3 => cases h3 with | nil =>
      rename_i wA wS wT
      obtain ⟨s, rfl, hs64, rfl⟩ := hwS
      obtain ⟨e, rfl, he64, rfl⟩ := hwT
      cases has : a.asArr H with
      | none => simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat, Own.PVal.asArr, has] at heval
      | some fs =>
        have hplace : Own.Plain.placeArr H .extract [a, .lit (.nat s), .lit (.nat e)]
            (Src.ArraySpec.extractList fs s e) = .ok (res, H') := by
          have hmap : Src.ArraySpec.extractList (fs.map Own.PVal.val) s e =
              (Src.ArraySpec.extractList fs s e).map Own.PVal.val := by
            simp [Src.ArraySpec.extractList, List.map_take, List.map_drop]
          simpa [Own.Plain.evalArr, List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat, Own.PVal.asArr,
            has, hmap, Own.Plain.pvals_map] using heval
        rcases packed_arr_eq_kind h hHok (hc0 a List.mem_cons_self) hwA has hkIn with
          ⟨rfl, rfl, rfl, hodd⟩ |
          ⟨l, refs, cap, bodyA, slotA, xs, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, heven, hacA, hrelA⟩
        · simp only [Src.ArraySpec.extractList, List.drop_nil, List.take_nil, Own.Plain.placeArr,
            Own.Plain.consumedVals, Own.Plain.arrSig, dropAll, Option.map_some, Sem.Result.ofOption,
            Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
          obtain ⟨rfl, rfl⟩ := hplace
          have hext : arrNextExternal external .extract [.ctor0 (Fir.arrInfo 0), .lit (.nat s), .lit (.nat e)]
              (.ctor0 (Fir.arrInfo 0)) = external := by
            funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
          refine ⟨1, UInt64.ofNat s, UInt64.ofNat e, rfl, Or.inl ⟨1, mem, bump, addresses, slots, lists, 0,
            ?_, h.congr_external hext.symm, ReservedKept.refl slots, valueWord_emptyArr addresses, fun _ _ => rfl,
            ArrKindsPreserved.refl H addresses mem, trivial, rfl, rfl⟩⟩
          refine returns1_of_star (lbl := 1) (env' := env3 1 (UInt64.ofNat s) (UInt64.ofNat e))
            hfn rfl rfl (by arg_eval) (fun rest => ?_)
          exact star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval)
            hodd (evalArgs_nil _) rfl rfl (.refl _)
        · have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
          have hszRet := size_returns (ctx := context) hok.size hacA.arrRead
          have hlen64 : xs.length < 2 ^ 64 := by have := hacA.arrRead.len_lt; omega
          have hminSel : (if Cond.holds .ult .w64 (UInt64.ofNat e) (UInt64.ofNat xs.length) then
              UInt64.ofNat e else UInt64.ofNat xs.length) = UInt64.ofNat (min e xs.length) := by
            rw [cond_ult_w64, u64_toNat_ofNat_lt he64, u64_toNat_ofNat_lt hlen64]
            by_cases hc : e < xs.length
            · simp [hc, Nat.min_eq_left (Nat.le_of_lt hc)]
            · simp [hc, Nat.min_eq_right (Nat.le_of_not_lt hc)]
          let e2 := ((env3 slotA.address (UInt64.ofNat s) (UInt64.ofNat e)).insert 3
            (UInt64.ofNat xs.length)).insert 4 (UInt64.ofNat (min e xs.length))
          have hto2 : ∀ rest : List Frame, Sem.Star (semStep P)
              (State.mk mem context (Frame.mk fn 0 0
                (env3 slotA.address (UInt64.ofNat s) (UInt64.ofNat e)) [] :: rest)) 1
              (State.mk mem context (Frame.mk fn 2 2 e2 [] :: rest)) := fun rest => by
            refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env3; arg_eval) (by arg_eval)
              heven (evalArgs_nil _) rfl rfl ?_
            refine star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by unfold env3; arg_eval))
              hok.size rfl hszRet ?_ rfl
            exact star_assign hfn rfl (by body_pos) rfl (by
              rw [rhs_select_eval (by unfold env3; arg_eval) (by arg_eval) (by unfold env3; arg_eval) (by arg_eval)]
              exact congrArg some hminSel) (.refl _)
          by_cases hlt : s < min e xs.length
          · have hneUs : 0 < (Src.ArraySpec.extractList bodyA.fields s e).length := by
              unfold Src.ArraySpec.extractList; simp [hlenEq]; omega
            obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := Src.ArraySpec.extractList bodyA.fields s e)
              (by intro h'; rw [h'] at hneUs; simp at hneUs)
            rw [husEq] at hplace; simp only [Own.Plain.placeArr] at hplace
            simp only [← husEq, Own.Plain.inPlace, Own.Plain.placeCopy] at hplace
            have hultT : Cond.holds .ult .w64 (UInt64.ofNat s) (UInt64.ofNat (min e xs.length)) = true := by
              rw [cond_ult_w64, u64_toNat_ofNat_lt hs64, u64_toNat_ofNat_lt (by omega)]
              exact decide_eq_true hlt
            rcases h.extract_packed_unified_kept hok hHok hcA hsmA hskA hacA hrelA hs64 he64 hneUs with
              ⟨b, mem', bump', slots', lists', charges, hkept', hinc0, hexRet, hready', hak', hnewKind, _, hrd', hwr'⟩ | hfail
            · simp only [hinc0, Own.Plain.consumedVals, Own.Plain.arrSig, dropAll, Option.map_some,
                Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
              obtain ⟨rfl, rfl⟩ := hplace
              have hext : (fun k => external k + refsIn k [.loc H.size]) =
                  arrNextExternal external .extract [.loc l, .lit (.nat s), .lit (.nat e)] (.loc H.size) := by
                funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
              refine ⟨slotA.address, UInt64.ofNat s, UInt64.ofNat e, rfl, Or.inl ⟨b, mem', bump',
                placeAddr addresses H.size b, slots', lists', 1 + (charges + 1), ?_, hready'.congr_external hext, hkept',
                placeAddr_new addresses H.size b, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
                hak', hnewKind, hrd', hwr'⟩⟩
              refine returns1_of_star (lbl := 3) (env' := e2.insert 5 b) hfn rfl rfl (by arg_eval) (fun rest => ?_)
              refine star_cast ((hto2 rest).trans (c' := charges + 1) ?_) (by omega)
              refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold e2 env3; arg_eval) (by unfold e2; arg_eval)
                hultT (evalArgs_nil _) rfl rfl ?_
              exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                (evalArgs3 (by unfold e2 env3; arg_eval) (by unfold e2 env3; arg_eval) (by unfold e2 env3; arg_eval))
                (hok.packedExtract pw) rfl hexRet (.refl _) (by omega)
            · refine ⟨slotA.address, UInt64.ofNat s, UInt64.ofNat e, rfl, ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ?_)⟩
              obtain ⟨cF, hF⟩ := hfail ({ fn, label := 3, pos := 1, env := e2, dsts := [5] } :: rest)
              refine ⟨cF + 2, fun clock => ?_⟩
              have hpre3 : Sem.Star (semStep P)
                  (State.mk mem context (Frame.mk fn 0 0
                    (env3 slotA.address (UInt64.ofNat s) (UInt64.ofNat e)) [] :: rest)) 1
                  (State.mk mem context (Frame.mk fn 3 0 e2 [] :: rest)) :=
                (hto2 rest).trans (c' := 0)
                  (star_br_true_fwd hfn rfl rfl rfl rfl (by unfold e2 env3; arg_eval) (by unfold e2; arg_eval)
                    hultT (evalArgs_nil _) rfl rfl (.refl _))
              have hcall := reaches_call (lbl := 3) (pos := 0) (env := e2) (rest := rest)
                (k := clock + cF) hfn rfl (by body_pos) rfl
                (evalArgs3 (by unfold e2 env3; arg_eval) (by unfold e2 env3; arg_eval) (by unfold e2 env3; arg_eval))
                (hok.packedExtract pw) rfl (hF clock)
              have hcomb := Sem.Reaches.star hpre3 hcall
              rwa [show clock + cF + 1 + 1 = clock + (cF + 2) by omega] at hcomb
          · have hempty : Src.ArraySpec.extractList bodyA.fields s e = [] := by
              unfold Src.ArraySpec.extractList
              rw [show min e bodyA.fields.length - s = 0 by omega]; simp
            rw [hempty] at hplace
            simp only [Own.Plain.placeArr, Own.Plain.consumedVals, Own.Plain.arrSig, dropAll,
              Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
            obtain ⟨rfl, rfl⟩ := hplace
            have hultF : Cond.holds .ult .w64 (UInt64.ofNat s) (UInt64.ofNat (min e xs.length)) = false := by
              rw [cond_ult_w64, u64_toNat_ofNat_lt hs64, u64_toNat_ofNat_lt (by omega)]
              exact decide_eq_false hlt
            have hext : arrNextExternal external .extract [.loc l, .lit (.nat s), .lit (.nat e)]
                (.ctor0 (Fir.arrInfo 0)) = external := by
              funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
            refine ⟨slotA.address, UInt64.ofNat s, UInt64.ofNat e, rfl, Or.inl ⟨1, mem, bump, addresses, slots, lists, 1,
              ?_, h.congr_external hext.symm, ReservedKept.refl slots, valueWord_emptyArr addresses, fun _ _ => rfl,
              ArrKindsPreserved.refl H addresses mem, trivial, rfl, rfl⟩⟩
            refine returns1_of_star (lbl := 4) (env' := e2) hfn rfl rfl (by arg_eval) (fun rest => ?_)
            exact (hto2 rest).trans (c' := 0)
              (star_br_false_fwd hfn rfl rfl rfl rfl (by unfold e2 env3; arg_eval) (by unfold e2; arg_eval)
                hultF (evalArgs_nil _) rfl rfl (.refl _))
  | [], heval | [_], heval | [_, _], heval | _ :: _ :: _ :: _ :: _, heval =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

theorem wrapCopySliceRawK_spec
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width}
    {fn : FunId} (hfn : P.funcs[fn]? = some (wrapCopySliceRawK (t.forKind (.packed pw)) (.packed pw)))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig .copySlice).args vs) ≤ external k)
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed pw) .copySlice) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem (.packed pw) .copySlice vs)
    (heval : Own.Plain.evalArr H .copySlice vs = .ok (res, H')) :
    ∃ w0 w1 w2 w3 w4, ws = [w0, w1, w2, w3, w4] ∧
      ArrCallOutcomeK P fn (env5 w0 w1 w2 w3 w4) (.packed pw) .copySlice H H' res addresses mem
        (arrNextExternal external .copySlice vs res) context base bump limit slots := by
  match vs, heval with
  | [src, vsOff, dst, vdOff, vlen], heval =>
    cases hargs with
    | cons hwSrc h1 => cases h1 with
    | cons hwSOff h2 => cases h2 with
    | cons hwDst h3 => cases h3 with
    | cons hwDOff h4 => cases h4 with
    | cons hwLen h5 => cases h5 with | nil =>
      rename_i wSrc _ wDst _ _
      obtain ⟨sOff, rfl, hs64, rfl⟩ := hwSOff
      obtain ⟨dOff, rfl, hd64, rfl⟩ := hwDOff
      obtain ⟨len, rfl, hl64, rfl⟩ := hwLen
      obtain ⟨hkSrc, hkDst⟩ := hkIn
      cases hasS : src.asArr H with
      | none => simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat, Own.PVal.asArr, hasS] at heval
      | some fsS =>
        cases hasD : dst.asArr H with
        | none => simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat, Own.PVal.asArr, hasS, hasD] at heval
        | some fsD =>
          have hplace : Own.Plain.placeArr H .copySlice
              [src, .lit (.nat sOff), dst, .lit (.nat dOff), .lit (.nat len)]
              (Src.ArraySpec.copySliceList fsS sOff fsD dOff len) = .ok (res, H') := by
            have hmap : Src.ArraySpec.copySliceList (fsS.map Own.PVal.val) sOff (fsD.map Own.PVal.val) dOff len =
                (Src.ArraySpec.copySliceList fsS sOff fsD dOff len).map Own.PVal.val := by
              simp [Src.ArraySpec.copySliceList, Src.ArraySpec.extractList, List.map_append, List.map_take, List.map_drop]
            simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asNat, Own.PVal.asArr,
              hasS, hasD, Option.map_some] at heval
            rw [hmap, Own.Plain.pvals_map] at heval
            exact heval
          rcases packed_arr_eq_kind h hHok (hc0 dst (by simp)) hwDst hasD hkDst with
            ⟨rfl, rfl, rfl, hoddD⟩ |
            ⟨lD, refsD, capD, bodyD, slotD, zs, rfl, hcD, hctorD, rfl, hneD, hsmD, hskD, haD, rfl, hevenD, hacD, hrelD⟩
          · -- `dst` empty (`1`)
            rcases packed_arr_eq_kind h hHok (hc0 src (by simp)) hwSrc hasS hkSrc with
              ⟨rfl, rfl, rfl, hoddS⟩ |
              ⟨lS, refsS, capS, bodyS, slotS, ys, rfl, hcS, hctorS, rfl, hneS, hsmS, hskS, haS, rfl, hevenS, hacS, hrelS⟩
            · -- Both empty → block 2 returns `1`
              simp only [Src.ArraySpec.copySliceList, Src.ArraySpec.extractList, List.drop_nil,
                List.take_nil, List.append_nil, Own.Plain.placeArr, Own.Plain.consumedVals,
                Own.Plain.arrSig, dropAll_nonloc (v := .ctor0 (Fir.arrInfo 0)) (fun _ hc => by cases hc),
                Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
              obtain ⟨rfl, rfl⟩ := hplace
              have hext : arrNextExternal external .copySlice
                  [.ctor0 (Fir.arrInfo 0), .lit (.nat sOff), .ctor0 (Fir.arrInfo 0), .lit (.nat dOff), .lit (.nat len)]
                  (.ctor0 (Fir.arrInfo 0)) = external := by
                funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
              refine ⟨1, UInt64.ofNat sOff, 1, UInt64.ofNat dOff, UInt64.ofNat len, rfl,
                Or.inl ⟨1, mem, bump, addresses, slots, lists, 0, ?_, h.congr_external hext.symm, ReservedKept.refl slots,
                  valueWord_emptyArr addresses, fun _ _ => rfl, ArrKindsPreserved.refl H addresses mem,
                  trivial, rfl, rfl⟩⟩
              refine returns1_of_star (lbl := 2)
                (env' := env5 1 (UInt64.ofNat sOff) 1 (UInt64.ofNat dOff) (UInt64.ofNat len))
                hfn rfl rfl (by arg_eval) (fun rest => ?_)
              refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval)
                hoddD (evalArgs_nil _) rfl rfl ?_
              exact star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval)
                hoddS (evalArgs_nil _) rfl rfl (.refl _)
            · -- `dst` empty, `src` non-empty → block 3 computes `n = min len (|src| - sOff)`, `stop = sOff + n`
              have hlenEqS : bodyS.fields.length = ys.length := listRel_len hrelS
              have hszRet := size_returns (ctx := context) hok.size hacS.arrRead
              have hlenS64 : ys.length < 2 ^ 64 := by have := hacS.arrRead.len_lt; omega
              let avail := ys.length - sOff
              let n := min len avail
              have hsubSel : (if Cond.holds .ult .w64 (UInt64.ofNat sOff) (UInt64.ofNat ys.length) then
                  UInt64.ofNat ys.length - UInt64.ofNat sOff else 0) = UInt64.ofNat avail := by
                rw [cond_ult_w64, u64_toNat_ofNat_lt hs64, u64_toNat_ofNat_lt hlenS64]
                by_cases hlt : sOff < ys.length
                · simp only [decide_eq_true_eq, hlt, ↓reduceIte, u64_sub_ofNat (Nat.le_of_lt hlt) hlenS64]; rfl
                · simp only [decide_eq_true_eq, hlt, ↓reduceIte]
                  have hav0 : avail = 0 := by show ys.length - sOff = 0; omega
                  rw [hav0]; rfl
              have hnSel : (if Cond.holds .ult .w64 (UInt64.ofNat len) (UInt64.ofNat avail) then
                  UInt64.ofNat len else UInt64.ofNat avail) = UInt64.ofNat n := by
                rw [cond_ult_w64, u64_toNat_ofNat_lt hl64, u64_toNat_ofNat_lt (by omega)]
                by_cases hlt : len < avail
                · simp [hlt, n, Nat.min_eq_left (Nat.le_of_lt hlt)]
                · simp [hlt, n, Nat.min_eq_right (Nat.le_of_not_lt hlt)]
              have hstop64 : sOff + n < 2 ^ 64 := by
                have hw64 : X86.Width.w64.bits = 64 := rfl
                rw [hw64] at hs64
                by_cases hlt : sOff < ys.length
                · have : n ≤ ys.length - sOff := Nat.min_le_right _ _; omega
                · have hav0 : avail = 0 := by show ys.length - sOff = 0; omega
                  have hn0 : n = 0 := by simp [n, hav0]
                  show sOff + n < 2 ^ 64; omega
              have hcsEq : Src.ArraySpec.copySliceList bodyS.fields sOff [] dOff len =
                  Src.ArraySpec.extractList bodyS.fields sOff (sOff + n) := by
                unfold Src.ArraySpec.copySliceList Src.ArraySpec.extractList
                simp only [List.drop_nil, List.take_nil, List.nil_append, List.append_nil]
                congr 1; simp only [n, avail, hlenEqS]; omega
              rw [hcsEq] at hplace
              let e3 := (((((env5 slotS.address (UInt64.ofNat sOff) 1 (UInt64.ofNat dOff) (UInt64.ofNat len)).insert 5
                (UInt64.ofNat ys.length)).insert 6 (UInt64.ofNat ys.length - UInt64.ofNat sOff)).insert 7
                (UInt64.ofNat avail)).insert 8 (UInt64.ofNat n)).insert 9 (UInt64.ofNat (sOff + n))
              have hto3 : ∀ rest : List Frame, Sem.Star (semStep P)
                  (State.mk mem context (Frame.mk fn 0 0
                    (env5 slotS.address (UInt64.ofNat sOff) 1 (UInt64.ofNat dOff) (UInt64.ofNat len)) [] :: rest)) 1
                  (State.mk mem context (Frame.mk fn 3 5 e3 [] :: rest)) := fun rest => by
                refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval)
                  hoddD (evalArgs_nil _) rfl rfl ?_
                refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval)
                  hevenS (evalArgs_nil _) rfl rfl ?_
                refine star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by unfold env5; arg_eval))
                  hok.size rfl hszRet ?_ rfl
                refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by unfold env5; arg_eval)
                  (show BinOp.eval .sub .w64 (UInt64.ofNat ys.length) (UInt64.ofNat sOff) =
                      some (UInt64.ofNat ys.length - UInt64.ofNat sOff) by simp [BinOp.eval])) ?_
                refine star_assign (val := UInt64.ofNat avail) hfn rfl (by body_pos) rfl (by
                  rw [rhs_select_eval (by unfold env5; arg_eval) (by arg_eval) (by arg_eval) (by arg_eval)]
                  exact congrArg some hsubSel) ?_
                refine star_assign (val := UInt64.ofNat n) hfn rfl (by body_pos) rfl (by
                  rw [rhs_select_eval (by unfold env5; arg_eval) (by arg_eval) (by unfold env5; arg_eval) (by arg_eval)]
                  exact congrArg some hnSel) ?_
                exact star_assign (val := UInt64.ofNat (sOff + n)) hfn rfl (by body_pos) rfl
                  (rhs_bin_eval (by unfold env5; arg_eval) (by arg_eval) (binOp_add64 sOff n hstop64)) (.refl _)
              by_cases hnPos : 0 < n
              · have hneUs : 0 < (Src.ArraySpec.extractList bodyS.fields sOff (sOff + n)).length := by
                  unfold Src.ArraySpec.extractList
                  have : sOff + n ≤ ys.length := by have : n ≤ avail := Nat.min_le_right _ _; omega
                  simp [hlenEqS]; omega
                obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil
                  (l := Src.ArraySpec.extractList bodyS.fields sOff (sOff + n))
                  (by intro h'; rw [h'] at hneUs; simp at hneUs)
                rw [husEq] at hplace; simp only [Own.Plain.placeArr] at hplace
                simp only [← husEq, Own.Plain.inPlace, Own.Plain.placeCopy] at hplace
                have hultT : Cond.holds .ult .w64 0 (UInt64.ofNat n) = true := by
                  rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), show (0 : Word).toNat = 0 from rfl]
                  exact decide_eq_true hnPos
                rcases h.extract_packed_unified_kept hok hHok hcS hsmS hskS hacS hrelS hs64 hstop64 hneUs with
                  ⟨b, mem', bump', slots', lists', charges, hkept', hinc0, hexRet, hready', hak', hnewKind, _, hrd', hwr'⟩ | hfail
                · simp only [hinc0, Own.Plain.consumedVals, Own.Plain.arrSig,
                    dropAll_nonloc (v := .ctor0 (Fir.arrInfo 0)) (fun _ hc => by cases hc), Option.map_some,
                    Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
                  obtain ⟨rfl, rfl⟩ := hplace
                  have hext : (fun k => external k + refsIn k [.loc H.size]) =
                      arrNextExternal external .copySlice
                        [.loc lS, .lit (.nat sOff), .ctor0 (Fir.arrInfo 0), .lit (.nat dOff), .lit (.nat len)]
                        (.loc H.size) := by
                    funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
                  refine ⟨slotS.address, UInt64.ofNat sOff, 1, UInt64.ofNat dOff, UInt64.ofNat len, rfl,
                    Or.inl ⟨b, mem', bump', placeAddr addresses H.size b, slots', lists', 1 + (charges + 1), ?_,
                      hready'.congr_external hext, hkept', placeAddr_new addresses H.size b,
                      fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind, hrd', hwr'⟩⟩
                  refine returns1_of_star (lbl := 4) (env' := e3.insert 10 b) hfn rfl rfl (by arg_eval) (fun rest => ?_)
                  refine star_cast ((hto3 rest).trans (c' := charges + 1) ?_) (by omega)
                  refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by unfold e3; arg_eval)
                    hultT (evalArgs_nil _) rfl rfl ?_
                  exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                    (evalArgs3 (by unfold e3 env5; arg_eval) (by unfold e3 env5; arg_eval) (by unfold e3; arg_eval))
                    (hok.packedExtract pw) rfl hexRet (.refl _) (by omega)
                · refine ⟨slotS.address, UInt64.ofNat sOff, 1, UInt64.ofNat dOff, UInt64.ofNat len, rfl,
                    ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ?_)⟩
                  obtain ⟨cF, hF⟩ := hfail ({ fn, label := 4, pos := 1, env := e3, dsts := [10] } :: rest)
                  refine ⟨cF + 2, fun clock => ?_⟩
                  have hpre4 : Sem.Star (semStep P)
                      (State.mk mem context (Frame.mk fn 0 0
                        (env5 slotS.address (UInt64.ofNat sOff) 1 (UInt64.ofNat dOff) (UInt64.ofNat len)) [] :: rest)) 1
                      (State.mk mem context (Frame.mk fn 4 0 e3 [] :: rest)) :=
                    (hto3 rest).trans (c' := 0)
                      (star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by unfold e3; arg_eval)
                        hultT (evalArgs_nil _) rfl rfl (.refl _))
                  have hcall := reaches_call (lbl := 4) (pos := 0) (env := e3) (rest := rest)
                    (k := clock + cF) hfn rfl (by body_pos) rfl
                    (evalArgs3 (by unfold e3 env5; arg_eval) (by unfold e3 env5; arg_eval) (by unfold e3; arg_eval))
                    (hok.packedExtract pw) rfl (hF clock)
                  have hcomb := Sem.Reaches.star hpre4 hcall
                  rwa [show clock + cF + 1 + 1 = clock + (cF + 2) by omega] at hcomb
              · have hn0 : n = 0 := by omega
                have hempty : Src.ArraySpec.extractList bodyS.fields sOff (sOff + n) = [] := by
                  unfold Src.ArraySpec.extractList; rw [hn0, Nat.add_zero]
                  rw [show min sOff bodyS.fields.length - sOff = 0 by omega]; simp
                rw [hempty] at hplace
                simp only [Own.Plain.placeArr, Own.Plain.consumedVals, Own.Plain.arrSig,
                  dropAll_nonloc (v := .ctor0 (Fir.arrInfo 0)) (fun _ hc => by cases hc),
                  Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
                obtain ⟨rfl, rfl⟩ := hplace
                have hultF : Cond.holds .ult .w64 0 (UInt64.ofNat n) = false := by
                  rw [hn0]; decide
                have hext : arrNextExternal external .copySlice
                    [.loc lS, .lit (.nat sOff), .ctor0 (Fir.arrInfo 0), .lit (.nat dOff), .lit (.nat len)]
                    (.ctor0 (Fir.arrInfo 0)) = external := by
                  funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
                refine ⟨slotS.address, UInt64.ofNat sOff, 1, UInt64.ofNat dOff, UInt64.ofNat len, rfl,
                  Or.inl ⟨1, mem, bump, addresses, slots, lists, 1, ?_, h.congr_external hext.symm, ReservedKept.refl slots,
                    valueWord_emptyArr addresses, fun _ _ => rfl, ArrKindsPreserved.refl H addresses mem,
                    trivial, rfl, rfl⟩⟩
                refine returns1_of_star (lbl := 8) (env' := e3) hfn rfl rfl (by arg_eval) (fun rest => ?_)
                exact (hto3 rest).trans (c' := 0)
                  (star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by unfold e3; arg_eval)
                    hultF (evalArgs_nil _) rfl rfl (.refl _))
          · -- `dst` non-empty (`lD`)
            have hextD : 1 ≤ external lD := by
              have := hcons lD; simp [Own.Plain.consumedVals, Own.Plain.arrSig, refsIn] at this; omega
            rcases packed_arr_eq_kind h hHok (hc0 src (by simp)) hwSrc hasS hkSrc with
              ⟨rfl, rfl, rfl, hoddS⟩ |
              ⟨lS, refsS, capS, bodyS, slotS, ys, rfl, hcS, hctorS, rfl, hneS, hsmS, hskS, haS, rfl, hevenS, hacS, hrelS⟩
            · -- `src` empty, `dst` non-empty → block 6: copy `dst`, release `dst`
              have hcsEq : Src.ArraySpec.copySliceList [] sOff bodyD.fields dOff len =
                  Src.ArraySpec.extractList bodyD.fields 0 bodyD.fields.length := by
                unfold Src.ArraySpec.copySliceList Src.ArraySpec.extractList
                simp only [List.drop_nil, List.take_nil, List.append_nil, List.drop_zero, Nat.sub_zero,
                  Nat.min_self, List.take_length, List.length_nil, Nat.zero_sub, Nat.min_zero, Nat.add_zero]
                by_cases hle : dOff ≤ bodyD.fields.length
                · rw [Nat.min_eq_left hle]
                  rw [List.take_of_length_le (l := bodyD.fields.drop dOff) (by rw [List.length_drop]; omega),
                    List.take_append_drop]
                · rw [Nat.min_eq_right (by omega), List.take_length, List.drop_eq_nil_of_le (by omega),
                    List.take_nil, List.append_nil]
              rw [hcsEq] at hplace
              have hneUs : 0 < (Src.ArraySpec.extractList bodyD.fields 0 bodyD.fields.length).length := by
                unfold Src.ArraySpec.extractList; simp [hneD]
              obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil
                (l := Src.ArraySpec.extractList bodyD.fields 0 bodyD.fields.length)
                (by intro h'; rw [h'] at hneUs; simp at hneUs)
              rw [husEq] at hplace; simp only [Own.Plain.placeArr] at hplace
              simp only [← husEq, Own.Plain.inPlace, Own.Plain.placeCopy] at hplace
              have hlenEqD : bodyD.fields.length = zs.length := listRel_len hrelD
              have hszRet := size_returns (ctx := context) hok.size hacD.arrRead
              have hlenD64 : bodyD.fields.length < 2 ^ 64 := by have := hacD.arrRead.len_lt; omega
              let e6 := (env5 1 (UInt64.ofNat sOff) slotD.address (UInt64.ofNat dOff) (UInt64.ofNat len)).insert 11
                (UInt64.ofNat zs.length)
              have hto6 : ∀ rest : List Frame, Sem.Star (semStep P)
                  (State.mk mem context (Frame.mk fn 0 0
                    (env5 1 (UInt64.ofNat sOff) slotD.address (UInt64.ofNat dOff) (UInt64.ofNat len)) [] :: rest)) 1
                  (State.mk mem context (Frame.mk fn 6 1 e6 [] :: rest)) := fun rest => by
                refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval)
                  hevenD (evalArgs_nil _) rfl rfl ?_
                refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval)
                  hoddS (evalArgs_nil _) rfl rfl ?_
                exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by unfold env5; arg_eval))
                  hok.size rfl hszRet (.refl _) rfl
              rcases h.extract_packed_unified_kept hok hHok hcD hsmD hskD hacD hrelD (by decide) hlenD64 hneUs with
                ⟨b, mem1, bump', slots1, lists1, cEx, hkept1, hinc0, hexRet, hready1, hak1, hnewKind1, _, hrd1, hwr1⟩ | hfail
              · have hlDLt : lD < H.size := Own.Proof.cell?_some hcD
                have hvalD : valueWord (placeAddr addresses H.size b) (.loc lD) = some slotD.address := by
                  rw [placeAddr_old (show Own.Plain.Bounded H.size (.loc lD) from hlDLt)]; exact haD
                have hready1' := hready1.congr_external (external' := fun k =>
                  (external k - refsIn k [.loc lD] + refsIn k [.loc H.size]) + refsIn k [.loc lD]) (by
                    funext k; by_cases hk : lD = k
                    · subst hk; simp [refsIn]; omega
                    · have hne : ¬ RVal.loc lD = RVal.loc k := fun e => by cases e; exact hk rfl
                      simp [refsIn, hne])
                have hdecP : P.funcs[(t.forKind (.packed pw)).ops.dec]? = some Gen.decArr := by
                  change P.funcs[(t.packed pw).ops.dec]? = _; rw [hok.packedDec pw]; exact hok.dec
                obtain ⟨H₃, mem2, slots2, lists2, cd, hkept2, hd3, hready2, hprot2, htag2, hdecRet⟩ :=
                  decArr_release_unified_tags_kept hdecP hready1' hvalD
                simp only [hinc0, Own.Plain.consumedVals, Own.Plain.arrSig, hd3, Option.map_some,
                  Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
                obtain ⟨rfl, rfl⟩ := hplace
                have hakAll : ArrKindsPreserved H H₃ addresses (placeAddr addresses H.size b) mem mem2 := by
                  intro l' r' m' b' k' hl' hc3' hk'
                  obtain ⟨r1, hc1'⟩ := dropAll_live_of_live hd3 hc3'
                  obtain ⟨addr1, ha1, hload1⟩ := hak1 l' r1 m' b' k' hl' hc1' hk'
                  exact ⟨addr1, ha1, (htag2 l' r' m' b' addr1 hc3' ha1).trans hload1⟩
                have hnewKind2 : LiveArrKind (placeAddr addresses H.size b) mem2 H.size (.packed pw) := by
                  have hbal2 := hready2.idle.balance H.size
                  have hneDL : ¬ RVal.loc lD = RVal.loc H.size := fun e => by cases e; omega
                  simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
                    List.flatten_nil, refsIn, hneDL, ↓reduceIte, Nat.add_zero] at hbal2
                  have hpos2 : 0 < dynCount H₃ H.size := by omega
                  cases hc3new : H₃.cell? H.size with
                  | none => simp [dynCount, hc3new] at hpos2
                  | some c => cases c with
                    | dead => simp [dynCount, hc3new] at hpos2
                    | live rN mN bN =>
                      obtain ⟨addrN, haN, hloadN⟩ := hnewKind1
                      exact ⟨addrN, haN, (htag2 H.size rN mN bN addrN hc3new haN).trans hloadN⟩
                have hext : (fun k => external k - refsIn k [.loc lD] + refsIn k [.loc H.size]) =
                    arrNextExternal external .copySlice
                      [.ctor0 (Fir.arrInfo 0), .lit (.nat sOff), .loc lD, .lit (.nat dOff), .lit (.nat len)]
                      (.loc H.size) := by
                  funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
                refine ⟨1, UInt64.ofNat sOff, slotD.address, UInt64.ofNat dOff, UInt64.ofNat len, rfl,
                  Or.inl ⟨b, mem2, bump', placeAddr addresses H.size b, slots2, lists2, 1 + (cEx + 1 + (cd + 1)), ?_,
                    hready2.congr_external hext, hkept1.trans hkept2, placeAddr_new addresses H.size b,
                    fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hakAll, hnewKind2,
                    hprot2.readable.trans hrd1, hprot2.writable.trans hwr1⟩⟩
                refine returns1_of_star (lbl := 6) (env' := e6.insert 12 b) hfn rfl rfl (by arg_eval) (fun rest => ?_)
                refine star_cast ((hto6 rest).trans (c' := cEx + 1 + (cd + 1)) ?_) (by omega)
                rw [hlenEqD] at hexRet
                refine star_call1_wrap (c' := cd + 1) hfn rfl (by body_pos) rfl
                  (evalArgs3 (by unfold e6 env5; arg_eval) (by arg_eval) (by unfold e6; arg_eval))
                  (hok.packedExtract pw) rfl hexRet ?_ (by omega)
                exact star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
                  (evalArgs1 (by unfold e6 env5; arg_eval)) hdecP rfl hdecRet (.refl _) (by omega)
              · refine ⟨1, UInt64.ofNat sOff, slotD.address, UInt64.ofNat dOff, UInt64.ofNat len, rfl,
                  ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ?_)⟩
                obtain ⟨cF, hF⟩ := hfail ({ fn, label := 6, pos := 2, env := e6, dsts := [12] } :: rest)
                refine ⟨cF + 2, fun clock => ?_⟩
                rw [hlenEqD] at hF
                have hcall := reaches_call (lbl := 6) (pos := 1) (env := e6) (rest := rest)
                  (k := clock + cF) hfn rfl (by body_pos) rfl
                  (evalArgs3 (by unfold e6 env5; arg_eval) (by arg_eval) (by unfold e6; arg_eval))
                  (hok.packedExtract pw) rfl (hF clock)
                have hcomb := Sem.Reaches.star (hto6 rest) hcall
                rwa [show clock + cF + 1 + 1 = clock + (cF + 2) by omega] at hcomb
            · -- Both non-empty → block 7: `Ops.copySlice (.packed pw)`
              have hto7 : ∀ rest : List Frame, Sem.Star (semStep P)
                  (State.mk mem context (Frame.mk fn 0 0
                    (env5 slotS.address (UInt64.ofNat sOff) slotD.address (UInt64.ofNat dOff) (UInt64.ofNat len)) [] :: rest)) 0
                  (State.mk mem context (Frame.mk fn 7 0
                    (env5 slotS.address (UInt64.ofNat sOff) slotD.address (UInt64.ofNat dOff) (UInt64.ofNat len)) [] :: rest)) := fun rest => by
                refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval)
                  hevenD (evalArgs_nil _) rfl rfl ?_
                exact star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env5; arg_eval) (by arg_eval)
                  hevenS (evalArgs_nil _) rfl rfl (.refl _)
              rcases h.copySlice_packed_unified_kept hok hHok hcS hsmS hskS hacS hrelS
                  hcD hsmD hskD haD hacD hrelD hneD hextD hs64 hd64 hl64 with
                ⟨H₃, b, mem', bump', slots', lists', charges, hkept', hinc0, hd3, hcsRet, hready', hak', hnewKind, _, hrd', hwr'⟩ | hfail
              · have hneUs : 0 < (Src.ArraySpec.copySliceList bodyS.fields sOff bodyD.fields dOff len).length := by
                  unfold Src.ArraySpec.copySliceList Src.ArraySpec.extractList
                  simp only [List.length_append, List.length_take, List.length_drop]
                  omega
                obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil
                  (l := Src.ArraySpec.copySliceList bodyS.fields sOff bodyD.fields dOff len)
                  (by intro h'; rw [h'] at hneUs; simp at hneUs)
                rw [husEq] at hplace; simp only [Own.Plain.placeArr] at hplace
                simp only [← husEq, Own.Plain.inPlace, Own.Plain.placeCopy, hinc0,
                  Own.Plain.consumedVals, Own.Plain.arrSig, hd3, Option.map_some,
                  Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
                obtain ⟨rfl, rfl⟩ := hplace
                have hext : (fun k => external k - refsIn k [.loc lD] + refsIn k [.loc H.size]) =
                    arrNextExternal external .copySlice
                      [.loc lS, .lit (.nat sOff), .loc lD, .lit (.nat dOff), .lit (.nat len)]
                      (.loc H.size) := by
                  funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
                refine ⟨slotS.address, UInt64.ofNat sOff, slotD.address, UInt64.ofNat dOff, UInt64.ofNat len, rfl,
                  Or.inl ⟨b, mem', bump', placeAddr addresses H.size b, slots', lists', charges + 1, ?_,
                    hready'.congr_external hext, hkept', placeAddr_new addresses H.size b,
                    fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hak', hnewKind, hrd', hwr'⟩⟩
                refine returns1_of_star (lbl := 7)
                  (env' := (env5 slotS.address (UInt64.ofNat sOff) slotD.address (UInt64.ofNat dOff) (UInt64.ofNat len)).insert 13 b)
                  hfn rfl rfl (by arg_eval) (fun rest => ?_)
                refine star_cast ((hto7 rest).trans (c' := charges + 1) ?_) (by omega)
                exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                  (evalArgs5 (by unfold env5; arg_eval) (by unfold env5; arg_eval) (by unfold env5; arg_eval)
                    (by unfold env5; arg_eval) (by unfold env5; arg_eval))
                  (hok.packedCopySlice pw) rfl hcsRet (.refl _) (by omega)
              · refine ⟨slotS.address, UInt64.ofNat sOff, slotD.address, UInt64.ofNat dOff, UInt64.ofNat len, rfl,
                  ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ?_)⟩
                obtain ⟨cF, hF⟩ := hfail
                  ({ fn, label := 7, pos := 1,
                     env := env5 slotS.address (UInt64.ofNat sOff) slotD.address (UInt64.ofNat dOff) (UInt64.ofNat len),
                     dsts := [13] } :: rest)
                refine ⟨cF + 1, fun clock => ?_⟩
                have hcall := reaches_call (lbl := 7) (pos := 0)
                  (env := env5 slotS.address (UInt64.ofNat sOff) slotD.address (UInt64.ofNat dOff) (UInt64.ofNat len))
                  (rest := rest) (k := clock + cF) hfn rfl (by body_pos) rfl
                  (evalArgs5 (by unfold env5; arg_eval) (by unfold env5; arg_eval) (by unfold env5; arg_eval)
                    (by unfold env5; arg_eval) (by unfold env5; arg_eval))
                  (hok.packedCopySlice pw) rfl (hF clock)
                have hcomb := Sem.Reaches.star (hto7 rest) hcall
                rwa [show clock + cF + 1 + 0 = clock + (cF + 1) by omega] at hcomb
  | [], heval | [_], heval | [_, _], heval | [_, _, _], heval | [_, _, _, _], heval | _ :: _ :: _ :: _ :: _ :: _ :: _, heval =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

theorem wrapAppend_packed_spec
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width}
    {fn : FunId} (hfn : P.funcs[fn]? = some (wrapAppend (t.forKind (.packed pw))))
    {H H' : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {vs : List RVal} {ws : List Word} {res : RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig .append).args vs) ≤ external k)
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed pw) .append) vs ws)
    (hkIn : ArrInputsKindOk H none addresses mem (.packed pw) .append vs)
    (heval : Own.Plain.evalArr H .append vs = .ok (res, H')) :
    ∃ w0 w1, ws = [w0, w1] ∧
      ArrCallOutcomeK P fn (env2 w0 w1) (.packed pw) .append H H' res addresses mem
        (arrNextExternal external .append vs res) context base bump limit slots := by
  match vs, heval with
  | [a, b], heval =>
    cases hargs with
    | cons hwA h1 => cases h1 with
    | cons hwB h2 => cases h2 with | nil =>
      rename_i wA wB
      obtain ⟨hkA, hkB⟩ := hkIn
      cases hasA : a.asArr H with
      | none => simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, hasA] at heval
      | some fsA =>
        cases hasB : b.asArr H with
        | none => simp [Own.Plain.evalArr, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, hasA, hasB] at heval
        | some fsB =>
          have hplace : Own.Plain.placeArr H .append [a, b] (fsA ++ fsB) = .ok (res, H') := by
            have hmap : fsA.map Own.PVal.val ++ fsB.map Own.PVal.val = (fsA ++ fsB).map Own.PVal.val := by simp
            simp only [Own.Plain.evalArr, List.map, Src.ArrOp.eval, Own.pmodel, Own.PVal.asArr, hasA, hasB,
              Option.map_some] at heval
            rw [hmap, Own.Plain.pvals_map] at heval
            exact heval
          rcases packed_arr_eq_kind h hHok (hc0 a (by simp)) hwA hasA hkA with
            ⟨rfl, rfl, rfl, hoddA⟩ |
            ⟨lA, refsA, capA, bodyA, slotA, ys, rfl, hcA, hctorA, rfl, hneA, hsmA, hskA, haA, rfl, hevenA, hacA, hrelA⟩
          · -- `a` empty
            rcases packed_arr_eq_kind h hHok (hc0 b (by simp)) hwB hasB hkB with
              ⟨rfl, rfl, rfl, hoddB⟩ |
              ⟨lB, refsB, capB, bodyB, slotB, zs, rfl, hcB, hctorB, rfl, hneB, hsmB, hskB, haB, rfl, hevenB, hacB, hrelB⟩
            · -- Both empty → block 2 returns `1`
              simp only [List.nil_append, Own.Plain.placeArr, Own.Plain.consumedVals, Own.Plain.arrSig,
                dropAll_nonloc (v := .ctor0 (Fir.arrInfo 0)) (fun _ hc => by cases hc), Option.map_some,
                Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
              obtain ⟨rfl, rfl⟩ := hplace
              have hext : arrNextExternal external .append [.ctor0 (Fir.arrInfo 0), .ctor0 (Fir.arrInfo 0)]
                  (.ctor0 (Fir.arrInfo 0)) = external := by
                funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
              refine ⟨1, 1, rfl, Or.inl ⟨1, mem, bump, addresses, slots, lists, 0, ?_, h.congr_external hext.symm, ReservedKept.refl slots,
                valueWord_emptyArr addresses, fun _ _ => rfl, ArrKindsPreserved.refl H addresses mem, trivial, rfl, rfl⟩⟩
              refine returns1_of_star (lbl := 2) (env' := env2 1 1) hfn rfl rfl (by arg_eval) (fun rest => ?_)
              refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval)
                hoddA (evalArgs_nil _) rfl rfl ?_
              exact star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval)
                hoddB (evalArgs_nil _) rfl rfl (.refl _)
            · -- `a` empty, `b` non-empty → block 3: copy `b`
              have hexEq : [] ++ bodyB.fields = Src.ArraySpec.extractList bodyB.fields 0 bodyB.fields.length := by
                unfold Src.ArraySpec.extractList; simp
              rw [hexEq] at hplace
              have hneUs : 0 < (Src.ArraySpec.extractList bodyB.fields 0 bodyB.fields.length).length := by
                unfold Src.ArraySpec.extractList; simp [hneB]
              obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil
                (l := Src.ArraySpec.extractList bodyB.fields 0 bodyB.fields.length)
                (by intro h'; rw [h'] at hneUs; simp at hneUs)
              rw [husEq] at hplace
              simp only [Own.Plain.placeArr, ← husEq, Own.Plain.inPlace, Own.Plain.placeCopy] at hplace
              have hlenEqB : bodyB.fields.length = zs.length := listRel_len hrelB
              have hszRet := size_returns (ctx := context) hok.size hacB.arrRead
              have hlenB64 : bodyB.fields.length < 2 ^ 64 := by have := hacB.arrRead.len_lt; omega
              let e3 := (env2 1 slotB.address).insert 2 (UInt64.ofNat zs.length)
              have hto3 : ∀ rest : List Frame, Sem.Star (semStep P)
                  (State.mk mem context ({ fn, label := 0, pos := 0, env := env2 1 slotB.address } :: rest)) 1
                  (State.mk mem context ({ fn, label := 3, pos := 1, env := e3 } :: rest)) := fun rest => by
                refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval)
                  hoddA (evalArgs_nil _) rfl rfl ?_
                refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval)
                  hevenB (evalArgs_nil _) rfl rfl ?_
                exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by unfold env2; arg_eval))
                  hok.size rfl hszRet (.refl _) rfl
              rcases h.extract_packed_unified_kept hok hHok hcB hsmB hskB hacB hrelB (by decide) hlenB64 hneUs with
                ⟨c, mem', bump', slots', lists', cEx, hkept', hinc0, hexRet, hready', hak', hnewKind, _, hrd', hwr'⟩ | hfail
              · simp only [hinc0, Own.Plain.consumedVals, Own.Plain.arrSig,
                  dropAll_nonloc (v := .ctor0 (Fir.arrInfo 0)) (fun _ hc => by cases hc), Option.map_some,
                  Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
                obtain ⟨rfl, rfl⟩ := hplace
                have hext : (fun k => external k + refsIn k [.loc H.size]) =
                    arrNextExternal external .append [.ctor0 (Fir.arrInfo 0), .loc lB] (.loc H.size) := by
                  funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
                refine ⟨1, slotB.address, rfl, Or.inl ⟨c, mem', bump', placeAddr addresses H.size c,
                  slots', lists', 1 + (cEx + 1), ?_, hready'.congr_external hext, hkept',
                  placeAddr_new addresses H.size c, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
                  hak', hnewKind, hrd', hwr'⟩⟩
                refine returns1_of_star (lbl := 3) (env' := e3.insert 3 c) hfn rfl rfl (by arg_eval) (fun rest => ?_)
                refine star_cast ((hto3 rest).trans (c' := cEx + 1) ?_) (by omega)
                rw [hlenEqB] at hexRet
                exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                  (evalArgs3 (by unfold e3 env2; arg_eval) (by arg_eval) (by unfold e3; arg_eval))
                  (hok.packedExtract pw) rfl hexRet (.refl _) (by omega)
              · refine ⟨1, slotB.address, rfl, ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ?_)⟩
                obtain ⟨cF, hF⟩ := hfail ({ fn, label := 3, pos := 2, env := e3, dsts := [3] } :: rest)
                refine ⟨cF + 2, fun clock => ?_⟩
                rw [hlenEqB] at hF
                have hcall := reaches_call (lbl := 3) (pos := 1) (env := e3) (rest := rest)
                  (k := clock + cF) hfn rfl (by body_pos) rfl
                  (evalArgs3 (by unfold e3 env2; arg_eval) (by arg_eval) (by unfold e3; arg_eval))
                  (hok.packedExtract pw) rfl (hF clock)
                have hcomb := Sem.Reaches.star (hto3 rest) hcall
                rwa [show clock + cF + 1 + 1 = clock + (cF + 2) by omega] at hcomb
          · -- `a` non-empty (`lA`)
            have hextA : 1 ≤ external lA := by
              have := hcons lA; simp [Own.Plain.consumedVals, Own.Plain.arrSig, refsIn] at this; omega
            rcases packed_arr_eq_kind h hHok (hc0 b (by simp)) hwB hasB hkB with
              ⟨rfl, rfl, rfl, hoddB⟩ |
              ⟨lB, refsB, capB, bodyB, slotB, zs, rfl, hcB, hctorB, rfl, hneB, hsmB, hskB, haB, rfl, hevenB, hacB, hrelB⟩
            · -- `a` non-empty, `b` empty → block 5: copy `a`, release `a`
              have hexEq : bodyA.fields ++ [] = Src.ArraySpec.extractList bodyA.fields 0 bodyA.fields.length := by
                unfold Src.ArraySpec.extractList; simp
              rw [hexEq] at hplace
              have hneUs : 0 < (Src.ArraySpec.extractList bodyA.fields 0 bodyA.fields.length).length := by
                unfold Src.ArraySpec.extractList; simp [hneA]
              obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil
                (l := Src.ArraySpec.extractList bodyA.fields 0 bodyA.fields.length)
                (by intro h'; rw [h'] at hneUs; simp at hneUs)
              rw [husEq] at hplace
              simp only [Own.Plain.placeArr, ← husEq, Own.Plain.inPlace, Own.Plain.placeCopy] at hplace
              have hlenEqA : bodyA.fields.length = ys.length := listRel_len hrelA
              have hszRet := size_returns (ctx := context) hok.size hacA.arrRead
              have hlenA64 : bodyA.fields.length < 2 ^ 64 := by have := hacA.arrRead.len_lt; omega
              let e5 := (env2 slotA.address 1).insert 4 (UInt64.ofNat ys.length)
              have hto5 : ∀ rest : List Frame, Sem.Star (semStep P)
                  (State.mk mem context ({ fn, label := 0, pos := 0, env := env2 slotA.address 1 } :: rest)) 1
                  (State.mk mem context ({ fn, label := 5, pos := 1, env := e5 } :: rest)) := fun rest => by
                refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval)
                  hevenA (evalArgs_nil _) rfl rfl ?_
                refine star_br_true_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval)
                  hoddB (evalArgs_nil _) rfl rfl ?_
                exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by unfold env2; arg_eval))
                  hok.size rfl hszRet (.refl _) rfl
              rcases h.extract_packed_unified_kept hok hHok hcA hsmA hskA hacA hrelA (by decide) hlenA64 hneUs with
                ⟨c, mem1, bump', slots1, lists1, cEx, hkept1, hinc0, hexRet, hready1, hak1, hnewKind1, _, hrd1, hwr1⟩ | hfail
              · have hlALt : lA < H.size := Own.Proof.cell?_some hcA
                have hvalA : valueWord (placeAddr addresses H.size c) (.loc lA) = some slotA.address := by
                  rw [placeAddr_old (show Own.Plain.Bounded H.size (.loc lA) from hlALt)]; exact haA
                have hready1' := hready1.congr_external (external' := fun k =>
                  (external k - refsIn k [.loc lA] + refsIn k [.loc H.size]) + refsIn k [.loc lA]) (by
                    funext k; by_cases hk : lA = k
                    · subst hk; simp [refsIn]; omega
                    · have hne : ¬ RVal.loc lA = RVal.loc k := fun e => by cases e; exact hk rfl
                      simp [refsIn, hne])
                have hdecP : P.funcs[(t.forKind (.packed pw)).ops.dec]? = some Gen.decArr := by
                  change P.funcs[(t.packed pw).ops.dec]? = _; rw [hok.packedDec pw]; exact hok.dec
                obtain ⟨H₃, mem2, slots2, lists2, cd, hkept2, hd3, hready2, hprot2, htag2, hdecRet⟩ :=
                  decArr_release_unified_tags_kept hdecP hready1' hvalA
                simp only [hinc0, Own.Plain.consumedVals, Own.Plain.arrSig, hd3, Option.map_some,
                  Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
                obtain ⟨rfl, rfl⟩ := hplace
                have hakAll : ArrKindsPreserved H H₃ addresses (placeAddr addresses H.size c) mem mem2 := by
                  intro l' r' m' b' k' hl' hc3' hk'
                  obtain ⟨r1, hc1'⟩ := dropAll_live_of_live hd3 hc3'
                  obtain ⟨addr1, ha1, hload1⟩ := hak1 l' r1 m' b' k' hl' hc1' hk'
                  exact ⟨addr1, ha1, (htag2 l' r' m' b' addr1 hc3' ha1).trans hload1⟩
                have hnewKind2 : LiveArrKind (placeAddr addresses H.size c) mem2 H.size (.packed pw) := by
                  have hbal2 := hready2.idle.balance H.size
                  have hneAL : ¬ RVal.loc lA = RVal.loc H.size := fun e => by cases e; omega
                  simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
                    List.flatten_nil, refsIn, hneAL, ↓reduceIte, Nat.add_zero] at hbal2
                  have hpos2 : 0 < dynCount H₃ H.size := by omega
                  cases hc3new : H₃.cell? H.size with
                  | none => simp [dynCount, hc3new] at hpos2
                  | some cell => cases cell with
                    | dead => simp [dynCount, hc3new] at hpos2
                    | live rN mN bN =>
                      obtain ⟨addrN, haN, hloadN⟩ := hnewKind1
                      exact ⟨addrN, haN, (htag2 H.size rN mN bN addrN hc3new haN).trans hloadN⟩
                have hext : (fun k => external k - refsIn k [.loc lA] + refsIn k [.loc H.size]) =
                    arrNextExternal external .append [.loc lA, .ctor0 (Fir.arrInfo 0)] (.loc H.size) := by
                  funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
                refine ⟨slotA.address, 1, rfl, Or.inl ⟨c, mem2, bump', placeAddr addresses H.size c,
                  slots2, lists2, 1 + (cEx + 1 + (cd + 1)), ?_, hready2.congr_external hext, hkept1.trans hkept2,
                  placeAddr_new addresses H.size c, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
                  hakAll, hnewKind2, hprot2.readable.trans hrd1, hprot2.writable.trans hwr1⟩⟩
                refine returns1_of_star (lbl := 5) (env' := e5.insert 5 c) hfn rfl rfl (by arg_eval) (fun rest => ?_)
                refine star_cast ((hto5 rest).trans (c' := cEx + 1 + (cd + 1)) ?_) (by omega)
                rw [hlenEqA] at hexRet
                refine star_call1_wrap (c' := cd + 1) hfn rfl (by body_pos) rfl
                  (evalArgs3 (by unfold e5 env2; arg_eval) (by arg_eval) (by unfold e5; arg_eval))
                  (hok.packedExtract pw) rfl hexRet ?_ (by omega)
                exact star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
                  (evalArgs1 (by unfold e5 env2; arg_eval)) hdecP rfl hdecRet (.refl _) (by omega)
              · refine ⟨slotA.address, 1, rfl, ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ?_)⟩
                obtain ⟨cF, hF⟩ := hfail ({ fn, label := 5, pos := 2, env := e5, dsts := [5] } :: rest)
                refine ⟨cF + 2, fun clock => ?_⟩
                rw [hlenEqA] at hF
                have hcall := reaches_call (lbl := 5) (pos := 1) (env := e5) (rest := rest)
                  (k := clock + cF) hfn rfl (by body_pos) rfl
                  (evalArgs3 (by unfold e5 env2; arg_eval) (by arg_eval) (by unfold e5; arg_eval))
                  (hok.packedExtract pw) rfl (hF clock)
                have hcomb := Sem.Reaches.star (hto5 rest) hcall
                rwa [show clock + cF + 1 + 1 = clock + (cF + 2) by omega] at hcomb
            · -- Both non-empty → block 6: `copySlice(b, 0, a, |a|, |b|)`
              have hlenEqA : bodyA.fields.length = ys.length := listRel_len hrelA
              have hlenEqB : bodyB.fields.length = zs.length := listRel_len hrelB
              have hszRetA := size_returns (ctx := context) hok.size hacA.arrRead
              have hszRetB := size_returns (ctx := context) hok.size hacB.arrRead
              have hlenA64 : ys.length < 2 ^ 64 := by have := hacA.arrRead.len_lt; omega
              have hlenB64 : zs.length < 2 ^ 64 := by have := hacB.arrRead.len_lt; omega
              have happEq : bodyA.fields ++ bodyB.fields =
                  Src.ArraySpec.copySliceList bodyB.fields 0 bodyA.fields ys.length zs.length := by
                unfold Src.ArraySpec.copySliceList Src.ArraySpec.extractList
                rw [← hlenEqA, ← hlenEqB]
                simp [List.drop_eq_nil_of_le (show bodyA.fields.length ≤ bodyA.fields.length + bodyB.fields.length by omega)]
              rw [happEq] at hplace
              let e6 := ((env2 slotA.address slotB.address).insert 6 (UInt64.ofNat ys.length)).insert 7
                (UInt64.ofNat zs.length)
              have hto6 : ∀ rest : List Frame, Sem.Star (semStep P)
                  (State.mk mem context ({ fn, label := 0, pos := 0, env := env2 slotA.address slotB.address } :: rest)) 2
                  (State.mk mem context ({ fn, label := 6, pos := 2, env := e6 } :: rest)) := fun rest => by
                refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval)
                  hevenA (evalArgs_nil _) rfl rfl ?_
                refine star_br_false_fwd hfn rfl rfl rfl rfl (by unfold env2; arg_eval) (by arg_eval)
                  hevenB (evalArgs_nil _) rfl rfl ?_
                refine star_call1_wrap (c' := 1) hfn rfl (by body_pos) rfl (evalArgs1 (by unfold env2; arg_eval))
                  hok.size rfl hszRetA ?_ (by omega)
                exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl (evalArgs1 (by unfold env2; arg_eval))
                  hok.size rfl hszRetB (.refl _) rfl
              rcases h.copySlice_packed_unified_kept hok hHok hcB hsmB hskB hacB hrelB
                  hcA hsmA hskA haA hacA hrelA hneA hextA (show (0 : Nat) < 2 ^ 64 by decide) hlenA64 hlenB64 with
                ⟨H₃, c, mem', bump', slots', lists', charges, hkept', hinc0, hd3, hcsRet, hready', hak', hnewKind, _, hrd', hwr'⟩ | hfail
              · have hneUs : 0 < (Src.ArraySpec.copySliceList bodyB.fields 0 bodyA.fields ys.length zs.length).length := by
                  rw [← happEq]; simp; omega
                obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil
                  (l := Src.ArraySpec.copySliceList bodyB.fields 0 bodyA.fields ys.length zs.length)
                  (by intro h'; rw [h'] at hneUs; simp at hneUs)
                rw [husEq] at hplace
                simp only [Own.Plain.placeArr, ← husEq, Own.Plain.inPlace, Own.Plain.placeCopy, hinc0,
                  Own.Plain.consumedVals, Own.Plain.arrSig, hd3, Option.map_some,
                  Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
                obtain ⟨rfl, rfl⟩ := hplace
                have hext : (fun k => external k - refsIn k [.loc lA] + refsIn k [.loc H.size]) =
                    arrNextExternal external .append [.loc lA, .loc lB] (.loc H.size) := by
                  funext k; simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, refsIn]
                refine ⟨slotA.address, slotB.address, rfl, Or.inl ⟨c, mem', bump',
                  placeAddr addresses H.size c, slots', lists', 2 + (charges + 1), ?_, hready'.congr_external hext, hkept',
                  placeAddr_new addresses H.size c, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
                  hak', hnewKind, hrd', hwr'⟩⟩
                refine returns1_of_star (lbl := 6) (env' := e6.insert 8 c) hfn rfl rfl (by arg_eval) (fun rest => ?_)
                refine star_cast ((hto6 rest).trans (c' := charges + 1) ?_) (by omega)
                exact star_call1_wrap (c' := 0) hfn rfl (by body_pos) rfl
                  (evalArgs5 (by unfold e6 env2; arg_eval) (by arg_eval) (by unfold e6 env2; arg_eval)
                    (by unfold e6; arg_eval) (by unfold e6; arg_eval))
                  (hok.packedCopySlice pw) rfl hcsRet (.refl _) (by omega)
              · refine ⟨slotA.address, slotB.address, rfl, ArrCallOutcomeK.of_resource (r := .heap) (fun rest => ?_)⟩
                obtain ⟨cF, hF⟩ := hfail ({ fn, label := 6, pos := 3, env := e6, dsts := [8] } :: rest)
                refine ⟨cF + 3, fun clock => ?_⟩
                have hcall := reaches_call (lbl := 6) (pos := 2) (env := e6) (rest := rest)
                  (k := clock + cF) hfn rfl (by body_pos) rfl
                  (evalArgs5 (by unfold e6 env2; arg_eval) (by arg_eval) (by unfold e6 env2; arg_eval)
                    (by unfold e6; arg_eval) (by unfold e6; arg_eval))
                  (hok.packedCopySlice pw) rfl (hF clock)
                have hcomb := Sem.Reaches.star (hto6 rest) hcall
                rwa [show clock + cF + 1 + 2 = clock + (cF + 3) by omega] at hcomb
  | [], heval | [_], heval | _ :: _ :: _ :: _, heval =>
    simp [Own.Plain.evalArr, Src.ArrOp.eval] at heval

end IxCC.Rt.Rc.Array
