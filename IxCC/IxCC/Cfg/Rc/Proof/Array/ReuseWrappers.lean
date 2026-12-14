import IxCC.Cfg.Rc.Proof.Array.Activation
import IxCC.Cfg.Rc.Proof.Physical.ReuseWrappers
import IxCC.Rt.Rc.Array.Proof.UnifiedBasic
import IxCC.Rt.Rc.Array.Proof.UnifiedRelease

/-! # Concrete unified wrapper proofs for `reset` and `reuse` on the array route

Executes `mkReuseUWrapper`, `mkReuseWrapper` (in-place and fallback allocation),
`mkResetUWrapper`, and `mkResetWrapper` (unique, shared, and immediate paths) directly
over `UnifiedAllocatorReady`, preserving both `UnifiedAllocatorReady` and
`ArrKindsPreserved` / `LiveBack` across mixed constructor and array heaps. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc

private theorem placeFresh_eq_placeAddr (addresses : AddressMap) (n : Nat) (a : Lir.Word) :
    placeFresh addresses n a = placeAddr addresses n a := rfl

private theorem unified_balance_idle {nc : Bool} {heap : Heap nc} {external : Nat → Nat}
    {tokens : List RVal} :
    Balance heap (fun k => external k + refsIn k tokens)
      ((none : Option RVal).toList ++ unifiedCursorTokens []) ↔
      Balance heap external tokens := by
  have z : ∀ k, refsIn k ((none : Option RVal).toList ++ unifiedCursorTokens []) = 0 := by
    intro k; simp [unifiedCursorTokens, refsIn]
  constructor
  · intro hb k; have e := hb k; rw [z] at e; dsimp only at e; omega
  · intro hb k; have e := hb k; rw [z]; dsimp only; omega

private theorem writeCell_memFrame {mem : X86.Memory} {addresses : AddressMap} {a : Lir.Word}
    {b : Body} {cls : Nat}
    (hfit : a.toNat + 8 * (1 + b.fields.length) ≤ 2 ^ 64)
    (hle : 8 * (1 + b.fields.length) ≤ classBytes cls) :
    MemFrame mem (Gen.writeCell mem addresses a b cls) (CellBytes a cls) where
  readable := Gen.writeCell_readable
  writable := Gen.writeCell_writable
  bytes y hy := Gen.writeCell_bytes_out hfit (by
    unfold CellBytes at hy
    by_cases hlt : y.toNat < a.toNat
    · exact Or.inl hlt
    · exact Or.inr (by omega))

private theorem slot_separate {nc : Bool} {heap : Heap nc} {addresses : AddressMap}
    {mem : X86.Memory} {external : Nat → Nat} {current : Option RVal}
    {frames : List UnifiedCursorFrame} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (h : UnifiedReleaseInvariant heap addresses mem external current frames
      context base bump limit slots lists)
    {s t : Slot} (hs : s ∈ slots) (ht : t ∈ slots) (hne : s.kind ≠ t.kind) :
    s.address.toNat + classBytes s.cls ≤ t.address.toNat ∨
      t.address.toNat + classBytes t.cls ≤ s.address.toNat := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hs
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ht
  apply h.slot_disjoint i j s t hi hj
  intro e; subst e; rw [hi] at hj; cases hj; exact hne rfl

/-! ## Section 1: In-place reuse on `UnifiedAllocatorReady` -/

/-- In-place reuse of a unique non-array constructor cell in a unified heap: rewrites the cell
storage to `b'` of the same size class, relabels its slot to `heap.size`, preserves all other
live constructor and array cells (including `ArrKindsPreserved`), and leaves every free list
and bump pointer unchanged. -/
theorem _root_.IxCC.Rt.Rc.Array.UnifiedAllocatorReady.inPlace_unified {nc : Bool} {heap : Heap nc}
    {addresses : AddressMap} {mem : X86.Memory}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    {external : Nat → Nat} {l : Nat} {a : Lir.Word} {b b' : Body} {rest kept : List RVal}
    (h : UnifiedAllocatorReady heap addresses mem
      (fun k => external k + refsIn k (.loc l :: rest)) context base bump limit slots lists)
    (hc : heap.cell? l = some (.live 1 .dyn b)) (ha : addresses l = some a)
    (hneArr : b.ctor.key ≠ .arr) (hneArr' : b'.ctor.key ≠ .arr)
    (hlayout : (Gen.layoutOf b'.ctor).ok = true)
    (harity : b'.fields.length = b'.ctor.nobj + b'.ctor.nscalar)
    (hshared : b'.ctor.fieldKinds = List.replicate b'.ctor.nobj .shared)
    (hclass : Gen.classOf b'.ctor = Gen.classOf b.ctor)
    (hmass : ∀ k, refsIn k (b.fields ++ rest) = refsIn k (b'.fields ++ kept))
    (hwords : ∀ j value, b'.fields[j]? = some value → (Gen.fieldWord addresses b'.ctor j value).isSome) :
    ∃ heap' slots',
      reuseCell heap l b' = some (.loc heap.size, heap') ∧
      UnifiedAllocatorReady heap' (placeAddr addresses heap.size a)
        (Gen.writeCell mem addresses a b' (Gen.classOf b.ctor))
        (fun k => external k + refsIn k (.loc heap.size :: kept))
        context base bump limit slots' lists ∧
      ArrKindsPreserved heap heap' addresses (placeAddr addresses heap.size a)
        mem (Gen.writeCell mem addresses a b' (Gen.classOf b.ctor)) := by
  have idle := h.idle
  have hl : l < heap.size := Own.Proof.cell?_some hc
  have hb : Balance heap external (.loc l :: rest) := unified_balance_idle.mp idle.balance
  obtain ⟨_, _, h3, _, _, h6, _⟩ := Own.Rc.reuse_exclusive hc hb
  obtain ⟨a1, _, a3, _⟩ := Own.Rc.reuse_mass_avoid hc hb hmass
  obtain ⟨H', hreuse, hbal'⟩ := Own.Rc.reuseCell_balance hc hb hmass
  rw [Own.Rc.reuseCell_some hc] at hreuse
  cases hreuse
  let heap' := reusedHeap heap l b'
  let addresses' := placeAddr addresses heap.size a
  let mem' := Gen.writeCell mem addresses a b' (Gen.classOf b.ctor)
  let slots' := slots.map (Gen.relabelSlot l heap.size)
  refine ⟨heap', slots', Own.Rc.reuseCell_some hc, ?_, ?_⟩
  · obtain ⟨-, sa, hsa, hsak, hsaddr, hscls, oldCell0⟩ := idle.live_ctor hc hneArr
    have hsaa : sa.address = a := Option.some.inj (hsaddr.symm.trans ha)
    have oldCell : Gen.LiveCell addresses mem a 1 b := hsaa ▸ oldCell0
    have hvalid := idle.slot_valid sa hsa
    have hbytes : Gen.cellBytesOf b'.ctor = Gen.cellBytesOf b.ctor := by
      unfold Gen.cellBytesOf; rw [hclass]
    have hlen := (Gen.cellBytesOf_le hlayout).2.1
    have hfit := oldCell.fit
    have hw : a.toNat + 8 * (1 + b'.fields.length) ≤ 2 ^ 64 := by omega
    have hcbEq : classBytes sa.cls = Gen.cellBytesOf b.ctor := by rw [hscls]; rfl
    have hregion : 8 * (1 + b'.fields.length) ≤ classBytes (Gen.classOf b.ctor) := by
      show 8 * (1 + b'.fields.length) ≤ Gen.cellBytesOf b.ctor; omega
    have hfr : MemFrame mem mem' (CellBytes a (Gen.classOf b.ctor)) :=
      writeCell_memFrame hw hregion
    have hmapNew : ∀ k, RVal.loc k ∈ b'.fields → addresses' k = addresses k := by
      intro k hk
      have hne : k ≠ heap.size := fun e => by subst e; exact Own.Rc.refsIn_eq_zero a3 hk
      exact ite_eq_right hne
    have newCell : Gen.LiveCell addresses' mem' a 1 b' :=
      oldCell.rewrite hlayout harity hshared hclass hwords hmapNew
    have keep : ∀ k c, heap.cell? k = some c → k ≠ l → heap'.cell? k = some c := by
      intro k c hk hkl
      have hks : k ≠ heap.size := Nat.ne_of_lt (Own.Proof.cell?_some hk)
      rw [Own.Rc.reusedHeap_cell hl, ite_eq_right hks, ite_eq_right (Ne.symm hkl)]
      exact hk
    have inv : UnifiedReleaseInvariant heap' addresses' mem'
        (fun k => external k + refsIn k (.loc heap.size :: kept)) none []
        context base bump limit slots' lists := by
      refine {
        balance := unified_balance_idle.mpr hbal'
        fields_live := ?_
        bounds := idle.bounds
        slot_valid := ?_
        slot_disjoint := ?_
        slot_accounted := ?_
        slot_live := ?_
        placed := ?_
        slot_pending := ?_
        cursors := trivial
        cursor_distinct := List.nodup_nil
        cursors_placed := fun _ _ _ heq => by simp at heq
        pending_exact := ?_
        free_exact := ?_
        free_distinct := idle.free_distinct
        free_placed := ?_
        free_chains := ?_
        free_heads := ?_
        head_writable := ?_
        context_lower := idle.context_lower
        context_fit := idle.context_fit
        context_before := idle.context_before }
      · intro k r body child hk hchild
        rw [Own.Rc.reusedHeap_cell hl] at hk
        by_cases hks : k = heap.size
        · rw [ite_eq_left hks] at hk; cases hk
          have hp := Own.Rc.refsIn_pos hchild
          have hd := Own.Rc.reuse_mass_live hb hc hmass (k := child)
            (by rw [Own.Rc.refsIn_append]; omega)
          obtain ⟨cr, cb, hcell⟩ := Gen.live_of_dynCount hd
          have hcl : child ≠ l := fun e => by subst e; exact Own.Rc.refsIn_eq_zero a1 hchild
          exact ⟨cr, cb, keep child _ hcell hcl⟩
        · rw [ite_eq_right hks] at hk
          by_cases hlk : l = k
          · rw [ite_eq_left hlk] at hk; cases hk
          · rw [ite_eq_right hlk] at hk
            obtain ⟨cr, cb, hcell⟩ := idle.fields_live k r body child hk hchild
            have hcl : child ≠ l := fun e => by subst e; exact Own.Rc.fields_avoid h3 hk hchild
            exact ⟨cr, cb, keep child _ hcell hcl⟩
      · intro slot hm
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
        simpa using idle.slot_valid s hs
      · intro i j si sj hi hj hne
        rw [List.getElem?_map] at hi hj
        cases hsi : slots[i]? with
        | none => simp [hsi] at hi
        | some s =>
          cases hsj : slots[j]? with
          | none => simp [hsj] at hj
          | some t =>
            simp only [hsi, hsj, Option.map_some, Option.some.injEq] at hi hj
            subst hi hj
            simpa using idle.slot_disjoint i j s t hsi hsj hne
      · intro n lo hi
        obtain ⟨s, hs, hacc⟩ := idle.slot_accounted n lo hi
        exact ⟨Gen.relabelSlot l heap.size s, List.mem_map.mpr ⟨s, hs, rfl⟩, by simpa using hacc⟩
      · intro slot hm loc hk
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
        rcases Gen.relabelSlot_kind l heap.size s with ⟨hold, hnew⟩ | ⟨hne, hsame⟩
        · rw [hnew] at hk; cases hk
          obtain ⟨r0, b0, hc0, ha0, hcell0⟩ := idle.slot_live s hs l hold
          rw [hc] at hc0
          obtain ⟨-, -, hb0⟩ := Own.Cell.live.inj (Option.some.inj hc0)
          subst hb0
          have hsaddr' : s.address = a := Option.some.inj (ha0.symm.trans ha)
          have hsc : s.cls = Gen.classOf b.ctor := by
            cases hcell0 with
            | ctor _ hcls _ => exact hcls
            | arr hctor _ _ _ _ _ _ _ => rw [hctor] at hneArr; exact absurd rfl hneArr
            | nat _ hb _ _ _ _ => rw [hb] at hneArr; exact absurd rfl hneArr
          refine ⟨1, b', Own.Rc.reusedHeap_new heap l b', ?_, ?_⟩
          · show placeAddr addresses heap.size a heap.size = some (Gen.relabelSlot l heap.size s).address
            rw [Gen.relabelSlot_address, hsaddr']; simp [placeAddr]
          · rw [Gen.relabelSlot_address, Gen.relabelSlot_cls, hsaddr', hsc]
            exact .ctor hneArr' hclass.symm newCell
        · rw [hsame] at hk
          have hkl : loc ≠ l := fun e => by subst e; exact hne hk
          obtain ⟨r0, b0, hc0, ha0, hcell0⟩ := idle.slot_live s hs loc hk
          have hloc : loc < heap.size := Own.Proof.cell?_some hc0
          have hdis := idle.live_disjoint hsa hs hsak hk (Ne.symm hkl)
          rw [hsaa, hscls] at hdis
          have hcell' : UnifiedLiveCell (nc := nc) addresses' mem' s.address r0 s.cls b0 := by
            refine (hcell0.frame hfr ?_).map_congr ?_
            · intro x hx1 hx2 hcb
              unfold CellBytes at hcb
              omega
            · intro v hv
              cases v with
              | lit lit => cases lit <;> rfl
              | ctor0 _ | erased => rfl
              | loc ch =>
                have hneCh : ch ≠ heap.size := fun e => by
                  subst e; exact Own.Rc.fields_avoid h6 hc0 hv
                simp [addresses', placeAddr, valueWord, hneCh]
          refine ⟨r0, b0, keep loc _ hc0 hkl, ?_, ?_⟩
          · rw [Gen.relabelSlot_address]
            show placeAddr addresses heap.size a loc = some s.address
            simp only [placeAddr, Nat.ne_of_lt hloc, ↓reduceIte]; exact ha0
          · rw [Gen.relabelSlot_address, Gen.relabelSlot_cls]; exact hcell'
      · intro loc refs mode body hk
        rw [Own.Rc.reusedHeap_cell hl] at hk
        by_cases hks : loc = heap.size
        · subst hks
          rw [ite_eq_left rfl] at hk; cases hk
          refine ⟨rfl, Gen.relabelSlot l heap.size sa, List.mem_map.mpr ⟨sa, hsa, rfl⟩, ?_⟩
          rcases Gen.relabelSlot_kind l heap.size sa with ⟨_, hnew⟩ | ⟨hne, _⟩
          · exact hnew
          · exact absurd hsak hne
        · rw [ite_eq_right hks] at hk
          by_cases hlk : l = loc
          · rw [ite_eq_left hlk] at hk; cases hk
          · rw [ite_eq_right hlk] at hk
            obtain ⟨rfl, s, hs, hsk⟩ := idle.placed loc refs mode body hk
            refine ⟨rfl, Gen.relabelSlot l heap.size s, List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
            rcases Gen.relabelSlot_kind l heap.size s with ⟨hold, _⟩ | ⟨_, hsame⟩
            · rw [hsk] at hold; cases hold; exact absurd rfl hlk
            · rw [hsame]; exact hsk
      · intro slot hm loc suf pred hk
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
        rcases Gen.relabelSlot_kind l heap.size s with ⟨_, hnew⟩ | ⟨_, hsame⟩
        · rw [hnew] at hk; cases hk
        · rw [hsame] at hk
          have hd := idle.slot_pending s hs loc suf pred hk
          have hloc : loc < heap.size := Own.Proof.cell?_some hd
          rw [Own.Rc.reusedHeap_cell hl, ite_eq_right (Nat.ne_of_lt hloc)]
          by_cases hlk : l = loc
          · rw [ite_eq_left hlk]
          · rw [ite_eq_right hlk]; exact hd
      · intro slot hm loc suf pred
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
        constructor
        · intro hk
          exfalso
          rcases Gen.relabelSlot_kind l heap.size s with ⟨_, hnew⟩ | ⟨_, hsame⟩
          · rw [hnew] at hk; cases hk
          · rw [hsame] at hk
            obtain ⟨_, _, _, heq, _⟩ := (idle.pending_exact s hs loc suf pred).mp hk
            simp at heq
        · rintro ⟨_, _, _, heq, _⟩; simp at heq
      · intro slot hm
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
        rw [Gen.relabelSlot_free, Gen.relabelSlot_address, Gen.relabelSlot_cls]
        exact idle.free_exact s hs
      · intro cls x hx
        obtain ⟨s, hs, hsx, hsc, hsk⟩ := idle.free_placed cls x hx
        exact ⟨Gen.relabelSlot l heap.size s, List.mem_map.mpr ⟨s, hs, rfl⟩, by simpa using hsx,
          by simpa using hsc, (Gen.relabelSlot_free l heap.size s).mpr hsk⟩
      · apply idle.freeChains_frame hfr
        intro s hs hsf x hx1 hx2 hcb
        have hsep := slot_separate idle hsa hs (by rw [hsak, hsf]; intro e; cases e)
        rw [hsaa, hscls] at hsep
        have hsv := idle.slot_valid s hs
        have h8 : 8 ≤ classBytes s.cls := by
          have := classWords_pos hsv.1; unfold classBytes; omega
        unfold CellBytes at hcb; omega
      · intro cls lo hi
        have hcb := idle.context_before
        have hcf := idle.context_fit
        have hhn := Gen.freeHead_toNat hcf hi
        exact Gen.writeCell_wordAt hw (by rw [hhn]; omega)
          (Or.inl (by rw [hhn]; have := hvalid.2.2.2.2.1; rw [hsaa] at this; omega))
          (idle.free_heads cls lo hi)
      · intro cls lo hi j hj
        rw [Gen.writeCell_writable]
        exact idle.head_writable cls lo hi j hj
    have hlo : base.toNat ≤ a.toNat := by rw [← hsaa]; exact hvalid.2.2.2.2.1
    have hhi : a.toNat + 8 * (1 + b'.fields.length) ≤ bump.toNat := by
      have := hvalid.2.2.2.2.2; rw [hsaa, hcbEq] at this; omega
    have hprot := Gen.writeCell_protected (mem := mem) (addresses := addresses) (b := b')
      (cls := Gen.classOf b.ctor) (context := context) hw hlo hhi
    have hcl := idle.context_lower
    have hcb := idle.context_before
    have hcf := idle.context_fit
    refine {
      idle := inv
      bump_aligned := h.bump_aligned
      bump_word := by
        have hba : (bumpAddress context).toNat = context.toNat - 40 := by
          simpa [bumpAddress] using h.toArrayAllocator.bump_toNat
        exact hprot.word h.bump_word
          (fun j hj => Or.inl (by rw [addr_toNat (by omega), hba]; omega))
          (fun j hj => Or.inl (by rw [addr_toNat (by omega), hba]; omega))
      limit_word := by
        have hla : (limitAddress context).toNat = context.toNat - 32 := by
          simpa [limitAddress] using h.toArrayAllocator.limit_toNat
        exact hprot.word h.limit_word
          (fun j hj => Or.inl (by rw [addr_toNat (by omega), hla]; omega))
          (fun j hj => Or.inl (by rw [addr_toNat (by omega), hla]; omega))
      bump_writable := fun j hj => by rw [hprot.writable]; exact h.bump_writable j hj
      arena_access := fun x hx1 hx2 => by rw [hprot.readable, hprot.writable]; exact h.arena_access x hx1 hx2 }
  · obtain ⟨-, sa, hsa, hsak, hsaddr, hscls, oldCell0⟩ := idle.live_ctor hc hneArr
    have hsaa : sa.address = a := Option.some.inj (hsaddr.symm.trans ha)
    have oldCell : Gen.LiveCell addresses mem a 1 b := hsaa ▸ oldCell0
    have hbytes : Gen.cellBytesOf b'.ctor = Gen.cellBytesOf b.ctor := by
      unfold Gen.cellBytesOf; rw [hclass]
    have hlen := (Gen.cellBytesOf_le hlayout).2.1
    have hfit := oldCell.fit
    have hw : a.toNat + 8 * (1 + b'.fields.length) ≤ 2 ^ 64 := by omega
    have hregion : 8 * (1 + b'.fields.length) ≤ classBytes (Gen.classOf b.ctor) := by
      show 8 * (1 + b'.fields.length) ≤ Gen.cellBytesOf b.ctor; omega
    have hfr : MemFrame mem mem' (CellBytes a (Gen.classOf b.ctor)) :=
      writeCell_memFrame hw hregion
    apply memFrame_arrKindsPreserved_of_live h (fun k hk => by simp [placeAddr, Nat.ne_of_lt hk]) hfr
    · intro k r m bd hk hc'
      obtain ⟨r0, h0⟩ := (LiveBack.of_reuseCell (Own.Rc.reuseCell_some hc)).2 k r m bd hk hc'
      exact ⟨r0, m, bd, h0⟩
    · intro slot k hsm hsk hliveK x hx1 hx2 hcb
      have hkl : k ≠ l := by
        intro e; subst e
        obtain ⟨r, m, bd, hc'⟩ := hliveK
        rw [Own.Rc.reusedHeap_cell hl, ite_eq_right (Nat.ne_of_lt hl), ite_eq_left rfl] at hc'
        cases hc'
      have hdis := idle.live_disjoint hsa hsm hsak hsk (Ne.symm hkl)
      rw [hsaa, hscls] at hdis
      have hsv := idle.slot_valid slot hsm
      have h4 : 4 ≤ classBytes slot.cls := by
        have := classWords_pos hsv.1; unfold classBytes; omega
      unfold CellBytes at hcb; omega

/-! ## Section 2: Unified `Procs.inc` and `Gen.decArr` caller adapters -/

/-- Execute `Rt.Rc.Procs.inc` in an ambient program over `UnifiedAllocatorReady`, returning
`ArrKindsPreserved` or `.resource .heap`. -/
theorem arr_inc_caller_unified {nc : Bool} {P : Lir.Program} {incProc : Nat}
    (hinc : P.funcs[incProc]? = some Rt.Rc.Procs.inc)
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {roots : List RVal} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (hHok : HeapOk H)
    (ready : UnifiedAllocatorReady H addresses mem (holdRoots external roots)
      context base bump limit slots lists)
    {value : RVal} {word : Lir.Word}
    (hperm : CanDup H value) (hword : valueWord addresses value = some word)
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdst : caller.dsts = []) :
    (∃ H' mem',
      Own.Rc.inc H value 1 = some H' ∧
      UnifiedAllocatorReady H' addresses mem' (holdRoots external (value :: roots))
        context base bump limit slots lists ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧
      Sem.Star (Lir.semStep P)
        { mem, ctx := context,
          stack := { fn := incProc, label := 0, pos := 0, env := Rt.Rc.Procs.incEnv word } :: caller :: callers } 0
        { mem := mem', ctx := context, stack := caller :: callers }) ∨
    Sem.Reaches (Lir.semStep P)
      { mem, ctx := context,
        stack := { fn := incProc, label := 0, pos := 0, env := Rt.Rc.Procs.incEnv word } :: caller :: callers }
      0 (.resource .heap) := by
  have hrebase : (fun k => holdRoots external roots k + refsIn k [value]) =
      holdRoots external (value :: roots) := by
    funext k; simp only [holdRoots, refsIn]; omega
  rcases ready.inc_or_fails hinc hword hperm with
    ⟨H', mem', hincH, hincStep, hready', _, hret0⟩ | hfail
  · have htag : LiveTagPreserved H' addresses mem mem' :=
      ready.incAll_liveTagPreserved (vs := [value]) (ys := [word])
        (.cons hword .nil) (by intro u hu; simp at hu; subst hu; exact hperm)
        (.cons hincStep (.nil mem')) hHok (by simp [Own.Plain.incList, hincH])
    exact .inl ⟨H', mem', hincH, hready'.congr_external hrebase,
      TagPreserved.to_arrKindsPreserved (fun _ _ => rfl) htag,
      hret0 caller callers hdst⟩
  · exact .inr (hfail (caller :: callers) 0)

/-- Execute `Gen.decArr` in an ambient program over `UnifiedAllocatorReady`, returning
`ArrKindsPreserved`. -/
theorem arr_dec_caller_unified {nc : Bool} {P : Lir.Program} {decProc : Nat}
    (hdec : P.funcs[decProc]? = some Gen.decArr)
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    {value : RVal} {word : Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem
      (fun k => external k + refsIn k [value]) context base bump limit slots lists)
    (hword : valueWord addresses value = some word)
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdst : caller.dsts = []) :
    ∃ H' mem' slots' lists' charges,
      dropAll H [value] = some H' ∧
      UnifiedAllocatorReady H' addresses mem' external context base bump limit slots' lists' ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧
      Sem.Star (Lir.semStep P)
        { mem, ctx := context,
          stack := { fn := decProc, label := 0, pos := 0, env := decArrEnv word } :: caller :: callers }
        charges
        { mem := mem', ctx := context, stack := caller :: callers } := by
  obtain ⟨H', mem', slots', lists', charges, hdrop, hready', _, htag, hret0⟩ :=
    decArr_release_unified_tags hdec ready hword
  exact ⟨H', mem', slots', lists', charges, hdrop, hready',
    TagPreserved.to_arrKindsPreserved (fun _ _ => rfl) htag, hret0 caller callers hdst⟩

/-! ## Section 3: `mkReuseUWrapper` and `mkReuseWrapper` over `UnifiedAllocatorReady` -/

/-- Execute the in-place `reuseStores` block (block 0 of `mkReuseUWrapper` or block 1 of
`mkReuseWrapper`) over `UnifiedAllocatorReady`, returning `a` in place. -/
theorem arr_reuse_inplace_block_exec {nc : Bool} {P : Lir.Program} {wrapper fnBlk dst : Nat}
    {lay : CellLayout} {cls : Nat} {fn : Lir.Func}
    (hfn : P.funcs[wrapper]? = some fn)
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {l : Nat} {a : Lir.Word} {b : Body} {ctor : Fir.CtorInfo}
    {vs rest : List RVal} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (hlay : lay = CellLayout.ofFields ctor.arity ctor.tag)
    (hblk : fn.blocks[fnBlk]? = some {
      body := (Lir.Stmt.store .w64 { base := some (.v 0), disp := 0 }
          (.imm (dynamicHeader lay.nobj cls lay.tag 1)) ::
        (List.range lay.nobj).map fun j =>
          Lir.Stmt.store .w64 { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) } (.v (j + 1))).toArray
      term := .ret [.v 0] })
    (ready : UnifiedAllocatorReady H addresses mem
      (fun k => external k + refsIn k (.loc l :: (vs ++ rest)))
      context base bump limit slots lists)
    (hc : H.cell? l = some (.live 1 .dyn b)) (ha : addresses l = some a)
    (hneArrB : b.ctor.key ≠ .arr) (hneArrC : ctor.key ≠ .arr)
    (hbfZero : ∀ k, refsIn k b.fields = 0)
    (hvc : Own.Plain.Ctx.validReuseCtor ctor = some cls)
    (hclsB : Gen.classOf b.ctor = cls)
    (harity : vs.length = ctor.arity)
    {env : Lir.Env} {words : Nat → Lir.Word}
    (hptr : env[0]? = some a)
    (hregs : ∀ j < ctor.arity, env[j + 1]? = some (words j))
    (hvals : ∀ j u, vs[j]? = some u → valueWord addresses u = some (words j))
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdst : caller.dsts = [dst]) :
    ∃ H' slots',
      reuseCell H l { ctor, fields := vs } = some (.loc H.size, H') ∧
      UnifiedAllocatorReady H' (placeAddr addresses H.size a)
        (Gen.writeCell mem addresses a { ctor, fields := vs } cls)
        (fun k => external k + refsIn k (.loc H.size :: rest))
        context base bump limit slots' lists ∧
      ArrKindsPreserved H H' addresses (placeAddr addresses H.size a)
        mem (Gen.writeCell mem addresses a { ctor, fields := vs } cls) ∧
      Sem.Star (Lir.semStep P)
        { mem, ctx := context, stack := { fn := wrapper, label := fnBlk, pos := 0, env } :: caller :: callers } 0
        { mem := Gen.writeCell mem addresses a { ctor, fields := vs } cls, ctx := context,
          stack := { caller with env := caller.env.insert dst a, dsts := [] } :: callers } := by
  obtain ⟨_, _, _, _, hnsc, hnobj, hfk, _, hokC, _, hclsC, _⟩ := validReuseCtor_full hvc
  have hclass : Gen.classOf ctor = Gen.classOf b.ctor := by rw [hclsC, hclsB]
  have hmass : ∀ k, refsIn k (b.fields ++ (vs ++ rest)) = refsIn k (vs ++ rest) := by
    intro k; simp only [refsIn_append, hbfZero k, Nat.zero_add]
  have hfw : ∀ j u, vs[j]? = some u → Gen.fieldWord addresses ctor j u = some (words j) := by
    intro j u hj
    have hlt : j < ctor.nobj := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    simp only [Gen.fieldWord, hlt, ↓reduceIte]
    exact hvals j u hj
  have hwords : ∀ j u, vs[j]? = some u → (Gen.fieldWord addresses ctor j u).isSome := by
    intro j u hj; rw [hfw j u hj]; rfl
  obtain ⟨H', slots', hrc, hready', hak⟩ :=
    ready.inPlace_unified (b' := { ctor, fields := vs }) (kept := rest)
      hc ha hneArrB hneArrC hokC (by dsimp only; omega)
      (by dsimp only; rw [hnobj]; exact hfk) hclass hmass hwords
  rw [hclsB] at hready' hak
  obtain ⟨-, sa, _, _, hsaddr, _, oldCell0⟩ := ready.idle.live_ctor hc hneArrB
  have hsaa : sa.address = a := Option.some.inj (hsaddr.symm.trans ha)
  have oldCell : Gen.LiveCell addresses mem a 1 b := hsaa ▸ oldCell0
  have hbytes : Gen.cellBytesOf ctor = Gen.cellBytesOf b.ctor := by
    unfold Gen.cellBytesOf; rw [hclass]
  have hlen : 8 * (1 + vs.length) ≤ Gen.cellBytesOf b.ctor := by
    have h1 := (Gen.cellBytesOf_le hokC).2.1; rw [← hbytes]; omega
  obtain ⟨hhdrW, hpayW⟩ := liveCell_writable_header_fields oldCell hlen
  have hex := writeHeader_and_fields_exec (addresses := addresses) (b := { ctor, fields := vs })
    (cls := cls) (env := env) (mem := mem) (ctx := context) (words := words)
    (valArg := fun j => .v (j + 1)) hptr (by dsimp only; omega)
    (fun j hj => by dsimp only at hj; simpa [Lir.Arg.eval] using hregs j (by omega)) hfw hhdrW hpayW
  have hnobjLay : lay.nobj = vs.length := by rw [hlay]; simp [CellLayout.ofFields, harity]
  have htagLay : lay.tag = ctor.tag := by rw [hlay]; simp [CellLayout.ofFields]
  have hhdrEq : dynamicHeader lay.nobj cls lay.tag 1 = dynamicHeader ctor.nobj cls ctor.tag 1 := by
    rw [hnobjLay, htagLay, hnobj, harity]
  have hblk' : fn.blocks[fnBlk]? = some {
      body := (Lir.Stmt.store .w64 { base := some (.v 0), disp := 0 }
          (.imm (dynamicHeader ctor.nobj cls ctor.tag 1)) ::
        (List.range vs.length).map fun j =>
          Lir.Stmt.store .w64 { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) } (.v (j + 1))).toArray
      term := .ret [.v 0] } := by
    rw [hhdrEq, hnobjLay] at hblk; exact hblk
  have hstmts := Lir.star_stmts (p := P) (ctx := context) (rest := caller :: callers) (dsts := [])
    hfn hblk' (pre := []) (post := []) (by simp) (by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · rfl
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs'; rfl) hex
  have hret := Lir.step_ret_caller (p := P) (vals := [a]) (ρ := caller.env.insert dst a)
    (mem := Gen.writeCell mem addresses a { ctor, fields := vs } cls) (ctx := context)
    (fr := { fn := wrapper, label := fnBlk, pos := 1 + vs.length, env })
    (caller := caller) (rest' := callers) hfn hblk' (by simp; omega) rfl
    (by simp [Lir.evalArgs, Lir.Arg.eval, hptr]) (by simp [hdst, Lir.bindParams])
  refine ⟨H', slots', hrc, hready', hak, ?_⟩
  have hstmts' : Sem.Star (Lir.semStep P)
      { mem, ctx := context, stack := { fn := wrapper, label := fnBlk, pos := 0, env } :: caller :: callers } 0
      { mem := Gen.writeCell mem addresses a { ctor, fields := vs } cls, ctx := context,
        stack := { fn := wrapper, label := fnBlk, pos := 1 + vs.length, env } :: caller :: callers } := by
    simpa [Nat.add_comm] using hstmts
  simpa using hstmts'.trans (Sem.Star.single (Lir.semStep_next.mpr hret))

private theorem reuse_publishFields_memFrame {mem : X86.Memory} {a : Lir.Word}
    {words : Nat → Lir.Word} {count cls : Nat}
    (ha : a.toNat + classBytes cls < 2 ^ 63)
    (hcb : 8 * (count + 1) ≤ classBytes cls) :
    MemFrame mem (publishFields mem a words (List.range count)) (CellBytes a cls) := by
  have hgen : ∀ (indices : List Nat) (m : X86.Memory),
      (∀ i ∈ indices, i < count) → MemFrame m (publishFields m a words indices) (CellBytes a cls) := by
    intro indices
    induction indices with
    | nil => intro m _; exact MemFrame.refl m (CellBytes a cls)
    | cons i rest ih =>
      intro m hi
      have hlt : i < count := hi i List.mem_cons_self
      have hfa : (fieldAddress a i).toNat = a.toNat + 8 * (i + 1) :=
        fieldAddress_nat (by omega) hlt
      have h1 : MemFrame m (m.write .w64 (fieldAddress a i) (words i)) (CellBytes a cls) := by
        refine (MemFrame.write m .w64 (fieldAddress a i) (words i)
          (by simp only [X86.Width.bytes]; rw [hfa]; omega)).mono ?_
        intro y hy; unfold Span at hy; rw [hfa] at hy; simp [X86.Width.bytes] at hy
        exact ⟨by omega, by omega⟩
      exact h1.trans (ih _ (fun j hj => hi j (List.mem_cons_of_mem _ hj)))
  exact hgen (List.range count) mem (fun i hi => List.mem_range.mp hi)

private theorem reuse_arrayAllocator_frame_cell {mem mem' : X86.Memory}
    {context base bump limit a : Lir.Word} {lists : Nat → List Lir.Word} {cls : Nat}
    (ha : ArrayAllocator mem context base bump limit lists)
    (hfr : MemFrame mem mem' (CellBytes a cls))
    (halloc : Allocated base bump lists a (classBytes cls)) :
    ArrayAllocator mem' context base bump limit lists :=
  ha.frame hfr (fun k hk => Allocated.not_allocBytes ha halloc k hk.1 hk.2)

private theorem reuse_freeChain_write64_frame {mem : X86.Memory} {wa val : Lir.Word}
    {chain : List Lir.Word}
    (hchain : FreeChain mem chain) (hwa : wa.toNat + 8 ≤ 2 ^ 64)
    (hfit : ∀ a ∈ chain, a.toNat + 8 ≤ 2 ^ 64)
    (hsep : ∀ a ∈ chain, a.toNat + 8 ≤ wa.toNat ∨ wa.toNat + 8 ≤ a.toNat) :
    FreeChain (mem.write .w64 wa val) chain := by
  induction chain with
  | nil => trivial
  | cons a tail ih =>
    obtain ⟨hw, ht⟩ := hchain
    exact ⟨wordAt_write64_disjoint hw hwa (hfit a (by simp)) (hsep a (by simp)),
      ih ht (fun b hb => hfit b (by simp [hb])) (fun b hb => hsep b (by simp [hb]))⟩

private theorem reuse_pop_free_head_ge1 {mem : X86.Memory} {context base bump limit : Lir.Word}
    {freeLists : Nat → List Lir.Word}
    (h : ArrayAllocator mem context base bump limit freeLists)
    {cls : Nat} {addr : Lir.Word} {tail : List Lir.Word}
    (hlo : 1 ≤ cls) (hhi : cls ≤ maxClass) (hlist : freeLists cls = addr :: tail) :
    let headAddr := freeHeadAddress context (UInt64.ofNat cls)
    let mem1 := mem.write .w64 headAddr (tail.headD 0)
    ArrayAllocator mem1 context base bump limit (Gen.popFree freeLists cls) := by
  intro headAddr mem1
  have hcl := h.context_lower
  have hcf := h.context_fit
  have hcb := h.context_before
  have hlim := h.limit_fit
  have hbn := h.bump_toNat
  have hln := h.limit_toNat
  have hhn : headAddr.toNat = context.toNat + 8 * cls := h.freeHead_toNat hhi
  have hmem_old : ∀ c a, a ∈ Gen.popFree freeLists cls c → a ∈ freeLists c := by
    intro c a ha
    by_cases hce : c = cls
    · subst hce; rw [hlist]; exact List.mem_cons_of_mem _ (by simpa [Gen.popFree, hlist] using ha)
    · simpa [Gen.popFree, hce] using ha
  refine ⟨h.context_lower, h.context_fit, h.context_before, h.base_le_bump, h.bump_le_limit,
    h.limit_fit, h.bump_aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wordAt_write64_disjoint h.bump_word (by omega) (by rw [hbn]; omega) (Or.inl (by rw [hbn]; omega))
  · exact wordAt_write64_disjoint h.limit_word (by omega) (by rw [hln]; omega) (Or.inl (by rw [hln]; omega))
  · intro j hj; simpa [mem1, X86.Memory.write] using h.bump_writable j hj
  · intro a ha1 ha2; simpa [mem1, X86.Memory.write] using h.arena_access a ha1 ha2
  · intro c hc1 hc2
    by_cases hce : c = cls
    · subst hce
      simpa [Gen.popFree, hlist, mem1] using wordAt_write64 (v := tail.headD 0) (h.free_heads c hc1 hc2).readable
    · have hhn_c := h.freeHead_toNat hc2
      have hsep : (freeHeadAddress context (UInt64.ofNat c)).toNat + 8 ≤ headAddr.toNat ∨
          headAddr.toNat + 8 ≤ (freeHeadAddress context (UInt64.ofNat c)).toNat := by omega
      simpa [Gen.popFree, hce] using wordAt_write64_disjoint (h.free_heads c hc1 hc2) (by omega) (by omega) hsep
  · intro c hc1 hc2 j hj; simpa [mem1, X86.Memory.write] using h.head_writable c hc1 hc2 j hj
  · intro c
    have hch_old : FreeChain mem (Gen.popFree freeLists cls c) := by
      by_cases hce : c = cls
      · subst hce; have hc := h.free_chains c; rw [hlist] at hc; simpa [Gen.popFree, hlist] using hc.2
      · simpa [Gen.popFree, hce] using h.free_chains c
    exact reuse_freeChain_write64_frame hch_old (by omega)
      (fun a ha => by
        have hpos := h.free_cls_pos c a (hmem_old c a ha)
        have h8 : 8 ≤ classBytes c := by have := classWords_pos hpos.1; unfold classBytes; omega
        have hin := h.free_in_arena c a (hmem_old c a ha)
        have hbl := h.bump_le_limit
        omega)
      (fun a ha => Or.inr (by have := h.free_in_arena c a (hmem_old c a ha); omega))
  · intro c
    by_cases hce : c = cls
    · subst hce; have hnd := h.free_distinct c; rw [hlist, List.nodup_cons] at hnd
      simpa [Gen.popFree, hlist] using hnd.2
    · simpa [Gen.popFree, hce] using h.free_distinct c
  · intro c a ha; exact h.free_cls_pos c a (hmem_old c a ha)
  · intro c a ha; exact h.free_in_arena c a (hmem_old c a ha)
  · intro c₁ c₂ a₁ a₂ ha₁ ha₂; exact h.free_disjoint c₁ c₂ a₁ a₂ (hmem_old c₁ a₁ ha₁) (hmem_old c₂ a₂ ha₂)

/-- Execute `mkReuseWrapper` block 2 (fallback fresh allocation when `v0 = 1 = .erased`) over
`UnifiedAllocatorReady`, producing either a fresh published cell (with `ArrKindsPreserved`)
or `.resource .heap`. -/
theorem arr_reuse_fallback_block_exec {nc : Bool} {P : Lir.Program} {wrapper allocProc dst : Nat}
    {ctor : Fir.CtorInfo} {cls : Nat}
    (hfn : P.funcs[wrapper]? = some (mkReuseWrapper allocProc (CellLayout.ofFields ctor.arity ctor.tag) cls))
    (halloc : P.funcs[allocProc]? = some (Gen.alloc (CellLayout.ofFields ctor.arity ctor.tag)))
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {vs : List RVal} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (hHok : HeapOk H)
    (ready : UnifiedAllocatorReady H addresses mem
      (fun k => external k + refsIn k vs) context base bump limit slots lists)
    (hneArr : ctor.key ≠ .arr)
    (hvc : Own.Plain.Ctx.validReuseCtor ctor = some cls)
    (harity : vs.length = ctor.arity)
    {env : Lir.Env} {words : Nat → Lir.Word}
    (hregs : ∀ j < ctor.arity, env[j + 1]? = some (words j))
    (hvals : ∀ j u, vs[j]? = some u → valueWord addresses u = some (words j))
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdst : caller.dsts = [dst]) :
    (∃ address next finalMem finalSlots finalLists,
      UnifiedAllocatorReady (H.alloc .rc { ctor, fields := vs }).2
        (placeAddr addresses H.size address) finalMem
        (fun k => external k + refsIn k [(H.alloc .rc { ctor, fields := vs }).1])
        context base next limit finalSlots finalLists ∧
      ArrKindsPreserved H (H.alloc .rc { ctor, fields := vs }).2
        addresses (placeAddr addresses H.size address) mem finalMem ∧
      Sem.Star (Lir.semStep P)
        { mem, ctx := context, stack := { fn := wrapper, label := 2, pos := 0, env } :: caller :: callers } 1
        { mem := finalMem, ctx := context,
          stack := { caller with env := caller.env.insert dst address, dsts := [] } :: callers }) ∨
    Sem.Reaches (Lir.semStep P)
      { mem, ctx := context, stack := { fn := wrapper, label := 2, pos := 0, env } :: caller :: callers }
      1 (.resource .heap) := by
  obtain ⟨hpos, _, hsmall, htag, hnsc, hnobj, hfk, _, _, hLcls, hclassOf, hfcls⟩ := validReuseCtor_full hvc
  let L := CellLayout.ofFields ctor.arity ctor.tag
  let body : Body := { ctor, fields := vs }
  have hLok : L.ok = true := (Gen.ofFields_layout hpos hsmall htag).1
  obtain ⟨hcls2, hclsMax, hcb16, hcbMax, hwordsLe⟩ := Gen.layout_class hLok hLcls
  have hcls1 : 1 ≤ cls := by omega
  have h8le : 8 * (ctor.arity + 1) ≤ classBytes cls := by
    have h1 : 8 * (1 + ctor.arity) ≤ classBytes cls := by
      simpa [L, CellLayout.ofFields, CellLayout.words] using hwordsLe
    omega
  have hbalFields : Balance H external vs := unified_balance_idle.mp ready.idle.balance
  have hfieldsLive : ∀ child, .loc child ∈ body.fields → ∃ cr cb, H.cell? child = some (.live cr .dyn cb) := by
    intro child hmem
    have hposR : 0 < refsIn child vs := Own.Rc.refsIn_pos hmem
    have hbk := hbalFields child
    have hdy : 0 < dynCount H child := by omega
    exact Gen.live_of_dynCount hdy
  have hfieldsBnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v := by
    intro v hv
    cases v with
    | lit _ | ctor0 _ | erased => trivial
    | loc ch =>
      obtain ⟨_, _, hch⟩ := hfieldsLive ch hv
      exact Own.Proof.cell?_some hch
  have hbalAlloc : Balance (H.alloc .rc body).2
      (fun k => external k + refsIn k [(H.alloc .rc body).1]) [] := by
    have ha := Own.Rc.balance_alloc (b := body) hbalFields
    intro k; have := ha k; simp only [refsIn, Nat.add_zero] at this ⊢; omega
  have hliveBack : ∀ l r m b, l < H.size → (H.alloc .rc body).2.cell? l = some (.live r m b) →
      ∃ r0 m0 b0, H.cell? l = some (.live r0 m0 b0) := fun l r m b hl hc' =>
    let ⟨r0, h0⟩ := (LiveBack.of_alloc H .rc body).2 l r m b hl hc'
    ⟨r0, m, b, h0⟩
  have hblk2 : (mkReuseWrapper allocProc L cls).blocks[2]? =
      some {
        body := (Lir.Stmt.call [ctor.arity + 1] allocProc [] ::
          (List.range ctor.arity).map fun j =>
            Lir.Stmt.store .w64 { base := some (.v (ctor.arity + 1)), disp := Int.ofNat (8 * (j + 1)) }
              (.v (j + 1))).toArray
        term := .ret [.v (ctor.arity + 1)]
        cold := true } := rfl
  have henter : Lir.enter P allocProc [] = some { fn := allocProc, label := 0, pos := 0, env := {} } := by
    have halloc' : P.funcs[allocProc]? = some (Gen.alloc L) := halloc
    simp [Lir.enter, halloc', Gen.alloc_eq hLok hLcls, Gen.allocFunc, Lir.bindParams]
  have hcall := Lir.step_call (p := P) (mem := mem) (ctx := context) (rest := caller :: callers)
    (fr := { fn := wrapper, label := 2, pos := 0, env })
    hfn hblk2 (by simp only [List.size_toArray, List.length_cons]; omega) rfl (vs := []) rfl henter
  let cont : Lir.Frame := { fn := wrapper, label := 2, pos := 1, env, dsts := [ctor.arity + 1] }
  have finish : ∀ {address : Lir.Word} {reserved : X86.Memory},
      Lir.eval (Gen.allocProgram L) 0 [] mem context = .ok ([address], reserved) →
      (∀ i < ctor.arity, ∀ byte < 8,
        reserved.writable (fieldAddress address i + UInt64.ofNat byte) = true) →
      Sem.Star (Lir.semStep P)
        { mem, ctx := context, stack := { fn := wrapper, label := 2, pos := 0, env } :: caller :: callers } 1
        { mem := publishFields reserved address words (List.range ctor.arity), ctx := context,
          stack := { caller with env := caller.env.insert dst address, dsts := [] } :: callers } := by
    intro address reserved hexec hwr
    have hprocTrace := allocator_caller hpos hsmall htag hexec halloc cont (caller :: callers) rfl
    have hex := publish_shifted_exec (List.range ctor.arity) (ctor.arity + 1)
      (env.insert (ctor.arity + 1) address) address words context (by simp) (by
        intro i hi
        have hlt := List.mem_range.mp hi
        rw [Lir.env_insert_ne _ _ (by omega)]
        exact hregs i hlt) reserved (fun i hi byte hb => hwr i (List.mem_range.mp hi) byte hb)
    have hstores := Lir.star_stmts (p := P) (ctx := context) (rest := caller :: callers) (dsts := [])
      hfn hblk2 (pre := [.call [ctor.arity + 1] allocProc []]) (post := []) (by simp) (by
        intro s hs; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs; rfl) hex
    have hret := Lir.step_ret_caller (p := P) (vals := [address]) (ρ := caller.env.insert dst address)
      (mem := publishFields reserved address words (List.range ctor.arity)) (ctx := context)
      (fr := { fn := wrapper, label := 2, pos := 1 + ctor.arity, env := env.insert (ctor.arity + 1) address })
      (caller := caller) (rest' := callers) hfn hblk2 (by simp; omega) rfl
      (by simp [Lir.evalArgs, Lir.Arg.eval]) (by simp [hdst, Lir.bindParams])
    have hstores' : Sem.Star (Lir.semStep P)
        { mem := reserved, ctx := context,
          stack := { fn := wrapper, label := 2, pos := 1, env := env.insert (ctor.arity + 1) address } :: caller :: callers } 0
        { mem := publishFields reserved address words (List.range ctor.arity), ctx := context,
          stack := { fn := wrapper, label := 2, pos := 1 + ctor.arity, env := env.insert (ctor.arity + 1) address } :: caller :: callers } := by
      simpa using hstores
    have hjoin := (Sem.Star.single (Lir.semStep_next.mpr hcall)).trans
      (hprocTrace.trans (hstores'.trans (Sem.Star.single (Lir.semStep_next.mpr hret))))
    simpa [cont] using hjoin
  have hcb := ready.idle.context_before
  have hcl := ready.idle.context_lower
  have hcf := ready.idle.context_fit
  have hbounds := ready.idle.bounds
  have hheadEq : Gen.headAddress context cls = freeHeadAddress context (UInt64.ofNat cls) :=
    Gen.headAddress_eq context cls
  have hheadNat : (Gen.headAddress context cls).toNat = context.toNat + 8 * cls := by
    rw [hheadEq]; exact Gen.freeHead_toNat hcf hclsMax
  have hwh := ready.idle.free_heads cls hcls1 hclsMax
  cases hlist : lists cls with
  | cons a tail =>
    obtain ⟨s, hsMem, haEq, hclsEq, _⟩ :=
      ready.idle.free_placed cls a (by rw [hlist]; exact List.mem_cons_self)
    subst haEq
    have hclsS : s.cls = cls := hclsEq
    have hsv := ready.idle.slot_valid s hsMem
    rw [hclsS] at hsv
    have hfc := ready.idle.free_chains cls
    rw [hlist] at hfc hwh
    obtain ⟨hlinkWord, _⟩ := hfc
    have hnz : s.address ≠ 0 := hsv.2.2.2.1
    have hheadLoad : Lir.loadWord mem .w64 .zero (Gen.headAddress context cls) = some s.address := by
      rw [hheadEq]; simp [Lir.loadWord, hwh.read64]
    have hlinkLoad : Lir.loadWord mem .w64 .zero s.address = some (tail.headD 0) := by
      simp [Lir.loadWord, hlinkWord.read64]
    have hwHead : ∀ j < 8, mem.writable (Gen.headAddress context cls + UInt64.ofNat j) = true := by
      intro j hj; rw [hheadEq]; exact ready.idle.head_writable cls hcls1 hclsMax j hj
    have hsAcc : ∀ j < classBytes cls,
        mem.readable (s.address + UInt64.ofNat j) = true ∧
        mem.writable (s.address + UInt64.ofNat j) = true := by
      intro j hj
      have hjNat : (s.address + UInt64.ofNat j).toNat = s.address.toNat + j := addr_toNat (by omega)
      exact ready.arena_access (s.address + UInt64.ofNat j) (by rw [hjNat]; omega) (by rw [hjNat]; omega)
    have hwHdr : ∀ j < 8, mem.writable (s.address + UInt64.ofNat j) = true :=
      fun j hj => (hsAcc j (by omega)).2
    have hevalFree := Gen.alloc_free mem context s.address (tail.headD 0) L cls 0 hLok hLcls
      hnz hheadLoad hlinkLoad hwHead hwHdr
    let resMem := Gen.reserveFree mem context s.address (tail.headD 0) L cls
    let mem' := publishFields resMem s.address words (List.range ctor.arity)
    have hwPay : ∀ i < ctor.arity, ∀ j < 8,
        resMem.writable (fieldAddress s.address i + UInt64.ofNat j) = true := by
      intro i hi j hj
      rw [fieldAddress_byte]
      simpa [resMem, Gen.reserveFree, X86.Memory.write] using (hsAcc (8 * (i + 1) + j) (by omega)).2
    have hfr1 : MemFrame mem (mem.write .w64 (Gen.headAddress context cls) (tail.headD 0))
        (fun y => AllocBytes context lists y ∨ CellBytes s.address cls y) := by
      refine (MemFrame.write mem .w64 (Gen.headAddress context cls) (tail.headD 0)
        (by simp only [X86.Width.bytes]; rw [hheadNat]; omega)).mono ?_
      intro y hy; left; unfold Span at hy; rw [hheadNat] at hy; simp [X86.Width.bytes] at hy
      unfold AllocBytes; left; exact ⟨by omega, by omega⟩
    have hfr2 : MemFrame (mem.write .w64 (Gen.headAddress context cls) (tail.headD 0)) resMem
        (fun y => AllocBytes context lists y ∨ CellBytes s.address cls y) := by
      refine (MemFrame.write _ .w64 s.address _ (by simp only [X86.Width.bytes]; omega)).mono ?_
      intro y hy; right; unfold Span at hy; simp [X86.Width.bytes] at hy
      unfold CellBytes; exact ⟨by omega, by omega⟩
    have hfr3 : MemFrame resMem mem'
        (fun y => AllocBytes context lists y ∨ CellBytes s.address cls y) :=
      (reuse_publishFields_memFrame (by omega) h8le).mono (fun _ hy => Or.inr hy)
    have hfrAll := hfr1.trans (hfr2.trans hfr3)
    have halPop : ArrayAllocator (mem.write .w64 (Gen.headAddress context cls) (tail.headD 0))
        context base bump limit (Gen.popFree lists cls) := by
      rw [hheadEq]; exact reuse_pop_free_head_ge1 ready.toArrayAllocator hcls1 hclsMax hlist
    have hfrCell : MemFrame (mem.write .w64 (Gen.headAddress context cls) (tail.headD 0)) mem'
        (CellBytes s.address cls) :=
      ((MemFrame.write _ .w64 s.address _ (by simp only [X86.Width.bytes]; omega)).mono (fun y hy => by
        unfold Span at hy; simp [X86.Width.bytes] at hy; exact ⟨by omega, by omega⟩)).trans
        (reuse_publishFields_memFrame (by omega) h8le)
    have hAllocFree : Allocated base bump (Gen.popFree lists cls) s.address (classBytes cls) := by
      refine ⟨hsv.2.2.2.2.1, hsv.2.2.2.2.2, fun c a ha => ?_⟩
      have hOld : a ∈ lists c := by
        by_cases hce : c = cls
        · subst hce; rw [hlist]; exact List.mem_cons_of_mem _ (by simpa [Gen.popFree, hlist] using ha)
        · simpa [Gen.popFree, hce] using ha
      have hne : c ≠ cls ∨ a ≠ s.address := by
        by_cases hce : c = cls
        · subst hce
          have hnd := ready.toArrayAllocator.free_distinct c
          rw [hlist, List.nodup_cons] at hnd
          have haTail : a ∈ tail := by simpa [Gen.popFree, hlist] using ha
          exact Or.inr (fun heq => hnd.1 (heq ▸ haTail))
        · exact Or.inl hce
      rcases ready.toArrayAllocator.free_disjoint c cls a s.address hOld (by rw [hlist]; exact List.mem_cons_self) with
        ⟨rfl, rfl⟩ | h1 | h2
      · exfalso; rcases hne with hne1 | hne2
        · exact hne1 rfl
        · exact hne2 rfl
      · exact Or.inl h1
      · exact Or.inr h2
    have hal' := reuse_arrayAllocator_frame_cell halPop hfrCell hAllocFree
    have hdrWord : WordAt resMem s.address (dynamicHeader ctor.arity cls ctor.tag 1) :=
      wordAt_write64 (fun j hj => by simpa [X86.Memory.write] using (hsAcc j (by omega)).1)
    obtain ⟨hhdr, hcnt⟩ := unique_header_reads hsmall htag (by rw [← hfcls]; exact hdrWord)
    have hresCell : ReservedCell resMem s.address body := {
      fields_positive := by rw [harity]; exact hpos
      fields_small := by rw [harity]; exact hsmall
      tag := htag
      nobj := by rw [harity]; exact hnobj
      nscalar := hnsc
      shared := by rw [harity]; exact hfk
      nonzero := hnz
      aligned := hsv.2.2.1
      fit := by rw [harity]; show s.address.toNat + classBytes (Gen.fieldsClass ctor.arity) < 2 ^ 63; rw [← hfcls]; omega
      readable := fun j hj => by
        rw [harity] at hj
        have hj' : j < classBytes cls := by simpa [hfcls] using hj
        simpa [resMem, Gen.reserveFree, X86.Memory.write] using (hsAcc j hj').1
      writable := fun j hj => by
        rw [harity] at hj
        have hj' : j < classBytes cls := by simpa [hfcls] using hj
        simpa [resMem, Gen.reserveFree, X86.Memory.write] using (hsAcc j hj').2
      header := by rw [harity]; exact hhdr
      count := hcnt
    }
    have hliveCtor : Gen.LiveCell (placeAddr addresses H.size s.address) mem' s.address 1 body := by
      have hp := hresCell.publish (placeAddr addresses H.size s.address) words (fun j v hj => by
        have hbv := hfieldsBnd v (List.mem_of_getElem? hj)
        have hval := hvals j v hj
        cases v with
        | lit l => cases l <;> exact hval
        | ctor0 _ | erased => exact hval
        | loc l => simpa [valueWord, placeAddr, Nat.ne_of_lt hbv] using hval)
      simpa only [mem', body, harity] using hp
    have hstep : AllocStep bump lists cls s.address bump (Gen.popFree lists cls) :=
      Or.inl ⟨by simp [Gen.popFree, hlist], fun c hc => by simp [Gen.popFree, hc], rfl⟩
    obtain ⟨slots', hready'⟩ := ready.install_fresh_cell hHok hstep hcls1 hclsMax hal'
      (.ctor hneArr hclassOf.symm hliveCtor) hfrAll hfieldsLive hbalAlloc
    have hak := ready.allocStep_arrKindsPreserved hstep hfrAll hliveBack
    exact .inl ⟨s.address, bump, mem', slots', Gen.popFree lists cls, hready', hak, finish hevalFree hwPay⟩
  | nil =>
    have hheadLoad : Lir.loadWord mem .w64 .zero (Gen.headAddress context cls) = some 0 := by
      rw [hheadEq]; rw [hlist] at hwh; simp [Lir.loadWord, hwh.read64]
    have hbumpLoad : Lir.loadWord mem .w64 .zero (bumpAddress context) = some bump := by
      simp [Lir.loadWord, ready.bump_word.read64]
    have hlimLoad : Lir.loadWord mem .w64 .zero (limitAddress context) = some limit := by
      simp [Lir.loadWord, ready.limit_word.read64]
    have hnextNat : (bump + UInt64.ofNat (classBytes cls)).toNat = bump.toNat + classBytes cls :=
      addr_toNat (by omega)
    have hcarry : ¬ bump + UInt64.ofNat (classBytes cls) < bump := by
      rw [UInt64.lt_iff_toNat_lt, hnextNat]; omega
    by_cases hspace : bump.toNat + classBytes cls ≤ limit.toNat
    · have hfitCond : Lir.Cond.holds .ule .w64 (bump + UInt64.ofNat (classBytes cls)) limit = true := by
        simp only [Lir.Cond.holds, truncate_w64, decide_eq_true_eq, UInt64.le_iff_toNat_le, hnextNat]
        exact hspace
      have hbAcc : ∀ j < classBytes cls,
          mem.readable (bump + UInt64.ofNat j) = true ∧ mem.writable (bump + UInt64.ofNat j) = true := by
        intro j hj
        have hjNat : (bump + UInt64.ofNat j).toNat = bump.toNat + j := addr_toNat (by omega)
        exact ready.arena_access (bump + UInt64.ofNat j) (by rw [hjNat]; omega) (by rw [hjNat]; omega)
      have hevalBump := Gen.alloc_bump mem context bump limit L cls 0 hLok hLcls
        hheadLoad hbumpLoad hlimLoad hcarry hfitCond ready.bump_writable
        (fun j hj => (hbAcc j (by omega)).2)
      let next := bump + UInt64.ofNat (classBytes cls)
      let resMem := Gen.reserveBump mem context bump next L cls
      let mem' := publishFields resMem bump words (List.range ctor.arity)
      have hwPay : ∀ i < ctor.arity, ∀ j < 8,
          resMem.writable (fieldAddress bump i + UInt64.ofNat j) = true := by
        intro i hi j hj
        rw [fieldAddress_byte]
        simpa [resMem, Gen.reserveBump, X86.Memory.write] using (hbAcc (8 * (i + 1) + j) (by omega)).2
      have ha0 := ready.toArrayAllocator
      have hbmNat : (bumpAddress context).toNat = context.toNat - 40 := by
        simpa [bumpAddress] using ha0.bump_toNat
      have hfr1 : MemFrame mem (mem.write .w64 (bumpAddress context) next)
          (fun y => AllocBytes context lists y ∨ CellBytes bump cls y) := by
        refine (MemFrame.write mem .w64 (bumpAddress context) next
          (by simp only [X86.Width.bytes]; rw [hbmNat]; omega)).mono ?_
        intro y hy; left; unfold Span at hy; rw [hbmNat] at hy; simp [X86.Width.bytes] at hy
        unfold AllocBytes; left; exact ⟨by omega, by omega⟩
      have hfr2 : MemFrame (mem.write .w64 (bumpAddress context) next) resMem
          (fun y => AllocBytes context lists y ∨ CellBytes bump cls y) := by
        refine (MemFrame.write _ .w64 bump _ (by simp only [X86.Width.bytes]; omega)).mono ?_
        intro y hy; right; unfold Span at hy; simp [X86.Width.bytes] at hy
        unfold CellBytes; exact ⟨by omega, by omega⟩
      have hfr3 : MemFrame resMem mem'
          (fun y => AllocBytes context lists y ∨ CellBytes bump cls y) :=
        (reuse_publishFields_memFrame (by omega) h8le).mono (fun _ hy => Or.inr hy)
      have hfrAll := hfr1.trans (hfr2.trans hfr3)
      have halBump : ArrayAllocator (mem.write .w64 (bumpAddress context) next)
          context base next limit lists :=
        (ha0.advance_bump hspace).2.1
      have hfrCell : MemFrame (mem.write .w64 (bumpAddress context) next) mem' (CellBytes bump cls) :=
        ((MemFrame.write _ .w64 bump _ (by simp only [X86.Width.bytes]; omega)).mono (fun y hy => by
          unfold Span at hy; simp [X86.Width.bytes] at hy; exact ⟨by omega, by omega⟩)).trans
          (reuse_publishFields_memFrame (by omega) h8le)
      have hAllocBump : Allocated base next lists bump (classBytes cls) :=
        ⟨hbounds.1, by rw [hnextNat]; omega, fun c a ha => Or.inl (ready.toArrayAllocator.free_in_arena c a ha).2.1⟩
      have hal' := reuse_arrayAllocator_frame_cell halBump hfrCell hAllocBump
      have hdrWord : WordAt resMem bump (dynamicHeader ctor.arity cls ctor.tag 1) :=
        wordAt_write64 (fun j hj => by simpa [X86.Memory.write] using (hbAcc j (by omega)).1)
      obtain ⟨hhdr, hcnt⟩ := unique_header_reads hsmall htag (by rw [← hfcls]; exact hdrWord)
      have hbnz : bump ≠ 0 := fun hz => by
        rw [hz] at hbounds; simp only [UInt64.toNat_zero] at hbounds; unfold maxClass at hcb; omega
      have hresCell : ReservedCell resMem bump body := {
        fields_positive := by rw [harity]; exact hpos
        fields_small := by rw [harity]; exact hsmall
        tag := htag
        nobj := by rw [harity]; exact hnobj
        nscalar := hnsc
        shared := by rw [harity]; exact hfk
        nonzero := hbnz
        aligned := ready.bump_aligned
        fit := by rw [harity]; show bump.toNat + classBytes (Gen.fieldsClass ctor.arity) < 2 ^ 63; rw [← hfcls]; omega
        readable := fun j hj => by
          rw [harity] at hj
          have hj' : j < classBytes cls := by simpa [hfcls] using hj
          simpa [resMem, Gen.reserveBump, X86.Memory.write] using (hbAcc j hj').1
        writable := fun j hj => by
          rw [harity] at hj
          have hj' : j < classBytes cls := by simpa [hfcls] using hj
          simpa [resMem, Gen.reserveBump, X86.Memory.write] using (hbAcc j hj').2
        header := by rw [harity]; exact hhdr
        count := hcnt
      }
      have hliveCtor : Gen.LiveCell (placeAddr addresses H.size bump) mem' bump 1 body := by
        have hp := hresCell.publish (placeAddr addresses H.size bump) words (fun j v hj => by
          have hbv := hfieldsBnd v (List.mem_of_getElem? hj)
          have hval := hvals j v hj
          cases v with
          | lit l => cases l <;> exact hval
          | ctor0 _ | erased => exact hval
          | loc l => simpa [valueWord, placeAddr, Nat.ne_of_lt hbv] using hval)
        simpa only [mem', body, harity] using hp
      have hstep : AllocStep bump lists cls bump next lists := Or.inr ⟨hlist, rfl, rfl, rfl⟩
      obtain ⟨slots', hready'⟩ := ready.install_fresh_cell hHok hstep hcls1 hclsMax hal'
        (.ctor hneArr hclassOf.symm hliveCtor) hfrAll hfieldsLive hbalAlloc
      have hak := ready.allocStep_arrKindsPreserved hstep hfrAll hliveBack
      exact .inl ⟨bump, next, mem', slots', lists, hready', hak, finish hevalBump hwPay⟩
    · have hfitFalse : Lir.Cond.holds .ule .w64 (bump + UInt64.ofNat (classBytes cls)) limit = false := by
        simp only [Lir.Cond.holds, truncate_w64, decide_eq_false_iff_not, UInt64.le_iff_toNat_le, hnextNat]
        omega
      have hfail := Gen.alloc_short mem context bump limit L cls 0 hLok hLcls
        hheadLoad hbumpLoad hlimLoad hcarry hfitFalse
      have reaches := (Lir.runs_eval (Gen.alloc_free_initial mem context _ _ hLok hLcls)) 0
      dsimp only at reaches
      rw [hfail] at reaches
      let frame : Lir.Frame := { fn := 0, label := 0, pos := 0, env := {} }
      have localRun : Sem.Reaches (Lir.semStep (localProgram (Gen.alloc L)))
          (localState mem context frame) 0 (.resource .heap) := by
        simpa only [localProgram, Gen.allocProgram, localState, allocState, frame] using reaches
      have htrans := local_resource_transport (Gen.alloc L)
        (allocator_call_free ctor.arity ctor.tag) P allocProc halloc mem context frame rfl
        (cont :: caller :: callers) localRun
      have hjoin := Sem.Reaches.star (Sem.Star.single (Lir.semStep_next.mpr hcall)) htrans
      exact .inr (by simpa [cont, frame, ambientState] using hjoin)

/-- Execute `mkReuseUWrapper` (`uniq = true`) or `mkReuseWrapper` (`uniq = false`) starting at
block 0 on a unique live shell `l` of matching size class `cls`, returning `a` in place. -/
theorem arr_reuse_wrapper_inplace_exec {nc : Bool} {P : Lir.Program} {wrapper allocProc dst : Nat}
    {uniq : Bool} {ctor : Fir.CtorInfo} {cls : Nat}
    (hfn : P.funcs[wrapper]? = some (if uniq
      then mkReuseUWrapper (CellLayout.ofFields ctor.arity ctor.tag) cls
      else mkReuseWrapper allocProc (CellLayout.ofFields ctor.arity ctor.tag) cls))
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {l : Nat} {a : Lir.Word} {b : Body}
    {vs rest : List RVal} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem
      (fun k => external k + refsIn k (.loc l :: (vs ++ rest)))
      context base bump limit slots lists)
    (hc : H.cell? l = some (.live 1 .dyn b)) (ha : addresses l = some a)
    (hneArrB : b.ctor.key ≠ .arr) (hneArrC : ctor.key ≠ .arr)
    (hbfZero : ∀ k, refsIn k b.fields = 0)
    (hvc : Own.Plain.Ctx.validReuseCtor ctor = some cls)
    (hclsB : Gen.classOf b.ctor = cls)
    (harity : vs.length = ctor.arity)
    {env : Lir.Env} {words : Nat → Lir.Word}
    (hptr : env[0]? = some a)
    (hregs : ∀ j < ctor.arity, env[j + 1]? = some (words j))
    (hvals : ∀ j u, vs[j]? = some u → valueWord addresses u = some (words j))
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdst : caller.dsts = [dst]) :
    ∃ H' slots',
      reuseCell H l { ctor, fields := vs } = some (.loc H.size, H') ∧
      UnifiedAllocatorReady H' (placeAddr addresses H.size a)
        (Gen.writeCell mem addresses a { ctor, fields := vs } cls)
        (fun k => external k + refsIn k (.loc H.size :: rest))
        context base bump limit slots' lists ∧
      ArrKindsPreserved H H' addresses (placeAddr addresses H.size a)
        mem (Gen.writeCell mem addresses a { ctor, fields := vs } cls) ∧
      Sem.Star (Lir.semStep P)
        { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers } 0
        { mem := Gen.writeCell mem addresses a { ctor, fields := vs } cls, ctx := context,
          stack := { caller with env := caller.env.insert dst a, dsts := [] } :: callers } := by
  cases uniq with
  | true =>
    simp only [↓reduceIte] at hfn
    exact arr_reuse_inplace_block_exec hfn rfl rfl ready hc ha hneArrB hneArrC hbfZero hvc hclsB
      harity hptr hregs hvals caller callers hdst
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hfn
    obtain ⟨-, sa, _, _, hsaddr, _, cell0⟩ := ready.idle.live_ctor hc hneArrB
    have hsaa : sa.address = a := Option.some.inj (hsaddr.symm.trans ha)
    have cell : Gen.LiveCell addresses mem a 1 b := hsaa ▸ cell0
    have hblk0 : (mkReuseWrapper allocProc (CellLayout.ofFields ctor.arity ctor.tag) cls).blocks[0]? =
        some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨2, []⟩ ⟨1, []⟩ } := rfl
    have hblk1 : (mkReuseWrapper allocProc (CellLayout.ofFields ctor.arity ctor.tag) cls).blocks[1]? =
        some {
          body := (Lir.Stmt.store .w64 { base := some (.v 0), disp := 0 }
              (.imm (dynamicHeader (CellLayout.ofFields ctor.arity ctor.tag).nobj cls
                (CellLayout.ofFields ctor.arity ctor.tag).tag 1)) ::
            (List.range (CellLayout.ofFields ctor.arity ctor.tag).nobj).map fun j =>
              Lir.Stmt.store .w64 { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) } (.v (j + 1))).toArray
          term := .ret [.v 0] } := rfl
    have hbr := Lir.br_at (p := P) (mem := mem) (ctx := context) (rest := caller :: callers)
      (pos := 0) (ρ := env) (ρ' := env) (va := a) (vb := 1) (e := ⟨1, []⟩) (vals := [])
      hfn hblk0 rfl rfl (by simp only [Lir.Arg.eval, hptr]) rfl
      (by rw [cell.pointer_branch]; rfl) rfl hblk1 (by simp [Lir.bindParams])
    obtain ⟨H', slots', hrc, hready', hak, hstar⟩ :=
      arr_reuse_inplace_block_exec hfn rfl hblk1 ready hc ha hneArrB hneArrC hbfZero hvc hclsB
        harity hptr hregs hvals caller callers hdst
    exact ⟨H', slots', hrc, hready', hak,
      by simpa [Lir.atState] using (Sem.Star.single (Lir.semStep_next.mpr hbr)).trans hstar⟩

/-- Execute `mkReuseWrapper` starting at block 0 on `.erased` (`v0 = 1`), falling back to fresh
allocation over `UnifiedAllocatorReady`. -/
theorem arr_reuse_wrapper_fallback_exec {nc : Bool} {P : Lir.Program} {wrapper allocProc dst : Nat}
    {ctor : Fir.CtorInfo} {cls : Nat}
    (hfn : P.funcs[wrapper]? = some (mkReuseWrapper allocProc (CellLayout.ofFields ctor.arity ctor.tag) cls))
    (halloc : P.funcs[allocProc]? = some (Gen.alloc (CellLayout.ofFields ctor.arity ctor.tag)))
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {vs : List RVal} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (hHok : HeapOk H)
    (ready : UnifiedAllocatorReady H addresses mem
      (fun k => external k + refsIn k vs) context base bump limit slots lists)
    (hneArr : ctor.key ≠ .arr)
    (hvc : Own.Plain.Ctx.validReuseCtor ctor = some cls)
    (harity : vs.length = ctor.arity)
    {env : Lir.Env} {words : Nat → Lir.Word}
    (herased : env[0]? = some 1)
    (hregs : ∀ j < ctor.arity, env[j + 1]? = some (words j))
    (hvals : ∀ j u, vs[j]? = some u → valueWord addresses u = some (words j))
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdst : caller.dsts = [dst]) :
    (∃ address next finalMem finalSlots finalLists,
      UnifiedAllocatorReady (H.alloc .rc { ctor, fields := vs }).2
        (placeAddr addresses H.size address) finalMem
        (fun k => external k + refsIn k [(H.alloc .rc { ctor, fields := vs }).1])
        context base next limit finalSlots finalLists ∧
      ArrKindsPreserved H (H.alloc .rc { ctor, fields := vs }).2
        addresses (placeAddr addresses H.size address) mem finalMem ∧
      Sem.Star (Lir.semStep P)
        { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers } 1
        { mem := finalMem, ctx := context,
          stack := { caller with env := caller.env.insert dst address, dsts := [] } :: callers }) ∨
    Sem.Reaches (Lir.semStep P)
      { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers }
      1 (.resource .heap) := by
  have hblk0 : (mkReuseWrapper allocProc (CellLayout.ofFields ctor.arity ctor.tag) cls).blocks[0]? =
      some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨2, []⟩ ⟨1, []⟩ } := rfl
  have hblk2 : (mkReuseWrapper allocProc (CellLayout.ofFields ctor.arity ctor.tag) cls).blocks[2]? =
      some {
        body := (Lir.Stmt.call [ctor.arity + 1] allocProc [] ::
          (List.range ctor.arity).map fun j =>
            Lir.Stmt.store .w64 { base := some (.v (ctor.arity + 1)), disp := Int.ofNat (8 * (j + 1)) }
              (.v (j + 1))).toArray
        term := .ret [.v (ctor.arity + 1)]
        cold := true } := rfl
  have hbr := Lir.br_at (p := P) (mem := mem) (ctx := context) (rest := caller :: callers)
    (pos := 0) (ρ := env) (ρ' := env) (va := 1) (vb := 1) (e := ⟨2, []⟩) (vals := [])
    hfn hblk0 rfl rfl (by simp only [Lir.Arg.eval, herased]) rfl
    (by decide) rfl hblk2 (by simp [Lir.bindParams])
  rcases arr_reuse_fallback_block_exec hfn halloc hHok ready hneArr hvc harity hregs hvals caller callers hdst with
    ⟨address, next, finalMem, finalSlots, finalLists, hready', hak, hstar⟩ | hfail
  · exact .inl ⟨address, next, finalMem, finalSlots, finalLists, hready', hak,
      by simpa [Lir.atState] using (Sem.Star.single (Lir.semStep_next.mpr hbr)).trans hstar⟩
  · exact .inr (by simpa [Lir.atState] using Sem.Reaches.star (Sem.Star.single (Lir.semStep_next.mpr hbr)) hfail)

/-! ## Section 4: `mkResetWrapper` and `mkResetUWrapper` over `UnifiedAllocatorReady` -/

private theorem arr_flatMap_two_length {α : Type} (f g : Nat → α) (n : Nat) :
    ((List.range n).flatMap fun k => [f k, g k]).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ m ihm =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ihm]
    simp; omega

private theorem arr_flatMap_two_getElem {α : Type} (f g : Nat → α) (n j : Nat) (hj : j < n) :
    ((List.range n).flatMap fun k => [f k, g k])[2 * j]? = some (f j) ∧
    ((List.range n).flatMap fun k => [f k, g k])[2 * j + 1]? = some (g j) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen := arr_flatMap_two_length f g n
    by_cases hjn : j < n
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact ih j hjn
    · have hjeq : j = n := by omega
      subst hjeq
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      simp [hlen]

private theorem arr_mkResetWrapper_block0 (isU incProc decProc n tag cls : Nat) :
    (mkResetWrapper isU incProc decProc (CellLayout.ofFields n tag) cls).blocks[0]? =
      some { body := #[.call [2] isU [.v 0]],
             term := .br .eq .w64 (.v 2) (.imm 1) ⟨1, []⟩ ⟨3 + 2 * n, []⟩ } := by
  simp [mkResetWrapper, CellLayout.ofFields]

private theorem arr_mkResetWrapper_block1 (isU incProc decProc n tag cls : Nat) :
    (mkResetWrapper isU incProc decProc (CellLayout.ofFields n tag) cls).blocks[1]? =
      some { body := ((List.range n).map (fun j =>
                 Lir.Stmt.assign (3 + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })) ++
               Lir.Stmt.store .w64 { base := some (.v 0), disp := 0 } (.imm (dynamicHeader n cls tag 1)) ::
               (List.range n).map (fun j =>
                 Lir.Stmt.store .w64 { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) } (.imm 1))).toArray,
             term := .jump ⟨2, []⟩ } := by
  simp [mkResetWrapper, CellLayout.ofFields]

private theorem arr_mkResetWrapper_dec_blocks (isU incProc decProc n tag cls j : Nat) (hj : j < n) :
    (mkResetWrapper isU incProc decProc (CellLayout.ofFields n tag) cls).blocks[2 + 2 * j]? =
      some { term := .br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ (j + 1))))
               ⟨2 + 2 * j + 2, []⟩ ⟨2 + 2 * j + 1, []⟩ } ∧
    (mkResetWrapper isU incProc decProc (CellLayout.ofFields n tag) cls).blocks[2 + 2 * j + 1]? =
      some { body := #[.call [] decProc [.v (3 + j)]],
             term := .jump ⟨2 + 2 * j + 2, []⟩ } := by
  unfold mkResetWrapper
  simp only [CellLayout.ofFields, List.getElem?_toArray, List.cons_append, List.nil_append,
    List.append_assoc]
  let f : Nat → Lir.Block := fun k =>
    { term := .br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ (k + 1)))) ⟨2 + 2 * k + 2, []⟩ ⟨2 + 2 * k + 1, []⟩ }
  let g : Nat → Lir.Block := fun k =>
    { body := #[.call [] decProc [.v (3 + k)]], term := .jump ⟨2 + 2 * k + 2, []⟩ }
  have hft := arr_flatMap_two_getElem f g n j hj
  have hlen := arr_flatMap_two_length f g n
  dsimp only [f, g] at hft hlen
  constructor
  · rw [show 2 + 2 * j = (2 * j + 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_append_left (by rw [hlen]; omega)]
    simpa [show 2 * j + 1 + 1 = 2 + 2 * j by omega] using hft.1
  · rw [show 2 + 2 * j + 1 = (2 * j + 2) + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_append_left (by rw [hlen]; omega)]
    exact hft.2

private theorem arr_mkResetWrapper_uniqueRet (isU incProc decProc n tag cls : Nat) :
    (mkResetWrapper isU incProc decProc (CellLayout.ofFields n tag) cls).blocks[2 + 2 * n]? =
      some { term := .ret [.v 0] } := by
  unfold mkResetWrapper
  simp only [CellLayout.ofFields, List.getElem?_toArray, List.cons_append, List.nil_append,
    List.append_assoc]
  let f : Nat → Lir.Block := fun k =>
    { term := .br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ (k + 1)))) ⟨2 + 2 * k + 2, []⟩ ⟨2 + 2 * k + 1, []⟩ }
  let g : Nat → Lir.Block := fun k =>
    { body := #[.call [] decProc [.v (3 + k)]], term := .jump ⟨2 + 2 * k + 2, []⟩ }
  have hlen := arr_flatMap_two_length f g n
  dsimp only [f, g] at hlen
  rw [show 2 + 2 * n = (2 * n + 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ,
    List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.sub_self]
  rfl

private theorem arr_mkResetWrapper_shared_blocks (isU incProc decProc n tag cls j : Nat) (hj : j < n) :
    (mkResetWrapper isU incProc decProc (CellLayout.ofFields n tag) cls).blocks[3 + 2 * n + 2 * j]? =
      some { term := (.br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ (j + 1))))
               ⟨3 + 2 * n + 2 * j + 1, []⟩ ⟨3 + 2 * n + 2 * j + 2, []⟩) } ∧
    (mkResetWrapper isU incProc decProc (CellLayout.ofFields n tag) cls).blocks[3 + 2 * n + 2 * j + 1]? =
      some { body := #[
               .assign (3 + n + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) }),
               .call [] incProc [.v (3 + n + j)]],
             term := .jump ⟨3 + 2 * n + 2 * j + 2, []⟩ } := by
  unfold mkResetWrapper
  simp only [CellLayout.ofFields, List.getElem?_toArray, List.cons_append, List.nil_append,
    List.append_assoc]
  let f1 : Nat → Lir.Block := fun k =>
    { term := .br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ (k + 1)))) ⟨2 + 2 * k + 2, []⟩ ⟨2 + 2 * k + 1, []⟩ }
  let g1 : Nat → Lir.Block := fun k =>
    { body := #[.call [] decProc [.v (3 + k)]], term := .jump ⟨2 + 2 * k + 2, []⟩ }
  let f2 : Nat → Lir.Block := fun k =>
    { term := .br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ (k + 1)))) ⟨3 + 2 * n + 2 * k + 1, []⟩ ⟨3 + 2 * n + 2 * k + 2, []⟩ }
  let g2 : Nat → Lir.Block := fun k =>
    { body := #[.assign (3 + n + k) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (k + 1)) }),
                .call [] incProc [.v (3 + n + k)]],
      term := .jump ⟨3 + 2 * n + 2 * k + 2, []⟩ }
  have hlen1 := arr_flatMap_two_length f1 g1 n
  have hlen2 := arr_flatMap_two_length f2 g2 n
  have hft := arr_flatMap_two_getElem f2 g2 n j hj
  dsimp only [f1, g1, f2, g2] at hlen1 hlen2 hft
  constructor
  · rw [show 3 + 2 * n + 2 * j = (2 * n + 2 * j + 2) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_append_right (by rw [hlen1]; omega), hlen1,
      show 2 * n + 2 * j + 1 - 2 * n = 2 * j + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_left (by rw [hlen2]; omega)]
    simpa [show 2 * n + 2 * j + 2 + 1 = 3 + 2 * n + 2 * j by omega] using hft.1
  · rw [show 3 + 2 * n + 2 * j + 1 = (2 * n + 2 * j + 3) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_append_right (by rw [hlen1]; omega), hlen1,
      show 2 * n + 2 * j + 2 - 2 * n = 2 * j + 2 by omega,
      List.getElem?_cons_succ, List.getElem?_append_left (by rw [hlen2]; omega)]
    exact hft.2

private theorem arr_mkResetWrapper_sharedRet (isU incProc decProc n tag cls : Nat) :
    (mkResetWrapper isU incProc decProc (CellLayout.ofFields n tag) cls).blocks[3 + 2 * n + 2 * n]? =
      some { body := #[.call [] decProc [.v 0]], term := .ret [.imm 1] } := by
  unfold mkResetWrapper
  simp only [CellLayout.ofFields, List.getElem?_toArray, List.cons_append, List.nil_append,
    List.append_assoc]
  let f1 : Nat → Lir.Block := fun k =>
    { term := .br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ (k + 1)))) ⟨2 + 2 * k + 2, []⟩ ⟨2 + 2 * k + 1, []⟩ }
  let g1 : Nat → Lir.Block := fun k =>
    { body := #[.call [] decProc [.v (3 + k)]], term := .jump ⟨2 + 2 * k + 2, []⟩ }
  let f2 : Nat → Lir.Block := fun k =>
    { term := .br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ (k + 1)))) ⟨3 + 2 * n + 2 * k + 1, []⟩ ⟨3 + 2 * n + 2 * k + 2, []⟩ }
  let g2 : Nat → Lir.Block := fun k =>
    { body := #[.assign (3 + n + k) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (k + 1)) }),
                .call [] incProc [.v (3 + n + k)]],
      term := .jump ⟨3 + 2 * n + 2 * k + 2, []⟩ }
  have hlen1 := arr_flatMap_two_length f1 g1 n
  have hlen2 := arr_flatMap_two_length f2 g2 n
  dsimp only [f1, g1, f2, g2] at hlen1 hlen2
  rw [show 3 + 2 * n + 2 * n = (4 * n + 2) + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_cons_succ,
    List.getElem?_append_right (by rw [hlen1]; omega), hlen1,
    show 4 * n + 1 - 2 * n = 2 * n + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_append_right (by rw [hlen2]; omega), hlen2, Nat.sub_self]
  rfl

private theorem arr_mkResetUWrapper_block0 (decProc n tag cls : Nat) :
    (mkResetUWrapper decProc (CellLayout.ofFields n tag) cls).blocks[0]? =
      some { body := ((List.range n).map (fun j =>
                 Lir.Stmt.assign (2 + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })) ++
               Lir.Stmt.store .w64 { base := some (.v 0), disp := 0 } (.imm (dynamicHeader n cls tag 1)) ::
               (List.range n).map (fun j =>
                 Lir.Stmt.store .w64 { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) } (.imm 1))).toArray,
             term := .jump ⟨1, []⟩ } := by
  simp [mkResetUWrapper, CellLayout.ofFields]

private theorem arr_mkResetUWrapper_dec_blocks (decProc n tag cls j : Nat) (hj : j < n) :
    (mkResetUWrapper decProc (CellLayout.ofFields n tag) cls).blocks[1 + 2 * j]? =
      some { term := (.br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ (j + 1))))
               ⟨1 + 2 * j + 2, []⟩ ⟨1 + 2 * j + 1, []⟩) } ∧
    (mkResetUWrapper decProc (CellLayout.ofFields n tag) cls).blocks[1 + 2 * j + 1]? =
      some { body := #[.call [] decProc [.v (2 + j)]],
             term := .jump ⟨1 + 2 * j + 2, []⟩ } := by
  unfold mkResetUWrapper
  simp only [CellLayout.ofFields, List.getElem?_toArray, List.cons_append, List.nil_append]
  let f : Nat → Lir.Block := fun k =>
    { term := .br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ (k + 1)))) ⟨1 + 2 * k + 2, []⟩ ⟨1 + 2 * k + 1, []⟩ }
  let g : Nat → Lir.Block := fun k =>
    { body := #[.call [] decProc [.v (2 + k)]], term := .jump ⟨1 + 2 * k + 2, []⟩ }
  have hft := arr_flatMap_two_getElem f g n j hj
  have hlen := arr_flatMap_two_length f g n
  dsimp only [f, g] at hft hlen
  constructor
  · rw [show 1 + 2 * j = 2 * j + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by rw [hlen]; omega)]
    simpa [show 2 * j + 1 = 1 + 2 * j by omega] using hft.1
  · rw [show 1 + 2 * j + 1 = (2 * j + 1) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by rw [hlen]; omega)]
    exact hft.2

private theorem arr_mkResetUWrapper_ret (decProc n tag cls : Nat) :
    (mkResetUWrapper decProc (CellLayout.ofFields n tag) cls).blocks[1 + 2 * n]? =
      some { term := .ret [.v 0] } := by
  unfold mkResetUWrapper
  simp only [CellLayout.ofFields, List.getElem?_toArray, List.cons_append, List.nil_append]
  let f : Nat → Lir.Block := fun k =>
    { term := .br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ (k + 1)))) ⟨1 + 2 * k + 2, []⟩ ⟨1 + 2 * k + 1, []⟩ }
  let g : Nat → Lir.Block := fun k =>
    { body := #[.call [] decProc [.v (2 + k)]], term := .jump ⟨1 + 2 * k + 2, []⟩ }
  have hlen := arr_flatMap_two_length f g n
  dsimp only [f, g] at hlen
  rw [show 1 + 2 * n = 2 * n + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.sub_self]
  rfl

private theorem arr_execList_append (env : Lir.Env) (mem : X86.Memory) (ctx : Lir.Word)
    (xs ys : List Lir.Stmt) :
    Lir.execList env mem ctx (xs ++ ys) =
      (Lir.execList env mem ctx xs).bind (fun p => Lir.execList p.1 p.2 ctx ys) := by
  induction xs generalizing env mem with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, Lir.execList]
    cases hx : x.exec env mem ctx with
    | none => rfl
    | some p => exact ih p.1 p.2

private theorem arr_heap_prefix {α β : Type} {step : α → Sem.Step α β} {s s' : α} {c : Nat}
    (h : Sem.Star step s c s') (hf : ∃ c' t, Sem.Star step s' c' t ∧ step t = .fail .heap) :
    ∃ c' t, Sem.Star step s c' t ∧ step t = .fail .heap :=
  let ⟨c', t, ht, hr⟩ := hf
  ⟨c + c', t, h.trans ht, hr⟩

private theorem arr_heap_of_reaches {P : Lir.Program} {s : Lir.State} {clock : Nat}
    (h : Sem.Reaches (Lir.semStep P) s clock (.resource .heap)) :
    ∃ c t, Sem.Star (Lir.semStep P) s c t ∧ Lir.semStep P t = .fail .heap := by
  obtain ⟨cost, terminal, trace, _, final⟩ :=
    (Sem.Reaches.iff_final (by simp : (Sem.Result.resource Sem.Resource.heap :
      Sem.Result (List Lir.Word × X86.Memory)) ≠ .timeout)).mp h
  refine ⟨cost, terminal, trace, ?_⟩
  generalize outcome : Lir.semStep P terminal = result at final
  cases final
  rfl

/-- Parameterized dead-field release loop over `UnifiedAllocatorReady` calling `Gen.decArr`. -/
theorem arr_decLoop_exec {nc : Bool} {P : Lir.Program} {wrapper decProc baseLabel regBase n mask : Nat}
    {fn : Lir.Func} {bfields : List RVal}
    (hfn : P.funcs[wrapper]? = some fn)
    (hdec : P.funcs[decProc]? = some Gen.decArr)
    (hlen : bfields.length = n) (h61 : n ≤ 61) (hmask : mask < 2 ^ 61)
    (hbr : ∀ j < n, fn.blocks[baseLabel + 2 * j]? = some {
      term := .br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ (j + 1))))
        ⟨baseLabel + 2 * j + 2, []⟩ ⟨baseLabel + 2 * j + 1, []⟩ })
    (hcall : ∀ j < n, fn.blocks[baseLabel + 2 * j + 1]? = some {
      body := #[.call [] decProc [.v (regBase + j)]]
      term := .jump ⟨baseLabel + 2 * j + 2, []⟩ })
    (hretBlk : ∃ b, fn.blocks[baseLabel + 2 * n]? = some b ∧ b.params = [])
    {addresses : AddressMap} {external : Nat → Nat} {kept : List RVal}
    {context base bump limit : Lir.Word} {env : Lir.Env} {oldWords : Nat → Lir.Word}
    (hmaskEnv : env[1]? = some (UInt64.ofNat (2 * mask + 1)))
    (hregs : ∀ j < n, env[regBase + j]? = some (oldWords j))
    (hvals : ∀ j u, bfields[j]? = some u → valueWord addresses u = some (oldWords j))
    (callers : List Lir.Frame) :
    ∀ (k : Nat), k ≤ n → ∀ (H : Heap nc) (mem : X86.Memory)
      (slots : List Slot) (lists : Nat → List Lir.Word),
      let rem := ((bfields.drop (n - k)).zipIdx (n - k)).filterMap
        (fun (u, j) => if !Nat.testBit mask j then some u else none)
      UnifiedAllocatorReady H addresses mem (holdRoots external (rem ++ kept))
        context base bump limit slots lists →
      ∃ H' mem' slots' lists' cost,
        dropAll H rem = some H' ∧
        UnifiedAllocatorReady H' addresses mem' (holdRoots external kept)
          context base bump limit slots' lists' ∧
        ArrKindsPreserved H H' addresses addresses mem mem' ∧
        Sem.Star (Lir.semStep P)
          { mem, ctx := context,
            stack := { fn := wrapper, label := baseLabel + 2 * (n - k), pos := 0, env } :: callers }
          cost
          { mem := mem', ctx := context,
            stack := { fn := wrapper, label := baseLabel + 2 * n, pos := 0, env } :: callers } := by
  intro k
  induction k with
  | zero =>
    intro _ H mem slots lists rem hready
    have hrem : rem = [] := by
      dsimp only [rem]; rw [Nat.sub_zero, List.drop_eq_nil_iff.mpr (by omega)]; rfl
    rw [hrem] at hready ⊢
    refine ⟨H, mem, slots, lists, 0, by simp [dropAll], by simpa using hready,
      arrKindsPreserved_refl H addresses mem, ?_⟩
    simpa [Nat.sub_zero] using Sem.Star.refl _
  | succ k ih =>
    intro hk H mem slots lists rem hready
    let j := n - (k + 1)
    have hj : j < n := by omega
    have hj1 : n - k = j + 1 := by omega
    have hjB : j < bfields.length := by omega
    let u := bfields[j]
    have hdrop : bfields.drop j = u :: bfields.drop (j + 1) := List.drop_eq_getElem_cons hjB
    have hremEq : rem = (if !Nat.testBit mask j then [u] else []) ++
        ((bfields.drop (j + 1)).zipIdx (j + 1)).filterMap
          (fun (v, idx) => if !Nat.testBit mask idx then some v else none) := by
      dsimp only [rem]
      rw [show n - (k + 1) = j from rfl, hdrop, List.zipIdx_cons, List.filterMap_cons]
      cases Nat.testBit mask j <;> simp
    have hnextBlk : ∃ tb, fn.blocks[baseLabel + 2 * j + 2]? = some tb ∧ tb.params = [] := by
      by_cases hlt : j + 1 < n
      · have hb := hbr (j + 1) hlt
        rw [show baseLabel + 2 * (j + 1) = baseLabel + 2 * j + 2 by omega] at hb
        exact ⟨_, hb, rfl⟩
      · have heq : baseLabel + 2 * j + 2 = baseLabel + 2 * n := by omega
        simpa [heq] using hretBlk
    have htb := testBit_tagged_mask hmask (by omega : j < 61)
    cases hbit : Nat.testBit mask j with
    | true =>
      have hrem' : rem = ((bfields.drop (n - k)).zipIdx (n - k)).filterMap
          (fun (v, idx) => if !Nat.testBit mask idx then some v else none) := by
        rw [hremEq, hbit, ← hj1]; simp
      have hstep :
          Lir.step P
            { mem := mem, ctx := context,
              stack := { fn := wrapper, label := baseLabel + 2 * j, pos := 0, env } :: callers } =
          .next
            { mem := mem, ctx := context,
              stack := { fn := wrapper, label := baseLabel + 2 * (n - k), pos := 0, env } :: callers }
            false := by
        obtain ⟨tb, htbBlk, htbPar⟩ := hnextBlk
        have hholds : Lir.Cond.holds .tnz .w64 (UInt64.ofNat (2 * mask + 1)) (UInt64.ofNat (2 ^ (j + 1))) = true := by
          rw [htb, hbit]
        have hbrStep := Lir.br_at (p := P) (mem := mem) (ctx := context) (rest := callers)
          (pos := 0) (ρ := env) (ρ' := env)
          (va := UInt64.ofNat (2 * mask + 1)) (vb := UInt64.ofNat (2 ^ (j + 1)))
          (e := ⟨baseLabel + 2 * j + 2, []⟩) (vals := []) (tb := tb)
          hfn (hbr j hj) rfl rfl (by simp only [Lir.Arg.eval, hmaskEnv]) rfl
          (by rw [hholds]; rfl) rfl htbBlk (by simp [htbPar, Lir.bindParams])
        simpa [Lir.atState, show baseLabel + 2 * j + 2 = baseLabel + 2 * (n - k) by omega,
          show ¬ (baseLabel + 2 * (n - k) ≤ baseLabel + 2 * j) by omega] using hbrStep
      obtain ⟨H', mem', slots', lists', cost, hda, hready', hak, hstar⟩ :=
        ih (by omega) H mem slots lists (by rw [← hrem']; exact hready)
      exact ⟨H', mem', slots', lists', cost, by rw [hrem']; exact hda, hready', hak,
        by simpa using (Sem.Star.single (Lir.semStep_next.mpr hstep)).trans hstar⟩
    | false =>
      let remNext := ((bfields.drop (n - k)).zipIdx (n - k)).filterMap
        (fun (v, idx) => if !Nat.testBit mask idx then some v else none)
      have hrem' : rem = u :: remNext := by rw [hremEq, hbit, ← hj1]; simp [remNext]
      have hstep1 :
          Lir.step P
            { mem := mem, ctx := context,
              stack := { fn := wrapper, label := baseLabel + 2 * j, pos := 0, env } :: callers } =
          .next
            { mem := mem, ctx := context,
              stack := { fn := wrapper, label := baseLabel + 2 * j + 1, pos := 0, env } :: callers }
            false := by
        have hholds : Lir.Cond.holds .tnz .w64 (UInt64.ofNat (2 * mask + 1)) (UInt64.ofNat (2 ^ (j + 1))) = false := by
          rw [htb, hbit]
        have hbrStep := Lir.br_at (p := P) (mem := mem) (ctx := context) (rest := callers)
          (pos := 0) (ρ := env) (ρ' := env)
          (va := UInt64.ofNat (2 * mask + 1)) (vb := UInt64.ofNat (2 ^ (j + 1)))
          (e := ⟨baseLabel + 2 * j + 1, []⟩) (vals := [])
          hfn (hbr j hj) rfl rfl (by simp only [Lir.Arg.eval, hmaskEnv]) rfl
          (by rw [hholds]; rfl) rfl (hcall j hj) (by simp [Lir.bindParams])
        simpa [Lir.atState, show ¬ (baseLabel + 2 * j + 1 ≤ baseLabel + 2 * j) by omega] using hbrStep
      have henterDec : Lir.enter P decProc [oldWords j] =
          some { fn := decProc, label := 0, pos := 0, env := decArrEnv (oldWords j) } := by
        simp [Lir.enter, hdec, Gen.decArr, Lir.bindParams, decArrEnv]
      let afterCall : Lir.Frame := { fn := wrapper, label := baseLabel + 2 * j + 1, pos := 1, env, dsts := [] }
      have hstep2 := Lir.step_call (p := P) (mem := mem) (ctx := context) (rest := callers)
        (fr := { fn := wrapper, label := baseLabel + 2 * j + 1, pos := 0, env })
        hfn (hcall j hj) (by simp) rfl (vs := [oldWords j])
        (by simp [Lir.evalArgs, Lir.Arg.eval, hregs j hj]) henterDec
      have hrebase : holdRoots external (rem ++ kept) =
          fun loc => holdRoots external (remNext ++ kept) loc + refsIn loc [u] := by
        funext loc; rw [hrem']; simp only [holdRoots, List.cons_append, refsIn_append, refsIn]; omega
      have hreadySplit := hready.congr_external hrebase
      have hvu : valueWord addresses u = some (oldWords j) :=
        hvals j u (List.getElem?_eq_getElem hjB)
      obtain ⟨H₁, mem₁, slots₁, lists₁, ch₁, hda₁, hready₁, hak₁, hdecTrace⟩ :=
        arr_dec_caller_unified hdec hreadySplit hvu afterCall callers rfl
      have hstep3 : Lir.step P { mem := mem₁, ctx := context, stack := afterCall :: callers } =
          .next { mem := mem₁, ctx := context,
                  stack := { fn := wrapper, label := baseLabel + 2 * (n - k), pos := 0, env } :: callers } false := by
        obtain ⟨tb, htbBlk, htbPar⟩ := hnextBlk
        have hjp := Lir.jump_at (p := P) (mem := mem₁) (ctx := context) (rest := callers)
          (pos := 1) (ρ := env) (ρ' := env) (vals := []) (tb := tb) hfn (hcall j hj) (by simp) rfl rfl htbBlk
          (by simp [htbPar, Lir.bindParams])
        simpa [Lir.atState, afterCall, show baseLabel + 2 * j + 2 = baseLabel + 2 * (n - k) by omega,
          show ¬ (baseLabel + 2 * (n - k) ≤ baseLabel + 2 * j + 1) by omega] using hjp
      obtain ⟨H₂, mem₂, slots₂, lists₂, cost₂, hda₂, hready₂, hak₂, hrest⟩ :=
        ih (by omega) H₁ mem₁ slots₁ lists₁ hready₁
      refine ⟨H₂, mem₂, slots₂, lists₂, 1 + ch₁ + cost₂, ?_, hready₂,
        arrKindsPreserved_trans hak₁ hak₂ (LiveBack.of_dropAll H [u] hda₁)
          (LiveBack.of_dropAll H₁ remNext hda₂), ?_⟩
      · rw [hrem', dropAll_cons_eq, hda₁]; exact hda₂
      · have htot := (Sem.Star.single (Lir.semStep_next.mpr hstep1)).trans
          ((Sem.Star.single (Lir.semStep_next.mpr hstep2)).trans
            (hdecTrace.trans ((Sem.Star.single (Lir.semStep_next.mpr hstep3)).trans hrest)))
        simpa [afterCall, Nat.add_assoc] using htot

/-- `arr_sharedIncLoop_exec` with the failure strengthened to a stop with `.heap`: the loop's only
call that can stop is the increment of a live field (`arr_inc_caller_unified`). -/
theorem arr_sharedIncLoop_exec_heap {nc : Bool} {P : Lir.Program}
    {wrapper isU incProc decProc cls mask : Nat}
    {ctor : Fir.CtorInfo}
    (hfn : P.funcs[wrapper]? = some (mkResetWrapper isU incProc decProc
      (CellLayout.ofFields ctor.arity ctor.tag) cls))
    (hinc : P.funcs[incProc]? = some Rt.Rc.Procs.inc)
    (h61 : ctor.arity ≤ 61) (hmask : mask < 2 ^ 61)
    {addresses : AddressMap} {external : Nat → Nat} {l : Nat} {a : Lir.Word} {b : Body}
    (ha : addresses l = some a) (hbctor : b.ctor = ctor) (hneArr : b.ctor.key ≠ .arr)
    (hnobj : ctor.nobj = ctor.arity) (hlen : b.fields.length = ctor.arity)
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (callers : List Lir.Frame) :
    let n := ctor.arity
    let sharedBase := 3 + 2 * n
    ∀ (k : Nat), k ≤ n → ∀ (H : Heap nc) (mem : X86.Memory) (env : Lir.Env)
      (held : List RVal) (rc : Nat),
      HeapOk H →
      env[0]? = some a →
      env[1]? = some (UInt64.ofNat (2 * mask + 1)) →
      H.cell? l = some (.live rc .dyn b) →
      UnifiedAllocatorReady H addresses mem (holdRoots external held)
        context base bump limit slots lists →
      let rem := ((b.fields.drop (n - k)).zipIdx (n - k)).filterMap
        (fun (u, j) => if Nat.testBit mask j then some u else none)
      (∃ H' mem' env' cost rc',
        Own.Plain.incList H rem = some H' ∧
        H'.cell? l = some (.live rc' .dyn b) ∧
        env'[0]? = some a ∧
        UnifiedAllocatorReady H' addresses mem' (holdRoots external (rem ++ held))
          context base bump limit slots lists ∧
        ArrKindsPreserved H H' addresses addresses mem mem' ∧
        Sem.Star (Lir.semStep P)
          { mem, ctx := context,
            stack := { fn := wrapper, label := sharedBase + 2 * (n - k), pos := 0, env } :: callers }
          cost
          { mem := mem', ctx := context,
            stack := { fn := wrapper, label := sharedBase + 2 * n, pos := 0, env := env' } :: callers }) ∨
      ∃ c s', Sem.Star (Lir.semStep P)
        { mem, ctx := context,
          stack := { fn := wrapper, label := sharedBase + 2 * (n - k), pos := 0, env } ::
            callers } c s' ∧
        Lir.semStep P s' = .fail .heap := by
  intro n sharedBase k
  induction k with
  | zero =>
    intro _ H mem env held rc _ h0 _ hcl hready rem
    have hrem : rem = [] := by
      dsimp only [rem]; rw [Nat.sub_zero, List.drop_eq_nil_iff.mpr (by omega)]; rfl
    rw [hrem]
    exact .inl ⟨H, mem, env, 0, rc, rfl, hcl, h0, by simpa using hready,
      arrKindsPreserved_refl H addresses mem, by simpa [Nat.sub_zero] using Sem.Star.refl _⟩
  | succ k ih =>
    intro hk H mem env held rc hHok h0 h1 hcl hready rem
    let j := n - (k + 1)
    have hj : j < n := by omega
    have hj1 : n - k = j + 1 := by omega
    have hjB : j < b.fields.length := by omega
    let u := b.fields[j]
    have hdrop : b.fields.drop j = u :: b.fields.drop (j + 1) := List.drop_eq_getElem_cons hjB
    have hblks := arr_mkResetWrapper_shared_blocks isU incProc decProc ctor.arity ctor.tag cls j hj
    have hnextBlk : ∃ tb,
        (mkResetWrapper isU incProc decProc (CellLayout.ofFields ctor.arity ctor.tag) cls).blocks[sharedBase + 2 * j + 2]? =
          some tb ∧ tb.params = [] := by
      by_cases hlt : j + 1 < n
      · have hb := (arr_mkResetWrapper_shared_blocks isU incProc decProc ctor.arity ctor.tag cls (j + 1) hlt).1
        rw [show 3 + 2 * ctor.arity + 2 * (j + 1) = sharedBase + 2 * j + 2 by omega] at hb
        exact ⟨_, hb, rfl⟩
      · have hb := arr_mkResetWrapper_sharedRet isU incProc decProc ctor.arity ctor.tag cls
        rw [show 3 + 2 * ctor.arity + 2 * ctor.arity = sharedBase + 2 * j + 2 by omega] at hb
        exact ⟨_, hb, rfl⟩
    have htb := testBit_tagged_mask hmask (by omega : j < 61)
    have hremEq : rem = (if Nat.testBit mask j then [u] else []) ++
        ((b.fields.drop (j + 1)).zipIdx (j + 1)).filterMap
          (fun (v, idx) => if Nat.testBit mask idx then some v else none) := by
      dsimp only [rem]
      rw [show n - (k + 1) = j from rfl, hdrop, List.zipIdx_cons, List.filterMap_cons]
      cases Nat.testBit mask j <;> simp
    cases hbit : Nat.testBit mask j with
    | false =>
      have hrem' : rem = ((b.fields.drop (n - k)).zipIdx (n - k)).filterMap
          (fun (v, idx) => if Nat.testBit mask idx then some v else none) := by
        rw [hremEq, hbit, ← hj1]; simp
      have hstep :
          Lir.step P
            { mem := mem, ctx := context,
              stack := { fn := wrapper, label := sharedBase + 2 * j, pos := 0, env } :: callers } =
          .next
            { mem := mem, ctx := context,
              stack := { fn := wrapper, label := sharedBase + 2 * (n - k), pos := 0, env } :: callers }
            false := by
        obtain ⟨tb, htbBlk, htbPar⟩ := hnextBlk
        have hholds : Lir.Cond.holds .tnz .w64 (UInt64.ofNat (2 * mask + 1)) (UInt64.ofNat (2 ^ (j + 1))) = false := by
          rw [htb, hbit]
        have hbrStep := Lir.br_at (p := P) (mem := mem) (ctx := context) (rest := callers)
          (pos := 0) (ρ := env) (ρ' := env)
          (va := UInt64.ofNat (2 * mask + 1)) (vb := UInt64.ofNat (2 ^ (j + 1)))
          (e := ⟨sharedBase + 2 * j + 2, []⟩) (vals := []) (tb := tb)
          hfn hblks.1 rfl rfl (by simp only [Lir.Arg.eval, h1]) rfl
          (by rw [hholds]; rfl) rfl htbBlk (by simp [htbPar, Lir.bindParams])
        simpa [Lir.atState, sharedBase, n,
          show 3 + 2 * ctor.arity + 2 * j + 2 = 3 + 2 * ctor.arity + 2 * (ctor.arity - k) by omega,
          show ¬ (3 + 2 * ctor.arity + 2 * (ctor.arity - k) ≤ 3 + 2 * ctor.arity + 2 * j) by omega] using hbrStep
      rcases ih (by omega) H mem env held rc hHok h0 h1 hcl hready with
        ⟨H', mem', env', cost, rc', hi, hcl', h0', hready', hak, hstar⟩ | failed
      · exact .inl ⟨H', mem', env', cost, rc', by rw [hrem']; exact hi, hcl', h0',
          by rw [hrem']; exact hready', hak,
          by simpa using (Sem.Star.single (Lir.semStep_next.mpr hstep)).trans hstar⟩
      · exact .inr (arr_heap_prefix (Sem.Star.single (Lir.semStep_next.mpr hstep)) failed)
    | true =>
      let remNext := ((b.fields.drop (n - k)).zipIdx (n - k)).filterMap
        (fun (v, idx) => if Nat.testBit mask idx then some v else none)
      have hrem' : rem = u :: remNext := by rw [hremEq, hbit, ← hj1]; simp [remNext]
      have hstep1 :
          Lir.step P
            { mem := mem, ctx := context,
              stack := { fn := wrapper, label := sharedBase + 2 * j, pos := 0, env } :: callers } =
          .next
            { mem := mem, ctx := context,
              stack := { fn := wrapper, label := sharedBase + 2 * j + 1, pos := 0, env } :: callers }
            false := by
        have hholds : Lir.Cond.holds .tnz .w64 (UInt64.ofNat (2 * mask + 1)) (UInt64.ofNat (2 ^ (j + 1))) = true := by
          rw [htb, hbit]
        have hbrStep := Lir.br_at (p := P) (mem := mem) (ctx := context) (rest := callers)
          (pos := 0) (ρ := env) (ρ' := env)
          (va := UInt64.ofNat (2 * mask + 1)) (vb := UInt64.ofNat (2 ^ (j + 1)))
          (e := ⟨sharedBase + 2 * j + 1, []⟩) (vals := [])
          hfn hblks.1 rfl rfl (by simp only [Lir.Arg.eval, h1]) rfl
          (by rw [hholds]; rfl) rfl hblks.2 (by simp [Lir.bindParams])
        simpa [Lir.atState, sharedBase, n,
          show ¬ (3 + 2 * ctor.arity + 2 * j + 1 ≤ 3 + 2 * ctor.arity + 2 * j) by omega] using hbrStep
      obtain ⟨-, sa, _, _, hsaddr, _, cell0⟩ := hready.idle.live_ctor hcl hneArr
      have hsaa : sa.address = a := Option.some.inj (hsaddr.symm.trans ha)
      have cell : Gen.LiveCell addresses mem a rc b := hsaa ▸ cell0
      obtain ⟨uw, huw, hwat⟩ := cell.scanned (List.getElem?_eq_getElem hjB) (by rw [hbctor, hnobj]; exact hj)
      have hloadW : Lir.loadWord mem .w64 .zero (fieldAddress a j) = some uw := by
        have haddr : fieldAddress a j = a + UInt64.ofNat (8 + 8 * j) := by
          simp [fieldAddress, show 8 * (j + 1) = 8 + 8 * j by omega]
        rw [haddr]; simp only [Lir.loadWord, hwat.read64]
      let env1 := env.insert (3 + n + j) uw
      have hstep2 :
          Lir.step P
            { mem := mem, ctx := context,
              stack := { fn := wrapper, label := sharedBase + 2 * j + 1, pos := 0, env } :: callers } =
          .next
            { mem := mem, ctx := context,
              stack := { fn := wrapper, label := sharedBase + 2 * j + 1, pos := 1, env := env1 } :: callers }
            false := by
        apply Lir.step_stmt (fr := { fn := wrapper, label := sharedBase + 2 * j + 1, pos := 0, env })
          (s := .assign (3 + n + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) }))
          hfn hblks.2 (by simp) rfl rfl
        simp only [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Addr.eval, h0, UInt64.add_zero, bind, Option.bind]
        have hdisp : Lir.dispWord (Int.ofNat (8 * (j + 1))) = UInt64.ofNat (8 * (j + 1)) :=
          Lir.dispWord_ofNat (8 * (j + 1))
        rw [hdisp, show a + UInt64.ofNat (8 * (j + 1)) = fieldAddress a j from rfl, hloadW]
      have hperm : CanDup H u := by
        have hbal : Balance H external held := unified_balance_idle.mp hready.idle.balance
        have hbrw : Own.Plain.BorrowVal H u := by
          cases hu : u with
          | lit _ | ctor0 _ | erased => trivial
          | loc k' =>
            have hle := refsIn_fields_le hcl k'
            have hmem : RVal.loc k' ∈ b.fields := by rw [← hu]; exact List.getElem_mem hjB
            have hp : 0 < refsIn k' b.fields := refsIn_pos hmem
            change 0 < edgeCount H k'; omega
        exact hbrw.canDup hbal
      have henterInc : Lir.enter P incProc [uw] =
          some { fn := incProc, label := 0, pos := 0, env := Rt.Rc.Procs.incEnv uw } := by
        simp [Lir.enter, hinc, Rt.Rc.Procs.inc, Lir.bindParams, Rt.Rc.Procs.incEnv]
      let afterInc : Lir.Frame := { fn := wrapper, label := sharedBase + 2 * j + 1, pos := 2, env := env1, dsts := [] }
      have hstep3 := Lir.step_call (p := P) (mem := mem) (ctx := context) (rest := callers)
        (fr := { fn := wrapper, label := sharedBase + 2 * j + 1, pos := 1, env := env1 })
        hfn hblks.2 (by simp) rfl (vs := [uw])
        (by simp [Lir.evalArgs, Lir.Arg.eval, env1, n]) henterInc
      have hpre := (Sem.Star.single (Lir.semStep_next.mpr hstep1)).trans
        ((Sem.Star.single (Lir.semStep_next.mpr hstep2)).trans
          (Sem.Star.single (Lir.semStep_next.mpr hstep3)))
      rcases arr_inc_caller_unified hinc hHok hready hperm huw afterInc callers rfl with
        ⟨H₁, mem₁, hi1, hready₁, hak₁, hincTrace⟩ | hfail
      · obtain ⟨rc₁, hcl₁⟩ := inc_preserves_cell_body hcl hi1
        have hstep4 :
            Lir.step P { mem := mem₁, ctx := context, stack := afterInc :: callers } =
            .next
              { mem := mem₁, ctx := context,
                stack := { fn := wrapper, label := sharedBase + 2 * (n - k), pos := 0, env := env1 } :: callers }
              false := by
          obtain ⟨tb, htbBlk, htbPar⟩ := hnextBlk
          have hjp := Lir.jump_at (p := P) (mem := mem₁) (ctx := context) (rest := callers)
            (pos := 2) (ρ := env1) (ρ' := env1) (vals := []) (tb := tb) hfn hblks.2 (by simp) rfl rfl htbBlk
            (by simp [htbPar, Lir.bindParams])
          simpa [Lir.atState, afterInc, sharedBase, n,
            show 3 + 2 * ctor.arity + 2 * j + 2 = 3 + 2 * ctor.arity + 2 * (ctor.arity - k) by omega,
            show ¬ (3 + 2 * ctor.arity + 2 * (ctor.arity - k) ≤ 3 + 2 * ctor.arity + 2 * j + 1) by omega] using hjp
        have h0' : env1[0]? = some a := by rw [Lir.env_insert_ne _ _ (by omega)]; exact h0
        have h1' : env1[1]? = some (UInt64.ofNat (2 * mask + 1)) := by
          rw [Lir.env_insert_ne _ _ (by omega)]; exact h1
        have hpreFull := hpre.trans (hincTrace.trans (Sem.Star.single (Lir.semStep_next.mpr hstep4)))
        rcases ih (by omega) H₁ mem₁ env1 (u :: held) rc₁ (heapOk_inc hHok hi1) h0' h1' hcl₁ hready₁ with
          ⟨H₂, mem₂, env₂, cost₂, rc₂, hi2, hcl₂, h0₂, hready₂, hak₂, hrest⟩ | failed
        · have hrootEq : holdRoots external (remNext ++ u :: held) =
              holdRoots external (rem ++ held) := by
            funext loc; rw [hrem']; simp only [holdRoots, List.cons_append, refsIn_append, refsIn]; omega
          refine .inl ⟨H₂, mem₂, env₂, 1 + cost₂, rc₂, ?_, hcl₂, h0₂,
            hready₂.congr_external hrootEq,
            arrKindsPreserved_trans hak₁ hak₂ (LiveBack.of_inc hi1) (LiveBack.of_incList hi2), ?_⟩
          · rw [hrem']; simp only [Own.Plain.incList, hi1]; exact hi2
          · simpa [afterInc, Nat.add_assoc] using hpreFull.trans hrest
        · exact .inr (arr_heap_prefix hpreFull failed)
      · exact .inr (arr_heap_prefix hpre (arr_heap_of_reaches hfail))

/-- Shared-path live-field increment loop of `mkResetWrapper` on a live non-array constructor
cell `l` over `UnifiedAllocatorReady`. -/
theorem arr_sharedIncLoop_exec {nc : Bool} {P : Lir.Program} {wrapper isU incProc decProc cls mask : Nat}
    {ctor : Fir.CtorInfo}
    (hfn : P.funcs[wrapper]? = some (mkResetWrapper isU incProc decProc
      (CellLayout.ofFields ctor.arity ctor.tag) cls))
    (hinc : P.funcs[incProc]? = some Rt.Rc.Procs.inc)
    (h61 : ctor.arity ≤ 61) (hmask : mask < 2 ^ 61)
    {addresses : AddressMap} {external : Nat → Nat} {l : Nat} {a : Lir.Word} {b : Body}
    (ha : addresses l = some a) (hbctor : b.ctor = ctor) (hneArr : b.ctor.key ≠ .arr)
    (hnobj : ctor.nobj = ctor.arity) (hlen : b.fields.length = ctor.arity)
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (callers : List Lir.Frame) :
    let n := ctor.arity
    let sharedBase := 3 + 2 * n
    ∀ (k : Nat), k ≤ n → ∀ (H : Heap nc) (mem : X86.Memory) (env : Lir.Env)
      (held : List RVal) (rc : Nat),
      HeapOk H →
      env[0]? = some a →
      env[1]? = some (UInt64.ofNat (2 * mask + 1)) →
      H.cell? l = some (.live rc .dyn b) →
      UnifiedAllocatorReady H addresses mem (holdRoots external held)
        context base bump limit slots lists →
      let rem := ((b.fields.drop (n - k)).zipIdx (n - k)).filterMap
        (fun (u, j) => if Nat.testBit mask j then some u else none)
      (∃ H' mem' env' cost rc',
        Own.Plain.incList H rem = some H' ∧
        H'.cell? l = some (.live rc' .dyn b) ∧
        env'[0]? = some a ∧
        UnifiedAllocatorReady H' addresses mem' (holdRoots external (rem ++ held))
          context base bump limit slots lists ∧
        ArrKindsPreserved H H' addresses addresses mem mem' ∧
        Sem.Star (Lir.semStep P)
          { mem, ctx := context,
            stack := { fn := wrapper, label := sharedBase + 2 * (n - k), pos := 0, env } :: callers }
          cost
          { mem := mem', ctx := context,
            stack := { fn := wrapper, label := sharedBase + 2 * n, pos := 0, env := env' } :: callers }) ∨
      Sem.Fails (Lir.semStep P)
        { mem, ctx := context,
          stack := { fn := wrapper, label := sharedBase + 2 * (n - k), pos := 0, env } :: callers } := by
  intro n sharedBase k hk H mem env held rc hHok h0 h1 hcl hready rem
  rcases arr_sharedIncLoop_exec_heap hfn hinc h61 hmask ha hbctor hneArr hnobj hlen callers k hk H
      mem env held rc hHok h0 h1 hcl hready with h | ⟨c, s', hs, hf⟩
  · exact .inl h
  · exact .inr ⟨c, s', .heap, hs, hf⟩

/-- Execute the unique-cell body (`loadOld ++ writeShell`, `arr_decLoop_exec`, `bRet`) shared by
`mkResetWrapper` and `mkResetUWrapper` over `UnifiedAllocatorReady`. -/
theorem arr_reset_unique_body_exec {nc : Bool} {P : Lir.Program}
    {wrapper decProc loadBlk decBase regBase dst mask : Nat}
    {fn : Lir.Func} {ctor : Fir.CtorInfo} {cls : Nat}
    (hfn : P.funcs[wrapper]? = some fn)
    (hdec : P.funcs[decProc]? = some Gen.decArr)
    (hbase2 : 2 ≤ regBase) (hdecBase : decBase = loadBlk + 1)
    (hneArr : ctor.key ≠ .arr)
    (hvc : Own.Plain.Ctx.validReuseCtor ctor = some cls) (hmask : mask < 2 ^ 61)
    (hloadBlk : fn.blocks[loadBlk]? = some {
      body := ((List.range ctor.arity).map (fun j =>
          Lir.Stmt.assign (regBase + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })) ++
        Lir.Stmt.store .w64 { base := some (.v 0), disp := 0 }
          (.imm (dynamicHeader ctor.arity cls ctor.tag 1)) ::
        (List.range ctor.arity).map (fun j =>
          Lir.Stmt.store .w64 { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) } (.imm 1))).toArray
      term := .jump ⟨decBase, []⟩ })
    (hbr : ∀ j < ctor.arity, fn.blocks[decBase + 2 * j]? = some {
      term := .br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ (j + 1))))
        ⟨decBase + 2 * j + 2, []⟩ ⟨decBase + 2 * j + 1, []⟩ })
    (hcall : ∀ j < ctor.arity, fn.blocks[decBase + 2 * j + 1]? = some {
      body := #[.call [] decProc [.v (regBase + j)]]
      term := .jump ⟨decBase + 2 * j + 2, []⟩ })
    (hretBlk : fn.blocks[decBase + 2 * ctor.arity]? = some { term := .ret [.v 0] })
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {l : Nat} {a : Lir.Word} {b : Body} {rest : List RVal}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem
      (holdRoots external (.loc l :: rest)) context base bump limit slots lists)
    (hc : H.cell? l = some (.live 1 .dyn b)) (ha : addresses l = some a) (hbctor : b.ctor = ctor)
    {env : Lir.Env}
    (h0 : env[0]? = some a) (h1 : env[1]? = some (UInt64.ofNat (2 * mask + 1)))
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdst : caller.dsts = [dst]) :
    let deadFields := b.fields.zipIdx.filterMap (fun (u, j) => if !Nat.testBit mask j then some u else none)
    let liveFields := b.fields.zipIdx.filterMap (fun (u, j) => if Nat.testBit mask j then some u else none)
    ∃ H₁ H₂ mem' slots' lists' cost,
      reuseCell H l (Own.Plain.resetShell ctor) = some (.loc H.size, H₁) ∧
      dropAll H₁ deadFields = some H₂ ∧
      UnifiedAllocatorReady H₂ (placeAddr addresses H.size a) mem'
        (holdRoots external (.loc H.size :: (liveFields ++ rest)))
        context base bump limit slots' lists' ∧
      ArrKindsPreserved H H₂ addresses (placeAddr addresses H.size a) mem mem' ∧
      Sem.Star (Lir.semStep P)
        { mem, ctx := context, stack := { fn := wrapper, label := loadBlk, pos := 0, env } :: caller :: callers }
        cost
        { mem := mem', ctx := context,
          stack := { caller with env := caller.env.insert dst a, dsts := [] } :: callers } := by
  intro deadFields liveFields
  obtain ⟨hpos, h61, _, _, hnsc, hnobj, hfk, _, hokC, _, hclsC, _⟩ := validReuseCtor_full hvc
  have hneArrB : b.ctor.key ≠ .arr := by rw [hbctor]; exact hneArr
  obtain ⟨-, sa, _, _, hsaddr, _, cell0⟩ := ready.idle.live_ctor hc hneArrB
  have hsaa : sa.address = a := Option.some.inj (hsaddr.symm.trans ha)
  have cell : Gen.LiveCell addresses mem a 1 b := hsaa ▸ cell0
  have hblen : b.fields.length = ctor.arity := by
    have := cell.arity; rw [hbctor, hnobj, hnsc] at this; omega
  have hfieldWords : ∀ j < ctor.arity, ∃ w,
      valueWord addresses b.fields[j]! = some w ∧
      Lir.loadWord mem .w64 .zero (fieldAddress a j) = some w := by
    intro j hj
    have hjB : j < b.fields.length := by omega
    obtain ⟨w, hw, hwat⟩ := cell.scanned (List.getElem?_eq_getElem hjB) (by rw [hbctor, hnobj]; exact hj)
    have hbang : b.fields[j]! = b.fields[j] := by simp [hjB]
    refine ⟨w, by rwa [hbang], ?_⟩
    have haddr : fieldAddress a j = a + UInt64.ofNat (8 + 8 * j) := by
      simp [fieldAddress, show 8 * (j + 1) = 8 + 8 * j by omega]
    rw [haddr]; simp only [Lir.loadWord, hwat.read64]
  let oldWords : Nat → Lir.Word := fun j =>
    if hj : j < ctor.arity then (Classical.choose (hfieldWords j hj)) else 0
  have holdSpec : ∀ j (hj : j < ctor.arity),
      valueWord addresses b.fields[j]! = some (oldWords j) ∧
      Lir.loadWord mem .w64 .zero (fieldAddress a j) = some (oldWords j) := by
    intro j hj; simp only [oldWords, hj, ↓reduceDIte]
    exact Classical.choose_spec (hfieldWords j hj)
  obtain ⟨env', hloadEx, hloadKeep, hloadSet⟩ := loadOld_exec (List.range ctor.arity) regBase hbase2
    a oldWords mem context (fun j hj => (holdSpec j (List.mem_range.mp hj)).2) List.nodup_range env h0
  have h0' : env'[0]? = some a := by rw [hloadKeep 0 (fun j _ => by omega)]; exact h0
  have h1' : env'[1]? = some (UInt64.ofNat (2 * mask + 1)) := by
    rw [hloadKeep 1 (fun j _ => by omega)]; exact h1
  have hlenBytes : 8 * (1 + (Own.Plain.resetShell ctor).fields.length) ≤ Gen.cellBytesOf b.ctor := by
    have h1 := (Gen.cellBytesOf_le hokC).2.1
    rw [hbctor]; simp only [Own.Plain.resetShell, List.length_replicate] at h1 ⊢; omega
  obtain ⟨hhdrW, hpayW⟩ := liveCell_writable_header_fields cell hlenBytes
  have hshellFw : ∀ j u, (Own.Plain.resetShell ctor).fields[j]? = some u →
      Gen.fieldWord addresses ctor j u = some 1 := by
    intro j u hj
    simp only [Own.Plain.resetShell, List.getElem?_replicate] at hj
    split at hj
    · rename_i hlt; cases hj; simp [Gen.fieldWord, hnobj, hlt, valueWord]
    · cases hj
  have hwriteEx := writeHeader_and_fields_exec (addresses := addresses) (b := Own.Plain.resetShell ctor)
    (cls := cls) (env := env') (mem := mem) (ctx := context) (words := fun _ => 1)
    (valArg := fun _ => .imm 1) h0' (by simp [Own.Plain.resetShell, hnobj])
    (fun _ _ => rfl) hshellFw hhdrW hpayW
  have hwriteEx' : Lir.execList env' mem context
      (Lir.Stmt.store .w64 { base := some (.v 0), disp := 0 } (.imm (dynamicHeader ctor.arity cls ctor.tag 1)) ::
        (List.range ctor.arity).map fun j =>
          Lir.Stmt.store .w64 { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) } (.imm 1)) =
      some (env', Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls) := by
    simpa [Own.Plain.resetShell, hnobj] using hwriteEx
  have hcombEx : Lir.execList env mem context
      ((List.range ctor.arity).map (fun j =>
          Lir.Stmt.assign (regBase + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })) ++
        Lir.Stmt.store .w64 { base := some (.v 0), disp := 0 } (.imm (dynamicHeader ctor.arity cls ctor.tag 1)) ::
        (List.range ctor.arity).map fun j =>
          Lir.Stmt.store .w64 { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) } (.imm 1)) =
      some (env', Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls) := by
    rw [arr_execList_append, hloadEx]; exact hwriteEx'
  have hstmts := Lir.star_stmts (p := P) (ctx := context) (rest := caller :: callers) (dsts := [])
    hfn hloadBlk (pre := []) (post := []) (by simp) (by
      intro s hs
      rcases List.mem_append.mp hs with hL | hR
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hL; rfl
      · rcases List.mem_cons.mp hR with rfl | hR'
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hR'; rfl) hcombEx
  have hdecStartBlk : fn.blocks[decBase]? = some {
      term := .br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ 1)))
        ⟨decBase + 2, []⟩ ⟨decBase + 1, []⟩ } := by
    simpa using hbr 0 hpos
  let loadLen : Nat :=
    ((List.range ctor.arity).map (fun j =>
        Lir.Stmt.assign (regBase + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })) ++
      Lir.Stmt.store .w64 { base := some (.v 0), disp := 0 } (.imm (dynamicHeader ctor.arity cls ctor.tag 1)) ::
      (List.range ctor.arity).map fun j =>
        Lir.Stmt.store .w64 { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) } (.imm 1)).length
  have hjump1 :
      Lir.step P
        { mem := Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls,
          ctx := context,
          stack := { fn := wrapper, label := loadBlk, pos := loadLen, env := env' } :: caller :: callers } =
      .next
        { mem := Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls,
          ctx := context,
          stack := { fn := wrapper, label := decBase, pos := 0, env := env' } :: caller :: callers }
        false := by
    have hjp := Lir.jump_at (p := P)
      (mem := Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls)
      (ctx := context) (rest := caller :: callers) (pos := loadLen) (ρ := env') (ρ' := env') (vals := [])
      hfn hloadBlk (by simp [loadLen]) rfl rfl hdecStartBlk (by simp [Lir.bindParams])
    simpa [Lir.atState, hdecBase, show ¬ (loadBlk + 1 ≤ loadBlk) by omega] using hjp
  have hrefsRepErased : ∀ (k n : Nat), refsIn k (List.replicate n RVal.erased) = 0 := by
    intro k n; induction n with
    | zero => rfl
    | succ m ih => simp [List.replicate, refsIn, ih]
  have hmassSimple : ∀ k, refsIn k (b.fields ++ rest) =
      refsIn k ((Own.Plain.resetShell ctor).fields ++ (b.fields ++ rest)) := by
    intro k; simp only [Own.Plain.resetShell, refsIn_append, hrefsRepErased, Nat.zero_add]
  obtain ⟨H₁, slots₁, hrc, hready₁, hak₁⟩ := ready.inPlace_unified (b' := Own.Plain.resetShell ctor)
    (kept := b.fields ++ rest) hc ha hneArrB hneArr hokC
    (by simp [Own.Plain.resetShell, hnobj, hnsc])
    (by dsimp only [Own.Plain.resetShell]; rw [hnobj]; exact hfk)
    (by dsimp only [Own.Plain.resetShell]; rw [hbctor])
    hmassSimple (fun j u hj => by dsimp only [Own.Plain.resetShell] at hj ⊢; rw [hshellFw j u hj]; rfl)
  rw [hbctor, hclsC] at hready₁ hak₁
  have hrebase₁ : (fun k => external k + refsIn k (.loc H.size :: (b.fields ++ rest))) =
      holdRoots external (deadFields ++ (.loc H.size :: (liveFields ++ rest))) := by
    funext k
    have hpart := Own.Plain.refsIn_zipIdx_partition mask b.fields 0 k
    simp only [holdRoots, refsIn_append, refsIn, deadFields, liveFields] at hpart ⊢; omega
  have hready₁' := hready₁.congr_external hrebase₁
  have hvalsNew : ∀ j u, b.fields[j]? = some u →
      valueWord (placeAddr addresses H.size a) u = some (oldWords j) := by
    intro j u hj
    have hlt : j < ctor.arity := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    have hu : u = b.fields[j]! := by
      have hjB : j < b.fields.length := by omega
      rw [List.getElem?_eq_getElem hjB] at hj; cases hj; simp [hjB]
    have hbound : Own.Plain.Bounded H.size u := by
      cases u with
      | lit _ | ctor0 _ | erased => trivial
      | loc k =>
        obtain ⟨_, _, hck⟩ := ready.idle.fields_live l 1 b k hc (List.mem_of_getElem? hj)
        exact Own.Proof.cell?_some hck
    rw [← placeFresh_eq_placeAddr, placeFresh_old hbound, hu]
    exact (holdSpec j hlt).1
  obtain ⟨H₂, mem₂, slots₂, lists₂, costLoop, hda, hready₂, hak₂, hloopTrace⟩ :=
    arr_decLoop_exec (addresses := placeAddr addresses H.size a)
      (external := external) (kept := .loc H.size :: (liveFields ++ rest))
      hfn hdec hblen h61 hmask hbr hcall ⟨_, hretBlk, rfl⟩ h1'
      (fun j hj => hloadSet j (List.mem_range.mpr hj)) hvalsNew (caller :: callers)
      ctor.arity (Nat.le_refl _) H₁ (Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls)
      slots₁ lists (by simpa [deadFields] using hready₁')
  have hret := Lir.step_ret_caller (p := P) (vals := [a]) (ρ := caller.env.insert dst a)
    (mem := mem₂) (ctx := context)
    (fr := { fn := wrapper, label := decBase + 2 * ctor.arity, pos := 0, env := env' })
    (caller := caller) (rest' := callers) hfn hretBlk rfl rfl
    (by simp [Lir.evalArgs, Lir.Arg.eval, h0']) (by simp [hdst, Lir.bindParams])
  have hda' : dropAll H₁ deadFields = some H₂ := by simpa [deadFields] using hda
  refine ⟨H₁, H₂, mem₂, slots₂, lists₂, costLoop, hrc, hda', hready₂,
    arrKindsPreserved_trans hak₁ hak₂ (LiveBack.of_reuseCell hrc) (LiveBack.of_dropAll H₁ deadFields hda'), ?_⟩
  have hstmts' : Sem.Star (Lir.semStep P)
      { mem, ctx := context, stack := { fn := wrapper, label := loadBlk, pos := 0, env } :: caller :: callers } 0
      { mem := Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls, ctx := context,
        stack := { fn := wrapper, label := loadBlk, pos := loadLen, env := env' } :: caller :: callers } := by
    simpa [loadLen] using hstmts
  have hloopTrace' : Sem.Star (Lir.semStep P)
      { mem := Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls, ctx := context,
        stack := { fn := wrapper, label := decBase, pos := 0, env := env' } :: caller :: callers }
      costLoop
      { mem := mem₂, ctx := context,
        stack := { fn := wrapper, label := decBase + 2 * ctor.arity, pos := 0, env := env' } :: caller :: callers } := by
    simpa using hloopTrace
  have hall := hstmts'.trans ((Sem.Star.single (Lir.semStep_next.mpr hjump1)).trans
    (hloopTrace'.trans (Sem.Star.single (Lir.semStep_next.mpr hret))))
  simpa using hall

/-- Execute `mkResetUWrapper` (`uniq = true`) or `mkResetWrapper` (`uniq = false`) starting at
block 0 on a unique live non-array constructor cell `l` (`rc = 1, mode = .dyn`). -/
theorem arr_reset_wrapper_unique_exec {nc : Bool} {P : Lir.Program}
    {wrapper isU incProc decProc dst mask : Nat}
    {uniq : Bool} {ctor : Fir.CtorInfo} {cls : Nat}
    (hfn : P.funcs[wrapper]? = some (if uniq
      then mkResetUWrapper decProc (CellLayout.ofFields ctor.arity ctor.tag) cls
      else mkResetWrapper isU incProc decProc (CellLayout.ofFields ctor.arity ctor.tag) cls))
    (hisU : P.funcs[isU]? = some Gen.isUnique)
    (hdec : P.funcs[decProc]? = some Gen.decArr)
    (hneArr : ctor.key ≠ .arr)
    (hvc : Own.Plain.Ctx.validReuseCtor ctor = some cls) (hmask : mask < 2 ^ 61)
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {l : Nat} {a : Lir.Word} {b : Body} {rest : List RVal}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem
      (holdRoots external (.loc l :: rest)) context base bump limit slots lists)
    (hc : H.cell? l = some (.live 1 .dyn b)) (ha : addresses l = some a) (hbctor : b.ctor = ctor)
    {env : Lir.Env}
    (h0 : env[0]? = some a) (h1 : env[1]? = some (UInt64.ofNat (2 * mask + 1)))
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdst : caller.dsts = [dst]) :
    let deadFields := b.fields.zipIdx.filterMap (fun (u, j) => if !Nat.testBit mask j then some u else none)
    let liveFields := b.fields.zipIdx.filterMap (fun (u, j) => if Nat.testBit mask j then some u else none)
    ∃ H₁ H₂ mem' slots' lists' cost,
      reuseCell H l (Own.Plain.resetShell ctor) = some (.loc H.size, H₁) ∧
      dropAll H₁ deadFields = some H₂ ∧
      UnifiedAllocatorReady H₂ (placeAddr addresses H.size a) mem'
        (holdRoots external (.loc H.size :: (liveFields ++ rest)))
        context base bump limit slots' lists' ∧
      ArrKindsPreserved H H₂ addresses (placeAddr addresses H.size a) mem mem' ∧
      Sem.Star (Lir.semStep P)
        { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers }
        cost
        { mem := mem', ctx := context,
          stack := { caller with env := caller.env.insert dst a, dsts := [] } :: callers } := by
  cases uniq with
  | true =>
    simp only [↓reduceIte] at hfn
    exact arr_reset_unique_body_exec hfn hdec (by omega) rfl hneArr hvc hmask
      (arr_mkResetUWrapper_block0 decProc ctor.arity ctor.tag cls)
      (fun j hj => (arr_mkResetUWrapper_dec_blocks decProc ctor.arity ctor.tag cls j hj).1)
      (fun j hj => (arr_mkResetUWrapper_dec_blocks decProc ctor.arity ctor.tag cls j hj).2)
      (arr_mkResetUWrapper_ret decProc ctor.arity ctor.tag cls)
      ready hc ha hbctor h0 h1 caller callers hdst
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hfn
    have hneArrB : b.ctor.key ≠ .arr := by rw [hbctor]; exact hneArr
    obtain ⟨-, sa, _, _, hsaddr, _, cell0⟩ := ready.idle.live_ctor hc hneArrB
    have hsaa : sa.address = a := Option.some.inj (hsaddr.symm.trans ha)
    have cell : Gen.LiveCell addresses mem a 1 b := hsaa ▸ cell0
    have hblk0 := arr_mkResetWrapper_block0 isU incProc decProc ctor.arity ctor.tag cls
    have hblk1 := arr_mkResetWrapper_block1 isU incProc decProc ctor.arity ctor.tag cls
    have henter : Lir.enter P isU [a] =
        some { fn := isU, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 a } := by
      simp [Lir.enter, hisU, Gen.isUnique, Lir.bindParams]
    let afterIsU : Lir.Frame := { fn := wrapper, label := 0, pos := 1, env, dsts := [2] }
    have hcall := Lir.step_call (p := P) (mem := mem) (ctx := context) (rest := caller :: callers)
      (fr := { fn := wrapper, label := 0, pos := 0, env })
      hfn hblk0 (by simp) rfl (vs := [a]) (by simp [Lir.evalArgs, Lir.Arg.eval, h0]) henter
    have hevalU : Lir.eval Gen.uniqueProgram 0 [a] mem context = .ok ([1], mem) := by
      simpa using Gen.unique_cell cell context 0
    have hisUTrace := isUnique_caller hisU hevalU afterIsU (caller :: callers) rfl
    have hbr := Lir.br_at (p := P) (mem := mem) (ctx := context) (rest := caller :: callers)
      (pos := 1) (ρ := env.insert 2 1) (ρ' := env.insert 2 1) (va := 1) (vb := 1) (e := ⟨1, []⟩) (vals := [])
      hfn hblk0 (by simp) rfl (by simp [Lir.Arg.eval]) rfl
      (by have : Lir.Cond.eq.holds .w64 1 1 = true := (by decide); rw [this]; rfl) rfl hblk1
      (by simp [Lir.bindParams])
    have h0' : (env.insert 2 1)[0]? = some a := by rw [Lir.env_insert_ne _ _ (by omega)]; exact h0
    have h1' : (env.insert 2 1)[1]? = some (UInt64.ofNat (2 * mask + 1)) := by
      rw [Lir.env_insert_ne _ _ (by omega)]; exact h1
    obtain ⟨H₁, H₂, mem', slots', lists', costBody, hrc, hda, hready', hak, hbodyTrace⟩ :=
      arr_reset_unique_body_exec hfn hdec (by omega) rfl hneArr hvc hmask hblk1
        (fun j hj => (arr_mkResetWrapper_dec_blocks isU incProc decProc ctor.arity ctor.tag cls j hj).1)
        (fun j hj => (arr_mkResetWrapper_dec_blocks isU incProc decProc ctor.arity ctor.tag cls j hj).2)
        (arr_mkResetWrapper_uniqueRet isU incProc decProc ctor.arity ctor.tag cls)
        ready hc ha hbctor h0' h1' caller callers hdst
    refine ⟨H₁, H₂, mem', slots', lists', 1 + costBody, hrc, hda, hready', hak, ?_⟩
    have hall := (Sem.Star.single (Lir.semStep_next.mpr hcall)).trans
      (hisUTrace.trans ((Sem.Star.single (Lir.semStep_next.mpr hbr)).trans hbodyTrace))
    simpa [Lir.atState, afterIsU, Nat.add_assoc] using hall

/-- `arr_reset_wrapper_shared_exec` with the failure strengthened to a stop with `.heap`: the
only call on the shared path that can stop is the increment of a live field. -/
theorem arr_reset_wrapper_shared_exec_heap {nc : Bool} {P : Lir.Program}
    {wrapper isU incProc decProc dst mask : Nat}
    {ctor : Fir.CtorInfo} {cls : Nat}
    (hfn : P.funcs[wrapper]? = some (mkResetWrapper isU incProc decProc
      (CellLayout.ofFields ctor.arity ctor.tag) cls))
    (hisU : P.funcs[isU]? = some Gen.isUnique)
    (hinc : P.funcs[incProc]? = some Rt.Rc.Procs.inc)
    (hdec : P.funcs[decProc]? = some Gen.decArr)
    (hneArr : ctor.key ≠ .arr)
    (hvc : Own.Plain.Ctx.validReuseCtor ctor = some cls) (hmask : mask < 2 ^ 61)
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {l rc : Nat} {a : Lir.Word} {b : Body} {rest : List RVal}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (hHok : HeapOk H)
    (ready : UnifiedAllocatorReady H addresses mem
      (holdRoots external (.loc l :: rest)) context base bump limit slots lists)
    (hc : H.cell? l = some (.live rc .dyn b)) (hrc : rc ≠ 1)
    (ha : addresses l = some a) (hbctor : b.ctor = ctor)
    {env : Lir.Env}
    (h0 : env[0]? = some a) (h1 : env[1]? = some (UInt64.ofNat (2 * mask + 1)))
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdst : caller.dsts = [dst]) :
    let liveFields := b.fields.zipIdx.filterMap (fun (u, j) => if Nat.testBit mask j then some u else none)
    (∃ H₁ H₂ mem' slots' lists' cost,
      Own.Plain.incList H liveFields = some H₁ ∧
      dropAll H₁ [.loc l] = some H₂ ∧
      UnifiedAllocatorReady H₂ addresses mem'
        (holdRoots external (liveFields ++ rest)) context base bump limit slots' lists' ∧
      ArrKindsPreserved H H₂ addresses addresses mem mem' ∧
      Sem.Star (Lir.semStep P)
        { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers }
        cost
        { mem := mem', ctx := context,
          stack := { caller with env := caller.env.insert dst 1, dsts := [] } :: callers }) ∨
    ∃ c s', Sem.Star (Lir.semStep P)
      { mem, ctx := context,
        stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers } c s' ∧
      Lir.semStep P s' = .fail .heap := by
  intro liveFields
  obtain ⟨hpos, h61, _, _, hnsc, hnobj, _, _, _, _, _, _⟩ := validReuseCtor_full hvc
  have hneArrB : b.ctor.key ≠ .arr := by rw [hbctor]; exact hneArr
  obtain ⟨-, sa, _, _, hsaddr, _, cell0⟩ := ready.idle.live_ctor hc hneArrB
  have hsaa : sa.address = a := Option.some.inj (hsaddr.symm.trans ha)
  have cell : Gen.LiveCell addresses mem a rc b := hsaa ▸ cell0
  have hblen : b.fields.length = ctor.arity := by
    have := cell.arity; rw [hbctor, hnobj, hnsc] at this; omega
  have hblk0 := arr_mkResetWrapper_block0 isU incProc decProc ctor.arity ctor.tag cls
  have hshared0 := (arr_mkResetWrapper_shared_blocks isU incProc decProc ctor.arity ctor.tag cls 0 hpos).1
  have hsharedRet := arr_mkResetWrapper_sharedRet isU incProc decProc ctor.arity ctor.tag cls
  have henter : Lir.enter P isU [a] =
      some { fn := isU, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 a } := by
    simp [Lir.enter, hisU, Gen.isUnique, Lir.bindParams]
  let afterIsU : Lir.Frame := { fn := wrapper, label := 0, pos := 1, env, dsts := [2] }
  have hcall := Lir.step_call (p := P) (mem := mem) (ctx := context) (rest := caller :: callers)
    (fr := { fn := wrapper, label := 0, pos := 0, env })
    hfn hblk0 (by simp) rfl (vs := [a]) (by simp [Lir.evalArgs, Lir.Arg.eval, h0]) henter
  have hevalU : Lir.eval Gen.uniqueProgram 0 [a] mem context = .ok ([0], mem) := by
    simpa [hrc] using Gen.unique_cell cell context 0
  have hisUTrace := isUnique_caller hisU hevalU afterIsU (caller :: callers) rfl
  have hbr := Lir.br_at (p := P) (mem := mem) (ctx := context) (rest := caller :: callers)
    (pos := 1) (ρ := env.insert 2 0) (ρ' := env.insert 2 0) (va := 0) (vb := 1)
    (e := ⟨3 + 2 * ctor.arity, []⟩) (vals := [])
    hfn hblk0 (by simp) rfl (by simp [Lir.Arg.eval]) rfl
    (by have : Lir.Cond.eq.holds .w64 0 1 = false := (by decide); rw [this]; rfl) rfl
    (by simpa using hshared0) (by simp [Lir.bindParams])
  have hpre : Sem.Star (Lir.semStep P)
      { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers } 1
      { mem, ctx := context,
        stack := { fn := wrapper, label := 3 + 2 * ctor.arity, pos := 0, env := env.insert 2 0 } :: caller :: callers } := by
    have := (Sem.Star.single (Lir.semStep_next.mpr hcall)).trans
      (hisUTrace.trans (Sem.Star.single (Lir.semStep_next.mpr hbr)))
    simpa [Lir.atState, afterIsU] using this
  have h0' : (env.insert 2 0)[0]? = some a := by rw [Lir.env_insert_ne _ _ (by omega)]; exact h0
  have h1' : (env.insert 2 0)[1]? = some (UInt64.ofNat (2 * mask + 1)) := by
    rw [Lir.env_insert_ne _ _ (by omega)]; exact h1
  rcases arr_sharedIncLoop_exec_heap hfn hinc h61 hmask ha hbctor hneArrB hnobj hblen
      (caller :: callers)
      ctor.arity (Nat.le_refl _) H mem (env.insert 2 0) (.loc l :: rest) rc hHok h0' h1' hc ready with
    ⟨H₁, mem₁, env₁, costLoop, rc₁, hi, _, h0₁, hready₁, hak₁, hloopTrace⟩ | failed
  · have hrebase : holdRoots external (liveFields ++ (.loc l :: rest)) =
        fun loc => holdRoots external (liveFields ++ rest) loc + refsIn loc [.loc l] := by
      funext loc; simp only [holdRoots, refsIn_append, refsIn]; omega
    have hready₁' : UnifiedAllocatorReady H₁ addresses mem₁
        (fun loc => holdRoots external (liveFields ++ rest) loc + refsIn loc [.loc l])
        context base bump limit slots lists := by
      rw [← hrebase]; simpa [liveFields] using hready₁
    have henterDec : Lir.enter P decProc [a] =
        some { fn := decProc, label := 0, pos := 0, env := decArrEnv a } := by
      simp [Lir.enter, hdec, Gen.decArr, Lir.bindParams, decArrEnv]
    let afterDec : Lir.Frame :=
      { fn := wrapper, label := 3 + 2 * ctor.arity + 2 * ctor.arity, pos := 1, env := env₁, dsts := [] }
    have hcallDec := Lir.step_call (p := P) (mem := mem₁) (ctx := context) (rest := caller :: callers)
      (fr := { fn := wrapper, label := 3 + 2 * ctor.arity + 2 * ctor.arity, pos := 0, env := env₁ })
      hfn hsharedRet (by simp) rfl (vs := [a])
      (by simp [Lir.evalArgs, Lir.Arg.eval, h0₁]) henterDec
    obtain ⟨H₂, mem₂, slots₂, lists₂, chDec, hda, hready₂, hak₂, hdecTrace⟩ :=
      arr_dec_caller_unified hdec hready₁' ha afterDec (caller :: callers) rfl
    have hret := Lir.step_ret_caller (p := P) (vals := [1]) (ρ := caller.env.insert dst 1)
      (mem := mem₂) (ctx := context)
      (fr := afterDec) (caller := caller) (rest' := callers) hfn hsharedRet (by simp [afterDec]) rfl
      (by simp [Lir.evalArgs, Lir.Arg.eval]) (by simp [hdst, Lir.bindParams])
    have hi' : Own.Plain.incList H liveFields = some H₁ := by simpa [liveFields] using hi
    refine .inl ⟨H₁, H₂, mem₂, slots₂, lists₂, 1 + costLoop + 1 + chDec, hi', hda, hready₂,
      arrKindsPreserved_trans hak₁ hak₂ (LiveBack.of_incList hi') (LiveBack.of_dropAll H₁ [.loc l] hda), ?_⟩
    have hloopTrace' : Sem.Star (Lir.semStep P)
        { mem, ctx := context,
          stack := { fn := wrapper, label := 3 + 2 * ctor.arity, pos := 0, env := env.insert 2 0 } :: caller :: callers }
        costLoop
        { mem := mem₁, ctx := context,
          stack := { fn := wrapper, label := 3 + 2 * ctor.arity + 2 * ctor.arity, pos := 0, env := env₁ } :: caller :: callers } := by
      simpa using hloopTrace
    have hall := hpre.trans (hloopTrace'.trans
      ((Sem.Star.single (Lir.semStep_next.mpr hcallDec)).trans
        (hdecTrace.trans (Sem.Star.single (Lir.semStep_next.mpr hret)))))
    simpa [afterDec, Nat.add_assoc] using hall
  · exact .inr (arr_heap_prefix hpre (by simpa using failed))

/-- Execute `mkResetWrapper` starting at block 0 on a shared live non-array constructor cell `l`
(`rc ≠ 1, mode = .dyn`) over `UnifiedAllocatorReady`. -/
theorem arr_reset_wrapper_shared_exec {nc : Bool} {P : Lir.Program}
    {wrapper isU incProc decProc dst mask : Nat}
    {ctor : Fir.CtorInfo} {cls : Nat}
    (hfn : P.funcs[wrapper]? = some (mkResetWrapper isU incProc decProc
      (CellLayout.ofFields ctor.arity ctor.tag) cls))
    (hisU : P.funcs[isU]? = some Gen.isUnique)
    (hinc : P.funcs[incProc]? = some Rt.Rc.Procs.inc)
    (hdec : P.funcs[decProc]? = some Gen.decArr)
    (hneArr : ctor.key ≠ .arr)
    (hvc : Own.Plain.Ctx.validReuseCtor ctor = some cls) (hmask : mask < 2 ^ 61)
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {l rc : Nat} {a : Lir.Word} {b : Body} {rest : List RVal}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (hHok : HeapOk H)
    (ready : UnifiedAllocatorReady H addresses mem
      (holdRoots external (.loc l :: rest)) context base bump limit slots lists)
    (hc : H.cell? l = some (.live rc .dyn b)) (hrc : rc ≠ 1)
    (ha : addresses l = some a) (hbctor : b.ctor = ctor)
    {env : Lir.Env}
    (h0 : env[0]? = some a) (h1 : env[1]? = some (UInt64.ofNat (2 * mask + 1)))
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdst : caller.dsts = [dst]) :
    let liveFields := b.fields.zipIdx.filterMap (fun (u, j) => if Nat.testBit mask j then some u else none)
    (∃ H₁ H₂ mem' slots' lists' cost,
      Own.Plain.incList H liveFields = some H₁ ∧
      dropAll H₁ [.loc l] = some H₂ ∧
      UnifiedAllocatorReady H₂ addresses mem'
        (holdRoots external (liveFields ++ rest)) context base bump limit slots' lists' ∧
      ArrKindsPreserved H H₂ addresses addresses mem mem' ∧
      Sem.Star (Lir.semStep P)
        { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers }
        cost
        { mem := mem', ctx := context,
          stack := { caller with env := caller.env.insert dst 1, dsts := [] } :: callers }) ∨
    Sem.Fails (Lir.semStep P)
      { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers } := by
  intro liveFields
  rcases arr_reset_wrapper_shared_exec_heap hfn hisU hinc hdec hneArr hvc hmask hHok ready hc hrc
      ha hbctor h0 h1 caller callers hdst with h | ⟨c, s', hs, hf⟩
  · exact .inl h
  · exact .inr ⟨c, s', .heap, hs, hf⟩

/-- Execute `mkResetWrapper` starting at block 0 on an immediate value `v` (`.ctor0`, `.lit`, or
`.erased`) with `mask = 0` (`v1 = 1`) over `UnifiedAllocatorReady`. -/
theorem arr_reset_wrapper_imm_exec {nc : Bool} {P : Lir.Program}
    {wrapper isU incProc decProc dst : Nat}
    {ctor : Fir.CtorInfo} {cls : Nat}
    (hfn : P.funcs[wrapper]? = some (mkResetWrapper isU incProc decProc
      (CellLayout.ofFields ctor.arity ctor.tag) cls))
    (hisU : P.funcs[isU]? = some Gen.isUnique)
    (hdec : P.funcs[decProc]? = some Gen.decArr)
    (hvc : Own.Plain.Ctx.validReuseCtor ctor = some cls)
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {v : RVal} {w : Lir.Word} {rest : List RVal}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem
      (holdRoots external (v :: rest)) context base bump limit slots lists)
    (himm : ∀ l, v ≠ .loc l) (hw : valueWord addresses v = some w)
    {env : Lir.Env} (h0 : env[0]? = some w) (h1 : env[1]? = some 1)
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdst : caller.dsts = [dst]) :
    ∃ mem' slots' lists' cost,
      UnifiedAllocatorReady H addresses mem'
        (holdRoots external rest) context base bump limit slots' lists' ∧
      ArrKindsPreserved H H addresses addresses mem mem' ∧
      Sem.Star (Lir.semStep P)
        { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers }
        cost
        { mem := mem', ctx := context,
          stack := { caller with env := caller.env.insert dst 1, dsts := [] } :: callers } := by
  obtain ⟨hpos, h61, _, _, _, _, _, _, _, _, _, _⟩ := validReuseCtor_full hvc
  have hblk0 := arr_mkResetWrapper_block0 isU incProc decProc ctor.arity ctor.tag cls
  have hshared0 := (arr_mkResetWrapper_shared_blocks isU incProc decProc ctor.arity ctor.tag cls 0 hpos).1
  have hsharedRet := arr_mkResetWrapper_sharedRet isU incProc decProc ctor.arity ctor.tag cls
  have henter : Lir.enter P isU [w] =
      some { fn := isU, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 w } := by
    simp [Lir.enter, hisU, Gen.isUnique, Lir.bindParams]
  let afterIsU : Lir.Frame := { fn := wrapper, label := 0, pos := 1, env, dsts := [2] }
  have hcall := Lir.step_call (p := P) (mem := mem) (ctx := context) (rest := caller :: callers)
    (fr := { fn := wrapper, label := 0, pos := 0, env })
    hfn hblk0 (by simp) rfl (vs := [w]) (by simp [Lir.evalArgs, Lir.Arg.eval, h0]) henter
  have htag : w &&& 1 = 1 := Gen.valueWord_immediate_tag hw himm
  have hevalU : Lir.eval Gen.uniqueProgram 0 [w] mem context = .ok ([0], mem) :=
    Gen.unique_immediate mem context w 0 htag
  have hisUTrace := isUnique_caller hisU hevalU afterIsU (caller :: callers) rfl
  have hbr := Lir.br_at (p := P) (mem := mem) (ctx := context) (rest := caller :: callers)
    (pos := 1) (ρ := env.insert 2 0) (ρ' := env.insert 2 0) (va := 0) (vb := 1)
    (e := ⟨3 + 2 * ctor.arity, []⟩) (vals := [])
    hfn hblk0 (by simp) rfl (by simp [Lir.Arg.eval]) rfl
    (by have : Lir.Cond.eq.holds .w64 0 1 = false := (by decide); rw [this]; rfl) rfl
    (by simpa using hshared0) (by simp [Lir.bindParams])
  have h0' : (env.insert 2 0)[0]? = some w := by rw [Lir.env_insert_ne _ _ (by omega)]; exact h0
  have h1' : (env.insert 2 0)[1]? = some 1 := by rw [Lir.env_insert_ne _ _ (by omega)]; exact h1
  have hloop := sharedIncLoop_maskZero_exec hfn h61 (mem := mem) (context := context) h1'
    (caller :: callers) ctor.arity (Nat.le_refl _)
  have hsame : holdRoots external (v :: rest) =
      fun loc => holdRoots external rest loc + refsIn loc [v] := by
    funext loc; simp only [holdRoots, refsIn]; omega
  have hready' := ready.congr_external hsame
  have henterDec : Lir.enter P decProc [w] =
      some { fn := decProc, label := 0, pos := 0, env := decArrEnv w } := by
    simp [Lir.enter, hdec, Gen.decArr, Lir.bindParams, decArrEnv]
  let afterDec : Lir.Frame :=
    { fn := wrapper, label := 3 + 2 * ctor.arity + 2 * ctor.arity, pos := 1, env := env.insert 2 0, dsts := [] }
  have hcallDec := Lir.step_call (p := P) (mem := mem) (ctx := context) (rest := caller :: callers)
    (fr := { fn := wrapper, label := 3 + 2 * ctor.arity + 2 * ctor.arity, pos := 0, env := env.insert 2 0 })
    hfn hsharedRet (by simp) rfl (vs := [w])
    (by simp [Lir.evalArgs, Lir.Arg.eval, h0']) henterDec
  obtain ⟨H', mem', slots', lists', chDec, hda, hreadyOut, hak, hdecTrace⟩ :=
    arr_dec_caller_unified hdec hready' hw afterDec (caller :: callers) rfl
  have hHeq : H' = H := by
    cases v with
    | lit _ | ctor0 _ | erased => simp [dropAll, releaseOne] at hda; exact hda.symm
    | loc l => exact absurd rfl (himm l)
  subst hHeq
  have hret := Lir.step_ret_caller (p := P) (vals := [1]) (ρ := caller.env.insert dst 1)
    (mem := mem') (ctx := context)
    (fr := afterDec) (caller := caller) (rest' := callers) hfn hsharedRet (by simp [afterDec]) rfl
    (by simp [Lir.evalArgs, Lir.Arg.eval]) (by simp [hdst, Lir.bindParams])
  refine ⟨mem', slots', lists', 1 + (1 + chDec), hreadyOut, hak, ?_⟩
  have hloop' : Sem.Star (Lir.semStep P)
      { mem, ctx := context,
        stack := { fn := wrapper, label := 3 + 2 * ctor.arity, pos := 0, env := env.insert 2 0 } :: caller :: callers } 0
      { mem, ctx := context,
        stack := { fn := wrapper, label := 3 + 2 * ctor.arity + 2 * ctor.arity, pos := 0, env := env.insert 2 0 } :: caller :: callers } := by
    simpa using hloop
  have hall := (Sem.Star.single (Lir.semStep_next.mpr hcall)).trans
    (hisUTrace.trans ((Sem.Star.single (Lir.semStep_next.mpr hbr)).trans
      (hloop'.trans ((Sem.Star.single (Lir.semStep_next.mpr hcallDec)).trans
        (hdecTrace.trans (Sem.Star.single (Lir.semStep_next.mpr hret)))))))
  simpa [Lir.atState, afterIsU, afterDec, Nat.add_assoc] using hall

end IxCC.Cfg.Rc.Proof.Array
