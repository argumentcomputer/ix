import IxCC.Rt.Rc.Array.Proof.UnifiedListOps

/-! # Adaptive Packed Helpers for Certified RC Array Wrappers (`IxCC.Rt.Rc.Array.Proof.UnifiedAdaptiveOps`)

Modular, parametric helper lemmas shared by the adaptive array wrappers in `UnifiedOps.lean`:
* Kind-polymorphic `retag_size_eval_kind`, `memFrame_arrElem_write_kind`,
  `memFrame_arrSize_write_kind`, `refused_of_not_can_kind`.
* In-place live array cell body update `UnifiedAllocatorReady.update_live_arr_cell` (used after
  `promote` + `dec` + final write so ALL 6 promotion paths — `.w8→.w32`, `.w8→.boxed`,
  `.w32→.boxed` across `set` and `push`, both unique and shared — share one uniform proof!).
* `set_sameKind_packed_unified` and `set_promote_unified`.
* `push_empty_kind_unified`, `push_sameKind_packed_unified`, and `push_promote_unified`.
* `pop_packed_unified`.
* `wrapReplicate_packed_loop` and `wrapReplicate_packed_branch`. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Own (RVal Heap Body OMode Cell)
open IxCC.Own.Rc (Balance refsIn dynCount setCell dropAll releaseOne CanDup HeapOk BodyOk
  edgeCount reuseCell)
open IxCC.Rt.Proof (WordAt ListRel addr_toNat write?_ok read?_ok wordAt_write64)
open IxCC.Rt.Rc (maxClass classBytes classWords maxCount)
open IxCC.Rt.Rc.Procs (AddressMap valueWord cellAddr storeCount storeCount_frame Slot SlotKind v i to)
open IxCC.X86 (Memory)
open Ops

/-! ## Section 1: Kind-Polymorphic Small Helpers -/

theorem retag_size_eval_kind (addresses : AddressMap) {k : ElemKind} {n : Nat} (hn : n ≤ k.maxCap) :
    BinOp.eval .shl .w64 (UInt64.ofNat n) (UInt64.ofNat 1) = some (UInt64.ofNat (2 * n)) ∧
    BinOp.eval .or .w64 (UInt64.ofNat (2 * n)) (UInt64.ofNat 1) = some (UInt64.ofNat (2 * n + 1)) ∧
    valueWord addresses (.lit (.nat n)) = some (UInt64.ofNat (2 * n + 1)) := by
  have hmc := k.maxCap_lt
  have hlt : n < 2 ^ 63 := by omega
  refine ⟨?_, ?_, by simpa [valueWord] using Rt.Proof.natWord_of_lt hlt⟩
  · rw [binOp_shl64 n 1 (by decide) (by omega) (by rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_eq]
    congr 2; omega
  · simp only [BinOp.eval, w64_trunc, Option.some.injEq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_or, u64_toNat_ofNat_lt (by omega), show (UInt64.ofNat 1 : Word).toNat = 1 from rfl,
      u64_toNat_ofNat_lt (by omega)]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Rt.Proof.testBit_two_mul, Rt.Proof.testBit_two_mul_add_one]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
      have h1 : (1 : Nat).testBit (j + 1) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : 2 ^ (j + 1) ≥ 2 := by
          have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ j + 1 by omega)
          simpa using this
        rw [Nat.div_eq_of_lt (by omega)]; rfl
      simp [h1]

theorem memFrame_arrElem_write_kind {mem : Memory} {a x : Word} {refs cls cap : Nat}
    {k : ElemKind} {xs : List Word} (h : ArrCell mem a refs cls cap k xs) {j : Nat} (hj : j < cap) :
    MemFrame mem (mem.write k.width (elemAddr a k j) x) (CellBytes a cls) := by
  obtain ⟨hja, hjb⟩ := h.shell.elem_toNat hj
  have hfit := h.shell.fit
  have hbw : k.width.bytes = k.bytes := rfl
  refine (MemFrame.write mem k.width (elemAddr a k j) x (by rw [hja]; omega)).mono ?_
  intro y hy; unfold Span at hy; rw [hja] at hy
  exact ⟨by omega, by omega⟩

theorem memFrame_arrSize_write_kind {mem : Memory} {a val : Word} {refs cls cap : Nat}
    {k : ElemKind} {xs : List Word} (h : ArrCell mem a refs cls cap k xs) :
    MemFrame mem (mem.write .w64 (a + 8) val) (CellBytes a cls) := by
  have h8 := h.shell.off8
  have h24 := h.shell.classBytes_ge_24
  have hfit := h.shell.fit
  refine (MemFrame.write mem .w64 (a + 8) val (by rw [h8]; simp [X86.Width.bytes]; omega)).mono ?_
  intro y hy; unfold Span at hy; rw [h8] at hy; simp [X86.Width.bytes] at hy
  exact ⟨by omega, by omega⟩

theorem refused_of_not_room_kind {bump limit : Word} {lists : Nat → List Word} {k : ElemKind}
    {n : Nat} (hle : n ≤ k.maxCap) (hno : ¬ AllocRoom bump limit lists k n) :
    Refused bump limit lists k n := by
  unfold Refused; right; refine ⟨hle, ?_⟩
  unfold AllocRoom at hno
  cases hl : lists (allocClass k n) with
  | nil => exact ⟨rfl, Nat.lt_of_not_ge (fun h => hno (Or.inr h))⟩
  | cons a as => exact absurd (Or.inl (by simp [hl])) hno

theorem refused_of_not_can_kind {bump limit : Word} {lists : Nat → List Word} {k : ElemKind}
    {n : Nat} (hno : ¬ (n ≤ k.maxCap ∧ AllocRoom bump limit lists k n)) :
    Refused bump limit lists k n := by
  by_cases hcap : k.maxCap < n
  · exact Or.inl hcap
  · exact refused_of_not_room_kind (by omega) (fun hr => hno ⟨by omega, hr⟩)

theorem listRel_arrElemRel_set {addresses : AddressMap} {k : ElemKind}
    {fs : List RVal} {xs : List Word} {j : Nat} {v : RVal} {w : Word}
    (hrel : ListRel (arrElemRel addresses k) fs xs) (hv : arrElemRel addresses k v w) :
    ListRel (arrElemRel addresses k) (fs.set j v) (xs.set j w) := by
  induction hrel generalizing j with
  | nil => simp; exact .nil
  | cons h0 _ ih =>
    cases j with
    | zero => exact .cons hv (by simpa using ‹_›)
    | succ j' => exact .cons h0 (ih (j := j'))

theorem listRel_arrElemRel_dropLast {addresses : AddressMap} {k : ElemKind}
    {fs : List RVal} {xs : List Word} (hrel : ListRel (arrElemRel addresses k) fs xs) :
    ListRel (arrElemRel addresses k) fs.dropLast xs.dropLast := by
  rw [List.dropLast_eq_take, List.dropLast_eq_take, listRel_len hrel]
  exact listRel_take hrel _

theorem listRel_arrElemRel_append_singleton {addresses : AddressMap} {k : ElemKind}
    {fs : List RVal} {xs : List Word} {v : RVal} {w : Word}
    (hrel : ListRel (arrElemRel addresses k) fs xs) (hv : arrElemRel addresses k v w) :
    ListRel (arrElemRel addresses k) (fs ++ [v]) (xs ++ [w]) :=
  listRel_append hrel (.cons hv .nil)

theorem listRel_arrElemRel_replicate {addresses : AddressMap} {k : ElemKind}
    {v : RVal} {w : Word} (hv : arrElemRel addresses k v w) :
    ∀ n, ListRel (arrElemRel addresses k) (List.replicate n v) (List.replicate n w)
  | 0 => .nil
  | n + 1 => .cons hv (listRel_arrElemRel_replicate hv n)

theorem arrElemRel_of_widen {addresses : AddressMap} {kSrc kDst : ElemKind}
    (hp : WidenPair kSrc kDst) {v : RVal} {x : Word}
    (hr : arrElemRel addresses kSrc v x) :
    arrElemRel addresses kDst v (widenWord kDst x) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact arrElemRel_u32_of_u8 hr
  · exact arrElemRel_boxed_of_packed hr
  · exact arrElemRel_boxed_of_packed hr

theorem listRel_arrElemRel_widen {addresses : AddressMap} {kSrc kDst : ElemKind}
    (hp : WidenPair kSrc kDst) {fs : List RVal} {xs : List Word}
    (hr : ListRel (arrElemRel addresses kSrc) fs xs) :
    ListRel (arrElemRel addresses kDst) fs (xs.map (widenWord kDst)) := by
  induction hr with
  | nil => exact .nil
  | cons h0 _ ih => exact .cons (arrElemRel_of_widen hp h0) ih

theorem WidenPair.src_packed_w {kSrc kDst : ElemKind} (hp : WidenPair kSrc kDst) :
    ∃ pw, kSrc = .packed pw ∧ (pw = .w8 ∨ pw = .w32) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨.w8, rfl, Or.inl rfl⟩
  · exact ⟨.w8, rfl, Or.inl rfl⟩
  · exact ⟨.w32, rfl, Or.inr rfl⟩

theorem WidenPair.dst_supported {kSrc kDst : ElemKind} (hp : WidenPair kSrc kDst) :
    SupportedKind kDst := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem WidenPair.dst_non_u8 {kSrc kDst : ElemKind} (hp : WidenPair kSrc kDst) :
    kDst = .packed .w32 ∨ kDst = .boxed := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

theorem binOp_and_mask {x mask : Word} : BinOp.eval .and .w64 x mask = some (x &&& mask) := by
  simp [BinOp.eval]

theorem binOp_shr1 {x : Word} : BinOp.eval .shr .w64 x (UInt64.ofNat 1) = some (x >>> 1) := by
  simp [BinOp.eval, shiftMask, show ((1 : Word) &&& 63) = 1 from rfl]

/-! ## Section 2: Updating a Live Unique Array Cell In Place (Same Location `l`) -/

/-- Update the body of a unique (`refs = 1`) live array cell at location `l` in place
(`setCell H l (.live 1 .dyn body')`) after modifying memory only within `CellBytes slot.address slot.cls`. -/
theorem UnifiedAllocatorReady.update_live_arr_cell
    {H : Heap} {addresses : AddressMap} {mem mem' : Memory} {external external' : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {l cap' : Nat} {body body' : Body} {slot : Slot} {k' : ElemKind} {xs' : List Word}
    (hc : H.cell? l = some (.live 1 .dyn body))
    (hsm : slot ∈ slots) (hsk : slot.kind = .live l) (ha : addresses l = some slot.address)
    (hk' : SupportedKind k')
    (hctor' : body'.ctor = Fir.arrInfo body'.fields.length) (hne' : 0 < body'.fields.length)
    (hac' : ArrCell mem' slot.address 1 slot.cls cap' k' xs')
    (hrel' : ListRel (arrElemRel addresses k') body'.fields xs')
    (hfr : MemFrame mem mem' (CellBytes slot.address slot.cls))
    (hfl' : ∀ child, .loc child ∈ body'.fields →
      ∃ cr cb, (setCell H l (.live 1 .dyn body')).cell? child = some (.live cr .dyn cb))
    (hbal' : Balance (setCell H l (.live 1 .dyn body')) external' []) :
    UnifiedAllocatorReady (setCell H l (.live 1 .dyn body')) addresses mem' external'
      context base bump limit slots lists ∧
    mem'.readable = mem.readable ∧ mem'.writable = mem.writable := by
  have hlLt : l < H.size := Own.Proof.cell?_some hc
  have hslotV := h.idle.slot_valid slot hsm
  have hcb := h.idle.context_before
  have hcl := h.idle.context_lower
  have hcf := h.idle.context_fit
  have hbd := h.idle.bounds
  have hprot : Gen.ProtectedFrame mem mem' context base bump :=
    ⟨hfr.readable, hfr.writable, fun a ha' _ => hfr.bytes a (fun hc' => by
      unfold CellBytes at hc'; rcases ha' with ha' | ha' <;> omega)⟩
  have hdisjOther : ∀ s ∈ slots, s.address ≠ slot.address →
      ∀ x, s.address.toNat ≤ x → x < s.address.toNat + classBytes s.cls →
        ¬ CellBytes slot.address slot.cls x := by
    intro s hs hne x hx1 hx2 hcb'
    unfold CellBytes at hcb'
    rcases h.idle.slot_disjoint_of_ne hs hsm hne with hd | hd <;> omega
  have hfreeOut : ∀ s ∈ slots, s.kind = .free →
      ∀ x, s.address.toNat ≤ x → x < s.address.toNat + 8 → ¬ CellBytes slot.address slot.cls x := by
    intro s hs hfk x hx1 hx2
    have hne : s.address ≠ slot.address := fun heq => by
      have hsEq := h.idle.slot_unique_by_address hs hsm heq
      subst hsEq; rw [hfk] at hsk; cases hsk
    have h8 := h.idle.slot_bytes_pos hs
    exact hdisjOther s hs hne x hx1 (by omega)
  have hidle' : UnifiedReleaseInvariant (setCell H l (.live 1 .dyn body')) addresses mem'
      external' none [] context base bump limit slots lists := {
    balance := hbal'
    fields_live := fun loc r b child hcl' hm => by
      rw [Own.Rc.setCell_cell H l _ hlLt loc] at hcl'
      by_cases hloc : l = loc
      · subst hloc
        simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcl'
        rcases hcl' with ⟨_, _, rfl⟩
        exact hfl' child hm
      · simp only [hloc, ↓reduceIte] at hcl'
        obtain ⟨cr, cb, hch⟩ := h.idle.fields_live loc r b child hcl' hm
        by_cases hchL : l = child
        · subst hchL; exact ⟨1, body', by simp [Own.Rc.setCell_cell H l _ hlLt l]⟩
        · exact ⟨cr, cb, by rw [Own.Rc.setCell_cell H l _ hlLt child, ite_eq_right hchL]; exact hch⟩
    bounds := h.idle.bounds
    slot_valid := h.idle.slot_valid
    slot_disjoint := h.idle.slot_disjoint
    slot_accounted := h.idle.slot_accounted
    slot_live := fun s hs loc hlk => by
      by_cases hloc : l = loc
      · subst hloc
        obtain ⟨_, _, _, ha0, _⟩ := h.idle.slot_live s hs l hlk
        have hsEq := h.idle.slot_unique_by_address hs hsm (Option.some.inj (ha0.symm.trans ha))
        subst hsEq
        exact ⟨1, body', by simp [Own.Rc.setCell_cell H l _ hlLt l], ha,
          .arr hctor' hne' k' hk' cap' xs' hac' hrel'⟩
      · obtain ⟨r, b, hcl0, ha0, hcell0⟩ := h.idle.slot_live s hs loc hlk
        have hneA : s.address ≠ slot.address := fun heq => by
          have hsEq := h.idle.slot_unique_by_address hs hsm heq
          subst hsEq; rw [hlk] at hsk; cases hsk; exact hloc rfl
        exact ⟨r, b, by rw [Own.Rc.setCell_cell H l _ hlLt loc, ite_eq_right hloc]; exact hcl0,
          ha0, hcell0.frame hfr (hdisjOther s hs hneA)⟩
    placed := fun loc r m b hcl' => by
      rw [Own.Rc.setCell_cell H l _ hlLt loc] at hcl'
      by_cases hloc : l = loc
      · subst hloc
        simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcl'
        exact ⟨hcl'.2.1.symm, slot, hsm, hsk⟩
      · simp only [hloc, ↓reduceIte] at hcl'
        exact h.idle.placed loc r m b hcl'
    context_lower := h.idle.context_lower
    context_fit := h.idle.context_fit
    context_before := h.idle.context_before
    free_heads := h.idle.freeHeads_frame hfr (fun x hx1 hx2 hcb' => by
      unfold CellBytes at hcb'; omega)
    head_writable := fun cls hc1 hc2 j hj => by
      rw [hfr.writable]; exact h.idle.head_writable cls hc1 hc2 j hj
    free_chains := h.idle.freeChains_frame hfr hfreeOut
    free_distinct := h.idle.free_distinct
    free_placed := h.idle.free_placed
    slot_pending := fun s hs k suf pred hpk => by
      obtain ⟨_, _, _, hnil, _⟩ := (h.idle.pending_exact s hs k suf pred).mp hpk; simp at hnil
    cursors := by trivial
    cursor_distinct := h.idle.cursor_distinct
    cursors_placed := h.idle.cursors_placed
    pending_exact := h.idle.pending_exact
    free_exact := h.idle.free_exact
  }
  exact ⟨h.after_protected hprot hidle', hfr.readable, hfr.writable⟩

/-! ## Section 3: Pure-Heap Equality Lemmas for Packed Promotion (`set` & `push`) -/

private theorem dropAll_nil_eq (H : Heap) : dropAll H [] = some H := by
  unfold dropAll; rfl

private theorem dropAll_arrBody_noLoc {H : Heap} {fs : List RVal}
    (hnl : ∀ u ∈ fs, ∀ ch, u ≠ .loc ch) : dropAll H fs = some H := by
  induction fs with
  | nil => exact dropAll_nil_eq H
  | cons u us ih =>
    rw [dropAll_nonloc_cons (hnl u List.mem_cons_self)]
    exact ih (fun v hv => hnl v (List.mem_cons_of_mem _ hv))

private theorem dropAll_loc_unique_noLoc {H : Heap} {l : Nat} {body : Body}
    (hc : H.cell? l = some (.live 1 .dyn body))
    (hnl : ∀ u ∈ body.fields, ∀ ch, u ≠ .loc ch) :
    dropAll H [.loc l] = some (setCell H l .dead) := by
  rw [dropAll]
  have hrel : releaseOne H (.loc l) [] = some (setCell H l .dead, body.fields ++ []) := by
    simp [releaseOne, hc]
  rw [hrel]; dsimp only
  rw [List.append_nil]
  exact dropAll_arrBody_noLoc hnl

private theorem dropAll_loc_shared {H : Heap} {l refs : Nat} {body : Body}
    (hc : H.cell? l = some (.live refs .dyn body)) (hsh : 1 < refs) :
    dropAll H [.loc l] = some (setCell H l (.live (refs - 1) .dyn body)) := by
  obtain ⟨r, rfl⟩ : ∃ r, refs = r + 2 := ⟨refs - 2, by omega⟩
  rw [dropAll]
  have hrel : releaseOne H (.loc l) [] = some (setCell H l (.live (r + 1) .dyn body), []) := by
    simp [releaseOne, hc]
  rw [hrel]; dsimp only
  simpa using dropAll_nil_eq (setCell H l (.live (r + 1) .dyn body))

private theorem setCell_size (H : Heap) (l : Nat) (c : Cell) :
    (setCell H l c).size = H.size := by
  simp [setCell, Own.Heap.size]

private theorem setCell_cell_eq (H : Heap) (l : Nat) (c : Cell) (hl : l < H.size) (i : Nat) :
    (setCell H l c).cell? i = if l = i then some c else H.cell? i :=
  Own.Rc.setCell_cell H l c hl i

private theorem setCell_alloc_self (H : Heap) (b1 b2 : Body) :
    setCell (H.alloc .rc b1).2 H.size (.live 1 .dyn b2) = (H.alloc .rc b2).2 := by
  apply heap_ext
  · rw [setCell_size, Own.Proof.alloc_size, Own.Proof.alloc_size]
  · intro i
    have hlt : H.size < (H.alloc .rc b1).2.size := by rw [Own.Proof.alloc_size]; omega
    rw [setCell_cell_eq _ _ _ hlt i]
    by_cases hi : H.size = i
    · subst hi; simp only [↓reduceIte]; exact (Own.Proof.alloc_cell .rc H b2).symm
    · simp only [hi, ↓reduceIte]
      by_cases hilt : i < H.size
      · rw [(Own.Proof.Ext.alloc .rc H b1).2 i hilt, (Own.Proof.Ext.alloc .rc H b2).2 i hilt]
      · rw [alloc_cell_none (by omega), alloc_cell_none (by omega)]

private theorem setCell_comm {H : Heap} {l1 l2 : Nat} (hl1 : l1 < H.size) (hl2 : l2 < H.size)
    {c1 c2 : Cell} (hne : l1 ≠ l2) :
    setCell (setCell H l1 c1) l2 c2 = setCell (setCell H l2 c2) l1 c1 := by
  apply heap_ext
  · simp [setCell_size]
  · intro i
    rw [setCell_cell_eq _ _ _ (by rw [setCell_size]; exact hl2),
      setCell_cell_eq _ _ _ hl1,
      setCell_cell_eq _ _ _ (by rw [setCell_size]; exact hl1),
      setCell_cell_eq _ _ _ hl2]
    by_cases h1 : l1 = i
    · subst h1; simp [Ne.symm hne]
    · by_cases h2 : l2 = i
      · subst h2; simp [h1]
      · simp [h1, h2]

private theorem setCell_alloc_old {H : Heap} {l : Nat} (hl : l < H.size) (c : Cell) (b : Body) :
    setCell (H.alloc .rc b).2 l c = ((setCell H l c).alloc .rc b).2 := by
  apply heap_ext
  · rw [setCell_size, Own.Proof.alloc_size, Own.Proof.alloc_size, setCell_size]
  · intro i
    have hlA : l < (H.alloc .rc b).2.size := by rw [Own.Proof.alloc_size]; omega
    rw [setCell_cell_eq _ _ _ hlA i]
    by_cases hil : l = i
    · subst hil; simp only [↓reduceIte]
      rw [(Own.Proof.Ext.alloc .rc (setCell H l c) b).2 l (by rw [setCell_size]; exact hl),
        setCell_cell_eq _ _ _ hl l]; simp
    · simp only [hil, ↓reduceIte]
      by_cases hiH : i = H.size
      · subst hiH
        rw [Own.Proof.alloc_cell .rc H b, show H.size = (setCell H l c).size from (setCell_size H l c).symm,
          Own.Proof.alloc_cell .rc (setCell H l c) b]
      · by_cases hilt : i < H.size
        · rw [(Own.Proof.Ext.alloc .rc H b).2 i hilt,
            (Own.Proof.Ext.alloc .rc (setCell H l c) b).2 i (by rw [setCell_size]; exact hilt),
            setCell_cell_eq _ _ _ hl i, ite_eq_right hil]
        · rw [alloc_cell_none (by omega), alloc_cell_none (by rw [setCell_size]; omega)]

private theorem incList_set_noLoc {H : Heap} {fs : List RVal} {idx : Nat} {v : RVal}
    (hnl : ∀ u ∈ fs, ∀ ch, u ≠ .loc ch) (hlt : idx < fs.length) :
    Own.Plain.incList H (fs.set idx v) = Own.Rc.inc H v 1 := by
  induction fs generalizing idx with
  | nil => cases hlt
  | cons u us ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, Own.Plain.incList]
      cases hinc : Own.Rc.inc H v 1 with
      | none => rfl
      | some H1 =>
        dsimp only [bind, Option.bind]
        have hrest : ∀ {H0 : Heap} {ws : List RVal}, (∀ w ∈ ws, ∀ ch, w ≠ .loc ch) →
            Own.Plain.incList H0 ws = some H0 := by
          intro H0 ws hw
          induction ws with
          | nil => rfl
          | cons w ws' ih' =>
            simp only [Own.Plain.incList]
            have h1 : Own.Rc.inc H0 w 1 = some H0 := by
              cases hw0 : w with
              | loc ch => exact absurd hw0 (hw w List.mem_cons_self ch)
              | lit _ | ctor0 _ | erased => rfl
            rw [h1]; exact ih' (fun y hy => hw y (List.mem_cons_of_mem _ hy))
        exact hrest (fun y hy => hnl y (List.mem_cons_of_mem _ hy))
    | succ j =>
      simp only [List.set_cons_succ, Own.Plain.incList]
      have hu : Own.Rc.inc H u 1 = some H := by
        cases hu0 : u with
        | loc ch => exact absurd hu0 (hnl u List.mem_cons_self ch)
        | lit _ | ctor0 _ | erased => rfl
      rw [hu]; exact ih (fun y hy => hnl y (List.mem_cons_of_mem _ hy)) (by simpa using hlt)

private theorem incList_append_noLoc {H : Heap} {fs : List RVal} {v : RVal}
    (hnl : ∀ u ∈ fs, ∀ ch, u ≠ .loc ch) :
    Own.Plain.incList H (fs ++ [v]) = Own.Rc.inc H v 1 := by
  induction fs with
  | nil =>
    simp only [List.nil_append, Own.Plain.incList]
    cases Own.Rc.inc H v 1 <;> rfl
  | cons u us ih =>
    simp only [List.cons_append, Own.Plain.incList]
    have hu : Own.Rc.inc H u 1 = some H := by
      cases hu0 : u with
      | loc ch => exact absurd hu0 (hnl u List.mem_cons_self ch)
      | lit _ | ctor0 _ | erased => rfl
    rw [hu]; exact ih (fun y hy => hnl y (List.mem_cons_of_mem _ hy))

private theorem inc_drop_cancel_shared {H : Heap} (hHok : HeapOk H) {l refs : Nat} {body : Body}
    (hc : H.cell? l = some (.live refs .dyn body)) (hsh : 1 < refs)
    {v : RVal} {H1 : Heap} (hinc : Own.Rc.inc H v 1 = some H1)
    {b : Body} :
    dropAll (H1.alloc .rc b).2 [.loc l, v] =
      some (setCell (H.alloc .rc b).2 l (.live (refs - 1) .dyn body)) := by
  have hlLt : l < H.size := Own.Proof.cell?_some hc
  have hlA : l < (H.alloc .rc b).2.size := by rw [Own.Proof.alloc_size]; omega
  obtain ⟨r, rfl⟩ : ∃ r, refs = r + 2 := ⟨refs - 2, by omega⟩
  cases v with
  | lit lit =>
    cases hinc
    have hcA : (H.alloc .rc b).2.cell? l = some (.live (r + 2) .dyn body) := by
      rw [(Own.Proof.Ext.alloc .rc H b).2 l hlLt]; exact hc
    rw [dropAll]
    have hrel : releaseOne (H.alloc .rc b).2 (.loc l) [.lit lit] =
        some (setCell (H.alloc .rc b).2 l (.live (r + 1) .dyn body), [.lit lit]) := by
      simp [releaseOne, hcA]
    rw [hrel]; dsimp only
    rw [dropAll_nonloc (fun _ hc' => by cases hc')]; rfl
  | ctor0 c =>
    cases hinc
    have hcA : (H.alloc .rc b).2.cell? l = some (.live (r + 2) .dyn body) := by
      rw [(Own.Proof.Ext.alloc .rc H b).2 l hlLt]; exact hc
    rw [dropAll]
    have hrel : releaseOne (H.alloc .rc b).2 (.loc l) [.ctor0 c] =
        some (setCell (H.alloc .rc b).2 l (.live (r + 1) .dyn body), [.ctor0 c]) := by
      simp [releaseOne, hcA]
    rw [hrel]; dsimp only
    rw [dropAll_nonloc (fun _ hc' => by cases hc')]; rfl
  | erased =>
    cases hinc
    have hcA : (H.alloc .rc b).2.cell? l = some (.live (r + 2) .dyn body) := by
      rw [(Own.Proof.Ext.alloc .rc H b).2 l hlLt]; exact hc
    rw [dropAll]
    have hrel : releaseOne (H.alloc .rc b).2 (.loc l) [.erased] =
        some (setCell (H.alloc .rc b).2 l (.live (r + 1) .dyn body), [.erased]) := by
      simp [releaseOne, hcA]
    rw [hrel]; dsimp only
    rw [dropAll_nonloc (fun _ hc' => by cases hc')]; rfl
  | loc ch =>
    cases hcCh : H.cell? ch with
    | none => simp [Own.Rc.inc, Own.Rc.changeCount, hcCh] at hinc
    | some c =>
      cases c with
      | dead => simp [Own.Rc.inc, Own.Rc.changeCount, hcCh] at hinc
      | live cr cm cb =>
        cases cm with
        | static =>
          simp only [Own.Rc.inc, Own.Rc.changeCount, hcCh, Option.some.injEq] at hinc
          subst hinc
          have hchLt : ch < H.size := Own.Proof.cell?_some hcCh
          have hne : l ≠ ch := fun hEq => by subst hEq; rw [hc] at hcCh; cases hcCh
          have hcA : (H.alloc .rc b).2.cell? l = some (.live (r + 2) .dyn body) := by
            rw [(Own.Proof.Ext.alloc .rc H b).2 l hlLt]; exact hc
          have hcSt : (setCell (H.alloc .rc b).2 l (.live (r + 1) .dyn body)).cell? ch =
              some (.live cr .static cb) := by
            rw [setCell_cell_eq _ _ _ hlA ch, ite_eq_right hne,
              (Own.Proof.Ext.alloc .rc H b).2 ch hchLt]; exact hcCh
          rw [dropAll]
          have hrel1 : releaseOne (H.alloc .rc b).2 (.loc l) [.loc ch] =
              some (setCell (H.alloc .rc b).2 l (.live (r + 1) .dyn body), [.loc ch]) := by
            simp [releaseOne, hcA]
          rw [hrel1]; dsimp only
          rw [dropAll]
          have hrel2 : releaseOne (setCell (H.alloc .rc b).2 l (.live (r + 1) .dyn body)) (.loc ch) [] =
              some (setCell (H.alloc .rc b).2 l (.live (r + 1) .dyn body), []) := by
            simp [releaseOne, hcSt]
          rw [hrel2]; dsimp only
          simpa using dropAll_nil_eq (setCell (H.alloc .rc b).2 l (.live (r + 1) .dyn body))
        | dyn =>
          have hchLt : ch < H.size := Own.Proof.cell?_some hcCh
          have hchA : ch < (H.alloc .rc b).2.size := by rw [Own.Proof.alloc_size]; omega
          have hcrPos : 0 < cr := (hHok ch cr .dyn cb hcCh).2.1
          obtain ⟨k0, rfl⟩ : ∃ k0, cr = k0 + 1 := ⟨cr - 1, by omega⟩
          simp only [Own.Rc.inc, Own.Rc.changeCount, hcCh] at hinc
          have hH1 : H1 = setCell H ch (.live (k0 + 2) .dyn cb) := by
            have := Option.some.inj hinc; simpa [Nat.add_assoc] using this.symm
          subst hH1
          rw [← setCell_alloc_old hchLt]
          by_cases hsame : ch = l
          · subst hsame
            rw [hc] at hcCh; cases hcCh
            have hc1 : (setCell (H.alloc .rc b).2 ch (.live (r + 3) .dyn body)).cell? ch =
                some (.live (r + 3) .dyn body) := by
              rw [setCell_cell_eq _ _ _ hlA ch]; simp
            have hset2 : setCell (setCell (H.alloc .rc b).2 ch (.live (r + 3) .dyn body)) ch
                (.live (r + 2) .dyn body) = (H.alloc .rc b).2 := by
              apply heap_ext
              · simp [setCell_size]
              · intro i
                rw [setCell_cell_eq _ _ _ (by rw [setCell_size]; exact hlA),
                  setCell_cell_eq _ _ _ hlA]
                by_cases hi : ch = i
                · subst hi; simp [(Own.Proof.Ext.alloc .rc H b).2 ch hlLt, hc]
                · simp [hi]
            have hc2 : (H.alloc .rc b).2.cell? ch = some (.live (r + 2) .dyn body) := by
              rw [(Own.Proof.Ext.alloc .rc H b).2 ch hlLt]; exact hc
            rw [dropAll]
            have hrel1 : releaseOne (setCell (H.alloc .rc b).2 ch (.live (r + 3) .dyn body))
                (.loc ch) [.loc ch] = some ((H.alloc .rc b).2, [.loc ch]) := by
              simp [releaseOne, hc1, hset2]
            rw [hrel1]; dsimp only
            rw [dropAll_loc_shared hc2 (by omega)]
          · have hc1 : (setCell (H.alloc .rc b).2 ch (.live (k0 + 2) .dyn cb)).cell? l =
                some (.live (r + 2) .dyn body) := by
              rw [setCell_cell_eq _ _ _ hchA l, ite_eq_right hsame,
                (Own.Proof.Ext.alloc .rc H b).2 l hlLt]; exact hc
            have hc2 : (setCell (setCell (H.alloc .rc b).2 ch (.live (k0 + 2) .dyn cb)) l
                (.live (r + 1) .dyn body)).cell? ch = some (.live (k0 + 2) .dyn cb) := by
              rw [setCell_cell_eq _ _ _ (by rw [setCell_size]; exact hlA) ch,
                ite_eq_right (Ne.symm hsame), setCell_cell_eq _ _ _ hchA ch]; simp
            have hcancel : setCell (setCell (setCell (H.alloc .rc b).2 ch (.live (k0 + 2) .dyn cb)) l
                (.live (r + 1) .dyn body)) ch (.live (k0 + 1) .dyn cb) =
                setCell (H.alloc .rc b).2 l (.live (r + 1) .dyn body) := by
              apply heap_ext
              · simp [setCell_size]
              · intro i
                rw [setCell_cell_eq _ _ _ (by simp [setCell_size]; exact hchA),
                  setCell_cell_eq _ _ _ (by rw [setCell_size]; exact hlA),
                  setCell_cell_eq _ _ _ hchA,
                  setCell_cell_eq _ _ _ hlA]
                by_cases hic : ch = i
                · subst hic; simp [Ne.symm hsame, (Own.Proof.Ext.alloc .rc H b).2 ch hchLt, hcCh]
                · by_cases hil : l = i
                  · subst hil; simp [hic]
                  · simp [hic, hil]
            rw [dropAll]
            have hrel1 : releaseOne (setCell (H.alloc .rc b).2 ch (.live (k0 + 2) .dyn cb))
                (.loc l) [.loc ch] =
                some (setCell (setCell (H.alloc .rc b).2 ch (.live (k0 + 2) .dyn cb)) l
                  (.live (r + 1) .dyn body), [.loc ch]) := by
              simp [releaseOne, hc1]
            rw [hrel1]; dsimp only
            rw [dropAll_loc_shared hc2 (by omega)]
            simpa [show k0 + 2 - 1 = k0 + 1 by omega, show r + 2 - 1 = r + 1 by omega] using
              congrArg some hcancel

/-- Unified heap identity for promoting a packed array on `set` (both `refs = 1` and `refs > 1`):
if `H₂` is `dropAll (H.alloc .rc bodyA).2 [.loc l]`, then the post-heap of `placeArr` is
`setCell H₂ H.size (.live 1 .dyn (arrBody (bodyA.fields.set idx v)))`! -/
theorem set_promote_heap_eq {H H' H₂ : Heap} (hHok : HeapOk H)
    {l refs idx : Nat} {bodyA : Body} {v res : RVal}
    (hcA : H.cell? l = some (.live refs .dyn bodyA))
    (hnl : ∀ u ∈ bodyA.fields, ∀ ch, u ≠ .loc ch)
    (hlt : idx < bodyA.fields.length)
    (hdrop2 : dropAll (H.alloc .rc bodyA).2 [.loc l] = some H₂)
    (hplace : Own.Plain.placeArr H .set [.loc l, .lit (.nat idx), v] (bodyA.fields.set idx v) =
      .ok (res, H')) :
    res = .loc H.size ∧
    H' = setCell H₂ H.size (.live 1 .dyn (Own.Plain.arrBody (bodyA.fields.set idx v))) := by
  have hlLt : l < H.size := Own.Proof.cell?_some hcA
  have hposR : 0 < refs := (hHok l refs .dyn bodyA hcA).2.1
  let us := bodyA.fields.set idx v
  have husNe : 0 < us.length := by simp [us]; omega
  obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := us) (by intro e; simp [e] at husNe)
  have hcAlloc : (H.alloc .rc bodyA).2.cell? l = some (.live refs .dyn bodyA) := by
    rw [(Own.Proof.Ext.alloc .rc H bodyA).2 l hlLt]; exact hcA
  have hlA : l < (H.alloc .rc bodyA).2.size := by rw [Own.Proof.alloc_size]; omega
  have hszA : H.size < (H.alloc .rc bodyA).2.size := by rw [Own.Proof.alloc_size]; omega
  by_cases huniq : refs = 1
  · subst huniq
    have hH2eq : H₂ = setCell (H.alloc .rc bodyA).2 l .dead :=
      Option.some.inj (hdrop2.symm.trans (dropAll_loc_unique_noLoc hcAlloc hnl))
    have hinp : Own.Plain.inPlace H .set [.loc l, .lit (.nat idx), v] = some (l, [bodyA.fields[idx]]) := by
      simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, List.getElem?_eq_getElem hlt]
    have hp1 : Own.Plain.placeInPlace H us l [bodyA.fields[idx]] = .ok (res, H') := by
      have h1 : Own.Plain.placeArr H .set [.loc l, .lit (.nat idx), v] us = .ok (res, H') := hplace
      rw [husEq] at h1
      simpa [Own.Plain.placeArr, ← husEq, hinp] using h1
    unfold Own.Plain.placeInPlace at hp1
    cases hre : reuseCell H l (Own.Plain.arrBody us) with
    | none => simp [hre] at hp1
    | some p =>
      rcases p with ⟨r1, H1⟩
      obtain ⟨rfl, hH1eq⟩ := Own.Rc.reuseCell_of_some hcA hre
      simp only [hre] at hp1
      rw [dropAll_nonloc (hnl _ (List.getElem_mem hlt))] at hp1
      simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hp1
      obtain ⟨rfl, rfl⟩ := hp1
      refine ⟨rfl, ?_⟩
      rw [hH1eq, hH2eq, setCell_comm hlA hszA (Nat.ne_of_lt hlLt), setCell_alloc_self, setCell_alloc_old hlLt]
      rfl
  · have hsh : 1 < refs := by omega
    have hH2eq : H₂ = setCell (H.alloc .rc bodyA).2 l (.live (refs - 1) .dyn bodyA) :=
      Option.some.inj (hdrop2.symm.trans (dropAll_loc_shared hcAlloc hsh))
    have hinp : Own.Plain.inPlace H .set [.loc l, .lit (.nat idx), v] = none := by
      simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, huniq]
    have hp1 : Own.Plain.placeCopy H .set [.loc l, .lit (.nat idx), v] us = .ok (res, H') := by
      have h1 : Own.Plain.placeArr H .set [.loc l, .lit (.nat idx), v] us = .ok (res, H') := hplace
      rw [husEq] at h1
      simpa [Own.Plain.placeArr, ← husEq, hinp] using h1
    unfold Own.Plain.placeCopy at hp1
    rw [incList_set_noLoc hnl hlt] at hp1
    cases hinc : Own.Rc.inc H v 1 with
    | none => simp [hinc] at hp1
    | some H1 =>
      obtain ⟨hsz1, _⟩ := inc1_cell_exact hinc hHok
      simp only [hinc, Own.Plain.consumedVals, Own.Plain.arrSig] at hp1
      rw [inc_drop_cancel_shared hHok hcA hsh hinc] at hp1
      simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hp1
      obtain ⟨rfl, rfl⟩ := hp1
      refine ⟨by simp only [Own.Heap.alloc]; exact congrArg RVal.loc hsz1, ?_⟩
      rw [hH2eq, setCell_comm hlA hszA (Nat.ne_of_lt hlLt), setCell_alloc_self]

/-- Unified heap identity for promoting a packed array on `push` (both `refs = 1` and `refs > 1`). -/
theorem push_promote_heap_eq {H H' H₂ : Heap} (hHok : HeapOk H)
    {l refs : Nat} {bodyA : Body} {v res : RVal}
    (hcA : H.cell? l = some (.live refs .dyn bodyA))
    (hnl : ∀ u ∈ bodyA.fields, ∀ ch, u ≠ .loc ch)
    (hdrop2 : dropAll (H.alloc .rc bodyA).2 [.loc l] = some H₂)
    (hplace : Own.Plain.placeArr H .push [.loc l, v] (bodyA.fields ++ [v]) = .ok (res, H')) :
    res = .loc H.size ∧
    H' = setCell H₂ H.size (.live 1 .dyn (Own.Plain.arrBody (bodyA.fields ++ [v]))) := by
  have hlLt : l < H.size := Own.Proof.cell?_some hcA
  have hposR : 0 < refs := (hHok l refs .dyn bodyA hcA).2.1
  let us := bodyA.fields ++ [v]
  have husNe : 0 < us.length := by simp [us]
  obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := us) (by intro e; simp [e] at husNe)
  have hcAlloc : (H.alloc .rc bodyA).2.cell? l = some (.live refs .dyn bodyA) := by
    rw [(Own.Proof.Ext.alloc .rc H bodyA).2 l hlLt]; exact hcA
  have hlA : l < (H.alloc .rc bodyA).2.size := by rw [Own.Proof.alloc_size]; omega
  have hszA : H.size < (H.alloc .rc bodyA).2.size := by rw [Own.Proof.alloc_size]; omega
  by_cases huniq : refs = 1
  · subst huniq
    have hH2eq : H₂ = setCell (H.alloc .rc bodyA).2 l .dead :=
      Option.some.inj (hdrop2.symm.trans (dropAll_loc_unique_noLoc hcAlloc hnl))
    have hinp : Own.Plain.inPlace H .push [.loc l, v] = some (l, []) := by
      simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA]
    have hp1 : Own.Plain.placeInPlace H us l [] = .ok (res, H') := by
      have h1 : Own.Plain.placeArr H .push [.loc l, v] us = .ok (res, H') := hplace
      rw [husEq] at h1
      simpa [Own.Plain.placeArr, ← husEq, hinp] using h1
    unfold Own.Plain.placeInPlace at hp1
    cases hre : reuseCell H l (Own.Plain.arrBody us) with
    | none => simp [hre] at hp1
    | some p =>
      rcases p with ⟨r1, H1⟩
      obtain ⟨rfl, hH1eq⟩ := Own.Rc.reuseCell_of_some hcA hre
      simp only [hre, dropAll_nil_eq, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
        Prod.mk.injEq] at hp1
      obtain ⟨rfl, rfl⟩ := hp1
      refine ⟨rfl, ?_⟩
      rw [hH1eq, hH2eq, setCell_comm hlA hszA (Nat.ne_of_lt hlLt), setCell_alloc_self, setCell_alloc_old hlLt]
      rfl
  · have hsh : 1 < refs := by omega
    have hH2eq : H₂ = setCell (H.alloc .rc bodyA).2 l (.live (refs - 1) .dyn bodyA) :=
      Option.some.inj (hdrop2.symm.trans (dropAll_loc_shared hcAlloc hsh))
    have hinp : Own.Plain.inPlace H .push [.loc l, v] = none := by
      simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, huniq]
    have hp1 : Own.Plain.placeCopy H .push [.loc l, v] us = .ok (res, H') := by
      have h1 : Own.Plain.placeArr H .push [.loc l, v] us = .ok (res, H') := hplace
      rw [husEq] at h1
      simpa [Own.Plain.placeArr, ← husEq, hinp] using h1
    unfold Own.Plain.placeCopy at hp1
    rw [incList_append_noLoc hnl] at hp1
    cases hinc : Own.Rc.inc H v 1 with
    | none => simp [hinc] at hp1
    | some H1 =>
      obtain ⟨hsz1, _⟩ := inc1_cell_exact hinc hHok
      simp only [hinc, Own.Plain.consumedVals, Own.Plain.arrSig] at hp1
      rw [inc_drop_cancel_shared hHok hcA hsh hinc] at hp1
      simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hp1
      obtain ⟨rfl, rfl⟩ := hp1
      refine ⟨by simp only [Own.Heap.alloc]; exact congrArg RVal.loc hsz1, ?_⟩
      rw [hH2eq, setCell_comm hlA hszA (Nat.ne_of_lt hlLt), setCell_alloc_self]

/-! ## Section 4: Balance & Fields-Live Helpers for Promotion -/

theorem promote_balance_post {H H₂ : Heap} {external : Nat → Nat} (hHok : HeapOk H)
    {l refs : Nat} {bodyA : Body} {v : RVal} {us : List RVal}
    (hcA : H.cell? l = some (.live refs .dyn bodyA))
    (hdrop2 : dropAll (H.alloc .rc bodyA).2 [.loc l] = some H₂)
    (hbal2 : Balance H₂ (fun k => external k + refsIn k [.loc H.size] - refsIn k [.loc l]) [])
    (hnl : ∀ u ∈ bodyA.fields, ∀ ch, u ≠ .loc ch)
    (hrefsUs : ∀ k, refsIn k us = refsIn k [v])
    (hcons : ∀ k, refsIn k [.loc l, v] ≤ external k)
    (hvBnd : Own.Plain.Bounded H.size v)
    (hc2Sz : H₂.cell? H.size = some (.live 1 .dyn bodyA))
    (hsz2 : H₂.size = H.size + 1)
    {ext' : Nat → Nat}
    (hext' : ∀ k, ext' k = external k - refsIn k [.loc l, v] + refsIn k [.loc H.size]) :
    Balance (setCell H₂ H.size (.live 1 .dyn (Own.Plain.arrBody us))) ext' [] := by
  have hlLt : l < H.size := Own.Proof.cell?_some hcA
  have hposR : 0 < refs := (hHok l refs .dyn bodyA hcA).2.1
  have hcAlloc : (H.alloc .rc bodyA).2.cell? l = some (.live refs .dyn bodyA) := by
    rw [(Own.Proof.Ext.alloc .rc H bodyA).2 l hlLt]; exact hcA
  have hlA : l < (H.alloc .rc bodyA).2.size := by rw [Own.Proof.alloc_size]; omega
  have hszA : H.size < (H.alloc .rc bodyA).2.size := by rw [Own.Proof.alloc_size]; omega
  have hedge : ∀ k, edgeCount (setCell H₂ H.size (.live 1 .dyn (Own.Plain.arrBody us))) k =
      edgeCount H₂ k + refsIn k us := by
    intro k
    have hrfA : refsIn k bodyA.fields = 0 :=
      Own.Plain.refsIn_zero_of_avoid (fun u hu => hnl u hu k)
    by_cases huniq : refs = 1
    · subst huniq
      have hH2 := Option.some.inj (hdrop2.symm.trans (dropAll_loc_unique_noLoc hcAlloc hnl))
      rw [hH2, setCell_comm hlA hszA (Nat.ne_of_lt hlLt), setCell_alloc_self, setCell_alloc_old hlLt,
        setCell_alloc_old hlLt, Own.Rc.edgeCount_alloc, Own.Rc.edgeCount_alloc, hrfA, Nat.add_zero]
      rfl
    · have hH2 := Option.some.inj (hdrop2.symm.trans (dropAll_loc_shared hcAlloc (by omega)))
      rw [hH2, setCell_comm hlA hszA (Nat.ne_of_lt hlLt), setCell_alloc_self, setCell_alloc_old hlLt,
        setCell_alloc_old hlLt, Own.Rc.edgeCount_alloc, Own.Rc.edgeCount_alloc, hrfA, Nat.add_zero]
      rfl
  intro k
  have hb2 := hbal2 k
  simp only [refsIn, Nat.add_zero] at hb2 ⊢
  have hszLt : H.size < H₂.size := by omega
  have hdyn : dynCount (setCell H₂ H.size (.live 1 .dyn (Own.Plain.arrBody us))) k = dynCount H₂ k := by
    unfold dynCount
    rw [setCell_cell_eq H₂ H.size _ hszLt k]
    by_cases hk : H.size = k
    · subst hk; simp [hc2Sz]
    · simp [hk]
  rw [hdyn, hedge k, hrefsUs k, hext' k]
  have hhc := hcons k
  have hconsSplit : refsIn k [.loc l, v] = refsIn k [.loc l] + refsIn k [v] := by simp [refsIn]
  have hrvSz : H.size = k → refsIn k [v] = 0 := by
    intro hEq; subst hEq
    apply Own.Plain.refsIn_zero_of_avoid
    intro u hu heq; simp only [List.mem_singleton] at hu; rw [hu] at heq
    have := hvBnd; rw [heq] at this; exact Nat.lt_irrefl _ this
  have hrlEq : refsIn k [.loc l] = if RVal.loc l = RVal.loc k then 1 else 0 := by simp [refsIn]
  have hrsEq : refsIn k [.loc H.size] = if RVal.loc H.size = RVal.loc k then 1 else 0 := by simp [refsIn]
  rw [hconsSplit, hrlEq] at hhc ⊢
  rw [hrsEq]
  by_cases hk : H.size = k
  · have hrL0 : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; omega
    have hrS1 : RVal.loc H.size = RVal.loc k := by rw [hk]
    rw [hrvSz hk] at hhc ⊢
    simp only [hrL0, hrS1, ↓reduceIte] at hb2 hhc ⊢; omega
  · have hrS0 : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
    simp only [hrS0, ↓reduceIte] at hb2 ⊢; omega

theorem promote_fields_live_post {H H₂ : Heap} {external : Nat → Nat} (hHok : HeapOk H)
    {l refs : Nat} {bodyA : Body} {v : RVal} {us : List RVal}
    (hcA : H.cell? l = some (.live refs .dyn bodyA))
    (hnl : ∀ u ∈ bodyA.fields, ∀ ch, u ≠ .loc ch)
    (husMem : ∀ u ∈ us, u ∈ bodyA.fields ∨ u = v)
    (hdupV : CanDup H v)
    (hcons : ∀ k, refsIn k [.loc l, v] ≤ external k)
    (hbal0 : Balance H external [])
    (hdrop2 : dropAll (H.alloc .rc bodyA).2 [.loc l] = some H₂) :
    ∀ child, .loc child ∈ us →
      ∃ cr cb, (setCell H₂ H.size (.live 1 .dyn (Own.Plain.arrBody us))).cell? child =
        some (.live cr .dyn cb) := by
  intro child hm
  rcases husMem (.loc child) hm with hmA | heqV
  · exact absurd rfl (hnl (.loc child) hmA child)
  · have hdv := hdupV; rw [← heqV] at hdv
    cases hch : H.cell? child with
    | none => simp [CanDup, dynCount, hch] at hdv
    | some c => cases c with
      | dead => simp [CanDup, dynCount, hch] at hdv
      | live cr cm cb => cases cm with
        | static => simp [CanDup, dynCount, hch] at hdv
        | dyn =>
          have hchLt : child < H.size := Own.Proof.cell?_some hch
          have hlLt : l < H.size := Own.Proof.cell?_some hcA
          have hposR : 0 < refs := (hHok l refs .dyn bodyA hcA).2.1
          have hcAlloc : (H.alloc .rc bodyA).2.cell? l = some (.live refs .dyn bodyA) := by
            rw [(Own.Proof.Ext.alloc .rc H bodyA).2 l hlLt]; exact hcA
          have hlA : l < (H.alloc .rc bodyA).2.size := by rw [Own.Proof.alloc_size]; omega
          have hsz2 : H₂.size = H.size + 1 := by
            by_cases huniq : refs = 1
            · subst huniq
              have := Option.some.inj (hdrop2.symm.trans (dropAll_loc_unique_noLoc hcAlloc hnl))
              rw [this, setCell_size, Own.Proof.alloc_size]
            · have := Option.some.inj (hdrop2.symm.trans (dropAll_loc_shared hcAlloc (by omega)))
              rw [this, setCell_size, Own.Proof.alloc_size]
          rw [setCell_cell_eq H₂ H.size _ (by omega) child, ite_eq_right (Nat.ne_of_gt hchLt)]
          by_cases huniq : refs = 1
          · subst huniq
            have hneL : child ≠ l := by
              intro hEq; subst hEq
              have hbL := hbal0 child
              simp only [dynCount, hcA, refsIn, Nat.add_zero] at hbL
              have hcL := hcons child
              rw [← heqV] at hcL; simp [refsIn] at hcL; omega
            have hH2 := Option.some.inj (hdrop2.symm.trans (dropAll_loc_unique_noLoc hcAlloc hnl))
            rw [hH2, setCell_cell_eq _ l _ hlA child,
              ite_eq_right (Ne.symm hneL), (Own.Proof.Ext.alloc .rc H bodyA).2 child hchLt]
            exact ⟨cr, cb, hch⟩
          · have hH2 := Option.some.inj (hdrop2.symm.trans (dropAll_loc_shared hcAlloc (by omega)))
            rw [hH2, setCell_cell_eq _ l _ hlA child]
            by_cases hcl : l = child
            · subst hcl; exact ⟨refs - 1, bodyA, by simp⟩
            · rw [ite_eq_right hcl, (Own.Proof.Ext.alloc .rc H bodyA).2 child hchLt]
              exact ⟨cr, cb, hch⟩

/-! ## Section 5: Core Promote + Dec Step (`promote_and_dec_unified`) -/

/-- Shared promote-then-dec transition used by ALL 6 promotion blocks (`set` and `push`, across
`.w8→.w32`, `.w8→.boxed`, `.w32→.boxed`).
Executes `promote [a, extra]` followed by `dec [a]`, returning either:
* `H₂`, `slotB` at `b` with `H₂.cell? H.size = some (.live 1 .dyn bodyA)`, `ArrCell mem2 b 1 slotB.cls capB kDst (xs.map (widenWord kDst))`, `xs.length + extra ≤ capB`, and `UnifiedAllocatorReady H₂ (placeAddr addresses H.size b) mem2 ext2 ...`, OR
* `.resource .heap` if `promote` is refused. -/
private theorem star_to_done_unique {σ α : Type} {step : σ → Sem.Step σ α} {s s1 s2 : σ}
    {c1 c2 : Nat} (h1 : Sem.Star step s c1 s1) (h2 : Sem.Star step s c2 s2)
    (ht1 : ∀ s' b, step s1 ≠ .next s' b) (ht2 : ∀ s' b, step s2 ≠ .next s' b) :
    s1 = s2 := by
  induction h1 generalizing c2 with
  | refl =>
    cases h2 with
    | refl => rfl
    | free hs _ => exact absurd hs (ht1 _ _)
    | charge hs _ => exact absurd hs (ht1 _ _)
  | free hs _ ih =>
    cases h2 with
    | refl => exact absurd hs (ht2 _ _)
    | free hs' h2' => rw [hs] at hs'; cases hs'; exact ih h2' ht1
    | charge hs' _ => rw [hs] at hs'; cases hs'
  | charge hs _ ih =>
    cases h2 with
    | refl => exact absurd hs (ht2 _ _)
    | free hs' _ => rw [hs] at hs'; cases hs'
    | charge hs' h2' => rw [hs] at hs'; cases hs'; exact ih h2' ht1

private theorem returns0_mem_eq {P : Program} {fn : FunId} {env : Env} {mem : Memory} {ctx : Word}
    {m1 m2 : Memory} {c1 c2 : Nat}
    (h1 : Returns0 P fn env mem ctx c1 m1) (h2 : Returns0 P fn env mem ctx c2 m2) :
    m1 = m2 := by
  let sc : Frame := { fn := P.funcs.size, label := 0, pos := 0, env := {}, dsts := [] }
  have hdone : ∀ m s' b, semStep P (State.mk m ctx [sc]) ≠ .next s' b := by
    intro m s' b h
    simp [semStep, step, Step.toSem, sc] at h
  have hs := star_to_done_unique (h1 sc [] rfl) (h2 sc [] rfl) (hdone m1) (hdone m2)
  exact congrArg State.mem hs

/-- Direct single-step `MemFrame` of `Gen.decArr` on a packed array cell (`k = .packed pw`):
modifies ONLY `CellBytes a cls ∨ AllocBytes ctx lists` (in fact only `[a+4..a+8)` when shared,
or `[a..a+8)` + `freeHead(cls)` when unique since packed arrays have `scan = 0`). -/
private theorem decArr_packed_exact_frame {P : Program} {fn : FunId}
    (hfn : P.funcs[fn]? = some Gen.decArr)
    {mem : Memory} {ctx base bump limit a : Word} {lists : Nat → List Word}
    (halloc : ArrayAllocator mem ctx base bump limit lists)
    {refs cls cap : Nat} {pw : X86.Width} {xs : List Word}
    (hac : ArrCell mem a refs cls cap (.packed pw) xs) :
    ∃ c mem', Returns0 P fn (decArrEnv a) mem ctx c mem' ∧
      MemFrame mem mem' (fun y => AllocBytes ctx lists y ∨ CellBytes a cls y) := by
  have hfit := hac.shell.fit
  have h24 := hac.shell.classBytes_ge_24
  have hpos := hac.shell.refs_pos
  have hmax := hac.shell.refs_le
  have hclLo : 1 ≤ cls := by have := hac.shell.cls_lo; unfold minArrayClass at this; omega
  have hclHi := hac.shell.cls_hi
  have hal := hac.shell.aligned
  have heven : Cond.holds .tnz .w64 a 1 = false := by
    have h0 : a &&& 1 = 0 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and, show (UInt64.toNat 1) = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, show (UInt64.toNat 0) = 0 from rfl]; omega
    simp [Cond.holds, X86.Width.truncate, X86.Width.mask, h0]
  have hcnt := hac.shell.count_load
  have hnotNeg : Cond.holds .slt .w32 (UInt64.ofNat (refs - 1)) 0 = false := by
    unfold maxCount at hmax
    have hr : (UInt64.ofNat (refs - 1)).toNat = refs - 1 := u64_toNat_ofNat_lt (by omega)
    have htr : X86.Width.truncate .w32 (UInt64.ofNat (refs - 1)) = UInt64.ofNat (refs - 1) := by
      apply UInt64.toNat_inj.mp
      simp only [X86.Width.truncate, X86.Width.mask, UInt64.toNat_and, hr]
      rw [show (UInt64.toNat 0xffffffff) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hsv : X86.Width.signedValue .w32 (UInt64.ofNat (refs - 1)) = Int.ofNat (refs - 1) := by
      unfold X86.Width.signedValue X86.Width.bits; rw [htr, hr]
      have : ¬ (2 ^ (32 - 1) ≤ refs - 1) := by omega
      simp [this]
    simp [Cond.holds, hsv, show X86.Width.signedValue .w32 0 = 0 by decide]
  by_cases huniq : refs = 1
  · -- Unique packed array: scan byte = 0 → block 11 recycles directly onto `lists cls`
    subst huniq
    have hscan : loadWord mem .w8 .zero a = some (UInt64.ofNat 0) := by
      have h0 := hac.shell.scan_load
      simpa [ElemKind.scan] using h0
    have hclsLoad : loadWord mem .w8 .zero (a + 1) = some (UInt64.ofNat cls) := hac.shell.class_load
    let head := (lists cls).headD 0
    have hheadLoad : loadWord mem .w64 .zero (Procs.freeHeadAddress ctx (UInt64.ofNat cls)) = some head :=
      wordAt_load64 (halloc.free_heads cls hclLo hclHi)
    have hcf := halloc.context_fit
    have hfhNat := Gen.freeHead_toNat hcf hclHi
    have hfhAddr : ∀ {e : Env}, e[17]? = some (UInt64.ofNat cls) →
        Addr.eval e ctx { base := some .ctx, index := some (17, .eight) } =
          some (Procs.freeHeadAddress ctx (UInt64.ofNat cls)) := by
      intro e h17
      simp [Addr.eval, h17, X86.Scale.word, dispWord, Procs.freeHeadAddress]
    have hca0 : ∀ {e : Env}, e[1]? = some a → Addr.eval e ctx (cellAddr 1) = some a := by
      intro e h1; simp [cellAddr, Addr.eval, h1, dispWord]
    have hca1 : ∀ {e : Env}, e[1]? = some a → Addr.eval e ctx (cellAddr 1 1) = some (a + 1) := by
      intro e h1; simp [cellAddr, Addr.eval, h1, dispWord]
    have hw1 : mem.write? .w64 a head = .ok (mem.write .w64 a head) :=
      write?_ok (fun j hj => (hac.shell.access j (by simp [X86.Width.bytes] at hj; omega)).2)
    let m1 := mem.write .w64 a head
    let m2 := m1.write .w64 (Procs.freeHeadAddress ctx (UInt64.ofNat cls)) a
    have hw2 : m1.write? .w64 (Procs.freeHeadAddress ctx (UInt64.ofNat cls)) a = .ok m2 :=
      write?_ok (fun j hj => by
        simp only [m1, Memory.write]
        exact halloc.head_writable cls hclLo hclHi j (by simp [X86.Width.bytes] at hj; omega))
    have hfr1 : MemFrame mem m1 (CellBytes a cls) :=
      (MemFrame.write mem .w64 a head (by simp [X86.Width.bytes]; omega)).mono (fun y hy => by
        unfold Span at hy; simp [X86.Width.bytes] at hy; exact ⟨by omega, by omega⟩)
    have hfr2 : MemFrame m1 m2 (AllocBytes ctx lists) :=
      (MemFrame.write m1 .w64 (Procs.freeHeadAddress ctx (UInt64.ofNat cls)) a
        (by rw [hfhNat]; simp [X86.Width.bytes]; unfold maxClass at hclHi; omega)).mono (fun y hy => by
        unfold Span at hy; rw [hfhNat] at hy; simp [X86.Width.bytes] at hy
        exact Or.inl ⟨by omega, by omega⟩)
    refine ⟨1, m2, fun caller callers hd => ?_,
      (hfr1.mono (fun _ hy => Or.inr hy)).trans (hfr2.mono (fun _ hy => Or.inl hy))⟩
    unfold decArrEnv
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) heven (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup)) hcnt) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hnotNeg (evalArgs_nil _) rfl rfl ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (hca0 (by env_lookup)) hscan) ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (hca1 (by env_lookup)) hclsLoad) ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (hfhAddr (by env_lookup)) hheadLoad) ?_
    refine star_store hfn rfl (by body_pos) rfl (hca0 (by env_lookup)) (by arg_eval) hw1 ?_
    refine star_store hfn rfl (by body_pos) rfl (hfhAddr (by env_lookup)) (by arg_eval) hw2 ?_
    refine star_jump_back hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl ?_
    exact star_ret_zero hfn rfl rfl rfl hd
  · -- Shared packed array: decrements count at `a + 4`
    have hsh : 1 < refs := by omega
    unfold maxCount at hmax
    have hb32 : (2 : Nat) ^ X86.Width.w32.bits = 2 ^ 32 := rfl
    have hne0 : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) 0 = false := by
      rw [show (0 : Word) = UInt64.ofNat 0 from rfl,
        cond_eq_ofNat .w32 (by rw [hb32]; omega) (by decide)]; simp; omega
    have hsub : BinOp.eval .sub .w32 (UInt64.ofNat (refs - 1)) 1 = some (UInt64.ofNat (refs - 2)) := by
      rw [show (1 : Word) = UInt64.ofNat 1 from rfl,
        binOp_sub_ofNat .w32 (by omega) (by rw [hb32]; omega),
        show refs - 1 - 1 = refs - 2 by omega]
    let m1 := storeCount mem a (UInt64.ofNat (refs - 2))
    have hw1 : mem.write? .w32 (a + 4) (UInt64.ofNat (refs - 2)) = .ok m1 :=
      write?_ok (fun j hj => by
        have hj4 : j < 4 := by simp [X86.Width.bytes] at hj; omega
        rw [Procs.cell_offset4]; exact (hac.shell.access (4 + j) (by omega)).2)
    have hfrS := storeCount_frame mem a (UInt64.ofNat (refs - 2)) (by omega)
    have hfr1 : MemFrame mem m1 (fun y => AllocBytes ctx lists y ∨ CellBytes a cls y) :=
      ⟨hfrS.readable, hfrS.writable, fun y hy => hfrS.outside y (by
        by_cases hlt4 : y.toNat < a.toNat + 4
        · exact Or.inl hlt4
        · by_cases hge8 : a.toNat + 8 ≤ y.toNat
          · exact Or.inr hge8
          · exact absurd (Or.inr ⟨by omega, by omega⟩) hy)⟩
    refine ⟨0, m1, fun caller callers hd => ?_, hfr1⟩
    unfold decArrEnv
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs2 (by arg_eval) (by arg_eval)) rfl rfl ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) heven (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_load_eval (cellAddr_eval_4 (by env_lookup)) hcnt) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hnotNeg (evalArgs_nil _) rfl rfl ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne0 (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hsub) ?_
    refine star_store hfn rfl (by body_pos) rfl (cellAddr_eval_4 (by env_lookup)) (by arg_eval) hw1 ?_
    refine star_jump_fwd hfn rfl rfl rfl rfl (evalArgs1 (by arg_eval)) rfl rfl ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) (by decide) (evalArgs_nil _) rfl rfl ?_
    exact star_ret_zero hfn rfl rfl rfl hd

theorem promote_and_dec_unified
    {P : Program} {t : ArrAdaptiveFns} {wrapId : Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll)
    {promoteFn widenFn : FunId} {tDst : Fns} {kSrc kDst : ElemKind}
    (hprom : P.funcs[promoteFn]? = some (promote tDst.alloc widenFn kSrc kDst))
    (hfDst : FnsOk P tDst kDst)
    (hwiden : P.funcs[widenFn]? = some (widenCopy kSrc kDst))
    (hp : WidenPair kSrc kDst)
    {H : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {l refs cap : Nat} {bodyA : Body} {slotA : Slot} {xs : List Word}
    (hcA : H.cell? l = some (.live refs .dyn bodyA))
    (hctorA : bodyA.ctor = Fir.arrInfo bodyA.fields.length)
    (hneA : 0 < bodyA.fields.length)
    (hsmA : slotA ∈ slots) (hskA : slotA.kind = .live l) (haA : addresses l = some slotA.address)
    (hacA : ArrCell mem slotA.address refs slotA.cls cap kSrc xs)
    (hrelA : ListRel (arrElemRel addresses kSrc) bodyA.fields xs)
    (hextL : 1 ≤ external l)
    {extra : Nat} (hextraLt : xs.length + extra < 2 ^ 64) :
    (∃ (H₂ : Heap) (b : Word) (mem1 mem2 : Memory) (bump' : Word)
        (slots2 : List Slot) (lists2 : Nat → List Word) (slotB : Slot) (capB cd : Nat),
      Returns1 P promoteFn (promoteEnv slotA.address extra) mem context (xs.length + 4) b mem1 ∧
      Returns0 P t.boxed.ops.dec (decArrEnv slotA.address) mem1 context cd mem2 ∧
      dropAll (H.alloc .rc bodyA).2 [.loc l] = some H₂ ∧
      H₂.size = H.size + 1 ∧
      H₂.cell? H.size = some (.live 1 .dyn bodyA) ∧
      slotB ∈ slots2 ∧ slotB.kind = .live H.size ∧ slotB.address = b ∧
      xs.length + extra ≤ capB ∧
      ArrCell mem2 b 1 slotB.cls capB kDst (xs.map (widenWord kDst)) ∧
      UnifiedAllocatorReady H₂ (placeAddr addresses H.size b) mem2
        (fun k => external k + refsIn k [.loc H.size] - refsIn k [.loc l])
        context base bump' limit slots2 lists2 ∧
      mem2.readable = mem.readable ∧ mem2.writable = mem.writable) ∨
    (∀ (rest : List Frame) (clock : Nat),
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk promoteFn 0 0 (promoteEnv slotA.address extra) [] :: rest))
        (clock + 3) (.resource .heap)) := by
  obtain ⟨pwSrc, rfl, hpwSrc⟩ := hp.src_packed_w
  have hnl : ∀ u ∈ bodyA.fields, ∀ ch, u ≠ .loc ch := listRel_arrElemRel_packed_nonloc hrelA
  have hrfA : ∀ k, refsIn k bodyA.fields = 0 := fun k =>
    Own.Plain.refsIn_zero_of_avoid (fun u hu => hnl u hu k)
  by_cases hcan : xs.length + extra ≤ kDst.maxCap ∧ AllocRoom bump limit lists kDst (xs.length + extra)
  · obtain ⟨hnMax, hroom⟩ := hcan
    have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
    obtain ⟨b, mem1, bump', lists1, hpromRet, hacB1, hcapB, hacA1, hal1, hallocB1, _, hfr1, hstep1⟩ :=
      promote_returns (ctx := context) hprom hfDst hwiden hp h.toArrayAllocator hacA hallocA hnMax hroom
    have hrelB1 : ListRel (arrElemRel addresses kDst) bodyA.fields (xs.map (widenWord kDst)) :=
      listRel_arrElemRel_widen hp hrelA
    have hvbA : ∀ u ∈ bodyA.fields, Own.Plain.Bounded H.size u := fun u hu => by
      cases hv : u with
      | loc ch => exact absurd hv (hnl u hu ch)
      | lit _ | ctor0 _ | erased => trivial
    have hbal1 : Balance (H.alloc .rc bodyA).2 (fun k => external k + refsIn k [.loc H.size]) [] := by
      intro k
      have hb0 := h.idle.balance k
      simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
        List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
      rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc, hrfA k, Nat.add_zero]
      by_cases hk : k = H.size
      · subst hk; rw [Own.Rc.dynCount_fresh H] at hb0; simp; omega
      · have hne' : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
        simp [hk, hne']; omega
    have hbodyEq : bodyA = Own.Plain.arrBody bodyA.fields := by
      cases bodyA; simp only [Own.Plain.arrBody] at hctorA ⊢; rw [hctorA]
    obtain ⟨slots1, hready1⟩ := h.install_fresh_arr hHok hp.dst_supported hneA hstep1 hal1 hacB1
      hrelB1 hvbA hfr1 (fun ch hm => absurd rfl (hnl _ hm ch))
      (by rw [← hbodyEq]; exact hbal1)
    rw [← hbodyEq] at hready1
    have hlLt : l < H.size := Own.Proof.cell?_some hcA
    have haA1 : valueWord (placeAddr addresses H.size b) (.loc l) = some slotA.address := by
      simp [valueWord, placeAddr, Nat.ne_of_lt hlLt, haA]
    have hextSplit : (fun k => external k + refsIn k [.loc H.size]) =
        (fun k => (external k + refsIn k [.loc H.size] - refsIn k [.loc l]) + refsIn k [.loc l]) := by
      funext k
      by_cases hkl : l = k
      · subst hkl; simp only [refsIn, ↓reduceIte, Nat.add_zero]; omega
      · simp [refsIn, hkl]
    obtain ⟨H₂, mem2, slots2, lists2, cd, hdrop2, hready2, hprot2, hdecRet⟩ :=
      decArr_release_unified hok.dec (hready1.congr_external hextSplit) haA1
    obtain ⟨_, memExact, hdecExact, hfrDec⟩ := decArr_packed_exact_frame hok.dec hal1 hacA1
    have hmem2Eq : mem2 = memExact := returns0_mem_eq hdecRet hdecExact
    have hcAllocL : (H.alloc .rc bodyA).2.cell? l = some (.live refs .dyn bodyA) := by
      rw [(Own.Proof.Ext.alloc .rc H bodyA).2 l hlLt]; exact hcA
    have hposR : 0 < refs := (hHok l refs .dyn bodyA hcA).2.1
    have hlA : l < (H.alloc .rc bodyA).2.size := by rw [Own.Proof.alloc_size]; omega
    have hsz2 : H₂.size = H.size + 1 := by
      by_cases huniq : refs = 1
      · subst huniq
        have := Option.some.inj (hdrop2.symm.trans (dropAll_loc_unique_noLoc hcAllocL hnl))
        rw [this, setCell_size, Own.Proof.alloc_size]
      · have := Option.some.inj (hdrop2.symm.trans (dropAll_loc_shared hcAllocL (by omega)))
        rw [this, setCell_size, Own.Proof.alloc_size]
    have hc2Sz : H₂.cell? H.size = some (.live 1 .dyn bodyA) := by
      by_cases huniq : refs = 1
      · subst huniq
        have := Option.some.inj (hdrop2.symm.trans (dropAll_loc_unique_noLoc hcAllocL hnl))
        rw [this, setCell_cell_eq _ l _ hlA H.size, ite_eq_right (Nat.ne_of_lt hlLt)]
        simpa [Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H bodyA
      · have := Option.some.inj (hdrop2.symm.trans (dropAll_loc_shared hcAllocL (by omega)))
        rw [this, setCell_cell_eq _ l _ hlA H.size, ite_eq_right (Nat.ne_of_lt hlLt)]
        simpa [Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H bodyA
    obtain ⟨_, slotB, hsmB, hskB, haB, _, _, _, _, _, _, hacB2Dummy, _⟩ :=
      hready2.idle.live_arr hc2Sz (by rw [hctorA]; rfl)
    have hbEq : slotB.address = b :=
      Option.some.inj (haB.symm.trans (by simp [placeAddr]))
    -- Show `b` is disjoint from `slotA` in `slots1`
    have hc1Sz : (H.alloc .rc bodyA).2.cell? H.size = some (.live 1 .dyn bodyA) := by
      simpa [Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H bodyA
    obtain ⟨_, sB1, hsmB1, hskB1, haB1, _⟩ := hready1.idle.live_slot hc1Sz
    obtain ⟨_, sA1, hsmA1, hskA1, haA1', _⟩ := hready1.idle.live_slot hcAllocL
    have hsB1Addr : sB1.address = b := Option.some.inj (haB1.symm.trans (by simp [placeAddr]))
    have hsA1Addr : sA1.address = slotA.address := by
      have : placeAddr addresses H.size b l = some slotA.address := by simp [placeAddr, Nat.ne_of_lt hlLt, haA]
      exact Option.some.inj (haA1'.symm.trans this)
    have hbaNe : sB1.address ≠ sA1.address := fun hEq => by
      have hsEq := hready1.idle.slot_unique_by_address hsmB1 hsmA1 hEq
      subst hsEq; rw [hskA1] at hskB1; cases hskB1; omega
    have hdisjBA := hready1.idle.slot_disjoint_of_ne hsmB1 hsmA1 hbaNe
    -- Show `sB1.cls = allocClass kDst (xs.length + extra)` and `sA1.cls = slotA.cls`
    have hclsB1 : sB1.cls = allocClass kDst (xs.length + extra) := by
      obtain ⟨_, sB1', hsmB1', _, haB1', _, _, _, _, _, _, hacTmp, _⟩ :=
        hready1.idle.live_arr hc1Sz (by rw [hctorA]; rfl)
      have hc1 := hacB1.shell.class_load; have hc2 := hacTmp.shell.class_load
      have hss := hready1.idle.slot_unique_by_address hsmB1 hsmB1' (by
        rw [hsB1Addr]; exact (Option.some.inj (haB1'.symm.trans (by simp [placeAddr]))).symm)
      subst hss; rw [hsB1Addr] at hc2
      have hinj := congrArg UInt64.toNat (Option.some.inj (hc2.symm.trans hc1))
      have hhi1 := hacTmp.shell.cls_hi; have hhi2 := hacB1.shell.cls_hi
      unfold maxClass at hhi1 hhi2
      rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)] at hinj
      exact hinj
    have hclsA1 : sA1.cls = slotA.cls := by
      obtain ⟨_, sA1', hsmA1', _, haA1'', _, _, _, _, _, _, hacTmp, _⟩ :=
        hready1.idle.live_arr hcAllocL (by rw [hctorA]; rfl)
      have hss := hready1.idle.slot_unique_by_address hsmA1 hsmA1' (Option.some.inj (haA1'.symm.trans haA1''))
      subst hss; have hc1 := hacA1.shell.class_load; have hc2 := hacTmp.shell.class_load
      rw [hsA1Addr] at hc2
      have hinj := congrArg UInt64.toNat (Option.some.inj (hc2.symm.trans hc1))
      have hhi1 := hacTmp.shell.cls_hi; have hhi2 := hacA1.shell.cls_hi
      unfold maxClass at hhi1 hhi2
      rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)] at hinj
      exact hinj
    rw [hsB1Addr, hsA1Addr, hclsB1, hclsA1] at hdisjBA
    -- Frame `hacB1` from `mem1` to `mem2 = memExact`!
    have hacB2 : ArrCell mem2 b 1 (allocClass kDst (xs.length + extra))
        (kDst.capOfClass (allocClass kDst (xs.length + extra))) kDst (xs.map (widenWord kDst)) := by
      rw [hmem2Eq]
      exact hfrDec.arrCell hacB1 (fun y hy1 hy2 ht => by
        rcases ht with hal | hcb
        · exact hallocB1.not_allocBytes hal1 y hy1 hy2 hal
        · unfold CellBytes at hcb; rcases hdisjBA with hd | hd <;> omega)
    -- Show `slotB.cls = allocClass kDst (xs.length + extra)` via `class_load` at `b + 1`!
    have hclsB2 : slotB.cls = allocClass kDst (xs.length + extra) := by
      have hc1 := hacB2.shell.class_load; have hc2 := hacB2Dummy.shell.class_load
      rw [hbEq] at hc2
      have hinj := congrArg UInt64.toNat (Option.some.inj (hc2.symm.trans hc1))
      have hhi1 := hacB2Dummy.shell.cls_hi; have hhi2 := hacB2.shell.cls_hi
      unfold maxClass at hhi1 hhi2
      rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)] at hinj
      exact hinj
    refine Or.inl ⟨H₂, b, mem1, mem2, bump', slots2, lists2, slotB,
      kDst.capOfClass (allocClass kDst (xs.length + extra)), cd,
      hpromRet, hdecRet, hdrop2, hsz2, hc2Sz, hsmB, hskB, hbEq, hcapB,
      by rwa [hclsB2], hready2, hprot2.readable.trans hfr1.readable,
      hprot2.writable.trans hfr1.writable⟩
  · exact Or.inr (promote_refuses hprom hfDst h.toArrayAllocator hacA hextraLt
      (refused_of_not_can_kind hcan))

/-! ## Section 6: Packed Same-Kind & Promotion Helpers for `wrapSetAdaptive` -/

private theorem mem_getElem?_of_mem' {α : Type} {xs : List α} {x : α} (h : x ∈ xs) :
    ∃ idx : Nat, xs[idx]? = some x := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  exact ⟨j, List.getElem?_eq_getElem hj⟩

/-- Same-kind packed `Ops.set (.packed pw)` (handles both `.w8` and `.w32`, unique + shared + OOM). -/
theorem set_sameKind_packed_unified
    {P : Program} {setFn : FunId} {opsT : Fns} {pw : X86.Width}
    (hpw : pw = .w8 ∨ pw = .w32)
    (hsetFn : P.funcs[setFn]? = some (Ops.set opsT (.packed pw)))
    (hfP : FnsOk P opsT (.packed pw))
    {H H' : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {l refs cap idx : Nat} {bodyA : Body} {slotA : Slot} {xs : List Word}
    {v res : RVal} {rawW : Word}
    (hcA : H.cell? l = some (.live refs .dyn bodyA))
    (hctorA : bodyA.ctor = Fir.arrInfo bodyA.fields.length)
    (hneA : 0 < bodyA.fields.length)
    (hsmA : slotA ∈ slots) (hskA : slotA.kind = .live l) (haA : addresses l = some slotA.address)
    (hacA : ArrCell mem slotA.address refs slotA.cls cap (.packed pw) xs)
    (hrelA : ListRel (arrElemRel addresses (.packed pw)) bodyA.fields xs)
    (hrelV : arrElemRel addresses (.packed pw) v rawW)
    (hlt : idx < bodyA.fields.length)
    (hcons : ∀ k, refsIn k [.loc l, v] ≤ external k)
    (hplace : Own.Plain.placeArr H .set [.loc l, .lit (.nat idx), v] (bodyA.fields.set idx v) =
      .ok (res, H')) :
    ArrCallOutcome P setFn (setEnv slotA.address idx rawW) H H' res addresses mem
      (arrNextExternal external .set [.loc l, .lit (.nat idx), v] res) context base bump limit := by
  have hkP : SupportedKind (.packed pw) := by
    rcases hpw with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
  have hltX : idx < xs.length := by omega
  let us := bodyA.fields.set idx v
  have husNe : 0 < us.length := by simp [us]; omega
  obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := us) (by intro e; simp [e] at husNe)
  have hrelUs : ListRel (arrElemRel addresses (.packed pw)) us (xs.set idx rawW) :=
    listRel_arrElemRel_set hrelA hrelV
  have hnlA := listRel_arrElemRel_packed_nonloc hrelA
  have hnlUs := listRel_arrElemRel_packed_nonloc hrelUs
  have hvbUs : ∀ u ∈ us, Own.Plain.Bounded H.size u := fun u hu => by
    cases hv : u with
    | loc ch => exact absurd hv (hnlUs u hu ch)
    | lit _ | ctor0 _ | erased => trivial
  have hrfA : ∀ k, refsIn k bodyA.fields = 0 := fun k =>
    Own.Plain.refsIn_zero_of_avoid (fun u hu => hnlA u hu k)
  have hrfUs : ∀ k, refsIn k us = 0 := fun k =>
    Own.Plain.refsIn_zero_of_avoid (fun u hu => hnlUs u hu k)
  have hrfV : ∀ k, refsIn k [v] = 0 := fun k => by
    cases hv : v with
    | loc ch => exact absurd hv (hrelV.1 ch)
    | lit _ | ctor0 _ | erased => simp [refsIn]
  have hposR : 0 < refs := (hHok l refs .dyn bodyA hcA).2.1
  have hlLt : l < H.size := Own.Proof.cell?_some hcA
  by_cases huniq : refs = 1
  · subst huniq
    have hinp : Own.Plain.inPlace H .set [.loc l, .lit (.nat idx), v] = some (l, [bodyA.fields[idx]]) := by
      simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, List.getElem?_eq_getElem hlt]
    have hp1 : Own.Plain.placeInPlace H us l [bodyA.fields[idx]] = .ok (res, H') := by
      have h1 : Own.Plain.placeArr H .set [.loc l, .lit (.nat idx), v] us = .ok (res, H') := hplace
      rw [husEq] at h1; simpa [Own.Plain.placeArr, ← husEq, hinp] using h1
    unfold Own.Plain.placeInPlace at hp1
    cases hre : reuseCell H l (Own.Plain.arrBody us) with
    | none => simp [hre] at hp1
    | some p =>
      rcases p with ⟨r1, H1⟩
      obtain ⟨rfl, hH1eq⟩ := Own.Rc.reuseCell_of_some hcA hre
      simp only [hre] at hp1
      rw [dropAll_nonloc (hnlA _ (List.getElem_mem hlt))] at hp1
      simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hp1
      obtain ⟨rfl, rfl⟩ := hp1
      have hbal1 : Balance H1 (arrNextExternal external .set [.loc l, .lit (.nat idx), v] (.loc H.size)) [] := by
        intro k
        have hb0 := h.idle.balance k
        simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
          List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
        have hhc := hcons k
        have heqE : edgeCount (Own.Rc.reusedHeap H l (Own.Plain.arrBody us)) k +
            refsIn k bodyA.fields = edgeCount H k + refsIn k us := by
          have h1 : Own.Rc.reusedHeap H l (Own.Plain.arrBody us) =
              ((setCell H l .dead).alloc .rc (Own.Plain.arrBody us)).2 := rfl
          rw [h1, Own.Rc.edgeCount_alloc]; simp only [Own.Plain.arrBody]
          have h2 := Own.Rc.edgeCount_free hcA k; omega
        rw [hH1eq]
        have hdyn : dynCount (Own.Rc.reusedHeap H l (Own.Plain.arrBody us)) k =
            if k = H.size then 1 else if k = l then 0 else dynCount H k := by
          unfold dynCount
          rw [Own.Rc.reusedHeap_cell hlLt]
          by_cases h1 : k = H.size
          · simp [h1]
          · by_cases h2 : k = l
            · subst h2; simp [h1]
            · simp [h1, h2, Ne.symm h2]
        rw [hdyn]
        rw [hrfA k, hrfUs k] at heqE
        have hconsEq : refsIn k [.loc l, v] = refsIn k [.loc l] := by
          have := hrfV k; simp only [refsIn] at this ⊢; omega
        simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, hconsEq]
        by_cases hk1 : k = H.size
        · subst hk1; rw [Own.Rc.dynCount_fresh H] at hb0
          have hneL : ¬ RVal.loc l = RVal.loc H.size := fun e => by cases e; omega
          simp only [↓reduceIte, hneL, refsIn, Nat.add_zero]; omega
        · by_cases hk2 : l = k
          · subst hk2
            have hneS : ¬ RVal.loc H.size = RVal.loc l := fun e => by cases e; exact hk1 rfl
            have hdl : dynCount H l = 1 := by simp [dynCount, hcA]
            rw [hdl] at hb0
            have hcl : refsIn l [.loc l] = 1 := by simp [refsIn]
            rw [hconsEq] at hhc; rw [hcl] at hhc ⊢
            simp only [hk1, ↓reduceIte, hneS, refsIn, Nat.add_zero]; omega
          · have hneS : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk1 rfl
            have hneL : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hk2 rfl
            have hk2' : ¬ k = l := Ne.symm hk2
            simp only [hk1, hk2', ↓reduceIte, hneS, hneL, refsIn, Nat.add_zero]; omega
      obtain ⟨sIdx, hsIdx⟩ := mem_getElem?_of_mem' hsmA
      obtain ⟨hsetRet, hac1⟩ := set_unique_packed (x := rawW) (ctx := context) hsetFn hacA hltX hrelV.2.1
      have hfr1 := memFrame_arrElem_write_kind (x := rawW) hacA (Nat.lt_of_lt_of_le hltX hacA.shell.size_le)
      obtain ⟨hready1, hprot1⟩ := h.replace_unique_arr hHok hcA hkP husNe hre hsIdx hskA haA
        hac1 hrelUs hvbUs (fun u hu => hnlUs u hu l) hfr1 (fun ch hm => absurd rfl (hnlUs _ hm ch)) hbal1
      exact Or.inl ⟨slotA.address, _, bump, placeAddr addresses H.size slotA.address,
        setSlot slots sIdx slotA (.live H.size), lists, 0,
        hsetRet, hready1, placeAddr_new _ _ _, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
        hprot1.readable, hprot1.writable⟩
  · have hsh : 1 < refs := by omega
    have hinp : Own.Plain.inPlace H .set [.loc l, .lit (.nat idx), v] = none := by
      simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, huniq]
    have hp1 : Own.Plain.placeCopy H .set [.loc l, .lit (.nat idx), v] us = .ok (res, H') := by
      have h1 : Own.Plain.placeArr H .set [.loc l, .lit (.nat idx), v] us = .ok (res, H') := hplace
      rw [husEq] at h1; simpa [Own.Plain.placeArr, ← husEq, hinp] using h1
    unfold Own.Plain.placeCopy at hp1
    rw [listRel_arrElemRel_packed_incList hrelUs] at hp1
    have hincV : Own.Rc.inc H v 1 = some H := by
      cases hv : v with
      | loc ch => exact absurd hv (hrelV.1 ch)
      | lit _ | ctor0 _ | erased => rfl
    simp only [Own.Plain.consumedVals, Own.Plain.arrSig] at hp1
    rw [inc_drop_cancel_shared hHok hcA hsh hincV] at hp1
    simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hp1
    obtain ⟨rfl, rfl⟩ := hp1
    by_cases hroom : AllocRoom bump limit lists (.packed pw) xs.length
    · have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
      obtain ⟨b, mem2, bump', lists', hsetRet, hcb, hca', halloc', _, _, _, hpost, hstep⟩ :=
        set_shared_packed_step (x := rawW) hsetFn hfP h.toArrayAllocator hacA hsh hallocA hltX hrelV.2.1 hroom
      have hbalW : Balance (setCell (H.alloc .rc (Own.Plain.arrBody us)).2 l (.live (refs - 1) .dyn bodyA))
          (arrNextExternal external .set [.loc l, .lit (.nat idx), v] (.loc H.size)) [] := by
        intro k
        have hb0 := h.idle.balance k
        simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
          List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
        have hl1 : l < (H.alloc .rc (Own.Plain.arrBody us)).2.size := by rw [Own.Proof.alloc_size]; omega
        have hdyn : dynCount (setCell (H.alloc .rc (Own.Plain.arrBody us)).2 l (.live (refs - 1) .dyn bodyA)) k =
            if k = H.size then 1 else if l = k then refs - 1 else dynCount H k := by
          unfold dynCount; rw [setCell_cell_eq _ l _ hl1 k]
          by_cases hlk : l = k
          · subst hlk; simp [Nat.ne_of_lt hlLt]
          · simp only [hlk, ↓reduceIte]
            by_cases hk : k = H.size
            · subst hk; simp only [↓reduceIte, Own.Proof.alloc_cell]; rfl
            · simp only [hk, ↓reduceIte]
              by_cases hlt' : k < H.size
              · rw [(Own.Proof.Ext.alloc .rc H _).2 k hlt']
              · have hNone : H.cell? k = none := by
                  unfold Own.Heap.cell? Own.Heap.size at *; exact Array.getElem?_eq_none (by omega)
                rw [alloc_cell_none (by omega), hNone]
        have hedge : edgeCount (setCell (H.alloc .rc (Own.Plain.arrBody us)).2 l (.live (refs - 1) .dyn bodyA)) k =
            edgeCount H k := by
          have hcAl : (H.alloc .rc (Own.Plain.arrBody us)).2.cell? l = some (.live refs .dyn bodyA) := by
            rw [(Own.Proof.Ext.alloc .rc H _).2 l hlLt]; exact hcA
          rw [Own.Rc.edgeCount_set_count hcAl k, Own.Rc.edgeCount_alloc, Own.Plain.arrBody, hrfUs k, Nat.add_zero]
        rw [hdyn, hedge]
        have hhc := hcons k
        have hconsEq : refsIn k [.loc l, v] = refsIn k [.loc l] := by
          have := hrfV k; simp only [refsIn] at this ⊢; omega
        simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, hconsEq]
        by_cases hk : k = H.size
        · subst hk; rw [Own.Rc.dynCount_fresh H] at hb0
          have hneL : ¬ RVal.loc l = RVal.loc H.size := fun e => by cases e; omega
          simp only [↓reduceIte, hneL, refsIn, Nat.add_zero]; omega
        · by_cases hlk : l = k
          · subst hlk
            have hneS : ¬ RVal.loc H.size = RVal.loc l := fun e => by cases e; exact hk rfl
            have hdl : dynCount H l = refs := by simp [dynCount, hcA]
            rw [hdl] at hb0
            have hcl : refsIn l [.loc l] = 1 := by simp [refsIn]
            rw [hconsEq] at hhc; rw [hcl] at hhc ⊢
            simp only [hk, ↓reduceIte, hneS, refsIn, Nat.add_zero]; omega
          · have hneS : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
            have hneL : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hlk rfl
            simp only [hk, hlk, ↓reduceIte, hneS, hneL, refsIn, Nat.add_zero]; omega
      obtain ⟨slots', hready'⟩ := h.install_fresh_arr_dec hHok hkP hcA hsh haA hca'
        ⟨hctorA, hneA, hrelA⟩ hkP husNe hstep halloc' hcb hrelUs hvbUs hpost
        (fun ch hm => absurd rfl (hnlUs _ hm ch)) hbalW
      exact Or.inl ⟨b, mem2, bump', placeAddr addresses H.size b, slots', lists', xs.length + 5,
        hsetRet, hready', placeAddr_new _ _ _, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
        hpost.readable, hpost.writable⟩
    · refine ArrCallOutcome.of_resource (fun rest => ⟨3, fun clock => ?_⟩)
      have href := refused_of_not_room_kind hacA.len_le_maxCap hroom
      simpa [Nat.add_assoc] using
        set_shared_packed_refuses (x := rawW) hsetFn hfP h.toArrayAllocator hacA hsh hltX href rest clock

/-- Shared promotion helper for `wrapSetAdaptive` blocks 7, 8, and 12 (handles ALL 3 promotion pairs
`.w8→.w32`, `.w8→.boxed`, `.w32→.boxed`, BOTH unique and shared, in one proof!). -/
theorem set_promote_unified
    {P : Program} {t : ArrAdaptiveFns} {wrapId : Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll)
    {promoteFn widenFn : FunId} {tDst : Fns} {kSrc kDst : ElemKind}
    (hprom : P.funcs[promoteFn]? = some (promote tDst.alloc widenFn kSrc kDst))
    (hfDst : FnsOk P tDst kDst)
    (hwiden : P.funcs[widenFn]? = some (widenCopy kSrc kDst))
    (hp : WidenPair kSrc kDst)
    {H H' : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {l refs cap idx : Nat} {bodyA : Body} {slotA : Slot} {xs : List Word}
    {v res : RVal} {wVal : Word}
    (hcA : H.cell? l = some (.live refs .dyn bodyA))
    (hctorA : bodyA.ctor = Fir.arrInfo bodyA.fields.length)
    (hneA : 0 < bodyA.fields.length)
    (hsmA : slotA ∈ slots) (hskA : slotA.kind = .live l) (haA : addresses l = some slotA.address)
    (hacA : ArrCell mem slotA.address refs slotA.cls cap kSrc xs)
    (hrelA : ListRel (arrElemRel addresses kSrc) bodyA.fields xs)
    (hrelV : arrElemRel addresses kDst v wVal)
    (hlt : idx < bodyA.fields.length)
    (hcons : ∀ k, refsIn k [.loc l, v] ≤ external k)
    (hdupV : CanDup H v) (hbndV : Own.Plain.Bounded H.size v)
    (hplace : Own.Plain.placeArr H .set [.loc l, .lit (.nat idx), v] (bodyA.fields.set idx v) =
      .ok (res, H')) :
    (∃ (b : Word) (mem1 mem2 mem3 : Memory) (bump' : Word)
        (slots2 : List Slot) (lists2 : Nat → List Word) (cd : Nat),
      Returns1 P promoteFn (promoteEnv slotA.address 0) mem context (xs.length + 4) b mem1 ∧
      Returns0 P t.boxed.ops.dec (decArrEnv slotA.address) mem1 context cd mem2 ∧
      arrayPayloadOffset + kDst.bytes * idx < 2 ^ 64 ∧
      mem2.write? kDst.width (elemAddr b kDst idx) wVal = .ok mem3 ∧
      UnifiedAllocatorReady H' (placeAddr addresses H.size b) mem3
        (arrNextExternal external .set [.loc l, .lit (.nat idx), v] res)
        context base bump' limit slots2 lists2 ∧
      valueWord (placeAddr addresses H.size b) res = some b ∧
      (∀ l', l' < H.size → placeAddr addresses H.size b l' = addresses l') ∧
      mem3.readable = mem.readable ∧ mem3.writable = mem.writable) ∨
    (∀ (rest : List Frame) (clock : Nat),
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk promoteFn 0 0 (promoteEnv slotA.address 0) [] :: rest))
        (clock + 3) (.resource .heap)) := by
  obtain ⟨pwSrc, rfl, _⟩ := hp.src_packed_w
  have hnl := listRel_arrElemRel_packed_nonloc hrelA
  have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
  have hltX : idx < xs.length := by omega
  have hextL : 1 ≤ external l := by have := hcons l; simp [refsIn] at this; omega
  have hlen64 : xs.length + 0 < 2 ^ 64 := by have := hacA.arrRead.len_lt; omega
  rcases promote_and_dec_unified hok hprom hfDst hwiden hp h hHok hcA hctorA hneA hsmA hskA haA
      hacA hrelA hextL hlen64 with
    ⟨H₂, b, mem1, mem2, bump', slots2, lists2, slotB, capB, cd,
      hpromRet, hdecRet, hdrop2, hsz2, hc2Sz, hsmB, hskB, hbEq, hcapB, hacB2, hready2,
      hrd2, hwr2⟩ | hfailProm
  · obtain ⟨rfl, rfl⟩ := set_promote_heap_eq hHok hcA hnl hlt hdrop2 hplace
    let ys := xs.map (widenWord kDst)
    have hltY : idx < ys.length := by simp [ys]; exact hltX
    have hfitV : kDst.Fits wVal := by
      cases kDst with
      | boxed => exact ElemKind.boxed_fits wVal
      | packed pw => exact hrelV.2.1
    have hwr : mem2.write? kDst.width (elemAddr b kDst idx) wVal =
        .ok (mem2.write kDst.width (elemAddr b kDst idx) wVal) :=
      write?_ok (fun d hd => by
        have hbw : kDst.width.bytes = kDst.bytes := rfl
        have := hacB2.shell.elem_access (lo := 0) (n := capB) (by omega) idx
          (Nat.lt_of_lt_of_le hltY hacB2.shell.size_le) d (by rw [← hbw]; exact hd)
        simpa using this.2)
    have hacB3 : ArrCell (mem2.write kDst.width (elemAddr b kDst idx) wVal) b 1 slotB.cls capB kDst
        (ys.set idx wVal) := hacB2.setElem hltY hfitV
    have hfr3 : MemFrame mem2 (mem2.write kDst.width (elemAddr b kDst idx) wVal)
        (CellBytes b slotB.cls) :=
      memFrame_arrElem_write_kind hacB2 (Nat.lt_of_lt_of_le hltY hacB2.shell.size_le)
    have hrelB3 : ListRel (arrElemRel (placeAddr addresses H.size b) kDst)
        (bodyA.fields.set idx v) (ys.set idx wVal) := by
      have hvbA : ∀ u ∈ bodyA.fields, Own.Plain.Bounded H.size u := fun u hu => by
        cases hv : u with
        | loc ch => exact absurd hv (hnl u hu ch)
        | lit _ | ctor0 _ | erased => trivial
      have hrelOld := listRel_arrElemRel_placeAddr (fresh := H.size) (address := b)
        (listRel_arrElemRel_widen hp hrelA) hvbA
      have hrelV' : arrElemRel (placeAddr addresses H.size b) kDst v wVal :=
        arrElemRel_congr hrelV (placeAddr_old hbndV)
      exact listRel_arrElemRel_set hrelOld hrelV'
    have hrefsUs : ∀ k, refsIn k (bodyA.fields.set idx v) = refsIn k [v] := fun k => by
      have hsr := Own.Plain.refsIn_set k v (List.getElem?_eq_getElem hlt)
      have h1 : refsIn k bodyA.fields = 0 := Own.Plain.refsIn_zero_of_avoid (fun u hu => hnl u hu k)
      have h2 : refsIn k [bodyA.fields[idx]] = 0 := by
        cases hv : bodyA.fields[idx] with
        | loc ch => exact absurd hv (hnl _ (List.getElem_mem hlt) ch)
        | lit _ | ctor0 _ | erased => simp [refsIn]
      omega
    have hbal3 := promote_balance_post hHok hcA hdrop2 hready2.idle.balance hnl hrefsUs hcons
      hbndV hc2Sz hsz2 (ext' := arrNextExternal external .set [.loc l, .lit (.nat idx), v] (.loc H.size))
      (fun k => by simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens])
    have hfl3 := promote_fields_live_post (us := bodyA.fields.set idx v) hHok hcA hnl
      (fun u hu => List.mem_or_eq_of_mem_set hu) hdupV hcons h.idle.balance hdrop2
    obtain ⟨hready3, hrd3, hwr3⟩ := hready2.update_live_arr_cell hc2Sz hsmB hskB
      (by rw [hbEq]; simp [placeAddr]) hp.dst_supported rfl (by simp [Own.Plain.arrBody]; omega)
      (by rwa [hbEq]) hrelB3 (by rwa [hbEq]) hfl3 hbal3
    exact Or.inl ⟨b, mem1, mem2, mem2.write kDst.width (elemAddr b kDst idx) wVal, bump',
      slots2, lists2, cd, hpromRet, hdecRet, hacB2.arrRead.elem_bound hltY, hwr, hready3,
      placeAddr_new _ _ _, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
      hrd3.trans hrd2, hwr3.trans hwr2⟩
  · exact Or.inr hfailProm

/-! ## Section 7: Packed Empty / Same-Kind / Promotion Helpers for `wrapPushAdaptive` -/

/-- Unified empty-array `push` helper for ANY supported kind `k` (`.w8`, `.w32`, or `.boxed`). -/
theorem push_empty_kind_unified
    {P : Program} {opsT : Fns} {k : ElemKind}
    (hk : SupportedKind k) (hfK : FnsOk P opsT k)
    {H H' : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {v res : RVal} {wElem : Word}
    (hrelV : arrElemRel addresses k v wElem)
    (hcons : ∀ k', refsIn k' [.ctor0 (Fir.arrInfo 0), v] ≤ external k')
    (hdupV : CanDup H v) (hbndV : Own.Plain.Bounded H.size v)
    (heval : Own.Plain.placeArr H .push [.ctor0 (Fir.arrInfo 0), v] [v] = .ok (res, H')) :
    (∃ (b : Word) (m1 m2 : Memory) (bump' : Word) (slots' : List Slot)
        (lists' : Nat → List Word),
      Returns1 P opsT.alloc (({} : Env).insert 0 (UInt64.ofNat 1)) mem context 2 b m1 ∧
      m1.write? k.width (b + 24) wElem = .ok (m1.write k.width (b + 24) wElem) ∧
      (m1.write k.width (b + 24) wElem).write? .w64 (b + 8) (UInt64.ofNat 1) = .ok m2 ∧
      UnifiedAllocatorReady H' (placeAddr addresses H.size b) m2
        (arrNextExternal external .push [.ctor0 (Fir.arrInfo 0), v] res)
        context base bump' limit slots' lists' ∧
      valueWord (placeAddr addresses H.size b) res = some b ∧
      (∀ l, l < H.size → placeAddr addresses H.size b l = addresses l) ∧
      m2.readable = mem.readable ∧ m2.writable = mem.writable) ∨
    (∀ (rest : List Frame) (clock : Nat),
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk opsT.alloc 0 0 (({} : Env).insert 0 (UInt64.ofNat 1)) [] :: rest))
        (clock + 2) (.resource .heap)) := by
  have hplace : Own.Plain.placeCopy H .push [.ctor0 (Fir.arrInfo 0), v] [v] = .ok (res, H') := by
    simpa [Own.Plain.placeArr, Own.Plain.inPlace] using heval
  unfold Own.Plain.placeCopy at hplace
  cases hi1 : Own.Plain.incList H [v] with
  | none => simp [hi1] at hplace
  | some H₁ =>
    simp only [hi1, Own.Plain.consumedVals, Own.Plain.arrSig] at hplace
    rw [dropAll_nonloc_cons (fun _ hc => by cases hc),
      dropAll_cancel_inc_alloc (rest := []) hHok rfl hi1] at hplace
    simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
    obtain ⟨hsz1, _⟩ := incList_cell_exact hi1 hHok
    obtain ⟨rfl, rfl⟩ := hplace
    have h1le : 1 ≤ k.maxCap := by
      rcases hk with rfl | rfl | rfl <;>
        (unfold ElemKind.maxCap maxWordCap arrayHeaderWords; rw [IxCC.Rt.Rc.maxCellWords_eq]; decide)
    by_cases hroom : AllocRoom bump limit lists k 1
    · obtain ⟨b, m1, bump', lists', hallocRet, hd⟩ :=
        alloc_returns hfK.alloc hfK.classFor hfK.classWords h.toArrayAllocator h1le hroom
      obtain ⟨_, _, hcap1⟩ := allocClass_spec k h1le
      have hroom1 : ([] : List Word).length < k.capOfClass (allocClass k 1) := by simp; omega
      have hfitV : k.Fits wElem := by
        cases k with
        | boxed => exact ElemKind.boxed_fits wElem
        | packed pw => exact hrelV.2.1
      obtain ⟨hwElem, hwSz, _⟩ := hd.cell.push_writes hroom1 wElem
      have hcell2 := hd.cell.pushElem hroom1 hfitV
      have h24 : elemAddr b k 0 = b + 24 := by unfold elemAddr arrayPayloadOffset; simp
      simp only [List.length_nil, h24] at hwElem hwSz
      let m2 := (m1.write k.width (b + 24) wElem).write .w64 (b + 8) (UInt64.ofNat 1)
      have hfr12 : MemFrame m1 (m1.write k.width (b + 24) wElem) (CellBytes b (allocClass k 1)) := by
        rw [← h24]; exact memFrame_arrElem_write_kind (x := wElem) hd.cell hroom1
      have hfrW2 : MemFrame (m1.write k.width (b + 24) wElem) m2 (CellBytes b (allocClass k 1)) := by
        have h8 := hd.cell.shell.off8
        have h24c := hd.cell.shell.classBytes_ge_24
        have hfit := hd.cell.shell.fit
        refine (MemFrame.write _ .w64 (b + 8) (UInt64.ofNat 1)
          (by rw [h8]; simp [X86.Width.bytes]; omega)).mono ?_
        intro y hy; unfold Span at hy; rw [h8] at hy; simp [X86.Width.bytes] at hy
        exact ⟨by omega, by omega⟩
      have hfrTot : MemFrame mem m2 (fun y => AllocBytes context lists y ∨ CellBytes b (allocClass k 1) y) :=
        hd.frame.trans ((hfr12.trans hfrW2).mono (fun _ hy => Or.inr hy))
      have halloc2 : ArrayAllocator m2 context base bump' limit lists' :=
        hd.alloc.frame (hfr12.trans hfrW2) (fun y hy => hd.allocated.not_allocBytes hd.alloc y hy.1 hy.2)
      have hflV : ∀ child, .loc child ∈ [v] → ∃ cr cb, H.cell? child = some (.live cr .dyn cb) := by
        intro child hm; simp only [List.mem_singleton] at hm
        have hdv := hdupV; rw [← hm] at hdv
        cases hch : H.cell? child with
        | none => simp [CanDup, dynCount, hch] at hdv
        | some c => cases c with
          | dead => simp [CanDup, dynCount, hch] at hdv
          | live cr cm cb => cases cm with
            | static => simp [CanDup, dynCount, hch] at hdv
            | dyn => exact ⟨cr, cb, rfl⟩
      have hresH : (H₁.alloc .rc (Own.Plain.arrBody [v])).1 = .loc H.size := by
        simp only [Own.Heap.alloc, RVal.loc.injEq]; exact hsz1
      have hbal' : Balance (H.alloc .rc (Own.Plain.arrBody [v])).2
          (arrNextExternal external .push [.ctor0 (Fir.arrInfo 0), v] (.loc H.size)) [] := by
        intro loc
        have hb0 := h.idle.balance loc
        simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
          List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
        rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
        have hhc := hcons loc
        by_cases hloc : loc = H.size
        · subst hloc; rw [Own.Rc.dynCount_fresh H] at hb0
          have hrv : refsIn H.size [v] = 0 := by
            apply Own.Plain.refsIn_zero_of_avoid
            intro u hu heq; simp only [List.mem_singleton] at hu; rw [hu] at heq
            have hbm := hbndV; rw [heq] at hbm; exact Nat.lt_irrefl H.size hbm
          have hrc : refsIn H.size [.ctor0 (Fir.arrInfo 0), v] = 0 := by
            rw [show refsIn H.size [.ctor0 (Fir.arrInfo 0), v] = refsIn H.size [v] from by simp [refsIn]]
            exact hrv
          simp only [↓reduceIte, arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig,
            arrResTokens, Own.Plain.arrBody, hrv, hrc, Nat.sub_zero, Nat.add_zero]
          simp [refsIn]; omega
        · have hne' : ¬ RVal.loc H.size = RVal.loc loc := fun e => by cases e; exact hloc rfl
          have hrc : refsIn loc [.ctor0 (Fir.arrInfo 0), v] = refsIn loc [v] := by simp [refsIn]
          simp only [hloc, ↓reduceIte, arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig,
            arrResTokens, Own.Plain.arrBody, hrc, hne', refsIn, Nat.add_zero] at hhc ⊢
          omega
      obtain ⟨slots', hready'⟩ := h.install_fresh_arr hHok hk (by simp) hd.step halloc2
        (by simpa [m2, List.length_nil, h24] using hcell2) (.cons hrelV .nil)
        (fun u hu => by simp only [List.mem_singleton] at hu; rwa [hu])
        hfrTot hflV hbal'
      rw [hresH]
      exact Or.inl ⟨b, m1, m2, bump', slots', lists', hallocRet, hwElem, hwSz, hready',
        placeAddr_new _ _ _, fun l hl => by simp [placeAddr, Nat.ne_of_lt hl],
        hfrTot.readable, hfrTot.writable⟩
    · exact Or.inr (alloc_refuses hfK.alloc hfK.classFor hfK.classWords h.toArrayAllocator
        (by decide) (refused_of_not_room_kind h1le hroom))

/-- Same-kind packed `Ops.push (.packed pw)` (handles both `.w8` and `.w32`, unique room +
unique grow + shared + OOM). -/
theorem push_sameKind_packed_unified
    {P : Program} {pushFn : FunId} {opsT : Fns} {pw : X86.Width}
    (hpw : pw = .w8 ∨ pw = .w32)
    (hpushFn : P.funcs[pushFn]? = some (Ops.push opsT (.packed pw)))
    (hfP : FnsOk P opsT (.packed pw))
    {H H' : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {l refs cap : Nat} {bodyA : Body} {slotA : Slot} {xs : List Word}
    {v res : RVal} {rawW : Word}
    (hcA : H.cell? l = some (.live refs .dyn bodyA))
    (hctorA : bodyA.ctor = Fir.arrInfo bodyA.fields.length)
    (hneA : 0 < bodyA.fields.length)
    (hsmA : slotA ∈ slots) (hskA : slotA.kind = .live l) (haA : addresses l = some slotA.address)
    (hacA : ArrCell mem slotA.address refs slotA.cls cap (.packed pw) xs)
    (hrelA : ListRel (arrElemRel addresses (.packed pw)) bodyA.fields xs)
    (hrelV : arrElemRel addresses (.packed pw) v rawW)
    (hcons : ∀ k, refsIn k [.loc l, v] ≤ external k)
    (hplace : Own.Plain.placeArr H .push [.loc l, v] (bodyA.fields ++ [v]) = .ok (res, H')) :
    ArrCallOutcome P pushFn (pushEnv slotA.address rawW) H H' res addresses mem
      (arrNextExternal external .push [.loc l, v] res) context base bump limit := by
  have hkP : SupportedKind (.packed pw) := by
    rcases hpw with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  let us := bodyA.fields ++ [v]
  have husNe : 0 < us.length := by simp [us]
  obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := us) (by intro e; simp [e] at husNe)
  have hrelUs : ListRel (arrElemRel addresses (.packed pw)) us (xs ++ [rawW]) :=
    listRel_arrElemRel_append_singleton hrelA hrelV
  have hnlA := listRel_arrElemRel_packed_nonloc hrelA
  have hnlUs := listRel_arrElemRel_packed_nonloc hrelUs
  have hvbUs : ∀ u ∈ us, Own.Plain.Bounded H.size u := fun u hu => by
    cases hv : u with
    | loc ch => exact absurd hv (hnlUs u hu ch)
    | lit _ | ctor0 _ | erased => trivial
  have hrfA : ∀ k, refsIn k bodyA.fields = 0 := fun k =>
    Own.Plain.refsIn_zero_of_avoid (fun u hu => hnlA u hu k)
  have hrfUs : ∀ k, refsIn k us = 0 := fun k =>
    Own.Plain.refsIn_zero_of_avoid (fun u hu => hnlUs u hu k)
  have hrfV : ∀ k, refsIn k [v] = 0 := fun k => by
    cases hv : v with
    | loc ch => exact absurd hv (hrelV.1 ch)
    | lit _ | ctor0 _ | erased => simp [refsIn]
  have hposR : 0 < refs := (hHok l refs .dyn bodyA hcA).2.1
  have hlLt : l < H.size := Own.Proof.cell?_some hcA
  by_cases huniq : refs = 1
  · subst huniq
    have hinp : Own.Plain.inPlace H .push [.loc l, v] = some (l, []) := by
      simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA]
    have hp1 : Own.Plain.placeInPlace H us l [] = .ok (res, H') := by
      have h1 : Own.Plain.placeArr H .push [.loc l, v] us = .ok (res, H') := hplace
      rw [husEq] at h1; simpa [Own.Plain.placeArr, ← husEq, hinp] using h1
    unfold Own.Plain.placeInPlace at hp1
    cases hre : reuseCell H l (Own.Plain.arrBody us) with
    | none => simp [hre] at hp1
    | some p =>
      rcases p with ⟨r1, H1⟩
      obtain ⟨rfl, hH1eq⟩ := Own.Rc.reuseCell_of_some hcA hre
      simp only [hre, dropAll_nil_eq, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
        Prod.mk.injEq] at hp1
      obtain ⟨rfl, rfl⟩ := hp1
      have hbal1 : Balance H1 (arrNextExternal external .push [.loc l, v] (.loc H.size)) [] := by
        intro k
        have hb0 := h.idle.balance k
        simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
          List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
        have hhc := hcons k
        have heqE : edgeCount (Own.Rc.reusedHeap H l (Own.Plain.arrBody us)) k +
            refsIn k bodyA.fields = edgeCount H k + refsIn k us := by
          have h1 : Own.Rc.reusedHeap H l (Own.Plain.arrBody us) =
              ((setCell H l .dead).alloc .rc (Own.Plain.arrBody us)).2 := rfl
          rw [h1, Own.Rc.edgeCount_alloc]; simp only [Own.Plain.arrBody]
          have h2 := Own.Rc.edgeCount_free hcA k; omega
        rw [hH1eq]
        have hdyn : dynCount (Own.Rc.reusedHeap H l (Own.Plain.arrBody us)) k =
            if k = H.size then 1 else if k = l then 0 else dynCount H k := by
          unfold dynCount; rw [Own.Rc.reusedHeap_cell hlLt]
          by_cases h1 : k = H.size
          · simp [h1]
          · by_cases h2 : k = l
            · subst h2; simp [h1]
            · simp [h1, h2, Ne.symm h2]
        rw [hdyn]; rw [hrfA k, hrfUs k] at heqE
        have hconsEq : refsIn k [.loc l, v] = refsIn k [.loc l] := by
          have := hrfV k; simp only [refsIn] at this ⊢; omega
        simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, hconsEq]
        by_cases hk1 : k = H.size
        · subst hk1; rw [Own.Rc.dynCount_fresh H] at hb0
          have hneL : ¬ RVal.loc l = RVal.loc H.size := fun e => by cases e; omega
          simp only [↓reduceIte, hneL, refsIn, Nat.add_zero]; omega
        · by_cases hk2 : l = k
          · subst hk2
            have hneS : ¬ RVal.loc H.size = RVal.loc l := fun e => by cases e; exact hk1 rfl
            have hdl : dynCount H l = 1 := by simp [dynCount, hcA]
            rw [hdl] at hb0
            have hcl : refsIn l [.loc l] = 1 := by simp [refsIn]
            rw [hconsEq] at hhc; rw [hcl] at hhc ⊢
            simp only [hk1, ↓reduceIte, hneS, refsIn, Nat.add_zero]; omega
          · have hneS : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk1 rfl
            have hneL : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hk2 rfl
            have hk2' : ¬ k = l := Ne.symm hk2
            simp only [hk1, hk2', ↓reduceIte, hneS, hneL, refsIn, Nat.add_zero]; omega
      obtain ⟨sIdx, hsIdx⟩ := mem_getElem?_of_mem' hsmA
      by_cases hroom : xs.length < cap
      · obtain ⟨hpushRet, hac1⟩ := push_unique_room (x := rawW) (ctx := context) hpushFn hacA hroom hrelV.2.1
        have hfrE := memFrame_arrElem_write_kind (x := rawW) hacA hroom
        have hfrS : MemFrame (mem.write pw (elemAddr slotA.address (.packed pw) xs.length) rawW)
            ((mem.write pw (elemAddr slotA.address (.packed pw) xs.length) rawW).write .w64
              (slotA.address + 8) (UInt64.ofNat (xs.length + 1))) (CellBytes slotA.address slotA.cls) := by
          have h8 := hacA.shell.off8; have h24 := hacA.shell.classBytes_ge_24; have hfit := hacA.shell.fit
          refine (MemFrame.write _ .w64 (slotA.address + 8) (UInt64.ofNat (xs.length + 1))
            (by rw [h8]; simp [X86.Width.bytes]; omega)).mono ?_
          intro y hy; unfold Span at hy; rw [h8] at hy; simp [X86.Width.bytes] at hy
          exact ⟨by omega, by omega⟩
        obtain ⟨hready1, hprot1⟩ := h.replace_unique_arr hHok hcA hkP husNe hre hsIdx hskA haA
          hac1 hrelUs hvbUs (fun u hu => hnlUs u hu l) (hfrE.trans hfrS)
          (fun ch hm => absurd rfl (hnlUs _ hm ch)) hbal1
        exact Or.inl ⟨slotA.address, _, bump, placeAddr addresses H.size slotA.address,
          setSlot slots sIdx slotA (.live H.size), lists, 0,
          hpushRet, hready1, placeAddr_new _ _ _, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
          hprot1.readable, hprot1.writable⟩
      · have hcapEq : cap = xs.length := by have := hacA.shell.size_le; omega
        subst hcapEq
        by_cases hcan : xs.length < (ElemKind.packed pw).maxCap ∧
            AllocRoom bump limit lists (.packed pw) (growCap (.packed pw) xs.length)
        · obtain ⟨hltMax, hgrowRoom⟩ := hcan
          have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
          obtain ⟨b, mem', bump', lists', hpushRet, hacB, halloc', _, _, hpost, hstep⟩ :=
            push_grow_step (x := rawW) hpushFn hfP h.toArrayAllocator hacA hallocA hltMax hrelV.2.1 hgrowRoom
          obtain ⟨slots', hready'⟩ := h.grow_unique_arr hHok hcA hsmA hskA haA hkP husNe hre
            hstep halloc' hacB hrelUs hvbUs hpost
            (fun ch hm => absurd rfl (hnlUs _ hm ch)) hbal1
          exact Or.inl ⟨b, mem', bump', placeAddr addresses H.size b, slots', pushFree lists' slotA.cls slotA.address,
            xs.length + 4, hpushRet, hready', placeAddr_new _ _ _,
            fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'], hpost.readable, hpost.writable⟩
        · refine ArrCallOutcome.of_resource (fun rest => ⟨3, fun clock => ?_⟩)
          have href : Refused bump limit lists (.packed pw) (growCap (.packed pw) xs.length) := by
            by_cases hltMax : xs.length < (ElemKind.packed pw).maxCap
            · exact refused_of_not_room_kind (growCap_spec (.packed pw) hltMax).2
                (fun hr => hcan ⟨hltMax, hr⟩)
            · have hle := hacA.len_le_maxCap
              have heqMax : xs.length = (ElemKind.packed pw).maxCap := by omega
              left; unfold growCap
              have hm1 : 1 ≤ (ElemKind.packed pw).maxCap := by
                rcases hpw with rfl | rfl <;>
                  (unfold ElemKind.maxCap maxWordCap arrayHeaderWords; rw [IxCC.Rt.Rc.maxCellWords_eq]; decide)
              split <;> omega
          simpa [Nat.add_assoc] using
            push_grow_refuses (x := rawW) hpushFn hfP h.toArrayAllocator hacA href rest clock
  · have hsh : 1 < refs := by omega
    have hinp : Own.Plain.inPlace H .push [.loc l, v] = none := by
      simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, huniq]
    have hp1 : Own.Plain.placeCopy H .push [.loc l, v] us = .ok (res, H') := by
      have h1 : Own.Plain.placeArr H .push [.loc l, v] us = .ok (res, H') := hplace
      rw [husEq] at h1; simpa [Own.Plain.placeArr, ← husEq, hinp] using h1
    unfold Own.Plain.placeCopy at hp1
    rw [listRel_arrElemRel_packed_incList hrelUs] at hp1
    have hincV : Own.Rc.inc H v 1 = some H := by
      cases hv : v with
      | loc ch => exact absurd hv (hrelV.1 ch)
      | lit _ | ctor0 _ | erased => rfl
    simp only [Own.Plain.consumedVals, Own.Plain.arrSig] at hp1
    rw [inc_drop_cancel_shared hHok hcA hsh hincV] at hp1
    simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hp1
    obtain ⟨rfl, rfl⟩ := hp1
    by_cases hcan : xs.length < (ElemKind.packed pw).maxCap ∧
        AllocRoom bump limit lists (.packed pw) (xs.length + 1)
    · obtain ⟨hltMax, hroom⟩ := hcan
      have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
      obtain ⟨b, mem2, bump', lists', hpushRet, hcb, hca', halloc', _, _, _, hpost, hstep⟩ :=
        push_shared_packed_step (x := rawW) hpushFn hfP h.toArrayAllocator hacA hsh hallocA hltMax hrelV.2.1 hroom
      have hbalW : Balance (setCell (H.alloc .rc (Own.Plain.arrBody us)).2 l (.live (refs - 1) .dyn bodyA))
          (arrNextExternal external .push [.loc l, v] (.loc H.size)) [] := by
        intro k
        have hb0 := h.idle.balance k
        simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
          List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
        have hl1 : l < (H.alloc .rc (Own.Plain.arrBody us)).2.size := by rw [Own.Proof.alloc_size]; omega
        have hdyn : dynCount (setCell (H.alloc .rc (Own.Plain.arrBody us)).2 l (.live (refs - 1) .dyn bodyA)) k =
            if k = H.size then 1 else if l = k then refs - 1 else dynCount H k := by
          unfold dynCount; rw [setCell_cell_eq _ l _ hl1 k]
          by_cases hlk : l = k
          · subst hlk; simp [Nat.ne_of_lt hlLt]
          · simp only [hlk, ↓reduceIte]
            by_cases hk : k = H.size
            · subst hk; simp only [↓reduceIte, Own.Proof.alloc_cell]; rfl
            · simp only [hk, ↓reduceIte]
              by_cases hlt' : k < H.size
              · rw [(Own.Proof.Ext.alloc .rc H _).2 k hlt']
              · have hNone : H.cell? k = none := by
                  unfold Own.Heap.cell? Own.Heap.size at *; exact Array.getElem?_eq_none (by omega)
                rw [alloc_cell_none (by omega), hNone]
        have hedge : edgeCount (setCell (H.alloc .rc (Own.Plain.arrBody us)).2 l (.live (refs - 1) .dyn bodyA)) k =
            edgeCount H k := by
          have hcAl : (H.alloc .rc (Own.Plain.arrBody us)).2.cell? l = some (.live refs .dyn bodyA) := by
            rw [(Own.Proof.Ext.alloc .rc H _).2 l hlLt]; exact hcA
          rw [Own.Rc.edgeCount_set_count hcAl k, Own.Rc.edgeCount_alloc, Own.Plain.arrBody, hrfUs k, Nat.add_zero]
        rw [hdyn, hedge]
        have hhc := hcons k
        have hconsEq : refsIn k [.loc l, v] = refsIn k [.loc l] := by
          have := hrfV k; simp only [refsIn] at this ⊢; omega
        simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, hconsEq]
        by_cases hk : k = H.size
        · subst hk; rw [Own.Rc.dynCount_fresh H] at hb0
          have hneL : ¬ RVal.loc l = RVal.loc H.size := fun e => by cases e; omega
          simp only [↓reduceIte, hneL, refsIn, Nat.add_zero]; omega
        · by_cases hlk : l = k
          · subst hlk
            have hneS : ¬ RVal.loc H.size = RVal.loc l := fun e => by cases e; exact hk rfl
            have hdl : dynCount H l = refs := by simp [dynCount, hcA]
            rw [hdl] at hb0
            have hcl : refsIn l [.loc l] = 1 := by simp [refsIn]
            rw [hconsEq] at hhc; rw [hcl] at hhc ⊢
            simp only [hk, ↓reduceIte, hneS, refsIn, Nat.add_zero]; omega
          · have hneS : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
            have hneL : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hlk rfl
            simp only [hk, hlk, ↓reduceIte, hneS, hneL, refsIn, Nat.add_zero]; omega
      obtain ⟨slots', hready'⟩ := h.install_fresh_arr_dec hHok hkP hcA hsh haA hca'
        ⟨hctorA, hneA, hrelA⟩ hkP husNe hstep halloc' hcb hrelUs hvbUs hpost
        (fun ch hm => absurd rfl (hnlUs _ hm ch)) hbalW
      exact Or.inl ⟨b, mem2, bump', placeAddr addresses H.size b, slots', lists', xs.length + 5,
        hpushRet, hready', placeAddr_new _ _ _, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
        hpost.readable, hpost.writable⟩
    · refine ArrCallOutcome.of_resource (fun rest => ⟨3, fun clock => ?_⟩)
      have href := refused_of_not_can_kind (k := .packed pw) (n := xs.length + 1)
        (fun ⟨hle, hr⟩ => hcan ⟨by omega, hr⟩)
      simpa [Nat.add_assoc] using
        push_shared_packed_refuses (x := rawW) hpushFn hfP h.toArrayAllocator hacA hsh href rest clock

/-- Shared promotion helper for `wrapPushAdaptive` blocks 10, 11, and 15 (handles ALL 3 promotion
pairs `.w8→.w32`, `.w8→.boxed`, `.w32→.boxed`, BOTH unique and shared, in one proof!). -/
theorem push_promote_unified
    {P : Program} {t : ArrAdaptiveFns} {wrapId : Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll)
    {promoteFn widenFn : FunId} {tDst : Fns} {kSrc kDst : ElemKind}
    (hprom : P.funcs[promoteFn]? = some (promote tDst.alloc widenFn kSrc kDst))
    (hfDst : FnsOk P tDst kDst)
    (hwiden : P.funcs[widenFn]? = some (widenCopy kSrc kDst))
    (hp : WidenPair kSrc kDst)
    {H H' : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {l refs cap : Nat} {bodyA : Body} {slotA : Slot} {xs : List Word}
    {v res : RVal} {wVal : Word}
    (hcA : H.cell? l = some (.live refs .dyn bodyA))
    (hctorA : bodyA.ctor = Fir.arrInfo bodyA.fields.length)
    (hneA : 0 < bodyA.fields.length)
    (hsmA : slotA ∈ slots) (hskA : slotA.kind = .live l) (haA : addresses l = some slotA.address)
    (hacA : ArrCell mem slotA.address refs slotA.cls cap kSrc xs)
    (hrelA : ListRel (arrElemRel addresses kSrc) bodyA.fields xs)
    (hrelV : arrElemRel addresses kDst v wVal)
    (hcons : ∀ k, refsIn k [.loc l, v] ≤ external k)
    (hdupV : CanDup H v) (hbndV : Own.Plain.Bounded H.size v)
    (hplace : Own.Plain.placeArr H .push [.loc l, v] (bodyA.fields ++ [v]) = .ok (res, H')) :
    (∃ (b : Word) (mem1 mem2 mem3 : Memory) (bump' : Word)
        (slots2 : List Slot) (lists2 : Nat → List Word) (cd : Nat),
      Returns1 P promoteFn (promoteEnv slotA.address 1) mem context (xs.length + 4) b mem1 ∧
      Returns0 P t.boxed.ops.dec (decArrEnv slotA.address) mem1 context cd mem2 ∧
      loadWord mem2 .w64 .zero (b + 8) = some (UInt64.ofNat xs.length) ∧
      arrayPayloadOffset + kDst.bytes * xs.length < 2 ^ 64 ∧
      mem2.write? kDst.width (elemAddr b kDst xs.length) wVal =
        .ok (mem2.write kDst.width (elemAddr b kDst xs.length) wVal) ∧
      BinOp.eval .add .w64 (UInt64.ofNat xs.length) (UInt64.ofNat 1) =
        some (UInt64.ofNat (xs.length + 1)) ∧
      (mem2.write kDst.width (elemAddr b kDst xs.length) wVal).write? .w64 (b + 8)
        (UInt64.ofNat (xs.length + 1)) = .ok mem3 ∧
      UnifiedAllocatorReady H' (placeAddr addresses H.size b) mem3
        (arrNextExternal external .push [.loc l, v] res)
        context base bump' limit slots2 lists2 ∧
      valueWord (placeAddr addresses H.size b) res = some b ∧
      (∀ l', l' < H.size → placeAddr addresses H.size b l' = addresses l') ∧
      mem3.readable = mem.readable ∧ mem3.writable = mem.writable) ∨
    (∀ (rest : List Frame) (clock : Nat),
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk promoteFn 0 0 (promoteEnv slotA.address 1) [] :: rest))
        (clock + 3) (.resource .heap)) := by
  obtain ⟨pwSrc, rfl, _⟩ := hp.src_packed_w
  have hnl := listRel_arrElemRel_packed_nonloc hrelA
  have hextL : 1 ≤ external l := by have := hcons l; simp [refsIn] at this; omega
  have hlen64 : xs.length + 1 < 2 ^ 64 := by have := hacA.arrRead.len_lt; omega
  rcases promote_and_dec_unified hok hprom hfDst hwiden hp h hHok hcA hctorA hneA hsmA hskA haA
      hacA hrelA hextL hlen64 with
    ⟨H₂, b, mem1, mem2, bump', slots2, lists2, slotB, capB, cd,
      hpromRet, hdecRet, hdrop2, hsz2, hc2Sz, hsmB, hskB, hbEq, hcapB, hacB2, hready2,
      hrd2, hwr2⟩ | hfailProm
  · obtain ⟨rfl, rfl⟩ := push_promote_heap_eq hHok hcA hnl hdrop2 hplace
    let ys := xs.map (widenWord kDst)
    have hysLen : ys.length = xs.length := List.length_map _
    have hroomB : ys.length < capB := by omega
    have hfitV : kDst.Fits wVal := by
      cases kDst with
      | boxed => exact ElemKind.boxed_fits wVal
      | packed pw => exact hrelV.2.1
    obtain ⟨hwElem, hwSz, hbdElem⟩ := hacB2.push_writes hroomB wVal
    have hacB3 := hacB2.pushElem hroomB hfitV
    rw [hysLen] at hwElem hwSz hbdElem hacB3
    have hszLoad : loadWord mem2 .w64 .zero (b + 8) = some (UInt64.ofNat xs.length) := by
      have := hacB2.shell.size_load; rwa [hysLen] at this
    have hadd1 := binOp_add64 xs.length 1 hlen64
    let m25 := mem2.write kDst.width (elemAddr b kDst xs.length) wVal
    let mem3 := m25.write .w64 (b + 8) (UInt64.ofNat (xs.length + 1))
    have hfrE : MemFrame mem2 m25 (CellBytes b slotB.cls) :=
      memFrame_arrElem_write_kind hacB2 (by omega)
    have hfrS : MemFrame m25 mem3 (CellBytes b slotB.cls) := by
      have h8 := hacB2.shell.off8; have h24 := hacB2.shell.classBytes_ge_24; have hfit := hacB2.shell.fit
      refine (MemFrame.write _ .w64 (b + 8) (UInt64.ofNat (xs.length + 1))
        (by rw [h8]; simp [X86.Width.bytes]; omega)).mono ?_
      intro y hy; unfold Span at hy; rw [h8] at hy; simp [X86.Width.bytes] at hy
      exact ⟨by omega, by omega⟩
    have hrelB3 : ListRel (arrElemRel (placeAddr addresses H.size b) kDst)
        (bodyA.fields ++ [v]) (ys ++ [wVal]) := by
      have hvbA : ∀ u ∈ bodyA.fields, Own.Plain.Bounded H.size u := fun u hu => by
        cases hv : u with
        | loc ch => exact absurd hv (hnl u hu ch)
        | lit _ | ctor0 _ | erased => trivial
      have hrelOld := listRel_arrElemRel_placeAddr (fresh := H.size) (address := b)
        (listRel_arrElemRel_widen hp hrelA) hvbA
      have hrelV' : arrElemRel (placeAddr addresses H.size b) kDst v wVal :=
        arrElemRel_congr hrelV (placeAddr_old hbndV)
      exact listRel_arrElemRel_append_singleton hrelOld hrelV'
    have hrefsUs : ∀ k, refsIn k (bodyA.fields ++ [v]) = refsIn k [v] := fun k => by
      rw [Own.Rc.refsIn_append]
      have h1 : refsIn k bodyA.fields = 0 := Own.Plain.refsIn_zero_of_avoid (fun u hu => hnl u hu k)
      omega
    have hbal3 := promote_balance_post hHok hcA hdrop2 hready2.idle.balance hnl hrefsUs hcons
      hbndV hc2Sz hsz2 (ext' := arrNextExternal external .push [.loc l, v] (.loc H.size))
      (fun k => by simp [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens])
    have hfl3 := promote_fields_live_post (us := bodyA.fields ++ [v]) hHok hcA hnl
      (fun u hu => by simpa using hu)
      hdupV hcons h.idle.balance hdrop2
    obtain ⟨hready3, hrd3, hwr3⟩ := hready2.update_live_arr_cell hc2Sz hsmB hskB
      (by rw [hbEq]; simp [placeAddr]) hp.dst_supported rfl (by simp [Own.Plain.arrBody])
      (by rwa [hbEq]) hrelB3 (by rw [hbEq]; exact hfrE.trans hfrS) hfl3 hbal3
    exact Or.inl ⟨b, mem1, mem2, mem3, bump', slots2, lists2, cd, hpromRet, hdecRet, hszLoad,
      hbdElem, hwElem, hadd1, hwSz, hready3, placeAddr_new _ _ _,
      fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
      hrd3.trans hrd2, hwr3.trans hwr2⟩
  · exact Or.inr hfailProm

/-! ## Section 8: Packed `Ops.pop` Helper for `wrapPopAdaptive` -/

/-- Packed `Ops.pop (.packed pw)` for `xs.length ≥ 2` (handles both `.w8` and `.w32`, unique +
shared + OOM). -/
theorem pop_packed_unified
    {P : Program} {popFn : FunId} {opsT : Fns} {pw : X86.Width}
    (hpw : pw = .w8 ∨ pw = .w32)
    (hpopFn : P.funcs[popFn]? = some (Ops.pop opsT (.packed pw)))
    (hfP : FnsOk P opsT (.packed pw))
    {H H' : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {l refs cap : Nat} {bodyA : Body} {slotA : Slot} {xs : List Word} {res : RVal}
    (hcA : H.cell? l = some (.live refs .dyn bodyA))
    (hctorA : bodyA.ctor = Fir.arrInfo bodyA.fields.length)
    (hneA : 0 < bodyA.fields.length)
    (hsmA : slotA ∈ slots) (hskA : slotA.kind = .live l) (haA : addresses l = some slotA.address)
    (hacA : ArrCell mem slotA.address refs slotA.cls cap (.packed pw) xs)
    (hrelA : ListRel (arrElemRel addresses (.packed pw)) bodyA.fields xs)
    (hge2 : 2 ≤ xs.length)
    (hcons : ∀ k, refsIn k [.loc l] ≤ external k)
    (hplace : Own.Plain.placeArr H .pop [.loc l] bodyA.fields.dropLast = .ok (res, H')) :
    ArrCallOutcome P popFn (({} : Env).insert 0 slotA.address) H H' res addresses mem
      (arrNextExternal external .pop [.loc l] res) context base bump limit := by
  have hkP : SupportedKind (.packed pw) := by
    rcases hpw with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hlenEq : bodyA.fields.length = xs.length := listRel_len hrelA
  have hxsNe : xs ≠ [] := by intro e; rw [e] at hge2; simp at hge2
  have hfsNe : bodyA.fields ≠ [] := by intro e; rw [e] at hlenEq; simp at hlenEq; omega
  have husNe : 0 < bodyA.fields.dropLast.length := by simp [hlenEq]; omega
  obtain ⟨u0, us', husEq⟩ := List.exists_cons_of_ne_nil (l := bodyA.fields.dropLast)
    (by intro e; rw [e] at husNe; simp at husNe)
  have hrelDL : ListRel (arrElemRel addresses (.packed pw)) bodyA.fields.dropLast xs.dropLast :=
    listRel_arrElemRel_dropLast hrelA
  have hnlA := listRel_arrElemRel_packed_nonloc hrelA
  have hnlDL := listRel_arrElemRel_packed_nonloc hrelDL
  have hvbDL : ∀ u ∈ bodyA.fields.dropLast, Own.Plain.Bounded H.size u := fun u hu => by
    cases hv : u with
    | loc ch => exact absurd hv (hnlDL u hu ch)
    | lit _ | ctor0 _ | erased => trivial
  have hrfA : ∀ k, refsIn k bodyA.fields = 0 := fun k =>
    Own.Plain.refsIn_zero_of_avoid (fun u hu => hnlA u hu k)
  have hrfDL : ∀ k, refsIn k bodyA.fields.dropLast = 0 := fun k =>
    Own.Plain.refsIn_zero_of_avoid (fun u hu => hnlDL u hu k)
  have hposR : 0 < refs := (hHok l refs .dyn bodyA hcA).2.1
  have hlLt : l < H.size := Own.Proof.cell?_some hcA
  by_cases huniq : refs = 1
  · subst huniq
    have hlast : bodyA.fields.getLast? = some (bodyA.fields.getLast hfsNe) :=
      List.getLast?_eq_some_getLast hfsNe
    have hinp : Own.Plain.inPlace H .pop [.loc l] = some (l, [bodyA.fields.getLast hfsNe]) := by
      simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, hlast]
    have hp1 : Own.Plain.placeInPlace H bodyA.fields.dropLast l [bodyA.fields.getLast hfsNe] =
        .ok (res, H') := by
      have h1 := hplace; rw [husEq] at h1; simpa [Own.Plain.placeArr, ← husEq, hinp] using h1
    unfold Own.Plain.placeInPlace at hp1
    cases hre : reuseCell H l (Own.Plain.arrBody bodyA.fields.dropLast) with
    | none => simp [hre] at hp1
    | some p =>
      rcases p with ⟨r1, H1⟩
      obtain ⟨rfl, hH1eq⟩ := Own.Rc.reuseCell_of_some hcA hre
      simp only [hre] at hp1
      rw [dropAll_nonloc (hnlA _ (List.getLast_mem hfsNe))] at hp1
      simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hp1
      obtain ⟨rfl, rfl⟩ := hp1
      have hbal1 : Balance H1 (arrNextExternal external .pop [.loc l] (.loc H.size)) [] := by
        intro k
        have hb0 := h.idle.balance k
        simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
          List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
        have hhc := hcons k
        have heqE : edgeCount (Own.Rc.reusedHeap H l (Own.Plain.arrBody bodyA.fields.dropLast)) k +
            refsIn k bodyA.fields = edgeCount H k + refsIn k bodyA.fields.dropLast := by
          have h1 : Own.Rc.reusedHeap H l (Own.Plain.arrBody bodyA.fields.dropLast) =
              ((setCell H l .dead).alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2 := rfl
          rw [h1, Own.Rc.edgeCount_alloc]; simp only [Own.Plain.arrBody]
          have h2 := Own.Rc.edgeCount_free hcA k; omega
        rw [hH1eq]
        have hdyn : dynCount (Own.Rc.reusedHeap H l (Own.Plain.arrBody bodyA.fields.dropLast)) k =
            if k = H.size then 1 else if k = l then 0 else dynCount H k := by
          unfold dynCount; rw [Own.Rc.reusedHeap_cell hlLt]
          by_cases h1 : k = H.size
          · simp [h1]
          · by_cases h2 : k = l
            · subst h2; simp [h1]
            · simp [h1, h2, Ne.symm h2]
        rw [hdyn]; rw [hrfA k, hrfDL k] at heqE
        simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens]
        by_cases hk1 : k = H.size
        · subst hk1; rw [Own.Rc.dynCount_fresh H] at hb0
          have hneL : ¬ RVal.loc l = RVal.loc H.size := fun e => by cases e; omega
          simp only [↓reduceIte, hneL, refsIn, Nat.add_zero]; omega
        · by_cases hk2 : l = k
          · subst hk2
            have hneS : ¬ RVal.loc H.size = RVal.loc l := fun e => by cases e; exact hk1 rfl
            have hdl : dynCount H l = 1 := by simp [dynCount, hcA]
            rw [hdl] at hb0
            have hcl : refsIn l [.loc l] = 1 := by simp [refsIn]
            rw [hcl] at hhc ⊢
            simp only [hk1, ↓reduceIte, hneS, refsIn, Nat.add_zero]; omega
          · have hneS : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk1 rfl
            have hneL : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hk2 rfl
            have hk2' : ¬ k = l := Ne.symm hk2
            simp only [hk1, hk2', ↓reduceIte, hneS, hneL, refsIn, Nat.add_zero]; omega
      obtain ⟨sIdx, hsIdx⟩ := mem_getElem?_of_mem' hsmA
      obtain ⟨hpopRet, hac1⟩ := pop_unique_packed (ctx := context) hpopFn hacA hxsNe
      have hfr1 := memFrame_arrSize_write_kind (val := UInt64.ofNat (xs.length - 1)) hacA
      obtain ⟨hready1, hprot1⟩ := h.replace_unique_arr hHok hcA hkP husNe hre hsIdx hskA haA
        hac1 hrelDL hvbDL (fun u hu => hnlDL u hu l) hfr1 (fun ch hm => absurd rfl (hnlDL _ hm ch)) hbal1
      exact Or.inl ⟨slotA.address, _, bump, placeAddr addresses H.size slotA.address,
        setSlot slots sIdx slotA (.live H.size), lists, 0,
        hpopRet, hready1, placeAddr_new _ _ _, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
        hprot1.readable, hprot1.writable⟩
  · have hsh : 1 < refs := by omega
    have hinp : Own.Plain.inPlace H .pop [.loc l] = none := by
      simp [Own.Plain.inPlace, Own.Plain.uniqueBody, hcA, huniq]
    have hp1 : Own.Plain.placeCopy H .pop [.loc l] bodyA.fields.dropLast = .ok (res, H') := by
      have h1 := hplace; rw [husEq] at h1; simpa [Own.Plain.placeArr, ← husEq, hinp] using h1
    unfold Own.Plain.placeCopy at hp1
    rw [listRel_arrElemRel_packed_incList hrelDL] at hp1
    simp only [Own.Plain.consumedVals, Own.Plain.arrSig] at hp1
    have hcAlloc : (H.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2.cell? l =
        some (.live refs .dyn bodyA) := by
      rw [(Own.Proof.Ext.alloc .rc H _).2 l hlLt]; exact hcA
    rw [dropAll_loc_shared hcAlloc hsh] at hp1
    simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hp1
    obtain ⟨rfl, rfl⟩ := hp1
    by_cases hroom : AllocRoom bump limit lists (.packed pw) (xs.length - 1)
    · have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
      obtain ⟨b, mem2, bump', lists', hpopRet, hcb, hca', halloc', _, _, _, hpost, hstep⟩ :=
        pop_shared_packed_step hpopFn hfP h.toArrayAllocator hacA hsh hallocA hxsNe hroom
      have hbalW : Balance (setCell (H.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2 l
            (.live (refs - 1) .dyn bodyA))
          (arrNextExternal external .pop [.loc l] (.loc H.size)) [] := by
        intro k
        have hb0 := h.idle.balance k
        simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
          List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
        have hl1 : l < (H.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2.size := by
          rw [Own.Proof.alloc_size]; omega
        have hdyn : dynCount (setCell (H.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2 l
            (.live (refs - 1) .dyn bodyA)) k =
            if k = H.size then 1 else if l = k then refs - 1 else dynCount H k := by
          unfold dynCount; rw [setCell_cell_eq _ l _ hl1 k]
          by_cases hlk : l = k
          · subst hlk; simp [Nat.ne_of_lt hlLt]
          · simp only [hlk, ↓reduceIte]
            by_cases hk : k = H.size
            · subst hk; simp only [↓reduceIte, Own.Proof.alloc_cell]; rfl
            · simp only [hk, ↓reduceIte]
              by_cases hlt' : k < H.size
              · rw [(Own.Proof.Ext.alloc .rc H _).2 k hlt']
              · have hNone : H.cell? k = none := by
                  unfold Own.Heap.cell? Own.Heap.size at *; exact Array.getElem?_eq_none (by omega)
                rw [alloc_cell_none (by omega), hNone]
        have hedge : edgeCount (setCell (H.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2 l
            (.live (refs - 1) .dyn bodyA)) k = edgeCount H k := by
          rw [Own.Rc.edgeCount_set_count hcAlloc k, Own.Rc.edgeCount_alloc, Own.Plain.arrBody,
            hrfDL k, Nat.add_zero]
        rw [hdyn, hedge]
        have hhc := hcons k
        simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens]
        by_cases hk : k = H.size
        · subst hk; rw [Own.Rc.dynCount_fresh H] at hb0
          have hneL : ¬ RVal.loc l = RVal.loc H.size := fun e => by cases e; omega
          simp only [↓reduceIte, hneL, refsIn, Nat.add_zero]; omega
        · by_cases hlk : l = k
          · subst hlk
            have hneS : ¬ RVal.loc H.size = RVal.loc l := fun e => by cases e; exact hk rfl
            have hdl : dynCount H l = refs := by simp [dynCount, hcA]
            rw [hdl] at hb0
            have hcl : refsIn l [.loc l] = 1 := by simp [refsIn]
            rw [hcl] at hhc ⊢
            simp only [hk, ↓reduceIte, hneS, refsIn, Nat.add_zero]; omega
          · have hneS : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
            have hneL : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hlk rfl
            simp only [hk, hlk, ↓reduceIte, hneS, hneL, refsIn, Nat.add_zero]; omega
      obtain ⟨slots', hready'⟩ := h.install_fresh_arr_dec hHok hkP hcA hsh haA hca'
        ⟨hctorA, hneA, hrelA⟩ hkP husNe hstep halloc' hcb hrelDL hvbDL hpost
        (fun ch hm => absurd rfl (hnlDL _ hm ch)) hbalW
      exact Or.inl ⟨b, mem2, bump', placeAddr addresses H.size b, slots', lists', xs.length + 4,
        hpopRet, hready', placeAddr_new _ _ _, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
        hpost.readable, hpost.writable⟩
    · refine ArrCallOutcome.of_resource (fun rest => ⟨3, fun clock => ?_⟩)
      have href := refused_of_not_room_kind (by have := hacA.len_le_maxCap; omega) hroom
      simpa [Nat.add_assoc] using
        pop_shared_packed_refuses hpopFn hfP h.toArrayAllocator hacA hsh hxsNe href rest clock

/-! ## Section 9: Packed Fill Loop & Branch for `wrapReplicateAdaptive` -/

private theorem env_ins_ne {e : Env} {k1 k2 : VReg} {w : Word} (h : k1 ≠ k2) :
    (e.insert k1 w)[k2]? = e[k2]? := by
  rw [Std.HashMap.getElem?_insert]; simp [beq_false_of_ne h]

/-- Fill loop (blocks `lblLoop`, `lblBody` → `lblDone`) of `wrapReplicateAdaptive` for a packed
element kind `.packed pw` (`pw ∈ {.w8, .w32}`): zero `Procs.inc` calls, fills `n` raw elements
directly into fresh shell `b`. -/
theorem wrapReplicate_packed_loop
    {P : Program} {fn : FunId} {f : Func} (hfn : P.funcs[fn]? = some f)
    {pw : X86.Width} {lblLoop lblBody lblDone : Nat} {rVal rB rIdx rNext : VReg}
    (hLoopBlk : f.blocks[lblLoop]? = some {
      params := [rIdx],
      term := .br .ult .w64 (v rIdx) (v 2) (to lblBody) (to lblDone) })
    (hBodyBlk : f.blocks[lblBody]? = some {
      body := #[
        .store pw (Ops.elemAt (.packed pw) rB rIdx) (v rVal),
        .assign rNext (.bin .add .w64 (v rIdx) (i 1))],
      term := .jump (to lblLoop [v rNext]) })
    (hDoneBlk : f.blocks[lblDone]? = some {
      body := #[.store .w64 (cellAddr rB 8) (v 2)],
      term := .ret [v rB] })
    (hltLB : lblLoop < lblBody) (hltLD : lblLoop < lblDone)
    (hneRB : rNext ≠ rB) (hneR2 : rNext ≠ 2) (hneRVal : rNext ≠ rVal)
    (hneIB : rIdx ≠ rB) (hneI2 : rIdx ≠ 2) (hneIVal : rIdx ≠ rVal)
    {ctx b rawW : Word} {cls cap n : Nat}
    (hnCap : n ≤ cap) (hn64 : n < 2 ^ 64)
    (hfit : (ElemKind.packed pw).Fits rawW) :
    ∀ (rem j : Nat) (mem : Memory) (e : Env),
      j + rem = n →
      ArrShell mem b 1 cls cap (.packed pw) 0 →
      Elems mem b (.packed pw) (List.replicate j rawW) →
      e[2]? = some (UInt64.ofNat n) →
      e[rVal]? = some rawW →
      e[rB]? = some b →
      e[rIdx]? = some (UInt64.ofNat j) →
      ∃ (mem' : Memory) (e' : Env),
        ArrShell mem' b 1 cls cap (.packed pw) 0 ∧
        Elems mem' b (.packed pw) (List.replicate n rawW) ∧
        MemFrame mem mem' (CellBytes b cls) ∧
        e'[2]? = some (UInt64.ofNat n) ∧
        e'[rB]? = some b ∧
        ∀ rest : List Frame, Sem.Star (semStep P)
          (State.mk mem ctx (Frame.mk fn lblLoop 0 e [] :: rest)) rem
          (State.mk mem' ctx (Frame.mk fn lblDone 0 e' [] :: rest)) := by
  intro rem
  induction rem with
  | zero =>
    intro j mem e hj hsh hel h2 hrv hrb hri
    have hjEq : j = n := by omega
    subst hjEq
    have hge : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat j) = false := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt hn64]; exact decide_eq_false (Nat.lt_irrefl j)
    refine ⟨mem, e, hsh, hel, MemFrame.refl _ _, h2, hrb, fun rest => ?_⟩
    exact star_br_false_fwd hfn hLoopBlk (by simp) rfl (by simp [to, show ¬ lblDone ≤ lblLoop by omega])
      (by arg_eval) (by arg_eval) hge (evalArgs_nil _) hDoneBlk rfl (.refl _)
  | succ rem ih =>
    intro j mem e hj hsh hel h2 hrv hrb hri
    have hjLt : j < n := by omega
    have hjCap : j < cap := by omega
    have hltBr : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat n) = true := by
      rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt hn64]
      exact decide_eq_true hjLt
    obtain ⟨hja, hjb⟩ := hsh.elem_toNat hjCap
    have hfitS := hsh.fit
    have hbw : pw.bytes = (ElemKind.packed pw).bytes := rfl
    have hbwW : (ElemKind.packed pw).width.bytes = pw.bytes := rfl
    have hwr : mem.write? pw (elemAddr b (.packed pw) j) rawW =
        .ok (mem.write pw (elemAddr b (.packed pw) j) rawW) :=
      write?_ok (fun d hd => by
        have := hsh.elem_access (lo := 0) (n := cap) (by omega) j hjCap d (by rw [← hbw]; exact hd)
        simpa using this.2)
    let m1 := mem.write pw (elemAddr b (.packed pw) j) rawW
    have hfw := MemFrame.write mem pw (elemAddr b (.packed pw) j) rawW (by rw [hja]; omega)
    have hfr1 : MemFrame mem m1 (CellBytes b cls) :=
      hfw.mono (fun y hy => by unfold Span at hy; rw [hja] at hy; exact ⟨by omega, by omega⟩)
    have hsh1 : ArrShell m1 b 1 cls cap (.packed pw) 0 :=
      hfw.arrShell hsh (fun y _ hy2 hsp => by unfold Span at hsp; rw [hja] at hsp; unfold arrayPayloadOffset at hsp; omega)
    have hel1 : Elems m1 b (.packed pw) (List.replicate (j + 1) rawW) := by
      intro k hk
      simp only [List.length_replicate] at hk
      rw [List.getElem_replicate]
      by_cases hkj : k = j
      · subst hkj
        apply valAt_write
        intro d hd
        have := hsh.elem_access (lo := 0) (n := cap) (by omega) k hjCap d (by rw [← hbw]; exact hd)
        simpa using this.1
      · have hkLt : k < j := by omega
        have hold := hel k (by simp; exact hkLt)
        rw [List.getElem_replicate] at hold
        obtain ⟨hka, hkb⟩ := hsh.elem_toNat (by omega : k < cap)
        exact hfw.valAt hold (by rw [hka, hbwW]; omega)
          (fun y hy1 hy2 hsp => by
            unfold Span at hsp; rw [hja] at hsp; rw [hka] at hy1 hy2; rw [hbwW] at hy2
            have hm := Nat.mul_le_mul_left (ElemKind.packed pw).bytes (show k + 1 ≤ j by omega)
            rw [Nat.mul_add, Nat.mul_one] at hm; omega)
    have hadd1 := binOp_add64 j 1 (by omega)
    let eNext := (e.insert rNext (UInt64.ofNat (j + 1))).insert rIdx (UInt64.ofNat (j + 1))
    obtain ⟨mf, ef, hshf, helf, hfrTail, hf2, hfb, hstarTail⟩ := ih (j + 1) m1 eNext (by omega)
      hsh1 hel1 (by unfold eNext; rw [env_ins_ne hneI2, env_ins_ne hneR2]; exact h2)
      (by unfold eNext; rw [env_ins_ne hneIVal, env_ins_ne hneRVal]; exact hrv)
      (by unfold eNext; rw [env_ins_ne hneIB, env_ins_ne hneRB]; exact hrb)
      (by unfold eNext; simp)
    refine ⟨mf, ef, hshf, helf, hfr1.trans hfrTail, hf2, hfb, fun rest => ?_⟩
    have hbdE : arrayPayloadOffset + (ElemKind.packed pw).bytes * j < 2 ^ 64 := by
      have hp := hsh.payload_le; have hm := Nat.mul_le_mul_left (ElemKind.packed pw).bytes (Nat.le_of_lt hjCap)
      omega
    refine star_br_true_fwd hfn hLoopBlk (by simp) rfl (by simp [to, show ¬ lblBody ≤ lblLoop by omega])
      (by arg_eval) (by arg_eval) hltBr (evalArgs_nil _) hBodyBlk rfl ?_
    refine star_store hfn hBodyBlk (by simp) rfl (elemAt_eval hrb hri hbdE) (by arg_eval) hwr ?_
    refine star_assign hfn hBodyBlk (by simp) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) hadd1) ?_
    refine star_jump_back hfn hBodyBlk (by simp) rfl (by simp [to, show lblLoop ≤ lblBody by omega])
      (evalArgs1 (by arg_eval)) hLoopBlk rfl ?_
    exact star_cast (hstarTail rest) (by omega)

/-- Complete packed branch of `wrapReplicateAdaptive` (handles BOTH `.w8` blocks 3–6 AND `.w32`
blocks 8–11). -/
theorem wrapReplicate_packed_branch
    {P : Program} {fn : FunId} {f : Func} (hfn : P.funcs[fn]? = some f)
    {opsT : Fns} {pw : X86.Width} (hpw : pw = .w8 ∨ pw = .w32)
    (hfP : FnsOk P opsT (.packed pw))
    {lblEntry lblLoop lblBody lblDone : Nat} {rVal rB rIdx rNext : VReg}
    (hEntryBlk : f.blocks[lblEntry]? = some {
      body := #[
        .assign rVal (.bin .shr .w64 (v 1) (i 1)),
        .call [rB] opsT.alloc [v 2]],
      term := .jump (to lblLoop [i 0]) })
    (hLoopBlk : f.blocks[lblLoop]? = some {
      params := [rIdx],
      term := .br .ult .w64 (v rIdx) (v 2) (to lblBody) (to lblDone) })
    (hBodyBlk : f.blocks[lblBody]? = some {
      body := #[
        .store pw (Ops.elemAt (.packed pw) rB rIdx) (v rVal),
        .assign rNext (.bin .add .w64 (v rIdx) (i 1))],
      term := .jump (to lblLoop [v rNext]) })
    (hDoneBlk : f.blocks[lblDone]? = some {
      body := #[.store .w64 (cellAddr rB 8) (v 2)],
      term := .ret [v rB] })
    (hltEL : lblEntry < lblLoop) (hltLB : lblLoop < lblBody) (hltLD : lblLoop < lblDone)
    (hneRB : rNext ≠ rB) (hneR2 : rNext ≠ 2) (hneRVal : rNext ≠ rVal)
    (hneIB : rIdx ≠ rB) (hneI2 : rIdx ≠ 2) (hneIVal : rIdx ≠ rVal)
    (hneB2 : rB ≠ 2) (hneBVal : rB ≠ rVal) (hneVal2 : rVal ≠ 2)
    {H H' : Heap} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {n : Nat} {v res : RVal} {w0 w1 : Word} {eEntry : Env}
    (hnPos : 0 < n) (hn64 : n < 2 ^ 64)
    (hrelV : arrElemRel addresses (.packed pw) v (w1 >>> 1))
    (he1 : eEntry[1]? = some w1) (he2 : eEntry[2]? = some (UInt64.ofNat n))
    (htoEntry : ∀ rest : List Frame, Sem.Star (semStep P)
      (State.mk mem context (Frame.mk fn 0 0 (env2 w0 w1) [] :: rest)) 0
      (State.mk mem context (Frame.mk fn lblEntry 0 eEntry [] :: rest)))
    (hplace : Own.Plain.placeArr H .replicate [.lit (.nat n), v] (List.replicate n v) =
      .ok (res, H')) :
    ArrCallOutcome P fn (env2 w0 w1) H H' res addresses mem
      (arrNextExternal external .replicate [.lit (.nat n), v] res) context base bump limit := by
  have hkP : SupportedKind (.packed pw) := by
    rcases hpw with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hrelRep : ListRel (arrElemRel addresses (.packed pw))
      (List.replicate (k + 1) v) (List.replicate (k + 1) (w1 >>> 1)) :=
    listRel_arrElemRel_replicate hrelV (k + 1)
  have hnlRep := listRel_arrElemRel_packed_nonloc hrelRep
  have hrfRep : ∀ loc, refsIn loc (List.replicate (k + 1) v) = 0 := fun loc =>
    Own.Plain.refsIn_zero_of_avoid (fun u hu => hnlRep u hu loc)
  have hrfV : ∀ loc, refsIn loc [v] = 0 := fun loc => by
    cases hv : v with
    | loc ch => exact absurd hv (hrelV.1 ch)
    | lit _ | ctor0 _ | erased => simp [refsIn]
  have hp1 : Own.Plain.placeCopy H .replicate [.lit (.nat (k + 1)), v] (List.replicate (k + 1) v) =
      .ok (res, H') := by
    simpa [List.replicate_succ, Own.Plain.placeArr, Own.Plain.inPlace] using hplace
  unfold Own.Plain.placeCopy at hp1
  rw [listRel_arrElemRel_packed_incList hrelRep] at hp1
  simp only [Own.Plain.consumedVals, Own.Plain.arrSig] at hp1
  rw [dropAll_nonloc hrelV.1] at hp1
  simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hp1
  obtain ⟨rfl, rfl⟩ := hp1
  by_cases hcan : k + 1 ≤ (ElemKind.packed pw).maxCap ∧
      AllocRoom bump limit lists (.packed pw) (k + 1)
  · obtain ⟨hcapLe, hroom⟩ := hcan
    obtain ⟨b, m1, bump', lists', hallocRet, hd⟩ :=
      alloc_returns hfP.alloc hfP.classFor hfP.classWords h.toArrayAllocator hcapLe hroom
    obtain ⟨_, _, hcapK⟩ := allocClass_spec (.packed pw) hcapLe
    have hsh0 : ArrShell m1 b 1 (allocClass (.packed pw) (k + 1))
        ((ElemKind.packed pw).capOfClass (allocClass (.packed pw) (k + 1))) (.packed pw) 0 := by
      have := hd.cell.shell; rwa [List.length_nil] at this
    have hel0 : Elems m1 b (.packed pw) (List.replicate 0 (w1 >>> 1)) := fun _ hj => by simp at hj
    let eLoop0 := ((eEntry.insert rVal (w1 >>> 1)).insert rB b).insert rIdx (UInt64.ofNat 0)
    obtain ⟨mf, ef, hshf, helf, hfrLoop, hf2, hfb, hstarLoop⟩ :=
      wrapReplicate_packed_loop hfn hLoopBlk hBodyBlk hDoneBlk hltLB hltLD hneRB hneR2 hneRVal hneIB hneI2 hneIVal
        hcapK hn64 hrelV.2.1 (k + 1) 0 m1 eLoop0 (by omega) hsh0 hel0
        (by unfold eLoop0; rw [env_ins_ne hneI2, env_ins_ne hneB2, env_ins_ne hneVal2]; exact he2)
        (by unfold eLoop0; rw [env_ins_ne hneIVal, env_ins_ne hneBVal]; simp)
        (by unfold eLoop0; rw [env_ins_ne hneIB]; simp)
        (by unfold eLoop0; simp)
    obtain ⟨hwSz, hacF, hfwSz⟩ := hshf.fill (n := k + 1) helf
      (fun y hy => by rw [List.mem_replicate] at hy; rw [hy.2]; exact hrelV.2.1)
      (by simpa using hcapK) (by simp)
    let mDone := mf.write .w64 (b + 8) (UInt64.ofNat (k + 1))
    have hfrSz : MemFrame mf mDone (CellBytes b (allocClass (.packed pw) (k + 1))) := by
      have h8 := hshf.off8; have h24 := hshf.classBytes_ge_24; have hfit := hshf.fit
      exact hfwSz.mono (fun y hy => by unfold Span at hy; rw [h8] at hy; simp [X86.Width.bytes] at hy; exact ⟨by omega, by omega⟩)
    have hfrBody : MemFrame m1 mDone (CellBytes b (allocClass (.packed pw) (k + 1))) :=
      hfrLoop.trans hfrSz
    have hfrTot : MemFrame mem mDone (fun y => AllocBytes context lists y ∨
        CellBytes b (allocClass (.packed pw) (k + 1)) y) :=
      hd.frame.trans (hfrBody.mono (fun _ hy => Or.inr hy))
    have hallocDone : ArrayAllocator mDone context base bump' limit lists' :=
      hd.alloc.frame hfrBody (fun y hy => hd.allocated.not_allocBytes hd.alloc y hy.1 hy.2)
    have hvbRep : ∀ u ∈ List.replicate (k + 1) v, Own.Plain.Bounded H.size u := fun u hu => by
      cases hv : u with
      | loc ch => exact absurd hv (hnlRep u hu ch)
      | lit _ | ctor0 _ | erased => trivial
    have hbal' : Balance (H.alloc .rc (Own.Plain.arrBody (List.replicate (k + 1) v))).2
        (arrNextExternal external .replicate [.lit (.nat (k + 1)), v] (.loc H.size)) [] := by
      intro loc
      have hb0 := h.idle.balance loc
      simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
        List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
      rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc, Own.Plain.arrBody, hrfRep loc, Nat.add_zero]
      simp only [arrNextExternal, Own.Plain.consumedVals, Own.Plain.arrSig, arrResTokens, hrfV loc, Nat.sub_zero]
      by_cases hloc : loc = H.size
      · subst hloc; rw [Own.Rc.dynCount_fresh H] at hb0; simp [refsIn]; omega
      · have hne' : ¬ RVal.loc H.size = RVal.loc loc := fun e => by cases e; exact hloc rfl
        simp [hloc, hne', refsIn]; omega
    obtain ⟨slots', hready'⟩ := h.install_fresh_arr hHok hkP (by simp) hd.step hallocDone hacF
      hrelRep hvbRep hfrTot (fun ch hm => absurd rfl (hnlRep _ hm ch)) hbal'
    refine Or.inl ⟨b, mDone, bump', placeAddr addresses H.size b, slots', lists', k + 4, ?_,
      hready', placeAddr_new _ _ _, fun l' hl' => by simp [placeAddr, Nat.ne_of_lt hl'],
      hfrTot.readable, hfrTot.writable⟩
    refine returns1_of_star (lbl := lblDone) (env' := ef) hfn hDoneBlk rfl (by arg_eval) (fun rest => ?_)
    refine star_trans0 (htoEntry rest) ?_
    refine star_assign hfn hEntryBlk (by simp) rfl (rhs_bin_eval (by arg_eval) (by arg_eval) binOp_shr1) ?_
    refine star_call1_wrap (c' := k + 1) hfn hEntryBlk (by simp) rfl
      (evalArgs1 (by simp only [Arg.eval, Procs.v]; rw [env_ins_ne hneVal2]; exact he2))
      hfP.alloc rfl hallocRet ?_ (by omega)
    refine star_jump_fwd hfn hEntryBlk (by simp) rfl (by simp [to, show ¬ lblLoop ≤ lblEntry by omega])
      (evalArgs1 (by arg_eval)) hLoopBlk rfl ?_
    refine (hstarLoop rest).trans (c' := 0) ?_
    exact star_store hfn hDoneBlk (by simp) rfl (cellAddr_eval_8 hfb) (by arg_eval) hwSz (.refl _)
  · refine ArrCallOutcome.of_resource (fun rest => ⟨3, fun clock => ?_⟩)
    have hpre : Sem.Star (semStep P)
        (State.mk mem context (Frame.mk fn 0 0 (env2 w0 w1) [] :: rest)) 0
        (State.mk mem context (Frame.mk fn lblEntry 1 (eEntry.insert rVal (w1 >>> 1)) [] :: rest)) :=
      (htoEntry rest).trans (star_assign hfn hEntryBlk (by simp) rfl
        (rhs_bin_eval (by arg_eval) (by arg_eval) binOp_shr1) (.refl _))
    have hcall := reaches_call (lbl := lblEntry) (pos := 1) (env := eEntry.insert rVal (w1 >>> 1))
      (rest := rest) (k := clock + 2) hfn hEntryBlk (by simp) rfl
      (evalArgs1 (by simp only [Arg.eval, Procs.v]; rw [env_ins_ne hneVal2]; exact he2))
      hfP.alloc rfl
      (alloc_refuses hfP.alloc hfP.classFor hfP.classWords h.toArrayAllocator hn64
        (refused_of_not_can_kind hcan) _ clock)
    have hcomb := Sem.Reaches.star hpre hcall
    rwa [show clock + 2 + 1 + 0 = clock + 3 by omega] at hcomb

end IxCC.Rt.Rc.Array
