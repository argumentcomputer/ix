import IxCC.Rt.Rc.SpaceBound
import IxCC.Rt.Rc.Gen.Proof.AllocTotal
import IxCC.Rt.Rc.Gen.Proof.ReadyOperations

/-! # Allocator Space-Bound Proofs (`IxCC.Rt.Rc.Proof.SpaceBound`)

Proves the P1 Stage O5 space-bound theorems directly over IxCC's 71-class verified RC allocator
(`IxCC.Rt.Rc.Gen.AllocatorReady`, `ArenaPartition`, `ReleaseInvariant`, `reserve_free`,
`reserve_bump`) and `IxCC.Own.Rc`:

- **`T4` (`stepBoundary_leakFree`, `promptness_implies_stepBoundary_leakFree`):** Every live cell
  in an acyclic balanced RC heap at a step boundary is reachable from the retained step roots;
  when `roots = []`, zero live bytes remain and 100% of bumped storage resides on the free lists.
- **`T5` (`arenaPartition_totalSlotBytes_eq_bumpUsed`, `releaseInvariant_freeListBytes_eq_freeSlotBytes`,
  `allocatorReady_highWater`, `allocator_highWater_le`):** Exact byte-level physical accounting
  across all 71 size classes and segregated free lists.
- **Class recycling (`gen_recycle_reuses_class`, `recycle_reuses_class`):** Both on IxCC's real
  LIR `Gen.allocProgram` (`reserve_free`) and on `RcArena`: popping a recycled cell of class `c`
  succeeds without advancing the bump pointer.
- **`T6` (`tier3Tight_bounded_forever`, `tier3Tight_stepMachine_bounded_forever`):** Any
  multi-step execution (or `IxCC.Sys.Prog.StepMachine`) satisfying `Tier3Tight need` executes
  for arbitrarily many steps `k : Nat` with zero `.oom` (`.resource .heap`) failure inside any
  fixed region `R ≥ profileBytes need`.
- **Separation (`immortal_vs_rc_separation`, `a1_immortal_vs_rc_separation`):** Constructive
  separation proving an immortal bump heap MUST fail with `.oom` once `k * stepMin > R`, while
  the freeing RC heap succeeds for ALL `k : Nat` with flat peak `bump ≤ profileBytes need ≤ R`.
-/

set_option autoImplicit false

namespace IxCC.Rt.Rc.SpaceBound

open IxCC.Lir (Word)
open IxCC.Rt.Rc
open IxCC.Rt.Rc.Procs (Slot SlotKind AddressMap)
open IxCC.Own (Heap RVal Body OMode Cell)
open IxCC.Own.Rc (Balance HeapOk refsIn dynCount edgeCount fieldRefs total)
open IxCC.Sys (Prog Action Answer)

/-! ## 1. Basic List & Class-Profile Lemmas -/

private theorem mem_allClasses_iff (c : Nat) :
    c ∈ allClasses ↔ validClass c := by
  simp only [allClasses, validClass, List.mem_range'_1]
  omega

private theorem nodup_allClasses : allClasses.Nodup := by
  unfold allClasses
  exact List.nodup_range'

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

private theorem sum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx := h x List.mem_cons_self
      have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      omega

private theorem sum_map_eq {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) :
    (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem sum_map_zero {α : Type} (xs : List α) :
    (xs.map fun _ => (0 : Nat)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [ih]

private theorem sum_map_ite_eq {α : Type} [DecidableEq α] (xs : List α) (a : α) (f : α → Nat)
    (hnd : xs.Nodup) (hmem : a ∈ xs) :
    (xs.map fun x => if x = a then f x else 0).sum = f a := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hxa : x = a
      · subst hxa
        have hrest : (xs.map fun y => if y = x then f y else 0).sum = 0 := by
          rw [sum_map_eq xs _ (fun _ => 0)]
          · exact sum_map_zero xs
          · intro y hy
            have hne : y ≠ x := fun he => hnd.1 (he ▸ hy)
            simp [hne]
        simp [hrest]
      · have hne : x ≠ a := hxa
        have hmem' : a ∈ xs := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact absurd rfl hne
          · exact h
        simp [hne, ih hnd.2 hmem']

private theorem sum_map_ite_eq_comm {α : Type} [DecidableEq α] (xs : List α) (a : α) (f : α → Nat)
    (hnd : xs.Nodup) (hmem : a ∈ xs) :
    (xs.map fun x => if a = x then f x else 0).sum = f a := by
  have heq : (xs.map fun x => if a = x then f x else 0).sum =
      (xs.map fun x => if x = a then f x else 0).sum := by
    apply sum_map_eq
    intro x _
    by_cases h : x = a
    · subst h; simp
    · have h' : a ≠ x := fun e => h e.symm
      simp [h, h']
  rw [heq]
  exact sum_map_ite_eq xs a f hnd hmem

theorem profileBytes_zero : profileBytes profileZero = 0 := by
  unfold profileBytes profileZero
  simpa using sum_map_zero allClasses

theorem profileBytes_mono {P Q : ClassProfile} (h : ProfileLe P Q) :
    profileBytes P ≤ profileBytes Q := by
  unfold profileBytes
  apply sum_map_le
  intro c hc
  exact Nat.mul_le_mul_right _ (h c ((mem_allClasses_iff c).mp hc))

theorem profileBytes_congr {P Q : ClassProfile} (h : ProfileEq P Q) :
    profileBytes P = profileBytes Q := by
  unfold profileBytes
  apply sum_map_eq
  intro c hc
  rw [h c ((mem_allClasses_iff c).mp hc)]

theorem profileBytes_add (P Q : ClassProfile) :
    profileBytes (profileAdd P Q) = profileBytes P + profileBytes Q := by
  unfold profileBytes profileAdd
  have h1 : (allClasses.map fun c => (P c + Q c) * classBytes c).sum =
      (allClasses.map fun c => P c * classBytes c + Q c * classBytes c).sum := by
    apply sum_map_eq
    intro c _
    exact Nat.add_mul (P c) (Q c) (classBytes c)
  rw [h1, sum_map_add]

theorem profileBytes_inc {P : ClassProfile} {c : Nat} (hc : validClass c) :
    profileBytes (profileInc P c) = profileBytes P + classBytes c := by
  unfold profileBytes profileInc
  have hmem : c ∈ allClasses := (mem_allClasses_iff c).mpr hc
  have h1 : (allClasses.map fun x => (if x = c then P c + 1 else P x) * classBytes x).sum =
      (allClasses.map fun x => P x * classBytes x + (if x = c then classBytes x else 0)).sum := by
    apply sum_map_eq
    intro x _
    by_cases hxc : x = c
    · subst hxc; simp [Nat.add_mul]
    · simp [hxc]
  rw [h1, sum_map_add, sum_map_ite_eq allClasses c classBytes nodup_allClasses hmem]

theorem profileBytes_dec {P : ClassProfile} {c : Nat} (hc : validClass c) (hpos : 0 < P c) :
    profileBytes (profileDec P c) + classBytes c = profileBytes P := by
  have hinc : ProfileEq (profileInc (profileDec P c) c) P := by
    intro x _
    by_cases hxc : x = c
    · subst hxc; simp only [profileInc, profileDec, ite_true]; omega
    · simp only [profileInc, profileDec, ite_eq_right hxc]
  rw [← profileBytes_inc hc, profileBytes_congr hinc]

theorem profileLe_refl (P : ClassProfile) : ProfileLe P P :=
  fun _ _ => Nat.le_refl _

theorem profileLe_trans {P Q R : ClassProfile} (h1 : ProfileLe P Q) (h2 : ProfileLe Q R) :
    ProfileLe P R :=
  fun c hc => Nat.le_trans (h1 c hc) (h2 c hc)

theorem profileEq_refl (P : ClassProfile) : ProfileEq P P :=
  fun _ _ => rfl

theorem profileEq_symm {P Q : ClassProfile} (h : ProfileEq P Q) : ProfileEq Q P :=
  fun c hc => (h c hc).symm

theorem profileEq_trans {P Q R : ClassProfile} (h1 : ProfileEq P Q) (h2 : ProfileEq Q R) :
    ProfileEq P R :=
  fun c hc => Eq.trans (h1 c hc) (h2 c hc)

theorem profileLeBool_iff (P Q : ClassProfile) :
    profileLeBool P Q = true ↔ ProfileLe P Q := by
  simp only [profileLeBool, List.all_eq_true, decide_eq_true_eq, ProfileLe, mem_allClasses_iff]

/-! ## 2. Physical 71-Class Slot Accounting (`T5` over Real `Gen.ArenaPartition` & `Gen.AllocatorReady`) -/

/-- Every slot belongs to exactly one of the four disjoint kinds: live, free, pending, reserved. -/
theorem slotBytes_partition (slots : List Slot) :
    liveBytes slots + freeSlotBytes slots + pendingBytes slots + reservedBytes slots =
      totalSlotBytes slots := by
  induction slots with
  | nil => simp [liveBytes, freeSlotBytes, pendingBytes, reservedBytes, totalSlotBytes]
  | cons s ss ih =>
      cases hk : s.kind <;>
        simp [liveBytes, freeSlotBytes, pendingBytes, reservedBytes, totalSlotBytes,
          isLiveSlot, isFreeSlot, isPendingSlot, isReservedSlot, hk] at ih ⊢ <;>
        omega

/-- At an idle step boundary (`BoundaryIdle`), pending and reserved bytes are identically zero. -/
theorem boundaryIdle_bytes_eq {slots : List Slot} (h : BoundaryIdle slots) :
    pendingBytes slots = 0 ∧ reservedBytes slots = 0 ∧
      liveBytes slots + freeSlotBytes slots = totalSlotBytes slots := by
  have hp : pendingBytes slots = 0 := by
    unfold pendingBytes
    have hf : slots.filter isPendingSlot = [] := by
      rw [List.filter_eq_nil_iff]
      intro s hs
      have := (h s hs).1
      simp [this]
    simp [hf]
  have hr : reservedBytes slots = 0 := by
    unfold reservedBytes
    have hf : slots.filter isReservedSlot = [] := by
      rw [List.filter_eq_nil_iff]
      intro s hs
      have := (h s hs).2
      simp [this]
    simp [hf]
  have hpart := slotBytes_partition slots
  exact ⟨hp, hr, by omega⟩

/-! ### Exact interval-covering byte count for `Gen.ArenaPartition` -/

private def inInterval (lo w x : Nat) : Bool :=
  decide (lo ≤ x ∧ x < lo + w)

private def coveredBy (slots : List Slot) (x : Nat) : Bool :=
  slots.any fun s => inInterval s.address.toNat (slotBytes s) x

private theorem filter_inInterval_length (base len a w : Nat)
    (hlo : base ≤ a) (hhi : a + w ≤ base + len) :
    ((List.range len).filter fun off => inInterval a w (base + off)).length = w := by
  induction len generalizing w with
  | zero =>
      have hw : w = 0 := by omega
      subst hw
      simp
  | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append]
      by_cases hw0 : w = 0
      · subst hw0
        have hfalse : ∀ off, inInterval a 0 (base + off) = false := by
          intro off; simp [inInterval]
        simp [hfalse]
      · by_cases hfit : a + w ≤ base + n
        · have hlast : inInterval a w (base + n) = false := by
            simp only [inInterval, decide_eq_false_iff_not]; omega
          simp [hlast, ih w hfit]
        · have heq : a + w = base + n + 1 := by omega
          have hlast : inInterval a w (base + n) = true := by
            simp only [inInterval, decide_eq_true_eq]; omega
          have hprefix : (List.range n).filter (fun off => inInterval a w (base + off)) =
              (List.range n).filter (fun off => inInterval a (w - 1) (base + off)) := by
            apply List.filter_congr
            intro off hoff
            rw [List.mem_range] at hoff
            simp only [inInterval]
            by_cases h1 : a ≤ base + off <;> simp [h1] <;> omega
          rw [hprefix, ih (w - 1) (by omega)]
          simp [hlast]
          omega

private theorem filter_or_disjoint {α : Type} (xs : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ xs, !(p x && q x)) :
    (xs.filter fun x => p x || q x).length =
      (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := hdisj x List.mem_cons_self
      have hxs := ih fun y hy => hdisj y (List.mem_cons_of_mem _ hy)
      cases hp : p x <;> cases hq : q x <;> simp [hp, hq] at hx ⊢ <;> omega

private theorem covered_length_eq_totalSlotBytes (base len : Nat) (slots : List Slot)
    (hval : ∀ s ∈ slots, base ≤ s.address.toNat ∧ s.address.toNat + slotBytes s ≤ base + len)
    (hdisj : ∀ (i j : Nat) (si sj : Slot), slots[i]? = some si → slots[j]? = some sj → i ≠ j →
      si.address.toNat + slotBytes si ≤ sj.address.toNat ∨
        sj.address.toNat + slotBytes sj ≤ si.address.toNat) :
    ((List.range len).filter fun off => coveredBy slots (base + off)).length =
      totalSlotBytes slots := by
  induction slots with
  | nil =>
      simp [coveredBy, totalSlotBytes]
  | cons s ss ih =>
      have hs := hval s List.mem_cons_self
      have hss_val : ∀ t ∈ ss, base ≤ t.address.toNat ∧ t.address.toNat + slotBytes t ≤ base + len :=
        fun t ht => hval t (List.mem_cons_of_mem _ ht)
      have hss_disj : ∀ (i j : Nat) (si sj : Slot), ss[i]? = some si → ss[j]? = some sj → i ≠ j →
          si.address.toNat + slotBytes si ≤ sj.address.toNat ∨
            sj.address.toNat + slotBytes sj ≤ si.address.toNat := by
        intro i j si sj hi hj hne
        exact hdisj (i + 1) (j + 1) si sj (by simpa using hi) (by simpa using hj) (by omega)
      have hsep : ∀ off ∈ List.range len,
          !(inInterval s.address.toNat (slotBytes s) (base + off) && coveredBy ss (base + off)) := by
        intro off _
        cases h1 : inInterval s.address.toNat (slotBytes s) (base + off)
        · simp
        · cases h2 : coveredBy ss (base + off)
          · simp
          · exfalso
            simp only [inInterval, decide_eq_true_eq] at h1
            simp only [coveredBy, List.any_eq_true] at h2
            obtain ⟨t, ht, hti⟩ := h2
            simp only [inInterval, decide_eq_true_eq] at hti
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
            have hd := hdisj 0 (j + 1) s ss[j] rfl
              (by simp [List.getElem?_eq_getElem hj]) (by omega)
            omega
      have hstep : ((List.range len).filter fun off => coveredBy (s :: ss) (base + off)).length =
          ((List.range len).filter fun off => inInterval s.address.toNat (slotBytes s) (base + off)).length +
          ((List.range len).filter fun off => coveredBy ss (base + off)).length := by
        simpa only [coveredBy, List.any_cons] using
          filter_or_disjoint (List.range len)
            (fun off => inInterval s.address.toNat (slotBytes s) (base + off))
            (fun off => coveredBy ss (base + off)) hsep
      rw [hstep, filter_inInterval_length base len s.address.toNat (slotBytes s) hs.1 hs.2,
        ih hss_val hss_disj]
      simp [totalSlotBytes]

/-- Exact byte accounting for IxCC's real 71-class `Gen.ArenaPartition`: the sum of `slotBytes`
across every slot in the partition equals `bumpUsed base bump` with zero gap or overlap. -/
theorem arenaPartition_totalSlotBytes_eq_bumpUsed {nc : Bool} {cmax : Nat}
    {heap : Heap nc} {addresses : AddressMap} {base bump limit : Word} {slots : List Slot}
    (hp : Gen.ArenaPartition cmax heap addresses base bump limit slots) :
    totalSlotBytes slots = bumpUsed base bump := by
  have hb := hp.bounds
  have hval : ∀ s ∈ slots,
      base.toNat ≤ s.address.toNat ∧
        s.address.toNat + slotBytes s ≤ base.toNat + bumpUsed base bump := by
    intro s hs
    have hv := hp.valid s hs
    unfold slotBytes classBytes bumpUsed
    omega
  have hdisj : ∀ (i j : Nat) (si sj : Slot), slots[i]? = some si → slots[j]? = some sj → i ≠ j →
      si.address.toNat + slotBytes si ≤ sj.address.toNat ∨
        sj.address.toNat + slotBytes sj ≤ si.address.toNat := by
    intro i j si sj hi hj hne
    simpa only [slotBytes, classBytes] using hp.disjoint i j si sj hi hj hne
  have hcov := covered_length_eq_totalSlotBytes base.toNat (bumpUsed base bump) slots hval hdisj
  have hall : (List.range (bumpUsed base bump)).filter
      (fun off => coveredBy slots (base.toNat + off)) = List.range (bumpUsed base bump) := by
    rw [List.filter_eq_self]
    intro off hoff
    rw [List.mem_range] at hoff
    have hlt : base.toNat + off < bump.toNat := by unfold bumpUsed at hoff; omega
    obtain ⟨s, hs, hlo, hhi⟩ := hp.accounted (base.toNat + off) (by omega) hlt
    simp only [coveredBy, List.any_eq_true]
    exact ⟨s, hs, by simp [inInterval, slotBytes, classBytes, hlo, hhi]⟩
  rw [hall, List.length_range] at hcov
  exact hcov.symm

/-! ### Exact 71-class free-list byte bijection (`freeListBytes = freeSlotBytes`) -/

private theorem mem_erase_of_nodup' {α : Type} [DecidableEq α] {ys : List α} {x a : α}
    (hy : ys.Nodup) : a ∈ ys.erase x ↔ a ≠ x ∧ a ∈ ys := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
      rw [List.nodup_cons] at hy
      by_cases hxy : y = x
      · subst hxy
        simp only [List.erase_cons_head, List.mem_cons]
        constructor
        · intro ha
          exact ⟨fun he => hy.1 (he ▸ ha), Or.inr ha⟩
        · intro ⟨hne, hmem⟩
          rcases hmem with rfl | h
          · exact absurd rfl hne
          · exact h
      · have hne : (y == x) = false := beq_false_of_ne hxy
        simp [hne, ih hy.2]
        constructor
        · intro h
          rcases h with rfl | ⟨hax, hays⟩
          · exact ⟨hxy, Or.inl rfl⟩
          · exact ⟨hax, Or.inr hays⟩
        · intro ⟨hax, hmem⟩
          rcases hmem with rfl | hays
          · exact Or.inl rfl
          · exact Or.inr ⟨hax, hays⟩

private theorem nodup_length_eq_of_mem_iff {α : Type} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) :
    xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          have := (hiff y).mpr List.mem_cons_self
          cases this
  | cons x xs ih =>
      rw [List.nodup_cons] at hx
      have hxy : x ∈ ys := (hiff x).mp List.mem_cons_self
      have hy' : (ys.erase x).Nodup := hy.erase x
      have hiff' : ∀ a, a ∈ xs ↔ a ∈ ys.erase x := by
        intro a
        rw [mem_erase_of_nodup' hy]
        constructor
        · intro ha
          have hne : a ≠ x := fun he => hx.1 (he ▸ ha)
          exact ⟨hne, (hiff a).mp (List.mem_cons_of_mem _ ha)⟩
        · intro ⟨hne, hay⟩
          rcases List.mem_cons.mp ((hiff a).mpr hay) with rfl | h
          · exact absurd rfl hne
          · exact h
      have hlen := ih hx.2 hy' hiff'
      have herase : (ys.erase x).length + 1 = ys.length := by
        rw [List.length_erase_of_mem hxy]
        have hpos : 0 < ys.length := List.length_pos_of_mem hxy
        omega
      simp only [List.length_cons]
      omega

private theorem arenaPartition_nodup_addresses {nc : Bool} {cmax : Nat}
    {heap : Heap nc} {addresses : AddressMap} {base bump limit : Word} {slots : List Slot}
    (hp : Gen.ArenaPartition cmax heap addresses base bump limit slots) :
    (slots.map Slot.address).Nodup := by
  rw [List.Nodup, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hlt heq
  have hsi : slots[i]? = some slots[i] := List.getElem?_eq_getElem hi
  have hsj : slots[j]? = some slots[j] := List.getElem?_eq_getElem hj
  have hvi := hp.valid slots[i] (List.getElem_mem hi)
  have hvj := hp.valid slots[j] (List.getElem_mem hj)
  have hdisj := hp.disjoint i j slots[i] slots[j] hsi hsj (by omega)
  rw [heq] at hdisj
  omega

private theorem sum_slots_by_class (xs : List Slot)
    (hcls : ∀ s ∈ xs, validClass s.cls) :
    (xs.map slotBytes).sum =
      (allClasses.map fun c => (xs.filter fun s => decide (s.cls = c)).length * classBytes c).sum := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil, Nat.zero_mul]
      exact (sum_map_zero allClasses).symm
  | cons s ss ih =>
      have hs := hcls s List.mem_cons_self
      have hss := ih fun t ht => hcls t (List.mem_cons_of_mem _ ht)
      have hmem : s.cls ∈ allClasses := (mem_allClasses_iff s.cls).mpr hs
      simp only [List.map_cons, List.sum_cons, hss]
      have hstep :
          (allClasses.map fun c =>
            ((s :: ss).filter fun t => decide (t.cls = c)).length * classBytes c).sum =
          (allClasses.map fun c =>
            (if s.cls = c then classBytes c else 0) +
              (ss.filter fun t => decide (t.cls = c)).length * classBytes c).sum := by
        apply sum_map_eq
        intro c _
        by_cases he : s.cls = c
        · simp [he, Nat.add_mul, Nat.add_comm]
        · simp [he]
      rw [hstep, sum_map_add, sum_map_ite_eq_comm allClasses s.cls classBytes nodup_allClasses hmem]
      rfl

/-- Exact 71-class free-list byte bijection on IxCC's real `Gen.ReleaseInvariant`: the sum of
`(lists c).length * classBytes c` over all 71 classes equals `freeSlotBytes slots`. -/
theorem releaseInvariant_freeListBytes_eq_freeSlotBytes {nc : Bool} {cmax : Nat}
    {heap : Heap nc} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {current : Option RVal} {frames : List Procs.CursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (hr : Gen.ReleaseInvariant cmax heap addresses mem external current frames
      context base bump limit slots lists) :
    freeListBytes lists = freeSlotBytes slots := by
  have hcls_free : ∀ s ∈ slots.filter isFreeSlot, validClass s.cls := by
    intro s hs
    have hmem := (List.mem_filter.mp hs).1
    have hv := hr.partition.valid s hmem
    exact ⟨hv.1, hv.2.1⟩
  have hby := sum_slots_by_class (slots.filter isFreeSlot) hcls_free
  unfold freeSlotBytes freeListBytes
  rw [hby]
  apply sum_map_eq
  intro c _
  congr 1
  let freeC := (slots.filter isFreeSlot).filter fun s => decide (s.cls = c)
  have hsub : freeC.Sublist slots :=
    (List.filter_sublist).trans List.filter_sublist
  have hnd_addrs : (freeC.map Slot.address).Nodup :=
    (arenaPartition_nodup_addresses hr.partition).sublist (hsub.map Slot.address)
  have hiff : ∀ a, a ∈ lists c ↔ a ∈ freeC.map Slot.address := by
    intro a
    constructor
    · intro ha
      obtain ⟨s, hs, haddr, hsc, hkind⟩ := hr.free_placed c a ha
      rw [List.mem_map]
      refine ⟨s, ?_, haddr⟩
      simp only [freeC, List.mem_filter, isFreeSlot, hkind, decide_eq_true_eq]
      exact ⟨⟨hs, trivial⟩, hsc⟩
    · intro ha
      rw [List.mem_map] at ha
      obtain ⟨s, hs, rfl⟩ := ha
      simp only [freeC, List.mem_filter, decide_eq_true_eq] at hs
      have hkind : s.kind = .free := by
        cases hk : s.kind <;> simp [isFreeSlot, hk] at hs
        rfl
      rw [← hs.2]
      exact (hr.free_exact s hs.1.1).mp hkind
  have hlen := nodup_length_eq_of_mem_iff (hr.free_distinct c) hnd_addrs hiff
  simpa [freeC, List.length_map] using hlen

/-- `T5` (Physical high-water on IxCC's real 71-class `Gen.AllocatorReady`): exact slot
accounting and bump bound inside `regionCapacity base limit`. -/
theorem allocatorReady_highWater {nc : Bool} {cmax : Nat}
    {heap : Heap nc} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (ha : Gen.AllocatorReady cmax heap addresses mem external context base bump limit slots lists) :
    AllocatorHighWater slots base bump limit (bumpUsed base bump) ∧
      liveBytes slots + freeListBytes lists + pendingBytes slots + reservedBytes slots =
        bumpUsed base bump ∧
      bumpUsed base bump ≤ regionCapacity base limit := by
  have htot := arenaPartition_totalSlotBytes_eq_bumpUsed ha.idle.partition
  have hpart := slotBytes_partition slots
  have hfree := releaseInvariant_freeListBytes_eq_freeSlotBytes ha.idle
  have hb := ha.idle.partition.bounds
  have hcap : bumpUsed base bump ≤ regionCapacity base limit := by
    unfold bumpUsed regionCapacity; omega
  refine ⟨⟨Nat.le_refl _, hcap, by omega⟩, by omega, hcap⟩

/-- At an idle step boundary on `Gen.AllocatorReady`, every bumped byte is either live or on
one of the 71 free lists: `liveBytes slots + freeListBytes lists = bumpUsed base bump`. -/
theorem allocatorReady_idle_accounting {nc : Bool} {cmax : Nat}
    {heap : Heap nc} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (ha : Gen.AllocatorReady cmax heap addresses mem external context base bump limit slots lists)
    (hidle : BoundaryIdle slots) :
    liveBytes slots + freeListBytes lists = bumpUsed base bump ∧
      liveBytes slots ≤ bumpUsed base bump ∧
      bumpUsed base bump ≤ regionCapacity base limit := by
  obtain ⟨_, hsum, hcap⟩ := allocatorReady_highWater ha
  obtain ⟨hp, hr, _⟩ := boundaryIdle_bytes_eq hidle
  omega

/-- Physical LIR recycling theorem on IxCC's real 71-class `Gen.allocProgram`: when class `cls`
has a recycled cell on its free list, allocation pops it and succeeds with ZERO bump advance,
regardless of how little untouched bump capacity remains. -/
theorem gen_recycle_reuses_class {nc : Bool} {cmax : Nat}
    {heap : Heap nc} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (ha : Gen.AllocatorReady cmax heap addresses mem external context base bump limit slots lists)
    {L : CellLayout} {cls : Nat} {cell : Word} {tail : List Word}
    (hL : L.ok = true) (hcl : L.cls? = some cls) (hhead : lists cls = cell :: tail)
    (clock : Nat) :
    ∃ after slots',
      Lir.eval (Gen.allocProgram L) clock [] mem context = .ok ([cell], after) ∧
      Gen.AllocatorReady cmax heap addresses after external context base bump limit
        slots' (Gen.popFree lists cls) ∧
      bumpUsed base bump = bumpUsed base bump ∧
      freeListBytes (Gen.popFree lists cls) + classBytes cls = freeListBytes lists := by
  obtain ⟨target, ht, haddr, htc, _⟩ := ha.idle.free_placed cls cell (by rw [hhead]; simp)
  have hhead' : lists target.cls = target.address :: tail := by rw [htc, haddr]; exact hhead
  obtain ⟨hev, hready, _, _⟩ := ha.reserve_free ht hhead' htc hL hcl clock
  have hpop_eq : Gen.popFree lists target.cls = Gen.popFree lists cls := by rw [htc]
  rw [hpop_eq] at hready
  rw [haddr] at hev hready
  refine ⟨_, _, hev, hready, rfl, ?_⟩
  have hvc : validClass cls := by
    have hsp := CellLayout.cls_spec hL hcl
    exact ⟨by omega, hsp.2.1⟩
  have hmem : cls ∈ allClasses := (mem_allClasses_iff cls).mpr hvc
  unfold freeListBytes
  have hstep :
      (allClasses.map fun c => (lists c).length * classBytes c).sum =
      (allClasses.map fun c =>
        (Gen.popFree lists cls c).length * classBytes c +
          (if c = cls then classBytes c else 0)).sum := by
    apply sum_map_eq
    intro c _
    by_cases hcc : c = cls
    · subst hcc
      simp only [Gen.popFree, ite_true, hhead, List.tail_cons, List.length_cons,
        Nat.add_mul, Nat.one_mul]
    · simp only [Gen.popFree, ite_eq_right hcc, Nat.add_zero]
  rw [hstep, sum_map_add, sum_map_ite_eq allClasses cls classBytes nodup_allClasses hmem]

/-! ## 3. `T4`: Step-Boundary Leak Freedom and `Promptness` -/

private theorem mem_of_refsIn_pos {l : Nat} {vs : List RVal} (h : 0 < refsIn l vs) :
    RVal.loc l ∈ vs := by
  induction vs with
  | nil => simp [refsIn] at h
  | cons v vs ih =>
      simp only [refsIn] at h
      by_cases hv : v = .loc l
      · subst hv; exact List.mem_cons_self
      · simp only [ite_eq_right hv, Nat.zero_add] at h
        exact List.mem_cons_of_mem _ (ih h)

private theorem exists_parent_of_edgeCount_pos {nc : Bool} {H : Heap nc} {l : Nat}
    (h : 0 < edgeCount H l) :
    ∃ p rc m b, H.cell? p = some (Cell.live rc m b) ∧ RVal.loc l ∈ b.fields := by
  have aux : ∀ (cells : List Cell), 0 < total (fieldRefs l) cells →
      ∃ (i : Nat) (rc : Nat) (m : OMode) (b : Body),
        cells[i]? = some (Cell.live rc m b) ∧ RVal.loc l ∈ b.fields := by
    intro cells
    induction cells with
    | nil => intro ht; simp [total] at ht
    | cons c cs ih =>
        intro ht
        simp only [total] at ht
        by_cases hc : 0 < fieldRefs l c
        · cases c with
          | dead => simp [fieldRefs] at hc
          | live rc m b =>
              exact ⟨0, rc, m, b, rfl, mem_of_refsIn_pos hc⟩
        · have hcs : 0 < total (fieldRefs l) cs := by omega
          obtain ⟨i, rc, m, b, hi, hm⟩ := ih hcs
          exact ⟨i + 1, rc, m, b, hi, hm⟩
  obtain ⟨p, rc, m, b, hp, hm⟩ := aux H.cells.toList h
  exact ⟨p, rc, m, b, by simpa [Heap.cell?] using hp, hm⟩

private theorem stepBoundary_leakFree_at {nc : Bool} {H : Heap nc} {external : Nat → Nat}
    {roots : List RVal} (hp : Promptness H external roots) (l rc : Nat) (m : OMode) (b : Body)
    (hc : H.cell? l = some (.live rc m b)) :
    Reachable H roots l := by
  obtain ⟨rfl, hpos, _⟩ := hp.heapOk l rc m b hc
  have hl : l < H.size := Own.Proof.cell?_some hc
  have hbal := hp.balance l
  simp only [dynCount, hc, refsIn, Nat.add_zero] at hbal
  by_cases hext : 0 < external l
  · rw [hp.exact_roots l] at hext
    exact Reachable.root (mem_of_refsIn_pos hext)
  · have hedge : 0 < edgeCount H l := by omega
    obtain ⟨p, rc', m', b', hpc, hfield⟩ := exists_parent_of_edgeCount_pos hedge
    have hshape := (hp.heapOk p rc' m' b' hpc).2.2
    have hlt : l < p := hshape.2.2 l hfield
    have hreach_p : Reachable H roots p := stepBoundary_leakFree_at hp p rc' m' b' hpc
    exact Reachable.field hreach_p hpc hfield
termination_by H.size - l
decreasing_by
  have hp_lt : p < H.size := Own.Proof.cell?_some hpc
  omega

/-- `T4` (Step-boundary leak freedom from `Promptness`): in any acyclic (`HeapOk`) balanced
RC heap whose external tokens match `roots`, EVERY live cell is reachable from `roots` —
zero leaked unreachable cells can survive a step boundary. -/
theorem stepBoundary_leakFree {nc : Bool} {H : Heap nc} {external : Nat → Nat} {roots : List RVal}
    (hp : Promptness H external roots) :
    StepBoundaryLeakFree H roots :=
  fun l rc m b hc => stepBoundary_leakFree_at hp l rc m b hc

/-- Alias highlighting the implication from `Promptness` to `T4`. -/
theorem promptness_implies_stepBoundary_leakFree {nc : Bool} {H : Heap nc}
    {external : Nat → Nat} {roots : List RVal}
    (hp : Promptness H external roots) :
    StepBoundaryLeakFree H roots :=
  stepBoundary_leakFree hp

/-- When no roots remain at a step boundary (`roots = []`), `Promptness` implies every heap cell
is `.dead`. -/
theorem promptness_empty_roots_all_dead {nc : Bool} {H : Heap nc} {external : Nat → Nat}
    (hp : Promptness H external []) :
    ∀ l, l < H.size → H.cell? l = some .dead := by
  have hzero : external = fun _ => 0 := by
    funext l
    simpa [refsIn] using hp.exact_roots l
  have hb : Balance H (fun _ => 0) [] := hzero ▸ hp.balance
  exact Own.Rc.heapOk_zero_all_dead hp.heapOk hb

/-- Corollary on physical `Gen.AllocatorReady`: when `roots = []` under `Promptness` at an idle
step boundary, `liveBytes slots = 0` and 100% of bumped storage sits on the 71 free lists. -/
theorem promptness_empty_roots_all_free {nc : Bool} {cmax : Nat}
    {heap : Heap nc} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (ha : Gen.AllocatorReady cmax heap addresses mem external context base bump limit slots lists)
    (hp : Promptness heap external []) (hidle : BoundaryIdle slots) :
    liveBytes slots = 0 ∧ freeListBytes lists = bumpUsed base bump := by
  have hdead := promptness_empty_roots_all_dead hp
  have hnolive : slots.filter isLiveSlot = [] := by
    rw [List.filter_eq_nil_iff]
    intro s hs
    cases hk : s.kind with
    | live loc =>
        obtain ⟨refs, body, hc, _, _⟩ := ha.idle.partition.live s hs loc hk
        have hlt : loc < heap.size := Own.Proof.cell?_some hc
        rw [hdead loc hlt] at hc
        cases hc
    | pending _ _ _ => simp [isLiveSlot, hk]
    | free => simp [isLiveSlot, hk]
    | reserved => simp [isLiveSlot, hk]
  have hlb : liveBytes slots = 0 := by simp [liveBytes, hnolive]
  obtain ⟨hacc, _, _⟩ := allocatorReady_idle_accounting ha hidle
  exact ⟨hlb, by omega⟩

/-! ## 4. Segregated 71-Class `RcArena` High-Water (`T5`) and Recycling -/

/-- Segregated per-class high-water invariant: `a` is well-formed, every class's total allocated
slots (`live + free`) is bounded by `need`, and `profileBytes need ≤ a.cap`. -/
structure WithinNeed (need : ClassProfile) (a : RcArena) : Prop where
  wf : a.WellFormed
  total_le : ProfileLe (profileAdd a.live a.free) need
  need_fits : profileBytes need ≤ a.cap

theorem withinNeed_empty {need : ClassProfile} {cap : Nat} (hcap : profileBytes need ≤ cap) :
    WithinNeed need (RcArena.empty cap) := by
  refine ⟨⟨Nat.zero_le _, ?_⟩, ?_, hcap⟩
  · simp [RcArena.empty, RcArena.totalBytes, profileBytes_add, profileBytes_zero]
  · intro c _
    simp [RcArena.empty, profileAdd, profileZero]

/-- `T5` (Allocator high-water bound): whenever `WithinNeed need a` holds, the bump pointer and
total allocated bytes never exceed `profileBytes need ≤ a.cap`. -/
theorem allocator_highWater_le {need : ClassProfile} {a : RcArena}
    (h : WithinNeed need a) :
    a.bump ≤ profileBytes need ∧
      a.liveBytes + a.freeListBytes = a.bump ∧
      a.bump ≤ a.cap := by
  have hle : a.totalBytes ≤ profileBytes need := profileBytes_mono h.total_le
  have hadd : a.totalBytes = a.liveBytes + a.freeListBytes :=
    profileBytes_add a.live a.free
  have hbe := h.wf.bump_exact
  have hfit := h.need_fits
  omega

/-- Abstract recycling lemma: when class `c` has a recycled cell (`a.free c > 0`), allocating
class `c` reuses it immediately with ZERO bump advance and preserves `live + free` in every class. -/
theorem recycle_reuses_class {a : RcArena} {c : Nat} (hc : validClass c) (hfree : 0 < a.free c) :
    ∃ a',
      a.step (.alloc c) = .ok a' ∧
      a'.bump = a.bump ∧
      a'.cap = a.cap ∧
      a'.live = profileInc a.live c ∧
      a'.free = profileDec a.free c ∧
      ProfileEq (profileAdd a'.live a'.free) (profileAdd a.live a.free) := by
  refine ⟨{ a with live := profileInc a.live c, free := profileDec a.free c }, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · simp [RcArena.step, hc.1, hc.2, hfree]
  · intro x _
    by_cases hxc : x = c
    · subst hxc
      simp only [profileAdd, profileInc, profileDec, ite_true]
      omega
    · simp only [profileAdd, profileInc, profileDec, ite_eq_right hxc]

/-- `WithinNeed` preservation under `.alloc c` (covers BOTH free-list reuse AND fresh bump
allocation when `a.free c = 0`, guaranteeing zero `.oom`!). -/
theorem withinNeed_alloc {need : ClassProfile} {a : RcArena} {c : Nat}
    (h : WithinNeed need a) (hc : validClass c) (hroom : a.live c + 1 ≤ need c) :
    ∃ a',
      a.step (.alloc c) = .ok a' ∧
      WithinNeed need a' ∧
      a'.live = profileInc a.live c := by
  by_cases hfree : 0 < a.free c
  · obtain ⟨a', hstep, hbump, hcap, hlive, _, htot⟩ := recycle_reuses_class hc hfree
    refine ⟨a', hstep, ?_, hlive⟩
    refine ⟨⟨by rw [hbump, hcap]; exact h.wf.bump_le_cap, ?_⟩, ?_, by rw [hcap]; exact h.need_fits⟩
    · rw [hbump, h.wf.bump_exact]
      exact (profileBytes_congr htot).symm
    · intro x hx
      rw [htot x hx]
      exact h.total_le x hx
  · have hfree0 : a.free c = 0 := by omega
    have htot_le : ProfileLe (profileAdd (profileInc a.live c) a.free) need := by
      intro x hx
      by_cases hxc : x = c
      · subst hxc
        simp only [profileAdd, profileInc, ite_true, hfree0, Nat.add_zero]
        exact hroom
      · simp only [profileAdd, profileInc, ite_eq_right hxc]
        exact h.total_le x hx
    have htot_eq : ProfileEq (profileAdd (profileInc a.live c) a.free)
        (profileInc (profileAdd a.live a.free) c) := by
      intro x _
      by_cases hxc : x = c
      · subst hxc
        simp only [profileAdd, profileInc, ite_true]; omega
      · simp only [profileAdd, profileInc, ite_eq_right hxc]
    have hbe : a.bump = profileBytes (profileAdd a.live a.free) := h.wf.bump_exact
    have hbytes_new :
        profileBytes (profileAdd (profileInc a.live c) a.free) = a.bump + classBytes c := by
      rw [profileBytes_congr htot_eq, profileBytes_inc hc, ← hbe]
    have hfits : a.bump + classBytes c ≤ a.cap := by
      have h1 : profileBytes (profileAdd (profileInc a.live c) a.free) ≤ profileBytes need :=
        profileBytes_mono htot_le
      have h2 := h.need_fits
      omega
    let a' : RcArena := { a with bump := a.bump + classBytes c, live := profileInc a.live c }
    refine ⟨a', ?_, ?_, rfl⟩
    · simp [RcArena.step, hc.1, hc.2, hfree, hfits, a']
    · exact ⟨⟨hfits, by simpa [a', RcArena.totalBytes] using hbytes_new.symm⟩, htot_le, h.need_fits⟩

/-- `WithinNeed` preservation under `.free c`: moves one cell from `live c` to `free c`,
leaving `bump` and `live + free` completely unchanged. -/
theorem withinNeed_free {need : ClassProfile} {a : RcArena} {c : Nat}
    (h : WithinNeed need a) (hc : validClass c) (hlive : 0 < a.live c) :
    ∃ a',
      a.step (.free c) = .ok a' ∧
      WithinNeed need a' ∧
      a'.bump = a.bump ∧
      a'.live = profileDec a.live c := by
  let a' : RcArena := { a with live := profileDec a.live c, free := profileInc a.free c }
  have htot : ProfileEq (profileAdd a'.live a'.free) (profileAdd a.live a.free) := by
    intro x _
    by_cases hxc : x = c
    · subst hxc
      simp only [a', profileAdd, profileInc, profileDec, ite_true]
      omega
    · simp only [a', profileAdd, profileInc, profileDec, ite_eq_right hxc]
  refine ⟨a', ?_, ?_, rfl, rfl⟩
  · simp [RcArena.step, hc.1, hc.2, hlive, a']
  · refine ⟨⟨h.wf.bump_le_cap, ?_⟩, ?_, h.need_fits⟩
    · have hbe : a.bump = profileBytes (profileAdd a.live a.free) := h.wf.bump_exact
      change a.bump = profileBytes (profileAdd a'.live a'.free)
      rw [profileBytes_congr htot, ← hbe]
    · intro x hx
      rw [htot x hx]
      exact h.total_le x hx

/-- `WithinNeed` preservation under `.reuse c`: in-place reuse leaves `a` unchanged. -/
theorem withinNeed_reuse {need : ClassProfile} {a : RcArena} {c : Nat}
    (h : WithinNeed need a) (hc : validClass c) (hlive : 0 < a.live c) :
    a.step (.reuse c) = .ok a ∧ WithinNeed need a := by
  exact ⟨by simp [RcArena.step, hc.1, hc.2, hlive], h⟩

/-! ## 5. `T6`: `Tier3Tight` Unbounded Multi-Step Boundedness Theorem -/

/-- Executing any single step's op list `ops` satisfying `StepPeakWithin need L₀ ops L₁`
succeeds on `RcArena` with zero `.oom`, preserves `WithinNeed need`, and lands at `L₁`. -/
theorem stepPeakWithin_runOps {need : ClassProfile} {L₀ L₁ : ClassProfile} {ops : List ArenaOp}
    (hstep : StepPeakWithin need L₀ ops L₁) :
    ∀ {a : RcArena}, WithinNeed need a → ProfileEq a.live L₀ →
      ∃ a', a.runOps ops = .ok a' ∧ WithinNeed need a' ∧ ProfileEq a'.live L₁ := by
  induction hstep with
  | nil _ =>
      intro a ha hlive
      exact ⟨a, rfl, ha, hlive⟩
  | @alloc L L₁ c ops hc _ hroom hrest ih =>
      intro a ha hlive
      have hroom' : a.live c + 1 ≤ need c := by rw [hlive c hc]; exact hroom
      obtain ⟨a₁, hs₁, ha₁, hlive₁⟩ := withinNeed_alloc ha hc hroom'
      have heq₁ : ProfileEq a₁.live (profileInc L c) := by
        intro x hx
        rw [hlive₁]
        by_cases hxc : x = c
        · subst hxc; simp only [profileInc, ite_true, hlive x hx]
        · simp only [profileInc, ite_eq_right hxc, hlive x hx]
      obtain ⟨a₂, hs₂, ha₂, hlive₂⟩ := ih ha₁ heq₁
      exact ⟨a₂, by simp [RcArena.runOps, hs₁, hs₂], ha₂, hlive₂⟩
  | @free L L₁ c ops hc _ hpos hrest ih =>
      intro a ha hlive
      have hpos' : 0 < a.live c := by rw [hlive c hc]; exact hpos
      obtain ⟨a₁, hs₁, ha₁, _, hlive₁⟩ := withinNeed_free ha hc hpos'
      have heq₁ : ProfileEq a₁.live (profileDec L c) := by
        intro x hx
        rw [hlive₁]
        by_cases hxc : x = c
        · subst hxc; simp only [profileDec, ite_true, hlive x hx]
        · simp only [profileDec, ite_eq_right hxc, hlive x hx]
      obtain ⟨a₂, hs₂, ha₂, hlive₂⟩ := ih ha₁ heq₁
      exact ⟨a₂, by simp [RcArena.runOps, hs₁, hs₂], ha₂, hlive₂⟩
  | @reuse L L₁ c ops hc _ hpos hrest ih =>
      intro a ha hlive
      have hpos' : 0 < a.live c := by rw [hlive c hc]; exact hpos
      obtain ⟨hs₁, ha₁⟩ := withinNeed_reuse ha hc hpos'
      obtain ⟨a₂, hs₂, ha₂, hlive₂⟩ := ih ha₁ hlive
      exact ⟨a₂, by simp [RcArena.runOps, hs₁, hs₂], ha₂, hlive₂⟩

/-- **`T6` (`tier3Tight_bounded_forever`):** Any step loop satisfying `Tier3Tight need` runs
for arbitrarily many steps `k : Nat` (1, 10^6, 10^9, ...) with ZERO `.oom` failure inside any
fixed region `cap ≥ profileBytes need`, keeping `bump ≤ profileBytes need ≤ cap` and zero
step-boundary leak drift at every step `k`. -/
theorem tier3Tight_bounded_forever {S : Type} {need : ClassProfile}
    {stepOps : S → List ArenaOp} {stepNext : S → S} {stepLive : S → ClassProfile}
    (ht : Tier3Tight need stepOps stepNext stepLive) :
    ∀ (k : Nat) (s : S) (a : RcArena),
      WithinNeed need a →
      ProfileEq a.live (stepLive s) →
      ∃ s' a',
        runStepsRc stepOps stepNext k s a = .ok (s', a') ∧
        WithinNeed need a' ∧
        a'.bump ≤ profileBytes need ∧
        a'.bump ≤ a.cap ∧
        a'.cap = a.cap ∧
        ProfileEq a'.live (stepLive s') := by
  intro k
  induction k with
  | zero =>
      intro s a ha hlive
      obtain ⟨hb, _, hcap⟩ := allocator_highWater_le ha
      exact ⟨s, a, rfl, ha, hb, hcap, rfl, hlive⟩
  | succ k ih =>
      intro s a ha hlive
      obtain ⟨a₁, hrun₁, ha₁, hlive₁⟩ := stepPeakWithin_runOps (ht.step_within s) ha hlive
      have hcap₁ : a₁.cap = a.cap := by
        have aux : ∀ (ops : List ArenaOp) (x y : RcArena), x.runOps ops = .ok y → y.cap = x.cap := by
          intro ops
          induction ops with
          | nil => intro x y h; cases h; rfl
          | cons op rest ihr =>
              intro x y h
              simp only [RcArena.runOps] at h
              cases hst : x.step op with
              | ok x' =>
                  rw [hst] at h
                  have hcx : x'.cap = x.cap := by
                    cases op with
                    | alloc c =>
                        simp only [RcArena.step] at hst
                        split at hst
                        · split at hst
                          · cases hst; rfl
                          · split at hst <;> cases hst; rfl
                        · cases hst
                    | free c =>
                        simp only [RcArena.step] at hst
                        split at hst <;> cases hst; rfl
                    | reuse c =>
                        simp only [RcArena.step] at hst
                        split at hst <;> cases hst; rfl
                  rw [ihr x' y h, hcx]
              | oom => rw [hst] at h; cases h
              | invalid => rw [hst] at h; cases h
        exact aux (stepOps s) a a₁ hrun₁
      obtain ⟨s', a', hrun₂, ha', hb', hble', hcap', hlive'⟩ := ih (stepNext s) a₁ ha₁ hlive₁
      refine ⟨s', a', ?_, ha', hb', by rw [← hcap₁]; exact hble', by rw [hcap', hcap₁], hlive'⟩
      simp [runStepsRc, hrun₁, hrun₂]

/-- **`T6` lifted to `IxCC.Sys.Prog.StepMachine`:** Any `Prog.StepMachine S` satisfying
`Tier3TightMachine need` executes along ANY finite syscall-answer trace `answers : List Answer`
with zero `.oom` inside any fixed region `cap ≥ profileBytes need`. -/
theorem tier3Tight_stepMachine_bounded_forever {S : Type} {need : ClassProfile}
    {m : Prog.StepMachine S} {stepOps : S → List ArenaOp} {stepLive : S → ClassProfile}
    (ht : Tier3TightMachine need m stepOps stepLive) :
    ∀ (answers : List Answer) (s : S) (a : RcArena),
      WithinNeed need a →
      ProfileEq a.live (stepLive s) →
      ∃ s' a',
        runStepMachineRc m stepOps answers s a = .ok (s', a') ∧
        WithinNeed need a' ∧
        a'.bump ≤ profileBytes need := by
  intro answers
  induction answers with
  | nil =>
      intro s a ha _
      exact ⟨s, a, rfl, ha, (allocator_highWater_le ha).1⟩
  | cons ans rest ih =>
      intro s a ha hlive
      cases hms : m.step s ans with
      | none =>
          obtain ⟨L', hpeak⟩ := ht.halt_within s ans hms
          obtain ⟨a₁, hrun₁, ha₁, _⟩ := stepPeakWithin_runOps hpeak ha hlive
          exact ⟨s, a₁, by simp [runStepMachineRc, hrun₁, hms], ha₁, (allocator_highWater_le ha₁).1⟩
      | some s₁ =>
          obtain ⟨a₁, hrun₁, ha₁, hlive₁⟩ :=
            stepPeakWithin_runOps (ht.step_within s ans s₁ hms) ha hlive
          obtain ⟨s', a', hrun₂, ha', hb'⟩ := ih s₁ a₁ ha₁ hlive₁
          exact ⟨s', a', by simp [runStepMachineRc, hrun₁, hms, hrun₂], ha', hb'⟩

/-! ## 6. `immortal_vs_rc_separation`: Formal Separation of Freeing RC vs. Immortal Heap -/

/-- All operations in a list target valid runtime size classes (`1 .. 71`). -/
def OpsValid (ops : List ArenaOp) : Prop :=
  ∀ op ∈ ops, match op with
    | .alloc c => validClass c
    | .free c => validClass c
    | .reuse c => validClass c

private theorem stepPeakWithin_opsValid {need : ClassProfile} {L₀ L₁ : ClassProfile}
    {ops : List ArenaOp} (h : StepPeakWithin need L₀ ops L₁) : OpsValid ops := by
  induction h with
  | nil _ => intro op hm; cases hm
  | alloc hc _ _ _ ih =>
      intro op hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hc
      · exact ih op hm
  | free hc _ _ _ ih =>
      intro op hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hc
      · exact ih op hm
  | reuse hc _ _ _ ih =>
      intro op hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hc
      · exact ih op hm

/-- Under the immortal policy, every `.ok` step sequence advances `bump` by exactly
`opsAllocBytes ops`, never exceeding `cap`, and never returns `.invalid` when `OpsValid ops`. -/
theorem immortal_runOps_spec {ops : List ArenaOp} (hval : OpsValid ops) :
    ∀ {a : ImmortalArena}, a.bump ≤ a.cap →
      (∀ {a'}, a.runOps ops = .ok a' →
        a'.bump = a.bump + opsAllocBytes ops ∧ a'.cap = a.cap ∧ a'.bump ≤ a.cap) ∧
      a.runOps ops ≠ .invalid := by
  induction ops with
  | nil =>
      intro a hcap
      refine ⟨?_, by simp [ImmortalArena.runOps]⟩
      intro a' h
      simp only [ImmortalArena.runOps, ArenaOutcome.ok.injEq] at h
      subst h
      exact ⟨by simp [opsAllocBytes], rfl, hcap⟩
  | cons op rest ih =>
      intro a hcap
      have hop := hval op List.mem_cons_self
      have hrest : OpsValid rest := fun x hx => hval x (List.mem_cons_of_mem _ hx)
      cases op with
      | alloc c =>
          simp only [validClass] at hop
          by_cases hfits : a.bump + classBytes c ≤ a.cap
          · let a₁ : ImmortalArena := { a with bump := a.bump + classBytes c, live := profileInc a.live c }
            have hst : a.step (.alloc c) = .ok a₁ := by
              simp [ImmortalArena.step, hop.1, hop.2, hfits, a₁]
            obtain ⟨hok, hni⟩ := ih hrest (a := a₁) (by simpa [a₁] using hfits)
            refine ⟨?_, ?_⟩
            · intro a' hrun
              simp only [ImmortalArena.runOps, hst] at hrun
              obtain ⟨hb, hc, hle⟩ := hok hrun
              exact ⟨by simp [a₁, opsAllocBytes] at hb ⊢; omega, by simpa [a₁] using hc,
                by simpa [a₁] using hle⟩
            · simpa [ImmortalArena.runOps, hst] using hni
          · have hst : a.step (.alloc c) = .oom := by
              simp [ImmortalArena.step, hop.1, hop.2, hfits]
            simp [ImmortalArena.runOps, hst]
      | free c =>
          simp only [validClass] at hop
          have hst : a.step (.free c) = .ok a := by
            simp [ImmortalArena.step, hop.1, hop.2]
          obtain ⟨hok, hni⟩ := ih hrest hcap
          refine ⟨?_, ?_⟩
          · intro a' hrun
            simp only [ImmortalArena.runOps, hst] at hrun
            obtain ⟨hb, hc, hle⟩ := hok hrun
            exact ⟨by simp [opsAllocBytes, hb], hc, hle⟩
          · simpa [ImmortalArena.runOps, hst] using hni
      | reuse c =>
          simp only [validClass] at hop
          by_cases hfits : a.bump + classBytes c ≤ a.cap
          · let a₁ : ImmortalArena := { a with bump := a.bump + classBytes c, live := profileInc a.live c }
            have hst : a.step (.reuse c) = .ok a₁ := by
              simp [ImmortalArena.step, hop.1, hop.2, hfits, a₁]
            obtain ⟨hok, hni⟩ := ih hrest (a := a₁) (by simpa [a₁] using hfits)
            refine ⟨?_, ?_⟩
            · intro a' hrun
              simp only [ImmortalArena.runOps, hst] at hrun
              obtain ⟨hb, hc, hle⟩ := hok hrun
              exact ⟨by simp [a₁, opsAllocBytes] at hb ⊢; omega, by simpa [a₁] using hc,
                by simpa [a₁] using hle⟩
            · simpa [ImmortalArena.runOps, hst] using hni
          · have hst : a.step (.reuse c) = .oom := by
              simp [ImmortalArena.step, hop.1, hop.2, hfits]
            simp [ImmortalArena.runOps, hst]

/-- Multi-step immortal bump lower bound: every surviving `k`-step immortal execution must have
bumped at least `k * stepMin` bytes and never produces `.invalid`. -/
theorem immortal_runSteps_spec {S : Type} {stepOps : S → List ArenaOp} {stepNext : S → S}
    {stepMin : Nat} (hval : ∀ s, OpsValid (stepOps s))
    (hmin : ∀ s, stepMin ≤ opsAllocBytes (stepOps s)) :
    ∀ (k : Nat) (s : S) (a : ImmortalArena), a.bump ≤ a.cap →
      (∀ {s' a'}, runStepsImmortal stepOps stepNext k s a = .ok (s', a') →
        a.bump + k * stepMin ≤ a'.bump ∧ a'.cap = a.cap ∧ a'.bump ≤ a.cap) ∧
      runStepsImmortal stepOps stepNext k s a ≠ .invalid := by
  intro k
  induction k with
  | zero =>
      intro s a hcap
      refine ⟨?_, by simp [runStepsImmortal]⟩
      intro s' a' h
      simp only [runStepsImmortal, ArenaOutcome.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact ⟨by omega, rfl, hcap⟩
  | succ k ih =>
      intro s a hcap
      obtain ⟨hok1, hni1⟩ := immortal_runOps_spec (hval s) hcap
      cases hrun1 : a.runOps (stepOps s) with
      | invalid => exact absurd hrun1 hni1
      | oom =>
          simp [runStepsImmortal, hrun1]
      | ok a₁ =>
          obtain ⟨hb1, hc1, hle1⟩ := hok1 hrun1
          obtain ⟨hok2, hni2⟩ := ih (stepNext s) a₁ (by rw [hc1]; exact hle1)
          refine ⟨?_, ?_⟩
          · intro s' a' hrun
            simp only [runStepsImmortal, hrun1] at hrun
            obtain ⟨hb2, hc2, hle2⟩ := hok2 hrun
            have hsmin := hmin s
            refine ⟨?_, by rw [hc2, hc1], by rw [← hc1]; exact hle2⟩
            have hmul : (k + 1) * stepMin = k * stepMin + stepMin := Nat.succ_mul k stepMin
            omega
          · simpa [runStepsImmortal, hrun1] using hni2

/-- Guaranteed immortal OOM once `k * stepMin` exceeds the remaining region capacity. -/
theorem immortal_runSteps_oom {S : Type} {stepOps : S → List ArenaOp} {stepNext : S → S}
    {stepMin : Nat} (hval : ∀ s, OpsValid (stepOps s))
    (hmin : ∀ s, stepMin ≤ opsAllocBytes (stepOps s))
    {k : Nat} {s : S} {a : ImmortalArena} (hcap : a.bump ≤ a.cap)
    (hover : a.cap < a.bump + k * stepMin) :
    runStepsImmortal stepOps stepNext k s a = .oom := by
  obtain ⟨hok, hni⟩ := immortal_runSteps_spec hval hmin k s a hcap
  cases h : runStepsImmortal stepOps stepNext k s a with
  | oom => rfl
  | invalid => exact absurd h hni
  | ok p =>
      obtain ⟨hb, _, hle⟩ := hok h
      omega

/-- **Constructive Separation Theorem (`immortal_vs_rc_separation`):**
For any `Tier3Tight need` step loop whose initialization fits in `need` and whose every step
allocates at least `stepMin > 0` bytes, inside ANY fixed region capacity `R ≥ profileBytes need`:
1. The **freeing RC heap** succeeds for **ALL `k : Nat`** with flat peak `bump ≤ profileBytes need ≤ R`.
2. The **immortal bump heap** MUST fail with `.oom` (`.resource .heap`) for every `k` with
   `R < k * stepMin` (in particular, there exists `k = R / stepMin + 1` where immortal crashes
   while RC continues cleanly forever). -/
theorem immortal_vs_rc_separation {S : Type} {need : ClassProfile}
    {stepOps : S → List ArenaOp} {stepNext : S → S} {stepLive : S → ClassProfile}
    {initOps : List ArenaOp} {s₀ : S} {stepMin : Nat}
    (ht : Tier3Tight need stepOps stepNext stepLive)
    (hinit : StepPeakWithin need profileZero initOps (stepLive s₀))
    (hpos : 0 < stepMin)
    (hmin : ∀ s, stepMin ≤ opsAllocBytes (stepOps s))
    {R : Nat} (hR : profileBytes need ≤ R) :
    (∀ k : Nat, ∃ a₀ s' a',
      (RcArena.empty R).runOps initOps = .ok a₀ ∧
      runStepsRc stepOps stepNext k s₀ a₀ = .ok (s', a') ∧
      a'.bump ≤ profileBytes need ∧
      a'.bump ≤ R) ∧
    (∀ k : Nat, R < k * stepMin →
      (match (ImmortalArena.empty R).runOps initOps with
       | .ok a₀ => runStepsImmortal stepOps stepNext k s₀ a₀
       | .oom => .oom
       | .invalid => .invalid) = .oom) ∧
    (∃ k : Nat,
      (match (ImmortalArena.empty R).runOps initOps with
       | .ok a₀ => runStepsImmortal stepOps stepNext k s₀ a₀
       | .oom => .oom
       | .invalid => .invalid) = .oom) := by
  have hval_init : OpsValid initOps := stepPeakWithin_opsValid hinit
  have hval_step : ∀ s, OpsValid (stepOps s) := fun s => stepPeakWithin_opsValid (ht.step_within s)
  have hrc_all : ∀ k : Nat, ∃ a₀ s' a',
      (RcArena.empty R).runOps initOps = .ok a₀ ∧
      runStepsRc stepOps stepNext k s₀ a₀ = .ok (s', a') ∧
      a'.bump ≤ profileBytes need ∧
      a'.bump ≤ R := by
    intro k
    obtain ⟨a₀, hrun₀, ha₀, hlive₀⟩ :=
      stepPeakWithin_runOps hinit (withinNeed_empty hR) (profileEq_refl profileZero)
    have hcap₀ : a₀.cap = R := by
      have aux : ∀ (ops : List ArenaOp) (x y : RcArena), x.runOps ops = .ok y → y.cap = x.cap := by
        intro ops
        induction ops with
        | nil => intro x y h; cases h; rfl
        | cons op rest ihr =>
            intro x y h
            simp only [RcArena.runOps] at h
            cases hst : x.step op with
            | ok x' =>
                rw [hst] at h
                have hcx : x'.cap = x.cap := by
                  cases op with
                  | alloc c =>
                      simp only [RcArena.step] at hst
                      split at hst
                      · split at hst
                        · cases hst; rfl
                        · split at hst <;> cases hst; rfl
                      · cases hst
                  | free c =>
                      simp only [RcArena.step] at hst
                      split at hst <;> cases hst; rfl
                  | reuse c =>
                      simp only [RcArena.step] at hst
                      split at hst <;> cases hst; rfl
                rw [ihr x' y h, hcx]
            | oom => rw [hst] at h; cases h
            | invalid => rw [hst] at h; cases h
      exact aux initOps (RcArena.empty R) a₀ hrun₀
    obtain ⟨s', a', hrun, _, hb, hble, _, _⟩ := tier3Tight_bounded_forever ht k s₀ a₀ ha₀ hlive₀
    exact ⟨a₀, s', a', hrun₀, hrun, hb, hcap₀ ▸ hble⟩
  have himm_oom : ∀ k : Nat, R < k * stepMin →
      (match (ImmortalArena.empty R).runOps initOps with
       | .ok a₀ => runStepsImmortal stepOps stepNext k s₀ a₀
       | .oom => .oom
       | .invalid => .invalid) = .oom := by
    intro k hk
    obtain ⟨hok0, hni0⟩ := immortal_runOps_spec hval_init (a := ImmortalArena.empty R) (Nat.zero_le R)
    cases h0 : (ImmortalArena.empty R).runOps initOps with
    | oom => rfl
    | invalid => exact absurd h0 hni0
    | ok a₀ =>
        obtain ⟨_, hc0, hle0⟩ := hok0 h0
        have hcap0 : a₀.cap = R := hc0
        exact immortal_runSteps_oom hval_step hmin (by rw [hcap0]; exact hle0)
          (by rw [hcap0]; omega)
  refine ⟨hrc_all, himm_oom, R / stepMin + 1, himm_oom (R / stepMin + 1) ?_⟩
  have hdiv : R < (R / stepMin + 1) * stepMin := by
    have hmod := Nat.div_add_mod R stepMin
    have hlt := Nat.mod_lt R hpos
    have hmul : (R / stepMin + 1) * stepMin = stepMin * (R / stepMin) + stepMin := by
      rw [Nat.succ_mul, Nat.mul_comm]
    omega
  exact hdiv

/-! ## 7. Concrete `A1` Steady-State Message-Loop & Multi-Class Witnesses -/

theorem a1Need_bytes : profileBytes a1Need = 72 := by
  decide

theorem a1StepOps_allocBytes : opsAllocBytes a1StepOps = 48 := by
  decide

theorem a1_init_peak : StepPeakWithin a1Need profileZero a1InitOps a1Boundary := by
  have hc : validClass a1StateClass := by simp [validClass, a1StateClass, maxClass]
  have hle0 : ProfileLe profileZero a1Need := by
    intro c _; simp [profileZero, a1Need]
  have hinc_eq : profileInc profileZero a1StateClass = a1Boundary := by
    funext c
    by_cases h : c = a1StateClass <;> simp [profileInc, profileZero, a1Boundary, h]
  apply StepPeakWithin.alloc hc hle0 (by simp [profileZero, a1Need])
  rw [hinc_eq]
  apply StepPeakWithin.nil
  intro c _
  by_cases h : c = a1StateClass <;> simp [a1Boundary, a1Need, h]

theorem a1_step_peak : StepPeakWithin a1Need a1Boundary a1StepOps a1Boundary := by
  have hc : validClass a1StateClass := by simp [validClass, a1StateClass, maxClass]
  let p2 : ClassProfile := fun c => if c = a1StateClass then 2 else 0
  let p3 : ClassProfile := fun c => if c = a1StateClass then 3 else 0
  have hle1 : ProfileLe a1Boundary a1Need := by
    intro c _; by_cases h : c = a1StateClass <;> simp [a1Boundary, a1Need, h]
  have hle2 : ProfileLe p2 a1Need := by
    intro c _; by_cases h : c = a1StateClass <;> simp [p2, a1Need, h]
  have hle3 : ProfileLe p3 a1Need := by
    intro c _; by_cases h : c = a1StateClass <;> simp [p3, a1Need, h]
  have h12 : profileInc a1Boundary a1StateClass = p2 := by
    funext c; by_cases h : c = a1StateClass <;> simp [profileInc, a1Boundary, p2, h]
  have h23 : profileInc p2 a1StateClass = p3 := by
    funext c; by_cases h : c = a1StateClass <;> simp [profileInc, p2, p3, h]
  have h32 : profileDec p3 a1StateClass = p2 := by
    funext c; by_cases h : c = a1StateClass <;> simp [profileDec, p2, p3, h]
  have h21 : profileDec p2 a1StateClass = a1Boundary := by
    funext c; by_cases h : c = a1StateClass <;> simp [profileDec, a1Boundary, p2, h]
  unfold a1StepOps a1MsgClass
  apply StepPeakWithin.alloc hc hle1 (by simp [a1Boundary, a1Need])
  rw [h12]
  apply StepPeakWithin.alloc hc hle2 (by simp [p2, a1Need])
  rw [h23]
  apply StepPeakWithin.free hc hle3 (by simp [p3])
  rw [h32]
  apply StepPeakWithin.free hc hle2 (by simp [p2])
  rw [h21]
  exact StepPeakWithin.nil hle1

/-- The `A1` steady-state message loop satisfies `Tier3Tight a1Need` (72 bytes peak). -/
theorem a1_tier3Tight :
    Tier3Tight a1Need (fun (_ : Unit) => a1StepOps) (fun _ => ()) (fun _ => a1Boundary) :=
  ⟨fun _ => fun c _ => by by_cases h : c = a1StateClass <;> simp [a1Boundary, a1Need, h],
   fun _ => a1_step_peak⟩

/-- Concrete `A1` separation corollary: in ANY fixed region `R ≥ 72` bytes (including a 1 MiB
region), the freeing RC heap runs the `A1` message loop for ALL `k : Nat` (including `10^9`
messages!) with peak `bump ≤ 72`, whereas the immortal heap crashes with `.oom` for every
`k > R / 48`. -/
theorem a1_immortal_vs_rc_separation {R : Nat} (hR : 72 ≤ R) :
    (∀ k : Nat, ∃ a₀ s' a',
      (RcArena.empty R).runOps a1InitOps = .ok a₀ ∧
      runStepsRc (fun (_ : Unit) => a1StepOps) (fun _ => ()) k () a₀ = .ok (s', a') ∧
      a'.bump ≤ 72 ∧
      a'.bump ≤ R) ∧
    (∀ k : Nat, R < k * 48 →
      (match (ImmortalArena.empty R).runOps a1InitOps with
       | .ok a₀ => runStepsImmortal (fun (_ : Unit) => a1StepOps) (fun _ => ()) k () a₀
       | .oom => .oom
       | .invalid => .invalid) = .oom) := by
  have h := immortal_vs_rc_separation (s₀ := ()) (stepMin := 48)
    a1_tier3Tight a1_init_peak (by omega)
    (fun _ => by rw [a1StepOps_allocBytes]; exact Nat.le_refl _)
    (by rw [a1Need_bytes]; exact hR)
  refine ⟨?_, h.2.1⟩
  intro k
  obtain ⟨a₀, s', a', h0, h1, hb, hle⟩ := h.1 k
  rw [a1Need_bytes] at hb
  exact ⟨a₀, s', a', h0, h1, hb, hle⟩

theorem multiClassNeed_bytes : profileBytes multiClassNeed = 144 := by
  decide

theorem multiClassStepOps_allocBytes : opsAllocBytes multiClassStepOps = 120 := by
  decide

theorem multiClass_init_peak :
    StepPeakWithin multiClassNeed profileZero multiClassInitOps multiClassBoundary := by
  have hc3 : validClass 3 := by simp [validClass, maxClass]
  have hle0 : ProfileLe profileZero multiClassNeed := by
    intro c _; simp [profileZero]
  have hinc : profileInc profileZero 3 = multiClassBoundary := by
    funext c; by_cases h : c = 3 <;> simp [profileInc, profileZero, multiClassBoundary, h]
  apply StepPeakWithin.alloc hc3 hle0 (by simp [profileZero, multiClassNeed])
  rw [hinc]
  apply StepPeakWithin.nil
  intro c _; by_cases h : c = 3 <;> simp [multiClassBoundary, multiClassNeed, h]

theorem multiClass_step_peak :
    StepPeakWithin multiClassNeed multiClassBoundary multiClassStepOps multiClassBoundary := by
  have hc2 : validClass 2 := by simp [validClass, maxClass]
  have hc3 : validClass 3 := by simp [validClass, maxClass]
  have hc10 : validClass 10 := by simp [validClass, maxClass]
  let p1 : ClassProfile := fun c => if c = 3 then 1 else if c = 10 then 1 else 0
  let p2 : ClassProfile := fun c => if c = 3 then 1 else if c = 10 then 1 else if c = 2 then 1 else 0
  let p3 : ClassProfile := multiClassNeed
  let p4 : ClassProfile := fun c => if c = 3 then 2 else if c = 10 then 1 else 0
  let p5 : ClassProfile := fun c => if c = 3 then 2 else 0
  have hleB : ProfileLe multiClassBoundary multiClassNeed := by
    intro c _; by_cases h3 : c = 3 <;> simp [multiClassBoundary, multiClassNeed, h3]
  have hle1 : ProfileLe p1 multiClassNeed := by
    intro c _
    by_cases h3 : c = 3
    · simp [p1, multiClassNeed, h3]
    · by_cases h10 : c = 10 <;> simp [p1, multiClassNeed, h3, h10]
  have hle2 : ProfileLe p2 multiClassNeed := by
    intro c _
    by_cases h3 : c = 3
    · simp [p2, multiClassNeed, h3]
    · by_cases h10 : c = 10
      · simp [p2, multiClassNeed, h10]
      · by_cases h2 : c = 2 <;> simp [p2, multiClassNeed, h3, h10, h2]
  have hle3 : ProfileLe p3 multiClassNeed := profileLe_refl multiClassNeed
  have hle4 : ProfileLe p4 multiClassNeed := by
    intro c _
    by_cases h3 : c = 3
    · simp [p4, multiClassNeed, h3]
    · by_cases h10 : c = 10 <;> simp [p4, multiClassNeed, h3, h10]
  have hle5 : ProfileLe p5 multiClassNeed := by
    intro c _
    by_cases h3 : c = 3 <;> simp [p5, multiClassNeed, h3]
  have eq1 : profileInc multiClassBoundary 10 = p1 := by
    funext c; by_cases h10 : c = 10 <;> by_cases h3 : c = 3 <;>
      simp [profileInc, multiClassBoundary, p1, h10, h3]
  have eq2 : profileInc p1 2 = p2 := by
    funext c; by_cases h2 : c = 2 <;> by_cases h3 : c = 3 <;> by_cases h10 : c = 10 <;>
      simp [profileInc, p1, p2, h2, h3, h10]
  have eq3 : profileInc p2 3 = p3 := by
    funext c; by_cases h3 : c = 3 <;> by_cases h10 : c = 10 <;> by_cases h2 : c = 2 <;>
      simp [profileInc, p2, p3, multiClassNeed, h3, h10, h2]
  have eq4 : profileDec p3 2 = p4 := by
    funext c; by_cases h2 : c = 2 <;> by_cases h3 : c = 3 <;> by_cases h10 : c = 10 <;>
      simp [profileDec, p3, p4, multiClassNeed, h2, h3, h10]
  have eq5 : profileDec p4 10 = p5 := by
    funext c; by_cases h10 : c = 10 <;> by_cases h3 : c = 3 <;>
      simp [profileDec, p4, p5, h10, h3]
  have eq6 : profileDec p5 3 = multiClassBoundary := by
    funext c; by_cases h3 : c = 3 <;>
      simp [profileDec, p5, multiClassBoundary, h3]
  unfold multiClassStepOps
  apply StepPeakWithin.alloc hc10 hleB (by simp [multiClassBoundary, multiClassNeed])
  rw [eq1]
  apply StepPeakWithin.alloc hc2 hle1 (by simp [p1, multiClassNeed])
  rw [eq2]
  apply StepPeakWithin.alloc hc3 hle2 (by simp [p2, multiClassNeed])
  rw [eq3]
  apply StepPeakWithin.free hc2 hle3 (by simp [p3, multiClassNeed])
  rw [eq4]
  apply StepPeakWithin.free hc10 hle4 (by simp [p4])
  rw [eq5]
  apply StepPeakWithin.free hc3 hle5 (by simp [p5])
  rw [eq6]
  exact StepPeakWithin.nil hleB

/-- Heterogeneous 3-class steady-state witness (`classes 2, 3, 10`, peak `144` bytes). -/
theorem multiClass_tier3Tight :
    Tier3Tight multiClassNeed (fun (_ : Unit) => multiClassStepOps) (fun _ => ())
      (fun _ => multiClassBoundary) :=
  ⟨fun _ => fun c _ => by by_cases h : c = 3 <;> simp [multiClassBoundary, multiClassNeed, h],
   fun _ => multiClass_step_peak⟩

/-! ## 8. `ArenaSync` T6 Bridge to Concrete `AllocatorReady` Traces -/

private theorem liveClassCount_filter_eq (slots : List Slot) (c : Nat) :
    ((slots.filter isLiveSlot).filter fun s => decide (s.cls = c)).length =
      liveClassCount slots c := by
  unfold liveClassCount
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro s _
  exact Bool.and_comm _ _

private theorem freeClassCount_filter_eq (slots : List Slot) (c : Nat) :
    ((slots.filter isFreeSlot).filter fun s => decide (s.cls = c)).length =
      freeClassCount slots c := by
  unfold freeClassCount
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro s _
  exact Bool.and_comm _ _

/-- Under `Gen.ReleaseInvariant`, every class's physical free-list length equals its free-slot
count in `slots`. -/
theorem releaseInvariant_freeList_length_eq_freeClassCount {nc : Bool} {cmax : Nat}
    {heap : Heap nc} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {current : Option RVal} {frames : List Procs.CursorFrame}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (hr : Gen.ReleaseInvariant cmax heap addresses mem external current frames
      context base bump limit slots lists) (c : Nat) :
    (lists c).length = freeClassCount slots c := by
  rw [← freeClassCount_filter_eq]
  let freeC := (slots.filter isFreeSlot).filter fun s => decide (s.cls = c)
  have hsub : freeC.Sublist slots :=
    (List.filter_sublist).trans List.filter_sublist
  have hnd_addrs : (freeC.map Slot.address).Nodup :=
    (arenaPartition_nodup_addresses hr.partition).sublist (hsub.map Slot.address)
  have hiff : ∀ a, a ∈ lists c ↔ a ∈ freeC.map Slot.address := by
    intro a
    constructor
    · intro ha
      obtain ⟨s, hs, haddr, hsc, hkind⟩ := hr.free_placed c a ha
      rw [List.mem_map]
      refine ⟨s, ?_, haddr⟩
      simp only [freeC, List.mem_filter, isFreeSlot, hkind, decide_eq_true_eq]
      exact ⟨⟨hs, trivial⟩, hsc⟩
    · intro ha
      rw [List.mem_map] at ha
      obtain ⟨s, hs, rfl⟩ := ha
      simp only [freeC, List.mem_filter, decide_eq_true_eq] at hs
      have hkind : s.kind = .free := by
        cases hk : s.kind <;> simp [isFreeSlot, hk] at hs
        rfl
      rw [← hs.2]
      exact (hr.free_exact s hs.1.1).mp hkind
  have hlen := nodup_length_eq_of_mem_iff (hr.free_distinct c) hnd_addrs hiff
  simpa [freeC, List.length_map] using hlen

/-- At an idle step boundary, every slot in class `c` is either live or free. -/
theorem boundaryIdle_classCount_split {slots : List Slot} (hidle : BoundaryIdle slots) (c : Nat) :
    liveClassCount slots c + freeClassCount slots c = slotClassCount slots c := by
  induction slots with
  | nil => simp [liveClassCount, freeClassCount, slotClassCount]
  | cons s ss ih =>
      have hs := hidle s List.mem_cons_self
      have hss := ih fun t ht => hidle t (List.mem_cons_of_mem _ ht)
      cases hk : s.kind with
      | live _ =>
          by_cases hc : s.cls = c <;>
            simp only [liveClassCount, freeClassCount, slotClassCount, List.filter_cons,
              isLiveSlot, isFreeSlot, hk, hc, decide_true, decide_false,
              Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              List.length_cons] at hss ⊢ <;>
            omega
      | free =>
          by_cases hc : s.cls = c <;>
            simp only [liveClassCount, freeClassCount, slotClassCount, List.filter_cons,
              isLiveSlot, isFreeSlot, hk, hc, decide_true, decide_false,
              Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              List.length_cons] at hss ⊢ <;>
            omega
      | pending _ _ _ => simp [isPendingSlot, hk] at hs
      | reserved => simp [isReservedSlot, hk] at hs

/-- Fresh empty allocator state (e.g. `Gen.Init.empty_ready` / `Gen.Init.cxInit_ready`) is in
exact `ArenaSync` with `RcArena.empty (regionCapacity base limit)` and `BoundaryIdle []`. -/
theorem arenaSync_empty (base limit : Word) :
    ArenaSync (RcArena.empty (regionCapacity base limit)) [] (fun _ => []) base base limit ∧
      BoundaryIdle [] := by
  refine ⟨⟨rfl, by simp [RcArena.empty, bumpUsed], fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  intro s hs
  cases hs

/-- An empty synced arena immediately satisfies `WithinNeed need` whenever `profileBytes need`
fits inside `regionCapacity base limit`. -/
theorem arenaSync_empty_withinNeed {need : ClassProfile} {base limit : Word}
    (hfit : profileBytes need ≤ regionCapacity base limit) :
    ArenaSync (RcArena.empty (regionCapacity base limit)) [] (fun _ => []) base base limit ∧
      BoundaryIdle [] ∧
      WithinNeed need (RcArena.empty (regionCapacity base limit)) := by
  obtain ⟨hs, hi⟩ := arenaSync_empty base limit
  exact ⟨hs, hi, withinNeed_empty hfit⟩

/-- Any `Gen.AllocatorReady` idle state synced with `a : RcArena` automatically implies
`a.WellFormed`. -/
theorem arenaSync_wellFormed {nc : Bool} {cmax : Nat}
    {heap : Heap nc} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    {a : RcArena}
    (ha : Gen.AllocatorReady cmax heap addresses mem external context base bump limit slots lists)
    (hidle : BoundaryIdle slots)
    (hsync : ArenaSync a slots lists base bump limit) :
    a.WellFormed := by
  obtain ⟨hsum, _, hcap⟩ := allocatorReady_idle_accounting ha hidle
  have hlive_bytes : profileBytes a.live = liveBytes slots := by
    have hcls_live : ∀ s ∈ slots.filter isLiveSlot, validClass s.cls := by
      intro s hs
      have hv := ha.idle.partition.valid s (List.mem_filter.mp hs).1
      exact ⟨hv.1, hv.2.1⟩
    unfold profileBytes liveBytes
    rw [sum_slots_by_class (slots.filter isLiveSlot) hcls_live]
    apply sum_map_eq
    intro c hc
    have hvc : validClass c := (mem_allClasses_iff c).mp hc
    rw [liveClassCount_filter_eq, hsync.live_eq c hvc]
  have hfree_bytes : profileBytes a.free = freeListBytes lists := by
    unfold profileBytes freeListBytes
    apply sum_map_eq
    intro c hc
    have hvc : validClass c := (mem_allClasses_iff c).mp hc
    rw [hsync.free_eq c hvc]
  refine ⟨?_, ?_⟩
  · rw [hsync.bump_eq, hsync.cap_eq]; exact hcap
  · unfold RcArena.totalBytes
    rw [profileBytes_add, hlive_bytes, hfree_bytes, hsync.bump_eq, hsum]

/-- Concrete physical per-class bounds and region capacity immediately induce `WithinNeed need`
on any synced `RcArena`. -/
theorem arenaSync_withinNeed {nc : Bool} {cmax : Nat}
    {heap : Heap nc} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    {need : ClassProfile} {a : RcArena}
    (ha : Gen.AllocatorReady cmax heap addresses mem external context base bump limit slots lists)
    (hidle : BoundaryIdle slots)
    (hsync : ArenaSync a slots lists base bump limit)
    (hper : ∀ c, validClass c → liveClassCount slots c + (lists c).length ≤ need c)
    (hfit : profileBytes need ≤ regionCapacity base limit) :
    WithinNeed need a := by
  refine ⟨arenaSync_wellFormed ha hidle hsync, ?_, ?_⟩
  · intro c hc
    unfold profileAdd
    rw [hsync.live_eq c hc, hsync.free_eq c hc]
    exact hper c hc
  · rw [hsync.cap_eq]; exact hfit

private theorem publishReservedSlot_reserveSlots_eq (addr : Word) (loc : Nat) (slots : List Slot) :
    publishReservedSlot addr loc (Gen.reserveSlots addr slots) =
      slots.map (fun s => if s.address = addr then { s with kind := .live loc } else s) := by
  unfold publishReservedSlot Gen.reserveSlots
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  by_cases h : s.address = addr <;> simp [h]

private theorem map_eq_self_of_forall_ne (addr : Word) (f : Slot → Slot) (slots : List Slot)
    (hne : ∀ s ∈ slots, s.address ≠ addr)
    (hf : ∀ s, s.address ≠ addr → f s = s) :
    slots.map f = slots := by
  induction slots with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.map_cons]
      rw [hf s (hne s List.mem_cons_self),
        ih (fun t ht => hne t (List.mem_cons_of_mem _ ht))]

private theorem liveClassCount_publish_unique (slots : List Slot) (target : Slot) (loc c : Nat)
    (hnd : (slots.map Slot.address).Nodup)
    (hmem : target ∈ slots)
    (hnotLive : isLiveSlot target = false) :
    liveClassCount
      (slots.map fun s => if s.address = target.address then { s with kind := .live loc } else s) c =
      liveClassCount slots c + if target.cls = c then 1 else 0 := by
  induction slots with
  | nil => cases hmem
  | cons s ss ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      by_cases haddr : s.address = target.address
      · have hts : target = s := by
          rcases List.mem_cons.mp hmem with rfl | htail
          · rfl
          · exfalso
            exact hnd.1 (haddr ▸ List.mem_map.mpr ⟨target, htail, rfl⟩)
        subst hts
        have hss_ne : ∀ t ∈ ss, t.address ≠ target.address := by
          intro t ht heq
          exact hnd.1 (List.mem_map.mpr ⟨t, ht, heq⟩)
        have hmap_ss :
            ss.map (fun u => if u.address = target.address then { u with kind := .live loc } else u) = ss :=
          map_eq_self_of_forall_ne target.address _ ss hss_ne (fun u hu => by simp [hu])
        simp only [List.map_cons, ite_true, hmap_ss, liveClassCount, List.filter_cons,
          hnotLive, Bool.false_and]
        have hlive_new : isLiveSlot { target with kind := .live loc } = true := rfl
        rw [hlive_new]
        by_cases htc : target.cls = c
        · simp only [htc, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        · simp only [htc, decide_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · have htail : target ∈ ss := by
          rcases List.mem_cons.mp hmem with rfl | ht
          · exact absurd rfl haddr
          · exact ht
        have hih := ih hnd.2 htail
        simp only [List.map_cons, haddr, ite_false]
        unfold liveClassCount at hih ⊢
        simp only [List.filter_cons]
        cases hcond : (isLiveSlot s && decide (s.cls = c)) <;> simp [hih] <;> omega

private theorem boundaryIdle_publish_map (slots : List Slot) (addr : Word) (loc : Nat)
    (hidle : BoundaryIdle slots) :
    BoundaryIdle (slots.map fun s => if s.address = addr then { s with kind := .live loc } else s) := by
  intro s hs
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hs
  by_cases h : old.address = addr
  · simp [h, isPendingSlot, isReservedSlot]
  · simp [h]
    exact hidle old hold

private theorem publishReservedSlot_bumpSlot_eq (bump : Word) (cls loc : Nat) (slots : List Slot)
    (hne : ∀ s ∈ slots, s.address ≠ bump) :
    publishReservedSlot bump loc (Gen.bumpSlot bump cls :: slots) =
      { address := bump, cls := cls, kind := .live loc } :: slots := by
  unfold publishReservedSlot Gen.bumpSlot
  simp only [List.map_cons, ite_true]
  congr 1
  exact map_eq_self_of_forall_ne bump _ slots hne (fun u hu => by simp [hu])

private theorem liveClassCount_recycle_unique (slots : List Slot) (target : Slot) (c : Nat)
    (hnd : (slots.map Slot.address).Nodup)
    (hmem : target ∈ slots)
    (hlive : isLiveSlot target = true) :
    liveClassCount (Gen.recycleSlots target.address slots) c + (if target.cls = c then 1 else 0) =
      liveClassCount slots c := by
  unfold Gen.recycleSlots
  induction slots with
  | nil => cases hmem
  | cons s ss ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      by_cases haddr : s.address = target.address
      · have hts : target = s := by
          rcases List.mem_cons.mp hmem with rfl | htail
          · rfl
          · exfalso
            exact hnd.1 (haddr ▸ List.mem_map.mpr ⟨target, htail, rfl⟩)
        subst hts
        have hss_ne : ∀ t ∈ ss, t.address ≠ target.address := by
          intro t ht heq
          exact hnd.1 (List.mem_map.mpr ⟨t, ht, heq⟩)
        have hmap_ss :
            ss.map (fun u => if u.address = target.address then { u with kind := .free } else u) = ss :=
          map_eq_self_of_forall_ne target.address _ ss hss_ne (fun u hu => by simp [hu])
        simp only [List.map_cons, ite_true, hmap_ss, liveClassCount, List.filter_cons,
          hlive, Bool.true_and]
        have hlive_new : isLiveSlot { target with kind := .free } = false := rfl
        rw [hlive_new]
        by_cases htc : target.cls = c
        · simp only [htc, decide_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        · simp only [htc, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · have htail : target ∈ ss := by
          rcases List.mem_cons.mp hmem with rfl | ht
          · exact absurd rfl haddr
          · exact ht
        have hih := ih hnd.2 htail
        simp only [List.map_cons, haddr, ite_false]
        unfold liveClassCount at hih ⊢
        simp only [List.filter_cons]
        cases hcond : (isLiveSlot s && decide (s.cls = c)) <;> simp <;> omega

private theorem boundaryIdle_recycle (slots : List Slot) (addr : Word)
    (hidle : BoundaryIdle slots) :
    BoundaryIdle (Gen.recycleSlots addr slots) := by
  intro s hs
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hs
  by_cases h : old.address = addr
  · simp [h, isPendingSlot, isReservedSlot]
  · simp [h]
    exact hidle old hold

private theorem isLiveSlot_relabel (oldLoc freshLoc : Nat) (s : Slot) :
    isLiveSlot (Gen.relabelSlot oldLoc freshLoc s) = isLiveSlot s := by
  rcases Gen.relabelSlot_kind oldLoc freshLoc s with ⟨hold, hnew⟩ | ⟨_, hsame⟩
  · simp [isLiveSlot, hold, hnew]
  · simp [isLiveSlot, hsame]

private theorem liveClassCount_relabel (oldLoc freshLoc c : Nat) (slots : List Slot) :
    liveClassCount (slots.map (Gen.relabelSlot oldLoc freshLoc)) c = liveClassCount slots c := by
  induction slots with
  | nil => rfl
  | cons s ss ih =>
      unfold liveClassCount at ih ⊢
      simp only [List.map_cons, List.filter_cons, isLiveSlot_relabel, Gen.relabelSlot_cls]
      cases hcond : (isLiveSlot s && decide (s.cls = c)) <;> simp [ih]

private theorem boundaryIdle_relabel (oldLoc freshLoc : Nat) (slots : List Slot)
    (hidle : BoundaryIdle slots) :
    BoundaryIdle (slots.map (Gen.relabelSlot oldLoc freshLoc)) := by
  intro s hs
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hs
  rcases Gen.relabelSlot_kind oldLoc freshLoc old with ⟨_, hnew⟩ | ⟨_, hsame⟩
  · simp [isPendingSlot, isReservedSlot, hnew]
  · have ho := hidle old hold
    simp [isPendingSlot, isReservedSlot, hsame] at ho ⊢
    exact ho

private theorem runOps_append (a : RcArena) (ops₁ ops₂ : List ArenaOp) :
    a.runOps (ops₁ ++ ops₂) =
      match a.runOps ops₁ with
      | .ok a₁ => a₁.runOps ops₂
      | .oom => .oom
      | .invalid => .invalid := by
  induction ops₁ generalizing a with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, RcArena.runOps]
      cases a.step op with
      | ok a₁ => exact ih a₁
      | oom => rfl
      | invalid => rfl

private theorem withinNeed_runOps_replicate_free {need : ClassProfile} {c : Nat}
    (hc : validClass c) :
    ∀ (k : Nat) {a : RcArena},
      WithinNeed need a →
      k ≤ a.live c →
      ∃ a',
        a.runOps (List.replicate k (.free c)) = .ok a' ∧
        WithinNeed need a' ∧
        a'.cap = a.cap ∧
        a'.bump = a.bump ∧
        (∀ x, a'.live x = if x = c then a.live c - k else a.live x) ∧
        (∀ x, a'.free x = if x = c then a.free c + k else a.free x) := by
  intro k
  induction k with
  | zero =>
      intro a ha _
      refine ⟨a, rfl, ha, rfl, rfl, ?_, ?_⟩
      · intro x; by_cases h : x = c <;> simp [h]
      · intro x; by_cases h : x = c <;> simp [h]
  | succ k ih =>
      intro a ha hle
      obtain ⟨a₁, hstep, ha₁, hbump₁, hlive₁⟩ := withinNeed_free ha hc (by omega)
      have hcap₁ : a₁.cap = a.cap := by
        simp only [RcArena.step, hc.1, hc.2, show 0 < a.live c by omega, and_self, ite_true,
          ArenaOutcome.ok.injEq] at hstep
        rw [← hstep]
      have hfree₁ : a₁.free = profileInc a.free c := by
        simp only [RcArena.step, hc.1, hc.2, show 0 < a.live c by omega, and_self, ite_true,
          ArenaOutcome.ok.injEq] at hstep
        rw [← hstep]
      have hle₁ : k ≤ a₁.live c := by
        rw [hlive₁]; simp [profileDec]; omega
      obtain ⟨a₂, hrun₂, ha₂, hcap₂, hbump₂, hlive₂, hfree₂⟩ := ih ha₁ hle₁
      refine ⟨a₂, ?_, ha₂, by rw [hcap₂, hcap₁], by rw [hbump₂, hbump₁], ?_, ?_⟩
      · simp [List.replicate_succ, RcArena.runOps, hstep, hrun₂]
      · intro x
        rw [hlive₂ x, hlive₁]
        by_cases hxc : x = c
        · subst hxc; simp [profileDec]; omega
        · simp [profileDec, hxc]
      · intro x
        rw [hfree₂ x, hfree₁]
        by_cases hxc : x = c
        · subst hxc; simp [profileInc]; omega
        · simp [profileInc, hxc]

private theorem withinNeed_runOps_freeBatch {need : ClassProfile} (d : ClassProfile) :
    ∀ (cs : List Nat) {a : RcArena},
      cs.Nodup →
      (∀ c ∈ cs, validClass c) →
      (∀ c ∈ cs, d c ≤ a.live c) →
      WithinNeed need a →
      ∃ a',
        a.runOps (cs.flatMap fun c => List.replicate (d c) (.free c)) = .ok a' ∧
        WithinNeed need a' ∧
        a'.cap = a.cap ∧
        a'.bump = a.bump ∧
        (∀ x, a'.live x = if x ∈ cs then a.live x - d x else a.live x) ∧
        (∀ x, a'.free x = if x ∈ cs then a.free x + d x else a.free x) := by
  intro cs
  induction cs with
  | nil =>
      intro a _ _ _ ha
      exact ⟨a, rfl, ha, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | cons c rest ih =>
      intro a hnd hvc hd ha
      rw [List.nodup_cons] at hnd
      have hc : validClass c := hvc c List.mem_cons_self
      have hdc : d c ≤ a.live c := hd c List.mem_cons_self
      obtain ⟨a₁, hrun₁, ha₁, hcap₁, hbump₁, hlive₁, hfree₁⟩ :=
        withinNeed_runOps_replicate_free hc (d c) ha hdc
      have hd_rest : ∀ x ∈ rest, d x ≤ a₁.live x := by
        intro x hx
        have hne : x ≠ c := fun h => hnd.1 (h ▸ hx)
        rw [hlive₁ x, ite_eq_right hne]
        exact hd x (List.mem_cons_of_mem _ hx)
      obtain ⟨a₂, hrun₂, ha₂, hcap₂, hbump₂, hlive₂, hfree₂⟩ :=
        ih hnd.2 (fun x hx => hvc x (List.mem_cons_of_mem _ hx)) hd_rest ha₁
      refine ⟨a₂, ?_, ha₂, by rw [hcap₂, hcap₁], by rw [hbump₂, hbump₁], ?_, ?_⟩
      · simp only [List.flatMap_cons]
        rw [runOps_append, hrun₁]
        exact hrun₂
      · intro x
        rw [hlive₂ x]
        by_cases hxr : x ∈ rest
        · have hne : x ≠ c := fun h => hnd.1 (h ▸ hxr)
          simp [hxr, hlive₁ x, hne]
        · by_cases hxc : x = c
          · subst hxc; simp [hxr, hlive₁ x]
          · simp [hxr, hxc, hlive₁ x]
      · intro x
        rw [hfree₂ x]
        by_cases hxr : x ∈ rest
        · have hne : x ≠ c := fun h => hnd.1 (h ▸ hxr)
          simp [hxr, hfree₁ x, hne]
        · by_cases hxc : x = c
          · subst hxc; simp [hxr, hfree₁ x]
          · simp [hxr, hxc, hfree₁ x]

/-- **Concrete `T6` Allocation Non-Failure Theorem (`arenaSync_concrete_alloc_no_heap_fail`):**
From any concrete `Gen.AllocatorReady` idle state synchronized with `RcArena` under `ArenaSync`
and `WithinNeed need`, executing IxCC's real LIR allocator `Gen.allocProgram L` for any valid
layout `L` whose class `cls` satisfies `liveClassCount slots cls + 1 ≤ need cls`:
1. provably **NEVER** returns `.resource .heap`;
2. succeeds with `.ok ([cell], after)` via either `reserve_free` (zero bump advance) or
   `reserve_bump` (fitting below `limit`), preserving `Gen.AllocatorReady`;
3. simulates directly to `a.step (.alloc cls) = .ok a'` preserving `WithinNeed need`; and
4. restores `ArenaSync` and `BoundaryIdle` immediately upon publishing the reserved slot at `loc`. -/
theorem arenaSync_concrete_alloc_no_heap_fail {nc : Bool} {cmax : Nat}
    {heap : Heap nc} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    {need : ClassProfile} {a : RcArena}
    (ha : Gen.AllocatorReady cmax heap addresses mem external context base bump limit slots lists)
    (hidle : BoundaryIdle slots)
    (hsync : ArenaSync a slots lists base bump limit)
    (hneed : WithinNeed need a)
    {L : CellLayout} {cls : Nat}
    (hL : L.ok = true) (hcl : L.cls? = some cls) (hcmax : cls ≤ cmax)
    (hroom : liveClassCount slots cls + 1 ≤ need cls)
    (clock : Nat) :
    Lir.eval (Gen.allocProgram L) clock [] mem context ≠ .resource .heap ∧
    ∃ cell after next slots' lists' a',
      Lir.eval (Gen.allocProgram L) clock [] mem context = .ok ([cell], after) ∧
      Gen.AllocatorReady cmax heap addresses after external context base next limit slots' lists' ∧
      ((∃ tail, lists cls = cell :: tail ∧ next = bump ∧
          slots' = Gen.reserveSlots cell slots ∧ lists' = Gen.popFree lists cls) ∨
       (lists cls = [] ∧ cell = bump ∧ next = bump + UInt64.ofNat (classBytes cls) ∧
          slots' = Gen.bumpSlot bump cls :: slots ∧ lists' = lists)) ∧
      (∃ chosen ∈ slots', chosen.address = cell ∧ chosen.cls = cls ∧ chosen.kind = .reserved ∧
        IxCC.Rt.Proof.WordAt after cell (dynamicHeader L.nobj cls L.tag 1)) ∧
      a.step (.alloc cls) = .ok a' ∧
      WithinNeed need a' ∧
      bumpUsed base next ≤ profileBytes need ∧
      bumpUsed base next ≤ regionCapacity base limit ∧
      (∀ loc,
        ArenaSync a' (publishReservedSlot cell loc slots') lists' base next limit ∧
        BoundaryIdle (publishReservedSlot cell loc slots')) := by
  have hsp := CellLayout.cls_spec hL hcl
  have hvc : validClass cls := ⟨by omega, hsp.2.1⟩
  have hroom_a : a.live cls + 1 ≤ need cls := by
    rw [hsync.live_eq cls hvc]; exact hroom
  have hnd : (slots.map Slot.address).Nodup := arenaPartition_nodup_addresses ha.idle.partition
  cases hlist : lists cls with
  | cons cell tail =>
      obtain ⟨target, ht, haddr, htc, htk⟩ := ha.idle.free_placed cls cell (by rw [hlist]; simp)
      have hhead : lists target.cls = target.address :: tail := by rw [htc, haddr]; exact hlist
      obtain ⟨hev, hready, hmem_res, hw⟩ := ha.reserve_free ht hhead htc hL hcl clock
      have hpop_eq : Gen.popFree lists target.cls = Gen.popFree lists cls := by rw [htc]
      rw [hpop_eq] at hready
      rw [haddr] at hev hready hmem_res hw
      have hfree_pos : 0 < a.free cls := by
        rw [hsync.free_eq cls hvc, hlist]
        exact Nat.succ_pos _
      obtain ⟨a', hstep, hneed', hlive'⟩ := withinNeed_alloc hneed hvc hroom_a
      have ha'_eq : a' = { a with live := profileInc a.live cls, free := profileDec a.free cls } := by
        simp only [RcArena.step, hvc.1, hvc.2, hfree_pos, and_self, ite_true,
          ArenaOutcome.ok.injEq] at hstep
        exact hstep.symm
      obtain ⟨hb_le, _, hb_cap⟩ := allocator_highWater_le hneed'
      have hbump_eq : a'.bump = bumpUsed base bump := by
        rw [ha'_eq]; exact hsync.bump_eq
      have hcap_eq : a'.cap = regionCapacity base limit := by
        rw [ha'_eq]; exact hsync.cap_eq
      refine ⟨(by rw [hev]; intro h; cases h),
        cell, _, bump, Gen.reserveSlots cell slots, Gen.popFree lists cls, a',
        hev, hready, Or.inl ⟨tail, rfl, rfl, rfl, rfl⟩,
        ⟨{ address := cell, cls := target.cls, kind := .reserved }, hmem_res, rfl, htc, rfl, hw⟩,
        hstep, hneed', by omega, by omega, ?_⟩
      intro loc
      rw [publishReservedSlot_reserveSlots_eq]
      refine ⟨⟨hcap_eq, hbump_eq, ?_, ?_⟩, boundaryIdle_publish_map slots cell loc hidle⟩
      · intro c hc
        rw [hlive']
        have hnotLive : isLiveSlot target = false := by simp [isLiveSlot, htk]
        have hcount := liveClassCount_publish_unique slots target loc c hnd ht hnotLive
        rw [haddr, htc] at hcount
        rw [hcount, ← hsync.live_eq c hc]
        by_cases hcc : c = cls
        · subst hcc; simp [profileInc]
        · have hne : cls ≠ c := fun h => hcc h.symm
          simp [profileInc, hcc, hne]
      · intro c hc
        rw [ha'_eq]
        by_cases hcc : c = cls
        · subst hcc
          simp only [profileDec, ite_true, Gen.popFree, hlist, List.tail_cons, hsync.free_eq c hc]
          simp
        · simp only [profileDec, ite_eq_right hcc, Gen.popFree, hsync.free_eq c hc]
  | nil =>
      have hfree0 : a.free cls = 0 := by
        rw [hsync.free_eq cls hvc, hlist]; rfl
      obtain ⟨a', hstep, hneed', hlive'⟩ := withinNeed_alloc hneed hvc hroom_a
      have hfits_a : a.bump + classBytes cls ≤ a.cap := by
        simp only [RcArena.step, hvc.1, hvc.2, and_self, ite_true, hfree0,
          Nat.lt_irrefl, ite_false] at hstep
        split at hstep
        · assumption
        · cases hstep
      have ha'_eq : a' = { a with bump := a.bump + classBytes cls, live := profileInc a.live cls } := by
        simp only [RcArena.step, hvc.1, hvc.2, and_self, ite_true, hfree0,
          Nat.lt_irrefl, ite_false, hfits_a, ArenaOutcome.ok.injEq] at hstep
        exact hstep.symm
      have hb := ha.idle.partition.bounds
      have hfits_phys : bump.toNat + classBytes cls ≤ limit.toNat := by
        have hbe := hsync.bump_eq
        have hce := hsync.cap_eq
        unfold bumpUsed at hbe
        unfold regionCapacity at hce
        omega
      obtain ⟨hev, hready, hw⟩ := ha.reserve_bump hL hcl hcmax hlist hfits_phys clock
      let next : Word := bump + UInt64.ofNat (classBytes cls)
      have hnext_toNat : next.toNat = bump.toNat + classBytes cls :=
        IxCC.Rt.Proof.addr_toNat (by omega)
      have hbump_eq : a'.bump = bumpUsed base next := by
        rw [ha'_eq]
        change a.bump + classBytes cls = next.toNat - base.toNat
        rw [hsync.bump_eq, hnext_toNat]
        unfold bumpUsed
        omega
      have hcap_eq : a'.cap = regionCapacity base limit := by
        rw [ha'_eq]; exact hsync.cap_eq
      obtain ⟨hb_le, _, hb_cap⟩ := allocator_highWater_le hneed'
      have hne_slots : ∀ s ∈ slots, s.address ≠ bump := by
        intro s hs heq
        have hv := ha.idle.partition.valid s hs
        have hpos := classWords_pos hv.1
        rw [heq] at hv
        omega
      refine ⟨(by rw [hev]; intro h; cases h),
        bump, _, next, Gen.bumpSlot bump cls :: slots, lists, a',
        hev, hready, Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩,
        ⟨Gen.bumpSlot bump cls, List.mem_cons_self, rfl, rfl, rfl, hw⟩,
        hstep, hneed', by omega, by omega, ?_⟩
      intro loc
      rw [publishReservedSlot_bumpSlot_eq bump cls loc slots hne_slots]
      refine ⟨⟨hcap_eq, hbump_eq, ?_, ?_⟩, ?_⟩
      · intro c hc
        rw [hlive']
        unfold liveClassCount
        simp only [List.filter_cons, isLiveSlot, Bool.true_and]
        by_cases hcc : c = cls
        · subst hcc
          simp only [profileInc, ite_true, decide_true, List.length_cons]
          rw [hsync.live_eq c hc]; rfl
        · have hne : cls ≠ c := fun h => hcc h.symm
          simp only [profileInc, ite_eq_right hcc, decide_eq_false hne]
          exact hsync.live_eq c hc
      · intro c hc
        rw [ha'_eq]
        exact hsync.free_eq c hc
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | htail
        · simp [isPendingSlot, isReservedSlot]
        · exact hidle s htail

/-- In-place reuse (`Gen.inPlace_ready` via `Gen.relabelSlot`) simulates `.reuse cls` with zero
bump advance and preserves `ArenaSync`, `WithinNeed`, and `BoundaryIdle`. -/
theorem arenaSync_concrete_reuse {slots : List Slot} {lists : Nat → List Word}
    {base bump limit : Word} {need : ClassProfile} {a : RcArena}
    (hidle : BoundaryIdle slots)
    (hsync : ArenaSync a slots lists base bump limit)
    (hneed : WithinNeed need a)
    {oldLoc freshLoc cls : Nat}
    (hvc : validClass cls)
    (hlive : 0 < liveClassCount slots cls) :
    a.step (.reuse cls) = .ok a ∧
      WithinNeed need a ∧
      ArenaSync a (slots.map (Gen.relabelSlot oldLoc freshLoc)) lists base bump limit ∧
      BoundaryIdle (slots.map (Gen.relabelSlot oldLoc freshLoc)) := by
  have hlive_a : 0 < a.live cls := by rw [hsync.live_eq cls hvc]; exact hlive
  obtain ⟨hstep, hneed'⟩ := withinNeed_reuse hneed hvc hlive_a
  refine ⟨hstep, hneed', ?_, boundaryIdle_relabel oldLoc freshLoc slots hidle⟩
  refine ⟨hsync.cap_eq, hsync.bump_eq, ?_, hsync.free_eq⟩
  intro c hc
  rw [liveClassCount_relabel, hsync.live_eq c hc]

/-- Single unique-leaf recycle (`Gen.freeLeaf_caller_complete_frame` via `Gen.recycleSlots` +
`Gen.pushFree`) simulates `.free parent.cls` with zero bump advance and preserves `ArenaSync`,
`WithinNeed`, and `BoundaryIdle`. -/
theorem arenaSync_freeLeaf_step {nc : Bool} {cmax : Nat}
    {heap : Heap nc} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    {need : ClassProfile} {a : RcArena}
    (ha : Gen.AllocatorReady cmax heap addresses mem external context base bump limit slots lists)
    (hidle : BoundaryIdle slots)
    (hsync : ArenaSync a slots lists base bump limit)
    (hneed : WithinNeed need a)
    {parent : Slot} {loc : Nat}
    (hmem : parent ∈ slots)
    (hkind : parent.kind = .live loc) :
    ∃ a',
      a.step (.free parent.cls) = .ok a' ∧
      WithinNeed need a' ∧
      a'.bump = a.bump ∧
      ArenaSync a' (Gen.recycleSlots parent.address slots)
        (Gen.pushFree lists parent.cls parent.address) base bump limit ∧
      BoundaryIdle (Gen.recycleSlots parent.address slots) := by
  have hv := ha.idle.partition.valid parent hmem
  have hvc : validClass parent.cls := ⟨hv.1, hv.2.1⟩
  have hlive_p : isLiveSlot parent = true := by simp [isLiveSlot, hkind]
  have hnd : (slots.map Slot.address).Nodup := arenaPartition_nodup_addresses ha.idle.partition
  have hrec := liveClassCount_recycle_unique slots parent parent.cls hnd hmem hlive_p
  have hlive_pos : 0 < a.live parent.cls := by
    rw [hsync.live_eq parent.cls hvc]
    simp only [ite_true] at hrec
    omega
  obtain ⟨a', hstep, hneed', hbump', hlive'⟩ := withinNeed_free hneed hvc hlive_pos
  have ha'_eq : a' = { a with live := profileDec a.live parent.cls, free := profileInc a.free parent.cls } := by
    simp only [RcArena.step, hvc.1, hvc.2, hlive_pos, and_self, ite_true,
      ArenaOutcome.ok.injEq] at hstep
    exact hstep.symm
  refine ⟨a', hstep, hneed', hbump', ?_, boundaryIdle_recycle slots parent.address hidle⟩
  refine ⟨by rw [ha'_eq]; exact hsync.cap_eq, by rw [hbump']; exact hsync.bump_eq, ?_, ?_⟩
  · intro c hc
    have hrc := liveClassCount_recycle_unique slots parent c hnd hmem hlive_p
    rw [hlive']
    by_cases hcc : c = parent.cls
    · subst hcc
      simp only [profileDec, ite_true, hsync.live_eq parent.cls hc]
      simp only [ite_true] at hrc
      omega
    · have hne : parent.cls ≠ c := fun h => hcc h.symm
      simp only [profileDec, ite_eq_right hcc, hsync.live_eq c hc]
      simp only [ite_eq_right hne, Nat.add_zero] at hrc
      exact hrc.symm
  · intro c hc
    rw [ha'_eq]
    by_cases hcc : c = parent.cls
    · subst hcc
      simp [profileInc, Gen.pushFree, hsync.free_eq parent.cls hc]
    · simp [profileInc, Gen.pushFree, hcc, hsync.free_eq c hc]

/-- Arbitrary concrete release (`Gen.AllocatorReady.release_caller_ready` /
`Gen.freeDeep_caller_complete_frame`) conserving per-class slot totals and never creating live
cells simulates into a batch of `.free c` operations on `RcArena` with zero bump advance,
preserving `ArenaSync` and `WithinNeed need`. -/
theorem arenaSync_concrete_release_step {nc : Bool} {cmax : Nat}
    {heap heap' : Heap nc} {addresses addresses' : AddressMap}
    {mem mem' : X86.Memory} {external external' : Nat → Nat}
    {context base bump limit : Word}
    {slots slots' : List Slot} {lists lists' : Nat → List Word}
    {need : ClassProfile} {a : RcArena}
    (ha : Gen.AllocatorReady cmax heap addresses mem external context base bump limit slots lists)
    (ha' : Gen.AllocatorReady cmax heap' addresses' mem' external' context base bump limit slots' lists')
    (hidle : BoundaryIdle slots)
    (hidle' : BoundaryIdle slots')
    (hsync : ArenaSync a slots lists base bump limit)
    (hneed : WithinNeed need a)
    (hcons : SlotClassConserved slots slots')
    (hle : ∀ c, validClass c → liveClassCount slots' c ≤ liveClassCount slots c) :
    ∃ ops a',
      a.runOps ops = .ok a' ∧
      WithinNeed need a' ∧
      a'.bump = a.bump ∧
      ArenaSync a' slots' lists' base bump limit := by
  let d : ClassProfile := fun c => liveClassCount slots c - liveClassCount slots' c
  have hd_le : ∀ c ∈ allClasses, d c ≤ a.live c := by
    intro c hc
    have hvc : validClass c := (mem_allClasses_iff c).mp hc
    rw [hsync.live_eq c hvc]
    exact Nat.sub_le _ _
  obtain ⟨a', hrun, hneed', hcap', hbump', hlive', hfree'⟩ :=
    withinNeed_runOps_freeBatch d allClasses nodup_allClasses
      (fun c hc => (mem_allClasses_iff c).mp hc) hd_le hneed
  refine ⟨allClasses.flatMap (fun c => List.replicate (d c) (.free c)), a', hrun, hneed', hbump', ?_⟩
  refine ⟨by rw [hcap']; exact hsync.cap_eq, by rw [hbump']; exact hsync.bump_eq, ?_, ?_⟩
  · intro c hc
    have hmem : c ∈ allClasses := (mem_allClasses_iff c).mpr hc
    rw [hlive' c]
    simp only [hmem, ite_true, hsync.live_eq c hc]
    have hle_c := hle c hc
    dsimp [d]
    omega
  · intro c hc
    have hmem : c ∈ allClasses := (mem_allClasses_iff c).mpr hc
    rw [hfree' c]
    simp only [hmem, ite_true, hsync.free_eq c hc]
    have hfl := releaseInvariant_freeList_length_eq_freeClassCount ha.idle c
    have hfl' := releaseInvariant_freeList_length_eq_freeClassCount ha'.idle c
    have hsp := boundaryIdle_classCount_split hidle c
    have hsp' := boundaryIdle_classCount_split hidle' c
    have hcs := hcons c hc
    have hle_c := hle c hc
    dsimp [d]
    omega

/-- Single-step `ArenaSync` simulation for every `ConcreteStep need` transition. -/
theorem arenaSync_step_sound {nc : Bool} {cmax : Nat} {context base limit : Word}
    {need : ClassProfile} {s s' : PhysState nc cmax context base limit} {a : RcArena}
    (hstep : ConcreteStep need s s')
    (hsync : ArenaSync a s.slots s.lists base s.bump limit)
    (hneed : WithinNeed need a) :
    ∃ ops a',
      a.runOps ops = .ok a' ∧
      ArenaSync a' s'.slots s'.lists base s'.bump limit ∧
      WithinNeed need a' ∧
      bumpUsed base s'.bump ≤ profileBytes need ∧
      bumpUsed base s'.bump ≤ regionCapacity base limit := by
  cases hstep with
  | alloc L cls clock loc cell after slotsRes hL hcl hcmax hroom heval _ hbranch hpub =>
      obtain ⟨_, cell', after', next', slotsRes', lists', a', heval', _, hbranch', _,
        ha_step, hneed', hble, hbcap, hpub_sync⟩ :=
        arenaSync_concrete_alloc_no_heap_fail s.ready s.idle hsync hneed hL hcl hcmax hroom clock
      rw [heval] at heval'
      injection heval' with hpair
      injection hpair with hcells _
      injection hcells with hcell_eq _
      subst hcell_eq
      have hsync_eq : s'.bump = next' ∧ slotsRes = slotsRes' ∧ s'.lists = lists' := by
        rcases hbranch with ⟨tail, hlist, hbp, hsr, hlt⟩ | ⟨hlist, hcb, hbp, hsr, hlt⟩
        · rcases hbranch' with ⟨tail', hlist', hbp', hsr', hlt'⟩ | ⟨hlist', _, _, _, _⟩
          · exact ⟨by rw [hbp, hbp'], by rw [hsr, hsr'], by rw [hlt, hlt']⟩
          · rw [hlist] at hlist'; cases hlist'
        · rcases hbranch' with ⟨tail', hlist', _, _, _⟩ | ⟨_, _, hbp', hsr', hlt'⟩
          · rw [hlist] at hlist'; cases hlist'
          · exact ⟨by rw [hbp, hbp'], by rw [hsr, hsr'], by rw [hlt, hlt']⟩
      rcases hsync_eq with ⟨hbp_eq, hsr_eq, hlt_eq⟩
      refine ⟨[.alloc cls], a', by simp [RcArena.runOps, ha_step], ?_, hneed', ?_, ?_⟩
      · rw [hpub, hbp_eq, hsr_eq, hlt_eq]
        exact (hpub_sync loc).1
      · rw [hbp_eq]; exact hble
      · rw [hbp_eq]; exact hbcap
  | reuse oldLoc freshLoc cls hvc hlive hbp hlt hsl =>
      obtain ⟨ha_step, hneed', hsync', _⟩ :=
        arenaSync_concrete_reuse s.idle hsync hneed hvc hlive
      obtain ⟨hb_le, _, hb_cap⟩ := allocator_highWater_le hneed'
      refine ⟨[.reuse cls], a, by simp [RcArena.runOps, ha_step], ?_, hneed', ?_, ?_⟩
      · rw [hbp, hlt, hsl]; exact hsync'
      · rw [hbp, ← hsync.bump_eq]; exact hb_le
      · rw [hbp, ← hsync.bump_eq, ← hsync.cap_eq]; exact hb_cap
  | freeLeaf parent loc hmem hkind hbp hsl hlt =>
      obtain ⟨a', ha_step, hneed', hbump', hsync', _⟩ :=
        arenaSync_freeLeaf_step s.ready s.idle hsync hneed hmem hkind
      obtain ⟨hb_le, _, hb_cap⟩ := allocator_highWater_le hneed'
      refine ⟨[.free parent.cls], a', by simp [RcArena.runOps, ha_step], ?_, hneed', ?_, ?_⟩
      · rw [hbp, hsl, hlt]; exact hsync'
      · rw [hbp, ← hsync.bump_eq, ← hbump']; exact hb_le
      · rw [hbp, ← hsync.bump_eq, ← hbump', ← hsync'.cap_eq]; exact hb_cap
  | release hbp hcons hle =>
      have hready' : Gen.AllocatorReady cmax s'.heap s'.addresses s'.mem s'.external
          context base s.bump limit s'.slots s'.lists := hbp ▸ s'.ready
      obtain ⟨ops, a', hrun, hneed', hbump', hsync'⟩ :=
        arenaSync_concrete_release_step s.ready hready' s.idle s'.idle hsync hneed hcons hle
      obtain ⟨hb_le, _, hb_cap⟩ := allocator_highWater_le hneed'
      refine ⟨ops, a', hrun, ?_, hneed', ?_, ?_⟩
      · rw [hbp]; exact hsync'
      · rw [hbp, ← hsync.bump_eq, ← hbump']; exact hb_le
      · rw [hbp, ← hsync.bump_eq, ← hbump', ← hsync'.cap_eq]; exact hb_cap
  | inc hbp hsl hlt =>
      obtain ⟨hb_le, _, hb_cap⟩ := allocator_highWater_le hneed
      refine ⟨[], a, rfl, ?_, hneed, ?_, ?_⟩
      · rw [hbp, hsl, hlt]; exact hsync
      · rw [hbp, ← hsync.bump_eq]; exact hb_le
      · rw [hbp, ← hsync.bump_eq, ← hsync.cap_eq]; exact hb_cap

/-- **Concrete `T6` Multi-Step Trace Soundness (`arenaSync_trace_sound`):**
Every multi-step concrete `AllocatorReady` trace `ConcreteTrace need s₀ s_n` starting from a
synchronized `WithinNeed need a₀` state simulates directly into `a₀.runOps ops = .ok a_n`,
preserves `ArenaSync` and `WithinNeed need`, bounds physical bump usage by
`profileBytes need ≤ regionCapacity base limit`, and guarantees that any subsequent concrete
`Lir.eval (Gen.allocProgram L)` within `need` NEVER returns `.resource .heap`. -/
theorem arenaSync_trace_sound {nc : Bool} {cmax : Nat} {context base limit : Word}
    {need : ClassProfile} {s₀ s_n : PhysState nc cmax context base limit} {a₀ : RcArena}
    (htrace : ConcreteTrace need s₀ s_n)
    (hsync₀ : ArenaSync a₀ s₀.slots s₀.lists base s₀.bump limit)
    (hneed₀ : WithinNeed need a₀) :
    (∃ ops a_n,
      a₀.runOps ops = .ok a_n ∧
      ArenaSync a_n s_n.slots s_n.lists base s_n.bump limit ∧
      WithinNeed need a_n ∧
      bumpUsed base s_n.bump ≤ profileBytes need ∧
      bumpUsed base s_n.bump ≤ regionCapacity base limit) ∧
    (∀ (L : CellLayout) (cls clock : Nat),
      L.ok = true →
      L.cls? = some cls →
      cls ≤ cmax →
      liveClassCount s_n.slots cls + 1 ≤ need cls →
      Lir.eval (Gen.allocProgram L) clock [] s_n.mem context ≠ .resource .heap) := by
  have hsim : ∃ ops a_n,
      a₀.runOps ops = .ok a_n ∧
      ArenaSync a_n s_n.slots s_n.lists base s_n.bump limit ∧
      WithinNeed need a_n ∧
      bumpUsed base s_n.bump ≤ profileBytes need ∧
      bumpUsed base s_n.bump ≤ regionCapacity base limit := by
    induction htrace with
    | refl =>
        obtain ⟨hb_le, _, hb_cap⟩ := allocator_highWater_le hneed₀
        exact ⟨[], a₀, rfl, hsync₀, hneed₀,
          by rw [← hsync₀.bump_eq]; exact hb_le,
          by rw [← hsync₀.bump_eq, ← hsync₀.cap_eq]; exact hb_cap⟩
    | @tail s₁ s₂ _ hstep ih =>
        obtain ⟨ops₁, a₁, hrun₁, hsync₁, hneed₁, _, _⟩ := ih
        obtain ⟨ops₂, a₂, hrun₂, hsync₂, hneed₂, hble₂, hbcap₂⟩ :=
          arenaSync_step_sound hstep hsync₁ hneed₁
        refine ⟨ops₁ ++ ops₂, a₂, ?_, hsync₂, hneed₂, hble₂, hbcap₂⟩
        rw [runOps_append, hrun₁]
        exact hrun₂
  refine ⟨hsim, ?_⟩
  obtain ⟨_, a_n, _, hsync_n, hneed_n, _, _⟩ := hsim
  intro L cls clock hL hcl hcmax hroom
  exact (arenaSync_concrete_alloc_no_heap_fail s_n.ready s_n.idle hsync_n hneed_n
    hL hcl hcmax hroom clock).1

/-- End-to-end corollary from an empty initialized allocator state (such as `Gen.Init.empty_ready`
or `Gen.Init.cxInit_ready`) when `profileBytes need ≤ regionCapacity base limit`. -/
theorem arenaSync_cxInit_trace_sound {nc : Bool} {cmax : Nat} {context base limit : Word}
    {need : ClassProfile} {s₀ s_n : PhysState nc cmax context base limit}
    (hbump₀ : s₀.bump = base)
    (hslots₀ : s₀.slots = [])
    (hlists₀ : s₀.lists = fun _ => [])
    (hfit : profileBytes need ≤ regionCapacity base limit)
    (htrace : ConcreteTrace need s₀ s_n) :
    (∃ ops a_n,
      (RcArena.empty (regionCapacity base limit)).runOps ops = .ok a_n ∧
      ArenaSync a_n s_n.slots s_n.lists base s_n.bump limit ∧
      WithinNeed need a_n ∧
      bumpUsed base s_n.bump ≤ profileBytes need ∧
      bumpUsed base s_n.bump ≤ regionCapacity base limit) ∧
    (∀ (L : CellLayout) (cls clock : Nat),
      L.ok = true →
      L.cls? = some cls →
      cls ≤ cmax →
      liveClassCount s_n.slots cls + 1 ≤ need cls →
      Lir.eval (Gen.allocProgram L) clock [] s_n.mem context ≠ .resource .heap) := by
  obtain ⟨hsync₀, _, hneed₀⟩ := arenaSync_empty_withinNeed hfit
  have hsync₀' : ArenaSync (RcArena.empty (regionCapacity base limit))
      s₀.slots s₀.lists base s₀.bump limit := by
    rw [hbump₀, hslots₀, hlists₀]
    exact hsync₀
  exact arenaSync_trace_sound htrace hsync₀' hneed₀

end IxCC.Rt.Rc.SpaceBound

