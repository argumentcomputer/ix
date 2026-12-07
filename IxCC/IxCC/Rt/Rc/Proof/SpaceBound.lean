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

end IxCC.Rt.Rc.SpaceBound

