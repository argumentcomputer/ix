import IxOS.Monitor

/-!
# IxOS Living-Runtime Safety, Isolation, Conservation & Defragmentation Proofs (`IxOS.Proof`)

Machine-checked theorems directly about the executed `MonitorState.step` function, using
exclusively Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`,
zero `native_decide`, zero custom axioms):

1. **Master Inductive Invariant (`step_preserves_wellFormed`, `steps_preserves_wellFormed`)**:
   Every `MonitorReq` (and every finite request trace) preserves `MonitorState.WellFormed`:
   Ring-0 code admission, `elfHash` deduplication, pairwise disjoint slabs, exclusive write
   ownership, channel type-address integrity, zero dangling arena/slab pointers, and
   per-core execution exclusivity.
2. **Physical Slab Conservation (`step_conserves_slabs`)**:
   No monitor transition ever creates, destroys, or leaks a physical slab: both slab count
   and slab geometry (`id`, `base`, `byteSize`) are invariant across every step.
3. **Zero-Copy Ownership Transfer (`sendOwned_transfers_exclusive_write`)**:
   After `sendOwned` followed by `recvMsg`, the sender has zero write access to the
   transferred slab while the receiver holds exclusive write ownership—with zero byte copies.
4. **Zero-Copy Frozen Sharing & Reclamation (`sendFrozen_preserves_readonly`)**:
   Sharing a frozen arena across SIPs keeps its backing slabs strictly non-writable (`PF_R`).
5. **Content-Addressed IPC Type Soundness (`ipc_type_soundness`)**:
   Every message received on channel `cid` has `payload.typeAddr = ch.typeAddr`.
6. **Cross-Class & Cross-SIP Slab Reuse (`cross_sip_slab_reuse`)**:
   Releasing an empty slab from SIP A (class `c₁`) immediately allows SIP B to allocate
   a slab from the shared pool for any valid size class `c₂`, formally establishing zero
   cross-class / cross-SIP slab stranding without a tracing GC.
7. **Complete Isolated Teardown (`killSip_reclaims_all`)**:
   Killing a SIP returns every private slab it held to `.free`, removes all of its
   frozen-arena references, and leaves every peer SIP's private slabs untouched.
8. **Fail-Closed Ring-0 Admission (`unadmitted_code_refused`)**:
   Any `CodeModule` with `ring0Admitted = false` is unconditionally rejected with zero
   state change.
9. **Unique Network & GPU Hardware Drivers & Zero-Race DMA Ownership**:
   - Network (`grantNetDriver_unique`, `netDriver_revoked_on_exit`, `netDriver_revoked_on_kill`,
     `pinSlabForNet_non_holder_refused`, `unpinSlabFromNet_non_holder_refused`,
     `pinSlabForNet_revokes_cpu_write`, `unpinSlabFromNet_restores_owner`);
   - GPU (`grantGpuDevice_unique`, `gpuDevice_revoked_on_exit`, `gpuDevice_revoked_on_kill`,
     `pinSlabForGpu_non_holder_refused`, `unpinSlabFromGpu_non_holder_refused`,
     `gpuDma_not_cpu_writable`, `killSip_no_dma_uaf`, `unpinSlabFromGpu_reclaims_dead_owner`,
     `gpuHolder_exit_reclaims_all_dma`).
10. **Non-Vacuity Witness (`init_mkUniform_wellFormed`)**:
   Constructs a concrete well-formed initial `MonitorState` over a uniform slab pool.
-/

set_option autoImplicit false

namespace IxOS

/-! ## 1. List & Multiset Helper Lemmas -/

private theorem mem_of_find?_eq_some {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : xs.find? p = some x) : x ∈ xs ∧ p x = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

private theorem unique_of_nodup_map {α β : Type} {f : α → β} {xs : List α}
    (hnodup : (xs.map f).Nodup) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (heq : f x = f y) :
    x = y := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hnotmem, htail⟩ := hnodup
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact False.elim (hnotmem (List.mem_map.mpr ⟨y, hy', heq.symm⟩))
    · exact False.elim (hnotmem (List.mem_map.mpr ⟨x, hx', heq⟩))
    · exact ih htail hx' hy'

private theorem nodup_map_of_eq {α β : Type} {f g : α → β} {xs : List α}
    (h : (xs.map f).Nodup) (heq : ∀ x ∈ xs, g x = f x) : (xs.map g).Nodup := by
  have hmap : xs.map g = xs.map f := List.map_congr_left heq
  rw [hmap]
  exact h

private theorem nodup_map_map {α β : Type} {g : α → α} {f : α → β} {xs : List α}
    (h : (xs.map f).Nodup) (hpres : ∀ x ∈ xs, f (g x) = f x) :
    ((xs.map g).map f).Nodup := by
  rw [List.map_map]
  exact nodup_map_of_eq h (fun x hx => hpres x hx)

private theorem nodup_filter {α : Type} {p : α → Bool} {xs : List α}
    (h : xs.Nodup) : (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at h
    simp only [List.filter_cons]
    split
    · simp only [List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩
    · exact ih h.2

private theorem nodup_map_filter {α β : Type} {p : α → Bool} {f : α → β} {xs : List α}
    (h : (xs.map f).Nodup) : ((xs.filter p).map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => h.1 ?_, ih h.2⟩
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, hfy⟩
    · exact ih h.2

private theorem countOf_pos_iff_mem {α : Type} [BEq α] [LawfulBEq α] (x : α) (xs : List α) :
    0 < countOf x xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [countOf]
  | cons y ys ih =>
    simp only [countOf, List.mem_cons]
    by_cases h : y = x
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte, true_or, iff_true]
      omega
    · have hne : (y == x) = false := beq_false_of_ne h
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      constructor
      · intro hpos; exact Or.inr (ih.mp hpos)
      · rintro (rfl | hmem)
        · exact absurd rfl h
        · exact ih.mpr hmem

private theorem countOf_eq_zero_iff_not_mem {α : Type} [BEq α] [LawfulBEq α] (x : α) (xs : List α) :
    countOf x xs = 0 ↔ x ∉ xs := by
  have h := countOf_pos_iff_mem x xs
  constructor
  · intro hz hm
    have hpos := h.mpr hm
    omega
  · intro hnm
    cases hc : countOf x xs with
    | zero => rfl
    | succ k =>
      have hm := h.mp (by rw [hc]; exact Nat.succ_pos k)
      exact False.elim (hnm hm)

private theorem countOf_cons_self {α : Type} [BEq α] [LawfulBEq α] (x : α) (xs : List α) :
    countOf x (x :: xs) = countOf x xs + 1 := by
  simp [countOf, Nat.add_comm]

private theorem countOf_cons_ne {α : Type} [BEq α] [LawfulBEq α] {x y : α} (h : y ≠ x)
    (xs : List α) : countOf x (y :: xs) = countOf x xs := by
  have hne : (y == x) = false := beq_false_of_ne h
  simp [countOf, hne]

private theorem countOf_eraseFirst_self {α : Type} [BEq α] [LawfulBEq α] (x : α) (xs : List α) :
    countOf x (eraseFirst x xs) = countOf x xs - 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold eraseFirst
    by_cases h : y = x
    · subst h; simp [countOf]
    · have hne : (y == x) = false := beq_false_of_ne h
      simp [hne, countOf, ih]

private theorem countOf_eraseFirst_ne {α : Type} [BEq α] [LawfulBEq α] {x y : α} (h : y ≠ x)
    (xs : List α) : countOf x (eraseFirst y xs) = countOf x xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    unfold eraseFirst
    by_cases hzy : z = y
    · subst hzy
      have hne : (z == x) = false := beq_false_of_ne h
      simp [countOf, hne]
    · have hne : (z == y) = false := beq_false_of_ne hzy
      simp [hne, countOf, ih]

private theorem countOf_filter_ne {α : Type} [BEq α] [LawfulBEq α] {x y : α} (h : x ≠ y)
    (xs : List α) : countOf x (xs.filter fun z => z != y) = countOf x xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.filter_cons]
    by_cases hzy : z = y
    · subst hzy
      have hzx : (z == x) = false := beq_false_of_ne h.symm
      simp [countOf, hzx, ih]
    · have hbne : (z != y) = true := by simp [bne, beq_false_of_ne hzy]
      simp [hbne, countOf, ih]

private theorem countOf_filter_eq {α : Type} [BEq α] [LawfulBEq α] (x : α) (xs : List α) :
    countOf x (xs.filter fun z => z != x) = 0 := by
  rw [countOf_eq_zero_iff_not_mem]
  intro hm
  have h := (List.mem_filter.mp hm).2
  simp at h

private theorem mem_eraseFirst_subset {α : Type} [BEq α] [LawfulBEq α] {x y : α} {xs : List α}
    (h : y ∈ eraseFirst x xs) : y ∈ xs := by
  induction xs with
  | nil => cases h
  | cons z zs ih =>
    unfold eraseFirst at h
    by_cases hzx : z = x
    · subst hzx; simp only [beq_self_eq_true, ↓reduceIte] at h; exact List.mem_cons_of_mem z h
    · have hne : (z == x) = false := beq_false_of_ne hzx
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem z (ih ht)

private theorem isEmpty_eq_false_iff_ne_nil {α : Type} (xs : List α) :
    xs.isEmpty = false ↔ xs ≠ [] := by
  cases xs <;> simp

private theorem queuedFrozenCount_empty (ch : Channel) (aid : ArenaId) (h : ch.queue = []) :
    MonitorState.queuedFrozenCount ch aid = 0 := by
  simp [MonitorState.queuedFrozenCount, h]

private theorem queuedFrozenCount_pos_iff (ch : Channel) (aid : ArenaId) :
    0 < MonitorState.queuedFrozenCount ch aid ↔
      ∃ off ta, Payload.frozen aid off ta ∈ ch.queue := by
  unfold MonitorState.queuedFrozenCount
  rw [List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hm, hfilt⟩ := List.mem_filter.mp hp
    cases p with
    | frozen a off ta =>
      simp only [beq_iff_eq] at hfilt
      subst hfilt
      exact ⟨off, ta, hm⟩
    | owned _ _ _ | inlineWord _ _ => cases hfilt
  · rintro ⟨off, ta, hm⟩
    exact ⟨.frozen aid off ta, List.mem_filter.mpr ⟨hm, by simp⟩⟩

private theorem queuedFrozenCount_eq_zero_iff (ch : Channel) (aid : ArenaId) :
    MonitorState.queuedFrozenCount ch aid = 0 ↔
      ∀ off ta, Payload.frozen aid off ta ∉ ch.queue := by
  have h := queuedFrozenCount_pos_iff ch aid
  constructor
  · intro hz off ta hm
    have hpos : 0 < MonitorState.queuedFrozenCount ch aid := h.mpr ⟨off, ta, hm⟩
    omega
  · intro hno
    cases hz : MonitorState.queuedFrozenCount ch aid with
    | zero => rfl
    | succ k =>
      obtain ⟨off, ta, hm⟩ := h.mp (by omega)
      exact False.elim (hno off ta hm)

private theorem queuedFrozenCount_append (ch : Channel) (p : Payload) (aid : ArenaId) :
    MonitorState.queuedFrozenCount { ch with queue := ch.queue ++ [p] } aid =
      MonitorState.queuedFrozenCount ch aid +
        (match p with | .frozen a _ _ => if a == aid then 1 else 0 | _ => 0) := by
  unfold MonitorState.queuedFrozenCount
  simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  cases p <;> simp
  · split <;> simp

private theorem queuedFrozenCount_cons_inline (ch : Channel) (val : UInt64) (ta : Digest)
    (rest : List Payload) (aid : ArenaId) (hq : ch.queue = .inlineWord val ta :: rest) :
    MonitorState.queuedFrozenCount ch aid =
      MonitorState.queuedFrozenCount { ch with queue := rest } aid := by
  simp [MonitorState.queuedFrozenCount, hq]

private theorem queuedFrozenCount_cons_owned (ch : Channel) (sid : SlabId) (off : Nat)
    (ta : Digest) (rest : List Payload) (aid : ArenaId)
    (hq : ch.queue = .owned sid off ta :: rest) :
    MonitorState.queuedFrozenCount ch aid =
      MonitorState.queuedFrozenCount { ch with queue := rest } aid := by
  simp [MonitorState.queuedFrozenCount, hq]

private theorem queuedFrozenCount_cons_frozen (ch : Channel) (a : ArenaId) (off : Nat)
    (ta : Digest) (rest : List Payload) (aid : ArenaId)
    (hq : ch.queue = .frozen a off ta :: rest) :
    MonitorState.queuedFrozenCount ch aid =
      MonitorState.queuedFrozenCount { ch with queue := rest } aid +
        (if a == aid then 1 else 0) := by
  simp only [MonitorState.queuedFrozenCount, hq, List.filter_cons]
  by_cases ha : a = aid
  · subst ha; simp [Nat.add_comm]
  · simp [beq_false_of_ne ha]

private theorem queuedOwnedCount_append (ch : Channel) (p : Payload) (sid : SlabId) :
    MonitorState.queuedOwnedCount { ch with queue := ch.queue ++ [p] } sid =
      MonitorState.queuedOwnedCount ch sid +
        (match p with | .owned s _ _ => if s == sid then 1 else 0 | _ => 0) := by
  unfold MonitorState.queuedOwnedCount
  simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  cases p <;> simp
  · split <;> simp

private theorem queuedOwnedCount_pos_iff (ch : Channel) (sid : SlabId) :
    0 < MonitorState.queuedOwnedCount ch sid ↔
      ∃ off ta, Payload.owned sid off ta ∈ ch.queue := by
  unfold MonitorState.queuedOwnedCount
  rw [List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hm, hfilt⟩ := List.mem_filter.mp hp
    cases p with
    | owned s off ta =>
      simp only [beq_iff_eq] at hfilt
      subst hfilt
      exact ⟨off, ta, hm⟩
    | frozen _ _ _ | inlineWord _ _ => cases hfilt
  · rintro ⟨off, ta, hm⟩
    exact ⟨.owned sid off ta, List.mem_filter.mpr ⟨hm, by simp⟩⟩

/-! ## 2. Geometry & Conservation Lemmas for `MemPool` -/

/-- Any in-place map over `slabs` that preserves `(id, base, byteSize)` preserves
`SlabsGeometryOk` (unique IDs, non-wrapping ranges, and pairwise disjointness). -/
theorem slabs_map_preserves_geometry {slabs : List Slab} {f : Slab → Slab}
    (hg : MemPool.SlabsGeometryOk slabs)
    (hid : ∀ s ∈ slabs, (f s).id = s.id)
    (hbase : ∀ s ∈ slabs, (f s).base = s.base)
    (hsize : ∀ s ∈ slabs, (f s).byteSize = s.byteSize) :
    MemPool.SlabsGeometryOk (slabs.map f) where
  idsNodup := nodup_map_map hg.idsNodup hid
  rangesOk := by
    intro s' hs'
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
    have hr := hg.rangesOk s hs
    unfold Slab.RangeOk at hr ⊢
    rw [hbase s hs, hsize s hs]
    exact hr
  disjoint := by
    intro i j hi hj hne
    rw [List.length_map] at hi hj
    have hsi : slabs[i] ∈ slabs := List.getElem_mem hi
    have hsj : slabs[j] ∈ slabs := List.getElem_mem hj
    have hd := hg.disjoint i j hi hj hne
    simp only [List.getElem_map]
    unfold Slab.Disjoint at hd ⊢
    rw [hbase _ hsi, hsize _ hsi, hbase _ hsj, hsize _ hsj]
    exact hd

private theorem updateSlab_preserves_geometry {slabs : List Slab} (sid : SlabId) (f : Slab → Slab)
    (hg : MemPool.SlabsGeometryOk slabs)
    (hid : ∀ s ∈ slabs, (f s).id = s.id)
    (hbase : ∀ s ∈ slabs, (f s).base = s.base)
    (hsize : ∀ s ∈ slabs, (f s).byteSize = s.byteSize) :
    MemPool.SlabsGeometryOk (MemPool.updateSlab slabs sid f) :=
  slabs_map_preserves_geometry hg
    (fun s hs => by
      split
      · exact hid s hs
      · rfl)
    (fun s hs => by
      split
      · exact hbase s hs
      · rfl)
    (fun s hs => by
      split
      · exact hsize s hs
      · rfl)

private theorem findSlab_unique {pool : MemPool} (hwf : pool.WellFormed)
    {s₁ s₂ : Slab} (h₁ : s₁ ∈ pool.slabs) (h₂ : s₂ ∈ pool.slabs) (heq : s₁.id = s₂.id) :
    s₁ = s₂ :=
  unique_of_nodup_map hwf.geom.idsNodup h₁ h₂ heq

private theorem findArena_unique {pool : MemPool} (hwf : pool.WellFormed)
    {a₁ a₂ : FrozenArena} (h₁ : a₁ ∈ pool.arenas) (h₂ : a₂ ∈ pool.arenas) (heq : a₁.id = a₂.id) :
    a₁ = a₂ :=
  unique_of_nodup_map hwf.arenaIdsNodup h₁ h₂ heq

private theorem findChan_unique {tbl : ChannelTable} (hwf : tbl.WellTyped)
    {c₁ c₂ : Channel} (h₁ : c₁ ∈ tbl.channels) (h₂ : c₂ ∈ tbl.channels) (heq : c₁.id = c₂.id) :
    c₁ = c₂ :=
  unique_of_nodup_map hwf.idsNodup h₁ h₂ heq

/-! ## 3. `MemPool` Operation Preservation Theorems -/

theorem allocPrivateSlab_wellFormed {pool pool' : MemPool} {sip : SipId} {cls : Nat} {sid : SlabId}
    (hwf : pool.WellFormed) (h : pool.allocPrivateSlab sip cls = some (sid, pool')) :
    pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length ∧
    pool'.arenas = pool.arenas ∧
    (∃ s ∈ pool.slabs, s.id = sid ∧ s.owner = .free) ∧
    (∃ s ∈ pool'.slabs, s.id = sid ∧ s.owner = .sipPrivate sip cls) ∧
    (∀ s ∈ pool.slabs, s.id ≠ sid → s ∈ pool'.slabs) := by
  unfold MemPool.allocPrivateSlab at h
  split at h; · cases h
  split at h; · cases h
  rename_i hcls _
  have hclsT : isValidSizeClass cls = true := by
    cases hv : isValidSizeClass cls with
    | true => rfl
    | false => simp [hv] at hcls
  cases hf : pool.slabs.find? (fun s => s.owner == .free) with
  | none => rw [hf] at h; cases h
  | some fs =>
    rw [hf] at h
    dsimp only at h
    cases h
    obtain ⟨hfsMem, hfsFree⟩ := mem_of_find?_eq_some hf
    simp only [beq_iff_eq] at hfsFree
    have hgeom := updateSlab_preserves_geometry fs.id
      (fun s => { s with owner := .sipPrivate sip cls, usedCells := 0 })
      hwf.geom (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    refine ⟨?_, List.length_map _, rfl, ⟨fs, hfsMem, rfl, hfsFree⟩, ?_, ?_⟩
    · exact
      { geom := hgeom
        validPrivateCls := by
          intro s' hs' o c ho
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
          by_cases heq : s.id = fs.id
          · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho
            cases ho; exact hclsT
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
            exact hwf.validPrivateCls s hs o c ho
        validNetDmaCls := by
          intro s' hs' o c r ho
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
          by_cases heq : s.id = fs.id
          · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
            exact hwf.validNetDmaCls s hs o c r ho
        validGpuDmaClass := by
          intro s' hs' o c j ho
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
          by_cases heq : s.id = fs.id
          · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
            exact hwf.validGpuDmaClass s hs o c j ho
        arenaIdsNodup := hwf.arenaIdsNodup
        arenaIdsLt := hwf.arenaIdsLt
        arenasLive := hwf.arenasLive
        slabToArena := by
          intro s' hs' aid ho
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
          by_cases heq : s.id = fs.id
          · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho ⊢
            exact hwf.slabToArena s hs aid ho
        arenaToSlab := by
          intro a ha sid' hsid'
          obtain ⟨s, hs, hsidEq, ho⟩ := hwf.arenaToSlab a ha sid' hsid'
          have hne : s.id ≠ fs.id := by
            intro heq
            have hseq := findSlab_unique hwf hs hfsMem heq
            rw [hseq, hfsFree] at ho; cases ho
          refine ⟨s, List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩, hsidEq, ho⟩ }
    · exact ⟨{ fs with owner := .sipPrivate sip cls, usedCells := 0 },
        List.mem_map.mpr ⟨fs, hfsMem, by simp⟩, rfl, rfl⟩
    · intro s hs hne
      exact List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩

theorem setSlabUsedCells_wellFormed {pool pool' : MemPool} {sip : SipId} {sid : SlabId} {used : Nat}
    (hwf : pool.WellFormed) (h : pool.setSlabUsedCells sip sid used = some pool') :
    pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length ∧
    pool'.arenas = pool.arenas ∧
    (∀ s ∈ pool.slabs, ∃ s' ∈ pool'.slabs, s'.id = s.id ∧ s'.owner = s.owner) := by
  unfold MemPool.setSlabUsedCells at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · cases h
      have hgeom := updateSlab_preserves_geometry sid
        (fun s => { s with usedCells := used })
        hwf.geom (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      refine ⟨?_, List.length_map _, rfl, ?_⟩
      · exact
        { geom := hgeom
          validPrivateCls := by
            intro s' hs' o c ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho
              exact hwf.validPrivateCls s hs o c ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validPrivateCls s hs o c ho
          validNetDmaCls := by
            intro s' hs' o c r ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho
              exact hwf.validNetDmaCls s hs o c r ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validNetDmaCls s hs o c r ho
          validGpuDmaClass := by
            intro s' hs' o c j ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho
              exact hwf.validGpuDmaClass s hs o c j ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validGpuDmaClass s hs o c j ho
          arenaIdsNodup := hwf.arenaIdsNodup
          arenaIdsLt := hwf.arenaIdsLt
          arenasLive := hwf.arenasLive
          slabToArena := by
            intro s' hs' aid ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho ⊢
              simpa [heq] using hwf.slabToArena s hs aid ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho ⊢
              exact hwf.slabToArena s hs aid ho
          arenaToSlab := by
            intro a ha sid' hsid'
            obtain ⟨s, hs, hsidEq, ho⟩ := hwf.arenaToSlab a ha sid' hsid'
            refine ⟨if s.id == sid then { s with usedCells := used } else s,
              List.mem_map.mpr ⟨s, hs, rfl⟩, ?_, ?_⟩
            · split <;> exact hsidEq
            · split <;> exact ho }
      · intro s hs
        refine ⟨if s.id == sid then { s with usedCells := used } else s,
          List.mem_map.mpr ⟨s, hs, rfl⟩, ?_, ?_⟩ <;> (split <;> rfl)
    · cases h

theorem releasePrivateSlab_wellFormed {pool pool' : MemPool} {sip : SipId} {sid : SlabId}
    (hwf : pool.WellFormed) (h : pool.releasePrivateSlab sip sid = some pool') :
    pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length ∧
    pool'.arenas = pool.arenas ∧
    (∃ s ∈ pool.slabs, s.id = sid ∧ s.writableBy sip = true) ∧
    (∃ s ∈ pool'.slabs, s.id = sid ∧ s.owner = .free) ∧
    (∀ s ∈ pool.slabs, s.id ≠ sid → s ∈ pool'.slabs) := by
  unfold MemPool.releasePrivateSlab at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · rename_i hcond
      cases h
      obtain ⟨hs0Mem, hs0Id⟩ := mem_of_find?_eq_some hf
      simp only [beq_iff_eq] at hs0Id
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hs0Wr := hcond.1
      have hgeom := updateSlab_preserves_geometry sid
        (fun s => { s with owner := .free, usedCells := 0 })
        hwf.geom (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      refine ⟨?_, List.length_map _, rfl, ⟨s0, hs0Mem, hs0Id, hs0Wr⟩, ?_, ?_⟩
      · exact
        { geom := hgeom
          validPrivateCls := by
            intro s' hs' o c ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validPrivateCls s hs o c ho
          validNetDmaCls := by
            intro s' hs' o c r ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validNetDmaCls s hs o c r ho
          validGpuDmaClass := by
            intro s' hs' o c j ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validGpuDmaClass s hs o c j ho
          arenaIdsNodup := hwf.arenaIdsNodup
          arenaIdsLt := hwf.arenaIdsLt
          arenasLive := hwf.arenasLive
          slabToArena := by
            intro s' hs' aid ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho ⊢
              exact hwf.slabToArena s hs aid ho
          arenaToSlab := by
            intro a ha sid' hsid'
            obtain ⟨s, hs, hsidEq, ho⟩ := hwf.arenaToSlab a ha sid' hsid'
            have hne : s.id ≠ sid := by
              intro heq
              have hseq := findSlab_unique hwf hs hs0Mem (heq.trans hs0Id.symm)
              rw [hseq] at ho
              have hnw := MemPool.Slab.frozen_not_writable ho sip
              rw [hs0Wr] at hnw; cases hnw
            refine ⟨s, List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩, hsidEq, ho⟩ }
      · exact ⟨{ s0 with owner := .free, usedCells := 0 },
          List.mem_map.mpr ⟨s0, hs0Mem, by simp [hs0Id]⟩, hs0Id, rfl⟩
      · intro s hs hne
        exact List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩
    · cases h

theorem freezeSlabToArena_wellFormed {pool pool' : MemPool} {sip : SipId} {sid : SlabId}
    {ta : Digest} {aid : ArenaId}
    (hwf : pool.WellFormed) (h : pool.freezeSlabToArena sip sid ta = some (aid, pool')) :
    pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length ∧
    aid = pool.nextArenaId ∧
    pool'.arenas = { id := aid, slabs := [sid], typeAddr := ta, refs := [.sip sip] } :: pool.arenas ∧
    (∃ s ∈ pool.slabs, s.id = sid ∧ s.writableBy sip = true) ∧
    (∃ s ∈ pool'.slabs, s.id = sid ∧ s.owner = .frozenArena aid) ∧
    (∀ s ∈ pool.slabs, s.id ≠ sid → s ∈ pool'.slabs) := by
  unfold MemPool.freezeSlabToArena at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · rename_i hs0Wr
      cases h
      obtain ⟨hs0Mem, hs0Id⟩ := mem_of_find?_eq_some hf
      simp only [beq_iff_eq] at hs0Id
      have hgeom := updateSlab_preserves_geometry sid
        (fun s => { s with owner := .frozenArena pool.nextArenaId })
        hwf.geom (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      refine ⟨?_, List.length_map _, rfl, rfl, ⟨s0, hs0Mem, hs0Id, hs0Wr⟩, ?_, ?_⟩
      · exact
        { geom := hgeom
          validPrivateCls := by
            intro s' hs' o c ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validPrivateCls s hs o c ho
          validNetDmaCls := by
            intro s' hs' o c r ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validNetDmaCls s hs o c r ho
          validGpuDmaClass := by
            intro s' hs' o c j ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validGpuDmaClass s hs o c j ho
          arenaIdsNodup := by
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, hwf.arenaIdsNodup⟩
            obtain ⟨a, ha, haeq⟩ := List.mem_map.mp hm
            have hlt := hwf.arenaIdsLt a ha
            rw [haeq] at hlt
            exact Nat.lt_irrefl _ hlt
          arenaIdsLt := by
            intro a ha
            rcases List.mem_cons.mp ha with rfl | hat
            · exact Nat.lt_succ_self _
            · exact Nat.lt_succ_of_lt (hwf.arenaIdsLt a hat)
          arenasLive := by
            intro a ha
            rcases List.mem_cons.mp ha with rfl | hat
            · simp
            · exact hwf.arenasLive a hat
          slabToArena := by
            intro s' hs' aid' ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho ⊢
              cases ho
              exact ⟨_, List.mem_cons_self, rfl, by simp⟩
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho ⊢
              obtain ⟨a, ha, haid, hmem⟩ := hwf.slabToArena s hs aid' ho
              exact ⟨a, List.mem_cons_of_mem _ ha, haid, hmem⟩
          arenaToSlab := by
            intro a ha sid' hsid'
            rcases List.mem_cons.mp ha with rfl | hat
            · simp only [List.mem_singleton] at hsid'
              subst hsid'
              exact ⟨{ s0 with owner := .frozenArena pool.nextArenaId },
                List.mem_map.mpr ⟨s0, hs0Mem, by simp [hs0Id]⟩, hs0Id, rfl⟩
            · obtain ⟨s, hs, hsidEq, ho⟩ := hwf.arenaToSlab a hat sid' hsid'
              have hne : s.id ≠ sid := by
                intro heq
                have hseq := findSlab_unique hwf hs hs0Mem (heq.trans hs0Id.symm)
                rw [hseq] at ho
                have hnw := MemPool.Slab.frozen_not_writable ho sip
                rw [hs0Wr] at hnw; cases hnw
              exact ⟨s, List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩, hsidEq, ho⟩ }
      · exact ⟨{ s0 with owner := .frozenArena pool.nextArenaId },
          List.mem_map.mpr ⟨s0, hs0Mem, by simp [hs0Id]⟩, hs0Id, rfl⟩
      · intro s hs hne
        exact List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩
    · cases h

theorem addArenaRef_wellFormed {pool pool' : MemPool} {aid : ArenaId} {ref : ArenaRef}
    (hwf : pool.WellFormed) (h : pool.addArenaRef aid ref = some pool') :
    pool'.WellFormed ∧ pool'.slabs = pool.slabs ∧
    pool'.arenas = pool.arenas.map (fun a => if a.id == aid then { a with refs := ref :: a.refs } else a) := by
  unfold MemPool.addArenaRef at h
  cases hf : pool.findArena? aid with
  | none => rw [hf] at h; cases h
  | some a0 =>
    rw [hf] at h; dsimp only at h
    cases h
    refine ⟨?_, rfl, rfl⟩
    exact
      { geom := hwf.geom
        validPrivateCls := hwf.validPrivateCls
        validNetDmaCls := hwf.validNetDmaCls
        validGpuDmaClass := hwf.validGpuDmaClass
        arenaIdsNodup := nodup_map_map hwf.arenaIdsNodup (fun a _ => by split <;> rfl)
        arenaIdsLt := by
          intro a' ha'
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
          split <;> exact hwf.arenaIdsLt a ha
        arenasLive := by
          intro a' ha'
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
          split
          · simp
          · exact hwf.arenasLive a ha
        slabToArena := by
          intro s hs aid' ho
          obtain ⟨a, ha, haid, hsl⟩ := hwf.slabToArena s hs aid' ho
          refine ⟨if a.id == aid then { a with refs := ref :: a.refs } else a,
            List.mem_map.mpr ⟨a, ha, rfl⟩, ?_, ?_⟩
          · split <;> exact haid
          · split <;> exact hsl
        arenaToSlab := by
          intro a' ha' sid' hsid'
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
          by_cases heq : a.id = aid
          · simp only [heq, beq_self_eq_true, ↓reduceIte] at hsid' ⊢
            simpa [heq] using hwf.arenaToSlab a ha sid' hsid'
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hsid' ⊢
            exact hwf.arenaToSlab a ha sid' hsid' }

theorem moveArenaRef_wellFormed {pool pool' : MemPool} {aid : ArenaId} {oldRef newRef : ArenaRef}
    (hwf : pool.WellFormed) (h : pool.moveArenaRef aid oldRef newRef = some pool') :
    pool'.WellFormed ∧ pool'.slabs = pool.slabs ∧
    pool'.arenas = pool.arenas.map (fun a =>
      if a.id == aid then { a with refs := newRef :: eraseFirst oldRef a.refs } else a) := by
  unfold MemPool.moveArenaRef at h
  cases hf : pool.findArena? aid with
  | none => rw [hf] at h; cases h
  | some a0 =>
    rw [hf] at h; dsimp only at h
    split at h; · cases h
    cases h
    refine ⟨?_, rfl, rfl⟩
    exact
      { geom := hwf.geom
        validPrivateCls := hwf.validPrivateCls
        validNetDmaCls := hwf.validNetDmaCls
        validGpuDmaClass := hwf.validGpuDmaClass
        arenaIdsNodup := nodup_map_map hwf.arenaIdsNodup (fun a _ => by split <;> rfl)
        arenaIdsLt := by
          intro a' ha'
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
          split <;> exact hwf.arenaIdsLt a ha
        arenasLive := by
          intro a' ha'
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
          split
          · simp
          · exact hwf.arenasLive a ha
        slabToArena := by
          intro s hs aid' ho
          obtain ⟨a, ha, haid, hsl⟩ := hwf.slabToArena s hs aid' ho
          refine ⟨if a.id == aid then { a with refs := newRef :: eraseFirst oldRef a.refs } else a,
            List.mem_map.mpr ⟨a, ha, rfl⟩, ?_, ?_⟩
          · split <;> exact haid
          · split <;> exact hsl
        arenaToSlab := by
          intro a' ha' sid' hsid'
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
          by_cases heq : a.id = aid
          · simp only [heq, beq_self_eq_true, ↓reduceIte] at hsid' ⊢
            simpa [heq] using hwf.arenaToSlab a ha sid' hsid'
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hsid' ⊢
            exact hwf.arenaToSlab a ha sid' hsid' }

theorem releaseArenaRef_wellFormed {pool pool' : MemPool} {aid : ArenaId} {ref : ArenaRef}
    (hwf : pool.WellFormed) (h : pool.releaseArenaRef aid ref = some pool') :
    pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length ∧
    (∃ a0 ∈ pool.arenas, a0.id = aid ∧ ref ∈ a0.refs ∧
      ((eraseFirst ref a0.refs = [] ∧
        pool'.arenas = pool.arenas.filter (fun a => a.id != aid) ∧
        pool'.slabs = MemPool.freeArenaSlabs pool.slabs aid) ∨
       (eraseFirst ref a0.refs ≠ [] ∧
        pool'.slabs = pool.slabs ∧
        pool'.arenas = pool.arenas.map (fun a =>
          if a.id == aid then { a with refs := eraseFirst ref a.refs } else a)))) := by
  unfold MemPool.releaseArenaRef at h
  cases hf : pool.findArena? aid with
  | none => rw [hf] at h; cases h
  | some a0 =>
    rw [hf] at h; dsimp only at h
    split at h; · cases h
    rename_i hcont
    obtain ⟨ha0Mem, ha0Id⟩ := mem_of_find?_eq_some hf
    simp only [beq_iff_eq] at ha0Id
    have hrefIn : ref ∈ a0.refs := by
      cases hc : a0.refs.contains ref with
      | true => exact List.contains_iff_mem.mp hc
      | false => rw [hc] at hcont; exact False.elim (hcont rfl)
    split at h
    · rename_i hemp
      cases h
      have hnil : eraseFirst ref a0.refs = [] := by
        cases he : eraseFirst ref a0.refs with
        | nil => rfl
        | cons _ _ => simp [he] at hemp
      have hgeom : MemPool.SlabsGeometryOk (MemPool.freeArenaSlabs pool.slabs aid) :=
        slabs_map_preserves_geometry hwf.geom
          (fun _ _ => by split <;> rfl)
          (fun _ _ => by split <;> rfl)
          (fun _ _ => by split <;> rfl)
      refine ⟨?_, List.length_map _, a0, ha0Mem, ha0Id, hrefIn, Or.inl ⟨hnil, rfl, rfl⟩⟩
      exact
        { geom := hgeom
          validPrivateCls := by
            intro s' hs' o c ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases hfa : s.owner = .frozenArena aid
            · simp only [hfa, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne hfa, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validPrivateCls s hs o c ho
          validNetDmaCls := by
            intro s' hs' o c r ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases hfa : s.owner = .frozenArena aid
            · simp only [hfa, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne hfa, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validNetDmaCls s hs o c r ho
          validGpuDmaClass := by
            intro s' hs' o c j ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases hfa : s.owner = .frozenArena aid
            · simp only [hfa, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne hfa, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validGpuDmaClass s hs o c j ho
          arenaIdsNodup := nodup_map_filter hwf.arenaIdsNodup
          arenaIdsLt := fun a ha => hwf.arenaIdsLt a (List.mem_filter.mp ha).1
          arenasLive := fun a ha => hwf.arenasLive a (List.mem_filter.mp ha).1
          slabToArena := by
            intro s' hs' aid' ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases hfa : s.owner = .frozenArena aid
            · simp only [hfa, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne hfa, Bool.false_eq_true, ↓reduceIte] at ho ⊢
              obtain ⟨a, ha, haid, hsl⟩ := hwf.slabToArena s hs aid' ho
              have hne : a.id ≠ aid := by
                intro hEq; rw [haid] at hEq; exact hfa (by rw [ho, hEq])
              refine ⟨a, List.mem_filter.mpr ⟨ha, by simp [bne, beq_false_of_ne hne]⟩, haid, hsl⟩
          arenaToSlab := by
            intro a ha sid' hsid'
            obtain ⟨haMem, haNe⟩ := List.mem_filter.mp ha
            obtain ⟨s, hs, hsidEq, ho⟩ := hwf.arenaToSlab a haMem sid' hsid'
            have hne : a.id ≠ aid := by
              intro hEq; simp [hEq] at haNe
            have hownNe : s.owner ≠ .frozenArena aid := by
              rw [ho]; intro hEq; cases hEq; exact hne rfl
            exact ⟨s, List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hownNe]⟩, hsidEq, ho⟩ }
    · rename_i hneEmpty
      cases h
      have hneNil : eraseFirst ref a0.refs ≠ [] := by
        cases he : eraseFirst ref a0.refs with
        | nil => simp [he] at hneEmpty
        | cons _ _ => simp
      refine ⟨?_, rfl, a0, ha0Mem, ha0Id, hrefIn, Or.inr ⟨hneNil, rfl, rfl⟩⟩
      exact
        { geom := hwf.geom
          validPrivateCls := hwf.validPrivateCls
          validNetDmaCls := hwf.validNetDmaCls
          validGpuDmaClass := hwf.validGpuDmaClass
          arenaIdsNodup := nodup_map_map hwf.arenaIdsNodup (fun a _ => by split <;> rfl)
          arenaIdsLt := by
            intro a' ha'
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
            split <;> exact hwf.arenaIdsLt a ha
          arenasLive := by
            intro a' ha'
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
            by_cases heq : a.id = aid
            · simp only [heq, beq_self_eq_true, ↓reduceIte]
              have haeq := findArena_unique hwf ha ha0Mem (heq.trans ha0Id.symm)
              rw [haeq]; exact hneNil
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
              exact hwf.arenasLive a ha
          slabToArena := by
            intro s hs aid' ho
            obtain ⟨a, ha, haid, hsl⟩ := hwf.slabToArena s hs aid' ho
            refine ⟨if a.id == aid then { a with refs := eraseFirst ref a.refs } else a,
              List.mem_map.mpr ⟨a, ha, rfl⟩, ?_, ?_⟩
            · split <;> exact haid
            · split <;> exact hsl
          arenaToSlab := by
            intro a' ha' sid' hsid'
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
            by_cases heq : a.id = aid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at hsid' ⊢
              simpa [heq] using hwf.arenaToSlab a ha sid' hsid'
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hsid' ⊢
              exact hwf.arenaToSlab a ha sid' hsid' }

theorem detachForChannel_wellFormed {pool pool' : MemPool} {fromSip : SipId} {sid : SlabId}
    {cid : ChanId}
    (hwf : pool.WellFormed) (h : pool.detachForChannel fromSip sid cid = some pool') :
    pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length ∧
    pool'.arenas = pool.arenas ∧
    (∃ s ∈ pool.slabs, s.id = sid ∧ s.writableBy fromSip = true) ∧
    (∃ s ∈ pool'.slabs, s.id = sid ∧ s.owner = .inTransit cid) ∧
    (∀ s ∈ pool.slabs, s.id ≠ sid → s ∈ pool'.slabs) := by
  unfold MemPool.detachForChannel at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · rename_i hs0Wr
      cases h
      obtain ⟨hs0Mem, hs0Id⟩ := mem_of_find?_eq_some hf
      simp only [beq_iff_eq] at hs0Id
      have hgeom := updateSlab_preserves_geometry sid
        (fun s => { s with owner := .inTransit cid })
        hwf.geom (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      refine ⟨?_, List.length_map _, rfl, ⟨s0, hs0Mem, hs0Id, hs0Wr⟩, ?_, ?_⟩
      · exact
        { geom := hgeom
          validPrivateCls := by
            intro s' hs' o c ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validPrivateCls s hs o c ho
          validNetDmaCls := by
            intro s' hs' o c r ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validNetDmaCls s hs o c r ho
          validGpuDmaClass := by
            intro s' hs' o c j ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validGpuDmaClass s hs o c j ho
          arenaIdsNodup := hwf.arenaIdsNodup
          arenaIdsLt := hwf.arenaIdsLt
          arenasLive := hwf.arenasLive
          slabToArena := by
            intro s' hs' aid ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho ⊢
              exact hwf.slabToArena s hs aid ho
          arenaToSlab := by
            intro a ha sid' hsid'
            obtain ⟨s, hs, hsidEq, ho⟩ := hwf.arenaToSlab a ha sid' hsid'
            have hne : s.id ≠ sid := by
              intro heq
              have hseq := findSlab_unique hwf hs hs0Mem (heq.trans hs0Id.symm)
              rw [hseq] at ho
              have hnw := MemPool.Slab.frozen_not_writable ho fromSip
              rw [hs0Wr] at hnw; cases hnw
            exact ⟨s, List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩, hsidEq, ho⟩ }
      · exact ⟨{ s0 with owner := .inTransit cid },
          List.mem_map.mpr ⟨s0, hs0Mem, by simp [hs0Id]⟩, hs0Id, rfl⟩
      · intro s hs hne
        exact List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩
    · cases h

theorem attachFromChannel_wellFormed {pool pool' : MemPool} {toSip : SipId} {sid : SlabId}
    {cid : ChanId} {cls : Nat}
    (hwf : pool.WellFormed) (h : pool.attachFromChannel toSip sid cid cls = some pool') :
    pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length ∧
    pool'.arenas = pool.arenas ∧
    (∃ s ∈ pool'.slabs, s.id = sid ∧ s.owner = .sipPrivate toSip cls) ∧
    (∀ s ∈ pool.slabs, s.id ≠ sid → s ∈ pool'.slabs) := by
  unfold MemPool.attachFromChannel at h
  split at h; · cases h
  split at h; · cases h
  rename_i hcls _
  have hclsT : isValidSizeClass cls = true := by
    cases hv : isValidSizeClass cls with
    | true => rfl
    | false => simp [hv] at hcls
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · rename_i hs0Tr
      cases h
      obtain ⟨hs0Mem, hs0Id⟩ := mem_of_find?_eq_some hf
      simp only [beq_iff_eq] at hs0Id hs0Tr
      have hgeom := updateSlab_preserves_geometry sid
        (fun s => { s with owner := .sipPrivate toSip cls })
        hwf.geom (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      refine ⟨?_, List.length_map _, rfl, ?_, ?_⟩
      · exact
        { geom := hgeom
          validPrivateCls := by
            intro s' hs' o c ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho; exact hclsT
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validPrivateCls s hs o c ho
          validNetDmaCls := by
            intro s' hs' o c r ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validNetDmaCls s hs o c r ho
          validGpuDmaClass := by
            intro s' hs' o c j ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validGpuDmaClass s hs o c j ho
          arenaIdsNodup := hwf.arenaIdsNodup
          arenaIdsLt := hwf.arenaIdsLt
          arenasLive := hwf.arenasLive
          slabToArena := by
            intro s' hs' aid ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho ⊢
              exact hwf.slabToArena s hs aid ho
          arenaToSlab := by
            intro a ha sid' hsid'
            obtain ⟨s, hs, hsidEq, ho⟩ := hwf.arenaToSlab a ha sid' hsid'
            have hne : s.id ≠ sid := by
              intro heq
              have hseq := findSlab_unique hwf hs hs0Mem (heq.trans hs0Id.symm)
              rw [hseq, hs0Tr] at ho; cases ho
            exact ⟨s, List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩, hsidEq, ho⟩ }
      · exact ⟨{ s0 with owner := .sipPrivate toSip cls },
          List.mem_map.mpr ⟨s0, hs0Mem, by simp [hs0Id]⟩, hs0Id, rfl⟩
      · intro s hs hne
        exact List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩
    · cases h

theorem transferPrivateSlab_wellFormed {pool pool' : MemPool} {fromSip toSip : SipId}
    {sid : SlabId} {cls : Nat}
    (hwf : pool.WellFormed) (h : pool.transferPrivateSlab fromSip toSip sid cls = some pool') :
    pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length ∧
    pool'.arenas = pool.arenas ∧
    (∃ s ∈ pool.slabs, s.id = sid ∧ s.writableBy fromSip = true) ∧
    (∃ s ∈ pool'.slabs, s.id = sid ∧ s.owner = .sipPrivate toSip cls) ∧
    (∀ s ∈ pool.slabs, s.id ≠ sid → s ∈ pool'.slabs) := by
  unfold MemPool.transferPrivateSlab at h
  split at h; · cases h
  split at h; · cases h
  rename_i hcls _
  have hclsT : isValidSizeClass cls = true := by
    cases hv : isValidSizeClass cls with
    | true => rfl
    | false => simp [hv] at hcls
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · rename_i hs0Wr
      cases h
      obtain ⟨hs0Mem, hs0Id⟩ := mem_of_find?_eq_some hf
      simp only [beq_iff_eq] at hs0Id
      have hgeom := updateSlab_preserves_geometry sid
        (fun s => { s with owner := .sipPrivate toSip cls })
        hwf.geom (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      refine ⟨?_, List.length_map _, rfl, ⟨s0, hs0Mem, hs0Id, hs0Wr⟩, ?_, ?_⟩
      · exact
        { geom := hgeom
          validPrivateCls := by
            intro s' hs' o c ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho; exact hclsT
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validPrivateCls s hs o c ho
          validNetDmaCls := by
            intro s' hs' o c r ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validNetDmaCls s hs o c r ho
          validGpuDmaClass := by
            intro s' hs' o c j ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
              exact hwf.validGpuDmaClass s hs o c j ho
          arenaIdsNodup := hwf.arenaIdsNodup
          arenaIdsLt := hwf.arenaIdsLt
          arenasLive := hwf.arenasLive
          slabToArena := by
            intro s' hs' aid ho
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
            by_cases heq : s.id = sid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho ⊢
              exact hwf.slabToArena s hs aid ho
          arenaToSlab := by
            intro a ha sid' hsid'
            obtain ⟨s, hs, hsidEq, ho⟩ := hwf.arenaToSlab a ha sid' hsid'
            have hne : s.id ≠ sid := by
              intro heq
              have hseq := findSlab_unique hwf hs hs0Mem (heq.trans hs0Id.symm)
              rw [hseq] at ho
              have hnw := MemPool.Slab.frozen_not_writable ho fromSip
              rw [hs0Wr] at hnw; cases hnw
            exact ⟨s, List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩, hsidEq, ho⟩ }
      · exact ⟨{ s0 with owner := .sipPrivate toSip cls },
          List.mem_map.mpr ⟨s0, hs0Mem, by simp [hs0Id]⟩, hs0Id, rfl⟩
      · intro s hs hne
        exact List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩
    · cases h

/-- Shared proof helper for `reclaimChannel` and `reclaimSip`. -/
private theorem reclaimFilter_wellFormed {pool : MemPool}
    (hwf : pool.WellFormed)
    (clearPred : Slab → Bool)
    (hclearNotFrozen : ∀ s ∈ pool.slabs, clearPred s = true → ∀ aid, s.owner ≠ .frozenArena aid)
    (dropRef : ArenaRef) :
    let slabs1 := pool.slabs.map fun s =>
      if clearPred s then { s with owner := .free, usedCells := 0 } else s
    let updatedArenas := pool.arenas.map fun a =>
      { a with refs := a.refs.filter fun r => r != dropRef }
    let deadIds := (updatedArenas.filter fun a => a.refs.isEmpty).map (·.id)
    let liveArenas := updatedArenas.filter fun a => !a.refs.isEmpty
    let finalSlabs := slabs1.map fun s =>
      match s.owner with
      | .frozenArena aid =>
        if deadIds.contains aid then { s with owner := .free, usedCells := 0 } else s
      | _ => s
    let pool' : MemPool := { pool with slabs := finalSlabs, arenas := liveArenas }
    pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length := by
  intro slabs1 updatedArenas deadIds liveArenas finalSlabs pool'
  have hgeom1 : MemPool.SlabsGeometryOk slabs1 :=
    slabs_map_preserves_geometry hwf.geom
      (fun _ _ => by split <;> rfl)
      (fun _ _ => by split <;> rfl)
      (fun _ _ => by split <;> rfl)
  have hgeom2 : MemPool.SlabsGeometryOk finalSlabs :=
    slabs_map_preserves_geometry hgeom1
      (fun s _ => by cases s.owner <;> dsimp <;> first | rfl | (split <;> rfl))
      (fun s _ => by cases s.owner <;> dsimp <;> first | rfl | (split <;> rfl))
      (fun s _ => by cases s.owner <;> dsimp <;> first | rfl | (split <;> rfl))
  have hdeadMem : ∀ aid, deadIds.contains aid = true ↔
      ∃ a ∈ pool.arenas, a.id = aid ∧ (a.refs.filter fun r => r != dropRef).isEmpty = true := by
    intro aid
    simp only [deadIds, List.contains_iff_mem, List.mem_map, List.mem_filter, updatedArenas]
    constructor
    · rintro ⟨a', ⟨⟨a, ha, rfl⟩, hemp⟩, haid⟩
      exact ⟨a, ha, haid, hemp⟩
    · rintro ⟨a, ha, haid, hemp⟩
      exact ⟨{ a with refs := a.refs.filter fun r => r != dropRef },
        ⟨⟨a, ha, rfl⟩, hemp⟩, haid⟩
  refine ⟨?_, by simp [pool', finalSlabs, slabs1]⟩
  exact
    { geom := hgeom2
      validPrivateCls := by
        intro s₂ hs₂ o c ho
        obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hs₂
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs₁
        by_cases hcl : clearPred s = true
        · simp [hcl] at ho
        · have hcf : clearPred s = false := by cases h : clearPred s <;> simp_all
          simp only [hcf, Bool.false_eq_true, ↓reduceIte] at ho
          cases hso : s.owner with
          | sipPrivate o' c' =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
            exact hwf.validPrivateCls s hs o c hso
          | frozenArena aid =>
            rw [hso] at ho; dsimp only at ho
            split at ho
            · cases ho
            · rw [hso] at ho; cases ho
          | free =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          | inTransit _ =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          | netDma _ _ _ =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          | gpuDma _ _ _ =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
      validNetDmaCls := by
        intro s₂ hs₂ o c r ho
        obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hs₂
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs₁
        by_cases hcl : clearPred s = true
        · simp [hcl] at ho
        · have hcf : clearPred s = false := by cases h : clearPred s <;> simp_all
          simp only [hcf, Bool.false_eq_true, ↓reduceIte] at ho
          cases hso : s.owner with
          | netDma o' c' r' =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
            exact hwf.validNetDmaCls s hs o c r hso
          | frozenArena aid =>
            rw [hso] at ho; dsimp only at ho
            split at ho
            · cases ho
            · rw [hso] at ho; cases ho
          | free =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          | sipPrivate _ _ =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          | inTransit _ =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          | gpuDma _ _ _ =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
      validGpuDmaClass := by
        intro s₂ hs₂ o c j ho
        obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hs₂
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs₁
        by_cases hcl : clearPred s = true
        · simp [hcl] at ho
        · have hcf : clearPred s = false := by cases h : clearPred s <;> simp_all
          simp only [hcf, Bool.false_eq_true, ↓reduceIte] at ho
          cases hso : s.owner with
          | gpuDma o' c' j' =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
            exact hwf.validGpuDmaClass s hs o c j hso
          | frozenArena aid =>
            rw [hso] at ho; dsimp only at ho
            split at ho
            · cases ho
            · rw [hso] at ho; cases ho
          | free =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          | sipPrivate _ _ =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          | inTransit _ =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          | netDma _ _ _ =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
      arenaIdsNodup := by
        have hu : (updatedArenas.map (·.id)).Nodup :=
          nodup_map_map hwf.arenaIdsNodup (fun _ _ => rfl)
        exact nodup_map_filter hu
      arenaIdsLt := by
        intro a ha
        obtain ⟨haU, _⟩ := List.mem_filter.mp ha
        obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp haU
        exact hwf.arenaIdsLt a₀ ha₀
      arenasLive := by
        intro a ha
        have hne := (List.mem_filter.mp ha).2
        simp only [Bool.not_eq_true'] at hne
        exact (isEmpty_eq_false_iff_ne_nil a.refs).mp hne
      slabToArena := by
        intro s₂ hs₂ aid ho
        obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hs₂
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs₁
        by_cases hcl : clearPred s = true
        · simp [hcl] at ho
        · have hcf : clearPred s = false := by cases h : clearPred s <;> simp_all
          simp only [hcf, Bool.false_eq_true, ↓reduceIte] at ho ⊢
          cases hso : s.owner with
          | frozenArena aid' =>
            rw [hso] at ho; dsimp only at ho
            by_cases hd : deadIds.contains aid' = true
            · rw [hd] at ho; cases ho
            · have hdf : deadIds.contains aid' = false := by
                cases h : deadIds.contains aid' <;> simp_all
              simp only [hdf, Bool.false_eq_true, ↓reduceIte] at ho
              rw [hso] at ho; cases ho
              obtain ⟨a₀, ha₀, ha₀id, hsl⟩ := hwf.slabToArena s hs aid hso
              have hnotEmpty : (a₀.refs.filter fun r => r != dropRef).isEmpty = false := by
                cases he : (a₀.refs.filter fun r => r != dropRef).isEmpty with
                | false => rfl
                | true =>
                  have hc := (hdeadMem aid).mpr ⟨a₀, ha₀, ha₀id, he⟩
                  rw [hc] at hdf; cases hdf
              refine ⟨{ a₀ with refs := a₀.refs.filter fun r => r != dropRef }, ?_, ha₀id, ?_⟩
              · exact List.mem_filter.mpr
                  ⟨List.mem_map.mpr ⟨a₀, ha₀, rfl⟩, by simp [hnotEmpty]⟩
              · dsimp only; rw [hdf]; exact hsl
          | free =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          | sipPrivate _ _ =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          | inTransit _ =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          | netDma _ _ _ =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          | gpuDma _ _ _ =>
            rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
      arenaToSlab := by
        intro a ha sid hsid
        obtain ⟨haU, haNotEmpty⟩ := List.mem_filter.mp ha
        obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp haU
        simp only [Bool.not_eq_true'] at haNotEmpty
        obtain ⟨s, hs, hsidEq, ho⟩ := hwf.arenaToSlab a₀ ha₀ sid hsid
        have hcf : clearPred s = false := by
          cases hc : clearPred s with
          | false => rfl
          | true => exact False.elim (hclearNotFrozen s hs hc a₀.id ho)
        have hnotDead : deadIds.contains a₀.id = false := by
          cases hd : deadIds.contains a₀.id with
          | false => rfl
          | true =>
            obtain ⟨a₁, ha₁, ha₁id, ha₁emp⟩ := (hdeadMem a₀.id).mp hd
            have haeq := findArena_unique hwf ha₁ ha₀ ha₁id
            subst haeq
            rw [ha₁emp] at haNotEmpty; cases haNotEmpty
        refine ⟨s, List.mem_map.mpr ⟨s, List.mem_map.mpr ⟨s, hs, by simp [hcf]⟩,
          by rw [ho]; dsimp only; rw [hnotDead]; rfl⟩, hsidEq, ho⟩ }

theorem reclaimChannel_wellFormed {pool : MemPool} (hwf : pool.WellFormed) (cid : ChanId) :
    (pool.reclaimChannel cid).WellFormed ∧ (pool.reclaimChannel cid).slabs.length = pool.slabs.length :=
  reclaimFilter_wellFormed hwf (fun s => s.owner == .inTransit cid)
    (fun s _ hc aid ho => by rw [ho] at hc; cases hc) (.inChannel cid)

theorem reclaimSip_wellFormed {pool : MemPool} (hwf : pool.WellFormed) (sip : SipId) :
    (pool.reclaimSip sip).WellFormed ∧ (pool.reclaimSip sip).slabs.length = pool.slabs.length :=
  reclaimFilter_wellFormed hwf (fun s => s.writableBy sip)
    (fun s _ hc aid ho => by
      have hnw := MemPool.Slab.frozen_not_writable ho sip
      rw [hc] at hnw; cases hnw) (.sip sip)

theorem pinSlabForNet_wellFormed {pool pool' : MemPool} {sip : SipId} {sid : SlabId}
    {ring : NetRingId}
    (hwf : pool.WellFormed) (h : pool.pinSlabForNet sip sid ring = some pool') :
    pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length ∧
    pool'.arenas = pool.arenas ∧
    (∃ cls,
      (∃ s ∈ pool.slabs, s.id = sid ∧ s.owner = .sipPrivate sip cls) ∧
      (∃ s ∈ pool'.slabs, s.id = sid ∧ s.owner = .netDma sip cls ring)) ∧
    (∀ s ∈ pool.slabs, s.id ≠ sid → s ∈ pool'.slabs) := by
  unfold MemPool.pinSlabForNet at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    cases hown : s0.owner with
    | sipPrivate owner cls =>
      rw [hown] at h; dsimp only at h
      split at h
      · rename_i hEqSip
        cases h
        obtain ⟨hs0Mem, hs0Id⟩ := mem_of_find?_eq_some hf
        simp only [beq_iff_eq] at hs0Id hEqSip
        subst hEqSip
        have hclsT : isValidSizeClass cls = true :=
          hwf.validPrivateCls s0 hs0Mem owner cls hown
        have hgeom := updateSlab_preserves_geometry sid
          (fun s => { s with owner := .netDma owner cls ring })
          hwf.geom (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        refine ⟨?_, List.length_map _, rfl,
          ⟨cls, ⟨s0, hs0Mem, hs0Id, hown⟩,
            ⟨{ s0 with owner := .netDma owner cls ring },
              List.mem_map.mpr ⟨s0, hs0Mem, by simp [hs0Id]⟩, hs0Id, rfl⟩⟩, ?_⟩
        · exact
          { geom := hgeom
            validPrivateCls := by
              intro s' hs' o c ho
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
              by_cases heq : s.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
                exact hwf.validPrivateCls s hs o c ho
            validNetDmaCls := by
              intro s' hs' o c r ho
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
              by_cases heq : s.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho; exact hclsT
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
                exact hwf.validNetDmaCls s hs o c r ho
            validGpuDmaClass := by
              intro s' hs' o c j ho
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
              by_cases heq : s.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
                exact hwf.validGpuDmaClass s hs o c j ho
            arenaIdsNodup := hwf.arenaIdsNodup
            arenaIdsLt := hwf.arenaIdsLt
            arenasLive := hwf.arenasLive
            slabToArena := by
              intro s' hs' aid ho
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
              by_cases heq : s.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho ⊢
                exact hwf.slabToArena s hs aid ho
            arenaToSlab := by
              intro a ha sid' hsid'
              obtain ⟨s, hs, hsidEq, ho⟩ := hwf.arenaToSlab a ha sid' hsid'
              have hne : s.id ≠ sid := by
                intro heq
                have hseq := findSlab_unique hwf hs hs0Mem (heq.trans hs0Id.symm)
                rw [hseq, hown] at ho; cases ho
              exact ⟨s, List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩, hsidEq, ho⟩ }
        · intro s hs hne
          exact List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩
      · cases h
    | free | inTransit _ | frozenArena _ | netDma _ _ _ | gpuDma _ _ _ =>
      rw [hown] at h; cases h

theorem unpinSlabFromNet_wellFormed {pool pool' : MemPool} {sid : SlabId} {ring : NetRingId}
    {ownerLive : Bool} {owner : SipId}
    (hwf : pool.WellFormed) (h : pool.unpinSlabFromNet sid ring ownerLive = some (owner, pool')) :
    pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length ∧
    pool'.arenas = pool.arenas ∧
    (∃ cls,
      (∃ s ∈ pool.slabs, s.id = sid ∧ s.owner = .netDma owner cls ring) ∧
      (∃ s ∈ pool'.slabs, s.id = sid ∧
        s.owner = if ownerLive then .sipPrivate owner cls else .free)) ∧
    (∀ s ∈ pool.slabs, s.id ≠ sid → s ∈ pool'.slabs) := by
  unfold MemPool.unpinSlabFromNet at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    cases hown : s0.owner with
    | netDma owner0 cls ring' =>
      rw [hown] at h; dsimp only at h
      split at h
      · rename_i hEqRing
        cases h
        obtain ⟨hs0Mem, hs0Id⟩ := mem_of_find?_eq_some hf
        simp only [beq_iff_eq] at hs0Id hEqRing
        subst hEqRing
        have hclsT : isValidSizeClass cls = true :=
          hwf.validNetDmaCls s0 hs0Mem owner cls ring' hown
        have hgeom := updateSlab_preserves_geometry sid
          (fun s => if ownerLive then { s with owner := .sipPrivate owner cls }
                    else { s with owner := .free, usedCells := 0 })
          hwf.geom
          (fun _ _ => by cases ownerLive <;> rfl)
          (fun _ _ => by cases ownerLive <;> rfl)
          (fun _ _ => by cases ownerLive <;> rfl)
        refine ⟨?_, List.length_map _, rfl,
          ⟨cls, ⟨s0, hs0Mem, hs0Id, hown⟩,
            ⟨if ownerLive then { s0 with owner := .sipPrivate owner cls }
             else { s0 with owner := .free, usedCells := 0 },
              List.mem_map.mpr ⟨s0, hs0Mem, by simp [hs0Id]⟩,
              by cases ownerLive <;> exact hs0Id,
              by cases ownerLive <;> rfl⟩⟩, ?_⟩
        · exact
          { geom := hgeom
            validPrivateCls := by
              intro s' hs' o c ho
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
              by_cases heq : s.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho
                cases ownerLive
                · simp at ho
                · simp only [↓reduceIte] at ho; cases ho; exact hclsT
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
                exact hwf.validPrivateCls s hs o c ho
            validNetDmaCls := by
              intro s' hs' o c r ho
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
              by_cases heq : s.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho
                cases ownerLive <;> simp at ho
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
                exact hwf.validNetDmaCls s hs o c r ho
            validGpuDmaClass := by
              intro s' hs' o c j ho
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
              by_cases heq : s.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho
                cases ownerLive <;> simp at ho
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
                exact hwf.validGpuDmaClass s hs o c j ho
            arenaIdsNodup := hwf.arenaIdsNodup
            arenaIdsLt := hwf.arenaIdsLt
            arenasLive := hwf.arenasLive
            slabToArena := by
              intro s' hs' aid ho
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
              by_cases heq : s.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho
                cases ownerLive <;> simp at ho
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho ⊢
                exact hwf.slabToArena s hs aid ho
            arenaToSlab := by
              intro a ha sid' hsid'
              obtain ⟨s, hs, hsidEq, ho⟩ := hwf.arenaToSlab a ha sid' hsid'
              have hne : s.id ≠ sid := by
                intro heq
                have hseq := findSlab_unique hwf hs hs0Mem (heq.trans hs0Id.symm)
                rw [hseq, hown] at ho; cases ho
              exact ⟨s, List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩, hsidEq, ho⟩ }
        · intro s hs hne
          exact List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩
      · cases h
    | free | sipPrivate _ _ | inTransit _ | frozenArena _ | gpuDma _ _ _ =>
      rw [hown] at h; cases h

private theorem reclaimNetDma_no_netDma (pool : MemPool) (isLive : SipId → Bool) :
    ∀ s ∈ (pool.reclaimNetDma isLive).slabs, ∀ o c r, s.owner ≠ .netDma o c r := by
  intro s' hs' o c r ho
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hs'
  cases hso : s.owner with
  | netDma o' c' r' =>
    rw [hso] at ho; dsimp only at ho
    split at ho <;> cases ho
  | free | sipPrivate _ _ | inTransit _ | frozenArena _ | gpuDma _ _ _ =>
    rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho

theorem reclaimNetDma_wellFormed {pool : MemPool} (hwf : pool.WellFormed)
    (isLive : SipId → Bool) :
    let pool' := pool.reclaimNetDma isLive
    pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length ∧
    pool'.arenas = pool.arenas ∧
    (∀ s ∈ pool'.slabs, ∀ o c r, s.owner ≠ .netDma o c r) ∧
    (∀ s ∈ pool.slabs, (∀ o c r, s.owner ≠ .netDma o c r) → s ∈ pool'.slabs) := by
  have hgeom : MemPool.SlabsGeometryOk (pool.reclaimNetDma isLive).slabs :=
    slabs_map_preserves_geometry hwf.geom
      (fun s _ => by cases s.owner <;> dsimp <;> first | rfl | (split <;> rfl))
      (fun s _ => by cases s.owner <;> dsimp <;> first | rfl | (split <;> rfl))
      (fun s _ => by cases s.owner <;> dsimp <;> first | rfl | (split <;> rfl))
  have hnoDma := reclaimNetDma_no_netDma pool isLive
  refine ⟨?_, List.length_map _, rfl, hnoDma, ?_⟩
  · exact
    { geom := hgeom
      validPrivateCls := by
        intro s' hs' o c ho
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
        cases hso : s.owner with
        | netDma o' c' r' =>
          rw [hso] at ho; dsimp only at ho
          split at ho
          · cases ho; exact hwf.validNetDmaCls s hs o c r' hso
          · cases ho
        | sipPrivate o' c' =>
          rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          exact hwf.validPrivateCls s hs o c hso
        | free | inTransit _ | frozenArena _ | gpuDma _ _ _ =>
          rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
      validNetDmaCls := by
        intro s' hs' o c r ho
        exact False.elim (hnoDma s' hs' o c r ho)
      validGpuDmaClass := by
        intro s' hs' o c j ho
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
        cases hso : s.owner with
        | netDma o' c' r' =>
          rw [hso] at ho; dsimp only at ho
          split at ho <;> cases ho
        | gpuDma o' c' j' =>
          rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          exact hwf.validGpuDmaClass s hs o c j hso
        | free | sipPrivate _ _ | inTransit _ | frozenArena _ =>
          rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
      arenaIdsNodup := hwf.arenaIdsNodup
      arenaIdsLt := hwf.arenaIdsLt
      arenasLive := hwf.arenasLive
      slabToArena := by
        intro s' hs' aid ho
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
        cases hso : s.owner with
        | netDma o' c' r' =>
          rw [hso] at ho; dsimp only at ho
          split at ho <;> cases ho
        | frozenArena aid' =>
          simp only [hso] at ho ⊢; cases ho
          exact hwf.slabToArena s hs aid hso
        | free | sipPrivate _ _ | inTransit _ | gpuDma _ _ _ =>
          rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
      arenaToSlab := by
        intro a ha sid hsid
        obtain ⟨s, hs, hsidEq, ho⟩ := hwf.arenaToSlab a ha sid hsid
        refine ⟨s, List.mem_map.mpr ⟨s, hs, ?_⟩, hsidEq, ho⟩
        rw [ho] }
  · intro s hs hnotDma
    refine List.mem_map.mpr ⟨s, hs, ?_⟩
    cases hso : s.owner with
    | netDma o c r => exact False.elim (hnotDma o c r hso)
    | free | sipPrivate _ _ | inTransit _ | frozenArena _ | gpuDma _ _ _ => rfl

private theorem reclaimNetDma_preserves_not_writable {pool : MemPool} {sip : SipId}
    {isLive : SipId → Bool}
    (hnw : ∀ s ∈ pool.slabs, s.writableBy sip = false)
    (hdead : isLive sip = false) :
    ∀ s ∈ (pool.reclaimNetDma isLive).slabs, s.writableBy sip = false := by
  intro s' hs'
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
  cases hso : s.owner with
  | netDma o c r =>
    dsimp only
    by_cases hl : isLive o = true
    · simp only [hl, ↓reduceIte, Slab.writableBy]
      have hne : o ≠ sip := by
        intro hEq; subst hEq; rw [hdead] at hl; cases hl
      exact beq_false_of_ne hne
    · have hlf : isLive o = false := by cases hx : isLive o <;> simp_all
      simp [hlf, Slab.writableBy]
  | free | sipPrivate _ _ | inTransit _ | frozenArena _ | gpuDma _ _ _ =>
    dsimp only; exact hnw s hs

theorem pinSlabForGpu_wellFormed {pool pool' : MemPool} {sip : SipId} {sid : SlabId}
    {job : GpuJobId}
    (hwf : pool.WellFormed) (h : pool.pinSlabForGpu sip sid job = some pool') :
    pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length ∧
    pool'.arenas = pool.arenas ∧
    (∃ s ∈ pool.slabs, ∃ cls, s.id = sid ∧ s.owner = .sipPrivate sip cls) ∧
    (∃ s ∈ pool'.slabs, ∃ cls, s.id = sid ∧ s.owner = .gpuDma sip cls job) ∧
    (∀ s ∈ pool.slabs, s.id ≠ sid → s ∈ pool'.slabs) := by
  unfold MemPool.pinSlabForGpu at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    cases ho0 : s0.owner with
    | free | inTransit _ | frozenArena _ | netDma _ _ _ | gpuDma _ _ _ =>
      rw [ho0] at h; cases h
    | sipPrivate owner cls =>
      rw [ho0] at h; dsimp only at h
      split at h
      · rename_i hownEq
        cases h
        obtain ⟨hs0Mem, hs0Id⟩ := mem_of_find?_eq_some hf
        simp only [beq_iff_eq] at hs0Id hownEq
        subst hownEq
        have hclsT : isValidSizeClass cls = true :=
          hwf.validPrivateCls s0 hs0Mem owner cls ho0
        have hgeom := updateSlab_preserves_geometry sid
          (fun s => { s with owner := .gpuDma owner cls job })
          hwf.geom (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        refine ⟨?_, List.length_map _, rfl, ⟨s0, hs0Mem, cls, hs0Id, ho0⟩, ?_, ?_⟩
        · exact
          { geom := hgeom
            validPrivateCls := by
              intro s' hs' o c ho
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
              by_cases heq : s.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
                exact hwf.validPrivateCls s hs o c ho
            validNetDmaCls := by
              intro s' hs' o c r ho
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
              by_cases heq : s.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
                exact hwf.validNetDmaCls s hs o c r ho
            validGpuDmaClass := by
              intro s' hs' o c j ho
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
              by_cases heq : s.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho
                cases ho; exact hclsT
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
                exact hwf.validGpuDmaClass s hs o c j ho
            arenaIdsNodup := hwf.arenaIdsNodup
            arenaIdsLt := hwf.arenaIdsLt
            arenasLive := hwf.arenasLive
            slabToArena := by
              intro s' hs' aid ho
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
              by_cases heq : s.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho; cases ho
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho ⊢
                exact hwf.slabToArena s hs aid ho
            arenaToSlab := by
              intro a ha sid' hsid'
              obtain ⟨s, hs, hsidEq, ho⟩ := hwf.arenaToSlab a ha sid' hsid'
              have hne : s.id ≠ sid := by
                intro heq
                have hseq := findSlab_unique hwf hs hs0Mem (heq.trans hs0Id.symm)
                rw [hseq, ho0] at ho; cases ho
              exact ⟨s, List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩, hsidEq, ho⟩ }
        · exact ⟨{ s0 with owner := .gpuDma owner cls job },
            List.mem_map.mpr ⟨s0, hs0Mem, by simp [hs0Id]⟩, cls, hs0Id, rfl⟩
        · intro s hs hne
          exact List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩
      · cases h

theorem unpinSlabFromGpu_wellFormed {pool pool' : MemPool} {sid : SlabId} {job : GpuJobId}
    {ownerLive : Bool} {owner : SipId}
    (hwf : pool.WellFormed) (h : pool.unpinSlabFromGpu sid job ownerLive = some (owner, pool')) :
    pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length ∧
    pool'.arenas = pool.arenas ∧
    (∃ s ∈ pool.slabs, ∃ cls, s.id = sid ∧ s.owner = .gpuDma owner cls job) ∧
    (∃ s ∈ pool'.slabs, s.id = sid ∧
      if ownerLive then (∃ cls, s.owner = .sipPrivate owner cls) else s.owner = .free) ∧
    (∀ s ∈ pool.slabs, s.id ≠ sid → s ∈ pool'.slabs) := by
  unfold MemPool.unpinSlabFromGpu at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    cases ho0 : s0.owner with
    | free | sipPrivate _ _ | inTransit _ | frozenArena _ | netDma _ _ _ =>
      rw [ho0] at h; cases h
    | gpuDma owner0 cls job' =>
      rw [ho0] at h; dsimp only at h
      split at h
      · rename_i hjobEq
        cases h
        obtain ⟨hs0Mem, hs0Id⟩ := mem_of_find?_eq_some hf
        simp only [beq_iff_eq] at hs0Id hjobEq
        subst hjobEq
        have hclsT : isValidSizeClass cls = true :=
          hwf.validGpuDmaClass s0 hs0Mem owner cls job' ho0
        have hgeom := updateSlab_preserves_geometry sid
          (fun s => if ownerLive then { s with owner := .sipPrivate owner cls }
                    else { s with owner := .free, usedCells := 0 })
          hwf.geom
          (fun _ _ => by cases ownerLive <;> rfl)
          (fun _ _ => by cases ownerLive <;> rfl)
          (fun _ _ => by cases ownerLive <;> rfl)
        refine ⟨?_, List.length_map _, rfl, ⟨s0, hs0Mem, cls, hs0Id, ho0⟩, ?_, ?_⟩
        · exact
          { geom := hgeom
            validPrivateCls := by
              intro s' hs' o c ho
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
              by_cases heq : s.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho
                cases ownerLive
                · simp at ho
                · simp only [↓reduceIte] at ho; cases ho; exact hclsT
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
                exact hwf.validPrivateCls s hs o c ho
            validNetDmaCls := by
              intro s' hs' o c r ho
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
              by_cases heq : s.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho
                cases ownerLive <;> simp at ho
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
                exact hwf.validNetDmaCls s hs o c r ho
            validGpuDmaClass := by
              intro s' hs' o c j ho
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
              by_cases heq : s.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho
                cases ownerLive <;> simp at ho
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho
                exact hwf.validGpuDmaClass s hs o c j ho
            arenaIdsNodup := hwf.arenaIdsNodup
            arenaIdsLt := hwf.arenaIdsLt
            arenasLive := hwf.arenasLive
            slabToArena := by
              intro s' hs' aid ho
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
              by_cases heq : s.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at ho
                cases ownerLive <;> simp at ho
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at ho ⊢
                exact hwf.slabToArena s hs aid ho
            arenaToSlab := by
              intro a ha sid' hsid'
              obtain ⟨s, hs, hsidEq, ho⟩ := hwf.arenaToSlab a ha sid' hsid'
              have hne : s.id ≠ sid := by
                intro heq
                have hseq := findSlab_unique hwf hs hs0Mem (heq.trans hs0Id.symm)
                rw [hseq, ho0] at ho; cases ho
              exact ⟨s, List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩, hsidEq, ho⟩ }
        · refine ⟨if ownerLive then { s0 with owner := .sipPrivate owner cls }
                    else { s0 with owner := .free, usedCells := 0 },
            List.mem_map.mpr ⟨s0, hs0Mem, by simp [hs0Id]⟩, ?_, ?_⟩
          · cases ownerLive <;> exact hs0Id
          · cases ownerLive
            · rfl
            · exact ⟨cls, rfl⟩
        · intro s hs hne
          exact List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hne]⟩
      · cases h

private theorem reclaimAllGpuDma_no_gpuDma (pool : MemPool) :
    ∀ s ∈ pool.reclaimAllGpuDma.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  intro s' hs' o c j ho
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hs'
  cases hso : s.owner with
  | gpuDma _ _ _ => rw [hso] at ho; cases ho
  | free | sipPrivate _ _ | inTransit _ | frozenArena _ | netDma _ _ _ =>
    rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho

theorem reclaimAllGpuDma_wellFormed {pool : MemPool} (hwf : pool.WellFormed) :
    pool.reclaimAllGpuDma.WellFormed ∧
    pool.reclaimAllGpuDma.slabs.length = pool.slabs.length ∧
    pool.reclaimAllGpuDma.arenas = pool.arenas ∧
    (∀ s ∈ pool.reclaimAllGpuDma.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j) ∧
    (∀ s ∈ pool.slabs, (∀ o c j, s.owner ≠ .gpuDma o c j) → s ∈ pool.reclaimAllGpuDma.slabs) := by
  have hgeom : MemPool.SlabsGeometryOk pool.reclaimAllGpuDma.slabs :=
    slabs_map_preserves_geometry hwf.geom
      (fun s _ => by cases s.owner <;> rfl)
      (fun s _ => by cases s.owner <;> rfl)
      (fun s _ => by cases s.owner <;> rfl)
  have hnoDma := reclaimAllGpuDma_no_gpuDma pool
  refine ⟨?_, List.length_map _, rfl, hnoDma, ?_⟩
  · exact
    { geom := hgeom
      validPrivateCls := by
        intro s' hs' o c ho
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
        cases hso : s.owner with
        | sipPrivate o' c' =>
          rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          exact hwf.validPrivateCls s hs o c hso
        | gpuDma _ _ _ => rw [hso] at ho; cases ho
        | free | inTransit _ | frozenArena _ | netDma _ _ _ =>
          rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
      validNetDmaCls := by
        intro s' hs' o c r ho
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
        cases hso : s.owner with
        | netDma o' c' r' =>
          rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          exact hwf.validNetDmaCls s hs o c r hso
        | gpuDma _ _ _ => rw [hso] at ho; cases ho
        | free | sipPrivate _ _ | inTransit _ | frozenArena _ =>
          rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
      validGpuDmaClass := fun s' hs' o c j ho => False.elim (hnoDma s' hs' o c j ho)
      arenaIdsNodup := hwf.arenaIdsNodup
      arenaIdsLt := hwf.arenaIdsLt
      arenasLive := hwf.arenasLive
      slabToArena := by
        intro s' hs' aid ho
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
        cases hso : s.owner with
        | frozenArena aid' =>
          rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
          exact hwf.slabToArena s hs aid hso
        | gpuDma _ _ _ => rw [hso] at ho; cases ho
        | free | sipPrivate _ _ | inTransit _ | netDma _ _ _ =>
          rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho
      arenaToSlab := by
        intro a ha sid hsid
        obtain ⟨s, hs, hsidEq, ho⟩ := hwf.arenaToSlab a ha sid hsid
        exact ⟨s, List.mem_map.mpr ⟨s, hs, by rw [ho]⟩, hsidEq, ho⟩ }
  · intro s hs hnotDma
    refine List.mem_map.mpr ⟨s, hs, ?_⟩
    cases hso : s.owner with
    | gpuDma o c j => exact False.elim (hnotDma o c j hso)
    | free | sipPrivate _ _ | inTransit _ | frozenArena _ | netDma _ _ _ => rfl

private theorem reclaimAllGpuDma_preserves_not_writable {pool : MemPool} {sip : SipId}
    (hnw : ∀ s ∈ pool.slabs, s.writableBy sip = false) :
    ∀ s ∈ pool.reclaimAllGpuDma.slabs, s.writableBy sip = false := by
  intro s' hs'
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
  cases hso : s.owner with
  | gpuDma _ _ _ => simp [Slab.writableBy]
  | free | sipPrivate _ _ | inTransit _ | frozenArena _ | netDma _ _ _ =>
    dsimp only; exact hnw s hs

private theorem noNetDma_updateSlab {slabs : List Slab} {sid : SlabId} {f : Slab → Slab}
    (hno : ∀ s ∈ slabs, ∀ o c r, s.owner ≠ .netDma o c r)
    (hf : ∀ s ∈ slabs, ∀ o c r, (f s).owner ≠ .netDma o c r) :
    ∀ s' ∈ MemPool.updateSlab slabs sid f, ∀ o c r, s'.owner ≠ .netDma o c r := by
  intro s' hs' o c r
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
  split
  · exact hf s hs o c r
  · exact hno s hs o c r

private theorem allocPrivateSlab_noNetDma {pool pool' : MemPool} {sip : SipId} {cls : Nat}
    {sid : SlabId} (h : pool.allocPrivateSlab sip cls = some (sid, pool'))
    (hno : ∀ s ∈ pool.slabs, ∀ o c r, s.owner ≠ .netDma o c r) :
    ∀ s ∈ pool'.slabs, ∀ o c r, s.owner ≠ .netDma o c r := by
  unfold MemPool.allocPrivateSlab at h
  split at h; · cases h
  split at h; · cases h
  cases hf : pool.slabs.find? (fun s => s.owner == .free) with
  | none => rw [hf] at h; cases h
  | some fs =>
    rw [hf] at h; dsimp only at h; cases h
    exact noNetDma_updateSlab hno (fun _ _ _ _ _ heq => by cases heq)

private theorem setSlabUsedCells_noNetDma {pool pool' : MemPool} {sip : SipId} {sid : SlabId}
    {used : Nat} (h : pool.setSlabUsedCells sip sid used = some pool')
    (hno : ∀ s ∈ pool.slabs, ∀ o c r, s.owner ≠ .netDma o c r) :
    ∀ s ∈ pool'.slabs, ∀ o c r, s.owner ≠ .netDma o c r := by
  unfold MemPool.setSlabUsedCells at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · cases h; exact noNetDma_updateSlab hno (fun s hs o c r => hno s hs o c r)
    · cases h

private theorem releasePrivateSlab_noNetDma {pool pool' : MemPool} {sip : SipId} {sid : SlabId}
    (h : pool.releasePrivateSlab sip sid = some pool')
    (hno : ∀ s ∈ pool.slabs, ∀ o c r, s.owner ≠ .netDma o c r) :
    ∀ s ∈ pool'.slabs, ∀ o c r, s.owner ≠ .netDma o c r := by
  unfold MemPool.releasePrivateSlab at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · cases h; exact noNetDma_updateSlab hno (fun _ _ _ _ _ heq => by cases heq)
    · cases h

private theorem freezeSlabToArena_noNetDma {pool pool' : MemPool} {sip : SipId} {sid : SlabId}
    {ta : Digest} {aid : ArenaId} (h : pool.freezeSlabToArena sip sid ta = some (aid, pool'))
    (hno : ∀ s ∈ pool.slabs, ∀ o c r, s.owner ≠ .netDma o c r) :
    ∀ s ∈ pool'.slabs, ∀ o c r, s.owner ≠ .netDma o c r := by
  unfold MemPool.freezeSlabToArena at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · cases h; exact noNetDma_updateSlab hno (fun _ _ _ _ _ heq => by cases heq)
    · cases h

private theorem detachForChannel_noNetDma {pool pool' : MemPool} {fromSip : SipId} {sid : SlabId}
    {cid : ChanId} (h : pool.detachForChannel fromSip sid cid = some pool')
    (hno : ∀ s ∈ pool.slabs, ∀ o c r, s.owner ≠ .netDma o c r) :
    ∀ s ∈ pool'.slabs, ∀ o c r, s.owner ≠ .netDma o c r := by
  unfold MemPool.detachForChannel at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · cases h; exact noNetDma_updateSlab hno (fun _ _ _ _ _ heq => by cases heq)
    · cases h

private theorem attachFromChannel_noNetDma {pool pool' : MemPool} {toSip : SipId} {sid : SlabId}
    {cid : ChanId} {cls : Nat} (h : pool.attachFromChannel toSip sid cid cls = some pool')
    (hno : ∀ s ∈ pool.slabs, ∀ o c r, s.owner ≠ .netDma o c r) :
    ∀ s ∈ pool'.slabs, ∀ o c r, s.owner ≠ .netDma o c r := by
  unfold MemPool.attachFromChannel at h
  split at h; · cases h
  split at h; · cases h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · cases h; exact noNetDma_updateSlab hno (fun _ _ _ _ _ heq => by cases heq)
    · cases h

private theorem transferPrivateSlab_noNetDma {pool pool' : MemPool} {fromSip toSip : SipId}
    {sid : SlabId} {cls : Nat} (h : pool.transferPrivateSlab fromSip toSip sid cls = some pool')
    (hno : ∀ s ∈ pool.slabs, ∀ o c r, s.owner ≠ .netDma o c r) :
    ∀ s ∈ pool'.slabs, ∀ o c r, s.owner ≠ .netDma o c r := by
  unfold MemPool.transferPrivateSlab at h
  split at h; · cases h
  split at h; · cases h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · cases h; exact noNetDma_updateSlab hno (fun _ _ _ _ _ heq => by cases heq)
    · cases h

private theorem freeArenaSlabs_noNetDma {slabs : List Slab} {aid : ArenaId}
    (hno : ∀ s ∈ slabs, ∀ o c r, s.owner ≠ .netDma o c r) :
    ∀ s ∈ MemPool.freeArenaSlabs slabs aid, ∀ o c r, s.owner ≠ .netDma o c r := by
  intro s' hs' o c r
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
  split
  · intro heq; cases heq
  · exact hno s hs o c r

private theorem reclaimChannel_noNetDma {pool : MemPool} {cid : ChanId}
    (hno : ∀ s ∈ pool.slabs, ∀ o c r, s.owner ≠ .netDma o c r) :
    ∀ s ∈ (pool.reclaimChannel cid).slabs, ∀ o c r, s.owner ≠ .netDma o c r := by
  intro s₂ hs₂ o c r
  obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hs₂
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs₁
  by_cases hcl : (s.owner == .inTransit cid) = true
  · simp [hcl]
  · have hcf : (s.owner == .inTransit cid) = false := by
      cases hx : (s.owner == .inTransit cid) <;> simp_all
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    cases hso : s.owner with
    | frozenArena aid =>
      dsimp only
      split
      · intro heq; cases heq
      · rw [hso]; intro heq; cases heq
    | free | sipPrivate _ _ | inTransit _ | netDma _ _ _ | gpuDma _ _ _ =>
      dsimp only; exact hno s hs o c r

private theorem foldl_reclaimChannel_noNetDma (cids : List ChanId) :
    ∀ {pool : MemPool},
      (∀ s ∈ pool.slabs, ∀ o c r, s.owner ≠ .netDma o c r) →
      ∀ s ∈ (cids.foldl MemPool.reclaimChannel pool).slabs, ∀ o c r, s.owner ≠ .netDma o c r := by
  induction cids with
  | nil => intro pool hno; exact hno
  | cons cid rest ih =>
    intro pool hno
    exact ih (reclaimChannel_noNetDma hno)

private theorem reclaimSip_noNetDma {pool : MemPool} {sip : SipId}
    (hno : ∀ s ∈ pool.slabs, ∀ o c r, s.owner ≠ .netDma o c r) :
    ∀ s ∈ (pool.reclaimSip sip).slabs, ∀ o c r, s.owner ≠ .netDma o c r := by
  intro s₂ hs₂ o c r
  obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hs₂
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs₁
  by_cases hwr : s.writableBy sip = true
  · simp [hwr]
  · have hwf : s.writableBy sip = false := by cases hx : s.writableBy sip <;> simp_all
    simp only [hwf, Bool.false_eq_true, ↓reduceIte]
    cases hso : s.owner with
    | frozenArena aid =>
      dsimp only
      split
      · intro heq; cases heq
      · rw [hso]; intro heq; cases heq
    | free | sipPrivate _ _ | inTransit _ | netDma _ _ _ | gpuDma _ _ _ =>
      dsimp only; exact hno s hs o c r

private theorem pinSlabForGpu_noNetDma {pool pool' : MemPool} {sip : SipId} {sid : SlabId}
    {job : GpuJobId}
    (hno : ∀ s ∈ pool.slabs, ∀ o c r, s.owner ≠ .netDma o c r)
    (h : pool.pinSlabForGpu sip sid job = some pool') :
    ∀ s ∈ pool'.slabs, ∀ o c r, s.owner ≠ .netDma o c r := by
  unfold MemPool.pinSlabForGpu at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    cases ho0 : s0.owner with
    | sipPrivate owner cls =>
      rw [ho0] at h; dsimp only at h
      split at h
      · cases h; exact noNetDma_updateSlab hno (fun _ _ _ _ _ heq => by cases heq)
      · cases h
    | free | inTransit _ | frozenArena _ | netDma _ _ _ | gpuDma _ _ _ =>
      rw [ho0] at h; cases h

private theorem unpinSlabFromGpu_noNetDma {pool pool' : MemPool} {sid : SlabId} {job : GpuJobId}
    {ownerLive : Bool} {owner : SipId}
    (hno : ∀ s ∈ pool.slabs, ∀ o c r, s.owner ≠ .netDma o c r)
    (h : pool.unpinSlabFromGpu sid job ownerLive = some (owner, pool')) :
    ∀ s ∈ pool'.slabs, ∀ o c r, s.owner ≠ .netDma o c r := by
  unfold MemPool.unpinSlabFromGpu at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    cases ho0 : s0.owner with
    | gpuDma owner0 cls job' =>
      rw [ho0] at h; dsimp only at h
      split at h
      · cases h
        exact noNetDma_updateSlab hno (fun _ _ _ _ _ heq => by cases ownerLive <;> cases heq)
      · cases h
    | free | sipPrivate _ _ | inTransit _ | frozenArena _ | netDma _ _ _ =>
      rw [ho0] at h; cases h

private theorem reclaimAllGpuDma_noNetDma {pool : MemPool}
    (hno : ∀ s ∈ pool.slabs, ∀ o c r, s.owner ≠ .netDma o c r) :
    ∀ s ∈ pool.reclaimAllGpuDma.slabs, ∀ o c r, s.owner ≠ .netDma o c r := by
  intro s' hs' o c r
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
  cases hso : s.owner with
  | gpuDma _ _ _ => intro heq; cases heq
  | free | sipPrivate _ _ | inTransit _ | frozenArena _ | netDma _ _ _ =>
    dsimp only; exact hno s hs o c r

private theorem noGpuDma_updateSlab {slabs : List Slab} {sid : SlabId} {f : Slab → Slab}
    (hno : ∀ s ∈ slabs, ∀ o c j, s.owner ≠ .gpuDma o c j)
    (hf : ∀ s ∈ slabs, ∀ o c j, (f s).owner ≠ .gpuDma o c j) :
    ∀ s ∈ MemPool.updateSlab slabs sid f, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  intro s' hs' o c j
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
  split
  · exact hf s hs o c j
  · exact hno s hs o c j

private theorem allocPrivateSlab_noGpuDma {pool pool' : MemPool} {sip : SipId} {cls : Nat}
    {sid : SlabId}
    (hno : ∀ s ∈ pool.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j)
    (h : pool.allocPrivateSlab sip cls = some (sid, pool')) :
    ∀ s ∈ pool'.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  unfold MemPool.allocPrivateSlab at h
  split at h; · cases h
  split at h; · cases h
  cases hf : pool.slabs.find? (fun s => s.owner == .free) with
  | none => rw [hf] at h; cases h
  | some fs =>
    rw [hf] at h; dsimp only at h; cases h
    exact noGpuDma_updateSlab hno (fun _ _ _ _ _ ho => by cases ho)

private theorem setSlabUsedCells_noGpuDma {pool pool' : MemPool} {sip : SipId} {sid : SlabId}
    {used : Nat}
    (hno : ∀ s ∈ pool.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j)
    (h : pool.setSlabUsedCells sip sid used = some pool') :
    ∀ s ∈ pool'.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  unfold MemPool.setSlabUsedCells at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · cases h
      exact noGpuDma_updateSlab hno (fun s hs o c j => hno s hs o c j)
    · cases h

private theorem releasePrivateSlab_noGpuDma {pool pool' : MemPool} {sip : SipId} {sid : SlabId}
    (hno : ∀ s ∈ pool.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j)
    (h : pool.releasePrivateSlab sip sid = some pool') :
    ∀ s ∈ pool'.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  unfold MemPool.releasePrivateSlab at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · cases h
      exact noGpuDma_updateSlab hno (fun _ _ _ _ _ ho => by cases ho)
    · cases h

private theorem freezeSlabToArena_noGpuDma {pool pool' : MemPool} {sip : SipId} {sid : SlabId}
    {ta : Digest} {aid : ArenaId}
    (hno : ∀ s ∈ pool.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j)
    (h : pool.freezeSlabToArena sip sid ta = some (aid, pool')) :
    ∀ s ∈ pool'.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  unfold MemPool.freezeSlabToArena at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · cases h
      exact noGpuDma_updateSlab hno (fun _ _ _ _ _ ho => by cases ho)
    · cases h

private theorem freeArenaSlabs_noGpuDma {slabs : List Slab} {aid : ArenaId}
    (hno : ∀ s ∈ slabs, ∀ o c j, s.owner ≠ .gpuDma o c j) :
    ∀ s ∈ MemPool.freeArenaSlabs slabs aid, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  intro s' hs' o c j
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
  split
  · intro ho; cases ho
  · exact hno s hs o c j

private theorem detachForChannel_noGpuDma {pool pool' : MemPool} {fromSip : SipId}
    {sid : SlabId} {cid : ChanId}
    (hno : ∀ s ∈ pool.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j)
    (h : pool.detachForChannel fromSip sid cid = some pool') :
    ∀ s ∈ pool'.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  unfold MemPool.detachForChannel at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · cases h
      exact noGpuDma_updateSlab hno (fun _ _ _ _ _ ho => by cases ho)
    · cases h

private theorem attachFromChannel_noGpuDma {pool pool' : MemPool} {toSip : SipId}
    {sid : SlabId} {cid : ChanId} {cls : Nat}
    (hno : ∀ s ∈ pool.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j)
    (h : pool.attachFromChannel toSip sid cid cls = some pool') :
    ∀ s ∈ pool'.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  unfold MemPool.attachFromChannel at h
  split at h; · cases h
  split at h; · cases h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · cases h
      exact noGpuDma_updateSlab hno (fun _ _ _ _ _ ho => by cases ho)
    · cases h

private theorem transferPrivateSlab_noGpuDma {pool pool' : MemPool} {fromSip toSip : SipId}
    {sid : SlabId} {cls : Nat}
    (hno : ∀ s ∈ pool.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j)
    (h : pool.transferPrivateSlab fromSip toSip sid cls = some pool') :
    ∀ s ∈ pool'.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  unfold MemPool.transferPrivateSlab at h
  split at h; · cases h
  split at h; · cases h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    split at h
    · cases h
      exact noGpuDma_updateSlab hno (fun _ _ _ _ _ ho => by cases ho)
    · cases h

private theorem reclaimChannel_noGpuDma {pool : MemPool} (cid : ChanId)
    (hno : ∀ s ∈ pool.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j) :
    ∀ s ∈ (pool.reclaimChannel cid).slabs, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  unfold MemPool.reclaimChannel
  intro s₂ hs₂ o c j ho
  obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hs₂
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs₁
  by_cases htr : (s.owner == .inTransit cid) = true
  · simp [htr] at ho
  · have htrf : (s.owner == .inTransit cid) = false := by
      cases hx : (s.owner == .inTransit cid) <;> simp_all
    simp only [htrf, Bool.false_eq_true, ↓reduceIte] at ho
    cases hso : s.owner with
    | frozenArena aid =>
      rw [hso] at ho; dsimp only at ho
      split at ho
      · cases ho
      · rw [hso] at ho; cases ho
    | gpuDma _ _ _ => exact hno s hs _ _ _ hso
    | free | sipPrivate _ _ | inTransit _ | netDma _ _ _ =>
      rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho

private theorem foldl_reclaimChannel_noGpuDma (cids : List ChanId) :
    ∀ {pool : MemPool},
      (∀ s ∈ pool.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j) →
      ∀ s ∈ (cids.foldl MemPool.reclaimChannel pool).slabs, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  induction cids with
  | nil => intro pool hno; exact hno
  | cons cid rest ih =>
    intro pool hno
    exact ih (reclaimChannel_noGpuDma cid hno)

private theorem reclaimSip_noGpuDma {pool : MemPool} (sip : SipId)
    (hno : ∀ s ∈ pool.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j) :
    ∀ s ∈ (pool.reclaimSip sip).slabs, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  unfold MemPool.reclaimSip
  intro s₂ hs₂ o c j ho
  obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hs₂
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs₁
  by_cases hwr : s.writableBy sip = true
  · simp [hwr] at ho
  · have hwrf : s.writableBy sip = false := by cases hx : s.writableBy sip <;> simp_all
    simp only [hwrf, Bool.false_eq_true, ↓reduceIte] at ho
    cases hso : s.owner with
    | frozenArena aid =>
      rw [hso] at ho; dsimp only at ho
      split at ho
      · cases ho
      · rw [hso] at ho; cases ho
    | gpuDma _ _ _ => exact hno s hs _ _ _ hso
    | free | sipPrivate _ _ | inTransit _ | netDma _ _ _ =>
      rw [hso] at ho; dsimp only at ho; rw [hso] at ho; cases ho

private theorem pinSlabForNet_noGpuDma {pool pool' : MemPool} {sip : SipId} {sid : SlabId}
    {ring : NetRingId}
    (hno : ∀ s ∈ pool.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j)
    (h : pool.pinSlabForNet sip sid ring = some pool') :
    ∀ s ∈ pool'.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  unfold MemPool.pinSlabForNet at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    cases ho0 : s0.owner with
    | sipPrivate owner cls =>
      rw [ho0] at h; dsimp only at h
      split at h
      · cases h; exact noGpuDma_updateSlab hno (fun _ _ _ _ _ ho => by cases ho)
      · cases h
    | free | inTransit _ | frozenArena _ | netDma _ _ _ | gpuDma _ _ _ =>
      rw [ho0] at h; cases h

private theorem unpinSlabFromNet_noGpuDma {pool pool' : MemPool} {sid : SlabId} {ring : NetRingId}
    {ownerLive : Bool} {owner : SipId}
    (hno : ∀ s ∈ pool.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j)
    (h : pool.unpinSlabFromNet sid ring ownerLive = some (owner, pool')) :
    ∀ s ∈ pool'.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  unfold MemPool.unpinSlabFromNet at h
  cases hf : pool.findSlab? sid with
  | none => rw [hf] at h; cases h
  | some s0 =>
    rw [hf] at h; dsimp only at h
    cases ho0 : s0.owner with
    | netDma owner0 cls ring' =>
      rw [ho0] at h; dsimp only at h
      split at h
      · cases h
        exact noGpuDma_updateSlab hno (fun _ _ _ _ _ ho => by cases ownerLive <;> cases ho)
      · cases h
    | free | sipPrivate _ _ | inTransit _ | frozenArena _ | gpuDma _ _ _ =>
      rw [ho0] at h; cases h

private theorem reclaimNetDma_noGpuDma {pool : MemPool} (isLive : SipId → Bool)
    (hno : ∀ s ∈ pool.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j) :
    ∀ s ∈ (pool.reclaimNetDma isLive).slabs, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  intro s' hs' o c j
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
  cases hso : s.owner with
  | netDma _ _ _ => dsimp only; split <;> (intro ho; cases ho)
  | free | sipPrivate _ _ | inTransit _ | frozenArena _ | gpuDma _ _ _ =>
    dsimp only; exact hno s hs o c j

private theorem reclaimChannel_keeps_gpuDma {pool : MemPool} {s : Slab} {o : SipId} {c : Nat}
    {j : GpuJobId} (cid : ChanId) (hs : s ∈ pool.slabs) (ho : s.owner = .gpuDma o c j) :
    s ∈ (pool.reclaimChannel cid).slabs := by
  unfold MemPool.reclaimChannel
  have h1 : s ∈ pool.slabs.map (fun s =>
      if s.owner == .inTransit cid then { s with owner := .free, usedCells := 0 } else s) :=
    List.mem_map.mpr ⟨s, hs, by simp [ho]⟩
  exact List.mem_map.mpr ⟨s, h1, by rw [ho]⟩

private theorem foldl_reclaimChannel_keeps_gpuDma (cids : List ChanId) {s : Slab} {o : SipId}
    {c : Nat} {j : GpuJobId} (ho : s.owner = .gpuDma o c j) :
    ∀ {pool : MemPool}, s ∈ pool.slabs → s ∈ (cids.foldl MemPool.reclaimChannel pool).slabs := by
  induction cids with
  | nil => intro pool hs; exact hs
  | cons cid rest ih =>
    intro pool hs
    exact ih (reclaimChannel_keeps_gpuDma cid hs ho)

private theorem reclaimSip_keeps_gpuDma {pool : MemPool} {s : Slab} {o : SipId} {c : Nat}
    {j : GpuJobId} (sip : SipId) (hs : s ∈ pool.slabs) (ho : s.owner = .gpuDma o c j) :
    s ∈ (pool.reclaimSip sip).slabs := by
  unfold MemPool.reclaimSip
  have hnw : s.writableBy sip = false := MemPool.Slab.gpuDma_not_writable ho sip
  have h1 : s ∈ pool.slabs.map (fun s =>
      if s.writableBy sip then { s with owner := .free, usedCells := 0 } else s) :=
    List.mem_map.mpr ⟨s, hs, by simp [hnw]⟩
  exact List.mem_map.mpr ⟨s, h1, by rw [ho]⟩

private theorem reclaimNetDma_keeps_gpuDma {pool : MemPool} {s : Slab} {o : SipId} {c : Nat}
    {j : GpuJobId} (isLive : SipId → Bool) (hs : s ∈ pool.slabs) (ho : s.owner = .gpuDma o c j) :
    s ∈ (pool.reclaimNetDma isLive).slabs := by
  unfold MemPool.reclaimNetDma
  exact List.mem_map.mpr ⟨s, hs, by rw [ho]⟩

/-! ## 4. `ChannelTable` & `SchedState` Preservation Theorems -/

theorem openChannel_wellTyped {tbl tbl' : ChannelTable} {sender receiver : SipId}
    {ta : Digest} {cap : Nat} {cid : ChanId}
    (hwf : tbl.WellTyped) (h : tbl.openChannel sender receiver ta cap = some (cid, tbl')) :
    tbl'.WellTyped ∧ cid = tbl.nextChanId ∧
    tbl'.channels = { id := cid, typeAddr := ta, sender := sender, receiver := receiver,
                      capacity := cap, queue := [], closed := false } :: tbl.channels := by
  unfold ChannelTable.openChannel at h
  split at h; · cases h
  rename_i hcap
  have hcapPos : 0 < cap := by
    cases cap with
    | zero => simp at hcap
    | succ _ => omega
  cases h
  refine ⟨?_, rfl, rfl⟩
  exact
    { idsNodup := by
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hwf.idsNodup⟩
        obtain ⟨ch, hch, heq⟩ := List.mem_map.mp hm
        have hlt := hwf.idsLt ch hch
        rw [heq] at hlt
        exact Nat.lt_irrefl _ hlt
      idsLt := by
        intro ch hch
        rcases List.mem_cons.mp hch with rfl | ht
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hwf.idsLt ch ht)
      capPos := by
        intro ch hch
        rcases List.mem_cons.mp hch with rfl | ht
        · exact hcapPos
        · exact hwf.capPos ch ht
      bounded := by
        intro ch hch
        rcases List.mem_cons.mp hch with rfl | ht
        · simp
        · exact hwf.bounded ch ht
      closedEmpty := by
        intro ch hch hcl
        rcases List.mem_cons.mp hch with rfl | ht
        · simp at hcl
        · exact hwf.closedEmpty ch ht hcl
      typeMatch := by
        intro ch hch p hp
        rcases List.mem_cons.mp hch with rfl | ht
        · cases hp
        · exact hwf.typeMatch ch ht p hp }

theorem enqueue_wellTyped {tbl tbl' : ChannelTable} {sender : SipId} {cid : ChanId}
    {payload : Payload} {ch' : Channel}
    (hwf : tbl.WellTyped) (h : tbl.enqueue sender cid payload = some (ch', tbl')) :
    tbl'.WellTyped ∧
    (∃ ch ∈ tbl.channels, ch.id = cid ∧ ch.closed = false ∧ ch.sender = sender ∧
      payload.typeAddr = ch.typeAddr ∧ ch' = { ch with queue := ch.queue ++ [payload] } ∧
      tbl'.channels = tbl.channels.map fun c => if c.id == cid then ch' else c) := by
  unfold ChannelTable.enqueue at h
  cases hf : tbl.find? cid with
  | none => rw [hf] at h; cases h
  | some ch =>
    rw [hf] at h; dsimp only at h
    split at h; · cases h
    rename_i hok
    cases h
    obtain ⟨hchMem, hchId⟩ := mem_of_find?_eq_some hf
    simp only [beq_iff_eq] at hchId
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, Decidable.not_not,
      Nat.not_le] at hok
    obtain ⟨⟨⟨⟨hclF, _⟩, hsendEq⟩, htaEq⟩, hlenLt⟩ := hok
    have hclFalse : ch.closed = false := by cases hc : ch.closed <;> simp_all
    refine ⟨?_, ch, hchMem, hchId, hclFalse, hsendEq, htaEq, rfl, rfl⟩
    exact
      { idsNodup := nodup_map_map hwf.idsNodup (fun c _ => by
          by_cases heq : c.id = cid
          · simp [heq, hchId]
          · simp [beq_false_of_ne heq])
        idsLt := by
          intro c' hc'
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          by_cases heq : c.id = cid
          · simp only [heq, beq_self_eq_true, ↓reduceIte]; exact hwf.idsLt ch hchMem
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; exact hwf.idsLt c hc
        capPos := by
          intro c' hc'
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          by_cases heq : c.id = cid
          · simp only [heq, beq_self_eq_true, ↓reduceIte]; exact hwf.capPos ch hchMem
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; exact hwf.capPos c hc
        bounded := by
          intro c' hc'
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          by_cases heq : c.id = cid
          · simp only [heq, beq_self_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
            omega
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; exact hwf.bounded c hc
        closedEmpty := by
          intro c' hc' hcl
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          by_cases heq : c.id = cid
          · simp only [heq, beq_self_eq_true, ↓reduceIte] at hcl
            rw [hclFalse] at hcl; cases hcl
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
            exact hwf.closedEmpty c hc hcl
        typeMatch := by
          intro c' hc' p hp
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          by_cases heq : c.id = cid
          · simp only [heq, beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hp ⊢
            rcases hp with hpOld | rfl
            · exact hwf.typeMatch ch hchMem p hpOld
            · exact htaEq
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hp ⊢
            exact hwf.typeMatch c hc p hp }

theorem dequeue_wellTyped {tbl tbl' : ChannelTable} {receiver : SipId} {cid : ChanId}
    {payload : Payload}
    (hwf : tbl.WellTyped) (h : tbl.dequeue receiver cid = .msg payload tbl') :
    tbl'.WellTyped ∧
    (∃ ch ∈ tbl.channels, ∃ rest, ch.id = cid ∧ ch.receiver = receiver ∧
      ch.queue = payload :: rest ∧ payload.typeAddr = ch.typeAddr ∧
      tbl'.channels = tbl.channels.map fun c => if c.id == cid then { ch with queue := rest } else c) := by
  unfold ChannelTable.dequeue at h
  cases hf : tbl.find? cid with
  | none => rw [hf] at h; cases h
  | some ch =>
    rw [hf] at h; dsimp only at h
    split at h; · cases h
    rename_i hrecv
    cases hq : ch.queue with
    | nil => rw [hq] at h; cases h
    | cons p rest =>
      rw [hq] at h; dsimp only at h
      cases h
      obtain ⟨hchMem, hchId⟩ := mem_of_find?_eq_some hf
      simp only [beq_iff_eq] at hchId
      have hrecvEq : ch.receiver = receiver := by
        cases hb : (ch.receiver == receiver) with
        | true => exact beq_iff_eq.mp hb
        | false => simp [bne, hb] at hrecv
      have hta : payload.typeAddr = ch.typeAddr :=
        hwf.typeMatch ch hchMem payload (by rw [hq]; exact List.mem_cons_self)
      refine ⟨?_, ch, hchMem, rest, hchId, hrecvEq, hq, hta, rfl⟩
      exact
        { idsNodup := nodup_map_map hwf.idsNodup (fun c _ => by
            by_cases heq : c.id = cid
            · simp [heq, hchId]
            · simp [beq_false_of_ne heq])
          idsLt := by
            intro c' hc'
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
            by_cases heq : c.id = cid
            · simp only [heq, beq_self_eq_true, ↓reduceIte]; exact hwf.idsLt ch hchMem
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; exact hwf.idsLt c hc
          capPos := by
            intro c' hc'
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
            by_cases heq : c.id = cid
            · simp only [heq, beq_self_eq_true, ↓reduceIte]; exact hwf.capPos ch hchMem
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; exact hwf.capPos c hc
          bounded := by
            intro c' hc'
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
            by_cases heq : c.id = cid
            · simp only [heq, beq_self_eq_true, ↓reduceIte]
              have hb := hwf.bounded ch hchMem
              rw [hq, List.length_cons] at hb; omega
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; exact hwf.bounded c hc
          closedEmpty := by
            intro c' hc' hcl
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
            by_cases heq : c.id = cid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at hcl
              have hemp := hwf.closedEmpty ch hchMem hcl
              rw [hq] at hemp; cases hemp
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
              exact hwf.closedEmpty c hc hcl
          typeMatch := by
            intro c' hc' p' hp'
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
            by_cases heq : c.id = cid
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at hp' ⊢
              exact hwf.typeMatch ch hchMem p' (by rw [hq]; exact List.mem_cons_of_mem payload hp')
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hp' ⊢
              exact hwf.typeMatch c hc p' hp' }

theorem closeChannel_wellTyped {tbl tbl' : ChannelTable} {cid : ChanId} {drained : List Payload}
    (hwf : tbl.WellTyped) (h : tbl.closeChannel cid = some (drained, tbl')) :
    tbl'.WellTyped ∧
    tbl'.channels = tbl.channels.map (fun c => if c.id == cid then { c with closed := true, senderClosed := true, queue := [] } else c) := by
  unfold ChannelTable.closeChannel at h
  cases hf : tbl.find? cid with
  | none => rw [hf] at h; cases h
  | some ch =>
    rw [hf] at h; dsimp only at h; cases h
    refine ⟨?_, rfl⟩
    exact
      { idsNodup := nodup_map_map hwf.idsNodup (fun c _ => by split <;> rfl)
        idsLt := by
          intro c' hc'; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          split <;> exact hwf.idsLt c hc
        capPos := by
          intro c' hc'; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          split <;> exact hwf.capPos c hc
        bounded := by
          intro c' hc'; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          split
          · simp
          · exact hwf.bounded c hc
        closedEmpty := by
          intro c' hc' hcl; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          by_cases heq : c.id = cid
          · simp [heq]
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
            exact hwf.closedEmpty c hc hcl
        typeMatch := by
          intro c' hc' p hp; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          by_cases heq : c.id = cid
          · simp [heq] at hp
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hp ⊢
            exact hwf.typeMatch c hc p hp }

theorem transferSender_wellTyped {tbl tbl' : ChannelTable} {fromSip toSip : SipId}
    {cid : ChanId} {typeAddr : Digest}
    (hwf : tbl.WellTyped) (h : tbl.transferSender fromSip toSip cid typeAddr = some tbl') :
    tbl'.WellTyped ∧
    tbl'.channels = tbl.channels.map (fun c => if c.id == cid then { c with sender := toSip } else c) := by
  unfold ChannelTable.transferSender at h
  cases hf : tbl.find? cid with
  | none => rw [hf] at h; cases h
  | some ch =>
    rw [hf] at h; dsimp only at h
    split at h; · cases h
    cases h
    refine ⟨?_, rfl⟩
    exact
      { idsNodup := nodup_map_map hwf.idsNodup (fun c _ => by split <;> rfl)
        idsLt := by
          intro c' hc'; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          split <;> exact hwf.idsLt c hc
        capPos := by
          intro c' hc'; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          split <;> exact hwf.capPos c hc
        bounded := by
          intro c' hc'; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          split <;> exact hwf.bounded c hc
        closedEmpty := by
          intro c' hc' hcl; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          by_cases heq : c.id = cid
          · simp only [heq, beq_self_eq_true, ↓reduceIte] at hcl ⊢
            exact hwf.closedEmpty c hc hcl
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
            exact hwf.closedEmpty c hc hcl
        typeMatch := by
          intro c' hc' p hp; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          by_cases heq : c.id = cid
          · simp only [heq, beq_self_eq_true, ↓reduceIte] at hp ⊢
            exact hwf.typeMatch c hc p hp
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hp ⊢
            exact hwf.typeMatch c hc p hp }

theorem transferReceiver_wellTyped {tbl tbl' : ChannelTable} {fromSip toSip : SipId}
    {cid : ChanId} {typeAddr : Digest}
    (hwf : tbl.WellTyped) (h : tbl.transferReceiver fromSip toSip cid typeAddr = some tbl') :
    tbl'.WellTyped ∧
    tbl'.channels = tbl.channels.map (fun c => if c.id == cid then { c with receiver := toSip } else c) := by
  unfold ChannelTable.transferReceiver at h
  cases hf : tbl.find? cid with
  | none => rw [hf] at h; cases h
  | some ch =>
    rw [hf] at h; dsimp only at h
    split at h; · cases h
    cases h
    refine ⟨?_, rfl⟩
    exact
      { idsNodup := nodup_map_map hwf.idsNodup (fun c _ => by split <;> rfl)
        idsLt := by
          intro c' hc'; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          split <;> exact hwf.idsLt c hc
        capPos := by
          intro c' hc'; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          split <;> exact hwf.capPos c hc
        bounded := by
          intro c' hc'; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          split <;> exact hwf.bounded c hc
        closedEmpty := by
          intro c' hc' hcl; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          by_cases heq : c.id = cid
          · simp only [heq, beq_self_eq_true, ↓reduceIte] at hcl ⊢
            exact hwf.closedEmpty c hc hcl
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
            exact hwf.closedEmpty c hc hcl
        typeMatch := by
          intro c' hc' p hp; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          by_cases heq : c.id = cid
          · simp only [heq, beq_self_eq_true, ↓reduceIte] at hp ⊢
            exact hwf.typeMatch c hc p hp
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hp ⊢
            exact hwf.typeMatch c hc p hp }

theorem halfCloseSipChannels_wellTyped (tbl : ChannelTable) (sip : SipId) (hwf : tbl.WellTyped) :
    (tbl.halfCloseSipChannels sip).2.WellTyped := by
  unfold ChannelTable.halfCloseSipChannels
  exact
    { idsNodup := nodup_map_map hwf.idsNodup (fun c _ => by
        split
        · rfl
        · split <;> rfl)
      idsLt := by
        intro c' hc'; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        split
        · exact hwf.idsLt c hc
        · split <;> exact hwf.idsLt c hc
      capPos := by
        intro c' hc'; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        split
        · exact hwf.capPos c hc
        · split <;> exact hwf.capPos c hc
      bounded := by
        intro c' hc'; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        split
        · simp
        · split <;> exact hwf.bounded c hc
      closedEmpty := by
        intro c' hc' hcl; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        by_cases hcond : (c.receiver == sip || (c.sender == sip && c.queue.isEmpty)) = true
        · simp [hcond]
        · have hcf : (c.receiver == sip || (c.sender == sip && c.queue.isEmpty)) = false := by
            cases hx : (c.receiver == sip || (c.sender == sip && c.queue.isEmpty)) <;> simp_all
          simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
          by_cases hs : (c.sender == sip) = true
          · simp only [hs, ↓reduceIte] at hcl ⊢; exact hwf.closedEmpty c hc hcl
          · have hsf : (c.sender == sip) = false := by cases hx : (c.sender == sip) <;> simp_all
            simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hcl ⊢; exact hwf.closedEmpty c hc hcl
      typeMatch := by
        intro c' hc' p hp; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        by_cases hcond : (c.receiver == sip || (c.sender == sip && c.queue.isEmpty)) = true
        · simp [hcond] at hp
        · have hcf : (c.receiver == sip || (c.sender == sip && c.queue.isEmpty)) = false := by
            cases hx : (c.receiver == sip || (c.sender == sip && c.queue.isEmpty)) <;> simp_all
          simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
          by_cases hs : (c.sender == sip) = true
          · simp only [hs, ↓reduceIte] at hp ⊢; exact hwf.typeMatch c hc p hp
          · have hsf : (c.sender == sip) = false := by cases hx : (c.sender == sip) <;> simp_all
            simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hp ⊢; exact hwf.typeMatch c hc p hp }

theorem closeSipChannels_wellTyped (tbl : ChannelTable) (sip : SipId) (hwf : tbl.WellTyped) :
    (tbl.closeSipChannels sip).2.WellTyped := by
  unfold ChannelTable.closeSipChannels
  exact
    { idsNodup := nodup_map_map hwf.idsNodup (fun c _ => by split <;> rfl)
      idsLt := by
        intro c' hc'; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        split <;> exact hwf.idsLt c hc
      capPos := by
        intro c' hc'; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        split <;> exact hwf.capPos c hc
      bounded := by
        intro c' hc'; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        split
        · simp
        · exact hwf.bounded c hc
      closedEmpty := by
        intro c' hc' hcl; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        by_cases hcond : (c.sender == sip || c.receiver == sip) = true
        · simp [hcond]
        · have hcf : (c.sender == sip || c.receiver == sip) = false := by
            cases hx : (c.sender == sip || c.receiver == sip) <;> simp_all
          simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
          exact hwf.closedEmpty c hc hcl
      typeMatch := by
        intro c' hc' p hp; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        by_cases hcond : (c.sender == sip || c.receiver == sip) = true
        · simp [hcond] at hp
        · have hcf : (c.sender == sip || c.receiver == sip) = false := by
            cases hx : (c.sender == sip || c.receiver == sip) <;> simp_all
          simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
          exact hwf.typeMatch c hc p hp }

private theorem pushRunnable_nodup {q : List SipId} (h : q.Nodup) (sid : SipId) :
    (SchedState.pushRunnable q sid).Nodup := by
  unfold SchedState.pushRunnable
  by_cases hc : q.contains sid = true
  · simp only [hc, ↓reduceIte]; exact h
  · have hcf : q.contains sid = false := by cases hx : q.contains sid <;> simp_all
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    rw [List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    intro hxy
    subst hxy
    have hmem : q.contains x = true := List.contains_iff_mem.mpr hx
    rw [hmem] at hcf; cases hcf

private theorem mem_pushRunnable_iff (q : List SipId) (sid x : SipId) :
    x ∈ SchedState.pushRunnable q sid ↔ x ∈ q ∨ x = sid := by
  unfold SchedState.pushRunnable
  by_cases hc : q.contains sid = true
  · simp only [hc, ↓reduceIte]
    constructor
    · exact Or.inl
    · rintro (hm | rfl)
      · exact hm
      · exact List.contains_iff_mem.mp hc
  · have hcf : q.contains sid = false := by cases hx : q.contains sid <;> simp_all
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]

private theorem removeFromQueue_nodup {q : List SipId} (h : q.Nodup) (sid : SipId) :
    (SchedState.removeFromQueue q sid).Nodup :=
  nodup_filter h

private theorem mem_removeFromQueue_iff (q : List SipId) (sid x : SipId) :
    x ∈ SchedState.removeFromQueue q sid ↔ x ∈ q ∧ x ≠ sid := by
  simp [SchedState.removeFromQueue, bne_iff_ne]

theorem spawnInAccountWithCaps_wellFormed {sc sc' : SchedState}
    {codeId account fuelBudget stackSize : Nat}
    {entryAddr : Digest} {caps : List SipCap} {stackBase : UInt64} {sid : SipId}
    (hwf : sc.WellFormed)
    (h : sc.spawnInAccountWithCaps codeId account entryAddr caps fuelBudget stackBase stackSize =
      some (sid, sc')) :
    sc'.WellFormed ∧ sid = sc.nextSipId ∧
    (∀ r ∈ sc'.sips, r.codeId = codeId ∨ ∃ r₀ ∈ sc.sips, r₀.codeId = r.codeId) := by
  unfold SchedState.spawnInAccountWithCaps at h
  split at h; · cases h
  rename_i hok
  cases h
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hok
  have hfuelPos : 0 < fuelBudget := Nat.pos_of_ne_zero hok.1
  refine ⟨?_, rfl, ?_⟩
  · exact
    { idsNodup := by
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hwf.idsNodup⟩
        obtain ⟨r, hr, heq⟩ := List.mem_map.mp hm
        have hlt := hwf.idsLt r hr
        rw [heq] at hlt
        exact Nat.lt_irrefl _ hlt
      idsLt := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | ht
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hwf.idsLt r ht)
      queueNodup := by
        rw [List.nodup_append]
        refine ⟨hwf.queueNodup, by simp, ?_⟩
        intro a ha b hb hab
        simp only [List.mem_singleton] at hb
        obtain ⟨r, hr, hrid, _⟩ := hwf.queueRunnable a ha
        have hlt := hwf.idsLt r hr
        rw [hrid, hab, hb] at hlt
        exact Nat.lt_irrefl _ hlt
      queueRunnable := by
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hq | rfl
        · obtain ⟨r, hr, hrid, hst⟩ := hwf.queueRunnable x hq
          exact ⟨r, List.mem_cons_of_mem _ hr, hrid, hst⟩
        · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
      coreExcl :=
        { coreLt := by
            intro r hr c hc
            rcases List.mem_cons.mp hr with rfl | ht
            · cases hc
            · exact hwf.coreExcl.coreLt r ht c hc
          uniquePerCore := by
            intro r₁ hr₁ r₂ hr₂ c hc₁ hc₂
            rcases List.mem_cons.mp hr₁ with rfl | ht₁
            · cases hc₁
            · rcases List.mem_cons.mp hr₂ with rfl | ht₂
              · cases hc₂
              · exact hwf.coreExcl.uniquePerCore r₁ ht₁ r₂ ht₂ c hc₁ hc₂ }
      fuelPos := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | ht
        · exact hfuelPos
        · exact hwf.fuelPos r ht }
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | ht
    · exact Or.inl rfl
    · exact Or.inr ⟨r, ht, rfl⟩

theorem spawnInAccount_wellFormed {sc sc' : SchedState} {codeId account fuelBudget stackSize : Nat}
    {entryAddr : Digest} {stackBase : UInt64} {sid : SipId}
    (hwf : sc.WellFormed)
    (h : sc.spawnInAccount codeId account entryAddr fuelBudget stackBase stackSize = some (sid, sc')) :
    sc'.WellFormed ∧ sid = sc.nextSipId ∧
    (∀ r ∈ sc'.sips, r.codeId = codeId ∨ ∃ r₀ ∈ sc.sips, r₀.codeId = r.codeId) :=
  spawnInAccountWithCaps_wellFormed hwf h

theorem spawn_wellFormed {sc sc' : SchedState} {codeId fuelBudget stackSize : Nat}
    {stackBase : UInt64} {sid : SipId}
    (hwf : sc.WellFormed) (h : sc.spawn codeId fuelBudget stackBase stackSize = some (sid, sc')) :
    sc'.WellFormed ∧ sid = sc.nextSipId ∧
    (∀ r ∈ sc'.sips, r.codeId = codeId ∨ ∃ r₀ ∈ sc.sips, r₀.codeId = r.codeId) :=
  spawnInAccountWithCaps_wellFormed hwf h

theorem dropSipCaps_wellFormed {sc sc' : SchedState} {sid : SipId}
    {dropList rem : List SipCap}
    (hwf : sc.WellFormed) (h : sc.dropSipCaps sid dropList = some (rem, sc')) :
    sc'.WellFormed ∧
    (∀ r ∈ sc'.sips, ∃ r₀ ∈ sc.sips, r₀.id = r.id ∧ r₀.codeId = r.codeId) := by
  unfold SchedState.dropSipCaps at h
  cases hf : sc.findSip? sid with
  | none => rw [hf] at h; cases h
  | some rec =>
    rw [hf] at h; dsimp only at h
    split at h; · cases h
    cases h
    refine ⟨?_, ?_⟩
    · exact
      { idsNodup := nodup_map_map hwf.idsNodup (fun r _ => by split <;> rfl)
        idsLt := by
          intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
          split <;> exact hwf.idsLt r hr
        queueNodup := hwf.queueNodup
        queueRunnable := by
          intro x hx
          obtain ⟨r, hr, hrid, hrst⟩ := hwf.queueRunnable x hx
          refine ⟨if r.id == sid then
                    { r with caps := rec.caps.filter fun c => !dropList.contains c } else r,
            List.mem_map.mpr ⟨r, hr, rfl⟩, ?_, ?_⟩
          · split <;> exact hrid
          · split <;> exact hrst
        coreExcl :=
          { coreLt := by
              intro r' hr' c hc
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
              split at hc
              · exact hwf.coreExcl.coreLt r hr c hc
              · exact hwf.coreExcl.coreLt r hr c hc
            uniquePerCore := by
              intro r₁' hr₁' r₂' hr₂' c hc₁ hc₂
              obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hr₁'
              obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hr₂'
              have hst₁ : r₁.state = .running c := by split at hc₁ <;> exact hc₁
              have hst₂ : r₂.state = .running c := by split at hc₂ <;> exact hc₂
              have heq := hwf.coreExcl.uniquePerCore r₁ hr₁ r₂ hr₂ c hst₁ hst₂
              have hid₁ : (if r₁.id == sid then
                { r₁ with caps := rec.caps.filter fun c => !dropList.contains c } else r₁).id = r₁.id := by
                split <;> rfl
              have hid₂ : (if r₂.id == sid then
                { r₂ with caps := rec.caps.filter fun c => !dropList.contains c } else r₂).id = r₂.id := by
                split <;> rfl
              rw [hid₁, hid₂]; exact heq }
        fuelPos := by
          intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
          split <;> exact hwf.fuelPos r hr }
    · intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      exact ⟨r, hr, by split <;> rfl, by split <;> rfl⟩

theorem dispatch_wellFormed {sc sc' : SchedState} {core : CoreId} {sid : SipId}
    (hwf : sc.WellFormed) (h : sc.dispatch core = some (sid, sc')) :
    sc'.WellFormed ∧
    (∀ r ∈ sc'.sips, ∃ r₀ ∈ sc.sips, r₀.id = r.id ∧ r₀.codeId = r.codeId) := by
  unfold SchedState.dispatch at h
  split at h; · cases h
  rename_i hcoreOk
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hcoreOk
  obtain ⟨hcoreLt, hcoreIdle⟩ := hcoreOk
  have hnotBusy : ∀ r ∈ sc.sips, r.state ≠ .running core := by
    intro r hr hrun
    have hany : sc.coreBusy core = true :=
      List.any_eq_true.mpr ⟨r, hr, by simp [hrun]⟩
    exact hcoreIdle hany
  cases hq : sc.runQueue with
  | nil => rw [hq] at h; cases h
  | cons sid₀ rest =>
    rw [hq] at h; dsimp only at h
    cases hf : sc.findSip? sid₀ with
    | none => rw [hf] at h; cases h
    | some rec =>
      rw [hf] at h; dsimp only at h
      split at h
      · cases h
        have hqNodup := hwf.queueNodup
        rw [hq, List.nodup_cons] at hqNodup
        refine ⟨?_, ?_⟩
        · exact
          { idsNodup := nodup_map_map hwf.idsNodup (fun r _ => by split <;> rfl)
            idsLt := by
              intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
              split <;> exact hwf.idsLt r hr
            queueNodup := hqNodup.2
            queueRunnable := by
              intro x hx
              obtain ⟨r, hr, hrid, hst⟩ := hwf.queueRunnable x (by rw [hq]; exact List.mem_cons_of_mem _ hx)
              have hne : r.id ≠ sid := by
                intro hEq; rw [hrid] at hEq; subst hEq; exact hqNodup.1 hx
              exact ⟨r, List.mem_map.mpr ⟨r, hr, by simp [beq_false_of_ne hne]⟩, hrid, hst⟩
            coreExcl :=
              { coreLt := by
                  intro r' hr' c hc
                  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
                  by_cases heq : r.id = sid
                  · simp only [heq, beq_self_eq_true, ↓reduceIte] at hc; cases hc; exact hcoreLt
                  · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hc
                    exact hwf.coreExcl.coreLt r hr c hc
                uniquePerCore := by
                  intro r₁' hr₁' r₂' hr₂' c hc₁ hc₂
                  obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hr₁'
                  obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hr₂'
                  by_cases h1 : r₁.id = sid <;> by_cases h2 : r₂.id = sid
                  · simp [h1, h2]
                  · simp only [h1, beq_self_eq_true, ↓reduceIte] at hc₁
                    simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at hc₂
                    cases hc₁
                    exact False.elim (hnotBusy r₂ hr₂ hc₂)
                  · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hc₁
                    simp only [h2, beq_self_eq_true, ↓reduceIte] at hc₂
                    cases hc₂
                    exact False.elim (hnotBusy r₁ hr₁ hc₁)
                  · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hc₁ ⊢
                    simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at hc₂ ⊢
                    exact hwf.coreExcl.uniquePerCore r₁ hr₁ r₂ hr₂ c hc₁ hc₂ }
            fuelPos := by
              intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
              split <;> exact hwf.fuelPos r hr }
        · intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
          exact ⟨r, hr, by split <;> rfl, by split <;> rfl⟩
      · cases h

theorem yieldFuel_wellFormed {sc sc' : SchedState} {core : CoreId} {sid : SipId}
    (hwf : sc.WellFormed) (h : sc.yieldFuel core sid = some sc') :
    sc'.WellFormed ∧
    (∀ r ∈ sc'.sips, ∃ r₀ ∈ sc.sips, r₀.id = r.id ∧ r₀.codeId = r.codeId) := by
  unfold SchedState.yieldFuel at h
  cases hf : sc.findSip? sid with
  | none => rw [hf] at h; cases h
  | some rec =>
    rw [hf] at h; dsimp only at h
    split at h
    · cases h
      obtain ⟨hrecMem, hrecId⟩ := mem_of_find?_eq_some hf
      simp only [beq_iff_eq] at hrecId
      refine ⟨?_, ?_⟩
      · exact
        { idsNodup := nodup_map_map hwf.idsNodup (fun r _ => by split <;> rfl)
          idsLt := by
            intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
            split <;> exact hwf.idsLt r hr
          queueNodup := pushRunnable_nodup (removeFromQueue_nodup hwf.queueNodup sid) sid
          queueRunnable := by
            intro x hx
            rcases (mem_pushRunnable_iff _ _ _).mp hx with hrem | rfl
            · obtain ⟨hxq, hxne⟩ := (mem_removeFromQueue_iff _ _ _).mp hrem
              obtain ⟨r, hr, hrid, hst⟩ := hwf.queueRunnable x hxq
              have hne : r.id ≠ sid := by rw [hrid]; exact hxne
              exact ⟨r, List.mem_map.mpr ⟨r, hr, by simp [beq_false_of_ne hne]⟩, hrid, hst⟩
            · exact ⟨{ rec with state := .runnable, fuelRemaining := rec.fuelBudget },
                List.mem_map.mpr ⟨rec, hrecMem, by simp [hrecId]⟩, hrecId, rfl⟩
          coreExcl :=
            { coreLt := by
                intro r' hr' c hc
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
                by_cases heq : r.id = sid
                · simp [heq] at hc
                · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hc
                  exact hwf.coreExcl.coreLt r hr c hc
              uniquePerCore := by
                intro r₁' hr₁' r₂' hr₂' c hc₁ hc₂
                obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hr₁'
                obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hr₂'
                by_cases h1 : r₁.id = sid
                · simp [h1] at hc₁
                · by_cases h2 : r₂.id = sid
                  · simp [h2] at hc₂
                  · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hc₁ ⊢
                    simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at hc₂ ⊢
                    exact hwf.coreExcl.uniquePerCore r₁ hr₁ r₂ hr₂ c hc₁ hc₂ }
          fuelPos := by
            intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
            split <;> exact hwf.fuelPos r hr }
      · intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
        exact ⟨r, hr, by split <;> rfl, by split <;> rfl⟩
    · cases h

theorem blockRecv_wellFormed {sc sc' : SchedState} {sid : SipId} {cid : ChanId}
    (hwf : sc.WellFormed) (h : sc.blockRecv sid cid = some sc') :
    sc'.WellFormed ∧
    (∀ r ∈ sc'.sips, ∃ r₀ ∈ sc.sips, r₀.id = r.id ∧ r₀.codeId = r.codeId) := by
  unfold SchedState.blockRecv at h
  cases hf : sc.findSip? sid with
  | none => rw [hf] at h; cases h
  | some rec =>
    rw [hf] at h; dsimp only at h
    cases hst : rec.state with
    | running c =>
      rw [hst] at h; dsimp only at h; cases h
      refine ⟨?_, ?_⟩
      · exact
        { idsNodup := nodup_map_map hwf.idsNodup (fun r _ => by split <;> rfl)
          idsLt := by
            intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
            split <;> exact hwf.idsLt r hr
          queueNodup := removeFromQueue_nodup hwf.queueNodup sid
          queueRunnable := by
            intro x hx
            obtain ⟨hxq, hxne⟩ := (mem_removeFromQueue_iff _ _ _).mp hx
            obtain ⟨r, hr, hrid, hrst⟩ := hwf.queueRunnable x hxq
            have hne : r.id ≠ sid := by rw [hrid]; exact hxne
            exact ⟨r, List.mem_map.mpr ⟨r, hr, by simp [beq_false_of_ne hne]⟩, hrid, hrst⟩
          coreExcl :=
            { coreLt := by
                intro r' hr' c' hc'
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
                by_cases heq : r.id = sid
                · simp [heq] at hc'
                · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hc'
                  exact hwf.coreExcl.coreLt r hr c' hc'
              uniquePerCore := by
                intro r₁' hr₁' r₂' hr₂' c' hc₁ hc₂
                obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hr₁'
                obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hr₂'
                by_cases h1 : r₁.id = sid
                · simp [h1] at hc₁
                · by_cases h2 : r₂.id = sid
                  · simp [h2] at hc₂
                  · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hc₁ ⊢
                    simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at hc₂ ⊢
                    exact hwf.coreExcl.uniquePerCore r₁ hr₁ r₂ hr₂ c' hc₁ hc₂ }
          fuelPos := by
            intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
            split <;> exact hwf.fuelPos r hr }
      · intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
        exact ⟨r, hr, by split <;> rfl, by split <;> rfl⟩
    | runnable | blockedRecv _ | blockedRecvAny _ | blockedSend _ | exited _ | killed _ =>
      rw [hst] at h; cases h

theorem blockRecvAny_wellFormed {sc sc' : SchedState} {sid : SipId} {cids : List ChanId}
    (hwf : sc.WellFormed) (h : sc.blockRecvAny sid cids = some sc') :
    sc'.WellFormed ∧
    (∀ r ∈ sc'.sips, ∃ r₀ ∈ sc.sips, r₀.id = r.id ∧ r₀.codeId = r.codeId) := by
  unfold SchedState.blockRecvAny at h
  cases hf : sc.findSip? sid with
  | none => rw [hf] at h; cases h
  | some rec =>
    rw [hf] at h; dsimp only at h
    cases hst : rec.state with
    | running c =>
      rw [hst] at h; cases h
      refine ⟨?_, ?_⟩
      · exact
        { idsNodup := nodup_map_map hwf.idsNodup (fun r _ => by split <;> rfl)
          idsLt := by
            intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
            split <;> exact hwf.idsLt r hr
          queueNodup := removeFromQueue_nodup hwf.queueNodup sid
          queueRunnable := by
            intro x hx
            obtain ⟨hxq, hne⟩ := (mem_removeFromQueue_iff _ _ _).mp hx
            obtain ⟨r, hr, hrid, hrst⟩ := hwf.queueRunnable x hxq
            have hne' : r.id ≠ sid := by rw [hrid]; exact hne
            refine ⟨r, List.mem_map.mpr ⟨r, hr, by simp [hne']⟩, hrid, hrst⟩
          coreExcl :=
            { coreLt := by
                intro r' hr' c' hc'
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
                by_cases heq : r.id = sid
                · simp [heq] at hc'
                · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hc'
                  exact hwf.coreExcl.coreLt r hr c' hc'
              uniquePerCore := by
                intro r₁' hr₁' r₂' hr₂' c' hc₁ hc₂
                obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hr₁'
                obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hr₂'
                by_cases h1 : r₁.id = sid
                · simp [h1] at hc₁
                · by_cases h2 : r₂.id = sid
                  · simp [h2] at hc₂
                  · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hc₁ ⊢
                    simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at hc₂ ⊢
                    exact hwf.coreExcl.uniquePerCore r₁ hr₁ r₂ hr₂ c' hc₁ hc₂ }
          fuelPos := by
            intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
            split <;> exact hwf.fuelPos r hr }
      · intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
        exact ⟨r, hr, by split <;> rfl, by split <;> rfl⟩
    | runnable | blockedRecv _ | blockedRecvAny _ | blockedSend _ | exited _ | killed _ =>
      rw [hst] at h; cases h

theorem wakeBlockedRecv_wellFormed (sc : SchedState) (sid : SipId) (cid : ChanId)
    (hwf : sc.WellFormed) :
    (sc.wakeBlockedRecv sid cid).WellFormed ∧
    (∀ r ∈ (sc.wakeBlockedRecv sid cid).sips, ∃ r₀ ∈ sc.sips, r₀.id = r.id ∧ r₀.codeId = r.codeId) := by
  unfold SchedState.wakeBlockedRecv
  cases hf : sc.findSip? sid with
  | none => exact ⟨hwf, fun r hr => ⟨r, hr, rfl, rfl⟩⟩
  | some rec =>
    dsimp only
    split
    · obtain ⟨hrecMem, hrecId⟩ := mem_of_find?_eq_some hf
      simp only [beq_iff_eq] at hrecId
      refine ⟨?_, ?_⟩
      · exact
        { idsNodup := nodup_map_map hwf.idsNodup (fun r _ => by split <;> rfl)
          idsLt := by
            intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
            split <;> exact hwf.idsLt r hr
          queueNodup := pushRunnable_nodup hwf.queueNodup sid
          queueRunnable := by
            intro x hx
            rcases (mem_pushRunnable_iff _ _ _).mp hx with hq | rfl
            · obtain ⟨r, hr, hrid, hrst⟩ := hwf.queueRunnable x hq
              refine ⟨if r.id == sid then { r with state := .runnable } else r,
                List.mem_map.mpr ⟨r, hr, rfl⟩, ?_, ?_⟩
              · split <;> exact hrid
              · split
                · rfl
                · exact hrst
            · exact ⟨{ rec with state := .runnable },
                List.mem_map.mpr ⟨rec, hrecMem, by simp [hrecId]⟩, hrecId, rfl⟩
          coreExcl :=
            { coreLt := by
                intro r' hr' c hc
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
                by_cases heq : r.id = sid
                · simp [heq] at hc
                · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hc
                  exact hwf.coreExcl.coreLt r hr c hc
              uniquePerCore := by
                intro r₁' hr₁' r₂' hr₂' c hc₁ hc₂
                obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hr₁'
                obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hr₂'
                by_cases h1 : r₁.id = sid
                · simp [h1] at hc₁
                · by_cases h2 : r₂.id = sid
                  · simp [h2] at hc₂
                  · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hc₁ ⊢
                    simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at hc₂ ⊢
                    exact hwf.coreExcl.uniquePerCore r₁ hr₁ r₂ hr₂ c hc₁ hc₂ }
          fuelPos := by
            intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
            split <;> exact hwf.fuelPos r hr }
      · intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
        exact ⟨r, hr, by split <;> rfl, by split <;> rfl⟩
    · exact ⟨hwf, fun r hr => ⟨r, hr, rfl, rfl⟩⟩

private theorem foldl_pushRunnable_nodup (xs : List SipId) :
    ∀ {q : List SipId}, q.Nodup → (xs.foldl SchedState.pushRunnable q).Nodup := by
  induction xs with
  | nil => intro q hq; exact hq
  | cons x xs ih =>
    intro q hq
    exact ih (pushRunnable_nodup hq x)

private theorem mem_foldl_pushRunnable_iff (xs : List SipId) :
    ∀ (q : List SipId) (y : SipId),
      y ∈ xs.foldl SchedState.pushRunnable q ↔ y ∈ q ∨ y ∈ xs := by
  induction xs with
  | nil => intro q y; simp
  | cons x xs ih =>
    intro q y
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih, mem_pushRunnable_iff]
    constructor
    · rintro ((hq | rfl) | hxs)
      · exact Or.inl hq
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hxs)
    · rintro (hq | (rfl | hxs))
      · exact Or.inl (Or.inl hq)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hxs

theorem wakeChannelClosed_wellFormed (sc : SchedState) (cid : ChanId) (hwf : sc.WellFormed) :
    (sc.wakeChannelClosed cid).WellFormed ∧
    (∀ r ∈ (sc.wakeChannelClosed cid).sips, ∃ r₀ ∈ sc.sips, r₀.id = r.id ∧ r₀.codeId = r.codeId) := by
  unfold SchedState.wakeChannelClosed
  refine ⟨?_, ?_⟩
  · exact
    { idsNodup := nodup_map_map hwf.idsNodup (fun r _ => by split <;> rfl)
      idsLt := by
        intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
        split <;> exact hwf.idsLt r hr
      queueNodup := foldl_pushRunnable_nodup _ hwf.queueNodup
      queueRunnable := by
        intro x hx
        rw [mem_foldl_pushRunnable_iff] at hx
        rcases hx with hq | hw
        · obtain ⟨r, hr, hrid, hrst⟩ := hwf.queueRunnable x hq
          refine ⟨if r.state.isBlockedOnChan cid
                    then { r with state := .runnable } else r,
            List.mem_map.mpr ⟨r, hr, rfl⟩, ?_, ?_⟩
          · split <;> exact hrid
          · split
            · rfl
            · exact hrst
        · obtain ⟨r, hrF, rfl⟩ := List.mem_map.mp hw
          obtain ⟨hr, hbl⟩ := List.mem_filter.mp hrF
          exact ⟨{ r with state := .runnable },
            List.mem_map.mpr ⟨r, hr, by simp [hbl]⟩, rfl, rfl⟩
      coreExcl :=
        { coreLt := by
            intro r' hr' c hc
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
            split at hc
            · cases hc
            · exact hwf.coreExcl.coreLt r hr c hc
          uniquePerCore := by
            intro r₁' hr₁' r₂' hr₂' c hc₁ hc₂
            obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hr₁'
            obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hr₂'
            by_cases h1 : r₁.state.isBlockedOnChan cid = true
            · simp [h1] at hc₁
            · have h1f : r₁.state.isBlockedOnChan cid = false := by
                cases hx : r₁.state.isBlockedOnChan cid <;> simp_all
              by_cases h2 : r₂.state.isBlockedOnChan cid = true
              · simp [h2] at hc₂
              · have h2f : r₂.state.isBlockedOnChan cid = false := by
                  cases hx : r₂.state.isBlockedOnChan cid <;> simp_all
                simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte] at hc₁ hc₂ ⊢
                exact hwf.coreExcl.uniquePerCore r₁ hr₁ r₂ hr₂ c hc₁ hc₂ }
      fuelPos := by
        intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
        split <;> exact hwf.fuelPos r hr }
  · intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    exact ⟨r, hr, by split <;> rfl, by split <;> rfl⟩

theorem terminateSip_wellFormed {sc sc' : SchedState} {sid : SipId} {fin : SipState}
    (hwf : sc.WellFormed) (h : sc.terminateSip sid fin = some sc') :
    sc'.WellFormed ∧
    (∀ r ∈ sc'.sips, ∃ r₀ ∈ sc.sips, r₀.id = r.id ∧ r₀.codeId = r.codeId) := by
  unfold SchedState.terminateSip at h
  split at h; · cases h
  rename_i hterm
  have hnotRun : ∀ c, fin ≠ .running c := by
    intro c heq; subst heq; simp [SipState.isTerminal] at hterm
  cases hf : sc.findSip? sid with
  | none => rw [hf] at h; cases h
  | some rec =>
    rw [hf] at h; dsimp only at h; cases h
    refine ⟨?_, ?_⟩
    · exact
      { idsNodup := nodup_map_map hwf.idsNodup (fun r _ => by split <;> rfl)
        idsLt := by
          intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
          split <;> exact hwf.idsLt r hr
        queueNodup := removeFromQueue_nodup hwf.queueNodup sid
        queueRunnable := by
          intro x hx
          obtain ⟨hxq, hxne⟩ := (mem_removeFromQueue_iff _ _ _).mp hx
          obtain ⟨r, hr, hrid, hrst⟩ := hwf.queueRunnable x hxq
          have hne : r.id ≠ sid := by rw [hrid]; exact hxne
          exact ⟨r, List.mem_map.mpr ⟨r, hr, by simp [beq_false_of_ne hne]⟩, hrid, hrst⟩
        coreExcl :=
          { coreLt := by
              intro r' hr' c hc
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
              by_cases heq : r.id = sid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at hc
                exact False.elim (hnotRun c hc)
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hc
                exact hwf.coreExcl.coreLt r hr c hc
            uniquePerCore := by
              intro r₁' hr₁' r₂' hr₂' c hc₁ hc₂
              obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hr₁'
              obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hr₂'
              by_cases h1 : r₁.id = sid
              · simp only [h1, beq_self_eq_true, ↓reduceIte] at hc₁
                exact False.elim (hnotRun c hc₁)
              · by_cases h2 : r₂.id = sid
                · simp only [h2, beq_self_eq_true, ↓reduceIte] at hc₂
                  exact False.elim (hnotRun c hc₂)
                · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hc₁ ⊢
                  simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at hc₂ ⊢
                  exact hwf.coreExcl.uniquePerCore r₁ hr₁ r₂ hr₂ c hc₁ hc₂ }
        fuelPos := by
          intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
          split <;> exact hwf.fuelPos r hr }
    · intro r' hr'; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      exact ⟨r, hr, by split <;> rfl, by split <;> rfl⟩

/-! ## 5. Helper Lemmas for `terminateAndReclaim` Cross-Layer Coherence -/

private theorem foldl_wakeChannelClosed_wellFormed (cids : List ChanId) :
    ∀ {sc : SchedState}, sc.WellFormed →
      (cids.foldl SchedState.wakeChannelClosed sc).WellFormed ∧
      (∀ r ∈ (cids.foldl SchedState.wakeChannelClosed sc).sips,
        ∃ r₀ ∈ sc.sips, r₀.id = r.id ∧ r₀.codeId = r.codeId) := by
  induction cids with
  | nil => intro sc hwf; exact ⟨hwf, fun r hr => ⟨r, hr, rfl, rfl⟩⟩
  | cons cid rest ih =>
    intro sc hwf
    obtain ⟨hw1, hcode1⟩ := wakeChannelClosed_wellFormed sc cid hwf
    obtain ⟨hw2, hcode2⟩ := ih hw1
    refine ⟨hw2, fun r hr => ?_⟩
    obtain ⟨r₁, hr₁, hid1, hc1⟩ := hcode2 r hr
    obtain ⟨r₀, hr₀, hid0, hc0⟩ := hcode1 r₁ hr₁
    exact ⟨r₀, hr₀, hid0.trans hid1, hc0.trans hc1⟩

private theorem reclaimChannel_props {pool : MemPool} (hwf : pool.WellFormed) (cid : ChanId) :
    let pool' := pool.reclaimChannel cid
    pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length ∧
    (∀ s ∈ pool.slabs, s.owner ≠ .inTransit cid → (∀ aid, s.owner ≠ .frozenArena aid) →
      s ∈ pool'.slabs) ∧
    (∀ a' ∈ pool'.arenas, ∃ a ∈ pool.arenas,
      a'.id = a.id ∧ a'.typeAddr = a.typeAddr ∧
      a'.refs = a.refs.filter (fun r => r != .inChannel cid)) ∧
    (∀ a ∈ pool.arenas, (a.refs.filter (fun r => r != .inChannel cid)) ≠ [] →
      ∃ a' ∈ pool'.arenas, a'.id = a.id ∧ a'.typeAddr = a.typeAddr ∧
        a'.refs = a.refs.filter (fun r => r != .inChannel cid)) := by
  obtain ⟨hw', hlen⟩ := reclaimChannel_wellFormed hwf cid
  refine ⟨hw', hlen, ?_, ?_, ?_⟩
  · intro s hs hnotTr hnotFr
    have h1 : s ∈ pool.slabs.map (fun s =>
        if s.owner == .inTransit cid then { s with owner := .free, usedCells := 0 } else s) :=
      List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hnotTr]⟩
    refine List.mem_map.mpr ⟨s, h1, ?_⟩
    cases hso : s.owner with
    | frozenArena aid => exact False.elim (hnotFr aid hso)
    | free | sipPrivate _ _ | inTransit _ | netDma _ _ _ | gpuDma _ _ _ => rfl
  · intro a' ha'
    obtain ⟨haU, _⟩ := List.mem_filter.mp ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp haU
    exact ⟨a, ha, rfl, rfl, rfl⟩
  · intro a ha hne
    refine ⟨{ a with refs := a.refs.filter fun r => r != .inChannel cid }, ?_, rfl, rfl, rfl⟩
    have hnotEmpty : (a.refs.filter fun r => r != .inChannel cid).isEmpty = false :=
      (isEmpty_eq_false_iff_ne_nil _).mpr hne
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a, ha, rfl⟩, by simp [hnotEmpty]⟩

private theorem reclaimSip_props {pool : MemPool} (hwf : pool.WellFormed) (sip : SipId) :
    let pool' := pool.reclaimSip sip
    pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length ∧
    (∀ s ∈ pool'.slabs, s.writableBy sip = false) ∧
    (∀ a ∈ pool'.arenas, .sip sip ∉ a.refs) ∧
    (∀ s ∈ pool.slabs, s.writableBy sip = false → (∀ aid, s.owner ≠ .frozenArena aid) →
      s ∈ pool'.slabs) ∧
    (∀ a' ∈ pool'.arenas, ∃ a ∈ pool.arenas,
      a'.id = a.id ∧ a'.typeAddr = a.typeAddr ∧
      a'.refs = a.refs.filter (fun r => r != .sip sip)) ∧
    (∀ a ∈ pool.arenas, (a.refs.filter (fun r => r != .sip sip)) ≠ [] →
      ∃ a' ∈ pool'.arenas, a'.id = a.id ∧ a'.typeAddr = a.typeAddr ∧
        a'.refs = a.refs.filter (fun r => r != .sip sip)) := by
  obtain ⟨hw', hlen⟩ := reclaimSip_wellFormed hwf sip
  refine ⟨hw', hlen, ?_, ?_, ?_, ?_, ?_⟩
  · intro s₂ hs₂
    obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hs₂
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs₁
    by_cases hwr : s.writableBy sip = true
    · rw [hwr]; rfl
    · have hwfF : s.writableBy sip = false := by cases hx : s.writableBy sip <;> simp_all
      simp only [hwfF, Bool.false_eq_true, ↓reduceIte]
      cases hso : s.owner with
      | frozenArena aid =>
        dsimp only
        split
        · simp [Slab.writableBy]
        · exact hwfF
      | free | sipPrivate _ _ | inTransit _ | netDma _ _ _ | gpuDma _ _ _ =>
        dsimp only; exact hwfF
  · intro a ha hm
    obtain ⟨haU, _⟩ := List.mem_filter.mp ha
    obtain ⟨a₀, _, rfl⟩ := List.mem_map.mp haU
    have hfilt := (List.mem_filter.mp hm).2
    simp at hfilt
  · intro s hs hnw hnotFr
    have h1 : s ∈ pool.slabs.map (fun s =>
        if s.writableBy sip then { s with owner := .free, usedCells := 0 } else s) :=
      List.mem_map.mpr ⟨s, hs, by simp [hnw]⟩
    refine List.mem_map.mpr ⟨s, h1, ?_⟩
    cases hso : s.owner with
    | frozenArena aid => exact False.elim (hnotFr aid hso)
    | free | sipPrivate _ _ | inTransit _ | netDma _ _ _ | gpuDma _ _ _ => rfl
  · intro a' ha'
    obtain ⟨haU, _⟩ := List.mem_filter.mp ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp haU
    exact ⟨a, ha, rfl, rfl, rfl⟩
  · intro a ha hne
    refine ⟨{ a with refs := a.refs.filter fun r => r != .sip sip }, ?_, rfl, rfl, rfl⟩
    have hnotEmpty : (a.refs.filter fun r => r != .sip sip).isEmpty = false :=
      (isEmpty_eq_false_iff_ne_nil _).mpr hne
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a, ha, rfl⟩, by simp [hnotEmpty]⟩

private theorem foldl_reclaimChannel_props (cids : List ChanId) :
    ∀ {pool : MemPool}, pool.WellFormed →
      let pool' := cids.foldl MemPool.reclaimChannel pool
      pool'.WellFormed ∧ pool'.slabs.length = pool.slabs.length ∧
      (∀ s ∈ pool.slabs, (∀ cid ∈ cids, s.owner ≠ .inTransit cid) →
        (∀ aid, s.owner ≠ .frozenArena aid) → s ∈ pool'.slabs) ∧
      (∀ a' ∈ pool'.arenas, ∃ a ∈ pool.arenas,
        a'.id = a.id ∧ a'.typeAddr = a.typeAddr ∧
        (∀ cid, cid ∉ cids → countOf (.inChannel cid) a'.refs = countOf (.inChannel cid) a.refs) ∧
        (∀ cid, cid ∈ cids → countOf (.inChannel cid) a'.refs = 0) ∧
        (∀ cid, .inChannel cid ∈ a'.refs → .inChannel cid ∈ a.refs)) ∧
      (∀ a ∈ pool.arenas, (∃ cid, cid ∉ cids ∧ .inChannel cid ∈ a.refs) →
        ∃ a' ∈ pool'.arenas, a'.id = a.id ∧ a'.typeAddr = a.typeAddr) := by
  induction cids with
  | nil =>
    intro pool hwf
    refine ⟨hwf, rfl, fun s hs _ _ => hs,
      fun a ha => ⟨a, ha, rfl, rfl, fun _ _ => rfl, fun _ h => (by cases h), fun _ h => h⟩,
      fun a ha _ => ⟨a, ha, rfl, rfl⟩⟩
  | cons cid rest ih =>
    intro pool hwf
    obtain ⟨hw1, hlen1, hkeep1, hmap1, hex1⟩ := reclaimChannel_props hwf cid
    obtain ⟨hw2, hlen2, hkeep2, hmap2, hex2⟩ := ih hw1
    refine ⟨hw2, hlen2.trans hlen1, ?_, ?_, ?_⟩
    · intro s hs hnotTr hnotFr
      have hs1 := hkeep1 s hs (hnotTr cid List.mem_cons_self) hnotFr
      exact hkeep2 s hs1 (fun c hc => hnotTr c (List.mem_cons_of_mem _ hc)) hnotFr
    · intro a' ha'
      obtain ⟨a₁, ha₁, hid2, hta2, hcntOut2, hcntIn2, hmem2⟩ := hmap2 a' ha'
      obtain ⟨a₀, ha₀, hid1, hta1, href1⟩ := hmap1 a₁ ha₁
      refine ⟨a₀, ha₀, hid2.trans hid1, hta2.trans hta1, ?_, ?_, ?_⟩
      · intro c hc
        have hcne : c ≠ cid := fun hEq => hc (by subst hEq; exact List.mem_cons_self)
        have hcr : c ∉ rest := fun h => hc (List.mem_cons_of_mem _ h)
        rw [hcntOut2 c hcr, href1]
        exact countOf_filter_ne (fun hEq => hcne (by cases hEq; rfl)) a₀.refs
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hcr
        · by_cases hcr' : c ∈ rest
          · exact hcntIn2 c hcr'
          · rw [hcntOut2 c hcr', href1]
            exact countOf_filter_eq (.inChannel c) a₀.refs
        · exact hcntIn2 c hcr
      · intro c hc
        have hm1 := hmem2 c hc
        rw [href1] at hm1
        exact (List.mem_filter.mp hm1).1
    · rintro a₀ ha₀ ⟨c, hcNot, hcIn⟩
      have hcne : c ≠ cid := fun hEq => hcNot (by subst hEq; exact List.mem_cons_self)
      have hcr : c ∉ rest := fun h => hcNot (List.mem_cons_of_mem _ h)
      have hIn1 : .inChannel c ∈ a₀.refs.filter (fun r => r != .inChannel cid) :=
        List.mem_filter.mpr ⟨hcIn, by simp [bne, beq_false_of_ne (show ArenaRef.inChannel c ≠ .inChannel cid from fun h => hcne (by cases h; rfl))]⟩
      have hne1 : a₀.refs.filter (fun r => r != .inChannel cid) ≠ [] := by
        intro hnil; rw [hnil] at hIn1; cases hIn1
      obtain ⟨a₁, ha₁, hid1, hta1, href1⟩ := hex1 a₀ ha₀ hne1
      obtain ⟨a', ha', hid2, hta2⟩ := hex2 a₁ ha₁ ⟨c, hcr, by rw [href1]; exact hIn1⟩
      exact ⟨a', ha', hid2.trans hid1, hta2.trans hta1⟩

private theorem reclaimNetIfHolder_props {mem2 : MemPool} {netHolder : Option SipId}
    {sip : SipId} {isLive : SipId → Bool} (hmem2 : mem2.WellFormed)
    (hnoNetIfNone : netHolder = none → ∀ s ∈ mem2.slabs, ∀ o c r, s.owner ≠ .netDma o c r) :
    let isNet := netHolder == some sip
    let mem3 := if isNet then mem2.reclaimNetDma isLive else mem2
    let net' := if isNet then none else netHolder
    mem3.WellFormed ∧
    mem3.slabs.length = mem2.slabs.length ∧
    mem3.arenas = mem2.arenas ∧
    (∀ s ∈ mem2.slabs, (∀ o c r, s.owner ≠ .netDma o c r) → s ∈ mem3.slabs) ∧
    (net' = none → ∀ s ∈ mem3.slabs, ∀ o c r, s.owner ≠ .netDma o c r) ∧
    ((∀ s ∈ mem2.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j) →
      ∀ s ∈ mem3.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j) := by
  intro isNet mem3 net'
  by_cases hn : isNet = true
  · obtain ⟨hw3, hl3, ha3, hno3, hk3⟩ := reclaimNetDma_wellFormed hmem2 isLive
    simp only [mem3, net', hn, ↓reduceIte]
    exact ⟨hw3, hl3, ha3, hk3, fun _ => hno3, fun hnoG => reclaimNetDma_noGpuDma isLive hnoG⟩
  · have hnf : isNet = false := by cases hx : isNet <;> simp_all
    dsimp only [mem3, net']
    rw [hnf]
    exact ⟨hmem2, rfl, rfl, fun s hs _ => hs, hnoNetIfNone, fun hnoG => hnoG⟩

private theorem reclaimGpuIfHolder_props {mem3 : MemPool} {gpuHolder : Option SipId}
    {sip : SipId} (hmem3 : mem3.WellFormed)
    (hnoGpuIfNone : gpuHolder = none → ∀ s ∈ mem3.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j) :
    let isGpu := gpuHolder == some sip
    let mem4 := if isGpu then mem3.reclaimAllGpuDma else mem3
    let gpu' := if isGpu then none else gpuHolder
    mem4.WellFormed ∧
    mem4.slabs.length = mem3.slabs.length ∧
    mem4.arenas = mem3.arenas ∧
    (∀ s ∈ mem3.slabs, (∀ o c j, s.owner ≠ .gpuDma o c j) → s ∈ mem4.slabs) ∧
    (gpu' = none → ∀ s ∈ mem4.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j) ∧
    ((∀ s ∈ mem3.slabs, ∀ o c r, s.owner ≠ .netDma o c r) →
      ∀ s ∈ mem4.slabs, ∀ o c r, s.owner ≠ .netDma o c r) := by
  intro isGpu mem4 gpu'
  by_cases hg : isGpu = true
  · obtain ⟨hw4, hlen4, harenas4, hno4, hkeep4⟩ := reclaimAllGpuDma_wellFormed hmem3
    simp only [mem4, gpu', hg, ↓reduceIte]
    exact ⟨hw4, hlen4, harenas4, hkeep4, fun _ => hno4, fun hnoN => reclaimAllGpuDma_noNetDma hnoN⟩
  · have hgf : isGpu = false := by cases hx : isGpu <;> simp_all
    dsimp only [mem4, gpu']
    rw [hgf]
    exact ⟨hmem3, rfl, rfl, fun s hs _ => hs, hnoGpuIfNone, fun hnoN => hnoN⟩

private theorem terminateAndReclaim_wellFormed {st st' : MonitorState} {sip : SipId}
    {fin : SipState} {resp : MonitorResp}
    (hwf : st.WellFormed) (hterm : st.terminateAndReclaim sip fin = (st', resp)) :
    st'.WellFormed ∧ st'.mem.slabs.length = st.mem.slabs.length := by
  unfold MonitorState.terminateAndReclaim at hterm
  cases ht : st.sched.terminateSip sip fin with
  | none => rw [ht] at hterm; dsimp only at hterm; cases hterm; exact ⟨hwf, rfl⟩
  | some sched1 =>
    rw [ht] at hterm; dsimp only at hterm; cases hterm
    obtain ⟨hsc1, hcode1⟩ := terminateSip_wellFormed hwf.schedOk ht
    obtain ⟨hsc2, hcode2⟩ := foldl_wakeChannelClosed_wellFormed _ hsc1
    have hipc' := closeSipChannels_wellTyped st.ipc sip hwf.ipcOk
    let closedCids := (st.ipc.closeSipChannels sip).1
    let sched2 := closedCids.foldl SchedState.wakeChannelClosed sched1
    let mem1 := closedCids.foldl MemPool.reclaimChannel st.mem
    let mem2 := mem1.reclaimSip sip
    let isLiveFn : SipId → Bool := fun o =>
      match sched2.findSip? o with
      | some r => !r.state.isTerminal
      | none => false
    let mem3 := if (st.netHolder == some sip) then mem2.reclaimNetDma isLiveFn else mem2
    let mem4 := if (st.gpuHolder == some sip) then mem3.reclaimAllGpuDma else mem3
    obtain ⟨hmem1, hlen1, hkeep1, hmap1, hex1⟩ :=
      foldl_reclaimChannel_props closedCids hwf.memOk
    obtain ⟨hmem2, hlen2, _, _, hkeep2, hmap2, hex2⟩ := reclaimSip_props hmem1 sip
    have hnoNet2 : st.netHolder = none →
        ∀ s ∈ mem2.slabs, ∀ o c r, s.owner ≠ .netDma o c r :=
      fun hnone => reclaimSip_noNetDma
        (foldl_reclaimChannel_noNetDma closedCids (hwf.netDmaRequiresHolder hnone))
    have hnoGpu2 : st.gpuHolder = none →
        ∀ s ∈ mem2.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j :=
      fun hnone => reclaimSip_noGpuDma sip
        (foldl_reclaimChannel_noGpuDma closedCids (hwf.gpuDmaRequiresHolder hnone))
    obtain ⟨hmem3, hlen3, harenas3, hkeep3, hnetReq3, hnetPresGpu3⟩ :=
      reclaimNetIfHolder_props (netHolder := st.netHolder) (sip := sip) (isLive := isLiveFn)
        hmem2 hnoNet2
    have hnoGpu3 : st.gpuHolder = none →
        ∀ s ∈ mem3.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j :=
      fun hnone => hnetPresGpu3 (hnoGpu2 hnone)
    obtain ⟨hmem4, hlen4, harenas4, hkeep4, hgpuReq4, hgpuPresNet4⟩ :=
      reclaimGpuIfHolder_props (gpuHolder := st.gpuHolder) (sip := sip) hmem3 hnoGpu3
    have hcidMem : ∀ c ∈ st.ipc.channels,
        (c.sender == sip || c.receiver == sip) = true ↔ c.id ∈ closedCids := by
      intro c hc
      simp only [closedCids, ChannelTable.closeSipChannels, List.mem_map, List.mem_filter]
      constructor
      · intro hcond; exact ⟨c, ⟨hc, hcond⟩, rfl⟩
      · rintro ⟨c₀, ⟨hc₀, hcond₀⟩, hEq⟩
        rw [findChan_unique hwf.ipcOk hc hc₀ hEq.symm]; exact hcond₀
    have hwfOf : ∀ (mFinal : MemPool) (fs' net' gpu' : Option SipId),
        mFinal.WellFormed →
        mFinal.slabs.length = mem2.slabs.length →
        mFinal.arenas = mem2.arenas →
        (∀ s ∈ mem2.slabs, (∀ o c r, s.owner ≠ .netDma o c r) →
          (∀ o c j, s.owner ≠ .gpuDma o c j) → s ∈ mFinal.slabs) →
        (net' = none → ∀ s ∈ mFinal.slabs, ∀ o c r, s.owner ≠ .netDma o c r) →
        (gpu' = none → ∀ s ∈ mFinal.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j) →
        ({ st with sched := sched2, mem := mFinal, ipc := (st.ipc.closeSipChannels sip).2,
                   fsMountHolder := fs', netHolder := net', gpuHolder := gpu',
                   resCaps := st.resCaps.reclaimSipResources sip } :
          MonitorState).WellFormed ∧
        mFinal.slabs.length = st.mem.slabs.length := by
      intro mFinal fs' net' gpu' hmWf hmLen hmArenas hmKeep hnetReq hgpuReq
      refine ⟨?_, hmLen.trans (hlen2.trans hlen1)⟩
      exact
        { codeIdsNodup := hwf.codeIdsNodup
          codeHashesNodup := hwf.codeHashesNodup
          codeIdsLt := hwf.codeIdsLt
          codeAdmitted := hwf.codeAdmitted
          sipCodeAdmitted := by
            intro r hr
            obtain ⟨r₁, hr₁, _, hEq2⟩ := hcode2 r hr
            obtain ⟨r₀, hr₀, _, hEq1⟩ := hcode1 r₁ hr₁
            rw [← hEq2, ← hEq1]; exact hwf.sipCodeAdmitted r₀ hr₀
          schedOk := hsc2
          memOk := hmWf
          ipcOk := hipc'
          ownedInTransit := by
            intro c' hc' sid off ta hp
            obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
            by_cases hcl : (c.sender == sip || c.receiver == sip) = true
            · simp [hcl] at hp
            · have hclf : (c.sender == sip || c.receiver == sip) = false :=
                Bool.eq_false_iff.mpr hcl
              simp only [hclf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
              obtain ⟨⟨s, hsM, hsid, ho⟩, hcnt⟩ := hwf.ownedInTransit c hcM sid off ta hp
              have hnotClosed : c.id ∉ closedCids := by
                intro hm; rw [← hcidMem c hcM] at hm; rw [hm] at hclf; cases hclf
              have hnotTr : ∀ cid ∈ closedCids, s.owner ≠ .inTransit cid := by
                intro cid hcid hEq; rw [ho] at hEq; cases hEq; exact hnotClosed hcid
              have hnotFr : ∀ aid, s.owner ≠ .frozenArena aid := by
                rw [ho]; intro aid hEq; cases hEq
              have hnotNet : ∀ o c' r', s.owner ≠ .netDma o c' r' := by
                rw [ho]; intro o c' r' hEq; cases hEq
              have hnotGpu : ∀ o c' j, s.owner ≠ .gpuDma o c' j := by
                rw [ho]; intro o c' j hEq; cases hEq
              have hs1 := hkeep1 s hsM hnotTr hnotFr
              have hnw := MemPool.Slab.inTransit_not_writable ho sip
              exact ⟨⟨s, hmKeep s (hkeep2 s hs1 hnw hnotFr) hnotNet hnotGpu, hsid, ho⟩, hcnt⟩
          frozenInQueueLive := by
            intro c' hc' aid off ta hp
            dsimp only
            rw [hmArenas]
            obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
            by_cases hcl : (c.sender == sip || c.receiver == sip) = true
            · simp [hcl] at hp
            · have hclf : (c.sender == sip || c.receiver == sip) = false :=
                Bool.eq_false_iff.mpr hcl
              simp only [hclf, Bool.false_eq_true, ↓reduceIte] at hp
              have hnotClosed : c.id ∉ closedCids := by
                intro hm; rw [← hcidMem c hcM] at hm; rw [hm] at hclf; cases hclf
              obtain ⟨a₀, ha₀, ha₀id, hta⟩ := hwf.frozenInQueueLive c hcM aid off ta hp
              have hpos : 0 < MonitorState.queuedFrozenCount c a₀.id :=
                (queuedFrozenCount_pos_iff c a₀.id).mpr ⟨off, ta, by rw [ha₀id]; exact hp⟩
              have hbal := hwf.arenaChanRefBalance a₀ ha₀ c hcM
              rw [← hbal] at hpos
              have hin0 : .inChannel c.id ∈ a₀.refs := (countOf_pos_iff_mem _ _).mp hpos
              obtain ⟨a₁, ha₁, hid1, hta1⟩ := hex1 a₀ ha₀ ⟨c.id, hnotClosed, hin0⟩
              obtain ⟨a₀', ha₀', hid1', _, hcntOut1, _, _⟩ := hmap1 a₁ ha₁
              have haeq := findArena_unique hwf.memOk ha₀' ha₀ (hid1'.symm.trans hid1)
              subst haeq
              have hcnt1 : 0 < countOf (.inChannel c.id) a₁.refs := by
                rw [hcntOut1 c.id hnotClosed]; exact hpos
              have hin1 : .inChannel c.id ∈ a₁.refs := (countOf_pos_iff_mem _ _).mp hcnt1
              have hin2 : .inChannel c.id ∈ a₁.refs.filter (fun r => r != .sip sip) :=
                List.mem_filter.mpr ⟨hin1, by simp⟩
              have hne2 : a₁.refs.filter (fun r => r != .sip sip) ≠ [] := by
                intro hnil; rw [hnil] at hin2; cases hin2
              obtain ⟨a₂, ha₂, hid2, hta2, _⟩ := hex2 a₁ ha₁ hne2
              exact ⟨a₂, ha₂, hid2.trans (hid1.trans ha₀id), hta2.trans (hta1.trans hta)⟩
          arenaChanRefBalance := by
            intro a₂ ha₂ c' hc'
            dsimp only at ha₂
            rw [hmArenas] at ha₂
            obtain ⟨a₁, ha₁, hid2, _, href2⟩ := hmap2 a₂ ha₂
            obtain ⟨a₀, ha₀, hid1, _, hcntOut1, hcntIn1, _⟩ := hmap1 a₁ ha₁
            obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
            rw [href2, countOf_filter_ne (by intro hEq; cases hEq), hid2, hid1]
            by_cases hcl : (c.sender == sip || c.receiver == sip) = true
            · simp only [hcl, ↓reduceIte]
              rw [queuedFrozenCount_empty _ _ rfl]
              exact hcntIn1 c.id ((hcidMem c hcM).mp hcl)
            · have hclf : (c.sender == sip || c.receiver == sip) = false :=
                Bool.eq_false_iff.mpr hcl
              simp only [hclf, Bool.false_eq_true, ↓reduceIte]
              have hnotClosed : c.id ∉ closedCids := by
                intro hm; rw [← hcidMem c hcM] at hm; rw [hm] at hclf; cases hclf
              rw [hcntOut1 c.id hnotClosed]
              exact hwf.arenaChanRefBalance a₀ ha₀ c hcM
          arenaChanRefExists := by
            intro a₂ ha₂ cid' hm
            dsimp only at ha₂
            rw [hmArenas] at ha₂
            obtain ⟨a₁, ha₁, _, _, href2⟩ := hmap2 a₂ ha₂
            obtain ⟨a₀, ha₀, _, _, _, _, hmem1⟩ := hmap1 a₁ ha₁
            rw [href2] at hm
            have hm1 := (List.mem_filter.mp hm).1
            have hm0 := hmem1 cid' hm1
            obtain ⟨c, hcM, hcid'⟩ := hwf.arenaChanRefExists a₀ ha₀ cid' hm0
            exact ⟨if c.sender == sip || c.receiver == sip
                     then { c with closed := true, senderClosed := true, queue := [] } else c,
              List.mem_map.mpr ⟨c, hcM, rfl⟩,
              by split <;> exact hcid'⟩
          netDmaRequiresHolder := hnetReq
          gpuDmaRequiresHolder := hgpuReq }
    exact hwfOf mem4
      (if st.fsMountHolder == some sip then none else st.fsMountHolder)
      (if st.netHolder == some sip then none else st.netHolder)
      (if st.gpuHolder == some sip then none else st.gpuHolder)
      hmem4 (hlen4.trans hlen3) (harenas4.trans harenas3)
      (fun s hs hnotNet hnotGpu => hkeep4 s (hkeep3 s hs hnotNet) hnotGpu)
      (fun hnone => hgpuPresNet4 (hnetReq3 hnone))
      hgpuReq4

private theorem exitAndReclaim_wellFormed {st st' : MonitorState} {sip : SipId}
    {code : UInt8} {resp : MonitorResp}
    (hwf : st.WellFormed) (hterm : st.exitAndReclaim sip code = (st', resp)) :
    st'.WellFormed ∧ st'.mem.slabs.length = st.mem.slabs.length := by
  unfold MonitorState.exitAndReclaim at hterm
  cases ht : st.sched.terminateSip sip (.exited code) with
  | none => rw [ht] at hterm; dsimp only at hterm; cases hterm; exact ⟨hwf, rfl⟩
  | some sched1 =>
    rw [ht] at hterm; dsimp only at hterm; cases hterm
    obtain ⟨hsc1, hcode1⟩ := terminateSip_wellFormed hwf.schedOk ht
    obtain ⟨hsc2, hcode2⟩ := foldl_wakeChannelClosed_wellFormed _ hsc1
    have hipc' := halfCloseSipChannels_wellTyped st.ipc sip hwf.ipcOk
    let closedCids := (st.ipc.halfCloseSipChannels sip).1
    let sched2 := closedCids.foldl SchedState.wakeChannelClosed sched1
    let mem1 := closedCids.foldl MemPool.reclaimChannel st.mem
    let mem2 := mem1.reclaimSip sip
    let isLiveFn : SipId → Bool := fun o =>
      match sched2.findSip? o with
      | some r => !r.state.isTerminal
      | none => false
    let mem3 := if (st.netHolder == some sip) then mem2.reclaimNetDma isLiveFn else mem2
    let mem4 := if (st.gpuHolder == some sip) then mem3.reclaimAllGpuDma else mem3
    obtain ⟨hmem1, hlen1, hkeep1, hmap1, hex1⟩ :=
      foldl_reclaimChannel_props closedCids hwf.memOk
    obtain ⟨hmem2, hlen2, _, _, hkeep2, hmap2, hex2⟩ := reclaimSip_props hmem1 sip
    have hnoNet2 : st.netHolder = none →
        ∀ s ∈ mem2.slabs, ∀ o c r, s.owner ≠ .netDma o c r :=
      fun hnone => reclaimSip_noNetDma
        (foldl_reclaimChannel_noNetDma closedCids (hwf.netDmaRequiresHolder hnone))
    have hnoGpu2 : st.gpuHolder = none →
        ∀ s ∈ mem2.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j :=
      fun hnone => reclaimSip_noGpuDma sip
        (foldl_reclaimChannel_noGpuDma closedCids (hwf.gpuDmaRequiresHolder hnone))
    obtain ⟨hmem3, hlen3, harenas3, hkeep3, hnetReq3, hnetPresGpu3⟩ :=
      reclaimNetIfHolder_props (netHolder := st.netHolder) (sip := sip) (isLive := isLiveFn)
        hmem2 hnoNet2
    have hnoGpu3 : st.gpuHolder = none →
        ∀ s ∈ mem3.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j :=
      fun hnone => hnetPresGpu3 (hnoGpu2 hnone)
    obtain ⟨hmem4, hlen4, harenas4, hkeep4, hgpuReq4, hgpuPresNet4⟩ :=
      reclaimGpuIfHolder_props (gpuHolder := st.gpuHolder) (sip := sip) hmem3 hnoGpu3
    have hcidMem : ∀ c ∈ st.ipc.channels,
        (c.receiver == sip || (c.sender == sip && c.queue.isEmpty)) = true ↔ c.id ∈ closedCids := by
      intro c hc
      simp only [closedCids, ChannelTable.halfCloseSipChannels, List.mem_map, List.mem_filter]
      constructor
      · intro hcond; exact ⟨c, ⟨hc, hcond⟩, rfl⟩
      · rintro ⟨c₀, ⟨hc₀, hcond₀⟩, hEq⟩
        rw [findChan_unique hwf.ipcOk hc hc₀ hEq.symm]; exact hcond₀
    have hwfOf : ∀ (mFinal : MemPool) (fs' net' gpu' : Option SipId),
        mFinal.WellFormed →
        mFinal.slabs.length = mem2.slabs.length →
        mFinal.arenas = mem2.arenas →
        (∀ s ∈ mem2.slabs, (∀ o c r, s.owner ≠ .netDma o c r) →
          (∀ o c j, s.owner ≠ .gpuDma o c j) → s ∈ mFinal.slabs) →
        (net' = none → ∀ s ∈ mFinal.slabs, ∀ o c r, s.owner ≠ .netDma o c r) →
        (gpu' = none → ∀ s ∈ mFinal.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j) →
        ({ st with sched := sched2, mem := mFinal, ipc := (st.ipc.halfCloseSipChannels sip).2,
                   fsMountHolder := fs', netHolder := net', gpuHolder := gpu',
                   resCaps := st.resCaps.reclaimSipResources sip } :
          MonitorState).WellFormed ∧
        mFinal.slabs.length = st.mem.slabs.length := by
      intro mFinal fs' net' gpu' hmWf hmLen hmArenas hmKeep hnetReq hgpuReq
      refine ⟨?_, hmLen.trans (hlen2.trans hlen1)⟩
      exact
        { codeIdsNodup := hwf.codeIdsNodup
          codeHashesNodup := hwf.codeHashesNodup
          codeIdsLt := hwf.codeIdsLt
          codeAdmitted := hwf.codeAdmitted
          sipCodeAdmitted := by
            intro r hr
            obtain ⟨r₁, hr₁, _, hEq2⟩ := hcode2 r hr
            obtain ⟨r₀, hr₀, _, hEq1⟩ := hcode1 r₁ hr₁
            rw [← hEq2, ← hEq1]; exact hwf.sipCodeAdmitted r₀ hr₀
          schedOk := hsc2
          memOk := hmWf
          ipcOk := hipc'
          ownedInTransit := by
            intro c' hc' sid off ta hp
            obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
            by_cases hcl : (c.receiver == sip || (c.sender == sip && c.queue.isEmpty)) = true
            · simp [hcl] at hp
            · have hclf : (c.receiver == sip || (c.sender == sip && c.queue.isEmpty)) = false :=
                Bool.eq_false_iff.mpr hcl
              simp only [hclf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
              have hqEq : (if c.sender == sip then { c with senderClosed := true } else c).queue = c.queue := by
                split <;> rfl
              have hidEq : (if c.sender == sip then { c with senderClosed := true } else c).id = c.id := by
                split <;> rfl
              rw [hqEq] at hp
              obtain ⟨⟨s, hsM, hsid, ho⟩, hcnt⟩ := hwf.ownedInTransit c hcM sid off ta hp
              have hnotClosed : c.id ∉ closedCids := by
                intro hm; rw [← hcidMem c hcM] at hm; rw [hm] at hclf; cases hclf
              have hnotTr : ∀ cid ∈ closedCids, s.owner ≠ .inTransit cid := by
                intro cid hcid hEq; rw [ho] at hEq; cases hEq; exact hnotClosed hcid
              have hnotFr : ∀ aid, s.owner ≠ .frozenArena aid := by
                rw [ho]; intro aid hEq; cases hEq
              have hnotNet : ∀ o c' r', s.owner ≠ .netDma o c' r' := by
                rw [ho]; intro o c' r' hEq; cases hEq
              have hnotGpu : ∀ o c' j, s.owner ≠ .gpuDma o c' j := by
                rw [ho]; intro o c' j hEq; cases hEq
              have hs1 := hkeep1 s hsM hnotTr hnotFr
              have hnw := MemPool.Slab.inTransit_not_writable ho sip
              refine ⟨⟨s, hmKeep s (hkeep2 s hs1 hnw hnotFr) hnotNet hnotGpu,
                hsid, by rw [hidEq]; exact ho⟩, ?_⟩
              unfold MonitorState.queuedOwnedCount
              rw [hqEq]; exact hcnt
          frozenInQueueLive := by
            intro c' hc' aid off ta hp
            dsimp only
            rw [hmArenas]
            obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
            by_cases hcl : (c.receiver == sip || (c.sender == sip && c.queue.isEmpty)) = true
            · simp [hcl] at hp
            · have hclf : (c.receiver == sip || (c.sender == sip && c.queue.isEmpty)) = false :=
                Bool.eq_false_iff.mpr hcl
              simp only [hclf, Bool.false_eq_true, ↓reduceIte] at hp
              have hqEq : (if c.sender == sip then { c with senderClosed := true } else c).queue = c.queue := by
                split <;> rfl
              rw [hqEq] at hp
              have hnotClosed : c.id ∉ closedCids := by
                intro hm; rw [← hcidMem c hcM] at hm; rw [hm] at hclf; cases hclf
              obtain ⟨a₀, ha₀, ha₀id, hta⟩ := hwf.frozenInQueueLive c hcM aid off ta hp
              have hpos : 0 < MonitorState.queuedFrozenCount c a₀.id :=
                (queuedFrozenCount_pos_iff c a₀.id).mpr ⟨off, ta, by rw [ha₀id]; exact hp⟩
              have hbal := hwf.arenaChanRefBalance a₀ ha₀ c hcM
              rw [← hbal] at hpos
              have hin0 : .inChannel c.id ∈ a₀.refs := (countOf_pos_iff_mem _ _).mp hpos
              obtain ⟨a₁, ha₁, hid1, hta1⟩ := hex1 a₀ ha₀ ⟨c.id, hnotClosed, hin0⟩
              obtain ⟨a₀', ha₀', hid1', _, hcntOut1, _, _⟩ := hmap1 a₁ ha₁
              have haeq := findArena_unique hwf.memOk ha₀' ha₀ (hid1'.symm.trans hid1)
              subst haeq
              have hcnt1 : 0 < countOf (.inChannel c.id) a₁.refs := by
                rw [hcntOut1 c.id hnotClosed]; exact hpos
              have hin1 : .inChannel c.id ∈ a₁.refs := (countOf_pos_iff_mem _ _).mp hcnt1
              have hin2 : .inChannel c.id ∈ a₁.refs.filter (fun r => r != .sip sip) :=
                List.mem_filter.mpr ⟨hin1, by simp⟩
              have hne2 : a₁.refs.filter (fun r => r != .sip sip) ≠ [] := by
                intro hnil; rw [hnil] at hin2; cases hin2
              obtain ⟨a₂, ha₂, hid2, hta2, _⟩ := hex2 a₁ ha₁ hne2
              exact ⟨a₂, ha₂, hid2.trans (hid1.trans ha₀id), hta2.trans (hta1.trans hta)⟩
          arenaChanRefBalance := by
            intro a₂ ha₂ c' hc'
            dsimp only at ha₂
            rw [hmArenas] at ha₂
            obtain ⟨a₁, ha₁, hid2, _, href2⟩ := hmap2 a₂ ha₂
            obtain ⟨a₀, ha₀, hid1, _, hcntOut1, hcntIn1, _⟩ := hmap1 a₁ ha₁
            obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
            rw [href2, countOf_filter_ne (by intro hEq; cases hEq), hid2, hid1]
            by_cases hcl : (c.receiver == sip || (c.sender == sip && c.queue.isEmpty)) = true
            · simp only [hcl, ↓reduceIte]
              rw [queuedFrozenCount_empty _ _ rfl]
              exact hcntIn1 c.id ((hcidMem c hcM).mp hcl)
            · have hclf : (c.receiver == sip || (c.sender == sip && c.queue.isEmpty)) = false :=
                Bool.eq_false_iff.mpr hcl
              simp only [hclf, Bool.false_eq_true, ↓reduceIte]
              have hnotClosed : c.id ∉ closedCids := by
                intro hm; rw [← hcidMem c hcM] at hm; rw [hm] at hclf; cases hclf
              have hidEq : (if c.sender == sip then { c with senderClosed := true } else c).id = c.id := by
                split <;> rfl
              have hqEq : (if c.sender == sip then { c with senderClosed := true } else c).queue = c.queue := by
                split <;> rfl
              rw [hidEq, hcntOut1 c.id hnotClosed]
              unfold MonitorState.queuedFrozenCount
              rw [hqEq]
              exact hwf.arenaChanRefBalance a₀ ha₀ c hcM
          arenaChanRefExists := by
            intro a₂ ha₂ cid' hm
            dsimp only at ha₂
            rw [hmArenas] at ha₂
            obtain ⟨a₁, ha₁, _, _, href2⟩ := hmap2 a₂ ha₂
            obtain ⟨a₀, ha₀, _, _, _, _, hmem1⟩ := hmap1 a₁ ha₁
            rw [href2] at hm
            have hm1 := (List.mem_filter.mp hm).1
            have hm0 := hmem1 cid' hm1
            obtain ⟨c, hcM, hcid'⟩ := hwf.arenaChanRefExists a₀ ha₀ cid' hm0
            exact ⟨if c.receiver == sip || (c.sender == sip && c.queue.isEmpty)
                     then { c with closed := true, senderClosed := true, queue := [] }
                     else if c.sender == sip then { c with senderClosed := true } else c,
              List.mem_map.mpr ⟨c, hcM, rfl⟩,
              by split
                 · exact hcid'
                 · split <;> exact hcid'⟩
          netDmaRequiresHolder := hnetReq
          gpuDmaRequiresHolder := hgpuReq }
    exact hwfOf mem4
      (if st.fsMountHolder == some sip then none else st.fsMountHolder)
      (if st.netHolder == some sip then none else st.netHolder)
      (if st.gpuHolder == some sip then none else st.gpuHolder)
      hmem4 (hlen4.trans hlen3) (harenas4.trans harenas3)
      (fun s hs hnotNet hnotGpu => hkeep4 s (hkeep3 s hs hnotNet) hnotGpu)
      (fun hnone => hgpuPresNet4 (hnetReq3 hnone))
      hgpuReq4

private theorem lookupEntry?_mem {st : MonitorState} {targetAddr : Digest}
    {mod : CodeModule} {entry : EntrySpec}
    (h : st.lookupEntry? targetAddr = some (mod, entry)) :
    mod ∈ st.codeModules ∧ entry ∈ mod.entries ∧ entry.targetAddr = targetAddr := by
  unfold MonitorState.lookupEntry? at h
  have ⟨m, hm, hmSome⟩ := List.exists_of_findSome?_eq_some h
  cases hf : m.entries.find? (fun e => e.targetAddr == targetAddr) with
  | none => simp [hf] at hmSome
  | some e =>
    simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmSome
    obtain ⟨rfl, rfl⟩ := hmSome
    obtain ⟨heMem, heEq⟩ := mem_of_find?_eq_some hf
    simp only [beq_iff_eq] at heEq
    exact ⟨hm, heMem, heEq⟩

private theorem applySpawnArgs_wellFormed {caller? : Option SipId} {child : SipId}
    {params : List ParamSpec} {args : List SpawnArg} :
    ∀ {st : MonitorState} {mem' : MemPool} {ipc' : ChannelTable},
      st.WellFormed →
      MonitorState.applySpawnArgs st.mem st.ipc caller? child params args = some (mem', ipc') →
      ({ st with mem := mem', ipc := ipc' } : MonitorState).WellFormed ∧
        mem'.slabs.length = st.mem.slabs.length := by
  induction params generalizing args with
  | nil =>
    intro st mem' ipc' hwf h
    cases args with
    | nil => cases h; exact ⟨hwf, rfl⟩
    | cons _ _ => cases h
  | cons p ps ih =>
    intro st mem' ipc' hwf h
    cases args with
    | nil => cases p <;> simp only [MonitorState.applySpawnArgs] at h <;> cases h
    | cons a rest =>
      cases p with
      | inlineWord ta =>
        cases a with
        | inlineWord val ta' =>
          simp only [MonitorState.applySpawnArgs] at h
          split at h
          · exact ih hwf h
          · cases h
        | frozen _ _ _ | owned _ _ _ _ | chanSend _ | chanRecv _ => cases h
      | frozen ta =>
        cases a with
        | frozen aid off ta' =>
          simp only [MonitorState.applySpawnArgs] at h
          split at h; · cases h
          cases caller? with
          | none => cases h
          | some caller =>
            dsimp only at h
            cases hf : st.mem.findArena? aid with
            | none => rw [hf] at h; cases h
            | some arena =>
              rw [hf] at h; dsimp only at h
              split at h; · cases h
              cases ha : st.mem.addArenaRef aid (.sip child) with
              | none => rw [ha] at h; cases h
              | some mem1 =>
                rw [ha] at h; dsimp only at h
                obtain ⟨hmem1, hslabs1, harenas1⟩ := addArenaRef_wellFormed hwf.memOk ha
                have hwf1 : ({ st with mem := mem1 } : MonitorState).WellFormed :=
                  { codeIdsNodup := hwf.codeIdsNodup
                    codeHashesNodup := hwf.codeHashesNodup
                    codeIdsLt := hwf.codeIdsLt
                    codeAdmitted := hwf.codeAdmitted
                    sipCodeAdmitted := hwf.sipCodeAdmitted
                    schedOk := hwf.schedOk
                    memOk := hmem1
                    ipcOk := hwf.ipcOk
                    ownedInTransit := by rw [hslabs1]; exact hwf.ownedInTransit
                    frozenInQueueLive := by
                      intro ch hch aid' off' ta'' hp
                      obtain ⟨ar, har, harId, harTa⟩ := hwf.frozenInQueueLive ch hch aid' off' ta'' hp
                      refine ⟨if ar.id == aid then { ar with refs := .sip child :: ar.refs } else ar,
                        by rw [harenas1]; exact List.mem_map.mpr ⟨ar, har, rfl⟩, ?_, ?_⟩
                      · split <;> exact harId
                      · split <;> exact harTa
                    arenaChanRefBalance := by
                      intro ar' har' ch hch
                      rw [harenas1] at har'
                      obtain ⟨ar, har, rfl⟩ := List.mem_map.mp har'
                      by_cases heq : ar.id = aid
                      · simp only [heq, beq_self_eq_true, ↓reduceIte]
                        rw [countOf_cons_ne (by intro hEq; cases hEq)]
                        simpa [heq] using hwf.arenaChanRefBalance ar har ch hch
                      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
                        exact hwf.arenaChanRefBalance ar har ch hch
                    arenaChanRefExists := by
                      intro ar' har' cid' hm
                      rw [harenas1] at har'
                      obtain ⟨ar, har, rfl⟩ := List.mem_map.mp har'
                      by_cases heq : ar.id = aid
                      · simp only [heq, beq_self_eq_true, ↓reduceIte, List.mem_cons] at hm
                        rcases hm with hEq | ht
                        · cases hEq
                        · exact hwf.arenaChanRefExists ar har cid' ht
                      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hm
                        exact hwf.arenaChanRefExists ar har cid' hm
                    netDmaRequiresHolder := by rw [hslabs1]; exact hwf.netDmaRequiresHolder
                    gpuDmaRequiresHolder := by rw [hslabs1]; exact hwf.gpuDmaRequiresHolder }
                obtain ⟨hwf2, hlen2⟩ := ih hwf1 h
                exact ⟨hwf2, hlen2.trans (by rw [hslabs1])⟩
        | inlineWord _ _ | owned _ _ _ _ | chanSend _ | chanRecv _ => cases h
      | owned ta =>
        cases a with
        | owned sid off ta' cls =>
          simp only [MonitorState.applySpawnArgs] at h
          split at h; · cases h
          cases caller? with
          | none => cases h
          | some caller =>
            dsimp only at h
            cases ht : st.mem.transferPrivateSlab caller child sid cls with
            | none => rw [ht] at h; cases h
            | some mem1 =>
              rw [ht] at h; dsimp only at h
              obtain ⟨hmem1, hlen1, harenas1, ⟨s0, hs0M, hs0Id, hs0Wr⟩, _, hkeep1⟩ :=
                transferPrivateSlab_wellFormed hwf.memOk ht
              have hwf1 : ({ st with mem := mem1 } : MonitorState).WellFormed :=
                { codeIdsNodup := hwf.codeIdsNodup
                  codeHashesNodup := hwf.codeHashesNodup
                  codeIdsLt := hwf.codeIdsLt
                  codeAdmitted := hwf.codeAdmitted
                  sipCodeAdmitted := hwf.sipCodeAdmitted
                  schedOk := hwf.schedOk
                  memOk := hmem1
                  ipcOk := hwf.ipcOk
                  ownedInTransit := by
                    intro ch hch sid' off' ta'' hp
                    obtain ⟨⟨s, hs, hsid', ho⟩, hcnt⟩ := hwf.ownedInTransit ch hch sid' off' ta'' hp
                    have hne : s.id ≠ sid := by
                      intro hEq
                      have hseq := findSlab_unique hwf.memOk hs hs0M (hEq.trans hs0Id.symm)
                      rw [hseq] at ho
                      have hnw := MemPool.Slab.inTransit_not_writable ho caller
                      rw [hs0Wr] at hnw; cases hnw
                    exact ⟨⟨s, hkeep1 s hs hne, hsid', ho⟩, hcnt⟩
                  frozenInQueueLive := by rw [harenas1]; exact hwf.frozenInQueueLive
                  arenaChanRefBalance := by rw [harenas1]; exact hwf.arenaChanRefBalance
                  arenaChanRefExists := by rw [harenas1]; exact hwf.arenaChanRefExists
                  netDmaRequiresHolder := fun hnone =>
                    transferPrivateSlab_noNetDma ht (hwf.netDmaRequiresHolder hnone)
                  gpuDmaRequiresHolder := fun hnone =>
                    transferPrivateSlab_noGpuDma (hwf.gpuDmaRequiresHolder hnone) ht }
              obtain ⟨hwf2, hlen2⟩ := ih hwf1 h
              exact ⟨hwf2, hlen2.trans hlen1⟩
        | inlineWord _ _ | frozen _ _ _ | chanSend _ | chanRecv _ => cases h
      | chanSend ta =>
        cases a with
        | chanSend cid =>
          simp only [MonitorState.applySpawnArgs] at h
          cases caller? with
          | some caller =>
            dsimp only at h
            cases ht : st.ipc.transferSender caller child cid ta with
            | none => rw [ht] at h; cases h
            | some ipc1 =>
              rw [ht] at h; dsimp only at h
              obtain ⟨hipc1, hchans1⟩ := transferSender_wellTyped hwf.ipcOk ht
              have hwf1 : ({ st with ipc := ipc1 } : MonitorState).WellFormed :=
                { codeIdsNodup := hwf.codeIdsNodup
                  codeHashesNodup := hwf.codeHashesNodup
                  codeIdsLt := hwf.codeIdsLt
                  codeAdmitted := hwf.codeAdmitted
                  sipCodeAdmitted := hwf.sipCodeAdmitted
                  schedOk := hwf.schedOk
                  memOk := hwf.memOk
                  ipcOk := hipc1
                  ownedInTransit := by
                    intro c' hc' sid' off' ta'' hp
                    rw [hchans1] at hc'
                    obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
                    have hq : (if c.id == cid then { c with sender := child } else c).queue = c.queue := by
                      split <;> rfl
                    have hi : (if c.id == cid then { c with sender := child } else c).id = c.id := by
                      split <;> rfl
                    rw [hq] at hp
                    obtain ⟨hex, hcnt⟩ := hwf.ownedInTransit c hcM sid' off' ta'' hp
                    exact ⟨by rw [hi]; exact hex, by unfold MonitorState.queuedOwnedCount; rw [hq]; exact hcnt⟩
                  frozenInQueueLive := by
                    intro c' hc' aid' off' ta'' hp
                    rw [hchans1] at hc'
                    obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
                    have hq : (if c.id == cid then { c with sender := child } else c).queue = c.queue := by
                      split <;> rfl
                    rw [hq] at hp
                    exact hwf.frozenInQueueLive c hcM aid' off' ta'' hp
                  arenaChanRefBalance := by
                    intro ar har c' hc'
                    rw [hchans1] at hc'
                    obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
                    have hq : (if c.id == cid then { c with sender := child } else c).queue = c.queue := by
                      split <;> rfl
                    have hi : (if c.id == cid then { c with sender := child } else c).id = c.id := by
                      split <;> rfl
                    rw [hi]; unfold MonitorState.queuedFrozenCount; rw [hq]
                    exact hwf.arenaChanRefBalance ar har c hcM
                  arenaChanRefExists := by
                    intro ar har cid' hm
                    obtain ⟨c, hcM, hcid'⟩ := hwf.arenaChanRefExists ar har cid' hm
                    exact ⟨if c.id == cid then { c with sender := child } else c,
                      by rw [hchans1]; exact List.mem_map.mpr ⟨c, hcM, rfl⟩,
                      by split <;> exact hcid'⟩
                  netDmaRequiresHolder := hwf.netDmaRequiresHolder
                  gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }
              exact ih (st := { st with ipc := ipc1 }) hwf1 h
          | none =>
            dsimp only at h
            cases hf : st.ipc.find? cid with
            | none => rw [hf] at h; cases h
            | some ch =>
              rw [hf] at h; dsimp only at h
              split at h
              · exact ih hwf h
              · cases h
        | inlineWord _ _ | frozen _ _ _ | owned _ _ _ _ | chanRecv _ => cases h
      | chanRecv ta =>
        cases a with
        | chanRecv cid =>
          simp only [MonitorState.applySpawnArgs] at h
          cases caller? with
          | some caller =>
            dsimp only at h
            cases ht : st.ipc.transferReceiver caller child cid ta with
            | none => rw [ht] at h; cases h
            | some ipc1 =>
              rw [ht] at h; dsimp only at h
              obtain ⟨hipc1, hchans1⟩ := transferReceiver_wellTyped hwf.ipcOk ht
              have hwf1 : ({ st with ipc := ipc1 } : MonitorState).WellFormed :=
                { codeIdsNodup := hwf.codeIdsNodup
                  codeHashesNodup := hwf.codeHashesNodup
                  codeIdsLt := hwf.codeIdsLt
                  codeAdmitted := hwf.codeAdmitted
                  sipCodeAdmitted := hwf.sipCodeAdmitted
                  schedOk := hwf.schedOk
                  memOk := hwf.memOk
                  ipcOk := hipc1
                  ownedInTransit := by
                    intro c' hc' sid' off' ta'' hp
                    rw [hchans1] at hc'
                    obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
                    have hq : (if c.id == cid then { c with receiver := child } else c).queue = c.queue := by
                      split <;> rfl
                    have hi : (if c.id == cid then { c with receiver := child } else c).id = c.id := by
                      split <;> rfl
                    rw [hq] at hp
                    obtain ⟨hex, hcnt⟩ := hwf.ownedInTransit c hcM sid' off' ta'' hp
                    exact ⟨by rw [hi]; exact hex, by unfold MonitorState.queuedOwnedCount; rw [hq]; exact hcnt⟩
                  frozenInQueueLive := by
                    intro c' hc' aid' off' ta'' hp
                    rw [hchans1] at hc'
                    obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
                    have hq : (if c.id == cid then { c with receiver := child } else c).queue = c.queue := by
                      split <;> rfl
                    rw [hq] at hp
                    exact hwf.frozenInQueueLive c hcM aid' off' ta'' hp
                  arenaChanRefBalance := by
                    intro ar har c' hc'
                    rw [hchans1] at hc'
                    obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
                    have hq : (if c.id == cid then { c with receiver := child } else c).queue = c.queue := by
                      split <;> rfl
                    have hi : (if c.id == cid then { c with receiver := child } else c).id = c.id := by
                      split <;> rfl
                    rw [hi]; unfold MonitorState.queuedFrozenCount; rw [hq]
                    exact hwf.arenaChanRefBalance ar har c hcM
                  arenaChanRefExists := by
                    intro ar har cid' hm
                    obtain ⟨c, hcM, hcid'⟩ := hwf.arenaChanRefExists ar har cid' hm
                    exact ⟨if c.id == cid then { c with receiver := child } else c,
                      by rw [hchans1]; exact List.mem_map.mpr ⟨c, hcM, rfl⟩,
                      by split <;> exact hcid'⟩
                  netDmaRequiresHolder := hwf.netDmaRequiresHolder
                  gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }
              exact ih (st := { st with ipc := ipc1 }) hwf1 h
          | none =>
            dsimp only at h
            cases hf : st.ipc.find? cid with
            | none => rw [hf] at h; cases h
            | some ch =>
              rw [hf] at h; dsimp only at h
              split at h
              · exact ih hwf h
              · cases h
        | inlineWord _ _ | frozen _ _ _ | owned _ _ _ _ | chanSend _ => cases h

private theorem foldl_terminateAndReclaim_wellFormed (sips : List SipId) (reason : KillReason) :
    ∀ {st : MonitorState}, st.WellFormed →
      let st' := sips.foldl (fun accSt sid => (accSt.terminateAndReclaim sid (.killed reason)).1) st
      st'.WellFormed ∧ st'.mem.slabs.length = st.mem.slabs.length := by
  induction sips with
  | nil => intro st hwf; exact ⟨hwf, rfl⟩
  | cons sid rest ih =>
    intro st hwf
    simp only [List.foldl_cons]
    cases ht : st.terminateAndReclaim sid (.killed reason) with
    | mk st1 resp =>
      obtain ⟨hw1, hlen1⟩ := terminateAndReclaim_wellFormed hwf ht
      obtain ⟨hw2, hlen2⟩ := ih hw1
      exact ⟨hw2, hlen2.trans hlen1⟩

/-! ## 6. Master Soundness & Conservation Theorems (`MonitorState.step`) -/

private theorem openChannel_state_wellFormed {st : MonitorState} {s r : SipId} {ta : Digest}
    {cap : Nat} {cid : ChanId} {ipc' : ChannelTable}
    (hwf : st.WellFormed) (ho : st.ipc.openChannel s r ta cap = some (cid, ipc')) :
    ({ st with ipc := ipc' }).WellFormed ∧ st.mem.slabs.length = st.mem.slabs.length := by
  obtain ⟨hipc', hcidEq, hchans⟩ := openChannel_wellTyped hwf.ipcOk ho
  refine ⟨?_, rfl⟩
  exact
    { codeIdsNodup := hwf.codeIdsNodup
      codeHashesNodup := hwf.codeHashesNodup
      codeIdsLt := hwf.codeIdsLt
      codeAdmitted := hwf.codeAdmitted
      sipCodeAdmitted := hwf.sipCodeAdmitted
      schedOk := hwf.schedOk
      memOk := hwf.memOk
      ipcOk := hipc'
      ownedInTransit := by
        intro ch hch sid off ta' hp
        rw [hchans] at hch
        rcases List.mem_cons.mp hch with rfl | ht
        · cases hp
        · exact hwf.ownedInTransit ch ht sid off ta' hp
      frozenInQueueLive := by
        intro ch hch aid off ta' hp
        rw [hchans] at hch
        rcases List.mem_cons.mp hch with rfl | ht
        · cases hp
        · exact hwf.frozenInQueueLive ch ht aid off ta' hp
      arenaChanRefBalance := by
        intro a ha ch hch
        rw [hchans] at hch
        rcases List.mem_cons.mp hch with rfl | ht
        · change countOf (.inChannel cid) a.refs = 0
          rw [countOf_eq_zero_iff_not_mem]
          intro hm
          obtain ⟨c₀, hc₀, hc₀id⟩ := hwf.arenaChanRefExists a ha cid hm
          have hlt := hwf.ipcOk.idsLt c₀ hc₀
          rw [hc₀id, hcidEq] at hlt
          exact Nat.lt_irrefl _ hlt
        · exact hwf.arenaChanRefBalance a ha ch ht
      arenaChanRefExists := by
        intro a ha cid' hm
        obtain ⟨c, hc, hcid'⟩ := hwf.arenaChanRefExists a ha cid' hm
        exact ⟨c, by rw [hchans]; exact List.mem_cons_of_mem _ hc, hcid'⟩
      netDmaRequiresHolder := hwf.netDmaRequiresHolder
      gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }

private theorem recvInline_state_wellFormed {st : MonitorState} {receiver : SipId} {cid : ChanId}
    {val : UInt64} {ta : Digest} {ipc' : ChannelTable}
    (hwf : st.WellFormed) (hdq : st.ipc.dequeue receiver cid = .msg (.inlineWord val ta) ipc') :
    ({ st with ipc := ipc' }).WellFormed ∧ st.mem.slabs.length = st.mem.slabs.length := by
  obtain ⟨hipc', ch, hchMem, rest, hchId, _, hqEq, _, hchans⟩ :=
    dequeue_wellTyped hwf.ipcOk hdq
  refine ⟨?_, rfl⟩
  exact
    { codeIdsNodup := hwf.codeIdsNodup
      codeHashesNodup := hwf.codeHashesNodup
      codeIdsLt := hwf.codeIdsLt
      codeAdmitted := hwf.codeAdmitted
      sipCodeAdmitted := hwf.sipCodeAdmitted
      schedOk := hwf.schedOk
      memOk := hwf.memOk
      ipcOk := hipc'
      ownedInTransit := by
        intro c' hc' sid off ta' hp
        rw [hchans] at hc'
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        by_cases hceq : c.id = cid
        · simp only [hceq, beq_self_eq_true, ↓reduceIte] at hp ⊢
          obtain ⟨hsl, hcnt⟩ := hwf.ownedInTransit ch hchMem sid off ta'
            (by rw [hqEq]; exact List.mem_cons_of_mem _ hp)
          refine ⟨hsl, ?_⟩
          unfold MonitorState.queuedOwnedCount at hcnt ⊢
          rw [hqEq] at hcnt; simpa using hcnt
        · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp ⊢
          exact hwf.ownedInTransit c hc sid off ta' hp
      frozenInQueueLive := by
        intro c' hc' aid off ta' hp
        rw [hchans] at hc'
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        by_cases hceq : c.id = cid
        · simp only [hceq, beq_self_eq_true, ↓reduceIte] at hp
          exact hwf.frozenInQueueLive ch hchMem aid off ta'
            (by rw [hqEq]; exact List.mem_cons_of_mem _ hp)
        · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp
          exact hwf.frozenInQueueLive c hc aid off ta' hp
      arenaChanRefBalance := by
        intro a ha c' hc'
        rw [hchans] at hc'
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        by_cases hceq : c.id = cid
        · simp only [hceq, beq_self_eq_true, ↓reduceIte]
          have hbal := hwf.arenaChanRefBalance a ha ch hchMem
          have hcons := queuedFrozenCount_cons_inline ch val ta rest a.id hqEq
          rw [← hcons]; exact hbal
        · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]
          exact hwf.arenaChanRefBalance a ha c hc
      arenaChanRefExists := by
        intro a ha cid' hm
        obtain ⟨c, hc, hcid'⟩ := hwf.arenaChanRefExists a ha cid' hm
        refine ⟨if c.id == cid then { ch with queue := rest } else c,
          by rw [hchans]; exact List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
        by_cases hceq : c.id = cid
        · simp only [hceq, beq_self_eq_true, ↓reduceIte]; exact hchId.trans (hceq.symm.trans hcid')
        · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]; exact hcid'
      netDmaRequiresHolder := hwf.netDmaRequiresHolder
      gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }

private theorem recvFrozen_state_wellFormed {st : MonitorState} {receiver : SipId} {cid : ChanId}
    {aid : ArenaId} {off : Nat} {ta : Digest} {ipc' : ChannelTable} {mem' : MemPool}
    (hwf : st.WellFormed)
    (hdq : st.ipc.dequeue receiver cid = .msg (.frozen aid off ta) ipc')
    (hm : st.mem.moveArenaRef aid (.inChannel cid) (.sip receiver) = some mem') :
    ({ st with mem := mem', ipc := ipc' }).WellFormed ∧ mem'.slabs.length = st.mem.slabs.length := by
  obtain ⟨hipc', ch, hchMem, rest, hchId, _, hqEq, _, hchans⟩ :=
    dequeue_wellTyped hwf.ipcOk hdq
  obtain ⟨hmem', hslabs, harenas⟩ := moveArenaRef_wellFormed hwf.memOk hm
  refine ⟨?_, by rw [hslabs]⟩
  exact
    { codeIdsNodup := hwf.codeIdsNodup
      codeHashesNodup := hwf.codeHashesNodup
      codeIdsLt := hwf.codeIdsLt
      codeAdmitted := hwf.codeAdmitted
      sipCodeAdmitted := hwf.sipCodeAdmitted
      schedOk := hwf.schedOk
      memOk := hmem'
      ipcOk := hipc'
      ownedInTransit := by
        intro c' hc' sid off' ta' hp
        rw [hslabs]; rw [hchans] at hc'
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        by_cases hceq : c.id = cid
        · simp only [hceq, beq_self_eq_true, ↓reduceIte] at hp ⊢
          obtain ⟨hsl, hcnt⟩ := hwf.ownedInTransit ch hchMem sid off' ta'
            (by rw [hqEq]; exact List.mem_cons_of_mem _ hp)
          refine ⟨hsl, ?_⟩
          unfold MonitorState.queuedOwnedCount at hcnt ⊢
          rw [hqEq] at hcnt; simpa using hcnt
        · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp ⊢
          exact hwf.ownedInTransit c hc sid off' ta' hp
      frozenInQueueLive := by
        intro c' hc' aid' off' ta' hp
        rw [hchans] at hc'
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        have hex : ∃ a ∈ st.mem.arenas, a.id = aid' ∧ a.typeAddr = ta' := by
          by_cases hceq : c.id = cid
          · simp only [hceq, beq_self_eq_true, ↓reduceIte] at hp
            exact hwf.frozenInQueueLive ch hchMem aid' off' ta'
              (by rw [hqEq]; exact List.mem_cons_of_mem _ hp)
          · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp
            exact hwf.frozenInQueueLive c hc aid' off' ta' hp
        obtain ⟨a, haM, haid', hta'⟩ := hex
        refine ⟨if a.id == aid then { a with refs := .sip receiver :: eraseFirst (.inChannel cid) a.refs } else a,
          by rw [harenas]; exact List.mem_map.mpr ⟨a, haM, rfl⟩, ?_, ?_⟩
        · split <;> exact haid'
        · split <;> exact hta'
      arenaChanRefBalance := by
        intro a' ha' c' hc'
        rw [harenas] at ha'; rw [hchans] at hc'
        obtain ⟨a, haM, rfl⟩ := List.mem_map.mp ha'
        obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
        by_cases haeq : a.id = aid <;> by_cases hceq : c.id = cid
        · have hbal := hwf.arenaChanRefBalance a haM ch hchMem
          have hcons := queuedFrozenCount_cons_frozen ch aid off ta rest a.id hqEq
          simp only [haeq, beq_self_eq_true, ↓reduceIte] at hcons
          simp only [haeq, hceq, beq_self_eq_true, ↓reduceIte]
          rw [countOf_cons_ne (by intro hEq; cases hEq)]
          have hchRef : ArenaRef.inChannel ch.id = .inChannel cid := by rw [hchId]
          rw [hchRef, countOf_eraseFirst_self, ← hchRef]
          rw [haeq] at hbal
          omega
        · simp only [haeq, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hceq,
            Bool.false_eq_true]
          rw [countOf_cons_ne (by intro hEq; cases hEq),
            countOf_eraseFirst_ne (fun hEq => by cases hEq; exact hceq rfl)]
          simpa [haeq] using hwf.arenaChanRefBalance a haM c hcM
        · simp only [beq_false_of_ne haeq, Bool.false_eq_true, ↓reduceIte, hceq,
            beq_self_eq_true]
          have hbal := hwf.arenaChanRefBalance a haM ch hchMem
          have hcons := queuedFrozenCount_cons_frozen ch aid off ta rest a.id hqEq
          have hneB : (aid == a.id) = false := beq_false_of_ne (Ne.symm haeq)
          simp only [hneB, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcons
          rw [← hcons]; exact hbal
        · simp only [beq_false_of_ne haeq, beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]
          exact hwf.arenaChanRefBalance a haM c hcM
      arenaChanRefExists := by
        intro a' ha' cid' hm'
        rw [harenas] at ha'
        obtain ⟨a, haM, rfl⟩ := List.mem_map.mp ha'
        have hmOld : .inChannel cid' ∈ a.refs := by
          by_cases haeq : a.id = aid
          · simp only [haeq, beq_self_eq_true, ↓reduceIte, List.mem_cons] at hm'
            rcases hm' with hEq | ht
            · cases hEq
            · exact mem_eraseFirst_subset ht
          · simp only [beq_false_of_ne haeq, Bool.false_eq_true, ↓reduceIte] at hm'
            exact hm'
        obtain ⟨c, hcM, hcid'⟩ := hwf.arenaChanRefExists a haM cid' hmOld
        refine ⟨if c.id == cid then { ch with queue := rest } else c,
          by rw [hchans]; exact List.mem_map.mpr ⟨c, hcM, rfl⟩, ?_⟩
        by_cases hceq : c.id = cid
        · simp only [hceq, beq_self_eq_true, ↓reduceIte]; exact hchId.trans (hceq.symm.trans hcid')
        · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]; exact hcid'
      netDmaRequiresHolder := by rw [hslabs]; exact hwf.netDmaRequiresHolder
      gpuDmaRequiresHolder := by rw [hslabs]; exact hwf.gpuDmaRequiresHolder }

private theorem recvOwned_state_wellFormed {st : MonitorState} {receiver : SipId} {cid : ChanId}
    {sid : SlabId} {off : Nat} {ta : Digest} {recvCls : Nat}
    {ipc' : ChannelTable} {mem' : MemPool}
    (hwf : st.WellFormed)
    (hdq : st.ipc.dequeue receiver cid = .msg (.owned sid off ta) ipc')
    (ha : st.mem.attachFromChannel receiver sid cid recvCls = some mem') :
    ({ st with mem := mem', ipc := ipc' }).WellFormed ∧ mem'.slabs.length = st.mem.slabs.length := by
  obtain ⟨hipc', ch, hchMem, rest, hchId, _, hqEq, _, hchans⟩ :=
    dequeue_wellTyped hwf.ipcOk hdq
  obtain ⟨hmem', hlen, harenas, _, hkeep⟩ := attachFromChannel_wellFormed hwf.memOk ha
  obtain ⟨⟨sTr0, hsTr0M, hsTr0Id, hsTr0Own⟩, hcnt0⟩ :=
    hwf.ownedInTransit ch hchMem sid off ta (by rw [hqEq]; exact List.mem_cons_self)
  have hrestNoSid : ∀ off' ta', Payload.owned sid off' ta' ∉ rest := by
    intro off' ta' hm
    have hpos : 0 < MonitorState.queuedOwnedCount { ch with queue := rest } sid :=
      (queuedOwnedCount_pos_iff _ _).mpr ⟨off', ta', hm⟩
    unfold MonitorState.queuedOwnedCount at hcnt0 hpos
    dsimp only at hpos
    rw [hqEq, List.filter_cons] at hcnt0
    simp only [beq_self_eq_true, ↓reduceIte, List.length_cons] at hcnt0
    omega
  refine ⟨?_, hlen⟩
  exact
    { codeIdsNodup := hwf.codeIdsNodup
      codeHashesNodup := hwf.codeHashesNodup
      codeIdsLt := hwf.codeIdsLt
      codeAdmitted := hwf.codeAdmitted
      sipCodeAdmitted := hwf.sipCodeAdmitted
      schedOk := hwf.schedOk
      memOk := hmem'
      ipcOk := hipc'
      ownedInTransit := by
        intro c' hc' sid' off' ta' hp
        rw [hchans] at hc'
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        by_cases hceq : c.id = cid
        · simp only [hceq, beq_self_eq_true, ↓reduceIte] at hp ⊢
          have hne : sid' ≠ sid := by
            intro hEq; subst hEq; exact hrestNoSid off' ta' hp
          obtain ⟨⟨s, hsM, hsid', ho⟩, hcnt⟩ := hwf.ownedInTransit ch hchMem sid' off' ta'
            (by rw [hqEq]; exact List.mem_cons_of_mem _ hp)
          refine ⟨⟨s, hkeep s hsM (by rw [hsid']; exact hne), hsid', ho⟩, ?_⟩
          unfold MonitorState.queuedOwnedCount at hcnt ⊢
          rw [hqEq, List.filter_cons] at hcnt
          have hneB : (sid == sid') = false := beq_false_of_ne (Ne.symm hne)
          simpa [hneB] using hcnt
        · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp ⊢
          obtain ⟨⟨s, hsM, hsid', ho⟩, hcnt⟩ := hwf.ownedInTransit c hc sid' off' ta' hp
          have hne : sid' ≠ sid := by
            intro hEq; subst hEq
            have hseq := findSlab_unique hwf.memOk hsM hsTr0M (hsid'.trans hsTr0Id.symm)
            rw [hseq, hsTr0Own] at ho
            injection ho with hcidEq
            exact hceq (hcidEq.symm.trans hchId)
          exact ⟨⟨s, hkeep s hsM (by rw [hsid']; exact hne), hsid', ho⟩, hcnt⟩
      frozenInQueueLive := by
        intro c' hc' aid' off' ta' hp
        rw [harenas]; rw [hchans] at hc'
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        by_cases hceq : c.id = cid
        · simp only [hceq, beq_self_eq_true, ↓reduceIte] at hp
          exact hwf.frozenInQueueLive ch hchMem aid' off' ta'
            (by rw [hqEq]; exact List.mem_cons_of_mem _ hp)
        · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp
          exact hwf.frozenInQueueLive c hc aid' off' ta' hp
      arenaChanRefBalance := by
        intro a ha c' hc'
        rw [harenas] at ha; rw [hchans] at hc'
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        by_cases hceq : c.id = cid
        · simp only [hceq, beq_self_eq_true, ↓reduceIte]
          have hbal := hwf.arenaChanRefBalance a ha ch hchMem
          have hcons := queuedFrozenCount_cons_owned ch sid off ta rest a.id hqEq
          rw [← hcons]; exact hbal
        · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]
          exact hwf.arenaChanRefBalance a ha c hc
      arenaChanRefExists := by
        intro a ha cid' hm
        rw [harenas] at ha
        obtain ⟨c, hc, hcid'⟩ := hwf.arenaChanRefExists a ha cid' hm
        refine ⟨if c.id == cid then { ch with queue := rest } else c,
          by rw [hchans]; exact List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
        by_cases hceq : c.id = cid
        · simp only [hceq, beq_self_eq_true, ↓reduceIte]; exact hchId.trans (hceq.symm.trans hcid')
        · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]; exact hcid'
      netDmaRequiresHolder := fun hnone =>
        attachFromChannel_noNetDma ha (hwf.netDmaRequiresHolder hnone)
      gpuDmaRequiresHolder := fun hnone =>
        attachFromChannel_noGpuDma (hwf.gpuDmaRequiresHolder hnone) ha }

private theorem admitCodeCore_wellFormed {st st' : MonitorState} {mod : CodeModule}
    {resp : MonitorResp}
    (hwf : st.WellFormed) (hstep : st.admitCodeCore mod = (st', resp)) :
    st'.WellFormed ∧ st'.mem.slabs.length = st.mem.slabs.length := by
  unfold MonitorState.admitCodeCore at hstep
  split at hstep
  · cases hstep; exact ⟨hwf, rfl⟩
  · rename_i hok
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hok
    have hadm : mod.ring0Admitted = true := by cases hx : mod.ring0Admitted <;> simp_all
    have hsz : 0 < mod.textSize := Nat.pos_of_ne_zero hok.2
    cases hf : st.findCodeByHash? mod.elfHash with
    | none =>
      rw [hf] at hstep; dsimp only at hstep; cases hstep
      have hnotHash : mod.elfHash ∉ st.codeModules.map (·.elfHash) := by
        intro hm
        obtain ⟨m, hmIn, hmHash⟩ := List.mem_map.mp hm
        have hsome : (st.codeModules.find? (fun m => m.elfHash == mod.elfHash)).isSome = true :=
          List.find?_isSome.mpr ⟨m, hmIn, by simp [hmHash]⟩
        unfold MonitorState.findCodeByHash? at hf
        rw [hf] at hsome; cases hsome
      refine ⟨?_, rfl⟩
      exact
        { codeIdsNodup := by
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, hwf.codeIdsNodup⟩
            obtain ⟨m, hmIn, heq⟩ := List.mem_map.mp hm
            have hlt := hwf.codeIdsLt m hmIn
            rw [heq] at hlt
            exact Nat.lt_irrefl _ hlt
          codeHashesNodup := by
            simp only [List.map_cons, List.nodup_cons]
            exact ⟨hnotHash, hwf.codeHashesNodup⟩
          codeIdsLt := by
            intro m hm
            rcases List.mem_cons.mp hm with rfl | ht
            · exact Nat.lt_succ_self _
            · exact Nat.lt_succ_of_lt (hwf.codeIdsLt m ht)
          codeAdmitted := by
            intro m hm
            rcases List.mem_cons.mp hm with rfl | ht
            · exact ⟨hadm, hsz⟩
            · exact hwf.codeAdmitted m ht
          sipCodeAdmitted := by
            intro r hr
            obtain ⟨m, hm, hmid⟩ := hwf.sipCodeAdmitted r hr
            exact ⟨m, List.mem_cons_of_mem _ hm, hmid⟩
          schedOk := hwf.schedOk
          memOk := hwf.memOk
          ipcOk := hwf.ipcOk
          ownedInTransit := hwf.ownedInTransit
          frozenInQueueLive := hwf.frozenInQueueLive
          arenaChanRefBalance := hwf.arenaChanRefBalance
          arenaChanRefExists := hwf.arenaChanRefExists
          netDmaRequiresHolder := hwf.netDmaRequiresHolder
          gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }
    | some existing =>
      rw [hf] at hstep; dsimp only at hstep; cases hstep; exact ⟨hwf, rfl⟩

private theorem spawnEntryWithCapsCore_wellFormed {st st' : MonitorState}
    {caller? : Option SipId} {account : AccountId} {targetAddr : Digest}
    {args : List SpawnArg} {childCaps : List SipCap}
    {fuelBudget : Nat} {stackBase : UInt64} {stackSize : Nat} {resp : MonitorResp}
    (hwf : st.WellFormed)
    (hstep : st.spawnEntryWithCapsCore caller? account targetAddr args childCaps
      fuelBudget stackBase stackSize = (st', resp)) :
    st'.WellFormed ∧ st'.mem.slabs.length = st.mem.slabs.length := by
  unfold MonitorState.spawnEntryWithCapsCore at hstep
  dsimp only at hstep
  split at hstep
  · cases hstep; exact ⟨hwf, rfl⟩
  · cases hl : st.lookupEntry? targetAddr with
    | none => rw [hl] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some pair =>
      rcases pair with ⟨mod, entry⟩
      rw [hl] at hstep; dsimp only at hstep
      cases hs : st.sched.spawnInAccountWithCaps mod.id account targetAddr childCaps
          fuelBudget stackBase stackSize with
      | none => rw [hs] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | some spair =>
        rcases spair with ⟨childSid, sched'⟩
        rw [hs] at hstep; dsimp only at hstep
        cases ha : MonitorState.applySpawnArgs st.mem st.ipc caller? childSid entry.params args with
        | none => rw [ha] at hstep; cases hstep; exact ⟨hwf, rfl⟩
        | some apair =>
          rcases apair with ⟨mem', ipc'⟩
          rw [ha] at hstep; dsimp only at hstep; cases hstep
          obtain ⟨hmodMem, _, _⟩ := lookupEntry?_mem hl
          obtain ⟨hsc', _, hcode⟩ := spawnInAccountWithCaps_wellFormed hwf.schedOk hs
          have hwfSched : ({ st with sched := sched' } : MonitorState).WellFormed :=
            { codeIdsNodup := hwf.codeIdsNodup
              codeHashesNodup := hwf.codeHashesNodup
              codeIdsLt := hwf.codeIdsLt
              codeAdmitted := hwf.codeAdmitted
              sipCodeAdmitted := by
                intro r hr
                rcases hcode r hr with hEq | ⟨r₀, hr₀, hEq⟩
                · exact ⟨mod, hmodMem, hEq.symm⟩
                · rw [← hEq]; exact hwf.sipCodeAdmitted r₀ hr₀
              schedOk := hsc'
              memOk := hwf.memOk
              ipcOk := hwf.ipcOk
              ownedInTransit := hwf.ownedInTransit
              frozenInQueueLive := hwf.frozenInQueueLive
              arenaChanRefBalance := hwf.arenaChanRefBalance
              arenaChanRefExists := hwf.arenaChanRefExists
              netDmaRequiresHolder := hwf.netDmaRequiresHolder
              gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }
          exact applySpawnArgs_wellFormed hwfSched ha

/-- **Master Inductive Invariant (`step_preserves_wellFormed_and_slabs`)**:
Every transition of the executed `MonitorState.step` function preserves
`MonitorState.WellFormed` and conserves physical slab count (`st'.mem.slabs.length = st.mem.slabs.length`). -/
private theorem wellFormed_with_resCaps {st : MonitorState} (hwf : st.WellFormed)
    (rc : ResourceCapState) : ({ st with resCaps := rc } : MonitorState).WellFormed where
  codeIdsNodup := hwf.codeIdsNodup
  codeHashesNodup := hwf.codeHashesNodup
  codeIdsLt := hwf.codeIdsLt
  codeAdmitted := hwf.codeAdmitted
  sipCodeAdmitted := hwf.sipCodeAdmitted
  schedOk := hwf.schedOk
  memOk := hwf.memOk
  ipcOk := hwf.ipcOk
  ownedInTransit := hwf.ownedInTransit
  frozenInQueueLive := hwf.frozenInQueueLive
  arenaChanRefBalance := hwf.arenaChanRefBalance
  arenaChanRefExists := hwf.arenaChanRefExists
  netDmaRequiresHolder := hwf.netDmaRequiresHolder
  gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder

theorem step_preserves_wellFormed_and_slabs {st st' : MonitorState} {req : MonitorReq}
    {resp : MonitorResp}
    (hwf : st.WellFormed) (hstep : st.step req = (st', resp)) :
    st'.WellFormed ∧ st'.mem.slabs.length = st.mem.slabs.length := by
  cases req with
  | admitCode mod =>
    simp only [MonitorState.step] at hstep
    exact admitCodeCore_wellFormed hwf hstep

  | spawnSip codeId fuelBudget stackBase stackSize =>
    simp only [MonitorState.step] at hstep
    cases hc : st.findCode? codeId with
    | none => rw [hc] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some mod =>
      rw [hc] at hstep; dsimp only at hstep
      cases hs : st.sched.spawn codeId fuelBudget stackBase stackSize with
      | none => rw [hs] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | some pair =>
        rcases pair with ⟨sid, sched'⟩
        rw [hs] at hstep; dsimp only at hstep; cases hstep
        obtain ⟨hmodMem, hmodId⟩ := mem_of_find?_eq_some hc
        simp only [beq_iff_eq] at hmodId
        obtain ⟨hsc', _, hcode⟩ := spawn_wellFormed hwf.schedOk hs
        refine ⟨?_, rfl⟩
        exact
          { codeIdsNodup := hwf.codeIdsNodup
            codeHashesNodup := hwf.codeHashesNodup
            codeIdsLt := hwf.codeIdsLt
            codeAdmitted := hwf.codeAdmitted
            sipCodeAdmitted := by
              intro r hr
              rcases hcode r hr with hEq | ⟨r₀, hr₀, hEq⟩
              · exact ⟨mod, hmodMem, hmodId.trans hEq.symm⟩
              · rw [← hEq]; exact hwf.sipCodeAdmitted r₀ hr₀
            schedOk := hsc'
            memOk := hwf.memOk
            ipcOk := hwf.ipcOk
            ownedInTransit := hwf.ownedInTransit
            frozenInQueueLive := hwf.frozenInQueueLive
            arenaChanRefBalance := hwf.arenaChanRefBalance
            arenaChanRefExists := hwf.arenaChanRefExists
            netDmaRequiresHolder := hwf.netDmaRequiresHolder
            gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }

  | allocSlab sip cls =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    cases ha : st.mem.allocPrivateSlab sip cls with
    | none => rw [ha] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some pair =>
      rcases pair with ⟨sid, mem'⟩
      rw [ha] at hstep; dsimp only at hstep; cases hstep
      obtain ⟨hmem', hlen, harenas, ⟨fs, hfsM, hfsId, hfsFree⟩, _, hkeep⟩ :=
        allocPrivateSlab_wellFormed hwf.memOk ha
      refine ⟨?_, hlen⟩
      exact
        { codeIdsNodup := hwf.codeIdsNodup
          codeHashesNodup := hwf.codeHashesNodup
          codeIdsLt := hwf.codeIdsLt
          codeAdmitted := hwf.codeAdmitted
          sipCodeAdmitted := hwf.sipCodeAdmitted
          schedOk := hwf.schedOk
          memOk := hmem'
          ipcOk := hwf.ipcOk
          ownedInTransit := by
            intro ch hch sid' off ta hp
            obtain ⟨⟨s, hs, hsid', ho⟩, hcnt⟩ := hwf.ownedInTransit ch hch sid' off ta hp
            have hne : s.id ≠ sid := by
              intro hEq
              have hseq := findSlab_unique hwf.memOk hs hfsM (hEq.trans hfsId.symm)
              rw [hseq, hfsFree] at ho; cases ho
            exact ⟨⟨s, hkeep s hs hne, hsid', ho⟩, hcnt⟩
          frozenInQueueLive := by rw [harenas]; exact hwf.frozenInQueueLive
          arenaChanRefBalance := by rw [harenas]; exact hwf.arenaChanRefBalance
          arenaChanRefExists := by rw [harenas]; exact hwf.arenaChanRefExists
          netDmaRequiresHolder := fun hnone =>
            allocPrivateSlab_noNetDma ha (hwf.netDmaRequiresHolder hnone)
          gpuDmaRequiresHolder := fun hnone =>
            allocPrivateSlab_noGpuDma (hwf.gpuDmaRequiresHolder hnone) ha }

  | freeSlab sip sid =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    cases hr : st.mem.releasePrivateSlab sip sid with
    | none => rw [hr] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some mem' =>
      rw [hr] at hstep; dsimp only at hstep; cases hstep
      obtain ⟨hmem', hlen, harenas, ⟨s0, hs0M, hs0Id, hs0Wr⟩, _, hkeep⟩ :=
        releasePrivateSlab_wellFormed hwf.memOk hr
      refine ⟨?_, hlen⟩
      exact
        { codeIdsNodup := hwf.codeIdsNodup
          codeHashesNodup := hwf.codeHashesNodup
          codeIdsLt := hwf.codeIdsLt
          codeAdmitted := hwf.codeAdmitted
          sipCodeAdmitted := hwf.sipCodeAdmitted
          schedOk := hwf.schedOk
          memOk := hmem'
          ipcOk := hwf.ipcOk
          ownedInTransit := by
            intro ch hch sid' off ta hp
            obtain ⟨⟨s, hs, hsid', ho⟩, hcnt⟩ := hwf.ownedInTransit ch hch sid' off ta hp
            have hne : s.id ≠ sid := by
              intro hEq
              have hseq := findSlab_unique hwf.memOk hs hs0M (hEq.trans hs0Id.symm)
              rw [hseq] at ho
              have hnw := MemPool.Slab.inTransit_not_writable ho sip
              rw [hs0Wr] at hnw; cases hnw
            exact ⟨⟨s, hkeep s hs hne, hsid', ho⟩, hcnt⟩
          frozenInQueueLive := by rw [harenas]; exact hwf.frozenInQueueLive
          arenaChanRefBalance := by rw [harenas]; exact hwf.arenaChanRefBalance
          arenaChanRefExists := by rw [harenas]; exact hwf.arenaChanRefExists
          netDmaRequiresHolder := fun hnone =>
            releasePrivateSlab_noNetDma hr (hwf.netDmaRequiresHolder hnone)
          gpuDmaRequiresHolder := fun hnone =>
            releasePrivateSlab_noGpuDma (hwf.gpuDmaRequiresHolder hnone) hr }

  | setSlabUsed sip sid used =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    cases hs : st.mem.setSlabUsedCells sip sid used with
    | none => rw [hs] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some mem' =>
      rw [hs] at hstep; dsimp only at hstep; cases hstep
      obtain ⟨hmem', hlen, harenas, hfwd⟩ := setSlabUsedCells_wellFormed hwf.memOk hs
      refine ⟨?_, hlen⟩
      exact
        { codeIdsNodup := hwf.codeIdsNodup
          codeHashesNodup := hwf.codeHashesNodup
          codeIdsLt := hwf.codeIdsLt
          codeAdmitted := hwf.codeAdmitted
          sipCodeAdmitted := hwf.sipCodeAdmitted
          schedOk := hwf.schedOk
          memOk := hmem'
          ipcOk := hwf.ipcOk
          ownedInTransit := by
            intro ch hch sid' off ta hp
            obtain ⟨⟨s, hsM, hsid', ho⟩, hcnt⟩ := hwf.ownedInTransit ch hch sid' off ta hp
            obtain ⟨s', hs', hsidEq, hoEq⟩ := hfwd s hsM
            exact ⟨⟨s', hs', hsidEq.trans hsid', hoEq.trans ho⟩, hcnt⟩
          frozenInQueueLive := by rw [harenas]; exact hwf.frozenInQueueLive
          arenaChanRefBalance := by rw [harenas]; exact hwf.arenaChanRefBalance
          arenaChanRefExists := by rw [harenas]; exact hwf.arenaChanRefExists
          netDmaRequiresHolder := fun hnone =>
            setSlabUsedCells_noNetDma hs (hwf.netDmaRequiresHolder hnone)
          gpuDmaRequiresHolder := fun hnone =>
            setSlabUsedCells_noGpuDma (hwf.gpuDmaRequiresHolder hnone) hs }

  | freezeSlab sip sid ta =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    cases hf : st.mem.freezeSlabToArena sip sid ta with
    | none => rw [hf] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some pair =>
      rcases pair with ⟨aid, mem'⟩
      rw [hf] at hstep; dsimp only at hstep; cases hstep
      obtain ⟨hmem', hlen, haidEq, harenas, ⟨s0, hs0M, hs0Id, hs0Wr⟩, _, hkeep⟩ :=
        freezeSlabToArena_wellFormed hwf.memOk hf
      refine ⟨?_, hlen⟩
      exact
        { codeIdsNodup := hwf.codeIdsNodup
          codeHashesNodup := hwf.codeHashesNodup
          codeIdsLt := hwf.codeIdsLt
          codeAdmitted := hwf.codeAdmitted
          sipCodeAdmitted := hwf.sipCodeAdmitted
          schedOk := hwf.schedOk
          memOk := hmem'
          ipcOk := hwf.ipcOk
          ownedInTransit := by
            intro ch hch sid' off ta' hp
            obtain ⟨⟨s, hs, hsid', ho⟩, hcnt⟩ := hwf.ownedInTransit ch hch sid' off ta' hp
            have hne : s.id ≠ sid := by
              intro hEq
              have hseq := findSlab_unique hwf.memOk hs hs0M (hEq.trans hs0Id.symm)
              rw [hseq] at ho
              have hnw := MemPool.Slab.inTransit_not_writable ho sip
              rw [hs0Wr] at hnw; cases hnw
            exact ⟨⟨s, hkeep s hs hne, hsid', ho⟩, hcnt⟩
          frozenInQueueLive := by
            intro ch hch aid' off ta' hp
            obtain ⟨a, ha, haid', hta'⟩ := hwf.frozenInQueueLive ch hch aid' off ta' hp
            exact ⟨a, by rw [harenas]; exact List.mem_cons_of_mem _ ha, haid', hta'⟩
          arenaChanRefBalance := by
            intro a ha ch hch
            rw [harenas] at ha
            rcases List.mem_cons.mp ha with rfl | ht
            · change countOf (ArenaRef.inChannel ch.id) [ArenaRef.sip sip] = MonitorState.queuedFrozenCount ch aid
              have hzeroL : countOf (ArenaRef.inChannel ch.id) [ArenaRef.sip sip] = 0 := by simp [countOf]
              have hzeroR : MonitorState.queuedFrozenCount ch aid = 0 := by
                rw [queuedFrozenCount_eq_zero_iff]
                intro off ta' hp
                obtain ⟨a₀, ha₀, ha₀id, _⟩ := hwf.frozenInQueueLive ch hch aid off ta' hp
                have hlt := hwf.memOk.arenaIdsLt a₀ ha₀
                rw [ha₀id, haidEq] at hlt
                exact Nat.lt_irrefl _ hlt
              rw [hzeroL, hzeroR]
            · exact hwf.arenaChanRefBalance a ht ch hch
          arenaChanRefExists := by
            intro a ha cid hmem
            rw [harenas] at ha
            rcases List.mem_cons.mp ha with rfl | ht
            · simp at hmem
            · exact hwf.arenaChanRefExists a ht cid hmem
          netDmaRequiresHolder := fun hnone =>
            freezeSlabToArena_noNetDma hf (hwf.netDmaRequiresHolder hnone)
          gpuDmaRequiresHolder := fun hnone =>
            freezeSlabToArena_noGpuDma (hwf.gpuDmaRequiresHolder hnone) hf }

  | dropArena sip aid =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    cases hr : st.mem.releaseArenaRef aid (.sip sip) with
    | none => rw [hr] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some mem' =>
      rw [hr] at hstep; dsimp only at hstep; cases hstep
      obtain ⟨hmem', hlen, a0, ha0Mem, ha0Id, _, hcases⟩ :=
        releaseArenaRef_wellFormed hwf.memOk hr
      refine ⟨?_, hlen⟩
      rcases hcases with ⟨hnil, harenas, hslabs⟩ | ⟨_, hslabs, harenas⟩
      · have hnoChanRef : ∀ cid, .inChannel cid ∉ a0.refs := by
          intro cid hm
          have hcnt : countOf (ArenaRef.inChannel cid) (eraseFirst (ArenaRef.sip sip) a0.refs) =
              countOf (ArenaRef.inChannel cid) a0.refs :=
            countOf_eraseFirst_ne (by intro hEq; cases hEq) a0.refs
          rw [hnil] at hcnt
          simp [countOf] at hcnt
          have hpos := (countOf_pos_iff_mem (.inChannel cid) a0.refs).mpr hm
          omega
        exact
          { codeIdsNodup := hwf.codeIdsNodup
            codeHashesNodup := hwf.codeHashesNodup
            codeIdsLt := hwf.codeIdsLt
            codeAdmitted := hwf.codeAdmitted
            sipCodeAdmitted := hwf.sipCodeAdmitted
            schedOk := hwf.schedOk
            memOk := hmem'
            ipcOk := hwf.ipcOk
            ownedInTransit := by
              intro ch hch sid' off ta hp
              obtain ⟨⟨s, hs, hsid', ho⟩, hcnt⟩ := hwf.ownedInTransit ch hch sid' off ta hp
              have hneFr : s.owner ≠ .frozenArena aid := by rw [ho]; intro hEq; cases hEq
              exact ⟨⟨s, by rw [hslabs]; exact List.mem_map.mpr ⟨s, hs, by simp [beq_false_of_ne hneFr]⟩,
                hsid', ho⟩, hcnt⟩
            frozenInQueueLive := by
              intro ch hch aid' off ta hp
              obtain ⟨a, ha, haid', hta⟩ := hwf.frozenInQueueLive ch hch aid' off ta hp
              have hne : a.id ≠ aid := by
                intro hEq
                have haeq := findArena_unique hwf.memOk ha ha0Mem (hEq.trans ha0Id.symm)
                subst haeq
                have hbal := hwf.arenaChanRefBalance a ha ch hch
                have hpos : 0 < MonitorState.queuedFrozenCount ch a.id :=
                  (queuedFrozenCount_pos_iff ch a.id).mpr ⟨off, ta, by rw [haid']; exact hp⟩
                rw [← hbal] at hpos
                exact hnoChanRef ch.id ((countOf_pos_iff_mem _ _).mp hpos)
              exact ⟨a, by rw [harenas]; exact List.mem_filter.mpr ⟨ha, by simp [bne, beq_false_of_ne hne]⟩,
                haid', hta⟩
            arenaChanRefBalance := by
              intro a ha ch hch
              rw [harenas] at ha
              exact hwf.arenaChanRefBalance a (List.mem_filter.mp ha).1 ch hch
            arenaChanRefExists := by
              intro a ha cid hmem
              rw [harenas] at ha
              exact hwf.arenaChanRefExists a (List.mem_filter.mp ha).1 cid hmem
            netDmaRequiresHolder := fun hnone => by
              rw [hslabs]; exact freeArenaSlabs_noNetDma (hwf.netDmaRequiresHolder hnone)
            gpuDmaRequiresHolder := fun hnone => by
              rw [hslabs]; exact freeArenaSlabs_noGpuDma (hwf.gpuDmaRequiresHolder hnone) }
      · exact
          { codeIdsNodup := hwf.codeIdsNodup
            codeHashesNodup := hwf.codeHashesNodup
            codeIdsLt := hwf.codeIdsLt
            codeAdmitted := hwf.codeAdmitted
            sipCodeAdmitted := hwf.sipCodeAdmitted
            schedOk := hwf.schedOk
            memOk := hmem'
            ipcOk := hwf.ipcOk
            ownedInTransit := by rw [hslabs]; exact hwf.ownedInTransit
            frozenInQueueLive := by
              intro ch hch aid' off ta hp
              obtain ⟨a, ha, haid', hta⟩ := hwf.frozenInQueueLive ch hch aid' off ta hp
              refine ⟨if a.id == aid then { a with refs := eraseFirst (.sip sip) a.refs } else a,
                by rw [harenas]; exact List.mem_map.mpr ⟨a, ha, rfl⟩, ?_, ?_⟩
              · split <;> exact haid'
              · split <;> exact hta
            arenaChanRefBalance := by
              intro a' ha' ch hch
              rw [harenas] at ha'
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
              by_cases heq : a.id = aid
              · simp only [heq, beq_self_eq_true, ↓reduceIte]
                rw [countOf_eraseFirst_ne (by intro hEq; cases hEq)]
                simpa [heq] using hwf.arenaChanRefBalance a ha ch hch
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
                exact hwf.arenaChanRefBalance a ha ch hch
            arenaChanRefExists := by
              intro a' ha' cid hmem
              rw [harenas] at ha'
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
              by_cases heq : a.id = aid
              · simp only [heq, beq_self_eq_true, ↓reduceIte] at hmem
                exact hwf.arenaChanRefExists a ha cid (mem_eraseFirst_subset hmem)
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hmem
                exact hwf.arenaChanRefExists a ha cid hmem
            netDmaRequiresHolder := by rw [hslabs]; exact hwf.netDmaRequiresHolder
            gpuDmaRequiresHolder := by rw [hslabs]; exact hwf.gpuDmaRequiresHolder }

  | openChannel sender receiver ta cap =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    cases ho : st.ipc.openChannel sender receiver ta cap with
    | none => rw [ho] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some pair =>
      rcases pair with ⟨cid, ipc'⟩
      rw [ho] at hstep; dsimp only at hstep; cases hstep
      obtain ⟨hipc', hcidEq, hchans⟩ := openChannel_wellTyped hwf.ipcOk ho
      refine ⟨?_, rfl⟩
      exact
        { codeIdsNodup := hwf.codeIdsNodup
          codeHashesNodup := hwf.codeHashesNodup
          codeIdsLt := hwf.codeIdsLt
          codeAdmitted := hwf.codeAdmitted
          sipCodeAdmitted := hwf.sipCodeAdmitted
          schedOk := hwf.schedOk
          memOk := hwf.memOk
          ipcOk := hipc'
          ownedInTransit := by
            intro ch hch sid off ta' hp
            rw [hchans] at hch
            rcases List.mem_cons.mp hch with rfl | ht
            · cases hp
            · exact hwf.ownedInTransit ch ht sid off ta' hp
          frozenInQueueLive := by
            intro ch hch aid off ta' hp
            rw [hchans] at hch
            rcases List.mem_cons.mp hch with rfl | ht
            · cases hp
            · exact hwf.frozenInQueueLive ch ht aid off ta' hp
          arenaChanRefBalance := by
            intro a ha ch hch
            rw [hchans] at hch
            rcases List.mem_cons.mp hch with rfl | ht
            · change countOf (.inChannel cid) a.refs = 0
              rw [countOf_eq_zero_iff_not_mem]
              intro hm
              obtain ⟨c₀, hc₀, hc₀id⟩ := hwf.arenaChanRefExists a ha cid hm
              have hlt := hwf.ipcOk.idsLt c₀ hc₀
              rw [hc₀id, hcidEq] at hlt
              exact Nat.lt_irrefl _ hlt
            · exact hwf.arenaChanRefBalance a ha ch ht
          arenaChanRefExists := by
            intro a ha cid' hm
            obtain ⟨ch, hch, hchid⟩ := hwf.arenaChanRefExists a ha cid' hm
            exact ⟨ch, by rw [hchans]; exact List.mem_cons_of_mem _ hch, hchid⟩
          netDmaRequiresHolder := hwf.netDmaRequiresHolder
          gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }

  | sendFrozen sender cid aid offset ta =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    cases hfa : st.mem.findArena? aid with
    | none => rw [hfa] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some arena =>
      rw [hfa] at hstep; dsimp only at hstep
      split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
      rename_i hcapOk
      cases he : st.ipc.enqueue sender cid (.frozen aid offset ta) with
      | none => rw [he] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | some pair =>
        rcases pair with ⟨ch', ipc'⟩
        rw [he] at hstep; dsimp only at hstep
        cases ha : st.mem.addArenaRef aid (.inChannel cid) with
        | none => rw [ha] at hstep; cases hstep; exact ⟨hwf, rfl⟩
        | some mem' =>
          rw [ha] at hstep; dsimp only at hstep; cases hstep
          obtain ⟨harenaMem, harenaId⟩ := mem_of_find?_eq_some hfa
          simp only [beq_iff_eq] at harenaId
          simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hcapOk
          have harenaTa : arena.typeAddr = ta := hcapOk.2
          obtain ⟨hipc', ch, hchMem, hchId, _, _, _, rfl, hchans⟩ := enqueue_wellTyped hwf.ipcOk he
          obtain ⟨hmem', hslabs, harenas⟩ := addArenaRef_wellFormed hwf.memOk ha
          obtain ⟨hsc', hcode⟩ := wakeBlockedRecv_wellFormed st.sched ch.receiver cid hwf.schedOk
          refine ⟨?_, by rw [hslabs]⟩
          exact
            { codeIdsNodup := hwf.codeIdsNodup
              codeHashesNodup := hwf.codeHashesNodup
              codeIdsLt := hwf.codeIdsLt
              codeAdmitted := hwf.codeAdmitted
              sipCodeAdmitted := by
                intro r hr
                obtain ⟨r₀, hr₀, _, hEq⟩ := hcode r hr
                rw [← hEq]; exact hwf.sipCodeAdmitted r₀ hr₀
              schedOk := hsc'
              memOk := hmem'
              ipcOk := hipc'
              ownedInTransit := by
                intro c' hc' sid off ta' hp
                rw [hchans] at hc'
                obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
                by_cases hceq : c.id = cid
                · simp only [hceq, beq_self_eq_true, ↓reduceIte, List.mem_append,
                    List.mem_singleton] at hp ⊢
                  rcases hp with hpOld | hEq
                  · obtain ⟨hsl, hcnt⟩ := hwf.ownedInTransit ch hchMem sid off ta' hpOld
                    refine ⟨by rw [hslabs]; exact hsl, ?_⟩
                    rw [queuedOwnedCount_append]; simp [hcnt]
                  · cases hEq
                · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp ⊢
                  rw [hslabs]; exact hwf.ownedInTransit c hc sid off ta' hp
              frozenInQueueLive := by
                intro c' hc' aid' off' ta' hp
                rw [hchans] at hc'
                obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
                by_cases hceq : c.id = cid
                · simp only [hceq, beq_self_eq_true, ↓reduceIte, List.mem_append,
                    List.mem_singleton] at hp
                  rcases hp with hpOld | hEq
                  · obtain ⟨a, haM, haid', hta'⟩ := hwf.frozenInQueueLive ch hchMem aid' off' ta' hpOld
                    refine ⟨if a.id == aid then { a with refs := .inChannel cid :: a.refs } else a,
                      by rw [harenas]; exact List.mem_map.mpr ⟨a, haM, rfl⟩, ?_, ?_⟩
                    · split <;> exact haid'
                    · split <;> exact hta'
                  · cases hEq
                    exact ⟨{ arena with refs := .inChannel cid :: arena.refs },
                      by rw [harenas]; exact List.mem_map.mpr ⟨arena, harenaMem, by simp [harenaId]⟩,
                      harenaId, harenaTa⟩
                · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp
                  obtain ⟨a, haM, haid', hta'⟩ := hwf.frozenInQueueLive c hc aid' off' ta' hp
                  refine ⟨if a.id == aid then { a with refs := .inChannel cid :: a.refs } else a,
                    by rw [harenas]; exact List.mem_map.mpr ⟨a, haM, rfl⟩, ?_, ?_⟩
                  · split <;> exact haid'
                  · split <;> exact hta'
              arenaChanRefBalance := by
                intro a' ha' c' hc'
                rw [harenas] at ha'; rw [hchans] at hc'
                obtain ⟨a, haM, rfl⟩ := List.mem_map.mp ha'
                obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
                by_cases haeq : a.id = aid <;> by_cases hceq : c.id = cid
                · simp only [haeq, hceq, beq_self_eq_true, ↓reduceIte]
                  rw [queuedFrozenCount_append]
                  have hchRef : ArenaRef.inChannel ch.id = .inChannel cid := by rw [hchId]
                  rw [hchRef, countOf_cons_self, ← hchRef]
                  simp only [beq_self_eq_true, ↓reduceIte]
                  have hbal := hwf.arenaChanRefBalance a haM ch hchMem
                  rw [haeq] at hbal
                  omega
                · simp only [haeq, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hceq,
                    Bool.false_eq_true]
                  rw [countOf_cons_ne (fun hEq => by cases hEq; exact hceq rfl)]
                  simpa [haeq] using hwf.arenaChanRefBalance a haM c hcM
                · simp only [beq_false_of_ne haeq, Bool.false_eq_true, ↓reduceIte, hceq,
                    beq_self_eq_true]
                  rw [queuedFrozenCount_append]
                  have hne' : (aid == a.id) = false := beq_false_of_ne (Ne.symm haeq)
                  simp only [hne', Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                  exact hwf.arenaChanRefBalance a haM ch hchMem
                · simp only [beq_false_of_ne haeq, beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]
                  exact hwf.arenaChanRefBalance a haM c hcM
              arenaChanRefExists := by
                intro a' ha' cid' hm
                rw [harenas] at ha'
                obtain ⟨a, haM, rfl⟩ := List.mem_map.mp ha'
                by_cases haeq : a.id = aid
                · simp only [haeq, beq_self_eq_true, ↓reduceIte, List.mem_cons] at hm
                  rcases hm with hEq | ht
                  · cases hEq
                    exact ⟨{ ch with queue := ch.queue ++ [.frozen aid offset ta] },
                      by rw [hchans]; exact List.mem_map.mpr ⟨ch, hchMem, by simp [hchId]⟩, hchId⟩
                  · obtain ⟨c, hcM, hcid'⟩ := hwf.arenaChanRefExists a haM cid' ht
                    refine ⟨if c.id == cid then { ch with queue := ch.queue ++ [.frozen aid offset ta] } else c,
                      by rw [hchans]; exact List.mem_map.mpr ⟨c, hcM, rfl⟩, ?_⟩
                    by_cases hceq : c.id = cid
                    · simp only [hceq, beq_self_eq_true, ↓reduceIte]; exact hchId.trans (hceq.symm.trans hcid')
                    · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]; exact hcid'
                · simp only [beq_false_of_ne haeq, Bool.false_eq_true, ↓reduceIte] at hm
                  obtain ⟨c, hcM, hcid'⟩ := hwf.arenaChanRefExists a haM cid' hm
                  refine ⟨if c.id == cid then { ch with queue := ch.queue ++ [.frozen aid offset ta] } else c,
                    by rw [hchans]; exact List.mem_map.mpr ⟨c, hcM, rfl⟩, ?_⟩
                  by_cases hceq : c.id = cid
                  · simp only [hceq, beq_self_eq_true, ↓reduceIte]; exact hchId.trans (hceq.symm.trans hcid')
                  · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]; exact hcid'
              netDmaRequiresHolder := by rw [hslabs]; exact hwf.netDmaRequiresHolder
              gpuDmaRequiresHolder := by rw [hslabs]; exact hwf.gpuDmaRequiresHolder }

  | sendOwned sender cid sid offset ta =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    cases he : st.ipc.enqueue sender cid (.owned sid offset ta) with
    | none => rw [he] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some pair =>
      rcases pair with ⟨ch', ipc'⟩
      rw [he] at hstep; dsimp only at hstep
      cases hd : st.mem.detachForChannel sender sid cid with
      | none => rw [hd] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | some mem' =>
        rw [hd] at hstep; dsimp only at hstep; cases hstep
        obtain ⟨hipc', ch, hchMem, hchId, _, _, _, rfl, hchans⟩ := enqueue_wellTyped hwf.ipcOk he
        obtain ⟨hmem', hlen, harenas, ⟨s0, hs0M, hs0Id, hs0Wr⟩, ⟨sTr, hsTrM, hsTrId, hsTrOwn⟩, hkeep⟩ :=
          detachForChannel_wellFormed hwf.memOk hd
        obtain ⟨hsc', hcode⟩ := wakeBlockedRecv_wellFormed st.sched ch.receiver cid hwf.schedOk
        have hnotInQueue : ∀ c ∈ st.ipc.channels, ∀ off' ta', Payload.owned sid off' ta' ∉ c.queue := by
          intro c hc off' ta' hp
          obtain ⟨⟨s, hsM, hsid, ho⟩, _⟩ := hwf.ownedInTransit c hc sid off' ta' hp
          have hseq := findSlab_unique hwf.memOk hsM hs0M (hsid.trans hs0Id.symm)
          rw [hseq] at ho
          have hnw := MemPool.Slab.inTransit_not_writable ho sender
          rw [hs0Wr] at hnw; cases hnw
        have hzeroCnt : MonitorState.queuedOwnedCount ch sid = 0 := by
          cases hz : MonitorState.queuedOwnedCount ch sid with
          | zero => rfl
          | succ k =>
            obtain ⟨off', ta', hp⟩ := (queuedOwnedCount_pos_iff ch sid).mp (by omega)
            exact False.elim (hnotInQueue ch hchMem off' ta' hp)
        refine ⟨?_, hlen⟩
        exact
          { codeIdsNodup := hwf.codeIdsNodup
            codeHashesNodup := hwf.codeHashesNodup
            codeIdsLt := hwf.codeIdsLt
            codeAdmitted := hwf.codeAdmitted
            sipCodeAdmitted := by
              intro r hr
              obtain ⟨r₀, hr₀, _, hEq⟩ := hcode r hr
              rw [← hEq]; exact hwf.sipCodeAdmitted r₀ hr₀
            schedOk := hsc'
            memOk := hmem'
            ipcOk := hipc'
            ownedInTransit := by
              intro c' hc' sid' off' ta' hp
              rw [hchans] at hc'
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
              by_cases hceq : c.id = cid
              · simp only [hceq, beq_self_eq_true, ↓reduceIte, List.mem_append,
                  List.mem_singleton] at hp ⊢
                rcases hp with hpOld | hEq
                · have hne : sid' ≠ sid := by
                    intro heq'; subst heq'; exact hnotInQueue ch hchMem off' ta' hpOld
                  obtain ⟨⟨s, hsM, hsid', ho⟩, hcnt⟩ := hwf.ownedInTransit ch hchMem sid' off' ta' hpOld
                  refine ⟨⟨s, hkeep s hsM (by rw [hsid']; exact hne), hsid', ho⟩, ?_⟩
                  rw [queuedOwnedCount_append]
                  have hneB : (sid == sid') = false := beq_false_of_ne (Ne.symm hne)
                  simp [hneB, hcnt]
                · cases hEq
                  refine ⟨⟨sTr, hsTrM, hsTrId, by rw [hsTrOwn, hchId]⟩, ?_⟩
                  rw [queuedOwnedCount_append]; simp [hzeroCnt]
              · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp ⊢
                have hne : sid' ≠ sid := by
                  intro heq'; subst heq'; exact hnotInQueue c hc off' ta' hp
                obtain ⟨⟨s, hsM, hsid', ho⟩, hcnt⟩ := hwf.ownedInTransit c hc sid' off' ta' hp
                exact ⟨⟨s, hkeep s hsM (by rw [hsid']; exact hne), hsid', ho⟩, hcnt⟩
            frozenInQueueLive := by
              intro c' hc' aid' off' ta' hp
              rw [harenas]; rw [hchans] at hc'
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
              by_cases hceq : c.id = cid
              · simp only [hceq, beq_self_eq_true, ↓reduceIte, List.mem_append,
                  List.mem_singleton] at hp
                rcases hp with hpOld | hEq
                · exact hwf.frozenInQueueLive ch hchMem aid' off' ta' hpOld
                · cases hEq
              · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp
                exact hwf.frozenInQueueLive c hc aid' off' ta' hp
            arenaChanRefBalance := by
              intro a ha c' hc'
              rw [harenas] at ha; rw [hchans] at hc'
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
              by_cases hceq : c.id = cid
              · simp only [hceq, beq_self_eq_true, ↓reduceIte]
                rw [queuedFrozenCount_append]; simp only [Nat.add_zero]
                exact hwf.arenaChanRefBalance a ha ch hchMem
              · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]
                exact hwf.arenaChanRefBalance a ha c hc
            arenaChanRefExists := by
              intro a ha cid' hm
              rw [harenas] at ha
              obtain ⟨c, hc, hcid'⟩ := hwf.arenaChanRefExists a ha cid' hm
              refine ⟨if c.id == cid then { ch with queue := ch.queue ++ [.owned sid offset ta] } else c,
                by rw [hchans]; exact List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
              by_cases hceq : c.id = cid
              · simp only [hceq, beq_self_eq_true, ↓reduceIte]; exact hchId.trans (hceq.symm.trans hcid')
              · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]; exact hcid'
            netDmaRequiresHolder := fun hnone =>
              detachForChannel_noNetDma hd (hwf.netDmaRequiresHolder hnone)
            gpuDmaRequiresHolder := fun hnone =>
              detachForChannel_noGpuDma (hwf.gpuDmaRequiresHolder hnone) hd }

  | sendWord sender cid val ta =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    cases he : st.ipc.enqueue sender cid (.inlineWord val ta) with
    | none => rw [he] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some pair =>
      rcases pair with ⟨ch', ipc'⟩
      rw [he] at hstep; dsimp only at hstep; cases hstep
      obtain ⟨hipc', ch, hchMem, hchId, _, _, _, rfl, hchans⟩ := enqueue_wellTyped hwf.ipcOk he
      obtain ⟨hsc', hcode⟩ := wakeBlockedRecv_wellFormed st.sched ch.receiver cid hwf.schedOk
      refine ⟨?_, rfl⟩
      exact
        { codeIdsNodup := hwf.codeIdsNodup
          codeHashesNodup := hwf.codeHashesNodup
          codeIdsLt := hwf.codeIdsLt
          codeAdmitted := hwf.codeAdmitted
          sipCodeAdmitted := by
            intro r hr
            obtain ⟨r₀, hr₀, _, hEq⟩ := hcode r hr
            rw [← hEq]; exact hwf.sipCodeAdmitted r₀ hr₀
          schedOk := hsc'
          memOk := hwf.memOk
          ipcOk := hipc'
          ownedInTransit := by
            intro c' hc' sid off ta' hp
            rw [hchans] at hc'
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
            by_cases hceq : c.id = cid
            · simp only [hceq, beq_self_eq_true, ↓reduceIte, List.mem_append,
                List.mem_singleton] at hp ⊢
              rcases hp with hpOld | hEq
              · obtain ⟨hsl, hcnt⟩ := hwf.ownedInTransit ch hchMem sid off ta' hpOld
                exact ⟨hsl, by rw [queuedOwnedCount_append]; simp [hcnt]⟩
              · cases hEq
            · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp ⊢
              exact hwf.ownedInTransit c hc sid off ta' hp
          frozenInQueueLive := by
            intro c' hc' aid off ta' hp
            rw [hchans] at hc'
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
            by_cases hceq : c.id = cid
            · simp only [hceq, beq_self_eq_true, ↓reduceIte, List.mem_append,
                List.mem_singleton] at hp
              rcases hp with hpOld | hEq
              · exact hwf.frozenInQueueLive ch hchMem aid off ta' hpOld
              · cases hEq
            · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp
              exact hwf.frozenInQueueLive c hc aid off ta' hp
          arenaChanRefBalance := by
            intro a ha c' hc'
            rw [hchans] at hc'
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
            by_cases hceq : c.id = cid
            · simp only [hceq, beq_self_eq_true, ↓reduceIte]
              rw [queuedFrozenCount_append]; simp only [Nat.add_zero]
              exact hwf.arenaChanRefBalance a ha ch hchMem
            · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]
              exact hwf.arenaChanRefBalance a ha c hc
          arenaChanRefExists := by
            intro a ha cid' hm
            obtain ⟨c, hc, hcid'⟩ := hwf.arenaChanRefExists a ha cid' hm
            refine ⟨if c.id == cid then { ch with queue := ch.queue ++ [.inlineWord val ta] } else c,
              by rw [hchans]; exact List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
            by_cases hceq : c.id = cid
            · simp only [hceq, beq_self_eq_true, ↓reduceIte]; exact hchId.trans (hceq.symm.trans hcid')
            · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]; exact hcid'
          netDmaRequiresHolder := hwf.netDmaRequiresHolder
          gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }

  | recvMsg receiver cid recvCls =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    cases hdq : st.ipc.dequeue receiver cid with
    | badCapability => rw [hdq] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | empty cl =>
      rw [hdq] at hstep
      cases cl with
      | true => dsimp only at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | false =>
        dsimp only at hstep
        cases hb : st.sched.blockRecv receiver cid with
        | none => rw [hb] at hstep; cases hstep; exact ⟨hwf, rfl⟩
        | some sched' =>
          rw [hb] at hstep; dsimp only at hstep; cases hstep
          obtain ⟨hsc', hcode⟩ := blockRecv_wellFormed hwf.schedOk hb
          refine ⟨?_, rfl⟩
          exact
            { codeIdsNodup := hwf.codeIdsNodup
              codeHashesNodup := hwf.codeHashesNodup
              codeIdsLt := hwf.codeIdsLt
              codeAdmitted := hwf.codeAdmitted
              sipCodeAdmitted := by
                intro r hr
                obtain ⟨r₀, hr₀, _, hEq⟩ := hcode r hr
                rw [← hEq]; exact hwf.sipCodeAdmitted r₀ hr₀
              schedOk := hsc'
              memOk := hwf.memOk
              ipcOk := hwf.ipcOk
              ownedInTransit := hwf.ownedInTransit
              frozenInQueueLive := hwf.frozenInQueueLive
              arenaChanRefBalance := hwf.arenaChanRefBalance
              arenaChanRefExists := hwf.arenaChanRefExists
              netDmaRequiresHolder := hwf.netDmaRequiresHolder
              gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }
    | msg payload ipc' =>
      rw [hdq] at hstep; dsimp only at hstep
      obtain ⟨hipc', ch, hchMem, rest, hchId, _, hqEq, _, hchans⟩ :=
        dequeue_wellTyped hwf.ipcOk hdq
      cases payload with
      | inlineWord val ta =>
        dsimp only at hstep; cases hstep
        refine ⟨?_, rfl⟩
        exact
          { codeIdsNodup := hwf.codeIdsNodup
            codeHashesNodup := hwf.codeHashesNodup
            codeIdsLt := hwf.codeIdsLt
            codeAdmitted := hwf.codeAdmitted
            sipCodeAdmitted := hwf.sipCodeAdmitted
            schedOk := hwf.schedOk
            memOk := hwf.memOk
            ipcOk := hipc'
            ownedInTransit := by
              intro c' hc' sid off ta' hp
              rw [hchans] at hc'
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
              by_cases hceq : c.id = cid
              · simp only [hceq, beq_self_eq_true, ↓reduceIte] at hp ⊢
                obtain ⟨hsl, hcnt⟩ := hwf.ownedInTransit ch hchMem sid off ta'
                  (by rw [hqEq]; exact List.mem_cons_of_mem _ hp)
                refine ⟨hsl, ?_⟩
                unfold MonitorState.queuedOwnedCount at hcnt ⊢
                rw [hqEq] at hcnt; simpa using hcnt
              · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp ⊢
                exact hwf.ownedInTransit c hc sid off ta' hp
            frozenInQueueLive := by
              intro c' hc' aid off ta' hp
              rw [hchans] at hc'
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
              by_cases hceq : c.id = cid
              · simp only [hceq, beq_self_eq_true, ↓reduceIte] at hp
                exact hwf.frozenInQueueLive ch hchMem aid off ta'
                  (by rw [hqEq]; exact List.mem_cons_of_mem _ hp)
              · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp
                exact hwf.frozenInQueueLive c hc aid off ta' hp
            arenaChanRefBalance := by
              intro a ha c' hc'
              rw [hchans] at hc'
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
              by_cases hceq : c.id = cid
              · simp only [hceq, beq_self_eq_true, ↓reduceIte]
                have hbal := hwf.arenaChanRefBalance a ha ch hchMem
                have hcons := queuedFrozenCount_cons_inline ch val ta rest a.id hqEq
                rw [← hcons]; exact hbal
              · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]
                exact hwf.arenaChanRefBalance a ha c hc
            arenaChanRefExists := by
              intro a ha cid' hm
              obtain ⟨c, hc, hcid'⟩ := hwf.arenaChanRefExists a ha cid' hm
              refine ⟨if c.id == cid then { ch with queue := rest } else c,
                by rw [hchans]; exact List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
              by_cases hceq : c.id = cid
              · simp only [hceq, beq_self_eq_true, ↓reduceIte]; exact hchId.trans (hceq.symm.trans hcid')
              · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]; exact hcid'
            netDmaRequiresHolder := hwf.netDmaRequiresHolder
            gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }
      | frozen aid off ta =>
        dsimp only at hstep
        cases hm : st.mem.moveArenaRef aid (.inChannel cid) (.sip receiver) with
        | none => rw [hm] at hstep; cases hstep; exact ⟨hwf, rfl⟩
        | some mem' =>
          rw [hm] at hstep; dsimp only at hstep; cases hstep
          obtain ⟨hmem', hslabs, harenas⟩ := moveArenaRef_wellFormed hwf.memOk hm
          refine ⟨?_, by rw [hslabs]⟩
          exact
            { codeIdsNodup := hwf.codeIdsNodup
              codeHashesNodup := hwf.codeHashesNodup
              codeIdsLt := hwf.codeIdsLt
              codeAdmitted := hwf.codeAdmitted
              sipCodeAdmitted := hwf.sipCodeAdmitted
              schedOk := hwf.schedOk
              memOk := hmem'
              ipcOk := hipc'
              ownedInTransit := by
                intro c' hc' sid off' ta' hp
                rw [hslabs]; rw [hchans] at hc'
                obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
                by_cases hceq : c.id = cid
                · simp only [hceq, beq_self_eq_true, ↓reduceIte] at hp ⊢
                  obtain ⟨hsl, hcnt⟩ := hwf.ownedInTransit ch hchMem sid off' ta'
                    (by rw [hqEq]; exact List.mem_cons_of_mem _ hp)
                  refine ⟨hsl, ?_⟩
                  unfold MonitorState.queuedOwnedCount at hcnt ⊢
                  rw [hqEq] at hcnt; simpa using hcnt
                · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp ⊢
                  exact hwf.ownedInTransit c hc sid off' ta' hp
              frozenInQueueLive := by
                intro c' hc' aid' off' ta' hp
                rw [hchans] at hc'
                obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
                have hex : ∃ a ∈ st.mem.arenas, a.id = aid' ∧ a.typeAddr = ta' := by
                  by_cases hceq : c.id = cid
                  · simp only [hceq, beq_self_eq_true, ↓reduceIte] at hp
                    exact hwf.frozenInQueueLive ch hchMem aid' off' ta'
                      (by rw [hqEq]; exact List.mem_cons_of_mem _ hp)
                  · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp
                    exact hwf.frozenInQueueLive c hc aid' off' ta' hp
                obtain ⟨a, haM, haid', hta'⟩ := hex
                refine ⟨if a.id == aid then { a with refs := .sip receiver :: eraseFirst (.inChannel cid) a.refs } else a,
                  by rw [harenas]; exact List.mem_map.mpr ⟨a, haM, rfl⟩, ?_, ?_⟩
                · split <;> exact haid'
                · split <;> exact hta'
              arenaChanRefBalance := by
                intro a' ha' c' hc'
                rw [harenas] at ha'; rw [hchans] at hc'
                obtain ⟨a, haM, rfl⟩ := List.mem_map.mp ha'
                obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
                by_cases haeq : a.id = aid <;> by_cases hceq : c.id = cid
                · have hbal := hwf.arenaChanRefBalance a haM ch hchMem
                  have hcons := queuedFrozenCount_cons_frozen ch aid off ta rest a.id hqEq
                  simp only [haeq, beq_self_eq_true, ↓reduceIte] at hcons
                  simp only [haeq, hceq, beq_self_eq_true, ↓reduceIte]
                  rw [countOf_cons_ne (by intro hEq; cases hEq)]
                  have hchRef : ArenaRef.inChannel ch.id = .inChannel cid := by rw [hchId]
                  rw [hchRef, countOf_eraseFirst_self, ← hchRef]
                  rw [haeq] at hbal
                  omega
                · simp only [haeq, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hceq,
                    Bool.false_eq_true]
                  rw [countOf_cons_ne (by intro hEq; cases hEq),
                    countOf_eraseFirst_ne (fun hEq => by cases hEq; exact hceq rfl)]
                  simpa [haeq] using hwf.arenaChanRefBalance a haM c hcM
                · simp only [beq_false_of_ne haeq, Bool.false_eq_true, ↓reduceIte, hceq,
                    beq_self_eq_true]
                  have hbal := hwf.arenaChanRefBalance a haM ch hchMem
                  have hcons := queuedFrozenCount_cons_frozen ch aid off ta rest a.id hqEq
                  have hneB : (aid == a.id) = false := beq_false_of_ne (Ne.symm haeq)
                  simp only [hneB, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcons
                  rw [← hcons]; exact hbal
                · simp only [beq_false_of_ne haeq, beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]
                  exact hwf.arenaChanRefBalance a haM c hcM
              arenaChanRefExists := by
                intro a' ha' cid' hm
                rw [harenas] at ha'
                obtain ⟨a, haM, rfl⟩ := List.mem_map.mp ha'
                have hmOld : .inChannel cid' ∈ a.refs := by
                  by_cases haeq : a.id = aid
                  · simp only [haeq, beq_self_eq_true, ↓reduceIte, List.mem_cons] at hm
                    rcases hm with hEq | ht
                    · cases hEq
                    · exact mem_eraseFirst_subset ht
                  · simp only [beq_false_of_ne haeq, Bool.false_eq_true, ↓reduceIte] at hm
                    exact hm
                obtain ⟨c, hcM, hcid'⟩ := hwf.arenaChanRefExists a haM cid' hmOld
                refine ⟨if c.id == cid then { ch with queue := rest } else c,
                  by rw [hchans]; exact List.mem_map.mpr ⟨c, hcM, rfl⟩, ?_⟩
                by_cases hceq : c.id = cid
                · simp only [hceq, beq_self_eq_true, ↓reduceIte]; exact hchId.trans (hceq.symm.trans hcid')
                · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]; exact hcid'
              netDmaRequiresHolder := by rw [hslabs]; exact hwf.netDmaRequiresHolder
              gpuDmaRequiresHolder := by rw [hslabs]; exact hwf.gpuDmaRequiresHolder }
      | owned sid off ta =>
        dsimp only at hstep
        cases ha : st.mem.attachFromChannel receiver sid cid recvCls with
        | none => rw [ha] at hstep; cases hstep; exact ⟨hwf, rfl⟩
        | some mem' =>
          rw [ha] at hstep; dsimp only at hstep; cases hstep
          obtain ⟨hmem', hlen, harenas, _, hkeep⟩ := attachFromChannel_wellFormed hwf.memOk ha
          obtain ⟨⟨sTr0, hsTr0M, hsTr0Id, hsTr0Own⟩, hcnt0⟩ :=
            hwf.ownedInTransit ch hchMem sid off ta (by rw [hqEq]; exact List.mem_cons_self)
          have hrestNoSid : ∀ off' ta', Payload.owned sid off' ta' ∉ rest := by
            intro off' ta' hm
            have hpos : 0 < MonitorState.queuedOwnedCount { ch with queue := rest } sid :=
              (queuedOwnedCount_pos_iff _ _).mpr ⟨off', ta', hm⟩
            unfold MonitorState.queuedOwnedCount at hcnt0 hpos
            dsimp only at hpos
            rw [hqEq, List.filter_cons] at hcnt0
            simp only [beq_self_eq_true, ↓reduceIte, List.length_cons] at hcnt0
            omega
          refine ⟨?_, hlen⟩
          exact
            { codeIdsNodup := hwf.codeIdsNodup
              codeHashesNodup := hwf.codeHashesNodup
              codeIdsLt := hwf.codeIdsLt
              codeAdmitted := hwf.codeAdmitted
              sipCodeAdmitted := hwf.sipCodeAdmitted
              schedOk := hwf.schedOk
              memOk := hmem'
              ipcOk := hipc'
              ownedInTransit := by
                intro c' hc' sid' off' ta' hp
                rw [hchans] at hc'
                obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
                by_cases hceq : c.id = cid
                · simp only [hceq, beq_self_eq_true, ↓reduceIte] at hp ⊢
                  have hne : sid' ≠ sid := by
                    intro hEq; subst hEq; exact hrestNoSid off' ta' hp
                  obtain ⟨⟨s, hsM, hsid', ho⟩, hcnt⟩ := hwf.ownedInTransit ch hchMem sid' off' ta'
                    (by rw [hqEq]; exact List.mem_cons_of_mem _ hp)
                  refine ⟨⟨s, hkeep s hsM (by rw [hsid']; exact hne), hsid', ho⟩, ?_⟩
                  unfold MonitorState.queuedOwnedCount at hcnt ⊢
                  rw [hqEq, List.filter_cons] at hcnt
                  have hneB : (sid == sid') = false := beq_false_of_ne (Ne.symm hne)
                  simpa [hneB] using hcnt
                · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp ⊢
                  obtain ⟨⟨s, hsM, hsid', ho⟩, hcnt⟩ := hwf.ownedInTransit c hc sid' off' ta' hp
                  have hne : sid' ≠ sid := by
                    intro hEq; subst hEq
                    have hseq := findSlab_unique hwf.memOk hsM hsTr0M (hsid'.trans hsTr0Id.symm)
                    rw [hseq, hsTr0Own] at ho
                    injection ho with hcidEq
                    exact hceq (hcidEq.symm.trans hchId)
                  exact ⟨⟨s, hkeep s hsM (by rw [hsid']; exact hne), hsid', ho⟩, hcnt⟩
              frozenInQueueLive := by
                intro c' hc' aid' off' ta' hp
                rw [harenas]; rw [hchans] at hc'
                obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
                by_cases hceq : c.id = cid
                · simp only [hceq, beq_self_eq_true, ↓reduceIte] at hp
                  exact hwf.frozenInQueueLive ch hchMem aid' off' ta'
                    (by rw [hqEq]; exact List.mem_cons_of_mem _ hp)
                · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp
                  exact hwf.frozenInQueueLive c hc aid' off' ta' hp
              arenaChanRefBalance := by
                intro a ha c' hc'
                rw [harenas] at ha; rw [hchans] at hc'
                obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
                by_cases hceq : c.id = cid
                · simp only [hceq, beq_self_eq_true, ↓reduceIte]
                  have hbal := hwf.arenaChanRefBalance a ha ch hchMem
                  have hcons := queuedFrozenCount_cons_owned ch sid off ta rest a.id hqEq
                  rw [← hcons]; exact hbal
                · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]
                  exact hwf.arenaChanRefBalance a ha c hc
              arenaChanRefExists := by
                intro a ha cid' hm
                rw [harenas] at ha
                obtain ⟨c, hc, hcid'⟩ := hwf.arenaChanRefExists a ha cid' hm
                refine ⟨if c.id == cid then { ch with queue := rest } else c,
                  by rw [hchans]; exact List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
                by_cases hceq : c.id = cid
                · simp only [hceq, beq_self_eq_true, ↓reduceIte]; exact hchId.trans (hceq.symm.trans hcid')
                · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]; exact hcid'
              netDmaRequiresHolder := fun hnone =>
                attachFromChannel_noNetDma ha (hwf.netDmaRequiresHolder hnone)
              gpuDmaRequiresHolder := fun hnone =>
                attachFromChannel_noGpuDma (hwf.gpuDmaRequiresHolder hnone) ha }

  | closeChannel cid =>
    simp only [MonitorState.step] at hstep
    cases hc : st.ipc.closeChannel cid with
    | none => rw [hc] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some pair =>
      rcases pair with ⟨drained, ipc'⟩
      rw [hc] at hstep; dsimp only at hstep; cases hstep
      obtain ⟨hipc', hchans⟩ := closeChannel_wellTyped hwf.ipcOk hc
      obtain ⟨hmem', hlen, hkeep, hmapA, hexA⟩ := reclaimChannel_props hwf.memOk cid
      obtain ⟨hsc', hcode⟩ := wakeChannelClosed_wellFormed st.sched cid hwf.schedOk
      refine ⟨?_, hlen⟩
      exact
        { codeIdsNodup := hwf.codeIdsNodup
          codeHashesNodup := hwf.codeHashesNodup
          codeIdsLt := hwf.codeIdsLt
          codeAdmitted := hwf.codeAdmitted
          sipCodeAdmitted := by
            intro r hr
            obtain ⟨r₀, hr₀, _, hEq⟩ := hcode r hr
            rw [← hEq]; exact hwf.sipCodeAdmitted r₀ hr₀
          schedOk := hsc'
          memOk := hmem'
          ipcOk := hipc'
          ownedInTransit := by
            intro c' hc' sid off ta hp
            rw [hchans] at hc'
            obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
            by_cases hceq : c.id = cid
            · simp [hceq] at hp
            · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp ⊢
              obtain ⟨⟨s, hsM, hsid, ho⟩, hcnt⟩ := hwf.ownedInTransit c hcM sid off ta hp
              have hnotTr : s.owner ≠ .inTransit cid := by rw [ho]; intro hEq; cases hEq; exact hceq rfl
              have hnotFr : ∀ aid, s.owner ≠ .frozenArena aid := by rw [ho]; intro aid hEq; cases hEq
              exact ⟨⟨s, hkeep s hsM hnotTr hnotFr, hsid, ho⟩, hcnt⟩
          frozenInQueueLive := by
            intro c' hc' aid off ta hp
            rw [hchans] at hc'
            obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
            by_cases hceq : c.id = cid
            · simp [hceq] at hp
            · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte] at hp
              obtain ⟨a₀, ha₀, ha₀id, hta⟩ := hwf.frozenInQueueLive c hcM aid off ta hp
              have hpos : 0 < MonitorState.queuedFrozenCount c a₀.id :=
                (queuedFrozenCount_pos_iff c a₀.id).mpr ⟨off, ta, by rw [ha₀id]; exact hp⟩
              have hbal := hwf.arenaChanRefBalance a₀ ha₀ c hcM
              rw [← hbal] at hpos
              have hin : .inChannel c.id ∈ a₀.refs := (countOf_pos_iff_mem _ _).mp hpos
              have hinF : .inChannel c.id ∈ a₀.refs.filter (fun r => r != .inChannel cid) :=
                List.mem_filter.mpr ⟨hin, by simp [bne, beq_false_of_ne (show ArenaRef.inChannel c.id ≠ .inChannel cid from fun h => hceq (by cases h; rfl))]⟩
              have hneF : a₀.refs.filter (fun r => r != .inChannel cid) ≠ [] := by
                intro hnil; rw [hnil] at hinF; cases hinF
              obtain ⟨a', ha', ha'id, ha'ta, _⟩ := hexA a₀ ha₀ hneF
              exact ⟨a', ha', ha'id.trans ha₀id, ha'ta.trans hta⟩
          arenaChanRefBalance := by
            intro a' ha' c' hc'
            obtain ⟨a₀, ha₀, ha'id, _, hrefs⟩ := hmapA a' ha'
            rw [hchans] at hc'
            obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hc'
            by_cases hceq : c.id = cid
            · simp only [hceq, beq_self_eq_true, ↓reduceIte]
              rw [hrefs, queuedFrozenCount_empty _ _ rfl]
              exact countOf_filter_eq (.inChannel cid) a₀.refs
            · simp only [beq_false_of_ne hceq, Bool.false_eq_true, ↓reduceIte]
              rw [hrefs, ha'id, countOf_filter_ne (fun hEq => hceq (by cases hEq; rfl))]
              exact hwf.arenaChanRefBalance a₀ ha₀ c hcM
          arenaChanRefExists := by
            intro a' ha' cid' hm
            obtain ⟨a₀, ha₀, _, _, hrefs⟩ := hmapA a' ha'
            rw [hrefs] at hm
            obtain ⟨c, hcM, hcid'⟩ := hwf.arenaChanRefExists a₀ ha₀ cid' (List.mem_filter.mp hm).1
            exact ⟨if c.id == cid then { c with closed := true, senderClosed := true, queue := [] } else c,
              by rw [hchans]; exact List.mem_map.mpr ⟨c, hcM, rfl⟩,
              by split <;> exact hcid'⟩
          netDmaRequiresHolder := fun hnone =>
            reclaimChannel_noNetDma (hwf.netDmaRequiresHolder hnone)
          gpuDmaRequiresHolder := fun hnone =>
            reclaimChannel_noGpuDma cid (hwf.gpuDmaRequiresHolder hnone) }

  | dispatch core =>
    simp only [MonitorState.step] at hstep
    cases hd : st.sched.dispatch core with
    | none => rw [hd] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some pair =>
      rcases pair with ⟨sid, sched'⟩
      rw [hd] at hstep; dsimp only at hstep; cases hstep
      obtain ⟨hsc', hcode⟩ := dispatch_wellFormed hwf.schedOk hd
      refine ⟨?_, rfl⟩
      exact
        { codeIdsNodup := hwf.codeIdsNodup
          codeHashesNodup := hwf.codeHashesNodup
          codeIdsLt := hwf.codeIdsLt
          codeAdmitted := hwf.codeAdmitted
          sipCodeAdmitted := by
            intro r hr
            obtain ⟨r₀, hr₀, _, hEq⟩ := hcode r hr
            rw [← hEq]; exact hwf.sipCodeAdmitted r₀ hr₀
          schedOk := hsc'
          memOk := hwf.memOk
          ipcOk := hwf.ipcOk
          ownedInTransit := hwf.ownedInTransit
          frozenInQueueLive := hwf.frozenInQueueLive
          arenaChanRefBalance := hwf.arenaChanRefBalance
          arenaChanRefExists := hwf.arenaChanRefExists
          netDmaRequiresHolder := hwf.netDmaRequiresHolder
          gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }

  | yieldFuel core sip =>
    simp only [MonitorState.step] at hstep
    cases hy : st.sched.yieldFuel core sip with
    | none => rw [hy] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some sched' =>
      rw [hy] at hstep; dsimp only at hstep; cases hstep
      obtain ⟨hsc', hcode⟩ := yieldFuel_wellFormed hwf.schedOk hy
      refine ⟨?_, rfl⟩
      exact
        { codeIdsNodup := hwf.codeIdsNodup
          codeHashesNodup := hwf.codeHashesNodup
          codeIdsLt := hwf.codeIdsLt
          codeAdmitted := hwf.codeAdmitted
          sipCodeAdmitted := by
            intro r hr
            obtain ⟨r₀, hr₀, _, hEq⟩ := hcode r hr
            rw [← hEq]; exact hwf.sipCodeAdmitted r₀ hr₀
          schedOk := hsc'
          memOk := hwf.memOk
          ipcOk := hwf.ipcOk
          ownedInTransit := hwf.ownedInTransit
          frozenInQueueLive := hwf.frozenInQueueLive
          arenaChanRefBalance := hwf.arenaChanRefBalance
          arenaChanRefExists := hwf.arenaChanRefExists
          netDmaRequiresHolder := hwf.netDmaRequiresHolder
          gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }

  | exitSip sip code =>
    simp only [MonitorState.step] at hstep
    exact exitAndReclaim_wellFormed hwf hstep

  | killSip sip reason =>
    simp only [MonitorState.step] at hstep
    exact terminateAndReclaim_wellFormed hwf hstep

  | createAccount principal principalKey parent? slabQuota fuelWeight =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    cases hstep
    exact
      ⟨{ codeIdsNodup := hwf.codeIdsNodup
         codeHashesNodup := hwf.codeHashesNodup
         codeIdsLt := hwf.codeIdsLt
         codeAdmitted := hwf.codeAdmitted
         sipCodeAdmitted := hwf.sipCodeAdmitted
         schedOk := hwf.schedOk
         memOk := hwf.memOk
         ipcOk := hwf.ipcOk
         ownedInTransit := hwf.ownedInTransit
         frozenInQueueLive := hwf.frozenInQueueLive
         arenaChanRefBalance := hwf.arenaChanRefBalance
         arenaChanRefExists := hwf.arenaChanRefExists
         netDmaRequiresHolder := hwf.netDmaRequiresHolder
         gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }, rfl⟩

  | lookupEntry targetAddr =>
    simp only [MonitorState.step, MonitorState.lookupEntryCore] at hstep
    cases hl : st.lookupEntry? targetAddr with
    | none => rw [hl] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some pair => rw [hl] at hstep; cases hstep; exact ⟨hwf, rfl⟩

  | spawnEntry caller? account targetAddr args fuelBudget stackBase stackSize =>
    simp only [MonitorState.step] at hstep
    exact spawnEntryWithCapsCore_wellFormed hwf hstep

  | killAccount account reason =>
    simp only [MonitorState.step, MonitorState.killAccountCore] at hstep
    cases hstep
    exact foldl_terminateAndReclaim_wellFormed (st.liveAccountSips account) reason hwf

  | grantFsMount sip =>
    simp only [MonitorState.step] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · cases hstep
      exact ⟨{ codeIdsNodup := hwf.codeIdsNodup
               codeHashesNodup := hwf.codeHashesNodup
               codeIdsLt := hwf.codeIdsLt
               codeAdmitted := hwf.codeAdmitted
               sipCodeAdmitted := hwf.sipCodeAdmitted
               schedOk := hwf.schedOk
               memOk := hwf.memOk
               ipcOk := hwf.ipcOk
               ownedInTransit := hwf.ownedInTransit
               frozenInQueueLive := hwf.frozenInQueueLive
               arenaChanRefBalance := hwf.arenaChanRefBalance
               arenaChanRefExists := hwf.arenaChanRefExists
               netDmaRequiresHolder := hwf.netDmaRequiresHolder
               gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }, rfl⟩

  | openChanToPeer caller viaChan senderIsCaller ta cap =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    cases hf : st.ipc.find? viaChan with
    | none => rw [hf] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some ch =>
      rw [hf] at hstep; dsimp only at hstep
      split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
      cases hpeer : (if ch.sender == caller then some ch.receiver
                     else if ch.receiver == caller then some ch.sender else none) with
      | none => rw [hpeer] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | some peer =>
        rw [hpeer] at hstep; dsimp only at hstep
        split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
        cases ho : st.ipc.openChannel (if senderIsCaller then caller else peer)
                                      (if senderIsCaller then peer else caller) ta cap with
        | none => rw [ho] at hstep; cases hstep; exact ⟨hwf, rfl⟩
        | some pair =>
          rcases pair with ⟨cid, ipc'⟩
          rw [ho] at hstep; dsimp only at hstep; cases hstep
          exact openChannel_state_wellFormed hwf ho

  | recvAny receiver cids recvCls =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    cases hfr : MonitorState.findReadyChan? st.ipc receiver cids with
    | none =>
      rw [hfr] at hstep; dsimp only at hstep
      cases hfc : MonitorState.findClosedChan? st.ipc receiver cids with
      | some cid => rw [hfc] at hstep; dsimp only at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | none =>
        rw [hfc] at hstep; dsimp only at hstep
        cases hb : st.sched.blockRecvAny receiver cids with
        | none => rw [hb] at hstep; cases hstep; exact ⟨hwf, rfl⟩
        | some sched' =>
          rw [hb] at hstep; dsimp only at hstep; cases hstep
          obtain ⟨hsc', hcode⟩ := blockRecvAny_wellFormed hwf.schedOk hb
          refine ⟨?_, rfl⟩
          exact
            { codeIdsNodup := hwf.codeIdsNodup
              codeHashesNodup := hwf.codeHashesNodup
              codeIdsLt := hwf.codeIdsLt
              codeAdmitted := hwf.codeAdmitted
              sipCodeAdmitted := by
                intro r hr
                obtain ⟨r₀, hr₀, _, hEq⟩ := hcode r hr
                rw [← hEq]; exact hwf.sipCodeAdmitted r₀ hr₀
              schedOk := hsc'
              memOk := hwf.memOk
              ipcOk := hwf.ipcOk
              ownedInTransit := hwf.ownedInTransit
              frozenInQueueLive := hwf.frozenInQueueLive
              arenaChanRefBalance := hwf.arenaChanRefBalance
              arenaChanRefExists := hwf.arenaChanRefExists
              netDmaRequiresHolder := hwf.netDmaRequiresHolder
              gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }
    | some triple =>
      rcases triple with ⟨cid, payload, ipc'⟩
      have hdq : st.ipc.dequeue receiver cid = .msg payload ipc' := by
        rename_i hpre
        clear hstep hwf hpre
        induction cids with
        | nil => cases hfr
        | cons c cs ih =>
          unfold MonitorState.findReadyChan? at hfr
          cases h1 : st.ipc.dequeue receiver c with
          | msg p₁ ipc₁ => rw [h1] at hfr; cases hfr; exact h1
          | empty b => rw [h1] at hfr; exact ih hfr
          | badCapability => rw [h1] at hfr; exact ih hfr
      rw [hfr] at hstep; dsimp only at hstep
      cases payload with
      | inlineWord val ta =>
        dsimp only at hstep; cases hstep
        exact recvInline_state_wellFormed hwf hdq
      | frozen aid off ta =>
        dsimp only at hstep
        cases hm : st.mem.moveArenaRef aid (.inChannel cid) (.sip receiver) with
        | none => rw [hm] at hstep; cases hstep; exact ⟨hwf, rfl⟩
        | some mem' =>
          rw [hm] at hstep; dsimp only at hstep; cases hstep
          exact recvFrozen_state_wellFormed hwf hdq hm
      | owned sid off ta =>
        dsimp only at hstep
        cases ha : st.mem.attachFromChannel receiver sid cid recvCls with
        | none => rw [ha] at hstep; cases hstep; exact ⟨hwf, rfl⟩
        | some mem' =>
          rw [ha] at hstep; dsimp only at hstep; cases hstep
          exact recvOwned_state_wellFormed hwf hdq ha

  | admitCodeBy caller mod =>
    simp only [MonitorState.step] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · exact admitCodeCore_wellFormed hwf hstep

  | lookupEntryBy caller targetAddr =>
    simp only [MonitorState.step, MonitorState.lookupEntryCore] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · cases hl : st.lookupEntry? targetAddr with
      | none => rw [hl] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | some pair => rw [hl] at hstep; cases hstep; exact ⟨hwf, rfl⟩

  | spawnEntryWithCaps caller? account targetAddr args childCaps
      fuelBudget stackBase stackSize =>
    simp only [MonitorState.step] at hstep
    exact spawnEntryWithCapsCore_wellFormed hwf hstep

  | killSipBy caller target reason =>
    simp only [MonitorState.step] at hstep
    cases hf : st.sched.findSip? target with
    | none => rw [hf] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some rec =>
      rw [hf] at hstep; dsimp only at hstep
      split at hstep
      · cases hstep; exact ⟨hwf, rfl⟩
      · exact terminateAndReclaim_wellFormed hwf hstep

  | killAccountBy caller account reason =>
    simp only [MonitorState.step, MonitorState.killAccountCore] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · cases hstep
      exact foldl_terminateAndReclaim_wellFormed (st.liveAccountSips account) reason hwf

  | dropCaps sip dropList =>
    simp only [MonitorState.step] at hstep
    cases hd : st.sched.dropSipCaps sip dropList with
    | none => rw [hd] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some pair =>
      rcases pair with ⟨rem, sched'⟩
      rw [hd] at hstep; dsimp only at hstep; cases hstep
      obtain ⟨hsc', hcode⟩ := dropSipCaps_wellFormed hwf.schedOk hd
      refine ⟨?_, rfl⟩
      exact
        { codeIdsNodup := hwf.codeIdsNodup
          codeHashesNodup := hwf.codeHashesNodup
          codeIdsLt := hwf.codeIdsLt
          codeAdmitted := hwf.codeAdmitted
          sipCodeAdmitted := by
            intro r hr
            obtain ⟨r₀, hr₀, _, hEq⟩ := hcode r hr
            rw [← hEq]; exact hwf.sipCodeAdmitted r₀ hr₀
          schedOk := hsc'
          memOk := hwf.memOk
          ipcOk := hwf.ipcOk
          ownedInTransit := hwf.ownedInTransit
          frozenInQueueLive := hwf.frozenInQueueLive
          arenaChanRefBalance := hwf.arenaChanRefBalance
          arenaChanRefExists := hwf.arenaChanRefExists
          netDmaRequiresHolder := hwf.netDmaRequiresHolder
          gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }

  | queryMonitorStats caller =>
    simp only [MonitorState.step] at hstep
    split at hstep <;> (cases hstep; exact ⟨hwf, rfl⟩)

  | grantNetDriver sip =>
    simp only [MonitorState.step] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · cases hstep
      exact ⟨{ codeIdsNodup := hwf.codeIdsNodup
               codeHashesNodup := hwf.codeHashesNodup
               codeIdsLt := hwf.codeIdsLt
               codeAdmitted := hwf.codeAdmitted
               sipCodeAdmitted := hwf.sipCodeAdmitted
               schedOk := hwf.schedOk
               memOk := hwf.memOk
               ipcOk := hwf.ipcOk
               ownedInTransit := hwf.ownedInTransit
               frozenInQueueLive := hwf.frozenInQueueLive
               arenaChanRefBalance := hwf.arenaChanRefBalance
               arenaChanRefExists := hwf.arenaChanRefExists
               netDmaRequiresHolder := fun h => by cases h
               gpuDmaRequiresHolder := hwf.gpuDmaRequiresHolder }, rfl⟩

  | pinSlabForNet caller sid ring =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    rename_i hok
    have hholder : st.netHolder = some caller := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hok
      exact hok.1
    cases hp : st.mem.pinSlabForNet caller sid ring with
    | none => rw [hp] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some mem' =>
      rw [hp] at hstep; dsimp only at hstep; cases hstep
      obtain ⟨hmem', hlen, harenas, ⟨cls, ⟨s0, hs0M, hs0Id, hs0Own⟩, _⟩, hkeep⟩ :=
        pinSlabForNet_wellFormed hwf.memOk hp
      refine ⟨?_, hlen⟩
      exact
        { codeIdsNodup := hwf.codeIdsNodup
          codeHashesNodup := hwf.codeHashesNodup
          codeIdsLt := hwf.codeIdsLt
          codeAdmitted := hwf.codeAdmitted
          sipCodeAdmitted := hwf.sipCodeAdmitted
          schedOk := hwf.schedOk
          memOk := hmem'
          ipcOk := hwf.ipcOk
          ownedInTransit := by
            intro ch hch sid' off ta hq
            obtain ⟨⟨s, hs, hsid', ho⟩, hcnt⟩ := hwf.ownedInTransit ch hch sid' off ta hq
            have hne : s.id ≠ sid := by
              intro hEq
              have hseq := findSlab_unique hwf.memOk hs hs0M (hEq.trans hs0Id.symm)
              rw [hseq, hs0Own] at ho; cases ho
            exact ⟨⟨s, hkeep s hs hne, hsid', ho⟩, hcnt⟩
          frozenInQueueLive := by rw [harenas]; exact hwf.frozenInQueueLive
          arenaChanRefBalance := by rw [harenas]; exact hwf.arenaChanRefBalance
          arenaChanRefExists := by rw [harenas]; exact hwf.arenaChanRefExists
          netDmaRequiresHolder := fun hnone => by rw [hholder] at hnone; cases hnone
          gpuDmaRequiresHolder := fun hnone =>
            pinSlabForNet_noGpuDma (hwf.gpuDmaRequiresHolder hnone) hp }

  | unpinSlabFromNet caller sid ring =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    rename_i hok
    have hholder : st.netHolder = some caller := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hok
      exact hok.1
    cases hf : st.mem.findSlab? sid with
    | none => rw [hf] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some s =>
      rw [hf] at hstep; dsimp only at hstep
      cases hso : s.owner with
      | netDma owner cls ring' =>
        rw [hso] at hstep; dsimp only at hstep
        split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
        cases hu : st.mem.unpinSlabFromNet sid ring (st.isLiveSip owner) with
        | none => rw [hu] at hstep; cases hstep; exact ⟨hwf, rfl⟩
        | some pair =>
          rcases pair with ⟨owner', mem'⟩
          rw [hu] at hstep; dsimp only at hstep; cases hstep
          obtain ⟨hmem', hlen, harenas, ⟨cls', ⟨s0, hs0M, hs0Id, hs0Own⟩, _⟩, hkeep⟩ :=
            unpinSlabFromNet_wellFormed hwf.memOk hu
          refine ⟨?_, hlen⟩
          exact
            { codeIdsNodup := hwf.codeIdsNodup
              codeHashesNodup := hwf.codeHashesNodup
              codeIdsLt := hwf.codeIdsLt
              codeAdmitted := hwf.codeAdmitted
              sipCodeAdmitted := hwf.sipCodeAdmitted
              schedOk := hwf.schedOk
              memOk := hmem'
              ipcOk := hwf.ipcOk
              ownedInTransit := by
                intro ch hch sid' off ta hq
                obtain ⟨⟨s', hs', hsid', ho⟩, hcnt⟩ := hwf.ownedInTransit ch hch sid' off ta hq
                have hne : s'.id ≠ sid := by
                  intro hEq
                  have hseq := findSlab_unique hwf.memOk hs' hs0M (hEq.trans hs0Id.symm)
                  rw [hseq, hs0Own] at ho; cases ho
                exact ⟨⟨s', hkeep s' hs' hne, hsid', ho⟩, hcnt⟩
              frozenInQueueLive := by rw [harenas]; exact hwf.frozenInQueueLive
              arenaChanRefBalance := by rw [harenas]; exact hwf.arenaChanRefBalance
              arenaChanRefExists := by rw [harenas]; exact hwf.arenaChanRefExists
              netDmaRequiresHolder := fun hnone => by rw [hholder] at hnone; cases hnone
              gpuDmaRequiresHolder := fun hnone =>
                unpinSlabFromNet_noGpuDma (hwf.gpuDmaRequiresHolder hnone) hu }
      | free | sipPrivate _ _ | inTransit _ | frozenArena _ | gpuDma _ _ _ =>
        rw [hso] at hstep; dsimp only at hstep; cases hstep; exact ⟨hwf, rfl⟩

  | grantGpuDevice sip =>
    simp only [MonitorState.step] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · cases hstep
      exact ⟨{ codeIdsNodup := hwf.codeIdsNodup
               codeHashesNodup := hwf.codeHashesNodup
               codeIdsLt := hwf.codeIdsLt
               codeAdmitted := hwf.codeAdmitted
               sipCodeAdmitted := hwf.sipCodeAdmitted
               schedOk := hwf.schedOk
               memOk := hwf.memOk
               ipcOk := hwf.ipcOk
               ownedInTransit := hwf.ownedInTransit
               frozenInQueueLive := hwf.frozenInQueueLive
               arenaChanRefBalance := hwf.arenaChanRefBalance
               arenaChanRefExists := hwf.arenaChanRefExists
               netDmaRequiresHolder := hwf.netDmaRequiresHolder
               gpuDmaRequiresHolder := fun h => by cases h }, rfl⟩

  | pinSlabForGpu caller sid job =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    rename_i hok
    have hholder : st.gpuHolder = some caller := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hok
      exact hok.1
    cases hp : st.mem.pinSlabForGpu caller sid job with
    | none => rw [hp] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some mem' =>
      rw [hp] at hstep; dsimp only at hstep; cases hstep
      obtain ⟨hmem', hlen, harenas, ⟨s0, hs0M, cls0, hs0Id, hs0Own⟩, _, hkeep⟩ :=
        pinSlabForGpu_wellFormed hwf.memOk hp
      refine ⟨?_, hlen⟩
      exact
        { codeIdsNodup := hwf.codeIdsNodup
          codeHashesNodup := hwf.codeHashesNodup
          codeIdsLt := hwf.codeIdsLt
          codeAdmitted := hwf.codeAdmitted
          sipCodeAdmitted := hwf.sipCodeAdmitted
          schedOk := hwf.schedOk
          memOk := hmem'
          ipcOk := hwf.ipcOk
          ownedInTransit := by
            intro ch hch sid' off ta hp'
            obtain ⟨⟨s, hs, hsid', ho⟩, hcnt⟩ := hwf.ownedInTransit ch hch sid' off ta hp'
            have hne : s.id ≠ sid := by
              intro hEq
              have hseq := findSlab_unique hwf.memOk hs hs0M (hEq.trans hs0Id.symm)
              rw [hseq, hs0Own] at ho; cases ho
            exact ⟨⟨s, hkeep s hs hne, hsid', ho⟩, hcnt⟩
          frozenInQueueLive := by rw [harenas]; exact hwf.frozenInQueueLive
          arenaChanRefBalance := by rw [harenas]; exact hwf.arenaChanRefBalance
          arenaChanRefExists := by rw [harenas]; exact hwf.arenaChanRefExists
          netDmaRequiresHolder := fun hnone =>
            pinSlabForGpu_noNetDma (hwf.netDmaRequiresHolder hnone) hp
          gpuDmaRequiresHolder := fun hnone => by rw [hholder] at hnone; cases hnone }

  | unpinSlabFromGpu driver sid job =>
    simp only [MonitorState.step] at hstep
    split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
    rename_i hok
    have hholder : st.gpuHolder = some driver := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hok
      exact hok.1
    cases hf : st.mem.findSlab? sid with
    | none => rw [hf] at hstep; cases hstep; exact ⟨hwf, rfl⟩
    | some s =>
      rw [hf] at hstep; dsimp only at hstep
      cases ho : s.owner with
      | free | sipPrivate _ _ | inTransit _ | frozenArena _ | netDma _ _ _ =>
        rw [ho] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | gpuDma owner cls job' =>
        rw [ho] at hstep; dsimp only at hstep
        split at hstep; · cases hstep; exact ⟨hwf, rfl⟩
        cases hu : st.mem.unpinSlabFromGpu sid job (st.isLiveSip owner) with
        | none => rw [hu] at hstep; cases hstep; exact ⟨hwf, rfl⟩
        | some pair =>
          rcases pair with ⟨owner', mem'⟩
          rw [hu] at hstep; dsimp only at hstep; cases hstep
          obtain ⟨hmem', hlen, harenas, ⟨s0, hs0M, cls0, hs0Id, hs0Own⟩, _, hkeep⟩ :=
            unpinSlabFromGpu_wellFormed hwf.memOk hu
          refine ⟨?_, hlen⟩
          exact
            { codeIdsNodup := hwf.codeIdsNodup
              codeHashesNodup := hwf.codeHashesNodup
              codeIdsLt := hwf.codeIdsLt
              codeAdmitted := hwf.codeAdmitted
              sipCodeAdmitted := hwf.sipCodeAdmitted
              schedOk := hwf.schedOk
              memOk := hmem'
              ipcOk := hwf.ipcOk
              ownedInTransit := by
                intro ch hch sid' off ta hp'
                obtain ⟨⟨s1, hs1, hsid', ho1⟩, hcnt⟩ := hwf.ownedInTransit ch hch sid' off ta hp'
                have hne : s1.id ≠ sid := by
                  intro hEq
                  have hseq := findSlab_unique hwf.memOk hs1 hs0M (hEq.trans hs0Id.symm)
                  rw [hseq, hs0Own] at ho1; cases ho1
                exact ⟨⟨s1, hkeep s1 hs1 hne, hsid', ho1⟩, hcnt⟩
              frozenInQueueLive := by rw [harenas]; exact hwf.frozenInQueueLive
              arenaChanRefBalance := by rw [harenas]; exact hwf.arenaChanRefBalance
              arenaChanRefExists := by rw [harenas]; exact hwf.arenaChanRefExists
              netDmaRequiresHolder := fun hnone =>
                unpinSlabFromGpu_noNetDma (hwf.netDmaRequiresHolder hnone) hu
              gpuDmaRequiresHolder := fun hnone => by rw [hholder] at hnone; cases hnone }

  | initResourceCaps hkCount numGpus rootSip =>
    simp only [MonitorState.step] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · cases hstep; exact ⟨wellFormed_with_resCaps hwf _, rfl⟩

  | splitCoreSet caller tokId subMask =>
    simp only [MonitorState.step] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · cases hs : st.resCaps.splitCoreSet caller tokId subMask with
      | error _ => rw [hs] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | ok res => rcases res with ⟨_, _, _⟩; rw [hs] at hstep; cases hstep; exact ⟨wellFormed_with_resCaps hwf _, rfl⟩

  | mergeCoreSet caller idA idB =>
    simp only [MonitorState.step] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · cases hm : st.resCaps.mergeCoreSet caller idA idB with
      | error _ => rw [hm] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | ok res => rcases res with ⟨_, _⟩; rw [hm] at hstep; cases hstep; exact ⟨wellFormed_with_resCaps hwf _, rfl⟩

  | activateBench caller exclusiveCoreMask =>
    simp only [MonitorState.step] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · cases ha : st.resCaps.activateBench caller exclusiveCoreMask with
      | error _ => rw [ha] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | ok res => rcases res with ⟨_, _⟩; rw [ha] at hstep; cases hstep; exact ⟨wellFormed_with_resCaps hwf _, rfl⟩

  | deactivateBench caller =>
    simp only [MonitorState.step] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · cases hd : st.resCaps.deactivateBench caller with
      | error _ => rw [hd] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | ok _ => rw [hd] at hstep; cases hstep; exact ⟨wellFormed_with_resCaps hwf _, rfl⟩

  | mintResourceLease lender borrower res ttlTicks =>
    simp only [MonitorState.step] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · cases hm : st.resCaps.mintLease lender borrower res ttlTicks with
      | error _ => rw [hm] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | ok res' => rcases res' with ⟨_, _, _⟩; rw [hm] at hstep; cases hstep; exact ⟨wellFormed_with_resCaps hwf _, rfl⟩

  | returnResourceLease borrower leaseId =>
    simp only [MonitorState.step] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · cases hr : st.resCaps.returnLease borrower leaseId with
      | error _ => rw [hr] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | ok _ => rw [hr] at hstep; cases hstep; exact ⟨wellFormed_with_resCaps hwf _, rfl⟩

  | revokeResourceLease caller leaseId reason =>
    simp only [MonitorState.step] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · cases hr : st.resCaps.revokeLease caller leaseId reason with
      | error _ => rw [hr] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | ok _ => rw [hr] at hstep; cases hstep; exact ⟨wellFormed_with_resCaps hwf _, rfl⟩

  | tickResources delta =>
    simp only [MonitorState.step] at hstep
    cases hstep; exact ⟨wellFormed_with_resCaps hwf _, rfl⟩

  | sendCapMailOffer lender borrower res ttlTicks =>
    simp only [MonitorState.step] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · cases hs : st.resCaps.sendLeaseOfferMail lender borrower res ttlTicks with
      | error _ => rw [hs] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | ok res' => rcases res' with ⟨_, _, _, _⟩; rw [hs] at hstep; cases hstep; exact ⟨wellFormed_with_resCaps hwf _, rfl⟩

  | sendCapMailRequest requester holder res ttlTicks reason =>
    simp only [MonitorState.step] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · cases hs : st.resCaps.sendLeaseRequestMail requester holder res ttlTicks reason with
      | error _ => rw [hs] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | ok res' => rcases res' with ⟨_, _⟩; rw [hs] at hstep; cases hstep; exact ⟨wellFormed_with_resCaps hwf _, rfl⟩

  | claimCapMailLease receiver mailId =>
    simp only [MonitorState.step] at hstep
    split at hstep
    · cases hstep; exact ⟨hwf, rfl⟩
    · cases hc : st.resCaps.claimLeaseMail receiver mailId with
      | error _ => rw [hc] at hstep; cases hstep; exact ⟨hwf, rfl⟩
      | ok res' => rcases res' with ⟨_, _⟩; rw [hc] at hstep; cases hstep; exact ⟨wellFormed_with_resCaps hwf _, rfl⟩

/-- Corollary: `MonitorState.step` preserves `MonitorState.WellFormed`. -/
theorem step_preserves_wellFormed {st st' : MonitorState} {req : MonitorReq} {resp : MonitorResp}
    (hwf : st.WellFormed) (hstep : st.step req = (st', resp)) : st'.WellFormed :=
  (step_preserves_wellFormed_and_slabs hwf hstep).1

/-- Corollary: `MonitorState.step` conserves total physical slabs (zero slab leaks). -/
theorem step_conserves_slabs {st st' : MonitorState} {req : MonitorReq} {resp : MonitorResp}
    (hwf : st.WellFormed) (hstep : st.step req = (st', resp)) :
    st'.mem.slabs.length = st.mem.slabs.length :=
  (step_preserves_wellFormed_and_slabs hwf hstep).2

/-- Inductive lifting of `step_preserves_wellFormed` and slab conservation to arbitrary finite
request traces (`MonitorState.steps`). -/
theorem steps_preserves_wellFormed {st st' : MonitorState} {reqs : List MonitorReq}
    {resps : List MonitorResp}
    (hwf : st.WellFormed) (hsteps : st.steps reqs = (st', resps)) :
    st'.WellFormed ∧ st'.mem.slabs.length = st.mem.slabs.length := by
  induction reqs generalizing st resps with
  | nil =>
    cases hsteps; exact ⟨hwf, rfl⟩
  | cons r rs ih =>
    unfold MonitorState.steps at hsteps
    dsimp only at hsteps
    cases hs1 : st.step r with
    | mk st₁ resp =>
      rw [hs1] at hsteps; dsimp only at hsteps
      cases hs2 : st₁.steps rs with
      | mk st₂ rest =>
        rw [hs2] at hsteps; dsimp only at hsteps
        cases hsteps
        obtain ⟨hw1, hlen1⟩ := step_preserves_wellFormed_and_slabs hwf hs1
        obtain ⟨hw2, hlen2⟩ := ih hw1 hs2
        exact ⟨hw2, hlen2.trans hlen1⟩

/-! ## 7. Key Architectural Security & Defragmentation Corollaries -/

/-- **Fail-closed Ring-0 Admission (`unadmitted_code_refused`)**:
any `CodeModule` with `ring0Admitted = false` is unconditionally refused with zero state change. -/
theorem unadmitted_code_refused (st : MonitorState) (mod : CodeModule)
    (hbad : mod.ring0Admitted = false) :
    st.step (.admitCode mod) = (st, .rejected "ring0 admission failed") := by
  simp [MonitorState.step, MonitorState.admitCodeCore, hbad]

/-- **Content-Addressed IPC Type Soundness (`ipc_type_soundness`)**:
every message received by `MonitorState.step (.recvMsg receiver cid recvCls)` carries the
exact 256-bit Ixon type address `ch.typeAddr` pinned by channel `cid`. -/
theorem ipc_type_soundness {st st' : MonitorState} {receiver : SipId} {cid : ChanId}
    {recvCls : Nat} {payload : Payload}
    (hwf : st.WellFormed)
    (hstep : st.step (.recvMsg receiver cid recvCls) = (st', .msgReceived payload)) :
    ∃ ch ∈ st.ipc.channels, ch.id = cid ∧ ch.receiver = receiver ∧
      payload.typeAddr = ch.typeAddr := by
  simp only [MonitorState.step] at hstep
  split at hstep; · cases hstep
  cases hdq : st.ipc.dequeue receiver cid with
  | badCapability => rw [hdq] at hstep; cases hstep
  | empty cl =>
    rw [hdq] at hstep
    cases cl
    · dsimp only at hstep
      cases hb : st.sched.blockRecv receiver cid <;> (rw [hb] at hstep; cases hstep)
    · dsimp only at hstep; cases hstep
  | msg p ipc' =>
    rw [hdq] at hstep; dsimp only at hstep
    obtain ⟨_, ch, hchM, _, hchId, hrecv, _, hta, _⟩ := dequeue_wellTyped hwf.ipcOk hdq
    cases p with
    | inlineWord _ _ =>
      dsimp only at hstep; cases hstep; exact ⟨ch, hchM, hchId, hrecv, hta⟩
    | frozen aid _ _ =>
      dsimp only at hstep
      cases hm : st.mem.moveArenaRef aid (.inChannel cid) (.sip receiver) with
      | none => rw [hm] at hstep; cases hstep
      | some _ => rw [hm] at hstep; dsimp only at hstep; cases hstep; exact ⟨ch, hchM, hchId, hrecv, hta⟩
    | owned sid _ _ =>
      dsimp only at hstep
      cases ha : st.mem.attachFromChannel receiver sid cid recvCls with
      | none => rw [ha] at hstep; cases hstep
      | some _ => rw [ha] at hstep; dsimp only at hstep; cases hstep; exact ⟨ch, hchM, hchId, hrecv, hta⟩

/-- **Zero-Copy Ownership Transfer (`sendOwned_transfers_exclusive_write`)**:
when `sendOwned` succeeds, `sender` immediately loses write permission on `sid` (`inTransit`);
and when `recvMsg` subsequently delivers `.owned sid`, `receiver` acquires exclusive write
permission while every `sip ≠ receiver` (including `sender`) has `writableBy sip = false`. -/
theorem sendOwned_transfers_exclusive_write {st st₁ st₂ : MonitorState}
    {sender receiver : SipId} {cid : ChanId} {sid : SlabId} {off recvCls : Nat} {ta : Digest}
    (hwf : st.WellFormed)
    (hsend : st.step (.sendOwned sender cid sid off ta) = (st₁, .ok))
    (hrecv : st₁.step (.recvMsg receiver cid recvCls) = (st₂, .msgReceived (.owned sid off ta))) :
    (∃ s₁ ∈ st₁.mem.slabs, s₁.id = sid ∧ s₁.owner = .inTransit cid ∧
      ∀ p, s₁.writableBy p = false) ∧
    (∃ s₂ ∈ st₂.mem.slabs, s₂.id = sid ∧ s₂.owner = .sipPrivate receiver recvCls ∧
      s₂.writableBy receiver = true ∧
      ∀ p, p ≠ receiver → s₂.writableBy p = false) := by
  have hwf₁ := step_preserves_wellFormed hwf hsend
  constructor
  · simp only [MonitorState.step] at hsend
    split at hsend; · cases hsend
    cases he : st.ipc.enqueue sender cid (.owned sid off ta) with
    | none => rw [he] at hsend; cases hsend
    | some pair =>
      rw [he] at hsend; dsimp only at hsend
      cases hd : st.mem.detachForChannel sender sid cid with
      | none => rw [hd] at hsend; cases hsend
      | some mem' =>
        rw [hd] at hsend; dsimp only at hsend; cases hsend
        obtain ⟨_, _, _, _, ⟨s₁, hs₁M, hs₁Id, hs₁Own⟩, _⟩ :=
          detachForChannel_wellFormed hwf.memOk hd
        exact ⟨s₁, hs₁M, hs₁Id, hs₁Own, fun p => MemPool.Slab.inTransit_not_writable hs₁Own p⟩
  · simp only [MonitorState.step] at hrecv
    split at hrecv; · cases hrecv
    cases hdq : st₁.ipc.dequeue receiver cid with
    | badCapability => rw [hdq] at hrecv; cases hrecv
    | empty cl =>
      rw [hdq] at hrecv
      cases cl
      · dsimp only at hrecv
        cases hb : st₁.sched.blockRecv receiver cid <;> (rw [hb] at hrecv; cases hrecv)
      · dsimp only at hrecv; cases hrecv
    | msg p ipc' =>
      rw [hdq] at hrecv; dsimp only at hrecv
      cases p with
      | inlineWord _ _ => dsimp only at hrecv; cases hrecv
      | frozen aid _ _ =>
        dsimp only at hrecv
        cases hm : st₁.mem.moveArenaRef aid (.inChannel cid) (.sip receiver) with
        | none => rw [hm] at hrecv; cases hrecv
        | some _ => rw [hm] at hrecv; dsimp only at hrecv; cases hrecv
      | owned sid' off' ta' =>
        dsimp only at hrecv
        cases ha : st₁.mem.attachFromChannel receiver sid' cid recvCls with
        | none => rw [ha] at hrecv; cases hrecv
        | some mem' =>
          rw [ha] at hrecv; dsimp only at hrecv; cases hrecv
          obtain ⟨_, _, _, ⟨s₂, hs₂M, hs₂Id, hs₂Own⟩, _⟩ :=
            attachFromChannel_wellFormed hwf₁.memOk ha
          refine ⟨s₂, hs₂M, hs₂Id, hs₂Own, by simp [Slab.writableBy, hs₂Own], ?_⟩
          intro p hpne
          simp [Slab.writableBy, hs₂Own, beq_false_of_ne (Ne.symm hpne)]

/-- **Zero-Copy Frozen Arena Read-Only Isolation (`sendFrozen_preserves_readonly`)**:
every backing slab of an arena shared via `sendFrozen` remains strictly non-writable
(`writableBy p = false`) for every SIP `p`. -/
theorem sendFrozen_preserves_readonly {st st' : MonitorState}
    {sender : SipId} {cid : ChanId} {aid : ArenaId} {off : Nat} {ta : Digest}
    (_hwf : st.WellFormed)
    (_hsend : st.step (.sendFrozen sender cid aid off ta) = (st', .ok)) :
    ∀ s ∈ st'.mem.slabs, s.owner = .frozenArena aid → ∀ p, s.writableBy p = false :=
  fun _ _ ho p => MemPool.Slab.frozen_not_writable ho p

/-- **Cross-Class & Cross-SIP Defragmentation Theorem (`cross_sip_slab_reuse`)**:
if SIP `sipA` releases an empty slab `sid` back to the shared OS pool (from *any* size
class `c₁`), then `sid` becomes `.free` and any other live SIP `sipB` under both its per-SIP
and account slab quotas can immediately allocate a slab from the shared pool for *any* valid
size class `c₂` (with zero cross-class or cross-SIP stranding). -/
theorem cross_sip_slab_reuse {st st₁ : MonitorState} {sipA sipB : SipId} {sid : SlabId} {c₂ : Nat}
    (hwf : st.WellFormed)
    (hfree : st.step (.freeSlab sipA sid) = (st₁, .ok))
    (hliveB : st₁.isLiveSip sipB = true)
    (haccQuota : st₁.accountQuotaAllows sipB = true)
    (hcls₂ : isValidSizeClass c₂ = true)
    (hquota : st₁.mem.privateSlabCount sipB < st₁.mem.sipQuota) :
    (∃ s ∈ st₁.mem.slabs, s.id = sid ∧ s.owner = .free) ∧
    ∃ sid' st₂, st₁.step (.allocSlab sipB c₂) = (st₂, .slabAllocated sid') := by
  simp only [MonitorState.step] at hfree
  split at hfree; · cases hfree
  cases hr : st.mem.releasePrivateSlab sipA sid with
  | none => rw [hr] at hfree; cases hfree
  | some mem' =>
    rw [hr] at hfree; dsimp only at hfree; cases hfree
    obtain ⟨_, _, _, _, ⟨sFree, hsFreeM, hsFreeId, hsFreeOwn⟩, _⟩ :=
      releasePrivateSlab_wellFormed hwf.memOk hr
    refine ⟨⟨sFree, hsFreeM, hsFreeId, hsFreeOwn⟩, ?_⟩
    have hsome : (mem'.slabs.find? (fun s => s.owner == .free)).isSome = true :=
      List.find?_isSome.mpr ⟨sFree, hsFreeM, by simp [hsFreeOwn]⟩
    cases hf : mem'.slabs.find? (fun s => s.owner == .free) with
    | none => simp [hf] at hsome
    | some fs =>
      let slabs' := MemPool.updateSlab mem'.slabs fs.id fun s =>
        { s with owner := .sipPrivate sipB c₂, usedCells := 0 }
      refine ⟨fs.id, { st with mem := { mem' with slabs := slabs' } }, ?_⟩
      simp only [MonitorState.step, MemPool.allocPrivateSlab]
      have hquota' : mem'.privateSlabCount sipB < mem'.sipQuota := hquota
      have hnotGe : ¬ mem'.privateSlabCount sipB ≥ mem'.sipQuota := by omega
      simp [hliveB, haccQuota, hcls₂, hnotGe, hf, slabs']

/-- **Account Slab Quota Enforcement (`account_slab_quota_enforced`)**:
if a live SIP belongs to a registered `Account` whose live private slab usage has reached
`acc.slabQuota`, `MonitorState.step (.allocSlab sip cls)` fails closed with zero state change. -/
theorem account_slab_quota_enforced {st : MonitorState} {sip : SipId} {cls : Nat}
    {r : SipRecord} {acc : Account}
    (hlive : st.isLiveSip sip = true)
    (hsip : st.sched.findSip? sip = some r)
    (hacc : st.findAccount? r.account = some acc)
    (hfull : st.accountPrivateSlabCount acc.id ≥ acc.slabQuota) :
    st.step (.allocSlab sip cls) = (st, .rejected "account slab quota exceeded") := by
  have hnot : st.accountQuotaAllows sip = false := by
    simp only [MonitorState.accountQuotaAllows, hsip, hacc]
    exact decide_eq_false (by omega)
  simp [MonitorState.step, hlive, hnot]

private theorem find?_map_presId_sip (sips : List SipRecord) (x : SipId)
    (g : SipRecord → SipRecord) (hid : ∀ r, (g r).id = r.id) :
    (sips.map g).find? (fun s => s.id == x) = (sips.find? (fun s => s.id == x)).map g := by
  induction sips with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.find?_cons, hid r]
    cases (r.id == x) with
    | true => rfl
    | false => exact ih

private theorem terminateSip_terminal {sc sc' : SchedState} {sid : SipId}
    {finalState : SipState} (h : sc.terminateSip sid finalState = some sc') :
    ∃ rec, sc'.findSip? sid = some rec ∧ rec.state.isTerminal = true := by
  unfold SchedState.terminateSip at h
  split at h; · cases h
  rename_i hterm
  have htermT : finalState.isTerminal = true := by
    cases hx : finalState.isTerminal <;> simp_all
  cases hf : sc.findSip? sid with
  | none => rw [hf] at h; cases h
  | some rec =>
    rw [hf] at h; dsimp only at h; cases h
    have hrecId : rec.id = sid := by
      have hsome := List.find?_some hf
      simp only [beq_iff_eq] at hsome
      exact hsome
    refine ⟨{ rec with state := finalState, fuelRemaining := 0, caps := [] }, ?_, htermT⟩
    unfold SchedState.findSip? SchedState.updateSip
    dsimp only
    rw [find?_map_presId_sip sc.sips sid _ (fun r => by split <;> rfl)]
    change (sc.findSip? sid).map _ = _
    rw [hf]
    simp [hrecId]

private theorem foldl_wakeChannelClosed_terminal (cids : List ChanId) (sid : SipId)
    (rec : SipRecord) (hterm : rec.state.isTerminal = true) :
    ∀ sc : SchedState, sc.findSip? sid = some rec →
      (cids.foldl SchedState.wakeChannelClosed sc).findSip? sid = some rec := by
  induction cids with
  | nil => intro sc h; exact h
  | cons cid rest ih =>
    intro sc h
    apply ih
    unfold SchedState.wakeChannelClosed SchedState.findSip?
    dsimp only
    rw [find?_map_presId_sip sc.sips sid _ (fun r => by split <;> rfl)]
    change (sc.findSip? sid).map _ = some rec
    rw [h]
    have hnotBlk : rec.state.isBlockedOnChan cid = false := by
      cases hs : rec.state <;> rw [hs] at hterm <;>
        simp [SipState.isTerminal, SipState.isBlockedOnChan] at hterm ⊢
    simp [hnotBlk]

/-- **Complete Isolated Teardown (`killSip_reclaims_all`)**:
killing a SIP returns every private slab it held to `.free`, strips all of its frozen-arena
references, and leaves every peer SIP's private slabs untouched. -/
theorem killSip_reclaims_all {st st' : MonitorState} {sip : SipId} {reason : KillReason}
    (hwf : st.WellFormed) (hkill : st.step (.killSip sip reason) = (st', .ok)) :
    (∀ s ∈ st'.mem.slabs, s.writableBy sip = false) ∧
    (∀ a ∈ st'.mem.arenas, .sip sip ∉ a.refs) ∧
    (∀ s ∈ st.mem.slabs, ∀ peer cls, peer ≠ sip → s.owner = .sipPrivate peer cls →
      s ∈ st'.mem.slabs) := by
  simp only [MonitorState.step, MonitorState.terminateAndReclaim] at hkill
  cases ht : st.sched.terminateSip sip (.killed reason) with
  | none => rw [ht] at hkill; cases hkill
  | some sched1 =>
    rw [ht] at hkill; dsimp only at hkill; cases hkill
    let closedCids := (st.ipc.closeSipChannels sip).1
    let sched2 := closedCids.foldl SchedState.wakeChannelClosed sched1
    let mem1 := closedCids.foldl MemPool.reclaimChannel st.mem
    let mem2 := mem1.reclaimSip sip
    let isLiveFn : SipId → Bool := fun o =>
      match sched2.findSip? o with
      | some r => !r.state.isTerminal
      | none => false
    let mem3 := if (st.netHolder == some sip) then mem2.reclaimNetDma isLiveFn else mem2
    let mem4 := if (st.gpuHolder == some sip) then mem3.reclaimAllGpuDma else mem3
    obtain ⟨hmem1, _, hkeep1, _, _⟩ := foldl_reclaimChannel_props closedCids hwf.memOk
    obtain ⟨hmem2, _, hnoPriv2, hnoArena2, hkeep2, _, _⟩ := reclaimSip_props hmem1 sip
    obtain ⟨rec, hfind1, hterm⟩ := terminateSip_terminal ht
    have hfind2 := foldl_wakeChannelClosed_terminal closedCids sip rec hterm sched1 hfind1
    have hdead : isLiveFn sip = false := by
      dsimp only [isLiveFn, sched2]
      rw [hfind2]
      dsimp only
      rw [hterm]
      rfl
    have hmem3Props : mem3.WellFormed ∧
        (∀ s ∈ mem3.slabs, s.writableBy sip = false) ∧
        mem3.arenas = mem2.arenas ∧
        (∀ s ∈ mem2.slabs, (∀ o c r, s.owner ≠ .netDma o c r) → s ∈ mem3.slabs) := by
      by_cases hn : (st.netHolder == some sip) = true
      · simp only [mem3, hn, ↓reduceIte]
        obtain ⟨hw3, _, ha3, _, hk3⟩ := reclaimNetDma_wellFormed hmem2 isLiveFn
        exact ⟨hw3, reclaimNetDma_preserves_not_writable hnoPriv2 hdead, ha3, hk3⟩
      · have hnf : (st.netHolder == some sip) = false := by
          cases hx : (st.netHolder == some sip) <;> simp_all
        simp only [mem3, hnf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hmem2, hnoPriv2, trivial, fun s hs _ => hs⟩
    obtain ⟨hmem3, hnoPriv3, harenas3, hkeep3⟩ := hmem3Props
    have hmem4Props :
        (∀ s ∈ mem4.slabs, s.writableBy sip = false) ∧
        mem4.arenas = mem3.arenas ∧
        (∀ s ∈ mem3.slabs, (∀ o c j, s.owner ≠ .gpuDma o c j) → s ∈ mem4.slabs) := by
      by_cases hg : (st.gpuHolder == some sip) = true
      · simp only [mem4, hg, ↓reduceIte]
        obtain ⟨_, _, ha4, _, hk4⟩ := reclaimAllGpuDma_wellFormed hmem3
        exact ⟨reclaimAllGpuDma_preserves_not_writable hnoPriv3, ha4, hk4⟩
      · have hgf : (st.gpuHolder == some sip) = false := by
          cases hx : (st.gpuHolder == some sip) <;> simp_all
        simp only [mem4, hgf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hnoPriv3, trivial, fun s hs _ => hs⟩
    obtain ⟨hnoPriv4, harenas4, hkeep4⟩ := hmem4Props
    refine ⟨hnoPriv4, ?_, ?_⟩
    · intro a ha
      change a ∈ mem4.arenas at ha
      rw [harenas4, harenas3] at ha
      exact hnoArena2 a ha
    · intro s hs peer cls hne ho
      have hnotTr : ∀ cid ∈ closedCids, s.owner ≠ .inTransit cid := by rw [ho]; intro _ _ h; cases h
      have hnotFr : ∀ aid, s.owner ≠ .frozenArena aid := by rw [ho]; intro _ h; cases h
      have hnotNet : ∀ o c r, s.owner ≠ .netDma o c r := by rw [ho]; intro _ _ _ h; cases h
      have hnotGpu : ∀ o c j, s.owner ≠ .gpuDma o c j := by rw [ho]; intro _ _ _ h; cases h
      have hs1 := hkeep1 s hs hnotTr hnotFr
      have hnw : s.writableBy sip = false := by
        simp [Slab.writableBy, ho, beq_false_of_ne hne]
      exact hkeep4 s (hkeep3 s (hkeep2 s hs1 hnw hnotFr) hnotNet) hnotGpu

/-- **Unique Host-Mount `IoCap` (`grantFsMount_unique`)**:
at most one SIP can hold the Stage 1 Linux host-mount `IoCap` (`fsMountHolder`) at any time;
any attempt to grant it while already held fails closed with zero state change. -/
theorem grantFsMount_unique {st : MonitorState} {holder sip : SipId}
    (hheld : st.fsMountHolder = some holder) :
    st.step (.grantFsMount sip) = (st, .rejected "fs mount capability already held or sip not live") := by
  simp [MonitorState.step, hheld]

/-- **Automatic Host-Mount `IoCap` Revocation (`fsMount_revoked_on_exit` / `kill`)**:
when the SIP holding `fsMountHolder` exits or is killed, the monitor unconditionally revokes
`fsMountHolder` back to `none`. -/
theorem fsMount_revoked_on_exit {st st' : MonitorState} {sip : SipId} {code : UInt8}
    (hheld : st.fsMountHolder = some sip)
    (hexit : st.step (.exitSip sip code) = (st', .ok)) :
    st'.fsMountHolder = none := by
  simp only [MonitorState.step, MonitorState.exitAndReclaim] at hexit
  cases ht : st.sched.terminateSip sip (.exited code) with
  | none => rw [ht] at hexit; cases hexit
  | some sched1 =>
    rw [ht] at hexit; dsimp only at hexit; cases hexit
    simp [hheld]

theorem fsMount_revoked_on_kill {st st' : MonitorState} {sip : SipId} {reason : KillReason}
    (hheld : st.fsMountHolder = some sip)
    (hkill : st.step (.killSip sip reason) = (st', .ok)) :
    st'.fsMountHolder = none := by
  simp only [MonitorState.step, MonitorState.terminateAndReclaim] at hkill
  cases ht : st.sched.terminateSip sip (.killed reason) with
  | none => rw [ht] at hkill; cases hkill
  | some sched1 =>
    rw [ht] at hkill; dsimp only at hkill; cases hkill
    simp [hheld]

/-- **Unique Network Driver `IoCap` (`grantNetDriver_unique`)**:
at most one SIP can hold the Stage 1 host-network / Stage 3 NIC driver `IoCap` (`netHolder`)
at any time; any attempt to grant it while already held fails closed with zero state change. -/
theorem grantNetDriver_unique {st : MonitorState} {holder sip : SipId}
    (hheld : st.netHolder = some holder) :
    st.step (.grantNetDriver sip) =
      (st, .rejected "net driver capability already held or sip not live") := by
  simp [MonitorState.step, hheld]

/-- **Automatic Network Driver `IoCap` & DMA Pin Revocation on Exit (`netDriver_revoked_on_exit`)**:
when the SIP holding `netHolder` exits cleanly, the monitor unconditionally revokes `netHolder`
back to `none` and reclaims every `.netDma`-pinned slab. -/
theorem netDriver_revoked_on_exit {st st' : MonitorState} {sip : SipId} {code : UInt8}
    (hheld : st.netHolder = some sip)
    (hexit : st.step (.exitSip sip code) = (st', .ok)) :
    st'.netHolder = none ∧ ∀ s ∈ st'.mem.slabs, ∀ o c r, s.owner ≠ .netDma o c r := by
  simp only [MonitorState.step, MonitorState.exitAndReclaim] at hexit
  cases ht : st.sched.terminateSip sip (.exited code) with
  | none => rw [ht] at hexit; cases hexit
  | some sched1 =>
    rw [ht] at hexit; dsimp only at hexit; cases hexit
    simp only [hheld, beq_self_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    by_cases hg : (st.gpuHolder == some sip) = true
    · simp only [hg, ↓reduceIte]
      exact reclaimAllGpuDma_noNetDma (reclaimNetDma_no_netDma _ _)
    · have hgf : (st.gpuHolder == some sip) = false := by
        cases hx : (st.gpuHolder == some sip) <;> simp_all
      simp only [hgf, Bool.false_eq_true, ↓reduceIte]
      exact reclaimNetDma_no_netDma _ _

/-- **Automatic Network Driver `IoCap` & DMA Pin Revocation on Kill (`netDriver_revoked_on_kill`)**:
when the SIP holding `netHolder` is forcibly killed, the monitor unconditionally revokes
`netHolder` back to `none` and reclaims every `.netDma`-pinned slab. -/
theorem netDriver_revoked_on_kill {st st' : MonitorState} {sip : SipId} {reason : KillReason}
    (hheld : st.netHolder = some sip)
    (hkill : st.step (.killSip sip reason) = (st', .ok)) :
    st'.netHolder = none ∧ ∀ s ∈ st'.mem.slabs, ∀ o c r, s.owner ≠ .netDma o c r := by
  simp only [MonitorState.step, MonitorState.terminateAndReclaim] at hkill
  cases ht : st.sched.terminateSip sip (.killed reason) with
  | none => rw [ht] at hkill; cases hkill
  | some sched1 =>
    rw [ht] at hkill; dsimp only at hkill; cases hkill
    simp only [hheld, beq_self_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    by_cases hg : (st.gpuHolder == some sip) = true
    · simp only [hg, ↓reduceIte]
      exact reclaimAllGpuDma_noNetDma (reclaimNetDma_no_netDma _ _)
    · have hgf : (st.gpuHolder == some sip) = false := by
        cases hx : (st.gpuHolder == some sip) <;> simp_all
      simp only [hgf, Bool.false_eq_true, ↓reduceIte]
      exact reclaimNetDma_no_netDma _ _

/-- **Fail-Closed NIC DMA Pinning (`pinSlabForNet_non_holder_refused`)**:
any SIP other than the unique `netHolder` is unconditionally refused `pinSlabForNet` with
zero state change. -/
theorem pinSlabForNet_non_holder_refused {st : MonitorState} {caller : SipId}
    {sid : SlabId} {ring : NetRingId}
    (hnot : st.netHolder ≠ some caller) :
    st.step (.pinSlabForNet caller sid ring) =
      (st, .rejected "missing net driver capability") := by
  have hbne : (st.netHolder != some caller) = true := by
    simp [bne, beq_false_of_ne hnot]
  simp [MonitorState.step, hbne]

/-- **Fail-Closed NIC DMA Unpinning (`unpinSlabFromNet_non_holder_refused`)**:
any SIP other than the unique `netHolder` is unconditionally refused `unpinSlabFromNet` with
zero state change. -/
theorem unpinSlabFromNet_non_holder_refused {st : MonitorState} {caller : SipId}
    {sid : SlabId} {ring : NetRingId}
    (hnot : st.netHolder ≠ some caller) :
    st.step (.unpinSlabFromNet caller sid ring) =
      (st, .rejected "missing net driver capability") := by
  have hbne : (st.netHolder != some caller) = true := by
    simp [bne, beq_false_of_ne hnot]
  simp [MonitorState.step, hbne]

/-- **Zero-Race DMA Pinning Revokes CPU Write Access (`pinSlabForNet_revokes_cpu_write`)**:
whenever `pinSlabForNet caller sid ring` succeeds, slab `sid` transitions to
`.netDma caller cls ring` (for some `cls`) and becomes strictly non-writable by every CPU SIP. -/
theorem pinSlabForNet_revokes_cpu_write {st st' : MonitorState}
    {caller : SipId} {sid : SlabId} {ring : NetRingId}
    (hwf : st.WellFormed)
    (hstep : st.step (.pinSlabForNet caller sid ring) = (st', .ok)) :
    ∃ s ∈ st'.mem.slabs, s.id = sid ∧ (∀ anySip, s.writableBy anySip = false) ∧
      ∃ cls, s.owner = .netDma caller cls ring := by
  simp only [MonitorState.step] at hstep
  split at hstep; · cases hstep
  cases hp : st.mem.pinSlabForNet caller sid ring with
  | none => rw [hp] at hstep; cases hstep
  | some mem' =>
    rw [hp] at hstep; dsimp only at hstep; cases hstep
    obtain ⟨_, _, _, ⟨cls, _, ⟨s, hsM, hsId, hsOwn⟩⟩, _⟩ :=
      pinSlabForNet_wellFormed hwf.memOk hp
    exact ⟨s, hsM, hsId, fun anySip => MemPool.Slab.netDma_not_writable hsOwn anySip, cls, hsOwn⟩

/-- **DMA Unpinning Restores Live Owner (`unpinSlabFromNet_restores_owner`)**:
whenever slab `sid` is pinned in `.netDma owner cls ring` with `st.isLiveSip owner = true`
and `unpinSlabFromNet caller sid ring` succeeds, slab `sid` is restored to
`.sipPrivate owner cls`. -/
theorem unpinSlabFromNet_restores_owner {st st' : MonitorState}
    {caller owner : SipId} {sid : SlabId} {cls : Nat} {ring : NetRingId} {s : Slab}
    (hwf : st.WellFormed)
    (hs : s ∈ st.mem.slabs)
    (hsid : s.id = sid)
    (hown : s.owner = .netDma owner cls ring)
    (hlive : st.isLiveSip owner = true)
    (hstep : st.step (.unpinSlabFromNet caller sid ring) = (st', .ok)) :
    ∃ s' ∈ st'.mem.slabs, s'.id = sid ∧ s'.owner = .sipPrivate owner cls := by
  simp only [MonitorState.step] at hstep
  split at hstep; · cases hstep
  cases hf : st.mem.findSlab? sid with
  | none => rw [hf] at hstep; cases hstep
  | some s0 =>
    rw [hf] at hstep; dsimp only at hstep
    obtain ⟨hs0M, hs0Id⟩ := mem_of_find?_eq_some hf
    simp only [beq_iff_eq] at hs0Id
    have hsEq : s0 = s := findSlab_unique hwf.memOk hs0M hs (hs0Id.trans hsid.symm)
    subst hsEq
    rw [hown] at hstep
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlive] at hstep
    cases hu : st.mem.unpinSlabFromNet sid ring true with
    | none => rw [hu] at hstep; cases hstep
    | some pair =>
      rcases pair with ⟨owner', mem'⟩
      rw [hu] at hstep; dsimp only at hstep; cases hstep
      obtain ⟨_, _, _, ⟨cls', ⟨s1, hs1M, hs1Id, hs1Own⟩, ⟨s', hs'M, hs'Id, hs'Own⟩⟩, _⟩ :=
        unpinSlabFromNet_wellFormed hwf.memOk hu
      have hs1Eq : s1 = s0 := findSlab_unique hwf.memOk hs1M hs0M (hs1Id.trans hs0Id.symm)
      rw [hs1Eq, hown] at hs1Own
      cases hs1Own
      simp only [↓reduceIte] at hs'Own
      exact ⟨s', hs'M, hs'Id, hs'Own⟩

/-- **Unique GPU Hardware Device Capability (`grantGpuDevice_unique`)**:
at most one SIP can hold the GPU hardware device capability (`gpuHolder`) at any time;
any attempt to grant it while already held fails closed with zero state change. -/
theorem grantGpuDevice_unique {st : MonitorState} {holder sip : SipId}
    (hheld : st.gpuHolder = some holder) :
    st.step (.grantGpuDevice sip) =
      (st, .rejected "gpu device capability already held or sip not live") := by
  simp [MonitorState.step, hheld]

/-- **Automatic GPU Device Capability Revocation on Exit (`gpuDevice_revoked_on_exit`)**:
when the SIP holding `gpuHolder` exits cleanly, the monitor unconditionally revokes
`gpuHolder` back to `none`. -/
theorem gpuDevice_revoked_on_exit {st st' : MonitorState} {sip : SipId} {code : UInt8}
    (hheld : st.gpuHolder = some sip)
    (hexit : st.step (.exitSip sip code) = (st', .ok)) :
    st'.gpuHolder = none := by
  simp only [MonitorState.step, MonitorState.exitAndReclaim] at hexit
  cases ht : st.sched.terminateSip sip (.exited code) with
  | none => rw [ht] at hexit; cases hexit
  | some sched1 =>
    rw [ht] at hexit; dsimp only at hexit; cases hexit
    simp [hheld]

/-- **Automatic GPU Device Capability Revocation on Kill (`gpuDevice_revoked_on_kill`)**:
when the SIP holding `gpuHolder` is killed, the monitor unconditionally revokes
`gpuHolder` back to `none`. -/
theorem gpuDevice_revoked_on_kill {st st' : MonitorState} {sip : SipId} {reason : KillReason}
    (hheld : st.gpuHolder = some sip)
    (hkill : st.step (.killSip sip reason) = (st', .ok)) :
    st'.gpuHolder = none := by
  simp only [MonitorState.step, MonitorState.terminateAndReclaim] at hkill
  cases ht : st.sched.terminateSip sip (.killed reason) with
  | none => rw [ht] at hkill; cases hkill
  | some sched1 =>
    rw [ht] at hkill; dsimp only at hkill; cases hkill
    simp [hheld]

/-- **Fail-Closed GPU DMA Pinning (`pinSlabForGpu_non_holder_refused`)**:
any SIP other than the unique `gpuHolder` is unconditionally refused `pinSlabForGpu` with
zero state change (prevents unprivileged quota bypass and `.gpuDma` slab leaks). -/
theorem pinSlabForGpu_non_holder_refused {st : MonitorState} {caller : SipId}
    {sid : SlabId} {job : GpuJobId}
    (hnot : st.gpuHolder ≠ some caller) :
    st.step (.pinSlabForGpu caller sid job) =
      (st, .rejected "caller does not hold gpu device capability") := by
  have hbne : (st.gpuHolder != some caller) = true := by
    simp [bne, beq_false_of_ne hnot]
  simp [MonitorState.step, hbne]

/-- **Fail-Closed GPU DMA Unpinning (`unpinSlabFromGpu_non_holder_refused`)**:
any SIP other than the unique `gpuHolder` is unconditionally refused `unpinSlabFromGpu` with
zero state change. -/
theorem unpinSlabFromGpu_non_holder_refused {st : MonitorState} {caller : SipId}
    {sid : SlabId} {job : GpuJobId}
    (hnot : st.gpuHolder ≠ some caller) :
    st.step (.unpinSlabFromGpu caller sid job) =
      (st, .rejected "caller does not hold gpu device capability") := by
  have hbne : (st.gpuHolder != some caller) = true := by
    simp [bne, beq_false_of_ne hnot]
  simp [MonitorState.step, hbne]

/-- **Zero-Race CPU↔GPU DMA Ownership (`gpuDma_not_cpu_writable`)**:
once `pinSlabForGpu` succeeds, the pinned slab transitions to `.gpuDma sip c job` and is
strictly non-writable (`writableBy p = false`) by every CPU SIP `p` until unpinned. -/
theorem gpuDma_not_cpu_writable {st st' : MonitorState} {sip : SipId} {sid : SlabId}
    {job : GpuJobId}
    (hwf : st.WellFormed)
    (hpin : st.step (.pinSlabForGpu sip sid job) = (st', .ok)) :
    ∃ s ∈ st'.mem.slabs, s.id = sid ∧ (∃ c, s.owner = .gpuDma sip c job) ∧
      ∀ p, s.writableBy p = false := by
  simp only [MonitorState.step] at hpin
  split at hpin; · cases hpin
  cases hp : st.mem.pinSlabForGpu sip sid job with
  | none => rw [hp] at hpin; cases hpin
  | some mem' =>
    rw [hp] at hpin; dsimp only at hpin; cases hpin
    obtain ⟨_, _, _, _, ⟨s, hsM, cls, hsid, ho⟩, _⟩ := pinSlabForGpu_wellFormed hwf.memOk hp
    exact ⟨s, hsM, hsid, ⟨cls, ho⟩, fun p => MemPool.Slab.gpuDma_not_writable ho p⟩

/-- **Zero DMA Use-After-Free on Client Kill (`killSip_no_dma_uaf`)**:
killing a client SIP (`st.gpuHolder ≠ some owner`) while one of its slabs is pinned in
`.gpuDma owner cls job` leaves that slab pinned in `.gpuDma owner cls job` and non-writable
by every CPU SIP, preventing the GPU DMA engine from writing into a recycled slab. -/
theorem killSip_no_dma_uaf {st st' : MonitorState} {s : Slab} {sid : SlabId}
    {owner : SipId} {cls : Nat} {job : GpuJobId} {reason : KillReason}
    (hs : s ∈ st.mem.slabs) (hsid : s.id = sid)
    (hown : s.owner = .gpuDma owner cls job)
    (hnotGpu : st.gpuHolder ≠ some owner)
    (hkill : st.step (.killSip owner reason) = (st', .ok)) :
    ∃ s' ∈ st'.mem.slabs, s'.id = sid ∧ s'.owner = .gpuDma owner cls job ∧
      ∀ p, s'.writableBy p = false := by
  simp only [MonitorState.step, MonitorState.terminateAndReclaim] at hkill
  cases ht : st.sched.terminateSip owner (.killed reason) with
  | none => rw [ht] at hkill; cases hkill
  | some sched1 =>
    rw [ht] at hkill; dsimp only at hkill; cases hkill
    have hnotEq : (st.gpuHolder == some owner) = false := beq_false_of_ne hnotGpu
    have hs1 := foldl_reclaimChannel_keeps_gpuDma (st.ipc.closeSipChannels owner).1 hown hs
    have hs2 := reclaimSip_keeps_gpuDma owner hs1 hown
    refine ⟨s, ?_, hsid, hown, fun p => MemPool.Slab.gpuDma_not_writable hown p⟩
    simp only [hnotEq, Bool.false_eq_true, ↓reduceIte]
    by_cases hn : (st.netHolder == some owner) = true
    · simp only [hn, ↓reduceIte]
      exact reclaimNetDma_keeps_gpuDma _ hs2 hown
    · have hnf : (st.netHolder == some owner) = false := by
        cases hx : (st.netHolder == some owner) <;> simp_all
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      exact hs2

/-- **Dead-Owner DMA Slab Reclamation (`unpinSlabFromGpu_reclaims_dead_owner`)**:
when the live GPU driver unpins a `.gpuDma owner cls job` slab whose owning SIP is no longer
live (`isLiveSip owner = false`), `unpinSlabFromGpu` succeeds and immediately reclaims the
slab back to `.free`. -/
theorem unpinSlabFromGpu_reclaims_dead_owner {st : MonitorState} {driver owner : SipId}
    {sid : SlabId} {s : Slab} {cls : Nat} {job : GpuJobId}
    (hwf : st.WellFormed)
    (hgpu : st.gpuHolder = some driver)
    (hdrvLive : st.isLiveSip driver = true)
    (hfind : st.mem.findSlab? sid = some s)
    (hown : s.owner = .gpuDma owner cls job)
    (hdead : st.isLiveSip owner = false) :
    ∃ st', st.step (.unpinSlabFromGpu driver sid job) = (st', .ok) ∧
      ∃ s' ∈ st'.mem.slabs, s'.id = sid ∧ s'.owner = .free := by
  let mem' : MemPool :=
    { st.mem with slabs := MemPool.updateSlab st.mem.slabs sid fun s =>
        { s with owner := .free, usedCells := 0 } }
  have hu : st.mem.unpinSlabFromGpu sid job false = some (owner, mem') := by
    simp [MemPool.unpinSlabFromGpu, hfind, hown, mem']
  obtain ⟨_, _, _, _, ⟨s', hs'M, hs'Id, hs'Own⟩, _⟩ := unpinSlabFromGpu_wellFormed hwf.memOk hu
  refine ⟨{ st with mem := mem' }, ?_, s', hs'M, hs'Id, hs'Own⟩
  simp [MonitorState.step, hgpu, hdrvLive, hfind, hown, hdead, hu]

/-- **GPU Driver Exit Reclaims All DMA Slabs (`gpuHolder_exit_reclaims_all_dma`)**:
when the GPU driver SIP holding `gpuHolder` exits cleanly, the monitor revokes `gpuHolder`
to `none` and reclaims every `.gpuDma` slab back to `.free`. -/
theorem gpuHolder_exit_reclaims_all_dma {st st' : MonitorState} {driver : SipId} {code : UInt8}
    (hgpu : st.gpuHolder = some driver)
    (hexit : st.step (.exitSip driver code) = (st', .ok)) :
    st'.gpuHolder = none ∧ ∀ s ∈ st'.mem.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j := by
  simp only [MonitorState.step, MonitorState.exitAndReclaim] at hexit
  cases ht : st.sched.terminateSip driver (.exited code) with
  | none => rw [ht] at hexit; cases hexit
  | some sched1 =>
    rw [ht] at hexit; dsimp only at hexit; cases hexit
    simp only [hgpu, beq_self_eq_true, ↓reduceIte]
    exact ⟨trivial, reclaimAllGpuDma_no_gpuDma _⟩

/-- **Fail-Closed Function Registry (`spawnEntry_unloaded_rejected`)**:
spawning any `targetAddr` that has not been loaded into the living runtime's Function Registry
via `admitCode` is unconditionally refused with zero state change. -/
theorem spawnEntry_unloaded_rejected (st : MonitorState) (caller? : Option SipId)
    (account : AccountId) (targetAddr : Digest) (args : List SpawnArg)
    (fuelBudget : Nat) (stackBase : UInt64) (stackSize : Nat)
    (hnone : st.lookupEntry? targetAddr = none) :
    ∃ reason,
      st.step (.spawnEntry caller? account targetAddr args fuelBudget stackBase stackSize) =
        (st, .rejected reason) := by
  simp only [MonitorState.step, MonitorState.spawnEntryWithCapsCore]
  cases caller? with
  | none =>
    simp only [hnone]
    exact ⟨_, rfl⟩
  | some caller =>
    dsimp only
    cases st.sipHasCap caller (.spawn account) with
    | false => exact ⟨_, rfl⟩
    | true =>
      cases st.sipCanDelegate caller [] with
      | false => exact ⟨_, rfl⟩
      | true =>
        simp only [hnone]
        exact ⟨_, rfl⟩

/-! ## 8. Non-Vacuity Witness (`init_mkUniform_wellFormed`) -/

/-- Non-vacuity witness: a uniform slab pool of `n` slabs of `slabBytes > 0` starting at
`baseAddr` (with `baseAddr.toNat + n * slabBytes ≤ 2^64`) constructs a concrete
`MonitorState.WellFormed` living runtime. -/
theorem init_mkUniform_wellFormed {baseAddr : UInt64} {slabBytes n sipQuota numCores : Nat}
    (hsz : 0 < slabBytes) (hfit : baseAddr.toNat + n * slabBytes ≤ 2 ^ 64) :
    (MonitorState.init numCores (MemPool.mkUniform baseAddr slabBytes n sipQuota)).WellFormed := by
  have haddr : ∀ i < n,
      (baseAddr + UInt64.ofNat (i * slabBytes)).toNat = baseAddr.toNat + i * slabBytes := by
    intro i hi
    have hmul : i * slabBytes < n * slabBytes := Nat.mul_lt_mul_of_pos_right hi hsz
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']
    have hlt1 : i * slabBytes < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega)]
  exact
    { codeIdsNodup := by simp [MonitorState.init]
      codeHashesNodup := by simp [MonitorState.init]
      codeIdsLt := by simp [MonitorState.init]
      codeAdmitted := by simp [MonitorState.init]
      sipCodeAdmitted := by simp [MonitorState.init, SchedState.empty]
      schedOk :=
        { idsNodup := by simp [MonitorState.init, SchedState.empty]
          idsLt := by simp [MonitorState.init, SchedState.empty]
          queueNodup := by simp [MonitorState.init, SchedState.empty]
          queueRunnable := by simp [MonitorState.init, SchedState.empty]
          coreExcl :=
            { coreLt := by simp [MonitorState.init, SchedState.empty]
              uniquePerCore := by simp [MonitorState.init, SchedState.empty] }
          fuelPos := by simp [MonitorState.init, SchedState.empty] }
      memOk :=
        { geom :=
            { idsNodup := by
                simp only [MonitorState.init, MemPool.mkUniform, List.map_map]
                have hid : ((fun (s : Slab) => s.id) ∘ fun i =>
                    ({ id := i, base := baseAddr + UInt64.ofNat (i * slabBytes),
                       byteSize := slabBytes, owner := .free, usedCells := 0 } : Slab)) = id := rfl
                rw [hid, List.map_id]
                exact List.nodup_range
              rangesOk := by
                intro s hs
                simp only [MonitorState.init, MemPool.mkUniform, List.mem_map, List.mem_range] at hs
                obtain ⟨i, hi, rfl⟩ := hs
                refine ⟨hsz, ?_⟩
                change (baseAddr + UInt64.ofNat (i * slabBytes)).toNat + slabBytes ≤ 2 ^ 64
                rw [haddr i hi]
                have hle : (i + 1) * slabBytes ≤ n * slabBytes :=
                  Nat.mul_le_mul_right slabBytes hi
                rw [Nat.add_mul, Nat.one_mul] at hle
                omega
              disjoint := by
                intro i j hi hj hne
                simp only [MonitorState.init, MemPool.mkUniform, List.length_map,
                  List.length_range] at hi hj
                simp only [MonitorState.init, MemPool.mkUniform, List.getElem_map,
                  List.getElem_range]
                unfold Slab.Disjoint IntervalDisjoint
                change (baseAddr + UInt64.ofNat (i * slabBytes)).toNat + slabBytes ≤
                         (baseAddr + UInt64.ofNat (j * slabBytes)).toNat ∨
                       (baseAddr + UInt64.ofNat (j * slabBytes)).toNat + slabBytes ≤
                         (baseAddr + UInt64.ofNat (i * slabBytes)).toNat
                rw [haddr i hi, haddr j hj]
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · left
                  have hle : (i + 1) * slabBytes ≤ j * slabBytes :=
                    Nat.mul_le_mul_right slabBytes hlt
                  rw [Nat.add_mul, Nat.one_mul] at hle; omega
                · right
                  have hle : (j + 1) * slabBytes ≤ i * slabBytes :=
                    Nat.mul_le_mul_right slabBytes hgt
                  rw [Nat.add_mul, Nat.one_mul] at hle; omega }
          validPrivateCls := by
            intro s hs o c ho
            simp only [MonitorState.init, MemPool.mkUniform, List.mem_map] at hs
            obtain ⟨_, _, rfl⟩ := hs; cases ho
          validNetDmaCls := by
            intro s hs o c r ho
            simp only [MonitorState.init, MemPool.mkUniform, List.mem_map] at hs
            obtain ⟨_, _, rfl⟩ := hs; cases ho
          validGpuDmaClass := by
            intro s hs o c j ho
            simp only [MonitorState.init, MemPool.mkUniform, List.mem_map] at hs
            obtain ⟨_, _, rfl⟩ := hs; cases ho
          arenaIdsNodup := by simp [MonitorState.init, MemPool.mkUniform]
          arenaIdsLt := by simp [MonitorState.init, MemPool.mkUniform]
          arenasLive := by simp [MonitorState.init, MemPool.mkUniform]
          slabToArena := by
            intro s hs aid ho
            simp only [MonitorState.init, MemPool.mkUniform, List.mem_map] at hs
            obtain ⟨_, _, rfl⟩ := hs; cases ho
          arenaToSlab := by simp [MonitorState.init, MemPool.mkUniform] }
      ipcOk :=
        { idsNodup := by simp [MonitorState.init, ChannelTable.empty]
          idsLt := by simp [MonitorState.init, ChannelTable.empty]
          capPos := by simp [MonitorState.init, ChannelTable.empty]
          bounded := by simp [MonitorState.init, ChannelTable.empty]
          closedEmpty := by simp [MonitorState.init, ChannelTable.empty]
          typeMatch := by simp [MonitorState.init, ChannelTable.empty] }
      ownedInTransit := by simp [MonitorState.init, ChannelTable.empty]
      frozenInQueueLive := by simp [MonitorState.init, ChannelTable.empty]
      arenaChanRefBalance := by simp [MonitorState.init, MemPool.mkUniform]
      arenaChanRefExists := by simp [MonitorState.init, MemPool.mkUniform]
      netDmaRequiresHolder := by
        intro _ s hs o c r ho
        simp only [MonitorState.init, MemPool.mkUniform, List.mem_map] at hs
        obtain ⟨_, _, rfl⟩ := hs; cases ho
      gpuDmaRequiresHolder := by
        intro _ s hs o c j ho
        simp only [MonitorState.init, MemPool.mkUniform, List.mem_map] at hs
        obtain ⟨_, _, rfl⟩ := hs; cases ho }

end IxOS
