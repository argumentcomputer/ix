/-
  Batch-32 UInt32 upward closure + L1-hot 4×256 byte-bucket aggregation for
  `LightContext` component evaluation (eliminates per-component O(N) `upWalk`
  when `stage.comps.size ≥ 8`).
-/
module

public import Ix.Sharing.Exact.UniformSearchLocal
public import Ix.Sharing.Exact.AreaSearch
import all Ix.Sharing.Exact.UniformSearchLocal
import all Ix.Sharing.Exact.AreaSearch

public section

namespace Ix.Sharing.Exact

/-! ## Every `upWalk` empties its stack -/

private theorem nodup_le_length {l m : List Nat} (hnd : l.Nodup) (hsub : ∀ x ∈ l, x ∈ m) :
    l.length ≤ m.length := by
  induction l generalizing m with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨hna, hndl⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ m := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ l, x ∈ m.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hrec := ih hndl hsub'
    have her : (m.erase a).length + 1 = m.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < m.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem walkInv_out_le {dag : Dag} {isMember : Nat → Bool} {P : Array (Array Nat)}
    {st : Array Nat × Array Nat × Array Nat}
    (h : LocalSearch.WalkInv dag isMember P dag.size st) :
    st.2.1.size ≤ dag.size := by
  have hsub : ∀ x ∈ st.2.1.toList, x ∈ List.range dag.size := fun x hx =>
    List.mem_range.mpr (h.up x hx).lt
  have hle := nodup_le_length h.nodup hsub
  simpa using hle

private theorem walkInv_stack_le {dag : Dag} {isMember : Nat → Bool} {P : Array (Array Nat)}
    {st : Array Nat × Array Nat × Array Nat}
    (h : LocalSearch.WalkInv dag isMember P dag.size st) :
    st.2.2.size ≤ st.2.1.size := by
  have hle := nodup_le_length h.stackNodup h.stackIn
  simpa using hle

private def walkMeasure (n : Nat) (st : Array Nat × Array Nat × Array Nat) : Nat :=
  (n - st.2.1.size) + st.2.2.size

private theorem walkPush_measure {dag : Dag} {isMember : Nat → Bool} {P : Array (Array Nat)}
    {st : Array Nat × Array Nat × Array Nat} (q : Nat)
    (h : LocalSearch.WalkInv dag isMember P dag.size st) :
    walkMeasure dag.size (walkPush dag.size st q) = walkMeasure dag.size st := by
  obtain ⟨vis, out, stack⟩ := st
  unfold walkPush walkMeasure
  dsimp only
  by_cases hc : (decide (q < dag.size) && (vis[q]! == 0)) = true
  · simp only [hc, ↓reduceIte, Array.size_push]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    have hq_not : q ∉ out.toList := by
      intro hmem
      have hm := h.marks q
      simp only [hmem, ↓reduceIte] at hm
      omega
    have hsub : ∀ x ∈ q :: out.toList, x ∈ List.range dag.size := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_range.mpr hc.1
      · exact List.mem_range.mpr (h.up x hx).lt
    have hlt : out.size + 1 ≤ dag.size := by
      have := nodup_le_length (List.nodup_cons.mpr ⟨hq_not, h.nodup⟩) hsub
      simpa using this
    omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

private theorem walkFold_measure {dag : Dag} {isMember : Nat → Bool} {P : Array (Array Nat)}
    (except : Nat → Prop) :
    ∀ (qs : List Nat) (vis out stack : Array Nat),
      vis.size = dag.size →
      (∀ t, vis[t]! = if t ∈ out.toList then 1 else 0) →
      out.toList.Nodup →
      (∀ t ∈ out.toList, LocalSearch.Up dag isMember t) →
      (∀ t ∈ stack.toList, t ∈ out.toList) →
      stack.toList.Nodup →
      (∀ t ∈ out.toList, t ∉ stack.toList → ¬ except t → ∀ q ∈ (P[t]!).toList, q < dag.size → q ∈ out.toList) →
      (∀ q ∈ qs, q < dag.size → LocalSearch.Up dag isMember q) →
      walkMeasure dag.size (qs.foldl (walkPush dag.size) (vis, out, stack)) =
        walkMeasure dag.size (vis, out, stack)
  | [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | q :: qs, vis, out, stack, h1, h2, h3, h4, h5, h6, h7, hqs => by
    simp only [List.foldl_cons]
    have hstep_m : walkMeasure dag.size (walkPush dag.size (vis, out, stack) q) =
        walkMeasure dag.size (vis, out, stack) := by
      unfold walkPush walkMeasure; dsimp only
      by_cases hc : (decide (q < dag.size) && (vis[q]! == 0)) = true
      · simp only [hc, ↓reduceIte, Array.size_push]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        have hq_not : q ∉ out.toList := by
          intro hmem; have hm := h2 q; simp only [hmem, ↓reduceIte] at hm; omega
        have hsub : ∀ x ∈ q :: out.toList, x ∈ List.range dag.size := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_range.mpr hc.1
          · exact List.mem_range.mpr (h4 x hx).lt
        have hlt : out.size + 1 ≤ dag.size := by
          have := nodup_le_length (List.nodup_cons.mpr ⟨hq_not, h3⟩) hsub
          simpa using this
        omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, _, _⟩ :=
      LocalSearch.walkPush_spec (dag := dag) (isMember := isMember) (P := P) vis out stack except
        h1 h2 h3 h4 h5 h6 h7 q (hqs q List.mem_cons_self)
    generalize hw : walkPush dag.size (vis, out, stack) q = w at a1 a2 a3 a4 a5 a6 a7 hstep_m
    obtain ⟨vis', out', stack'⟩ := w
    rw [walkFold_measure except qs vis' out' stack' a1 a2 a3 a4 a5 a6 a7
      (fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')), hstep_m]

private theorem walkLoop_empty {dag : Dag} {isMember : Nat → Bool} :
    ∀ (fuel : Nat) (st : Array Nat × Array Nat × Array Nat),
      LocalSearch.WalkInv dag isMember (parentsOf dag) dag.size st →
      walkMeasure dag.size st ≤ fuel →
      (walkLoop (parentsOf dag) dag.size fuel st).2.2.isEmpty = true
  | 0, (vis, out, stack), _, hm => by
    unfold walkMeasure at hm
    dsimp only at hm
    unfold walkLoop
    have h0 : stack.size = 0 := by omega
    exact Array.isEmpty_iff_size_eq_zero.mpr h0
  | fuel + 1, (vis, out, stack), h, hm => by
    unfold walkLoop
    cases hb : stack.back? with
    | none =>
      simp only
      have h0 : stack.size = 0 := by
        cases hsz : stack.size
        · rfl
        · exfalso
          have hlt : stack.size - 1 < stack.size := by omega
          rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem hlt] at hb
          cases hb
      exact Array.isEmpty_iff_size_eq_zero.mpr h0
    | some c =>
      simp only
      obtain ⟨ys, rfl⟩ := Array.back?_eq_some_iff.mp hb
      have hcin : c ∈ out.toList := h.stackIn c (by simp)
      have hcup : LocalSearch.Up dag isMember c := h.up c hcin
      rw [Array.pop_push, ← Array.foldl_toList]
      have hpop : walkMeasure dag.size (vis, out, ys) ≤ fuel := by
        unfold walkMeasure at hm ⊢
        dsimp only at hm ⊢
        simp only [Array.size_push] at hm
        omega
      have hsn : ys.toList.Nodup ∧ c ∉ ys.toList := by
        have := h.stackNodup
        rw [Array.toList_push, List.nodup_append] at this
        exact ⟨this.1, fun hm' => this.2.2 c hm' c (List.mem_singleton_self c) rfl⟩
      have hfold_m := walkFold_measure (dag := dag) (isMember := isMember) (P := parentsOf dag)
        (fun t => t = c) ((parentsOf dag)[c]!).toList vis out ys h.size h.marks h.nodup h.up
        (fun t ht => h.stackIn t (by rw [Array.toList_push]; exact List.mem_append_left _ ht))
        hsn.1
        (fun t ht hty htc q hq hqn => h.done t ht (by
          rw [Array.toList_push, List.mem_append, List.mem_singleton]
          rintro (h1 | rfl)
          · exact hty h1
          · exact htc rfl) q hq hqn)
        (fun q hq hqn => by
          have hp : q ∈ (parentsOf dag)[c]! := Array.mem_toList_iff.mp hq
          rw [LocalSearch.mem_parentsOf] at hp
          exact .par hqn hp.2.2 hcup)
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, _, b9⟩ :=
        LocalSearch.walkFold_spec (dag := dag) (isMember := isMember) (P := parentsOf dag)
          (fun t => t = c) ((parentsOf dag)[c]!).toList vis out ys h.size h.marks h.nodup h.up
          (fun t ht => h.stackIn t (by rw [Array.toList_push]; exact List.mem_append_left _ ht))
          hsn.1
          (fun t ht hty htc q hq hqn => h.done t ht (by
            rw [Array.toList_push, List.mem_append, List.mem_singleton]
            rintro (h1 | rfl)
            · exact hty h1
            · exact htc rfl) q hq hqn)
          (fun q hq hqn => by
            have hp : q ∈ (parentsOf dag)[c]! := Array.mem_toList_iff.mp hq
            rw [LocalSearch.mem_parentsOf] at hp
            exact .par hqn hp.2.2 hcup)
      have hinv' : LocalSearch.WalkInv dag isMember (parentsOf dag) dag.size
          (((parentsOf dag)[c]!).toList.foldl (walkPush dag.size) (vis, out, ys)) :=
        ⟨b1, b2, b3, b4, b5, b6, fun t ht hts q hq hqn => by
          by_cases htc : t = c
          · subst htc; exact b9 q hq hqn
          · exact b7 t ht hts htc q hq hqn⟩
      exact walkLoop_empty fuel _ hinv' (by omega)

theorem upWalk_stack_empty (dag : Dag) (members : Array Nat) :
    (upWalk (parentsOf dag) members (Array.replicate dag.size 0)).2.2.isEmpty = true := by
  let isMem : Nat → Bool := fun t => (markTable dag.size members)[t]!
  have hm0 : ∀ (t : Nat), (Array.replicate dag.size (0 : Nat))[t]! = if t ∈ (#[] : Array Nat).toList then 1 else 0 := by
    intro t
    by_cases h : t < dag.size
    · rw [getElem!_pos _ t (by simpa using h)]; simp
    · rw [getElem!_neg _ t (by simpa using h)]; simp
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, _, _⟩ :=
    LocalSearch.walkFold_spec (dag := dag) (isMember := isMem) (P := parentsOf dag) (n := dag.size)
      (fun _ => False) members.toList (Array.replicate dag.size 0) #[] #[] (by simp) hm0
      (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun q hq hqn => .mem hqn (by
        show (markTable dag.size members)[q]! = true
        rw [LocalSearch.markTable_read]; simp [hqn, Array.mem_toList_iff.mp hq]))
  have hinv0 : LocalSearch.WalkInv dag isMem (parentsOf dag) dag.size
      (members.toList.foldl (walkPush dag.size) (Array.replicate dag.size 0, #[], #[])) :=
    ⟨a1, a2, a3, a4, a5, a6, fun t ht hts q hq hqn => a7 t ht hts (fun h => h) q hq hqn⟩
  have hmeas : walkMeasure dag.size
      (members.toList.foldl (walkPush dag.size) (Array.replicate dag.size 0, #[], #[])) ≤ dag.size + 1 := by
    have h1 := walkInv_out_le hinv0
    have h2 := walkInv_stack_le hinv0
    unfold walkMeasure; omega
  unfold upWalk
  simp only [Array.size_replicate]
  rw [← Array.foldl_toList]
  exact walkLoop_empty (dag.size + 1) _ hinv0 hmeas

/-! ## Batch-32 UInt32 upward closure + 4×256 byte buckets -/

@[inline] def batchUpBucketSum (buckets : Array Nat) (r : Nat) : Nat :=
  let base := (r / 8) * 256
  let bit := 1 <<< (r % 8)
  foldRange (fun acc v => if (v &&& bit) != 0 then acc + buckets[base + v]! else acc) 1 255 0

@[inline] private def addToBuckets (bk : Array Nat) (m : UInt32) (w : Nat) : Array Nat :=
  let b0 := (m &&& 0xFF).toNat
  let bk := if b0 == 0 then bk else bk.modify b0 (· + w)
  let b1 := ((m >>> 8) &&& 0xFF).toNat
  let bk := if b1 == 0 then bk else bk.modify (256 + b1) (· + w)
  let b2 := ((m >>> 16) &&& 0xFF).toNat
  let bk := if b2 == 0 then bk else bk.modify (512 + b2) (· + w)
  let b3 := (m >>> 24).toNat
  if b3 == 0 then bk else bk.modify (768 + b3) (· + w)

private def batch32UpSeed (n : Nat) (comps : Array (Array Nat)) (b : Nat) :
    Nat → Nat → Array UInt32 → Nat → Array UInt32 × Nat
  | 0, _, reach, minM => (reach, minM)
  | k + 1, r, reach, minM =>
    let bit : UInt32 := (1 : UInt32) <<< r.toUInt32
    let (reach, minM) := (comps[b + r]!).foldl (fun (st : Array UInt32 × Nat) m =>
      match st with
      | (reach, minM) =>
        if m < n then (reach.set! m (reach[m]! ||| bit), min minM m) else (reach, minM))
      (reach, minM)
    batch32UpSeed n comps b k (r + 1) reach minM

private def batch32UpStep (dag : Dag) (opaq : Array Bool) (inl : Array Nat)
    (st : Array UInt32 × Array Nat × Array Nat) (u : Nat) :
    Array UInt32 × Array Nat × Array Nat :=
  match st with
  | (reach, cntBk, inlBk) =>
    let m := (dag.node u).children.foldl (fun a c => a ||| reach[c]!) reach[u]!
    if m == 0 then (reach, cntBk, inlBk)
    else
      let reach := reach.set! u m
      let cntBk := addToBuckets cntBk m 1
      let inlBk := if opaq[u]! then addToBuckets inlBk m inl[u]! else inlBk
      (reach, cntBk, inlBk)

/-- Compute upward-closure bitmasks, closure sizes, and opaque inline-cost bucket sums
for up to 32 components `comps[b .. b + len)` in one O(N) unboxed `UInt32` pass. -/
def batch32UpClosure (dag : Dag) (opaq : Array Bool) (inl : Array Nat)
    (comps : Array (Array Nat)) (b len : Nat) :
    Array UInt32 × Array Nat × Array Nat :=
  let n := dag.size
  let (reach0, minM) := batch32UpSeed n comps b len 0 (Array.replicate n 0) n
  foldRange (batch32UpStep dag opaq inl) minM (n - minM)
    (reach0, Array.replicate 1024 0, Array.replicate 1024 0)

/-- Compute `areaK` for component `r` directly from the batch-32 `reach` mask and `inlBk` buckets. -/
@[inline] def batchAreaK (reach : Array UInt32) (r : Nat) (tb : TBase) (opaq : Array Bool)
    (roots area posA inlBk : Array Nat) : Nat :=
  let areaOpaq := area.foldl (fun s y => if opaq[y]! then s + tb.inl[y]! else s) 0
  let kBase := batchUpBucketSum inlBk r - areaOpaq
  let rs := r.toUInt32
  roots.foldl (fun k root =>
    if (((reach[root]! >>> rs) &&& 1) != 0) && posA[root]! == 0 then k + tb.cost[root]! else k) kBase

/-! ## Correctness proof for `batch32UpClosure` -/

private theorem getElem!_setBang_u {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α) :
    (a.set! i v)[j]! = if j = i then (if i < a.size then v else a[j]!) else a[j]! := by
  rw [Array.set!_eq_setIfInBounds]
  by_cases hji : j = i
  · subst hji
    by_cases hi : j < a.size
    · rw [getElem!_pos _ j (by simp [hi])]; simp [hi]
    · have hnoop : a.setIfInBounds j v = a := by
        apply Array.ext
        · simp
        · intro k hk1 hk2
          have hne : j ≠ k := by omega
          simp [hk2, hne]
      rw [hnoop]; simp [hi]
  · simp only [hji, ↓reduceIte]
    by_cases hj : j < a.size
    · rw [getElem!_pos _ j (by simp [hj]), getElem!_pos a j hj]; simp [hj, Ne.symm hji]
    · rw [getElem!_neg _ j (by simp [hj]), getElem!_neg a j hj]

private theorem nat_and_two_pow_bne_zero_u (v bit : Nat) :
    ((v &&& (1 <<< bit)) != 0) = v.testBit bit := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    by_cases htb : v.testBit bit = true
    · exact htb
    · exfalso; apply hne
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hkb : bit = k
      · subst hkb; simp [htb]
      · simp [hkb]
  · intro htb hz
    have := congrArg (fun x => x.testBit bit) hz
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, htb] at this
    simp at this

private theorem uint32_testBit_one_shl_u (r j : Nat) (hr : r < 32) :
    ((1 : UInt32) <<< r.toUInt32).toNat.testBit j = decide (j = r) := by
  have h1 : ((1 : UInt32) <<< r.toUInt32).toNat = 2 ^ r := by
    rw [UInt32.toNat_shiftLeft]
    have hr32 : r.toUInt32.toNat % 32 = r := by
      have hmod : r % 2 ^ 32 = r := Nat.mod_eq_of_lt (by omega)
      change (r % 2 ^ 32) % 32 = r
      rw [hmod, Nat.mod_eq_of_lt hr]
    rw [hr32, UInt32.toNat_one, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hr)
  rw [h1, Nat.testBit_two_pow]
  by_cases h : r = j
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem uint32_shr_and_one_u (m : UInt32) (r : Nat) (hr : r < 32) :
    (((m >>> r.toUInt32) &&& 1) != 0) = m.toNat.testBit r := by
  have hr32 : r.toUInt32.toNat % 32 = r := by
    have hmod : r % 2 ^ 32 = r := Nat.mod_eq_of_lt (by omega)
    change (r % 2 ^ 32) % 32 = r
    rw [hmod, Nat.mod_eq_of_lt hr]
  have hval : ((m >>> r.toUInt32) &&& 1).toNat = (m.toNat >>> r) % 2 := by
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, hr32, UInt32.toNat_one, Nat.and_one_is_mod]
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, ne_eq, ← UInt32.toNat_inj, hval, UInt32.toNat_zero,
    Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod, bne_iff_ne, ne_eq]

private theorem byte_of_uint32_testBit_u (m : UInt32) (g bit : Nat) (hg : g < 4) (hbit : bit < 8) :
    let byteVal :=
      if g = 0 then (m &&& 0xFF).toNat
      else if g = 1 then ((m >>> 8) &&& 0xFF).toNat
      else if g = 2 then ((m >>> 16) &&& 0xFF).toNat
      else (m >>> 24).toNat
    byteVal < 256 ∧ (((byteVal &&& (1 <<< bit)) != 0) = m.toNat.testBit (g * 8 + bit)) := by
  have hm : m.toNat < 2 ^ 32 := m.toBitVec.isLt
  have hbv : (if g = 0 then (m &&& 0xFF).toNat
      else if g = 1 then ((m >>> 8) &&& 0xFF).toNat
      else if g = 2 then ((m >>> 16) &&& 0xFF).toNat
      else (m >>> 24).toNat) = (m.toNat / 2 ^ (g * 8)) % 256 := by
    have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · simp [UInt32.toNat_and, Nat.and_two_pow_sub_one_eq_mod (n := 8)]
    · simp [UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        Nat.and_two_pow_sub_one_eq_mod (n := 8)]
    · simp [UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        Nat.and_two_pow_sub_one_eq_mod (n := 8)]
    · simp only [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have hdiv : m.toNat / 2 ^ 24 < 256 := by omega
      simp [Nat.mod_eq_of_lt hdiv]
  dsimp only
  rw [hbv]
  refine ⟨Nat.mod_lt _ (by decide), ?_⟩
  rw [nat_and_two_pow_bne_zero_u, show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow,
    decide_eq_true hbit, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]

private theorem foldRange_congr_step_u {α : Type} (f g : α → Nat → α) (s k : Nat) (init : α)
    (h : ∀ i, s ≤ i → i < s + k → ∀ a, f a i = g a i) :
    foldRange f s k init = foldRange g s k init := by
  induction k generalizing s init with
  | zero => rfl
  | succ k ih =>
    unfold foldRange
    rw [h s (Nat.le_refl _) (by omega) init]
    exact ih (s + 1) _ (fun i h1 h2 a => h i (by omega) (by omega) a)

private theorem foldRange_eq_range_foldl_u {α : Type} (f : α → Nat → α) (s k : Nat) (init : α) :
    foldRange f s k init = (List.range' s k).foldl f init := by
  induction k generalizing s init with
  | zero => rfl
  | succ k ih =>
    unfold foldRange
    simp only [List.range', List.foldl_cons]
    exact ih (s + 1) (f init s)

private theorem batchUpBucketSum_modify_other (buckets : Array Nat) (hsz : buckets.size = 1024)
    (r idx w : Nat) (hr : r < 32) (hother : idx < (r / 8) * 256 ∨ (r / 8) * 256 + 256 ≤ idx) :
    batchUpBucketSum (buckets.modify idx (· + w)) r = batchUpBucketSum buckets r := by
  unfold batchUpBucketSum
  apply foldRange_congr_step_u
  intro v hv1 hv2 acc
  have hne : idx ≠ (r / 8) * 256 + v := by omega
  have h1 : (r / 8) * 256 + v < (buckets.modify idx (· + w)).size := by rw [Array.size_modify, hsz]; omega
  have h2 : (r / 8) * 256 + v < buckets.size := by rw [hsz]; omega
  rw [getElem!_pos (buckets.modify idx (· + w)) _ h1, getElem!_pos buckets _ h2, Array.getElem_modify]
  simp [hne]

private theorem batchUpBucketSum_modify_same (buckets : Array Nat) (hsz : buckets.size = 1024)
    (r bval w : Nat) (hr : r < 32) (hb1 : 1 ≤ bval) (hb2 : bval < 256) :
    batchUpBucketSum (buckets.modify ((r / 8) * 256 + bval) (· + w)) r =
      batchUpBucketSum buckets r + if (bval &&& (1 <<< (r % 8))) != 0 then w else 0 := by
  unfold batchUpBucketSum
  let base := (r / 8) * 256
  let bit := 1 <<< (r % 8)
  have hfold_add : ∀ (k' s' a d : Nat),
      foldRange (fun acc v => if (v &&& bit) != 0 then acc + buckets[base + v]! else acc) s' k' (a + d) =
      foldRange (fun acc v => if (v &&& bit) != 0 then acc + buckets[base + v]! else acc) s' k' a + d := by
    intro k'
    induction k' with
    | zero => intro s' a d; rfl
    | succ k' ih' =>
      intro s' a d; unfold foldRange
      by_cases hm : ((s' &&& bit) != 0) = true
      · simp only [hm, ↓reduceIte]
        have : a + d + buckets[base + s']! = a + buckets[base + s']! + d := by omega
        rw [this, ih']
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, ih']
  suffices h : ∀ (k s acc : Nat), s + k ≤ 256 →
      foldRange (fun acc v => if (v &&& bit) != 0 then acc + (buckets.modify (base + bval) (· + w))[base + v]! else acc) s k acc =
      foldRange (fun acc v => if (v &&& bit) != 0 then acc + buckets[base + v]! else acc) s k acc +
        if (decide (s ≤ bval) && decide (bval < s + k) && ((bval &&& bit) != 0)) then w else 0 by
    have h0 := h 255 1 0 (by omega)
    have hcond : (decide (1 ≤ bval) && decide (bval < 1 + 255) && ((bval &&& bit) != 0)) =
        ((bval &&& bit) != 0) := by
      have ha : decide (1 ≤ bval) = true := decide_eq_true hb1
      have hb : decide (bval < 1 + 255) = true := decide_eq_true (by omega)
      simp [ha, hb]
    simpa only [hcond] using h0
  intro k
  induction k with
  | zero =>
    intro s acc _
    have hfalse : (decide (s ≤ bval) && decide (bval < s + 0) && ((bval &&& bit) != 0)) = false := by
      by_cases h1 : s ≤ bval
      · have h2 : decide (bval < s + 0) = false := decide_eq_false (by omega)
        rw [h2]; simp
      · have h2 : decide (s ≤ bval) = false := decide_eq_false h1
        rw [h2]; rfl
    rw [hfalse]; simp [foldRange]
  | succ k ih =>
    intro s acc hle
    unfold foldRange
    rw [ih (s + 1) _ (by omega)]
    by_cases hsb : bval = s
    · subst hsb
      have hget : (buckets.modify (base + bval) (· + w))[base + bval]! = buckets[base + bval]! + w := by
        have h1 : base + bval < (buckets.modify (base + bval) (· + w)).size := by rw [Array.size_modify, hsz]; omega
        have h2 : base + bval < buckets.size := by rw [hsz]; omega
        rw [getElem!_pos (buckets.modify (base + bval) (· + w)) _ h1, getElem!_pos buckets _ h2, Array.getElem_modify]
        simp
      rw [hget]
      have h1 : (decide (bval + 1 ≤ bval) && decide (bval < bval + 1 + k) && ((bval &&& bit) != 0)) = false := by
        have : decide (bval + 1 ≤ bval) = false := decide_eq_false (by omega)
        simp [this]
      have h2 : (decide (bval ≤ bval) && decide (bval < bval + (k + 1)) && ((bval &&& bit) != 0)) =
          ((bval &&& bit) != 0) := by simp
      rw [h1, h2]
      cases hm : ((bval &&& bit) != 0)
      · simp
      · simp only [↓reduceIte]
        have hstep : acc + (buckets[base + bval]! + w) = (acc + buckets[base + bval]!) + w := by omega
        rw [hstep, hfold_add]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    · have hget : (buckets.modify (base + bval) (· + w))[base + s]! = buckets[base + s]! := by
        have h1 : base + s < (buckets.modify (base + bval) (· + w)).size := by rw [Array.size_modify, hsz]; omega
        have h2 : base + s < buckets.size := by rw [hsz]; omega
        rw [getElem!_pos (buckets.modify (base + bval) (· + w)) _ h1, getElem!_pos buckets _ h2, Array.getElem_modify]
        simp [hsb]
      rw [hget]
      have hcond : (decide (s + 1 ≤ bval) && decide (bval < s + 1 + k) && ((bval &&& bit) != 0)) =
          (decide (s ≤ bval) && decide (bval < s + (k + 1)) && ((bval &&& bit) != 0)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor <;> rintro ⟨⟨ha, hb⟩, hc⟩ <;> exact ⟨⟨by omega, by omega⟩, hc⟩
      rw [hcond]

private theorem addToBuckets_size (bk : Array Nat) (m : UInt32) (w : Nat) (hsz : bk.size = 1024) :
    (addToBuckets bk m w).size = 1024 := by
  unfold addToBuckets
  dsimp only
  split <;> split <;> split <;> split <;> simp [hsz]

private theorem addToBuckets_sum (bk : Array Nat) (hsz : bk.size = 1024) (m : UInt32) (w r : Nat)
    (hr : r < 32) :
    batchUpBucketSum (addToBuckets bk m w) r =
      batchUpBucketSum bk r + if m.toNat.testBit r then w else 0 := by
  unfold addToBuckets
  let b0 := (m &&& 0xFF).toNat
  let bk0 := if b0 == 0 then bk else bk.modify b0 (· + w)
  let b1 := ((m >>> 8) &&& 0xFF).toNat
  let bk1 := if b1 == 0 then bk0 else bk0.modify (256 + b1) (· + w)
  let b2 := ((m >>> 16) &&& 0xFF).toNat
  let bk2 := if b2 == 0 then bk1 else bk1.modify (512 + b2) (· + w)
  let b3 := (m >>> 24).toNat
  let bk3 := if b3 == 0 then bk2 else bk2.modify (768 + b3) (· + w)
  have hsz0 : bk0.size = 1024 := by dsimp only [bk0]; split <;> simp [hsz]
  have hsz1 : bk1.size = 1024 := by dsimp only [bk1]; split <;> simp [hsz0]
  have hsz2 : bk2.size = 1024 := by dsimp only [bk2]; split <;> simp [hsz1]
  have hupd : ∀ (g : Nat) (arr : Array Nat) (bv : Nat),
      g < 4 → arr.size = 1024 → bv < 256 →
      batchUpBucketSum (if bv == 0 then arr else arr.modify (g * 256 + bv) (· + w)) r =
      batchUpBucketSum arr r + if g = r / 8 ∧ ((bv &&& (1 <<< (r % 8))) != 0) = true then w else 0 := by
    intro g arr bv hg hasz hbv
    by_cases hbv0 : (bv == 0) = true
    · simp only [hbv0, ↓reduceIte]
      have hbz : bv = 0 := beq_iff_eq.mp hbv0
      subst hbz; simp
    · simp only [hbv0, Bool.false_eq_true, ↓reduceIte]
      have hbv1 : 1 ≤ bv := by
        have hne : bv ≠ 0 := fun h => hbv0 (by simp [h])
        omega
      by_cases hgr : g = r / 8
      · subst hgr
        rw [batchUpBucketSum_modify_same arr hasz r bv w hr hbv1 hbv]; simp
      · rw [batchUpBucketSum_modify_other arr hasz r (g * 256 + bv) w hr (by omega)]; simp [hgr]
  have hb0_p := byte_of_uint32_testBit_u m 0 (r % 8) (by decide) (Nat.mod_lt _ (by decide))
  have hb1_p := byte_of_uint32_testBit_u m 1 (r % 8) (by decide) (Nat.mod_lt _ (by decide))
  have hb2_p := byte_of_uint32_testBit_u m 2 (r % 8) (by decide) (Nat.mod_lt _ (by decide))
  have hb3_p := byte_of_uint32_testBit_u m 3 (r % 8) (by decide) (Nat.mod_lt _ (by decide))
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
    show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
    show (3 : Nat) ≠ 2 by decide] at hb0_p hb1_p hb2_p hb3_p
  have h3 : batchUpBucketSum bk3 r = batchUpBucketSum bk2 r + if 3 = r / 8 ∧ ((b3 &&& (1 <<< (r % 8))) != 0) = true then w else 0 :=
    hupd 3 bk2 b3 (by decide) hsz2 hb3_p.1
  have h2 : batchUpBucketSum bk2 r = batchUpBucketSum bk1 r + if 2 = r / 8 ∧ ((b2 &&& (1 <<< (r % 8))) != 0) = true then w else 0 :=
    hupd 2 bk1 b2 (by decide) hsz1 hb2_p.1
  have h1 : batchUpBucketSum bk1 r = batchUpBucketSum bk0 r + if 1 = r / 8 ∧ ((b1 &&& (1 <<< (r % 8))) != 0) = true then w else 0 := by
    simpa only [Nat.one_mul] using hupd 1 bk0 b1 (by decide) hsz0 hb1_p.1
  have h0 : batchUpBucketSum bk0 r = batchUpBucketSum bk r + if 0 = r / 8 ∧ ((b0 &&& (1 <<< (r % 8))) != 0) = true then w else 0 := by
    simpa only [Nat.zero_mul, Nat.zero_add] using hupd 0 bk b0 (by decide) hsz hb0_p.1
  change batchUpBucketSum bk3 r = batchUpBucketSum bk r + _
  rw [h3, h2, h1, h0]
  have hrg : r / 8 = 0 ∨ r / 8 = 1 ∨ r / 8 = 2 ∨ r / 8 = 3 := by omega
  rcases hrg with hq | hq | hq | hq
  · simp only [hq, true_and, false_and, ↓reduceIte, Nat.add_zero,
      show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 0 by decide]
    change batchUpBucketSum bk r + (if ((b0 &&& (1 <<< (r % 8))) != 0) = true then w else 0) = _
    rw [hb0_p.2, show 0 * 8 + r % 8 = r by omega]
  · simp only [hq, true_and, false_and, ↓reduceIte, Nat.add_zero,
      show (0 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide]
    change batchUpBucketSum bk r + (if ((b1 &&& (1 <<< (r % 8))) != 0) = true then w else 0) = _
    rw [hb1_p.2, show 1 * 8 + r % 8 = r by omega]
  · simp only [hq, true_and, false_and, ↓reduceIte, Nat.add_zero,
      show (0 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 2 by decide, show (3 : Nat) ≠ 2 by decide]
    change batchUpBucketSum bk r + (if ((b2 &&& (1 <<< (r % 8))) != 0) = true then w else 0) = _
    rw [hb2_p.2, show 2 * 8 + r % 8 = r by omega]
  · simp only [hq, true_and, false_and, ↓reduceIte, Nat.add_zero,
      show (0 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 3 by decide, show (2 : Nat) ≠ 3 by decide]
    change batchUpBucketSum bk r + (if ((b3 &&& (1 <<< (r % 8))) != 0) = true then w else 0) = _
    rw [hb3_p.2, show 3 * 8 + r % 8 = r by omega]

private theorem foldl_or_testBit_u (reach : Array UInt32) (r : Nat) :
    ∀ (l : List Nat) (init : UInt32),
      (l.foldl (fun a c => a ||| reach[c]!) init).toNat.testBit r = true ↔
        init.toNat.testBit r = true ∨ ∃ c ∈ l, reach[c]!.toNat.testBit r = true
  | [], init => by simp
  | c :: l, init => by
    simp only [List.foldl_cons, foldl_or_testBit_u, UInt32.toNat_or, Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ((h | h) | ⟨x, hx, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨c, List.mem_cons_self, h⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, h⟩
    · rintro (h | ⟨x, hx, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨x, hx, h⟩

private theorem batch32UpSeed_inner (n r : Nat) (hr : r < 32) :
    ∀ (ms : List Nat) (reach : Array UInt32) (minM : Nat),
      reach.size = n → minM ≤ n →
      let bit : UInt32 := (1 : UInt32) <<< r.toUInt32
      let res := ms.foldl (fun (st : Array UInt32 × Nat) m =>
        match st with
        | (reach, minM) =>
          if m < n then (reach.set! m (reach[m]! ||| bit), min minM m) else (reach, minM))
        (reach, minM)
      res.1.size = n ∧ res.2 ≤ minM ∧
        (∀ m ∈ ms, m < n → res.2 ≤ m) ∧
        (∀ u, u < n → ∀ j, j < 32 →
          (res.1[u]!.toNat.testBit j = true ↔
            reach[u]!.toNat.testBit j = true ∨ (j = r ∧ u ∈ ms)))
  | [], reach, minM, hsz, _ => ⟨hsz, Nat.le_refl _, fun _ hm => by simp at hm, fun _ _ _ _ => by simp⟩
  | m0 :: ms, reach, minM, hsz, hmin => by
    simp only [List.foldl_cons]
    let bit : UInt32 := (1 : UInt32) <<< r.toUInt32
    by_cases hm0 : m0 < n
    · simp only [hm0, ↓reduceIte]
      have hrec := batch32UpSeed_inner n r hr ms (reach.set! m0 (reach[m0]! ||| bit)) (min minM m0)
        (by simp [hsz]) (by omega)
      refine ⟨hrec.1, Nat.le_trans hrec.2.1 (Nat.min_le_left _ _), fun m hm hmn => ?_, fun u hu j hj => ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact Nat.le_trans hrec.2.1 (Nat.min_le_right _ _)
        · exact hrec.2.2.1 m hm hmn
      · rw [hrec.2.2.2 u hu j hj, getElem!_setBang_u]
        by_cases hum : u = m0
        · subst hum
          have hlt : u < reach.size := by omega
          simp only [↓reduceIte, hlt, UInt32.toNat_or, Nat.testBit_or, Bool.or_eq_true,
            bit, uint32_testBit_one_shl_u r j hr, decide_eq_true_eq, List.mem_cons]
          constructor
          · rintro ((h | rfl) | ⟨rfl, h⟩)
            · exact Or.inl h
            · exact Or.inr ⟨rfl, Or.inl trivial⟩
            · exact Or.inr ⟨rfl, Or.inr h⟩
          · rintro (h | ⟨rfl, _ | h⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨rfl, h⟩
        · simp only [hum, ↓reduceIte, List.mem_cons, false_or]
    · simp only [hm0, ↓reduceIte]
      have hrec := batch32UpSeed_inner n r hr ms reach minM hsz hmin
      refine ⟨hrec.1, hrec.2.1, fun m hm hmn => ?_, fun u hu j hj => ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact absurd hmn hm0
        · exact hrec.2.2.1 m hm hmn
      · rw [hrec.2.2.2 u hu j hj, List.mem_cons]
        have hne : u ≠ m0 := fun h => hm0 (h ▸ hu)
        simp [hne]

private theorem batch32UpSeed_spec (n : Nat) (comps : Array (Array Nat)) (b : Nat) :
    ∀ (k r : Nat) (reach : Array UInt32) (minM : Nat),
      r + k ≤ 32 → reach.size = n → minM ≤ n →
      (∀ j, j < r → ∀ m ∈ (comps[b + j]!).toList, m < n → minM ≤ m) →
      (∀ u, u < n → ∀ j, j < 32 →
        (reach[u]!.toNat.testBit j = true ↔ j < r ∧ u ∈ (comps[b + j]!).toList)) →
      let out := batch32UpSeed n comps b k r reach minM
      out.1.size = n ∧ out.2 ≤ n ∧
        (∀ j, j < r + k → ∀ m ∈ (comps[b + j]!).toList, m < n → out.2 ≤ m) ∧
        (∀ u, u < n → ∀ j, j < 32 →
          (out.1[u]!.toNat.testBit j = true ↔ j < r + k ∧ u ∈ (comps[b + j]!).toList))
  | 0, r, reach, minM, _, hsz, hmin, hprev, hbit => ⟨hsz, hmin, hprev, hbit⟩
  | k + 1, r, reach, minM, hrk, hsz, hmin, hprev, hbit => by
    dsimp only
    unfold batch32UpSeed
    simp only [← Array.foldl_toList]
    have hinner := batch32UpSeed_inner n r (by omega) (comps[b + r]!).toList reach minM hsz hmin
    let bit : UInt32 := (1 : UInt32) <<< r.toUInt32
    cases hst : (comps[b + r]!).toList.foldl (fun (st : Array UInt32 × Nat) m =>
        match st with
        | (reach, minM) =>
          if m < n then (reach.set! m (reach[m]! ||| bit), min minM m) else (reach, minM))
        (reach, minM) with
    | mk reach1 minM1 =>
      dsimp only at hinner
      rw [hst] at hinner
      obtain ⟨hsz1, hmin1, hmem1, hbit1⟩ := hinner
      dsimp only at hsz1 hmin1 hmem1 hbit1 ⊢
      have hrec := batch32UpSeed_spec n comps b k (r + 1) reach1 minM1 (by omega) hsz1 (by omega)
        (fun j hj m hm hmn => by
          by_cases hjr : j < r
          · exact Nat.le_trans hmin1 (hprev j hjr m hm hmn)
          · have hjeq : j = r := by omega
            subst hjeq; exact hmem1 m hm hmn)
        (fun u hu j hj => by
          rw [hbit1 u hu j hj, hbit u hu j hj]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
            · exact ⟨by omega, h2⟩
            · exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩
            by_cases hjr : j < r
            · exact Or.inl ⟨hjr, h2⟩
            · have hjeq : j = r := by omega
              subst hjeq; exact Or.inr ⟨rfl, h2⟩)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrec

private theorem child_lt_of_cp_u {dag : Dag} (hcp : childrenPrecede dag.nodes = true)
    {t c : Nat} (ht : t < dag.size) (hc : c ∈ (dag.node t).children) : c < t := by
  have hlt : t < dag.nodes.size := by simpa [Dag.size] using ht
  have hall := Array.all_eq_true.mp hcp t (by simpa using hlt)
  simp only [Array.getElem_zipIdx] at hall
  have hnode : dag.node t = dag.nodes[t] := by
    unfold Dag.node; rw [Array.getElem?_eq_getElem hlt]; rfl
  rw [hnode] at hc
  have := of_decide_eq_true (Array.all_eq_true'.mp hall c hc); omega

private theorem up_ge_of_childrenPrecede {dag : Dag} (hcp : childrenPrecede dag.nodes = true)
    {isMem : Nat → Bool} {u : Nat} (h : LocalSearch.Up dag isMem u) :
    ∃ m, m ≤ u ∧ m < dag.size ∧ isMem m = true := by
  induction h with
  | mem hlt hm => exact ⟨_, Nat.le_refl _, hlt, hm⟩
  | @par t c hlt hc hu ih =>
    obtain ⟨m, hmc, hmlt, hmm⟩ := ih
    have hct : c < t := child_lt_of_cp_u hcp hlt hc
    exact ⟨m, by omega, hmlt, hmm⟩

private theorem perm_sum_eq_u {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem nodup_filter_perm_u {l : List Nat} {p : Nat → Bool} (hnd : l.Nodup) (n : Nat)
    (hiff : ∀ x, x ∈ l ↔ x < n ∧ p x = true) :
    l.Perm ((List.range n).filter p) := by
  apply (List.perm_ext_iff_of_nodup hnd (List.nodup_range.filter p)).mpr
  intro x
  rw [List.mem_filter, List.mem_range]
  exact hiff x

private theorem foldl_add_weight_sum (w : Nat → Nat) :
    ∀ (l : List Nat) (acc : Nat),
      l.foldl (fun acc t => acc + w t) acc = acc + (l.map w).sum
  | [], acc => by simp
  | a :: l, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_add_weight_sum w l]
    omega

private theorem foldRange_weight_eq_filter_sum (p : Nat → Bool) (w : Nat → Nat) (n : Nat) :
    foldRange (fun acc u => if p u then acc + w u else acc) 0 n 0 =
      (((List.range n).filter p).map w).sum := by
  rw [foldRange_eq_range_foldl_u, ← List.range_eq_range']
  suffices h : ∀ (l : List Nat) (acc : Nat),
      l.foldl (fun acc u => if p u then acc + w u else acc) acc = acc + ((l.filter p).map w).sum by
    simpa using h (List.range n) 0
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a l ih =>
    intro acc
    simp only [List.foldl_cons, List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
    · simp only [↓reduceIte, List.map_cons, List.sum_cons, ih]; omega

private theorem foldRange_succ_u (f : Nat → Nat → Nat) (s k acc : Nat) :
    foldRange f s (k + 1) acc = f (foldRange f s k acc) (s + k) := by
  rw [foldRange_eq_range_foldl_u, foldRange_eq_range_foldl_u]
  have hr : List.range' s (k + 1) = List.range' s k ++ [s + k] := by
    induction k generalizing s with
    | zero => simp [List.range']
    | succ k ih =>
      show s :: List.range' (s + 1) (k + 1) = s :: (List.range' (s + 1) k ++ [s + (k + 1)])
      congr 1
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih (s + 1)
  rw [hr, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem batchUpBucketSum_replicate_zero (r : Nat) (hr : r < 32) :
    batchUpBucketSum (Array.replicate 1024 0) r = 0 := by
  unfold batchUpBucketSum
  exact foldRange_induction
    (fun acc v => if (v &&& (1 <<< (r % 8))) != 0 then acc + (Array.replicate 1024 0)[(r / 8) * 256 + v]! else acc)
    (fun _ acc => acc = 0) 255 1 0 rfl
    (fun v acc hv1 hv2 hacc => by
      subst hacc
      have hlt : (r / 8) * 256 + v < 1024 := by omega
      rw [getElem!_pos _ _ (by simpa using hlt)]; simp)

theorem batch32UpClosure_spec {dag : Dag} (hcp : childrenPrecede dag.nodes = true)
    (opaq : Array Bool) (inl : Array Nat) (comps : Array (Array Nat)) {b len : Nat}
    (hlen : len ≤ 32) :
    let (reach, cntBk, inlBk) := batch32UpClosure dag opaq inl comps b len
    reach.size = dag.size ∧
      ∀ r, r < len →
        let members := comps[b + r]!
        let (marks, found, stack) := upWalk (parentsOf dag) members (Array.replicate dag.size 0)
        stack.isEmpty = true ∧
        (∀ (u : Nat), ((((reach[u]! >>> r.toUInt32) &&& 1) != 0) = (marks[u]! != 0))) ∧
        batchUpBucketSum cntBk r = found.size ∧
        batchUpBucketSum inlBk r = found.foldl (fun s u => if opaq[u]! then s + inl[u]! else s) 0 := by
  unfold batch32UpClosure
  dsimp only
  have hseed := batch32UpSeed_spec dag.size comps b len 0 (Array.replicate dag.size 0) dag.size
    (by omega) (by simp) (Nat.le_refl _)
    (fun j hj => absurd hj (Nat.not_lt_zero _))
    (fun u hu j _ => by
      rw [getElem!_pos _ u (by simpa using hu), Array.getElem_replicate]
      simp)
  cases hs : batch32UpSeed dag.size comps b len 0 (Array.replicate dag.size 0) dag.size with
  | mk reach0 minM =>
    rw [hs] at hseed
    obtain ⟨hr0sz, hminLe, hminM, hr0bit⟩ := hseed
    dsimp only at hr0sz hminLe hminM hr0bit ⊢
    let isMem (r : Nat) (t : Nat) : Bool := (markTable dag.size comps[b + r]!)[t]!
    have hisMem : ∀ r u, u < dag.size → (isMem r u = true ↔ u ∈ (comps[b + r]!).toList) := by
      intro r u hu
      dsimp only [isMem]
      rw [LocalSearch.markTable_read]
      simp [hu]
    let P (j : Nat) (st : Array UInt32 × Array Nat × Array Nat) : Prop :=
      st.1.size = dag.size ∧ st.2.1.size = 1024 ∧ st.2.2.size = 1024 ∧
      (∀ u, u < j → ∀ r, r < len → (st.1[u]!.toNat.testBit r = true ↔ LocalSearch.Up dag (isMem r) u)) ∧
      (∀ u, j ≤ u → u < dag.size → ∀ r, r < len →
        (st.1[u]!.toNat.testBit r = true ↔ u ∈ (comps[b + r]!).toList)) ∧
      (∀ r, r < len → batchUpBucketSum st.2.1 r =
        foldRange (fun a u => if (upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).1[u]! != 0 then a + 1 else a) 0 j 0) ∧
      (∀ r, r < len → batchUpBucketSum st.2.2 r =
        foldRange (fun a u => if (upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).1[u]! != 0 then a + (if opaq[u]! then inl[u]! else 0) else a) 0 j 0)
    have hmark_iff : ∀ r u,
        ((upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).1[u]! != 0) = true ↔
          LocalSearch.Up dag (isMem r) u := by
      intro r u
      obtain ⟨hinv, hfull⟩ := LocalSearch.upWalk_spec dag comps[b + r]!
      have hemp : (upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).2.2.toList = [] := by
        have h := upWalk_stack_empty dag comps[b + r]!
        simpa [Array.isEmpty_iff, Array.size_eq_zero_iff] using h
      rw [hinv.marks u, ← hfull hemp u]
      by_cases hmem : u ∈ (upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).2.1.toList
      · simp [hmem]
      · simp [hmem]
    have hP0 : P minM (reach0, Array.replicate 1024 0, Array.replicate 1024 0) := by
      refine ⟨hr0sz, by simp, by simp, fun u hu r hr => ?_, fun u _ hu r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
      · have hnot : ¬ LocalSearch.Up dag (isMem r) u := fun hup => by
          obtain ⟨m, hmu, hmlt, hmm⟩ := up_ge_of_childrenPrecede hcp hup
          have hm_in := (hisMem r m hmlt).mp hmm
          have := hminM r (by omega) m hm_in hmlt
          omega
        have hbit := hr0bit u (by omega) r (by omega)
        have hnotIn : u ∉ (comps[b + r]!).toList := fun hm => by
          have := hminM r (by omega) u hm (by omega); omega
        simp [hbit, hnotIn, hnot]
      · have hbit := hr0bit u hu r (by omega)
        rw [hbit, Nat.zero_add]; simp [hr]
      · rw [batchUpBucketSum_replicate_zero r (by omega)]
        symm
        exact foldRange_induction _ (fun _ a => a = 0) minM 0 0 rfl (fun u a _ hu ha => by
          subst ha
          have hnot : ¬ LocalSearch.Up dag (isMem r) u := fun hup => by
            obtain ⟨m, hmu, hmlt, hmm⟩ := up_ge_of_childrenPrecede hcp hup
            have := hminM r (by omega) m ((hisMem r m hmlt).mp hmm) hmlt
            omega
          have hmf : ((upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).1[u]! != 0) = false := by
            cases h : ((upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).1[u]! != 0)
            · rfl
            · exact absurd ((hmark_iff r u).mp h) hnot
          simp [hmf])
      · rw [batchUpBucketSum_replicate_zero r (by omega)]
        symm
        exact foldRange_induction _ (fun _ a => a = 0) minM 0 0 rfl (fun u a _ hu ha => by
          subst ha
          have hnot : ¬ LocalSearch.Up dag (isMem r) u := fun hup => by
            obtain ⟨m, hmu, hmlt, hmm⟩ := up_ge_of_childrenPrecede hcp hup
            have := hminM r (by omega) m ((hisMem r m hmlt).mp hmm) hmlt
            omega
          have hmf : ((upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).1[u]! != 0) = false := by
            cases h : ((upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).1[u]! != 0)
            · rfl
            · exact absurd ((hmark_iff r u).mp h) hnot
          simp [hmf])
    have hStep : ∀ u st, minM ≤ u → u < dag.size → P u st → P (u + 1) (batch32UpStep dag opaq inl st u) := by
      intro u ⟨reach, cntBk, inlBk⟩ _ hu ⟨hrsz, hcsz, hisz, hlt_u, hge_u, hcnt, hinl⟩
      unfold batch32UpStep
      dsimp only
      let m := (dag.node u).children.foldl (fun a c => a ||| reach[c]!) reach[u]!
      have hch_lt : ∀ c ∈ (dag.node u).children.toList, c < u := fun c hc =>
        child_lt_of_cp_u hcp hu (Array.mem_toList_iff.mp hc)
      have hm_bit : ∀ r, r < len → (m.toNat.testBit r = true ↔ LocalSearch.Up dag (isMem r) u) := by
        intro r hr
        dsimp only [m]
        rw [← Array.foldl_toList, foldl_or_testBit_u, hge_u u (Nat.le_refl _) hu r hr]
        constructor
        · rintro (h | ⟨c, hc, hrc⟩)
          · exact .mem hu ((hisMem r u hu).mpr h)
          · have hcu := hch_lt c hc
            exact .par hu (Array.mem_toList_iff.mp hc) ((hlt_u c hcu r hr).mp hrc)
        · intro hup
          cases hup with
          | mem _ hm => exact Or.inl ((hisMem r u hu).mp hm)
          | @par _ c _ hc hupc =>
            have hc_list := Array.mem_toList_iff.mpr hc
            exact Or.inr ⟨c, hc_list, (hlt_u c (hch_lt c hc_list) r hr).mpr hupc⟩
      have hfold_cnt : ∀ r, r < len →
          foldRange (fun a v => if (upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).1[v]! != 0 then a + 1 else a) 0 (u + 1) 0 =
          foldRange (fun a v => if (upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).1[v]! != 0 then a + 1 else a) 0 u 0 +
            if m.toNat.testBit r then 1 else 0 := by
        intro r hr
        rw [foldRange_succ_u, Nat.zero_add]
        by_cases hup : LocalSearch.Up dag (isMem r) u
        · simp [(hmark_iff r u).mpr hup, (hm_bit r hr).mpr hup]
        · have h1 : ((upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).1[u]! != 0) = false := by
            cases h : ((upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).1[u]! != 0)
            · rfl
            · exact absurd ((hmark_iff r u).mp h) hup
          have h2 : m.toNat.testBit r = false := by
            cases h : m.toNat.testBit r
            · rfl
            · exact absurd ((hm_bit r hr).mp h) hup
          simp [h1, h2]
      have hfold_inl : ∀ r, r < len →
          foldRange (fun a v => if (upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).1[v]! != 0 then a + (if opaq[v]! then inl[v]! else 0) else a) 0 (u + 1) 0 =
          foldRange (fun a v => if (upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).1[v]! != 0 then a + (if opaq[v]! then inl[v]! else 0) else a) 0 u 0 +
            if m.toNat.testBit r then (if opaq[u]! then inl[u]! else 0) else 0 := by
        intro r hr
        rw [foldRange_succ_u, Nat.zero_add]
        by_cases hup : LocalSearch.Up dag (isMem r) u
        · simp [(hmark_iff r u).mpr hup, (hm_bit r hr).mpr hup]
        · have h1 : ((upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).1[u]! != 0) = false := by
            cases h : ((upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).1[u]! != 0)
            · rfl
            · exact absurd ((hmark_iff r u).mp h) hup
          have h2 : m.toNat.testBit r = false := by
            cases h : m.toNat.testBit r
            · rfl
            · exact absurd ((hm_bit r hr).mp h) hup
          simp [h1, h2]
      by_cases hm0 : (m == 0) = true
      · simp only [m] at hm0
        simp only [hm0, ↓reduceIte]
        have hmz : m = 0 := beq_iff_eq.mp hm0
        refine ⟨hrsz, hcsz, hisz, fun v hv r hr => ?_, fun v hv1 hv2 r hr => hge_u v (by omega) hv2 r hr,
          fun r hr => ?_, fun r hr => ?_⟩
        · by_cases hvu : v = u
          · subst hvu
            have hbit0 : m.toNat.testBit r = false := by rw [hmz]; simp
            have hna : ¬ LocalSearch.Up dag (isMem r) v := fun ha => by
              have := (hm_bit r hr).mpr ha; rw [hbit0] at this; cases this
            have hru : reach[v]!.toNat.testBit r = false := by
              cases h : reach[v]!.toNat.testBit r
              · rfl
              · exact absurd (.mem hu ((hisMem r v hu).mpr ((hge_u v (Nat.le_refl _) hu r hr).mp h))) hna
            simp [hru, hna]
          · exact hlt_u v (by omega) r hr
        · rw [hcnt r hr, hfold_cnt r hr, hmz]; simp
        · rw [hinl r hr, hfold_inl r hr, hmz]; simp
      · simp only [m] at hm0
        simp only [hm0, Bool.false_eq_true, ↓reduceIte]
        have hisz' : (if opaq[u]! = true then addToBuckets inlBk m inl[u]! else inlBk).size = 1024 := by
          split
          · exact addToBuckets_size inlBk m inl[u]! hisz
          · exact hisz
        refine ⟨by simp [hrsz], addToBuckets_size cntBk m 1 hcsz, hisz',
          fun v hv r hr => ?_, fun v hv1 hv2 r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
        · rw [getElem!_setBang_u]
          by_cases hvu : v = u
          · subst hvu
            have hvlt : v < reach.size := by rw [hrsz]; exact hu
            simp only [hvlt, ↓reduceIte]
            exact hm_bit r hr
          · simp [hvu, hlt_u v (by omega) r hr]
        · rw [getElem!_setBang_u]
          have hne : v ≠ u := by omega
          simp [hne, hge_u v (by omega) hv2 r hr]
        · rw [addToBuckets_sum cntBk hcsz m 1 r (by omega), hcnt r hr, hfold_cnt r hr]
        · rw [hfold_inl r hr, ← hinl r hr]
          cases hop : opaq[u]!
          · simp
          · simp only [↓reduceIte]
            exact addToBuckets_sum inlBk hisz m inl[u]! r (by omega)
    have hfin := foldRange_induction (batch32UpStep dag opaq inl) P (dag.size - minM) minM
      (reach0, Array.replicate 1024 0, Array.replicate 1024 0) hP0
      (fun u st h1 h2 hp => hStep u st h1 (by omega) hp)
    have hadd : minM + (dag.size - minM) = dag.size := by omega
    rw [hadd] at hfin
    cases hf : foldRange (batch32UpStep dag opaq inl) minM (dag.size - minM)
        (reach0, Array.replicate 1024 0, Array.replicate 1024 0) with
    | mk reach rest =>
      cases rest with
      | mk cntBk inlBk =>
        rw [hf] at hfin
        obtain ⟨hrsz, _, _, hbitFin, _, hcntFin, hinlFin⟩ := hfin
        dsimp only at hrsz hbitFin hcntFin hinlFin ⊢
        refine ⟨hrsz, fun r hr => ?_⟩
        have hemp := upWalk_stack_empty dag comps[b + r]!
        obtain ⟨hinv, hfull⟩ := LocalSearch.upWalk_spec dag comps[b + r]!
        have hempL : (upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0)).2.2.toList = [] := by
          simpa [Array.isEmpty_iff, Array.size_eq_zero_iff] using hemp
        have hcntR := hcntFin r hr
        have hinlR := hinlFin r hr
        cases huw : upWalk (parentsOf dag) comps[b + r]! (Array.replicate dag.size 0) with
        | mk marks restw =>
          cases restw with
          | mk found stack =>
            rw [huw] at hemp hempL hinv hfull hcntR hinlR
            dsimp only at hemp hempL hinv hfull hcntR hinlR ⊢
            have hperm : found.toList.Perm ((List.range dag.size).filter (fun u => marks[u]! != 0)) := by
              apply nodup_filter_perm_u hinv.nodup dag.size
              intro x
              rw [hinv.marks x]
              by_cases hmem : x ∈ found.toList
              · have hlt := (hinv.up x hmem).lt
                simp [hmem, hlt]
              · simp [hmem]
            refine ⟨hemp, fun u => ?_, ?_, ?_⟩
            · by_cases hu : u < dag.size
              · rw [uint32_shr_and_one_u _ r (by omega)]
                apply Bool.eq_iff_iff.mpr
                rw [hbitFin u hu r hr, hinv.marks u, ← hfull hempL u]
                by_cases hmem : u ∈ found.toList <;> simp [hmem]
              · have hrz : reach[u]! = 0 := by rw [getElem!_neg _ u (by omega)]; rfl
                have hmz : marks[u]! = 0 := by rw [getElem!_neg _ u (by rw [hinv.size]; omega)]; rfl
                simp [hrz, hmz]
            · rw [hcntR, foldRange_weight_eq_filter_sum (fun u => marks[u]! != 0) (fun _ => 1) dag.size,
                ← perm_sum_eq_u (hperm.map (fun _ => 1))]
              have hones : ∀ (l : List Nat), (l.map (fun _ => 1)).sum = l.length := by
                intro l; induction l with | nil => rfl | cons _ l ih => simp [ih]; omega
              rw [hones, Array.length_toList]
            · rw [hinlR,
                foldRange_weight_eq_filter_sum (fun u => marks[u]! != 0) (fun u => if opaq[u]! then inl[u]! else 0) dag.size,
                ← perm_sum_eq_u (hperm.map (fun u => if opaq[u]! then inl[u]! else 0)),
                ← Array.foldl_toList]
              have hstep_eq : (fun (s u : Nat) => if opaq[u]! = true then s + inl[u]! else s) =
                  (fun s u => s + if opaq[u]! = true then inl[u]! else 0) := by
                funext s u; cases opaq[u]! <;> simp
              rw [hstep_eq, foldl_add_weight_sum (fun u => if opaq[u]! then inl[u]! else 0) found.toList 0, Nat.zero_add]

private theorem sum_partition_nodup (w : Nat → Nat) (p : Nat → Bool) :
    ∀ (l : List Nat),
      ((l.filter (fun x => !p x)).map w).sum + ((l.filter p).map w).sum = (l.map w).sum
  | [] => rfl
  | a :: l => by
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hp : p a
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      have := sum_partition_nodup w p l; omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      have := sum_partition_nodup w p l; omega

theorem batchAreaK_eq {dag : Dag}
    (tb : TBase) (opaq : Array Bool) (roots members area posA : Array Nat)
    (reach : Array UInt32) (r : Nat)
    (inlBk : Array Nat) (marks found stack : Array Nat)
    (huw : upWalk (parentsOf dag) members (Array.replicate dag.size 0) = (marks, found, stack))
    (hbit : ∀ (u : Nat), ((((reach[u]! >>> r.toUInt32) &&& 1) != 0) = (marks[u]! != 0)))
    (hinl : batchUpBucketSum inlBk r = found.foldl (fun s u => if opaq[u]! then s + tb.inl[u]! else s) 0)
    (harea_nd : area.toList.Nodup)
    (hpos_iff : ∀ t, (posA[t]! != 0) = true ↔ t ∈ area.toList)
    (hsub : area.all (fun y => ((reach[y]! >>> r.toUInt32) &&& 1) != 0) = true) :
    batchAreaK reach r tb opaq roots area posA inlBk =
      areaK tb opaq roots found marks posA := by
  unfold batchAreaK areaK
  dsimp only
  have hbase_eq : batchUpBucketSum inlBk r -
        area.foldl (fun s y => if opaq[y]! then s + tb.inl[y]! else s) 0 =
      found.foldl (fun k t => if posA[t]! != 0 then k else if opaq[t]! then k + tb.inl[t]! else k) 0 := by
    let w (u : Nat) : Nat := if opaq[u]! then tb.inl[u]! else 0
    have h1 : found.foldl (fun s u => if opaq[u]! then s + tb.inl[u]! else s) 0 = (found.toList.map w).sum := by
      rw [← Array.foldl_toList]
      have hfn : (fun s u => if opaq[u]! = true then s + tb.inl[u]! else s) = (fun s u => s + w u) := by
        funext s u; dsimp only [w]; cases opaq[u]! <;> simp
      rw [hfn, foldl_add_weight_sum w found.toList 0, Nat.zero_add]
    have h2 : area.foldl (fun s y => if opaq[y]! then s + tb.inl[y]! else s) 0 = (area.toList.map w).sum := by
      rw [← Array.foldl_toList]
      have hfn : (fun s y => if opaq[y]! = true then s + tb.inl[y]! else s) = (fun s y => s + w y) := by
        funext s y; dsimp only [w]; cases opaq[y]! <;> simp
      rw [hfn, foldl_add_weight_sum w area.toList 0, Nat.zero_add]
    have h3 : found.foldl (fun k t => if posA[t]! != 0 then k else if opaq[t]! then k + tb.inl[t]! else k) 0 =
        ((found.toList.filter (fun t => !(posA[t]! != 0))).map w).sum := by
      rw [← Array.foldl_toList]
      suffices hs : ∀ (l : List Nat) (acc : Nat),
          l.foldl (fun k t => if posA[t]! != 0 then k else if opaq[t]! then k + tb.inl[t]! else k) acc =
          acc + ((l.filter (fun t => !(posA[t]! != 0))).map w).sum by
        simpa using hs found.toList 0
      intro l
      induction l with
      | nil => intro acc; simp
      | cons a l ihl =>
        intro acc
        simp only [List.foldl_cons, List.filter_cons]
        cases hp : (posA[a]! != 0)
        · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons, ihl]
          dsimp only [w]; cases opaq[a]! <;> simp <;> omega
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ihl]
    obtain ⟨hinv, _⟩ := LocalSearch.upWalk_spec dag members
    rw [huw] at hinv
    have hperm_area : area.toList.Perm (found.toList.filter (fun t => posA[t]! != 0)) := by
      apply (List.perm_ext_iff_of_nodup harea_nd (hinv.nodup.filter _)).mpr
      intro x
      rw [List.mem_filter, hpos_iff]
      constructor
      · intro hx
        refine ⟨?_, hx⟩
        have hall := Array.all_eq_true'.mp hsub x (Array.mem_toList_iff.mp hx)
        rw [hbit x, hinv.marks x] at hall
        by_cases hm : x ∈ found.toList
        · exact hm
        · simp [hm] at hall
      · exact fun h => h.2
    rw [hinl, h1, h2, h3, perm_sum_eq_u (hperm_area.map w)]
    have hpart := sum_partition_nodup w (fun t => posA[t]! != 0) found.toList
    omega
  have hfn : (fun (k root : Nat) =>
        if ((((reach[root]! >>> r.toUInt32) &&& 1) != 0) && posA[root]! == 0) = true then k + tb.cost[root]! else k) =
      (fun k root =>
        if ((marks[root]! != 0) && posA[root]! == 0) = true then k + tb.cost[root]! else k) := by
    funext k root
    rw [hbit root]
  rw [hbase_eq, hfn]

end Ix.Sharing.Exact

end
