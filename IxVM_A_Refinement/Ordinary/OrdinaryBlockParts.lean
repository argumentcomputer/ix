import IxVM_A_Refinement.Ordinary.Grouping
import IxVM_A_Refinement.Ordinary.ElimDeclared

/-! # Recognizing an ordinary-record family block in `blockParts?` -/

namespace IxVM_A.Ordinary.Declared

open Ix.Kernel

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

theorem endsAt_piBinders {n : Nat} {e : Expr .anon} {u : Level} (h : EndsAt n e u) :
    ∃ bs, e.piBinders = (bs, .sort u) ∧ bs.length = n := by
  induction h with
  | sort => exact ⟨[], rfl, rfl⟩
  | @pi _ dom _ bi _ _ ih =>
    obtain ⟨bs, eq, len⟩ := ih
    exact ⟨(dom, bi) :: bs, by simp [Expr.piBinders, eq], by simp [len]⟩

theorem endsAt_stripPis {n : Nat} {e : Expr .anon} {u : Level} (h : EndsAt n e u) :
    ∃ bs, e.stripPis n = some (bs, .sort u) := by
  induction h with
  | sort => exact ⟨[], rfl⟩
  | @pi _ dom _ bi _ _ ih =>
    obtain ⟨bs, eq⟩ := ih
    exact ⟨(dom, bi) :: bs, by simp [Expr.stripPis, eq]⟩

theorem memberCounts_of_ends (nP k nC : Nat) (names : List (Key .anon))
    (rs : List (ConstantVal .anon × Nat × Nat × List (RecRule .anon))) :
    ∀ (idx : Nat) (data : List Member),
      (∀ m ∈ data, ∃ u, EndsAt (nP + m.raw.indices) m.type u) →
      blockMemberCounts? nP k nC names rs idx (data.map Member.cv) =
        some (data.map fun m => m.raw.indices)
  | _, [], _ => rfl
  | idx, m :: ms, ends => by
    obtain ⟨u, endM⟩ := ends m List.mem_cons_self
    obtain ⟨bs, hb, len⟩ := endsAt_piBinders endM
    have tail := memberCounts_of_ends nP k nC names rs (idx + 1) ms
      (fun x hx => ends x (List.mem_cons_of_mem _ hx))
    have hle : nP ≤ bs.length := by omega
    have hsub : bs.length - nP = m.raw.indices := by omega
    simp only [List.map_cons, blockMemberCounts?, blockCounts?, Member.cv, hb, hle, ↓reduceIte,
      hsub, tail, Option.map_some]

private theorem filter_ctors_member {names : List (Key .anon)} {nl nP : Nat}
    (distinct : names.Nodup) :
    ∀ (off target : Nat) (data : List Member),
      (∀ (j : Nat) (m : Member), data[j]? = some m →
        names[off + j]? = some m.key ∧
        ∀ c ∈ m.ctors, Returns (nP + c.raw.fields) c.raw.type m.key nl) →
      (((ctors data).map fun c => (c.1, c.2.2)).filter
        fun c => ctorMember? names (List.range nl) nP c == some target) =
      if h : target ≥ off ∧ target - off < data.length then
        (data[target - off]'(h.2)).ctors.map fun c => (c.cv, c.raw.fields)
      else []
  | _, _, [], _ => by simp [ctors]
  | off, target, m :: ms, h => by
    have h0 := h 0 m rfl
    have htail : ∀ (j : Nat) (m' : Member), ms[j]? = some m' →
        names[(off + 1) + j]? = some m'.key ∧
        ∀ c ∈ m'.ctors, Returns (nP + c.raw.fields) c.raw.type m'.key nl := by
      intro j m' atJ
      have := h (j + 1) m' atJ
      rwa [show off + (j + 1) = (off + 1) + j by omega] at this
    have ih := filter_ctors_member distinct (off + 1) target ms htail
    have hsplit : ((ctors (m :: ms)).map fun c => (c.1, c.2.2)) =
        (m.ctors.map fun c => (c.cv, c.raw.fields)) ++
        ((ctors ms).map fun c => (c.1, c.2.2)) := by
      simp [ctors, FieldRow.split, List.map_append, List.map_map, Function.comp_def]
    rw [hsplit, List.filter_append, ih]
    have hhead : ∀ c ∈ m.ctors.map fun c => (c.cv, c.raw.fields),
        ctorMember? names (List.range nl) nP c = some off := by
      intro c hc
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
      exact (h0.2 r hr).member distinct (by simpa using h0.1) rfl
    by_cases hEq : target = off
    · subst target
      have hfilt : (m.ctors.map fun c => (c.cv, c.raw.fields)).filter
          (fun c => ctorMember? names (List.range nl) nP c == some off) =
          m.ctors.map fun c => (c.cv, c.raw.fields) :=
        List.filter_eq_self.mpr fun c hc => by simp [hhead c hc]
      rw [hfilt]
      simp
    · have hfilt : (m.ctors.map fun c => (c.cv, c.raw.fields)).filter
          (fun c => ctorMember? names (List.range nl) nP c == some target) = [] :=
        List.filter_eq_nil_iff.mpr fun c hc => by
          rw [hhead c hc]
          simp [Ne.symm hEq]
      rw [hfilt, List.nil_append]
      by_cases hgt : target ≥ off + 1 ∧ target - (off + 1) < ms.length
      · have hgt' : target ≥ off ∧ target - off < (m :: ms).length := by simp; omega
        rw [dite_eq_left hgt, dite_eq_left hgt']
        have hidx : target - off = (target - (off + 1)) + 1 := by omega
        simp [hidx]
      · have hgt' : ¬ (target ≥ off ∧ target - off < (m :: ms).length) := by simp; omega
        rw [dite_eq_right hgt, dite_eq_right hgt']

theorem blockGroups_of_returns {nl nP : Nat} {data : List Member}
    (distinct : (data.map Member.key).Nodup)
    (ret : ∀ m ∈ data, ∀ c ∈ m.ctors, Returns (nP + c.raw.fields) c.raw.type m.key nl) :
    blockGroups (data.map Member.key) (List.range nl) nP data.length
      ((ctors data).map fun c => (c.1, c.2.2)) =
    data.map fun m => m.ctors.map fun c => (c.cv, c.raw.fields) := by
  unfold blockGroups
  by_cases h1 : (data.length == 1) = true
  · simp only [h1, ↓reduceIte]
    match data, h1 with
    | [m], _ => simp [ctors, FieldRow.split, List.map_map, Function.comp_def]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range]
    intro idx hlt1 hlt2
    simp only [List.length_map, List.length_range] at hlt1
    simp only [List.getElem_map, List.getElem_range]
    have hcond : ∀ (j : Nat) (m : Member), data[j]? = some m →
        (data.map Member.key)[0 + j]? = some m.key ∧
        ∀ c ∈ m.ctors, Returns (nP + c.raw.fields) c.raw.type m.key nl := by
      intro j m atJ
      refine ⟨by simp [List.getElem?_map, atJ], ret m (List.mem_of_getElem? atJ)⟩
    have hf := filter_ctors_member distinct 0 idx data hcond
    have hin : idx ≥ 0 ∧ idx - 0 < data.length := ⟨Nat.zero_le _, by simpa using hlt1⟩
    rw [dite_eq_left hin] at hf
    simpa using hf

private theorem zip_members_eq :
    ∀ (data : List Member),
      (((data.map Member.cv).zip (data.map fun m => m.raw.indices)).zip
        (data.map fun m => m.ctors.map fun c => (c.cv, c.raw.fields))).map
        (fun a => (⟨a.1.1, a.1.2, a.2⟩ : MemberShape .anon)) =
      data.map Member.shape
  | [] => rfl
  | m :: ms => by simp [Member.shape, zip_members_eq ms]

theorem blockParts_of_ordinary {data : List Member} {es : List Eliminator}
    {m0 : Member} {e0 : Eliminator} {nP nl delta : Nat}
    (hdata : data[0]? = some m0) (hes : es[0]? = some e0)
    (hnl : m0.raw.lvls = nl) (hdelta : delta ≤ 1)
    (he0 : e0.params = Ix.Kernel.Reader.recLps (delta == 1) (List.range nl))
    (hends : ∀ m ∈ data, ∃ u, EndsAt (nP + m.raw.indices) m.type u)
    (hmlvl : ∀ m ∈ data, m.raw.lvls = nl)
    (hclvl : ∀ m ∈ data, ∀ c ∈ m.ctors, c.raw.params = nP ∧ c.raw.lvls = nl)
    (hresM : ∀ m ∈ data, reservedBasisNames.contains m.key = false)
    (hresC : ∀ m ∈ data, ∀ c ∈ m.ctors, reservedBasisNames.contains c.key = false)
    (hresR : ∀ e ∈ es, reservedBasisNames.contains e.key = false)
    (hnd : (data.map Member.key).Nodup)
    (hret : ∀ m ∈ data, ∀ c ∈ m.ctors, Returns (nP + c.raw.fields) c.raw.type m.key nl) :
    ∃ p₀ : BlockParts .anon,
      blockParts? nP (block data es) = some p₀ ∧
      p₀.members = data.map Member.shape ∧
      p₀.nP = nP ∧
      p₀.lps = List.range nl ∧
      p₀.large = (delta == 1) := by
  cases data with
  | nil => simp at hdata
  | cons m0' ms =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hdata
    subst m0'
    cases es with
    | nil => simp at hes
    | cons e0' es' =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hes
      subst e0'
      have hcnt := memberCounts_of_ends nP (m0 :: ms).length (ctors (m0 :: ms)).length
        ((m0 :: ms).map Member.key) ((e0 :: es').map Eliminator.split) 0 (m0 :: ms) hends
      have hnames : ((m0 :: ms).map Member.cv).map (·.name) = (m0 :: ms).map Member.key := by
        simp [List.map_map, Function.comp_def, Member.cv]
      have hcond1 : (((m0 :: ms).map Member.cv).all
          fun c => reservedBasisNames.contains c.name == false) = true := by
        rw [List.all_eq_true]
        intro c hc
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc
        change (reservedBasisNames.contains m.key == false) = true
        rw [hresM m hm]; rfl
      have hcond2 : (((e0 :: es').map Eliminator.split).all
          fun r => reservedBasisNames.contains r.1.name == false) = true := by
        rw [List.all_eq_true]
        intro r hr
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
        change (reservedBasisNames.contains e.key == false) = true
        rw [hresR e he]; rfl
      have hcond3 : (((m0 :: ms).map Member.cv).all
          fun c => c.levelParams == List.range nl) = true := by
        rw [List.all_eq_true]
        intro c hc
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc
        simp [Member.cv, hmlvl m hm]
      have hcond4 : ((ctors (m0 :: ms)).all fun c =>
          c.2.1 == nP && c.1.levelParams == List.range nl &&
          reservedBasisNames.contains c.1.name == false) = true := by
        rw [List.all_eq_true]
        intro c hc
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
        obtain ⟨m, hm, hrm⟩ := List.mem_flatMap.mp hr
        obtain ⟨hp, hl⟩ := hclvl m hm r hrm
        change (r.raw.params == nP && List.range r.raw.lvls == List.range nl &&
          (reservedBasisNames.contains r.key == false)) = true
        rw [hp, hl, hresC m hm r hrm]
        simp
      have hgrp := blockGroups_of_returns hnd hret
      have hzip := zip_members_eq (m0 :: ms)
      have hlps0 : m0.cv.levelParams = List.range nl := by simp [Member.cv, hnl]
      have hrc : delta = 0 ∨ delta = 1 := by omega
      have hnames' : m0.cv.name :: (ms.map Member.cv).map (·.name) = (m0 :: ms).map Member.key := by
        simpa [List.map_cons] using hnames
      unfold blockParts? blockShape?
      rw [split (m0 :: ms) (e0 :: es')]
      simp only [List.map_cons]
      rw [← List.map_cons (f := Member.cv), ← List.map_cons (f := Eliminator.split),
        List.length_map, hlps0, hnames', hcnt, hcond1, hcond2, hcond3, hcond4]
      simp only [Bool.and_self, ↓reduceIte]
      rw [hgrp, hzip]
      simp only [List.map_cons]
      rcases hrc with rfl | rfl
      · have h01 : ((0 : Nat) == 1) = false := rfl
        simp only [Eliminator.split, he0, Ix.Kernel.Reader.recLps, h01, Bool.false_eq_true, ↓reduceIte]
        cases h : List.range nl with
        | nil =>
          exact ⟨_, rfl, rfl, rfl, by simp [BlockShape.lps, Member.shape, Member.cv, hnl, h], rfl⟩
        | cons a as =>
          have hne : (as == a :: as) = false := by
            rw [beq_eq_false_iff_ne]
            intro eq
            have := congrArg List.length eq
            simp at this
          simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, rfl, rfl, by simp [BlockShape.lps, Member.shape, Member.cv, hnl, h], rfl⟩
      · have h11 : ((1 : Nat) == 1) = true := rfl
        simp only [Eliminator.split, he0, Ix.Kernel.Reader.recLps, h11, ↓reduceIte, List.length_range]
        have hfresh : (List.range nl).contains nl = false := by simp
        simp only [BEq.rfl, hfresh, Bool.not_false, Bool.and_self, ↓reduceIte]
        exact ⟨_, rfl, rfl, rfl, by simp [BlockShape.lps, Member.shape, Member.cv, hnl], rfl⟩

#guard_kernel_axioms IxVM_A.Ordinary.Declared.blockParts_of_ordinary
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary.Declared
