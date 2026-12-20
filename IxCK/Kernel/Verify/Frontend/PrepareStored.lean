module

public import IxCK.Kernel.Frontend.PrepareStored
public import IxCK.Kernel.Verify.Frontend.Prepare

/-! # Stored records follow declarations through prelude selection and the ground hoist -/

public section

namespace Ix.Kernel.Frontend

private theorem indexStored_lookup (entries : List (Key md × BlockRecords md))
    (acc result : StoredIndex md) (h : indexStored acc entries = .ok result)
    (k : Key md) (b : BlockRecords md) :
    result[k]? = some b ↔ acc[k]? = some b ∨ (k, b) ∈ entries := by
  induction entries generalizing acc with
  | nil =>
    simp only [indexStored, Except.ok.injEq] at h
    subst result
    simp
  | cons entry rest ih =>
    obtain ⟨key, records⟩ := entry
    rw [indexStored] at h
    split at h
    · cases h
    · rename_i absent
      rw [ih _ h, Std.HashMap.getElem?_insert, List.mem_cons]
      by_cases eq : key = k
      · subst k
        have hnone := Std.HashMap.getElem?_eq_none_of_contains_eq_false
          (m := acc) (a := key) (by simpa using absent)
        simp [hnone, eq_comm]
      · simp [eq, Ne.symm eq]

/-- An accepted index associates exactly the supplied keys and values. -/
theorem indexStored_spec {entries : List (Key md × BlockRecords md)} {idx : StoredIndex md}
    (h : indexStored {} entries = .ok idx) (k : Key md) (b : BlockRecords md) :
    idx[k]? = some b ↔ (k, b) ∈ entries := by
  simpa using indexStored_lookup entries {} idx h k b

private theorem frontStored_map (pinned input : StoredIndex md) (ps : List (Declaration md))
    (acc : Array (WithStored md)) (ds : Array (Declaration md)) :
    let front := frontStored pinned input acc ps ds
    (front.1.map Prod.fst, front.2) = frontOf (acc.map Prod.fst) ps ds := by
  induction ps generalizing acc ds with
  | nil => rfl
  | cons p ps ih =>
    simp only [frontStored, frontOf]
    rw [ih, Array.map_push]
    cases (pick (preludeKey p) ds).1 <;> rfl

theorem prepareIndexed_map (pre : PreludeIx md) (pinned : StoredIndex md)
    (ds : Array (Declaration md)) (input : StoredIndex md) :
    (prepareIndexed pre pinned ds input).map Prod.fst = preparePrelude pre ds := by
  have h := frontStored_map pinned input pre.decls.toList #[] ds
  simp only [Array.map_empty, Prod.ext_iff] at h
  simp only [prepareIndexed, Array.map_append, h.1, h.2, Array.map_map, preparePrelude_front]
  simp [Function.comp_def, attachStored]

/-- Erasing the records after preparation gives the original array in the same order. -/
theorem preparePreludeWithStored_map {pre : PreludeIx md} {pinned input : List (Key md × BlockRecords md)}
    {ds : Array (Declaration md)} {out : Array (WithStored md)}
    (h : preparePreludeWithStored pre pinned ds input = .ok out) :
    out.map Prod.fst = preparePrelude pre ds := by
  unfold preparePreludeWithStored at h
  cases hp : indexStored {} pinned <;> simp only [hp, bind, Except.bind] at h
  · cases h
  cases hi : indexStored {} input <;> simp only [hi, pure, Except.pure, Except.ok.injEq] at h
  · cases h
  subst out
  exact prepareIndexed_map ..

private theorem frontStored_perm (pinned input : StoredIndex md) (ps : List (Declaration md))
    (acc : Array (WithStored md)) (ds : Array (Declaration md)) :
    let front := frontStored pinned input acc ps ds
    ∃ extra : List (Declaration md), (∀ d ∈ extra, d ∈ ps) ∧
      (front.1.toList ++ front.2.toList.map (attachStored input)).Perm
        (acc.toList ++ (ds.toList.map (attachStored input) ++ extra.map (attachStored pinned))) := by
  induction ps generalizing acc ds with
  | nil => exact ⟨[], by simp, by simp [frontStored]⟩
  | cons p ps ih =>
    have hp := pickSpec_perm (preludeKey p) ds.toList
    rw [← pick_toList] at hp
    simp only [frontStored]
    cases he : pick (preludeKey p) ds with
    | mk m rest =>
      rw [he] at hp
      cases m with
      | some d =>
        obtain ⟨extra, hextra, perm⟩ := ih (acc.push (attachStored input d)) rest
        refine ⟨extra, fun x hx => List.mem_cons_of_mem _ (hextra x hx), perm.trans ?_⟩
        simp only [Option.toList_some, List.singleton_append] at hp
        simp only [Array.toList_push, List.append_assoc, List.singleton_append]
        exact List.Perm.append_left _ ((hp.map (attachStored input)).append_right _)
      | none =>
        obtain ⟨extra, hextra, perm⟩ := ih (acc.push (attachStored pinned p)) rest
        refine ⟨p :: extra, ?_, perm.trans ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hextra x hm)
        simp only [Option.toList_none, List.nil_append] at hp
        simp only [Array.toList_push, List.append_assoc, List.singleton_append, List.map_cons]
        apply List.Perm.append_left
        exact (((hp.map (attachStored input)).append_right _).cons _).trans List.perm_middle.symm

/-- Preparation preserves every input declaration paired with its own record lookup,
including a missing lookup. Only the additional prelude declarations use the pinned index. -/
theorem preparePreludeWithStored_perm {pre : PreludeIx md} {pinned input : List (Key md × BlockRecords md)}
    {ds : Array (Declaration md)} {out : Array (WithStored md)}
    (h : preparePreludeWithStored pre pinned ds input = .ok out) :
    ∃ (p i : StoredIndex md) (extra : List (Declaration md)), indexStored {} pinned = .ok p ∧ indexStored {} input = .ok i ∧
      (∀ d ∈ extra, d ∈ pre.decls.toList) ∧
      out.toList.Perm (ds.toList.map (attachStored i) ++ extra.map (attachStored p)) := by
  unfold preparePreludeWithStored at h
  cases hp : indexStored {} pinned <;> simp only [hp, bind, Except.bind] at h
  · cases h
  rename_i p
  cases hi : indexStored {} input <;> simp only [hi, pure, Except.pure, Except.ok.injEq] at h
  · cases h
  rename_i i
  subst out
  obtain ⟨extra, he, perm⟩ := frontStored_perm p i pre.decls.toList #[] ds
  refine ⟨p, i, extra, rfl, rfl, he, ?_⟩
  simp only [prepareIndexed, Array.toList_append, Array.toList_map]
  exact (List.Perm.append_left _ ((hoistNatOpGround_perm _).map _)).trans perm

end Ix.Kernel.Frontend
