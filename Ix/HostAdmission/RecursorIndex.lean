import IxCK.Kernel.Admission.MemberCoverage
import Ix.CompileCert.Canon.QSort

/-! # Physical recursors in the published motive order

The first pass adds a primary reference to the index and to its family's
pending array together. The second pass publishes those arrays after sorting.
-/

namespace Ix.HostAdmission

open Ix.Kernel Ix.Kernel.Reader

private abbrev Rows := Array (Nat × ConstRef Address)
private abbrev Pending := Std.HashMap Address Rows

private def Collected (store : Store) (s : RecIndex × Pending) : Prop :=
  ∀ ref entry, s.1.recs[ref]? = some entry →
    (entry.motive, ref) ∈ s.2.getD entry.block #[] ∧
    ∃ c ms, store entry.block = some c ∧ c.info = .muts ms ∧
      ms.any (fun | .indc _ => true | _ => false) = true

private theorem collect {store : Store} {ix : RecIndex} {fs : Pending}
    (prev : Collected store (ix, fs)) (ref : ConstRef Address) (e : RecEntry)
    (block : ∃ c ms, store e.block = some c ∧ c.info = .muts ms ∧
      ms.any (fun | .indc _ => true | _ => false) = true)
    (blocks : Std.HashMap Address Reader.BlockShape) :
    Collected store ({ ix with recs := ix.recs.insert ref e, blocks },
      fs.insert e.block ((fs.getD e.block #[]).push (e.motive, ref))) := by
  intro a entry ha
  rw [Std.HashMap.getElem?_insert] at ha
  split at ha
  · rename_i he
    obtain rfl := eq_of_beq he
    cases Option.some.inj ha
    exact ⟨by simp, block⟩
  · obtain ⟨mem, old⟩ := prev a entry ha
    refine ⟨?_, old⟩
    rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert]
    split
    · rename_i he
      rw [eq_of_beq he]
      exact Array.mem_push_of_mem _ mem
    · rwa [← Std.HashMap.getD_eq_getD_getElem?]

private theorem publish {store : Store} {s : RecIndex × Pending} (h : Collected store s)
    {ref : ConstRef Address} {entry : RecEntry} :
    let idx := forIn (m := Id) s.2.toList s.1 (fun (b, rs) idx =>
      let sorted := rs.qsort (fun x y => x.1 < y.1)
      let shape := idx.blocks.getD b default
      .yield { idx with blocks := idx.blocks.insert b { shape with recs := sorted.map (·.2) } })
    idx.recs[ref]? = some entry →
    ∃ c ms shape, store entry.block = some c ∧ c.info = .muts ms ∧
      ms.any (fun | .indc _ => true | _ => false) = true ∧
      idx.blocks[entry.block]? = some shape ∧ ref ∈ shape.recs := by
  let Good := fun (idx : RecIndex) => ∃ shape, idx.blocks[entry.block]? = some shape ∧ ref ∈ shape.recs
  intro idx hi
  have same : idx.recs = s.1.recs := by
    unfold idx
    apply loop_good (fun x : RecIndex => x.recs = s.1.recs) rfl
    rintro ⟨b, rs⟩ _ z hz
    exact hz
  rw [same] at hi
  obtain ⟨mem, c, ms, hc, hm, inds⟩ := h _ _ hi
  rw [Std.HashMap.getD_eq_getD_getElem?] at mem
  cases hf : s.2[entry.block]? with
  | none => simp [hf] at mem
  | some rs =>
    rw [hf, Option.getD_some] at mem
    have present := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hf
    suffices Good idx by
      obtain ⟨sh, hs, hr⟩ := this
      exact ⟨c, ms, sh, hc, hm, inds, hs, hr⟩
    unfold idx
    generalize hx : s.2.toList = xs
    rw [hx] at present
    have sub : xs ⊆ s.2.toList := by simp [hx]
    suffices ∀ start, Good start ∨ (entry.block, rs) ∈ xs →
        Good (forIn (m := Id) xs start (fun (b, rows) z =>
          let sorted := rows.qsort (fun x y => x.1 < y.1)
          let shape := z.blocks.getD b default
          .yield { z with blocks := z.blocks.insert b { shape with recs := sorted.map (·.2) } })) from
      this _ (.inr present)
    clear present hx
    induction xs with
    | nil => simp [pure]
    | cons x xs ih =>
      obtain ⟨b, rows⟩ := x
      intro start before
      rw [List.forIn_cons]
      apply ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      by_cases he : b = entry.block
      · subst b
        have eq := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (sub List.mem_cons_self)
        cases Option.some.inj (eq.symm.trans hf)
        exact .inl ⟨_, Std.HashMap.getElem?_insert_self,
          Array.mem_map.mpr ⟨_, Ix.CompileCert.Canon.mem_qsort.mpr mem, rfl⟩⟩
      · rcases before with ⟨sh, hs, hr⟩ | hxs
        · exact .inl ⟨sh, by simp [Std.HashMap.getElem?_insert, he, hs], hr⟩
        · exact .inr ((List.mem_cons.mp hxs).resolve_left (fun eq => he (congrArg Prod.fst eq.symm)))

/-- Every primary reference is published at a position of a real inductive
family, including when sorting shifts it away from its physical position. -/
theorem indexedFamily {store : Store} {records : Array (Address × Ixon.Constant)}
    {ref : ConstRef Address} {entry : RecEntry}
    (indexed : (buildIndex store records).recs[ref]? = some entry) :
    ∃ c ms shape, store entry.block = some c ∧ c.info = .muts ms ∧
      ms.any (fun | .indc _ => true | _ => false) = true ∧
      (buildIndex store records).blocks[entry.block]? = some shape ∧ ref ∈ shape.recs := by
  have start : Collected store ({}, {}) := by simp [Collected]
  unfold buildIndex at indexed ⊢
  dsimp only [Id.run, bind, pure] at indexed ⊢
  rw [← Array.forIn_toList] at indexed ⊢
  refine publish (loop_good (P := Collected store) (xs := records.toList) start ?_) indexed
  rintro ⟨owner, c⟩ _ ⟨idx, found⟩ prev
  dsimp only
  split
  · exact prev
  change Collected store (forIn (m := Id) (recursorMembers c) (idx, found) _)
  rw [← Array.forIn_toList]
  apply loop_good (Collected store) prev
  rintro ⟨j, r⟩ _ ⟨ix, fs⟩ good
  dsimp only
  split
  · exact good
  split
  case h_2 => exact good
  split
  case h_2 => exact good
  split
  case h_2 => exact good
  split
  case h_2 => exact good
  split
  case h_2 => exact good
  split
  case isFalse => exact good
  split
  · split <;> exact good
  rename_i _ m carriers major _ _ b i₀ _ _ block hstore _ ms hinfo _ k first hfirst _ _
  have inds : ms.any (fun | .indc _ => true | _ => false) = true := by
    have hm : k ∈ (physicalIndcs ms).toList.map Prod.fst :=
      List.mem_map.mpr ⟨(k, first), Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfirst), rfl⟩
    obtain ⟨ind, hi⟩ := physicalIndcs_mem.mp hm
    rw [← Array.any_toList, List.any_eq_true]
    exact ⟨_, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi), rfl⟩
  split <;> exact collect good (.member owner j)
    ⟨b, m, major, r.lvls.toNat == first.lvls.toNat + 1⟩ ⟨block, ms, hstore, hinfo, inds⟩ _

end Ix.HostAdmission
