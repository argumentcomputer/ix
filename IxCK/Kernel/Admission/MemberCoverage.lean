import IxCK.Kernel.Admission
import IxCK.Kernel.Admission.Except
import IxCK.Kernel.Ixon.ReaderSpec

/-! # Coverage of the decoded inductive members

The recursor index validates a motive order before publishing a shape. The
second pass sorts the recursors but keeps this order. The stream's own records
take precedence over the prelude and evidence when validating that shape.
-/

namespace Ix.Kernel.Reader

open Ix.Kernel.Admission (bind_ok)

private theorem erase_shape (xs : List Nat) :
    xs.eraseDups.length ≤ xs.length ∧
    (xs.eraseDups.length = xs.length → xs.Nodup) := by
  match xs with
  | [] => simp
  | a :: xs =>
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    obtain ⟨hl, hi⟩ := erase_shape (xs.filter (fun b => !(b == a)))
    have hle := List.length_filter_le (fun b => !(b == a)) xs
    refine ⟨by omega, fun he => ?_⟩
    have eq : (xs.filter (fun b => !(b == a))).length = xs.length := by omega
    have hf := List.length_filter_eq_length_iff.mp eq
    have hx := List.filter_eq_self.mpr hf
    rw [hx] at hi
    rw [hx] at he
    exact List.nodup_cons.mpr ⟨fun h => by simpa using hf a h, hi (Nat.succ.inj he)⟩
termination_by xs.length
decreasing_by
  have := List.length_filter_le (fun b => !(b == a)) xs
  simp only [List.length_cons]
  omega

private theorem perm_of_cover {xs ys : List Nat} (nd : xs.Nodup)
    (sub : xs ⊆ ys) (hl : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have h : ys = [] := List.length_eq_zero_iff.mp hl.symm
    simp [h]
  | cons a xs ih =>
    have hm : a ∈ ys := sub List.mem_cons_self
    obtain ⟨hn, nd⟩ := List.nodup_cons.mp nd
    have hsub : xs ⊆ ys.erase a := by
      intro x hx
      have ne : x ≠ a := by rintro rfl; exact hn hx
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hx))
    have hl' : xs.length = (ys.erase a).length := by
      rw [List.length_erase_of_mem hm, ← hl]
      rfl
    exact ((ih nd hsub hl').cons a).trans (List.perm_cons_erase hm).symm

/-- The physical indices of all inductives, including ones interleaved with
recursor members of the same mutual record. -/
def physicalIndcs (ms : Array Ixon.MutConst) : Array (Nat × Ixon.Inductive) :=
  ms.zipIdx.filterMap fun | (.indc ind, i) => some (i, ind) | _ => none

private theorem order_perm {ms : Array Ixon.MutConst} {order : Array Nat} {i₀ : Nat}
    (h : (order.size == (physicalIndcs ms).size && order[0]? == some i₀ &&
      order.all (fun i => (physicalIndcs ms).any (·.1 == i)) &&
      order.toList.eraseDups.length == (physicalIndcs ms).size) = true) :
    order.toList.Perm ((physicalIndcs ms).toList.map Prod.fst) ∧ order.toList.Nodup := by
  rw [← Array.all_toList] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, ← Array.any_toList,
    List.any_eq_true] at h
  obtain ⟨⟨⟨hs, _⟩, hall⟩, he⟩ := h
  have nd := (erase_shape order.toList).2 (by simpa [hs] using he)
  exact ⟨perm_of_cover nd (fun _ hi => List.mem_map.mpr (hall _ hi)) (by simp [hs]), nd⟩

def stepGood {σ : Type} (P : σ → Prop) : ForInStep σ → Prop
  | .done x | .yield x => P x

theorem loop_good {α σ : Type} (P : σ → Prop) {xs : List α} {s : σ}
    {f : α → σ → Id (ForInStep σ)} (start : P s)
    (step : ∀ x ∈ xs, ∀ z, P z → stepGood P (f x z)) :
    P (forIn (m := Id) xs s f) := by
  induction xs generalizing s with
  | nil => exact start
  | cons x xs ih =>
    have hg := step x List.mem_cons_self s start
    rw [List.forIn_cons]
    cases he : f x s with
    | done v => rw [he] at hg; exact hg
    | yield v =>
      rw [he] at hg
      exact ih (s := v) hg (fun y hy => step y (List.mem_cons_of_mem _ hy))

private abbrev Found := Std.HashMap Address (Array (Nat × ConstRef Address))

private def IndexGood (store : Store) (s : RecIndex × Found) : Prop :=
  (∀ (a : Address) (shape : BlockShape), s.1.blocks[a]? = some shape →
    ∃ c ms, store a = some c ∧ c.info = .muts ms ∧
      shape.order.toList.Perm ((physicalIndcs ms).toList.map Prod.fst) ∧ shape.order.toList.Nodup) ∧
  (∀ (a : Address) rs, s.2[a]? = some rs → ∃ shape, s.1.blocks[a]? = some shape)

private theorem index_done {store : Store} {s : RecIndex × Found} (h : IndexGood store s) :
    IndexGood store ((forIn (m := Id) s.2.toList s.1 (fun (b, rs) idx =>
      let sorted := rs.qsort (fun x y => x.1 < y.1)
      let shape := idx.blocks.getD b default
      .yield { idx with blocks := idx.blocks.insert b { shape with recs := sorted.map (·.2) } })), s.2) := by
  apply loop_good (fun i => IndexGood store (i, s.2)) h
  rintro ⟨b, rs⟩ he idx hidx
  have hr : s.2[b]? = some rs := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp he
  obtain ⟨shape, hs⟩ := hidx.2 b rs hr
  dsimp only [stepGood]
  rw [Std.HashMap.getD_eq_getD_getElem?, hs]
  constructor
  · intro a sh ha
    rw [Std.HashMap.getElem?_insert] at ha
    split at ha
    · rename_i heq
      obtain rfl := eq_of_beq heq
      cases Option.some.inj ha
      exact hidx.1 b shape hs
    · exact hidx.1 _ _ ha
  · intro a rs hr
    obtain ⟨old, hold⟩ := hidx.2 a rs hr
    by_cases same : b == a
    · obtain rfl := eq_of_beq same
      exact ⟨_, Std.HashMap.getElem?_insert_self⟩
    · exact ⟨old, by rw [Std.HashMap.getElem?_insert, if_neg same]; exact hold⟩

private theorem index_add {store : Store} {idx : RecIndex} {found : Found}
    (prev : IndexGood store (idx, found)) (a : Address) (new : Array (Nat × ConstRef Address))
    (next : RecIndex) (same : next.blocks = idx.blocks)
    (ord : Array Nat) (newShape : ∃ c ms, store a = some c ∧ c.info = .muts ms ∧
      ord.toList.Perm ((physicalIndcs ms).toList.map Prod.fst) ∧ ord.toList.Nodup) :
    IndexGood store (if next.blocks.contains a then next
      else { next with blocks := next.blocks.insert a ⟨ord, #[]⟩ }, found.insert a new) := by
  constructor
  · intro b shape hb
    split at hb
    · rw [same] at hb
      exact prev.1 _ _ hb
    · rw [Std.HashMap.getElem?_insert] at hb
      split at hb
      · rename_i he
        obtain rfl := eq_of_beq he
        cases Option.some.inj hb
        exact newShape
      · rw [same] at hb
        exact prev.1 _ _ hb
  · intro b rs hr
    rw [Std.HashMap.getElem?_insert] at hr
    split at hr
    · rename_i he
      obtain rfl := eq_of_beq he
      split
      · rename_i hc
        exact ⟨_, Std.HashMap.getElem?_eq_some_getD_of_contains (fallback := default) hc⟩
      · exact ⟨_, Std.HashMap.getElem?_insert_self⟩
    · rename_i he
      obtain ⟨old, ho⟩ := prev.2 b rs hr
      refine ⟨old, ?_⟩
      split
      · rwa [same]
      · rwa [Std.HashMap.getElem?_insert, if_neg he, same]

/-- Each published shape was validated at the owning block. A later
recursor can extend its family without altering the carrier order. -/
theorem buildIndex_order {store : Store} {records : Array (Address × Ixon.Constant)}
    {owner : Address} {shape : BlockShape}
    (indexed : (buildIndex store records).blocks[owner]? = some shape) :
    ∃ c ms, store owner = some c ∧ c.info = .muts ms ∧
      shape.order.toList.Perm ((physicalIndcs ms).toList.map Prod.fst) ∧ shape.order.toList.Nodup := by
  unfold buildIndex at indexed
  have start : IndexGood store ({}, {}) := by
    constructor <;> simp
  dsimp only [Id.run, bind, pure] at indexed
  rw [← Array.forIn_toList] at indexed
  refine (index_done (loop_good (P := IndexGood store) (xs := records.toList) start ?_)).1
    owner shape indexed
  · rintro ⟨owner, c⟩ _ ⟨idx, found⟩ prev
    dsimp only
    split
    · exact prev
    · change IndexGood store (forIn (m := Id) (recursorMembers c) (idx, found) _)
      rw [← Array.forIn_toList]
      apply loop_good (IndexGood store) prev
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
      · rename_i _ m carriers major _ _ b i₀ _ _ block hstore _ ms hinfo _ _ first _ valid _
        have hp := order_perm (ms := ms) (i₀ := i₀) valid
        have h := index_add good b ((fs.getD b #[]).push (m, .member owner j))
          { ix with recs :=
              ix.recs.insert (.member owner j) ⟨b, m, major, r.lvls.toNat == first.lvls.toNat + 1⟩ }
          rfl _ ⟨block, ms, hstore, hinfo, hp⟩
        split
        · rename_i hi
          rw [if_pos hi] at h
          exact h
        · rename_i hi
          rw [if_neg hi] at h
          exact h

theorem physicalIndcs_mem {ms : Array Ixon.MutConst} {i : Nat} :
    i ∈ (physicalIndcs ms).toList.map Prod.fst ↔ ∃ ind, ms[i]? = some (.indc ind) := by
  rw [physicalIndcs, Array.toList_filterMap, Array.toList_zipIdx, List.mem_map]
  constructor
  · rintro ⟨⟨j, ind⟩, h, rfl⟩
    obtain ⟨⟨m, k⟩, hm, he⟩ := List.mem_filterMap.mp h
    cases m <;> simp at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hm
    rw [List.getElem?_zipIdx, Option.map_eq_some_iff] at hn
    obtain ⟨_, hl, eq⟩ := hn
    simp at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨_, by simpa using hl⟩
  · rintro ⟨ind, h⟩
    refine ⟨(i, ind), List.mem_filterMap.mpr ⟨(.indc ind, i), ?_, rfl⟩, rfl⟩
    exact List.mem_iff_getElem?.mpr ⟨i, by simp [h]⟩

theorem blockShapeOf_order {store : Store} {records : Array (Address × Ixon.Constant)}
    {owner : Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst} {shape : BlockShape}
    (stored : store owner = some c) (info : c.info = .muts ms)
    (hs : blockShapeOf (buildIndex store records) owner ms = some shape) :
    shape.order.toList.Perm ((physicalIndcs ms).toList.map Prod.fst) ∧ shape.order.toList.Nodup := by
  unfold blockShapeOf at hs
  split at hs
  · rename_i sh hh
    obtain rfl := Option.some.inj hs
    obtain ⟨c', ms', hc, hm, he⟩ := buildIndex_order hh
    cases Option.some.inj (hc.symm.trans stored)
    cases hm.symm.trans info
    exact he
  · unfold unindexedShape at hs
    split at hs
    · rename_i ind he
      cases Option.some.inj hs
      have hms : ms = #[.indc ind] := by simpa using congrArg List.toArray he
      simp [hms, physicalIndcs]
    · cases hs

private theorem recordMap_at {cs : List (Address × Ixon.Constant)}
    {a : Address} {c : Ixon.Constant} (nd : (cs.map Prod.fst).Nodup) (hm : (a, c) ∈ cs) :
    (recordMap cs.toArray)[a]? = some c := by
  let step := fun (m : Std.HashMap Address Ixon.Constant) (x : Address × Ixon.Constant) =>
    if m.contains x.1 then m else m.insert x.1 x.2
  have keep : ∀ (ys : List (Address × Ixon.Constant)) (m : Std.HashMap Address Ixon.Constant),
      m[a]? = some c → (ys.foldl step m)[a]? = some c := by
    intro ys
    induction ys with
    | nil => exact fun _ h => h
    | cons y ys ih =>
      intro m h
      rw [List.foldl_cons]
      apply ih
      dsimp only [step]
      split
      · exact h
      · rename_i hn
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i he
          have hmem := Std.HashMap.contains_iff_mem.mpr (Std.HashMap.mem_iff_isSome_getElem?.mpr
            (by simp [h] : m[a]?.isSome))
          exact (hn ((eq_of_beq he).symm ▸ hmem)).elim
        · exact h
  have go : ∀ (ys : List (Address × Ixon.Constant)) (m : Std.HashMap Address Ixon.Constant),
      (ys.map Prod.fst).Nodup → (a, c) ∈ ys → m[a]? = none → (ys.foldl step m)[a]? = some c := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      intro m hn hy ha
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hy with rfl | ht
      · apply keep
        have hna : m.contains a = false := by
          rw [Std.HashMap.contains_eq_isSome_getElem?, ha]
          rfl
        simp only [step, hna, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert_self]
      · obtain ⟨hh, hn⟩ := List.nodup_cons.mp hn
        have hne : ¬ (y.1 == a) = true := by
          intro he
          exact hh (List.mem_map.mpr ⟨(a, c), ht, (eq_of_beq he).symm⟩)
        apply ih _ hn ht
        dsimp only [step]
        split
        · exact ha
        · rwa [Std.HashMap.getElem?_insert, if_neg hne]
  rw [recordMap, List.foldl_toArray]
  exact go cs {} nd hm (by simp)

private theorem stored_nodup {md : Mode} {cx : Ctx md} {st : State md}
    {records : Array (Address × Ixon.Constant)} {out}
    (read : readRecordsBareWithStored cx st records = .ok out) :
    (records.toList.map Prod.fst).Nodup := by
  unfold readRecordsBareWithStored readStoredBy at read
  dsimp only at read
  rw [← Array.forIn_toList, Array.toList_zipIdx] at read
  obtain ⟨res, hfor, _⟩ := bind_ok read
  have key := forIn_nodup ?_ _ _ res hfor
  · have hm : records.toList.zipIdx.map (·.1.1) = records.toList.map Prod.fst := by
      rw [show (fun y : (Address × Ixon.Constant) × Nat => y.1.1) = Prod.fst ∘ Prod.fst from rfl,
        ← List.map_map]
      simp
    rw [← hm]
    exact key.1
  · intro x s res h
    split at h
    · cases h
    · rename_i hc
      split at h
      · exact ⟨by simpa using hc, _, (Except.ok.inj h).symm⟩
      · cases h

end Ix.Kernel.Reader

namespace Ix.Kernel.Admission

open Ix.Kernel.Reader

variable {hash : ByteArray → Address} {t : RoleTable} {pre : Prelude .anon}
    {constants : Ingress.Constants} {blobs : Ingress.Blobs}
    {hint : ConstRef Address → Option ReducibilityHint}
    {owner : Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}

/-- A successful read rules out duplicate input keys. The stream's own record
wins even at an address present in the prelude or its evidence. -/
theorem readStreamBareWithStored_owner {out}
    (read : readStreamBareWithStored hash t pre constants blobs hint = .ok out)
    (mem : (owner, c) ∈ constants) :
    (streamContext hash t pre constants blobs hint).store owner = some c := by
  unfold readStreamBareWithStored finishStoredRead at read
  dsimp only at read
  split at read
  · rename_i st ds stored hr
    have nd : (constants.map Prod.fst).Nodup := by simpa using stored_nodup hr
    have found := recordMap_at nd mem
    change ((recordMap constants.toArray)[owner]? <|> _) = some c
    rw [found]
    rfl
  · cases read

/-- Under the actual stream context, every physical inductive index occurs
exactly once in the selected order, even when declaration and storage order
differ. This includes the singleton case with no indexed recursor. -/
theorem readStreamBareWithStored_order {out} {shape : Reader.BlockShape}
    (read : readStreamBareWithStored hash t pre constants blobs hint = .ok out)
    (mem : (owner, c) ∈ constants) (info : c.info = .muts ms)
    (hs : blockShapeOf (streamContext hash t pre constants blobs hint).index owner ms = some shape) :
    shape.order.toList.Perm ((physicalIndcs ms).toList.map Prod.fst) ∧ shape.order.toList.Nodup ∧
      ∀ i : Nat, (∃ ind, ms[i]? = some (.indc ind)) ↔ ∃ j : Nat, shape.order[j]? = some i := by
  have ho := readStreamBareWithStored_owner read mem
  obtain ⟨perm, nd⟩ := blockShapeOf_order ho info hs
  refine ⟨perm, nd, fun i => ?_⟩
  rw [← physicalIndcs_mem, ← perm.mem_iff, List.mem_iff_getElem?]
  simp

end Ix.Kernel.Admission
