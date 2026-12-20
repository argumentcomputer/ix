import IxCK.Kernel.Ixon.ReaderSpec
import IxCK.Kernel.Admission.Except

/-! # Decoded recursor rules

A rule record carries a field count and a right-hand side. The reader derives
its constructor key at that rule's position in the major premise's family.
The recursor, its family and its major may have different record owners.
-/

namespace Ix.Kernel.Reader

open Ix.Kernel.Admission (bind_ok)

variable {md : Mode} {cx : Ctx md} {blockLps : List LevelParam} {ref : ConstRef Address}
    {entry : RecEntry} {row : CVal md × RecCounts × List (RecRule md)}

/-- The reading of both the recursor type and its rule bodies uses the
recursor record's local self references and the elimination parameter order. -/
def recursorReader (cx : Ctx md) (owner : Address) (c : Ixon.Constant)
    (key : CName md) (lps : List LevelParam) : MemberReader md :=
  MemberReader.mk' cx c (recParam lps) fun i => match c.info with
    | .muts ms => if i < ms.size then some (cx.memberKey (.member owner i)) else none
    | _ => if i == 0 then some (pure key) else none

/-- Exact position of every rule. The placeholder firing bits belong to the
declaration before the installer computes its firing modes. -/
def RecursorRulesAt (cx : Ctx md) (mr : MemberReader md) (mb : Address) (mi : Nat)
    (major : Ixon.Inductive) (raw : Ixon.Recursor) (rules : List (RecRule md)) : Prop :=
  major.ctors.size = raw.rules.size ∧ rules.length = raw.rules.size ∧
  rules.map (·.nfields) = raw.rules.toList.map (·.fields.toNat) ∧
  ∀ (k : Nat) (rule : Ixon.RecursorRule), raw.rules[k]? = some rule →
    ∃ ctor key rhs, major.ctors[k]? = some ctor ∧
      cx.memberKey (.ctor mb mi k) = .ok key ∧ mr.read rule.rhs = .ok rhs ∧
      rules[k]? = some (.mk key rule.fields.toNat 0 .inert rhs false false false)

/-- Successful recursor reading, including both the physical source member
and the record recovered by the stored-field reader. The level count guard
admits the two possible header sizes. The index selects the elimination mode. -/
def RecursorReadAt (cx : Ctx md) (blockLps : List LevelParam) (ref : ConstRef Address)
    (entry : RecEntry) (row : CVal md × RecCounts × List (RecRule md)) : Prop :=
  ∃ owner j c raw mb mi major,
    ref = .member owner j ∧ cx.store owner = some c ∧
    ((j = 0 ∧ c.info = .recr raw) ∨
      ∃ ms, c.info = .muts ms ∧ ms[j]? = some (.recr raw)) ∧
    storedRecursorAt cx ref = .ok raw ∧ raw.isUnsafe = false ∧
    cx.memberKey ref = .ok row.1.name ∧
    (raw.lvls.toNat = blockLps.length ∨ raw.lvls.toNat = blockLps.length + 1) ∧
    row.1.levelParams = recLps entry.large blockLps ∧
    row.2.1 = ⟨raw.params.toNat, raw.motives.toNat, raw.minors.toNat, raw.indices.toNat,
      raw.k, some entry.motive⟩ ∧
    entry.major = .member mb mi ∧ inductiveAt cx.store entry.major = some major ∧
    let mr := recursorReader cx owner c row.1.name row.1.levelParams
    mr.read raw.typ = .ok row.1.type ∧
    RecursorRulesAt cx mr mb mi major raw row.2.2

private theorem recursor_member {c : Ixon.Constant} {j j' : Nat} {raw : Ixon.Recursor}
    (h : (recursorMembers c).find? (·.1 == j) = some (j', raw)) :
    (j = 0 ∧ c.info = .recr raw) ∨ ∃ ms, c.info = .muts ms ∧ ms[j]? = some (.recr raw) := by
  have hj : j' = j := by simpa using Array.find?_some h
  subst j'
  have hm := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some h)
  cases hc : c.info <;> simp [recursorMembers, hc] at hm
  · obtain ⟨rfl, rfl⟩ := hm
    exact .inl ⟨rfl, rfl⟩
  · rename_i ms
    obtain ⟨m, n, ha, he⟩ := hm
    cases m <;> simp at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
    rw [List.getElem?_zipIdx, Option.map_eq_some_iff] at hi
    obtain ⟨_, hslot, heq⟩ := hi
    simp at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact .inr ⟨ms, rfl, by simpa using hslot⟩

private theorem loop_rule_positions {acc out : List (RecRule md)}
    {xs : List (Ixon.RecursorRule × Nat)}
    {f : Ixon.RecursorRule × Nat → List (RecRule md) → ReadM (ForInStep (List (RecRule md)))}
    (h : forIn xs acc f = .ok out) (mr : MemberReader md) (mb : Address) (mi : Nat)
    (step : ∀ x z q, f x z = .ok q →
      ∃ key rhs, cx.memberKey (.ctor mb mi x.2) = .ok key ∧ mr.read x.1.rhs = .ok rhs ∧
        q = .yield (z ++ [.mk key x.1.fields.toNat 0 .inert rhs false false false])) :
    ∃ rules, out = acc ++ rules ∧ rules.length = xs.length ∧
      rules.map (·.nfields) = xs.map (·.1.fields.toNat) ∧
      ∀ (k : Nat) (x : Ixon.RecursorRule × Nat), xs[k]? = some x →
        ∃ key rhs, cx.memberKey (.ctor mb mi x.2) = .ok key ∧ mr.read x.1.rhs = .ok rhs ∧
          rules[k]? = some (.mk key x.1.fields.toNat 0 .inert rhs false false false) := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨[], by simp [h], rfl, rfl, by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨q, hq, h⟩ := bind_ok h
    obtain ⟨key, rhs, hk, hr, rfl⟩ := step x acc q hq
    obtain ⟨rules, he, hl, hf, ha⟩ := ih h
    refine ⟨.mk key x.1.fields.toNat 0 .inert rhs false false false :: rules,
      by simp [he], by simp [hl], by simp [hf], ?_⟩
    intro k y hy
    cases k with
    | zero =>
      obtain rfl := Option.some.inj hy
      exact ⟨key, rhs, hk, hr, rfl⟩
    | succ k => exact ha k y hy

private theorem rec_branch {α : Type} {p : Prop} [Decidable p] {x y : ReadM α} {v : α}
    (h : (if p then x else y) = .ok v) :
    (p ∧ x = .ok v) ∨ (¬p ∧ y = .ok v) := by
  split at h
  · exact .inl ⟨by assumption, h⟩
  · exact .inr ⟨by assumption, h⟩

theorem readRecursor_spec (h : readRecursor cx blockLps ref entry = .ok row) :
    RecursorReadAt cx blockLps ref entry row := by
  cases ref with
  | ctor => cases h
  | member owner j =>
  simp only [readRecursor] at h
  split at h
  case h_2 => cases h
  rename_i c hc
  split at h
  case h_2 => cases h
  rename_i j' raw hf
  rcases rec_branch h with ⟨_, h⟩ | ⟨hsafe, h⟩
  case inl => cases h
  obtain ⟨key, hk, h⟩ := bind_ok h
  rcases rec_branch h with ⟨hlev, h⟩ | ⟨_, h⟩
  case inr => cases h
  obtain ⟨ty, hty, h⟩ := bind_ok h
  split at h
  case h_2 => cases h
  rename_i major hm
  rcases rec_branch h with ⟨hlen, h⟩ | ⟨_, h⟩
  case inr => cases h
  split at h
  case h_2 => cases h
  rename_i mb mi hmajor
  obtain ⟨out, ho, h⟩ := bind_ok h
  obtain rfl := Except.ok.inj h
  rw [← Array.forIn_toList, Array.toList_zipIdx] at ho
  let mr := recursorReader cx owner c key (recLps entry.large blockLps)
  obtain ⟨rules, he, hl, hfields, ha⟩ := loop_rule_positions (cx := cx) ho mr mb mi (by
    intro x z q hq
    obtain ⟨k, hkey, hq⟩ := bind_ok hq
    obtain ⟨rhs, hrhs, hq⟩ := bind_ok hq
    exact ⟨k, rhs, hkey, hrhs, (Except.ok.inj hq).symm⟩)
  simp only [List.nil_append] at he
  subst out
  refine ⟨owner, j, c, raw, mb, mi, major, rfl, hc, recursor_member hf,
    ?_, by simpa using hsafe, hk, ?_, rfl, rfl, hmajor, hm, hty, eq_of_beq hlen,
    by simpa using hl, ?_, ?_⟩
  · simp [storedRecursorAt, hc, hf, pure, Except.pure]
  · simpa using hlev
  · rw [hfields]
    rw [show (fun x : Ixon.RecursorRule × Nat => x.1.fields.toNat) =
        (fun r : Ixon.RecursorRule => r.fields.toNat) ∘ Prod.fst from rfl,
      ← List.map_map, List.zipIdx_map_fst]
  · intro k rule hkr
    have hz : raw.rules.toList.zipIdx[k]? = some (rule, k) := by simp [hkr]
    obtain ⟨key', rhs, hkey, hrhs, hslot⟩ := ha k _ hz
    have hlt : k < major.ctors.size := by
      rw [eq_of_beq hlen]
      exact (Array.getElem?_eq_some_iff.mp hkr).1
    exact ⟨_, key', rhs, Array.getElem?_eq_getElem hlt, hkey, hrhs, hslot⟩

/-- The side record has the exact counts and field list of this declaration.
Its level count is the one copied from the raw record. -/
theorem RecursorReadAt.storedCounts (h : RecursorReadAt cx blockLps ref entry row)
    {raw : Ixon.Recursor} (hr : storedRecursorAt cx ref = .ok raw) :
    recRecordOf raw =
      ⟨false, row.2.1.k, raw.lvls.toNat, row.2.1.params, row.2.1.indices, row.2.1.motives,
        row.2.1.minors, row.2.2.map (·.nfields)⟩ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hs, safe, _, _, _, hc, _, _, _, _, _, hf, _⟩ := h
  cases Except.ok.inj (hs.symm.trans hr)
  rw [hc, hf, recRecordOf, safe]

end Ix.Kernel.Reader
