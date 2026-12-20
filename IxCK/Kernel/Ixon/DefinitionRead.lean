import IxCK.Kernel.Ixon.ReaderSpec
import IxCK.Kernel.Ixon.DefinitionOrder

/-! # Definition members in physical and dependency order -/

namespace Ix.Kernel.Reader

/-- Physical positions remain stable when the dependency sort changes the order of checks. -/
inductive DefinitionAt (c : Ixon.Constant) : Nat → Ixon.Definition → Prop where
  | single {d} (info : c.info = .defn d) : DefinitionAt c 0 d
  | member {ms i d} (info : c.info = .muts ms) (atIndex : ms[i]? = some (.defn d)) :
      DefinitionAt c i d

def definitionMemberReader (cx : Ctx md) (owner : Address) (c : Ixon.Constant) :
    MemberReader md :=
  match c.info with
  | .defn d => definitionReader cx owner c d
  | .muts ms => MemberReader.mk' cx c id fun i =>
    if i < ms.size then some (cx.memberKey (.member owner i)) else none
  | _ => headerReader cx c

private theorem bind_read {α β} {x : ReadM α} {k : α → ReadM β} {r : β}
    (h : (x >>= k) = .ok r) : ∃ v, x = .ok v ∧ k v = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem pushed {σ : Type} {P : Nat → CDecl md → Prop}
    (out : σ → Array (CDecl md)) {f : Nat → σ → ReadM (ForInStep σ)}
    (step : ∀ i a q, f i a = .ok q → ∃ b d, q = .yield b ∧ out b = (out a).push d ∧ P i d)
    {xs : List Nat} {s z : σ} (h : forIn xs s f = .ok z) :
    (∀ d ∈ out s, d ∈ out z) ∧ ∀ i ∈ xs, ∃ d ∈ out z, P i d := by
  induction xs generalizing s with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst s
    exact ⟨fun _ h => h, fun _ hi => nomatch hi⟩
  | cons i xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨q, hq, h⟩ := bind_read h
    obtain ⟨b, d, rfl, hb, hd⟩ := step i s q hq
    obtain ⟨kept, rest⟩ := ih (s := b) h
    refine ⟨fun x hx => kept _ (by rw [hb]; exact Array.mem_push_of_mem _ hx), ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨d, kept d (by rw [hb]; exact Array.mem_push_self), hd⟩
    · exact rest j hj

private def asDef : Ixon.MutConst → Option Ixon.Definition
  | .defn d => some d
  | _ => none

private theorem all_defs {ms : Array Ixon.MutConst}
    (h : ms.all (fun | .defn _ => true | _ => false) = true) :
    (ms.filterMap asDef).map Ixon.MutConst.defn = ms := by
  rw [Array.all_eq_true] at h
  apply Array.toList_inj.mp
  rw [Array.toList_map, Array.toList_filterMap]
  generalize hl : ms.toList = l
  have ok : ∀ m ∈ l, ∃ d, m = Ixon.MutConst.defn d := by
    intro m hm
    rw [← hl] at hm
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hm)
    have hi' := h i hi
    cases he : ms[i] <;> simp_all
  clear h hl
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨d, rfl⟩ := ok a List.mem_cons_self
    simp [asDef, ih (fun m hm => ok m (List.mem_cons_of_mem _ hm))]

theorem readRecordBare_definition {cx : Ctx md} {st : State md} {owner : Address}
    {c : Ixon.Constant} {r : Read md} {i : Nat} {d : Ixon.Definition}
    (hr : readRecordBare cx st owner c = .ok r) (hd : DefinitionAt c i d) :
    ∃ decl ∈ r.decls, ∃ heights rw,
      readDefinition cx st heights (.member owner i) (singletonLps d.lvls)
        (definitionMemberReader cx owner c) d = .ok (decl, rw) := by
  cases hd with
  | single info =>
    simp only [readRecordBare, info, readRecord] at hr
    obtain ⟨⟨decl, rw⟩, h, hr⟩ := bind_read hr
    cases hr
    refine ⟨decl, by simp, (st.heights.getD · 0), rw, ?_⟩
    simpa only [definitionMemberReader, info, definitionReader, singletonLps] using h
  | @member ms i d info atIndex =>
    have any : ms.any (fun | .defn _ => true | _ => false) = true := by
      rw [Array.any_eq_true]
      obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp atIndex
      exact ⟨i, hi, by rw [he]⟩
    simp only [readRecordBare, info] at hr
    split at hr
    · split at hr
      · cases hr
      · rename_i hbad
        exact (hbad any).elim
    rename_i hno
    unfold readRecord at hr
    rw [info] at hr
    dsimp only at hr
    rw [if_neg hno] at hr
    split at hr
    · rename_i hrec
      obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp atIndex
      have := Array.all_eq_true.mp hrec i hi
      simp [he] at this
    split at hr
    case isFalse => cases hr
    rename_i hall
    let defs := ms.filterMap asDef
    have he : defs.map Ixon.MutConst.defn = ms := all_defs hall
    have pos : defs[i]? = some d := by
      rw [← he, Array.getElem?_map] at atIndex
      simpa using atIndex
    split at hr
    · cases hr
    split at hr
    case h_2 => cases hr
    rename_i order ho
    obtain ⟨out, loop, final⟩ := bind_read hr
    cases final
    have hi := (Array.getElem?_eq_some_iff.mp pos).1
    have hin : i ∈ order := DefinitionOrder.defOrder_complete ho i (by
      rw [Array.size_map]; exact hi)
    rw [← Array.forIn_toList] at loop
    let mr := MemberReader.mk' cx c id fun j =>
      if j < ms.size then some (cx.memberKey (.member owner j)) else none
    let P := fun j decl => ∃ heights rw,
      readDefinition cx st heights (.member owner j) (singletonLps defs[j]!.lvls)
        mr defs[j]! = .ok (decl, rw)
    have visited := pushed (P := P) (fun q => q.2.1) (f := _) ?_ loop
    · obtain ⟨decl, hm, heights, rw, read⟩ := visited.2 i (Array.mem_toList_iff.mpr hin)
      refine ⟨decl, hm, heights, rw, ?_⟩
      rw [getElem!_pos defs i hi, (Array.getElem?_eq_some_iff.mp pos).2] at read
      simpa only [definitionMemberReader, info] using read
    · intro j acc q hq
      obtain ⟨⟨decl, rw⟩, hd, hq⟩ := bind_read hq
      split at hq <;> split at hq <;> cases hq <;> exact ⟨_, decl, rfl, rfl, _, rw, hd⟩

end Ix.Kernel.Reader
