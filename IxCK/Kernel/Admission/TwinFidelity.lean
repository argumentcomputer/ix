import IxCK.Kernel.Admission.UniformFidelity
import IxCK.Kernel.Verify.Inductives.BlockPartsInv

/-! # Recursor-only declarations in uniform admission

A twin is lowered separately from its inductive family. Such a declaration
has no leading former, so it can match neither a basis pin nor the block
recogniser. The preparation permutation keeps every emitted declaration.
-/

namespace Ix.Kernel.Reader

open Admission (bind_ok)

variable {md : Mode} {cx : Ctx md} {r : Read md} {owner : Address} {st : State md}

private abbrev Twin := ConstRef Address × RecEntry

private def RecOnly (d : CDecl md) : Prop :=
  ∃ block nP, d = .indDecl block nP ∧
    ∀ ci ∈ block, ∃ cv i p rs, ci = .recInfo cv i p rs

private def HasTwin (ds : Array (CDecl md)) : Prop := ∃ d ∈ ds, RecOnly d

private theorem branch {α : Type} {p : Prop} [Decidable p] {x y : ReadM α} {v : α}
    (h : (if p then x else y) = .ok v) : x = .ok v ∨ y = .ok v := by
  split at h <;> simp [h]

private theorem first_exists {ts : Array Twin} (ne : ts ≠ #[]) :
    ∃ a b, ts[0]? = some (a, b) := by
  have hl : 0 < ts.size := Nat.pos_of_ne_zero (mt Array.size_eq_zero_iff.mp ne)
  exact ⟨_, _, Array.getElem?_eq_getElem hl⟩

private theorem lowerTwin_emits {ts : Array Twin} (ne : ts ≠ #[])
    (h : lowerTwin cx ts = .ok r) : HasTwin r.decls := by
  obtain ⟨a, b, he⟩ := first_exists ne
  simp only [lowerTwin, he] at h
  rcases branch h with h | h
  case inr => cases h
  split at h
  case h_2 => cases h
  split at h
  case h_2 => cases h
  split at h
  case h_2 => cases h
  rcases branch h with h | h
  case inr => cases h
  split at h
  case h_2 => cases h
  rcases branch h with h | h
  case inl => cases h
  rcases branch h with h | h
  case inr => cases h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨recs, _, h⟩ := bind_ok h
  rcases branch h with h | h
  all_goals
    obtain ⟨_, _, h⟩ := bind_ok h
    split at h
    · cases h
    obtain rfl := Except.ok.inj h
    refine ⟨_, Array.mem_singleton_self _, _, _, rfl, ?_⟩
    intro ci hm
    obtain ⟨⟨cv, counts, rules⟩, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨_, _, _, _, rfl⟩

private theorem families_emit {xs : List (Array Twin)} {start out : Array (CDecl md)}
    {f : Array Twin → Array (CDecl md) → ReadM (ForInStep (Array (CDecl md)))}
    (step : ∀ ts acc q, f ts acc = .ok q →
      ∃ v, lowerTwin cx ts = .ok v ∧ q = .yield (acc ++ v.decls))
    (h : forIn xs start f = .ok out) :
    HasTwin start ∨ (∃ ts ∈ xs, ts ≠ #[]) → HasTwin out := by
  induction xs generalizing start with
  | nil =>
    cases h
    simp
  | cons ts xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨q, hq, h⟩ := bind_ok h
    obtain ⟨v, hv, rfl⟩ := step ts start q hq
    refine fun hi => ih (start := start ++ v.decls) h ?_
    revert hi
    rintro (⟨d, hd, recs⟩ | ⟨a, ha, ne⟩)
    · exact .inl ⟨d, Array.mem_append_left _ hd, recs⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · obtain ⟨d, hd, recs⟩ := lowerTwin_emits ne hv
      exact .inl ⟨d, Array.mem_append_right _ hd, recs⟩
    · exact .inr ⟨a, ha, ne⟩

private theorem lowerTwins_emits {ts : Array Twin} (ne : ts ≠ #[])
    (h : lowerTwins cx ts = .ok r) : HasTwin r.decls := by
  obtain ⟨a, b, he⟩ := first_exists ne
  simp only [lowerTwins, he] at h
  rcases branch h with h | h
  · exact lowerTwin_emits ne h
  obtain ⟨out, loop, eq⟩ := bind_ok h
  obtain rfl := Except.ok.inj eq
  rw [← Array.forIn_toList] at loop
  refine families_emit (cx := cx) ?_ loop (.inr ?_)
  · intro family acc q hq
    obtain ⟨v, hv, hq⟩ := bind_ok hq
    exact ⟨v, hv, (Except.ok.inj hq).symm⟩
  obtain ⟨family, hf, hp⟩ := groupTwins_coverage (Array.mem_of_getElem? he)
  exact ⟨family, Array.mem_toList_iff.mpr hf, by rintro rfl; simp at hp⟩

private theorem recOnly_impossible {ev : Evidences md} {d : CDecl md} {s : Option (BlockRecords md)}
    {before after : Env md} {F : Nat} (only : RecOnly d)
    (step : checkDeclU .verified (fueledOps .verified F) ev before d s = .ok after) : False := by
  obtain ⟨block, nP, rfl, all⟩ := only
  rcases (checkDeclU_indDecl_inv step).2.2 with ⟨kind, hit, _⟩ | ⟨_, _, p, hp, _⟩
  · unfold basisPinHit at hit
    obtain ⟨_, canon⟩ := Option.filter_eq_some_iff.mp hit
    have eq := of_decide_eq_true canon
    have head := congrArg List.head? eq
    cases block with
    | nil => cases kind <;> cases head
    | cons ci rest =>
      obtain ⟨cv, i, p, rs, rfl⟩ := all ci List.mem_cons_self
      cases kind <;> cases head
  · have shape := blockParts?_inv hp
    cases block with
    | nil => cases shape
    | cons ci rest =>
      obtain ⟨cv, i, p, rs, rfl⟩ := all ci List.mem_cons_self
      simp only [blockShape?, blockSplit] at shape
      cases he : blockSplitCtors (.recInfo cv i p rs :: rest) <;> rw [he] at shape <;> cases shape

private theorem empty_collection {idx : RecIndex} {xs : List Nat} {start : Array Twin}
    {f : Nat → Array Twin → ReadM (ForInStep (Array Twin))}
    (step : ∀ j acc q, f j acc = .ok q →
      (q = .yield acc ∧ idx.recs.contains (.member owner j) = true) ∨
      ∃ t, q = .yield (acc.push t))
    (loop : forIn xs start f = .ok #[]) :
    start = #[] ∧ xs.all (fun j => idx.recs.contains (.member owner j)) = true := by
  induction xs generalizing start with
  | nil => cases loop; exact ⟨rfl, rfl⟩
  | cons j xs ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨q, hq, rest⟩ := bind_ok loop
    rcases step j start q hq with ⟨rfl, hj⟩ | ⟨t, rfl⟩
    · obtain ⟨eq, h⟩ := ih (start := start) rest
      exact ⟨eq, by simp [hj, h]⟩
    · have h := (ih (start := start.push t) rest).1
      simp at h

private theorem finish_primary {ms : Array Ixon.MutConst} {ri : Read md}
    (read : finishInductiveRead cx owner ms ri = .ok r) (no : ¬ HasTwin r.decls)
    {j : Nat} {rc : Ixon.Recursor} (member : ms[j]? = some (.recr rc)) :
    cx.index.recs.contains (.member owner j) = true := by
  rcases finishInductiveRead_recursors_covered read member with h | twin
  · exact h
  obtain ⟨entry, ht⟩ := Option.isSome_iff_exists.mp
    (Std.HashMap.mem_iff_isSome_getElem?.mp (Std.HashMap.contains_iff_mem.mp twin))
  have ne : recordTwins cx.index owner ms ≠ #[] := by
    intro empty
    have pos : (.recr rc, j) ∈ ms.toList.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simpa using member)
    unfold recordTwins at empty
    have eq := congrArg Array.toList empty
    rw [List.toList_toArray, Array.toList_empty] at eq
    have hn := List.filterMap_eq_nil_iff.mp eq _ pos
    simp [ht] at hn
  have covered := finishInductiveRead_covered read
  simp only [finishInductiveRead, covered, ↓reduceIte, Array.isEmpty_iff, ne] at read
  obtain ⟨out, h, hfin⟩ := bind_ok read
  obtain rfl := Except.ok.inj hfin
  obtain ⟨d, hd, only⟩ := lowerTwins_emits ne h
  exact (no ⟨d, Array.mem_append_right _ hd, only⟩).elim

private theorem primary_member {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    (info : c.info = .muts ms) (read : readRecordBare cx st owner c = .ok r)
    (no : ¬ HasTwin r.decls) {j : Nat} {rc : Ixon.Recursor} (member : ms[j]? = some (.recr rc)) :
    cx.index.recs.contains (.member owner j) = true := by
  simp only [readRecordBare, info] at read
  split at read
  · split at read
    · cases read
    obtain ⟨_, _, fin⟩ := bind_ok read
    exact finish_primary fin no member
  rename_i noInd
  simp only [readRecord, info] at read
  split at read
  · exact (noInd (by assumption)).elim
  split at read
  · split at read
    · rename_i all
      exact List.all_eq_true.mp all j (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp member).1)
    rename_i missing
    obtain ⟨ts, loop, lower⟩ := bind_ok read
    apply False.elim
    apply missing
    have empty : ts = #[] := Classical.byContradiction fun ne => no (lowerTwins_emits ne lower)
    subst ts
    rw [← Array.forIn_toList, List.toList_toArray] at loop
    refine (empty_collection (idx := cx.index) (owner := owner) ?_ loop).2
    intro i acc q h
    split at h
    · exact .inr ⟨_, (Except.ok.inj h).symm⟩
    split at h
    · exact .inl ⟨(Except.ok.inj h).symm, by assumption⟩
    · cases h
  split at read
  · rename_i defs
    rw [← Array.all_toList] at defs
    have h := List.all_eq_true.mp defs _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? member))
    cases h
  · cases read

private theorem primary_singleton {c : Ixon.Constant} {raw : Ixon.Recursor}
    (info : c.info = .recr raw) (read : readRecordBare cx st owner c = .ok r)
    (no : ¬ HasTwin r.decls) : cx.index.recs.contains (.member owner 0) = true := by
  simp only [readRecordBare, readRecord, info] at read
  split at read
  · rename_i yes
    exact yes
  split at read
  · exact (no (lowerTwin_emits (by simp) read)).elim
  · cases read

/-- Every physical recursor payload in an accepted logical stream has a
primary index entry. In particular a twin-only payload cannot be skipped by
preparation, including inside a mixed or multi-family record. -/
def PrimaryRecursors (cx : Ctx md) (constants : Ingress.Constants) : Prop :=
  ∀ a c, (a, c) ∈ constants → ∀ j raw,
    ((j = 0 ∧ c.info = .recr raw) ∨ ∃ ms, c.info = .muts ms ∧ ms[j]? = some (.recr raw)) →
    ∃ entry, cx.index.recs[ConstRef.member a j]? = some entry

open Admission

theorem readUniform_primary {hash : ByteArray → Address} {t : RoleTable} {pre : Prelude .anon}
    {constants : Ingress.Constants} {blobs : Ingress.Blobs}
    {hint : ConstRef Address → Option ReducibilityHint} {ev : Evidences .anon}
    {ds : Array (Frontend.WithStored .anon)} {env : Env .anon}
    (hu : readUniform hash t pre constants blobs hint = .ok (ev, ds))
    (run : Cached.StoredRun .verified ev Env.empty ds.toList env) :
    PrimaryRecursors (streamContext hash t pre constants blobs hint) constants := by
  intro a c mem j raw pos
  obtain ⟨_, _, _, _, _, idx, _, hw, _, _, _, _, _, perm⟩ := readUniform_spec hu
  obtain ⟨_, reads, _, _⟩ := readStreamBareWithStored_spec hw
  obtain ⟨st, r, read, emitted, _⟩ := reads.mem_input mem
  have no : ¬HasTwin r.decls := by
    rintro ⟨d, hd, only⟩
    have h : Frontend.attachStored idx d ∈ ds.toList := perm.mem_iff.mpr
      (List.mem_append_left _ (List.mem_map.mpr ⟨d, Array.mem_toList_iff.mpr (emitted d hd), rfl⟩))
    obtain ⟨_, _, _, step, _⟩ := run.at_entry h
    exact recOnly_impossible only step
  apply Option.isSome_iff_exists.mp
  apply Std.HashMap.mem_iff_isSome_getElem?.mp
  apply Std.HashMap.contains_iff_mem.mp
  rcases pos with ⟨rfl, info⟩ | ⟨ms, info, member⟩
  · exact primary_singleton info read no
  · exact primary_member info read no member

end Ix.Kernel.Reader
