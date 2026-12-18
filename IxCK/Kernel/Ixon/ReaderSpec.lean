import IxCK.Kernel.Ixon.TwinGroupSpec
import IxCK.Kernel.Ingress.Records
import Std.Data.HashSet.Lemmas

/-! # What the Ixon reader produces

Facts about the executed reader (`Ix.Kernel.Reader`), proved about
its definitions as they stand. They are the reader half of the fidelity
theorem of the kernel entry (`Ix.Kernel.Admission.Theorems`): the
declarations the fold checks are the ones the records describe.

* `readRecords_spec`: an accepted stream reading is a record-by-record
  reading (`StreamRead`): every record is read by `readRecord` against the
  state the records before it left, and the output is the concatenation of
  the records' declarations, in order.
* `readRecords_nodup`: an accepted stream has no two records under one
  address (the loop's `Std.HashSet` check, through `LawfulBEq Address` in
  `Ix.Kernel.Ingress.Records`).
* `readRecord_singleton`: a singleton definition, axiom or quotient record
  contributes exactly one declaration, under the record's key
  (`Ctx.memberKey (.member owner 0)`), with the record's level parameters,
  the reading of its type (`MemberReader.read`), and for a definition or
  theorem the reading of its value, or that value's projection rewrite
  (`projRewrite`, upstream con-leche's `ExportC.projRewriteD`) where it applies
  (`SingletonRead`).
* `readInductive_eq`, `storedRecordsList_spec`, `storedBlockRecords_spec`,
  `ctorRecordsRead_spec`, `storedRecursorAt_spec`: an inductive block's stored
  records (what the installer's record check compares with Lean's values) are
  its decoded records' fields, in the declaration's order, keyed by its first
  member, or none at all; they do not change what the block declares.
* `Ctx.keyAt_eq_ok`, `Ctx.memberKey_of_role`, `Ctx.memberKey_of_unbound`: the
  key a reference and a member are read under: its role's where the table
  binds it, otherwise the input key of the address it is keyed by.

None of this is needed for consistency: `Ix.Kernel.model_exists` holds for
every declaration array. -/

namespace Ix.Kernel.Reader

open Ix.Kernel (ConstRef)

/-- Reusing a record's symbolic table computes the same public analysis. -/
theorem analyseRecursor_prepared (store : Store) (owner : Address) (constant : Ixon.Constant)
    (recursor : Ixon.Recursor) :
    analyseRecursorPrepared store owner constant (Shape.sharing constant.sharing) recursor =
      analyseRecursor store owner constant recursor := rfl

/-! ## The stream -/

/-- The declarations `readRecords` produces, record by record: each record is
read against the state the records before it left (`State.commit`), and the
output is the records' declarations in order. -/
inductive StreamRead (cx : Ctx md) : State md → List (Address × Ixon.Constant) → State md → Array (CDecl md) → Prop where
  | nil {st : State md} : StreamRead cx st [] st #[]
  | cons {st st' : State md} {a : Address} {c : Ixon.Constant} {r : Read md}
      {rest : List (Address × Ixon.Constant)} {out : Array (CDecl md)}
      (read : readRecord cx st a c = .ok r)
      (tail : StreamRead cx (st.commit r) rest st' out) :
      StreamRead cx st ((a, c) :: rest) st' (r.decls ++ out)

/-- Every record of a stream reading was read, and its declarations are in
the output. -/
theorem StreamRead.mem {cx : Ctx md} {st st' : State md} {records : List (Address × Ixon.Constant)}
    {out : Array (CDecl md)} (h : StreamRead cx st records st' out) {a : Address} {c : Ixon.Constant}
    (hm : (a, c) ∈ records) :
    ∃ st₀ r, readRecord cx st₀ a c = .ok r ∧ ∀ d ∈ r.decls, d ∈ out := by
  induction h with
  | nil => simp at hm
  | @cons st _ a' c' r rest out read _ ih =>
    rcases List.mem_cons.mp hm with same | hm
    · cases same
      exact ⟨st, r, read, fun d hd => Array.mem_append_left _ hd⟩
    · obtain ⟨st₀, r₀, h₀, hd⟩ := ih hm
      exact ⟨st₀, r₀, h₀, fun d hd' => Array.mem_append_right _ (hd d hd')⟩

/-- The loop of `readRecords`, over any body that reads one record per step. -/
theorem forIn_streamRead {cx : Ctx md}
    {f : (Address × Ixon.Constant) × Nat → Std.HashSet Address × State md × Array (CDecl md) →
      Except (ReadError × Nat) (ForInStep (Std.HashSet Address × State md × Array (CDecl md)))}
    (hf : ∀ x s res, f x s = .ok res → ∃ r, readRecord cx s.2.1 x.1.1 x.1.2 = .ok r ∧
        res = .yield (s.1.insert x.1.1, s.2.1.commit r, s.2.2 ++ r.decls)) :
    ∀ (l : List ((Address × Ixon.Constant) × Nat)) (s res), forIn l s f = .ok res →
      ∃ out', StreamRead cx s.2.1 (l.map Prod.fst) res.2.1 out' ∧ res.2.2 = s.2.2 ++ out' := by
  intro l
  induction l with
  | nil =>
    intro s res h
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨#[], .nil, by simp⟩
  | cons x l ih =>
    intro s res h
    rw [List.forIn_cons] at h
    cases hx : f x s with
    | error e => simp [hx, bind, Except.bind] at h
    | ok step =>
      obtain ⟨r, hr, rfl⟩ := hf x s step hx
      simp only [hx, bind, Except.bind] at h
      obtain ⟨out', hs, ho⟩ := ih _ _ h
      refine ⟨r.decls ++ out', ?_, ?_⟩
      · obtain ⟨⟨a, c⟩, i⟩ := x
        exact .cons hr hs
      · simp [ho, Array.append_assoc]

private theorem bind_ok_pure {ε α β : Type _} {x : Except ε α} {g : α → β} {v : β}
    (h : (x >>= fun a => pure (g a)) = .ok v) : ∃ a, x = .ok a ∧ g a = v := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, by simpa [bind, Except.bind, pure, Except.pure] using h⟩

/-! ## The block's stored records

What the record check compares with Lean's values comes from the decoded
records, not from the lowered declaration: `readInductive` is the lowering
(`readInductiveDecls`) with `storedRecordsList` beside it, and those are,
field by field, the block's decoded `Inductive`, `Constructor` and `Recursor`
records, in the declaration's order, keyed by its first member. A block whose
records do not all read has none (never part of them), and the record check
rejects it. -/

private theorem except_bind_ok {ε α β : Type _} {x : Except ε α} {f : α → Except ε β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem except_mapM_ok {ε α β : Type _} {f : α → Except ε β} :
    ∀ {l : List α} {out : List β}, l.mapM f = .ok out →
      out.length = l.length ∧ ∀ (j : Nat) (a : α), l[j]? = some a → ∃ b, f a = .ok b ∧ out[j]? = some b
  | [], out, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨rfl, fun j a hj => by simp at hj⟩
  | a :: l, out, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := except_bind_ok h
    obtain ⟨bs, hbs, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := except_mapM_ok hbs
    refine ⟨by simp [hlen], fun j x hj => ?_⟩
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj; exact ⟨b, hb, rfl⟩
    | succ j => simpa using hall j x (by simpa using hj)

/-- **An inductive block's read** is its declarations' read, with its stored
records beside them: whether it reads, and what it declares, are
`readInductiveDecls`'. -/
theorem readInductive_eq (cx : Ctx md) (st : State md) (owner : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) :
    readInductive cx st owner c ms = (readInductiveDecls cx st owner c ms).map
      fun r => { r with records := storedRecordsList cx owner c ms } := by
  unfold readInductive
  cases readInductiveDecls cx st owner c ms <;> rfl

/-- `readInductiveBare`, the same. -/
theorem readInductiveBare_eq (cx : Ctx md) (owner : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) :
    readInductiveBare cx owner c ms = (readInductiveBareDecls cx owner c ms).map
      fun r => { r with records := storedRecordsList cx owner c ms } := by
  unfold readInductiveBare
  cases readInductiveBareDecls cx owner c ms <;> rfl

/-- A successful `readInductive` is a successful `readInductiveDecls` with the records set. -/
theorem readInductive_ok {cx : Ctx md} {st : State md} {owner : Address} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst} {r : Read md} (h : readInductive cx st owner c ms = .ok r) :
    ∃ r0, readInductiveDecls cx st owner c ms = .ok r0 ∧
      r = { r0 with records := storedRecordsList cx owner c ms } := by
  rw [readInductive_eq] at h
  cases h0 : readInductiveDecls cx st owner c ms with
  | error e => rw [h0] at h; exact nomatch h
  | ok r0 =>
    rw [h0] at h
    cases h
    exact ⟨r0, rfl, rfl⟩

/-- `readInductiveBare`, the same. -/
theorem readInductiveBare_ok {cx : Ctx md} {owner : Address} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst} {r : Read md} (h : readInductiveBare cx owner c ms = .ok r) :
    ∃ r0, readInductiveBareDecls cx owner c ms = .ok r0 ∧
      r = { r0 with records := storedRecordsList cx owner c ms } := by
  rw [readInductiveBare_eq] at h
  cases h0 : readInductiveBareDecls cx owner c ms with
  | error e => rw [h0] at h; exact nomatch h
  | ok r0 =>
    rw [h0] at h
    cases h
    exact ⟨r0, rfl, rfl⟩

/-- A block's records, where it has any, are `storedBlockRecords`'. -/
theorem storedRecordsList_spec {cx : Ctx md} {owner : Address} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst} {kb : CName md × Ix.Kernel.BlockRecords md}
    (h : kb ∈ storedRecordsList cx owner c ms) : storedBlockRecords cx owner c ms = .ok kb := by
  unfold storedRecordsList at h
  split at h
  · rename_i kb' hkb
    simp only [List.mem_singleton] at h
    exact h ▸ hkb
  · simp at h

/-- **The stored records are the decoded records' fields**: the key is the
first member's; the inductive records are the decoded `Inductive` records'
fields in motive order; each member's constructor records are read from its
decoded `Inductive` record's constructors (`ctorRecordsRead_spec`); the
recursor records are the fields of the decoded `Recursor` records at the
family's references (`storedRecursorAt_spec`), in the family's order. -/
theorem storedBlockRecords_spec {cx : Ctx md} {owner : Address} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : CName md} {b : Ix.Kernel.BlockRecords md}
    (h : storedBlockRecords cx owner c ms = .ok (k, b)) :
    ∃ (shape : BlockShape) (i0 : Nat) (ind0 : Ixon.Inductive) (rrs : List Ixon.Recursor),
      blockShapeOf cx.index owner ms = some shape ∧
      (storedIndcs shape ms).head? = some (i0, ind0) ∧
      (storedIndcs shape ms).length = shape.order.size ∧
      cx.memberKey (.member owner i0) = .ok k ∧
      b.inds = (storedIndcs shape ms).map (indRecordOf ·.2) ∧
      (storedIndcs shape ms).mapM (fun x => ctorRecordsRead (storedReader cx owner c ms) x.2)
        = .ok b.ctors ∧
      shape.recs.toList.mapM (storedRecursorAt cx) = .ok rrs ∧
      b.recs = rrs.map recRecordOf := by
  unfold storedBlockRecords at h
  cases hshape : blockShapeOf cx.index owner ms with
  | none => rw [hshape] at h; simp [declined, throw, throwThe, MonadExceptOf.throw] at h
  | some shape =>
  rw [hshape] at h
  dsimp only at h
  generalize hI : storedIndcs shape ms = indcs at h
  cases hhead : indcs.head? with
  | none => rw [hhead] at h; simp [malformed, throw, throwThe, MonadExceptOf.throw] at h
  | some p =>
  obtain ⟨i0, ind0⟩ := p
  rw [hhead] at h
  dsimp only at h
  by_cases hlen : (indcs.length != shape.order.size) = true
  · rw [if_pos hlen] at h
    simp [malformed, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rw [if_neg hlen] at h
  obtain ⟨key, hkey, h⟩ := except_bind_ok h
  obtain ⟨ctors, hctors, h⟩ := except_bind_ok h
  obtain ⟨rrs, hrrs, h⟩ := bind_ok_pure h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  subst hI
  refine ⟨shape, i0, ind0, rrs, rfl, hhead, ?_, hkey, rfl, hctors, hrrs, rfl⟩
  simpa using hlen

/-- **One member's constructor records**: one per decoded constructor, in
order, each with that constructor's flag and counts and its type read by `mr`. -/
theorem ctorRecordsRead_spec {mr : MemberReader md} {ind : Ixon.Inductive}
    {cs : List (Ix.Kernel.Inductives.Gate.CtorRecord md)}
    (h : ctorRecordsRead mr ind = .ok cs) :
    cs.length = ind.ctors.size ∧
      ∀ (j : Nat) (ctor : Ixon.Constructor), ind.ctors.toList[j]? = some ctor →
        ∃ type, mr.read ctor.typ = .ok type ∧ cs[j]? = some (ctorRecordOf ctor type) := by
  unfold ctorRecordsRead at h
  obtain ⟨hlen, hall⟩ := except_mapM_ok h
  refine ⟨by simpa using hlen, fun j ctor hj => ?_⟩
  obtain ⟨cr, hcr, hj'⟩ := hall j ctor hj
  obtain ⟨type, htype, hcr⟩ := bind_ok_pure hcr
  exact ⟨type, htype, hcr ▸ hj'⟩

/-- **A recursor record** is the one decoded at its reference, found as
`readRecursor` finds the recursor it reads. -/
theorem storedRecursorAt_spec {cx : Ctx md} {ref : ConstRef Address} {r : Ixon.Recursor}
    (h : storedRecursorAt cx ref = .ok r) :
    ∃ rOwner j rc j', ref = .member rOwner j ∧ cx.store rOwner = some rc ∧
      (recursorMembers rc).find? (·.1 == j) = some (j', r) := by
  cases ref with
  | ctor b i c =>
    simp only [storedRecursorAt, malformed] at h
    exact nomatch h
  | member rOwner j =>
    simp only [storedRecursorAt] at h
    cases hrc : cx.store rOwner with
    | none => simp [hrc, malformed, throw, throwThe, MonadExceptOf.throw] at h
    | some rc =>
      simp only [hrc] at h
      cases hf : (recursorMembers rc).find? (·.1 == j) with
      | none => simp [hf, malformed, throw, throwThe, MonadExceptOf.throw] at h
      | some p =>
        obtain ⟨j', r'⟩ := p
        simp only [hf, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨rOwner, j, rc, j', rfl, hrc, hf⟩

/-! ## Same-record twin payloads -/

theorem recordTwins_member_spec {index : RecIndex} {owner : Address}
    {ms : Array Ixon.MutConst} {ref : ConstRef Address} {entry : RecEntry}
    (hmem : (ref, entry) ∈ recordTwins index owner ms) :
    ∃ j rc, ref = .member owner j ∧ ms[j]? = some (.recr rc) ∧
      index.twins[ref]? = some entry := by
  have hm := Array.mem_toList_iff.mpr hmem
  simp only [recordTwins, List.toList_toArray] at hm
  obtain ⟨⟨m, j⟩, hposition, hresult⟩ := List.mem_filterMap.mp hm
  cases m with
  | defn _ => cases hresult
  | indc _ => cases hresult
  | recr rc =>
    dsimp only at hresult
    cases hlookup : index.twins[ConstRef.member owner j]? with
    | none => rw [hlookup] at hresult; cases hresult
    | some entry' =>
      rw [hlookup] at hresult
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hresult
      obtain ⟨rfl, rfl⟩ := hresult
      exact ⟨j, rc, rfl, by simpa using List.mem_zipIdx_iff_getElem?.mp hposition, hlookup⟩

theorem recordTwins_member_block {index : RecIndex} {owner : Address}
    {ms : Array Ixon.MutConst} {ref : ConstRef Address} {entry : RecEntry}
    (hmem : (ref, entry) ∈ recordTwins index owner ms) : ref.block = owner := by
  obtain ⟨j, _, rfl, _, _⟩ := recordTwins_member_spec hmem
  rfl

theorem recordTwins_empty_of_no_recursors (index : RecIndex) (owner : Address)
    (ms : Array Ixon.MutConst)
    (h : ∀ m ∈ ms.toList, ∀ rc, m ≠ .recr rc) : recordTwins index owner ms = #[] := by
  unfold recordTwins
  apply congrArg List.toArray
  apply List.filterMap_eq_nil_iff.mpr
  rintro ⟨m, j⟩ hm
  cases m with
  | defn _ => rfl
  | indc _ => rfl
  | recr rc => exact (h (.recr rc) (List.fst_mem_of_mem_zipIdx hm) rc rfl).elim

theorem recordRecursorsIndexed_of_no_recursors (index : RecIndex) (owner : Address)
    (ms : Array Ixon.MutConst)
    (h : ∀ m ∈ ms.toList, ∀ rc, m ≠ .recr rc) : recordRecursorsIndexed index owner ms = true := by
  apply List.all_eq_true.mpr
  rintro ⟨m, j⟩ hm
  cases m with
  | defn _ => rfl
  | indc _ => rfl
  | recr rc => exact (h (.recr rc) (List.fst_mem_of_mem_zipIdx hm) rc rfl).elim

/-- Coverage refers only to actual payload positions, independently of phantom index entries. -/
theorem recordRecursorsIndexed_member {index : RecIndex} {owner : Address}
    {ms : Array Ixon.MutConst} (covered : recordRecursorsIndexed index owner ms = true)
    {j : Nat} {rc : Ixon.Recursor} (member : ms[j]? = some (.recr rc)) :
    index.recs.contains (.member owner j) = true ∨ index.twins.contains (.member owner j) = true := by
  have hposition : (.recr rc, j) ∈ ms.toList.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simpa using member)
  have h := List.all_eq_true.mp covered (.recr rc, j) hposition
  simpa only [Bool.or_eq_true] using h

theorem finishInductiveRead_covered {cx : Ctx md} {owner : Address}
    {ms : Array Ixon.MutConst} {rInd r : Read md}
    (h : finishInductiveRead cx owner ms rInd = .ok r) :
    recordRecursorsIndexed cx.index owner ms = true := by
  unfold finishInductiveRead at h
  split at h
  · assumption
  · simp [declined, throw, throwThe, MonadExceptOf.throw] at h

/-- A successful finish cannot omit an unindexed recursor payload. -/
theorem finishInductiveRead_recursors_covered {cx : Ctx md} {owner : Address}
    {ms : Array Ixon.MutConst} {rInd r : Read md}
    (h : finishInductiveRead cx owner ms rInd = .ok r)
    {j : Nat} {rc : Ixon.Recursor} (member : ms[j]? = some (.recr rc)) :
    cx.index.recs.contains (.member owner j) = true ∨ cx.index.twins.contains (.member owner j) = true :=
  recordRecursorsIndexed_member (finishInductiveRead_covered h) member

theorem finishInductiveRead_eq_of_no_recursors (cx : Ctx md) (owner : Address)
    (ms : Array Ixon.MutConst) (rInd : Read md)
    (h : ∀ m ∈ ms.toList, ∀ rc, m ≠ .recr rc) :
    finishInductiveRead cx owner ms rInd = .ok rInd := by
  simp [finishInductiveRead, recordRecursorsIndexed_of_no_recursors cx.index owner ms h,
    recordTwins_empty_of_no_recursors cx.index owner ms h,
    pure, Except.pure]

@[simp] theorem finishInductiveRead_indcs (cx : Ctx md) (owner : Address)
    (inds : Array Ixon.Inductive) (rInd : Read md) :
    finishInductiveRead cx owner (inds.map Ixon.MutConst.indc) rInd = .ok rInd := by
  apply finishInductiveRead_eq_of_no_recursors
  intro m hm rc heq
  simp only [Array.toList_map, List.mem_map] at hm
  obtain ⟨ind, _, rfl⟩ := hm
  cases heq

/-- Finishing preserves the inductive result, or appends the successfully read twin declarations. -/
theorem finishInductiveRead_spec {cx : Ctx md} {owner : Address}
    {ms : Array Ixon.MutConst} {rInd r : Read md}
    (h : finishInductiveRead cx owner ms rInd = .ok r) :
    r = rInd ∨ ∃ rTwin, lowerTwins cx (recordTwins cx.index owner ms) = .ok rTwin ∧
      r = { rInd with decls := rInd.decls ++ rTwin.decls } := by
  have covered := finishInductiveRead_covered h
  simp only [finishInductiveRead, covered, ↓reduceIte] at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    exact .inl h.symm
  · obtain ⟨rTwin, hTwin, heq⟩ := bind_ok_pure h
    exact .inr ⟨rTwin, hTwin, heq.symm⟩

theorem finishInductiveRead_data {cx : Ctx md} {owner : Address}
    {ms : Array Ixon.MutConst} {rInd r : Read md}
    (h : finishInductiveRead cx owner ms rInd = .ok r) :
    r.generated = rInd.generated ∧ r.projRewrites = rInd.projRewrites ∧
      r.owners = rInd.owners ∧ r.blocks = rInd.blocks := by
  rcases finishInductiveRead_spec h with rfl | ⟨rTwin, _, rfl⟩ <;>
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem finishInductiveRead_take_generated {cx : Ctx md} {owner : Address}
    {ms : Array Ixon.MutConst} {rInd r : Read md}
    (h : finishInductiveRead cx owner ms rInd = .ok r)
    (hlen : rInd.generated ≤ rInd.decls.size) :
    r.decls.toList.take r.generated = rInd.decls.toList.take rInd.generated := by
  rcases finishInductiveRead_spec h with rfl | ⟨rTwin, _, rfl⟩
  · rfl
  · change (rInd.decls ++ rTwin.decls).toList.take rInd.generated = _
    have hlen' : rInd.generated ≤ rInd.decls.toList.length := by simpa using hlen
    rw [Array.toList_append, List.take_append, Nat.sub_eq_zero_of_le hlen',
      List.take_zero, List.append_nil]

/-- **The stream reading.** An accepted `readRecords` is a record-by-record
reading of the records, in their order. -/
theorem readRecords_spec {cx : Ctx md} {st st' : State md} {records : Array (Address × Ixon.Constant)}
    {out : Array (CDecl md)} (h : readRecords cx st records = .ok (st', out)) :
    StreamRead cx st records.toList st' out := by
  unfold readRecords at h
  dsimp only at h
  rw [← Array.forIn_toList, Array.toList_zipIdx] at h
  obtain ⟨res, hfor, hres⟩ := bind_ok_pure h
  simp only [Prod.mk.injEq] at hres
  obtain ⟨rfl, rfl⟩ := hres
  generalize hl : records.toList.zipIdx = l at hfor
  have key := forIn_streamRead (cx := cx) ?_ l _ res hfor
  · obtain ⟨out', hs, ho⟩ := key
    have hm : l.map Prod.fst = records.toList := by
      rw [← hl]; simp
    rw [hm] at hs
    simpa [ho] using hs
  · intro x s res h
    split at h
    · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    · split at h
      · rename_i r hr
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact ⟨r, hr, h.symm⟩
      · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- The loop of `readRecords`, over any body that refuses a key it has seen
and records every key it accepts: the keys it ran over are distinct and new. -/
theorem forIn_nodup {β : Type}
    {f : (Address × Ixon.Constant) × Nat → Std.HashSet Address × β →
      Except (ReadError × Nat) (ForInStep (Std.HashSet Address × β))}
    (hf : ∀ x s res, f x s = .ok res →
      s.1.contains x.1.1 = false ∧ ∃ b, res = .yield (s.1.insert x.1.1, b)) :
    ∀ (l : List ((Address × Ixon.Constant) × Nat)) (s res), forIn l s f = .ok res →
      (l.map (·.1.1)).Nodup ∧ ∀ y ∈ l, s.1.contains y.1.1 = false := by
  intro l
  induction l with
  | nil => intro s res _; simp
  | cons x l ih =>
    intro s res h
    rw [List.forIn_cons] at h
    cases hx : f x s with
    | error e => simp [hx, bind, Except.bind] at h
    | ok step =>
      obtain ⟨hfresh, b, rfl⟩ := hf x s step hx
      simp only [hx, bind, Except.bind] at h
      obtain ⟨hnd, hall⟩ := ih _ _ h
      simp only [Std.HashSet.contains_insert, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hall
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, fun y hy => ?_⟩
      · obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
        exact (hall y hy).1 he.symm
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hfresh
        · exact (hall y hy).2

/-- **No duplicate records.** An accepted `readRecords` ran over records
with pairwise distinct addresses. -/
theorem readRecords_nodup {cx : Ctx md} {st st' : State md} {records : Array (Address × Ixon.Constant)}
    {out : Array (CDecl md)} (h : readRecords cx st records = .ok (st', out)) :
    (records.toList.map Prod.fst).Nodup := by
  unfold readRecords at h
  dsimp only at h
  rw [← Array.forIn_toList, Array.toList_zipIdx] at h
  obtain ⟨res, hfor, _⟩ := bind_ok_pure h
  have key := forIn_nodup ?_ _ _ res hfor
  · have hm : records.toList.zipIdx.map (·.1.1) = records.toList.map Prod.fst := by
      rw [show (fun y : (Address × Ixon.Constant) × Nat => y.1.1) = Prod.fst ∘ Prod.fst from rfl,
        ← List.map_map]
      simp
    rw [← hm]
    exact key.1
  · intro x s res h
    split at h
    · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    · rename_i hc
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        exact ⟨by simpa using hc, _, h.symm⟩
      · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-! ## Singleton records -/

/-- The level parameters of a singleton record's member, as `readRecord`
assigns them: one per universe variable, `[0, …, lvls - 1]`. -/
def singletonLps (lvls : UInt64) : List LevelParam :=
  List.range lvls.toNat

/-- The expression reader of a singleton definition record, as `readRecord`
builds it: `recur 0` is the record itself, and universe variable `i` is the
level parameter `i` (the definition's header does not enter). -/
def definitionReader (cx : Ctx md) (owner : Address) (c : Ixon.Constant) (_d : Ixon.Definition) :
    MemberReader md :=
  .mk' cx c id
    (fun i => if i == 0 then some (cx.memberKey (.member owner 0)) else none)

/-- The expression reader of a singleton axiom or quotient record, as
`readRecord` builds it (no `recur`). -/
def headerReader (cx : Ctx md) (c : Ixon.Constant) : MemberReader md :=
  .mk' cx c id (fun _ => none)

/-- The declaration a definition record's kind makes of its header `cv`, the
reading of its value `value`, and the projection rewrite's result
`rewritten`: a definition and a theorem carry the rewritten value where the
rewrite applies, an opaque the value as read. A definition's reducibility
hint is the host's or the height rule's; it is not part of the reading. -/
inductive DefinitionDecl (cv : CVal md) (value : CExpr md) (rewritten : Option (CExpr md)) :
    Ix.DefKind → CDecl md → Prop where
  | defn (hint : Ix.Kernel.ReducibilityHint) :
      DefinitionDecl cv value rewritten .defn (.defnDecl cv (rewritten.getD value) hint)
  | thm : DefinitionDecl cv value rewritten .thm (.thmDecl cv (rewritten.getD value))
  | opaq : DefinitionDecl cv value rewritten .opaq (.opaqueDecl cv value)

/-- What `readDefinition` makes of a definition member: a declaration under
the member's key (`Ctx.memberKey`). -/
theorem readDefinition_spec {cx : Ctx md} {st : State md} {heights : CName md → Nat}
    {ref : ConstRef Address} {lps : List LevelParam} {mr : MemberReader md} {d : Ixon.Definition}
    {decl : CDecl md} {rw : Bool}
    (h : readDefinition cx st heights ref lps mr d = .ok (decl, rw)) :
    ∃ key ty value, cx.memberKey ref = .ok key ∧ mr.read d.typ = .ok ty ∧
      mr.read d.value = .ok value ∧
      DefinitionDecl ⟨key, lps, ty⟩ value (projRewrite st ⟨key, lps, ty⟩ value) d.kind decl := by
  unfold readDefinition lowerDefinition at h
  cases hk : cx.memberKey ref with
  | error e => simp [hk, bind, Except.bind] at h
  | ok key =>
    cases ht : mr.read d.typ with
    | error e => simp [hk, ht, bind, Except.bind] at h
    | ok ty =>
      cases hv : mr.read d.value with
      | error e => simp [hk, ht, hv, bind, Except.bind] at h
      | ok value =>
        refine ⟨key, ty, value, rfl, rfl, rfl, ?_⟩
        simp only [hk, ht, hv, bind, Except.bind] at h
        cases hs : safetyDeclineOf d.kind d.safety with
        | some why => simp [hs, declined, throw, throwThe, MonadExceptOf.throw] at h
        | none =>
          simp only [hs] at h
          cases hkd : d.kind <;>
            simp only [hkd, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h <;>
            obtain ⟨rfl, -⟩ := h
          · exact .defn _
          · exact .opaq
          · exact .thm

/-- Con-leche's quotient kind of an Ixon quotient record. -/
def quotKind : Ix.QuotKind → Ix.Kernel.QuotKind
  | .type => .type
  | .ctor => .ctor
  | .lift => .lift
  | .ind => .ind

/-- **The reading of a singleton record**: the declaration a `defn`, `axio`
or `quot` record contributes. It is stored under the record's key `key`
(`Ctx.memberKey (.member owner 0)`: its role's key, otherwise the input key
of its own address), with the record's level parameters and the reading of
its type; a definition or theorem also carries the reading of its value (or
its projection rewrite), an opaque its value as read. Unsafe axioms and
unsafe or partial definitions are never read (they decline). -/
inductive SingletonRead (cx : Ctx md) (st : State md) (owner : Address) (c : Ixon.Constant) :
    CDecl md → Prop where
  | defn {d : Ixon.Definition} {key : CName md} {ty value : CExpr md} {decl : CDecl md}
      (info : c.info = .defn d)
      (keyed : cx.memberKey (.member owner 0) = .ok key)
      (type : (definitionReader cx owner c d).read d.typ = .ok ty)
      (body : (definitionReader cx owner c d).read d.value = .ok value)
      (kind : DefinitionDecl ⟨key, singletonLps d.lvls, ty⟩ value
        (projRewrite st ⟨key, singletonLps d.lvls, ty⟩ value)
        d.kind decl) :
      SingletonRead cx st owner c decl
  | axio {ax : Ixon.Axiom} {key : CName md} {ty : CExpr md}
      (info : c.info = .axio ax) (safe : ax.isUnsafe = false)
      (keyed : cx.memberKey (.member owner 0) = .ok key)
      (type : (headerReader cx c).read ax.typ = .ok ty) :
      SingletonRead cx st owner c (.axiomDecl ⟨key, singletonLps ax.lvls, ty⟩)
  | quot {q : Ixon.Quotient} {key : CName md} {ty : CExpr md}
      (info : c.info = .quot q)
      (keyed : cx.memberKey (.member owner 0) = .ok key)
      (type : (headerReader cx c).read q.typ = .ok ty) :
      SingletonRead cx st owner c
        (.quotDecl (quotKind q.kind) ⟨key, singletonLps q.lvls, ty⟩)

/-- The singleton record kinds. -/
def isSingleton : Ixon.ConstantInfo → Bool
  | .defn _ | .axio _ | .quot _ => true
  | _ => false

/-- A singleton record contributes exactly its reading. -/
theorem readRecord_singleton {cx : Ctx md} {st : State md} {owner : Address} {c : Ixon.Constant}
    {r : Read md} (hs : isSingleton c.info = true) (h : readRecord cx st owner c = .ok r) :
    ∃ decl, SingletonRead cx st owner c decl ∧ r.decls = #[decl] := by
  unfold readRecord at h
  cases hc : c.info with
  | defn d =>
    rw [hc] at h
    dsimp only at h
    obtain ⟨⟨decl, rw⟩, hd, rfl⟩ := bind_ok_pure h
    obtain ⟨key, ty, value, hk, hty, hv, hkd⟩ := readDefinition_spec hd
    exact ⟨decl, .defn hc hk hty hv hkd, rfl⟩
  | axio ax =>
    simp only [hc] at h
    cases hu : ax.isUnsafe
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
      cases hk : cx.memberKey (.member owner 0) with
      | error e => simp [hk, bind, Except.bind] at h
      | ok key =>
        cases hty : (headerReader cx c).read ax.typ with
        | error e =>
          simp only [headerReader] at hty
          simp [hk, hty, bind, Except.bind] at h
        | ok ty =>
          simp only [headerReader] at hty
          simp only [hk, hty, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact ⟨_, .axio hc hu hk (by simpa [headerReader, singletonLps] using hty), rfl⟩
    · simp [hu, declined, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | quot q =>
    simp only [hc] at h
    cases hk : cx.memberKey (.member owner 0) with
    | error e => simp [hk, bind, Except.bind] at h
    | ok key =>
      cases hty : (headerReader cx c).read q.typ with
      | error e =>
        simp only [headerReader] at hty
        simp [hk, hty, bind, Except.bind] at h
      | ok ty =>
        simp only [headerReader] at hty
        simp only [hk, hty, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        refine ⟨.quotDecl (quotKind q.kind) ⟨key, singletonLps q.lvls, ty⟩,
          .quot hc hk (by simpa [headerReader, singletonLps] using hty), ?_⟩
        obtain ⟨kind, lvls, typ⟩ := q
        cases kind <;> rfl
  | recr _ | cPrj _ | rPrj _ | iPrj _ | dPrj _ | muts _ => simp [isSingleton, hc] at hs

/-- Every singleton record of an accepted stream is read, and its
declaration is in the output. -/
theorem StreamRead.singleton {cx : Ctx md} {st st' : State md} {records : List (Address × Ixon.Constant)}
    {out : Array (CDecl md)} (h : StreamRead cx st records st' out) {owner : Address}
    {c : Ixon.Constant} (hm : (owner, c) ∈ records) (hs : isSingleton c.info = true) :
    ∃ st₀ decl, SingletonRead cx st₀ owner c decl ∧ decl ∈ out := by
  obtain ⟨st₀, r, hr, hd⟩ := h.mem hm
  obtain ⟨decl, hread, hdecls⟩ := readRecord_singleton hs hr
  exact ⟨st₀, decl, hread, hd decl (by simp [hdecls])⟩

/-! ## Keys -/

/-- **The key a reference reads as** is `keyOfAddress`: its role's key where
the role table binds the reference the address resolves to, otherwise the
input key of the address itself. The keys computed ahead (`Keys.byAddress`)
agree with it. -/
theorem Ctx.keyAt_eq_ok {cx : Ctx md} {a : Address} {k : CName md} :
    cx.keyAt a = .ok k ↔ keyOfAddress cx.store cx.roles a = some k := by
  unfold Ctx.keyAt
  cases hm : cx.keys.byAddress[a]? with
  | some k' =>
    have hs := cx.keys.byAddress_sound a k' hm
    simp only [pure, Except.pure, Except.ok.injEq, hs, Option.some.injEq]
  | none =>
    unfold keyOfAddress
    cases hr : resolve cx.store a with
    | none => simp [malformed, throw, throwThe, MonadExceptOf.throw]
    | some r =>
      cases hrole : cx.roles.names[r]? with
      | some k' => simp [hrole, pure, Except.pure, eq_comm]
      | none =>
        cases hid : Mode.addressId? md a with
        | some i => simp [hrole, pure, Except.pure, eq_comm]
        | none => simp [hrole, declined, throw, throwThe, MonadExceptOf.throw]

/-- **The key a reference reads as, case by case**: the role's key where the
table binds the reference the address resolves to, otherwise the input key of
the address itself (`.id a` in the Ixon modes). -/
theorem Ctx.keyAt_ok {cx : Ctx md} {a : Address} {k : CName md} (h : cx.keyAt a = .ok k) :
    ∃ r, resolve cx.store a = some r ∧
      (cx.roles.names[r]? = some k ∨
        (cx.roles.names[r]? = none ∧ ∃ i, Mode.addressId? md a = some i ∧ k = .id i)) := by
  rw [Ctx.keyAt_eq_ok] at h
  unfold keyOfAddress at h
  cases hr : resolve cx.store a with
  | none => simp [hr] at h
  | some r =>
    refine ⟨r, rfl, ?_⟩
    cases hrole : cx.roles.names[r]? with
    | some k' =>
      simp [hr, hrole] at h
      exact Or.inl (by rw [h])
    | none =>
      cases hid : Mode.addressId? md a with
      | some i =>
        simp [hr, hrole, hid] at h
        exact Or.inr ⟨rfl, i, rfl, h.symm⟩
      | none => simp [hr, hrole, hid] at h

/-- A member reference the role table binds is keyed by its role. -/
theorem Ctx.memberKey_of_role {cx : Ctx md} {r : ConstRef Address} {k : CName md}
    (hrole : cx.roles.names[r]? = some k) : cx.memberKey r = .ok k := by
  simp [Ctx.memberKey, hrole, pure, Except.pure]

/-- A member reference the role table does not bind, with a record that
resolves to it at `a` (`Keys.address`), is keyed by the input key of `a`. -/
theorem Ctx.memberKey_of_unbound {cx : Ctx md} {r : ConstRef Address} {a : Address}
    {k : CName md} (hrole : cx.roles.names[r]? = none) (haddr : cx.keys.address[r]? = some a)
    (h : cx.memberKey r = .ok k) :
    resolve cx.store a = some r ∧ ∃ i, Mode.addressId? md a = some i ∧ k = .id i := by
  have hres := cx.keys.address_sound r a haddr
  refine ⟨hres, ?_⟩
  simp only [Ctx.memberKey, Ctx.addressOf, hrole, haddr, bind, Except.bind, pure,
    Except.pure] at h
  cases hm : cx.keys.byAddress[a]? with
  | some k' =>
    rw [hm] at h
    cases h
    have hs := cx.keys.byAddress_sound a k hm
    cases hid : Mode.addressId? md a with
    | none => simp [keyOfAddress, hres, hrole, hid] at hs
    | some i =>
      refine ⟨i, rfl, ?_⟩
      simp [keyOfAddress, hres, hrole, hid] at hs
      first | exact hs.symm | exact hs
  | none =>
    rw [hm] at h
    cases hid : Mode.addressId? md a with
    | none => simp [hid, declined, throw, throwThe, MonadExceptOf.throw] at h
    | some i => simp only [hid, Except.ok.injEq] at h; exact ⟨i, rfl, h.symm⟩

/-- The reading of a bare reference with no universe arguments: the
constant at its record address, under that address's key (`Ctx.keyAt`). -/
theorem MemberReader.read_ref {mr : MemberReader md} {i : UInt64} {a : Address}
    {k : CName md} (href : mr.ecx.src.refs[i.toNat]? = some a)
    (hkey : mr.ecx.cx.keyAt a = .ok k) :
    mr.read (.ref i #[]) = .ok (.const k []) := by
  simp [MemberReader.read, convExpr, ECx.keyAt, ECx.levels, href, hkey, bind, Except.bind,
    pure, Except.pure]

@[simp] theorem MemberReader.mk'_ecx_cx (cx : Ctx md) (src : Ixon.Constant)
    (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) : (MemberReader.mk' cx src param self).ecx.cx = cx := by
  simp only [MemberReader.mk']
  rfl

@[simp] theorem MemberReader.mk'_ecx_src (cx : Ctx md) (src : Ixon.Constant)
    (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) : (MemberReader.mk' cx src param self).ecx.src = src := by
  simp only [MemberReader.mk']
  rfl

end Ix.Kernel.Reader
