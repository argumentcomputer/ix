import IxCK.Kernel.Ixon.ReaderSpec

/-! # Fidelity of a stream reading with stored block records -/

namespace Ix.Kernel.Reader

open Ix.Kernel (BlockRecords Mode)

/-- Both outputs come from the same sequence of reads, with the same intermediate states. -/
inductive StoredStreamRead
    (read : State md → Address → Ixon.Constant → ReadM (Read md)) :
    State md → List (Address × Ixon.Constant) → State md → Array (CDecl md) →
      List (CName md × BlockRecords md) → Prop where
  | nil {st} : StoredStreamRead read st [] st #[] []
  | cons {st st' a c r rest out stored}
      (head : read st a c = .ok r)
      (tail : StoredStreamRead read (st.commit r) rest st' out stored) :
      StoredStreamRead read st ((a, c) :: rest) st' (r.decls ++ out) (r.records ++ stored)

private abbrev Inputs := (Address × Ixon.Constant) × Nat
private abbrev Plain (md : Mode) := Std.HashSet Address × State md × Array (CDecl md)
private abbrev Stored (md : Mode) :=
  Std.HashSet Address × State md × Array (CDecl md) × Array (CName md × BlockRecords md)
private abbrev Loop (σ : Type) := Inputs → σ → Except (ReadError × Nat) (ForInStep σ)

private def StoredStep (read : State md → Address → Ixon.Constant → ReadM (Read md))
    (f : Loop (Stored md)) (g : Loop (Plain md)) : Prop :=
    ∀ x seen st ds ks,
      (∃ e, f x (seen, st, ds, ks) = .error e ∧ g x (seen, st, ds) = .error e) ∨
      ∃ r, read st x.1.1 x.1.2 = .ok r ∧
        f x (seen, st, ds, ks) = .ok (.yield (seen.insert x.1.1, st.commit r,
          ds ++ r.decls, ks ++ r.records.toArray)) ∧
        g x (seen, st, ds) = .ok (.yield (seen.insert x.1.1, st.commit r, ds ++ r.decls))

private theorem storedLoop (read : State md → Address → Ixon.Constant → ReadM (Read md))
    {f : Loop (Stored md)} {g : Loop (Plain md)}
    (step : StoredStep read f g)
    (xs : List Inputs) (seen : Std.HashSet Address) (st : State md) (ds : Array (CDecl md))
    (ks : Array (CName md × BlockRecords md)) :
    match forIn xs (seen, st, ds, ks) f with
    | .error e => forIn xs (seen, st, ds) g = .error e
    | .ok (seen', st', out, stored) =>
      forIn xs (seen, st, ds) g = .ok (seen', st', out) ∧
        ∃ ds' ks', StoredStreamRead read st (xs.map Prod.fst) st' ds' ks' ∧
          out = ds ++ ds' ∧ stored.toList = ks.toList ++ ks' := by
  induction xs generalizing seen st ds ks with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure]
    exact ⟨trivial, #[], [], .nil, by simp, by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons]
    rcases step x seen st ds ks with ⟨e, hf, hg⟩ | ⟨r, hr, hf, hg⟩
    · rw [hf, hg]
      rfl
    rw [hf, hg]
    simp only [bind, Except.bind]
    specialize ih (seen.insert x.1.1) (st.commit r) (ds ++ r.decls) (ks ++ r.records.toArray)
    split at ih
    · exact ih
    · obtain ⟨hg', ds', ks', tail, hd, hk⟩ := ih
      refine ⟨hg', r.decls ++ ds', r.records ++ ks', .cons hr tail, ?_, ?_⟩
      · simp [hd, Array.append_assoc]
      · simp [hk, List.append_assoc]

private theorem storedZipIdx (read : State md → Address → Ixon.Constant → ReadM (Read md))
    {f : Loop (Stored md)} {g : Loop (Plain md)} (step : StoredStep read f g)
    (st : State md) (xs : List (Address × Ixon.Constant)) :
    match (forIn xs.zipIdx (({}, st, #[], #[]) : Stored md) f >>= fun s =>
        pure (s.2.1, s.2.2.1, s.2.2.2.toList)) with
    | .error e =>
      (forIn xs.zipIdx (({}, st, #[]) : Plain md) g >>= fun s => pure s.2) = .error e
    | .ok (st', out, stored) =>
      (forIn xs.zipIdx (({}, st, #[]) : Plain md) g >>= fun s => pure s.2) = .ok (st', out) ∧
        StoredStreamRead read st xs st' out stored := by
  have h := storedLoop read step xs.zipIdx {} st #[] #[]
  split at h
  · rename_i _ hf
    rw [hf, h]
    rfl
  · rename_i _ _ _ _ hf
    obtain ⟨hg, ds, ks, hrun, hd, hk⟩ := h
    rw [hf, hg]
    simp only [Array.empty_append, List.nil_append] at hd hk
    simp only [bind, Except.bind, pure, Except.pure, hd, hk]
    simpa using hrun

private theorem storedResult (cx : Ctx md) (st : State md)
    (records : Array (Address × Ixon.Constant)) :
    match readRecordsWithStored cx st records with
    | .error e => readRecords cx st records = .error e
    | .ok (st', out, stored) =>
      readRecords cx st records = .ok (st', out) ∧
        StoredStreamRead (readRecord cx) st records.toList st' out stored := by
  unfold readRecordsWithStored readStoredBy readRecords
  dsimp only
  rw [← Array.forIn_toList, ← Array.forIn_toList, Array.toList_zipIdx]
  apply storedZipIdx (readRecord cx)
  intro x seen state ds ks
  dsimp only
  split
  · exact Or.inl ⟨_, rfl, rfl⟩
  split
  · rename_i r hr
    exact Or.inr ⟨r, hr, rfl, rfl⟩
  · exact Or.inl ⟨_, rfl, rfl⟩

/-- Forgetting the stored records preserves the declarations and state on success, and
the exact error and input position on failure. -/
theorem readRecordsWithStored_map (cx : Ctx md) (st : State md)
    (records : Array (Address × Ixon.Constant)) :
    (readRecordsWithStored cx st records).map (fun r => (r.1, r.2.1)) = readRecords cx st records := by
  have h := storedResult cx st records
  split at h
  · rename_i _ he
    rw [he]
    exact h.symm
  · rename_i _ _ _ he
    rw [he]
    exact h.1.symm

/-- Each input contributes its own declarations and stored records in stream order. -/
theorem readRecordsWithStored_spec {cx : Ctx md} {st st' : State md}
    {records : Array (Address × Ixon.Constant)} {out : Array (CDecl md)}
    {stored : List (CName md × BlockRecords md)}
    (h : readRecordsWithStored cx st records = .ok (st', out, stored)) :
    StoredStreamRead (readRecord cx) st records.toList st' out stored := by
  have hs := storedResult cx st records
  rw [h] at hs
  exact hs.2

private theorem storedBareResult (cx : Ctx md) (st : State md)
    (records : Array (Address × Ixon.Constant)) :
    match readRecordsBareWithStored cx st records with
    | .error e => readRecordsBare cx st records = .error e
    | .ok (st', out, stored) =>
      readRecordsBare cx st records = .ok (st', out) ∧
        StoredStreamRead (readRecordBare cx) st records.toList st' out stored := by
  unfold readRecordsBareWithStored readStoredBy readRecordsBare
  dsimp only
  rw [← Array.forIn_toList, ← Array.forIn_toList, Array.toList_zipIdx]
  apply storedZipIdx (readRecordBare cx)
  intro x seen state ds ks
  dsimp only
  split
  · exact Or.inl ⟨_, rfl, rfl⟩
  split
  · rename_i r hr
    exact Or.inr ⟨r, hr, rfl, rfl⟩
  · exact Or.inl ⟨_, rfl, rfl⟩

/-- Forgetting the stored records preserves the declarations and state on success, and
the exact error and input position on failure. -/
theorem readRecordsBareWithStored_map (cx : Ctx md) (st : State md)
    (records : Array (Address × Ixon.Constant)) :
    (readRecordsBareWithStored cx st records).map (fun r => (r.1, r.2.1)) = readRecordsBare cx st records := by
  have h := storedBareResult cx st records
  split at h
  · rename_i _ he
    rw [he]
    exact h.symm
  · rename_i _ _ _ he
    rw [he]
    exact h.1.symm

/-- Each input contributes its own declarations and stored records in stream order. -/
theorem readRecordsBareWithStored_spec {cx : Ctx md} {st st' : State md}
    {records : Array (Address × Ixon.Constant)} {out : Array (CDecl md)}
    {stored : List (CName md × BlockRecords md)}
    (h : readRecordsBareWithStored cx st records = .ok (st', out, stored)) :
    StoredStreamRead (readRecordBare cx) st records.toList st' out stored := by
  have hs := storedBareResult cx st records
  rw [h] at hs
  exact hs.2

theorem StoredStreamRead.toStreamRead {cx : Ctx md} {st st' : State md}
    {xs : List (Address × Ixon.Constant)} {out : Array (CDecl md)}
    {stored : List (CName md × BlockRecords md)}
    (h : StoredStreamRead (readRecord cx) st xs st' out stored) :
    StreamRead cx st xs st' out := by
  induction h with
  | nil => exact .nil
  | cons head _ ih => exact .cons head ih

theorem StoredStreamRead.mem_stored {read : State md → Address → Ixon.Constant → ReadM (Read md)}
    {st st' : State md} {xs : List (Address × Ixon.Constant)} {out : Array (CDecl md)}
    {stored : List (CName md × BlockRecords md)} (h : StoredStreamRead read st xs st' out stored)
    {kb : CName md × BlockRecords md} (hm : kb ∈ stored) :
    ∃ a c st₀ r, (a, c) ∈ xs ∧ read st₀ a c = .ok r ∧ kb ∈ r.records ∧
      ∀ d ∈ r.decls, d ∈ out := by
  induction h with
  | nil => simp at hm
  | cons head _ ih =>
    rcases List.mem_append.mp hm with hm | hm
    · exact ⟨_, _, _, _, List.mem_cons_self, head, hm, fun _ hd => Array.mem_append_left _ hd⟩
    · obtain ⟨a, c, s, r, hmem, hr, hk, hd⟩ := ih hm
      exact ⟨a, c, s, r, List.mem_cons_of_mem _ hmem, hr, hk,
        fun d hdecl => Array.mem_append_right _ (hd d hdecl)⟩

/-- Each input's declarations and stored records occur together in the two outputs. -/
theorem StoredStreamRead.mem_input {read : State md → Address → Ixon.Constant → ReadM (Read md)}
    {st st' : State md} {xs : List (Address × Ixon.Constant)} {out : Array (CDecl md)}
    {stored : List (CName md × BlockRecords md)} (h : StoredStreamRead read st xs st' out stored)
    {a : Address} {c : Ixon.Constant} (hm : (a, c) ∈ xs) :
    ∃ st₀ r, read st₀ a c = .ok r ∧ (∀ d ∈ r.decls, d ∈ out) ∧
      ∀ kb ∈ r.records, kb ∈ stored := by
  induction h with
  | nil => simp at hm
  | cons head _ ih =>
    rcases List.mem_cons.mp hm with same | hm
    · cases same
      exact ⟨_, _, head, fun _ hd => Array.mem_append_left _ hd,
        fun _ hk => List.mem_append_left _ hk⟩
    · obtain ⟨_, _, hr, hd, hk⟩ := ih hm
      exact ⟨_, _, hr, fun d h' => Array.mem_append_right _ (hd d h'),
        fun kb h' => List.mem_append_right _ (hk kb h')⟩

/-- Appending same-record twins changes only the declarations. The stored data of an
inductive input is exactly the result of decoding that block, even when decoding fails. -/
theorem readRecord_inductive_records {cx : Ctx md} {st : State md} {a : Address}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} {r : Read md}
    (info : c.info = .muts ms)
    (inds : ms.any (fun | .indc _ => true | _ => false) = true)
    (hr : readRecord cx st a c = .ok r) :
    r.records = storedRecordsList cx a c ms := by
  simp only [readRecord, info] at hr
  split at hr
  case isFalse h => exact (h inds).elim
  split at hr
  · simp [malformed, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr
  cases hread : readInductive cx st a c ms with
  | error e => simp [hread, bind, Except.bind] at hr
  | ok ri =>
    rw [hread] at hr
    have hf : finishInductiveRead cx a ms ri = .ok r := hr
    obtain ⟨_, _, rfl⟩ := readInductive_ok hread
    rcases finishInductiveRead_spec hf with rfl | ⟨_, _, rfl⟩ <;> rfl

/-- The stream retains every successfully decoded family, keyed by its first member. -/
theorem StoredStreamRead.inductive_stored {cx : Ctx md} {st st' : State md}
    {xs : List (Address × Ixon.Constant)} {out : Array (CDecl md)}
    {stored : List (CName md × BlockRecords md)}
    (h : StoredStreamRead (readRecord cx) st xs st' out stored)
    {a : Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    {kb : CName md × BlockRecords md} (hm : (a, c) ∈ xs)
    (info : c.info = .muts ms)
    (inds : ms.any (fun | .indc _ => true | _ => false) = true)
    (decoded : storedBlockRecords cx a c ms = .ok kb) :
    kb ∈ stored := by
  obtain ⟨_, _, hr, _, hk⟩ := h.mem_input hm
  apply hk
  simp [readRecord_inductive_records info inds hr, storedRecordsList, decoded]

theorem readRecordBare_inductive_records {cx : Ctx md} {st : State md} {a : Address}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} {r : Read md}
    (info : c.info = .muts ms)
    (inds : ms.any (fun | .indc _ => true | _ => false) = true)
    (hr : readRecordBare cx st a c = .ok r) :
    r.records = storedRecordsList cx a c ms := by
  simp only [readRecordBare, info] at hr
  split at hr
  case isFalse h => exact (h inds).elim
  split at hr
  · simp [malformed, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr
  cases hread : readInductiveBare cx a c ms with
  | error e => simp [hread, bind, Except.bind] at hr
  | ok ri =>
    rw [hread] at hr
    have hf : finishInductiveRead cx a ms ri = .ok r := hr
    obtain ⟨_, _, rfl⟩ := readInductiveBare_ok hread
    rcases finishInductiveRead_spec hf with rfl | ⟨_, _, rfl⟩ <;> rfl

/-- The stream retains every successfully decoded family, keyed by its first member. -/
theorem StoredStreamRead.inductive_stored_bare {cx : Ctx md} {st st' : State md}
    {xs : List (Address × Ixon.Constant)} {out : Array (CDecl md)}
    {stored : List (CName md × BlockRecords md)}
    (h : StoredStreamRead (readRecordBare cx) st xs st' out stored)
    {a : Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    {kb : CName md × BlockRecords md} (hm : (a, c) ∈ xs)
    (info : c.info = .muts ms)
    (inds : ms.any (fun | .indc _ => true | _ => false) = true)
    (decoded : storedBlockRecords cx a c ms = .ok kb) :
    kb ∈ stored := by
  obtain ⟨_, _, hr, _, hk⟩ := h.mem_input hm
  apply hk
  simp [readRecordBare_inductive_records info inds hr, storedRecordsList, decoded]

end Ix.Kernel.Reader
