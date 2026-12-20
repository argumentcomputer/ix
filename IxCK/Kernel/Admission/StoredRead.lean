import IxCK.Kernel.Admission
import IxCK.Kernel.Ixon.StoredRead

/-! # Stored records at the admission boundary -/

namespace Ix.Kernel.Admission

open Ix.Kernel (BlockRecords ConstRef Declaration Evidences ReducibilityHint RoleTable)
open Ix.Kernel.Reader

private theorem finishStoredRead_map (cx : Ctx .anon) (t : RoleTable) (st₀ : State .anon)
    (result : Except (ReadError × Nat) (State .anon × Array (CDecl .anon) ×
      List (CName .anon × BlockRecords .anon))) :
    (finishStoredRead cx t st₀ result).map (fun r => (r.1, r.2.1)) =
      match result.map (fun r => (r.1, r.2.1)) with
      | .ok (st, decls) =>
        if State.keepsPrelude st₀ st then pure (evidenceOf cx st t, decls) else throw .preludeCopy
      | .error (e, i) => throw (.read i e) := by
  cases result with
  | error e => rfl
  | ok p =>
    obtain ⟨st, out, stored⟩ := p
    cases hk : State.keepsPrelude st₀ st <;>
      simp [finishStoredRead, Except.map, hk, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

private theorem finishStoredRead_ok {cx : Ctx .anon} {t : RoleTable} {st₀ : State .anon}
    {result : Except (ReadError × Nat) (State .anon × Array (CDecl .anon) ×
      List (CName .anon × BlockRecords .anon))}
    {ev : Evidences .anon} {decls : Array (Declaration .anon)}
    {stored : List (CName .anon × BlockRecords .anon)}
    (h : finishStoredRead cx t st₀ result = .ok (ev, decls, stored)) :
    ∃ st', result = .ok (st', decls, stored) ∧
      ev = evidenceOf cx st' t ∧ State.keepsPrelude st₀ st' = true := by
  unfold finishStoredRead at h
  cases result with
  | error e => cases h
  | ok res =>
    obtain ⟨st', out, ks⟩ := res
    dsimp only at h
    split at h
    · rename_i hk
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨st', rfl, rfl, hk⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- Collecting stored records preserves the stream result, including a prelude-copy refusal. -/
theorem readStreamWithStored_map (hash : ByteArray → Address) (t : RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant)) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option ReducibilityHint) :
    (readStreamWithStored hash t pre constants blobs hint).map (fun r => (r.1, r.2.1)) =
      readStream hash t pre constants blobs hint := by
  unfold readStreamWithStored readStream
  dsimp only
  rw [finishStoredRead_map, readRecordsWithStored_map]
  cases readRecords (streamContext hash t pre constants blobs hint) pre.state constants.toArray <;> rfl

/-- The evidence and stored records are from the very reading whose final state keeps the prelude. -/
theorem readStreamWithStored_spec {hash : ByteArray → Address} {t : RoleTable} {pre : Prelude .anon}
    {constants : List (Address × Ixon.Constant)} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option ReducibilityHint}
    {ev : Evidences .anon} {decls : Array (Declaration .anon)}
    {stored : List (CName .anon × BlockRecords .anon)}
    (h : readStreamWithStored hash t pre constants blobs hint = .ok (ev, decls, stored)) :
    ∃ st', StoredStreamRead (readRecord (streamContext hash t pre constants blobs hint))
        pre.state constants st' decls stored ∧
      ev = evidenceOf (streamContext hash t pre constants blobs hint) st' t ∧
      State.keepsPrelude pre.state st' = true := by
  obtain ⟨st', hr, hev, hk⟩ := finishStoredRead_ok h
  exact ⟨st', by simpa using readRecordsWithStored_spec hr, hev, hk⟩

/-- Collecting stored records preserves the stream result, including a prelude-copy refusal. -/
theorem readStreamBareWithStored_map (hash : ByteArray → Address) (t : RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant)) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option ReducibilityHint) :
    (readStreamBareWithStored hash t pre constants blobs hint).map (fun r => (r.1, r.2.1)) =
      readStreamBare hash t pre constants blobs hint := by
  unfold readStreamBareWithStored readStreamBare
  dsimp only
  rw [finishStoredRead_map, readRecordsBareWithStored_map]
  cases readRecordsBare (streamContext hash t pre constants blobs hint) pre.state constants.toArray <;> rfl

/-- The evidence and stored records are from the very reading whose final state keeps the prelude. -/
theorem readStreamBareWithStored_spec {hash : ByteArray → Address} {t : RoleTable} {pre : Prelude .anon}
    {constants : List (Address × Ixon.Constant)} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option ReducibilityHint}
    {ev : Evidences .anon} {decls : Array (Declaration .anon)}
    {stored : List (CName .anon × BlockRecords .anon)}
    (h : readStreamBareWithStored hash t pre constants blobs hint = .ok (ev, decls, stored)) :
    ∃ st', StoredStreamRead (readRecordBare (streamContext hash t pre constants blobs hint))
        pre.state constants st' decls stored ∧
      ev = evidenceOf (streamContext hash t pre constants blobs hint) st' t ∧
      State.keepsPrelude pre.state st' = true := by
  obtain ⟨st', hr, hev, hk⟩ := finishStoredRead_ok h
  exact ⟨st', by simpa using readRecordsBareWithStored_spec hr, hev, hk⟩

end Ix.Kernel.Admission
