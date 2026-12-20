import IxCK.Kernel.Ixon.PreludeStored
import IxCK.Kernel.Ixon.StoredRead

/-! # Stored prelude records come from the checked prelude reading -/

namespace Ix.Kernel.Reader

open Ix.Kernel (Mode BlockRecords RoleTable)

theorem readPreludeWithStored_map (t : RoleTable) (records extra : Array (Address × Ixon.Constant))
    (blobs : List (Address × ByteArray)) :
    (readPreludeWithStored (md := md) t records extra blobs).map Prod.fst =
      readPrelude t records extra blobs := by
  unfold readPreludeWithStored readPrelude
  dsimp only
  rw [← readRecordsWithStored_map]
  cases readRecordsWithStored (contextOf (md := md) t records [] extra blobs) {} records <;> rfl

theorem preludeForWithStored_map (t : RoleTable) :
    (preludeForWithStored (md := md) t).map Prod.fst = preludeFor t := by
  unfold preludeForWithStored preludeFor preludeRead
  cases preludeRecords with
  | error => rfl
  | ok records =>
    cases evidenceRecords with
    | error => rfl
    | ok extra =>
      cases evidenceBlobs with
      | error => rfl
      | ok blobs =>
        dsimp only [bind, Except.bind]
        rw [← readPreludeWithStored_map]
        cases readPreludeWithStored (md := md) t records extra blobs with
        | error => rfl
        | ok pair =>
          simp only [Except.map, pure, Except.pure]
          cases checkPreludeShape pair.1 <;> cases checkFallbackRecursors pair.1 <;> rfl

private theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem preludeForWithStored_spec {t : RoleTable} {pre : Prelude md}
    {stored : List (CName md × BlockRecords md)}
    (h : preludeForWithStored t = .ok (pre, stored)) :
    preludeFor t = .ok pre ∧
      StoredStreamRead (readRecord (contextOf t pre.records [] pre.evidence pre.blobs))
        {} pre.records.toList pre.state pre.ix.decls stored := by
  refine ⟨by rw [← preludeForWithStored_map, h]; rfl, ?_⟩
  unfold preludeForWithStored at h
  obtain ⟨records, _, h⟩ := bind_ok h
  obtain ⟨extra, _, h⟩ := bind_ok h
  obtain ⟨blobs, _, h⟩ := bind_ok h
  obtain ⟨pair, hr, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  have he : pair = (pre, stored) := Except.ok.inj h
  subst pair
  unfold readPreludeWithStored at hr
  dsimp only at hr
  split at hr
  · rename_i st ds ks hread
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact readRecordsWithStored_spec hread
  · cases hr

end Ix.Kernel.Reader
