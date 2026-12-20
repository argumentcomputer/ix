import Ix.RoleBinding.ArtifactOrderTheorems

/-! # Coverage of whole-artifact admission

The default order is chosen from the canonical decoding of the sorted raw
records. Replaying that order through the explicit-order preparation yields
the very same input, including its original bytes and decoded constants.
-/

namespace Ix.RoleBinding.Artifact

open Ix.Kernel Ix.Kernel.Admission Ix.CompileCert.Loop

variable {artifact : Ixon.Env} {limits : Limits} {input : PreparedRecords} {p : Prepared}

/-- Input to the first decoding, before the dependency order is selected. -/
def sortedRecords (artifact : Ixon.Env) : Records :=
  ((artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
    (fun x y => x.1.cmpBytes y.1 == .lt)).toList

private theorem unmapError {ε ε' α : Type} {x : Except ε α} {f : ε → ε'} {v : α}
    (h : x.mapError f = .ok v) : x = .ok v := by
  cases x with
  | error => cases h
  | ok => simpa only [Except.mapError, Except.ok.injEq] using h

private theorem ok_bind {ε α β : Type} (v : α) (f : α → Except ε β) :
    (Except.ok v >>= f) = f v := rfl

theorem prepareRecords_wholeEnv (accepted : prepareRecords artifact limits = .ok input) :
    (∃ raw, artifact.roleBinding = some raw ∧
      input.prepared.binding = ⟨raw.address, raw.bytes⟩) ∧
    admitBinding Address.admissionHash input.prepared.binding = .ok input.prepared.table ∧
    input.prepared.blobs =
      (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList ∧
    ∃ original, decodeRecords limits (sortedRecords artifact) = .ok original ∧
      admitLevels original = .ok () ∧
      prepareRecordsAt artifact limits
        (Ixon.CheckOrder.wholeEnv input.prepared.table input.prepared.pre original.toArray) =
          .ok input := by
  unfold prepareRecords prepareRecordsFor at accepted
  cases hb : artifact.roleBinding with
  | none => simp [hb] at accepted
  | some raw =>
    simp only [hb] at accepted
    obtain ⟨_, flight, h⟩ := except_bind_ok.mp accepted
    obtain ⟨_, unique, h⟩ := except_bind_ok.mp h
    obtain ⟨_, auth, h⟩ := except_bind_ok.mp h
    obtain ⟨table, admitted, h⟩ := except_bind_ok.mp h
    obtain ⟨constants, decoded, h⟩ := except_bind_ok.mp h
    obtain ⟨⟨⟩, levels, h⟩ := except_bind_ok.mp h
    obtain ⟨_, bindings, h⟩ := except_bind_ok.mp h
    obtain ⟨_, preRecords, h⟩ := except_bind_ok.mp h
    obtain ⟨pre, preRead, h⟩ := except_bind_ok.mp h
    obtain ⟨_, shape, h⟩ := except_bind_ok.mp h
    obtain ⟨_, fallback, h⟩ := except_bind_ok.mp h
    obtain ⟨_, pins, h⟩ := except_bind_ok.mp h
    have replay : prepareRecordsAt artifact limits
        (Ixon.CheckOrder.wholeEnv table pre constants.toArray) = .ok input := by
      unfold prepareRecordsAt prepareRecordsFor
      simp only [hb, flight, unique, auth, admitted, decoded, levels, bindings, preRecords,
        preRead, shape, fallback, pins, ok_bind]
      exact h
    split at h
    · obtain ⟨⟨records, rows⟩, _, returned⟩ := except_bind_ok.mp h
      cases returned
      exact ⟨⟨raw, rfl, rfl⟩, unmapError admitted, rfl, constants,
        decodeWithin_decodeRecords (unmapError decoded), unmapError levels, replay⟩
    · cases h

/-- All selected keys and bytes in the actual default order, with the
binding, role table and blobs read from the same artifact. -/
structure WholeCoverage (artifact : Ixon.Env) (limits : Limits) (p : Prepared) : Prop where
  binding : ∃ raw, artifact.roleBinding = some raw ∧ p.binding = ⟨raw.address, raw.bytes⟩
  admitted : admitBinding Address.admissionHash p.binding = .ok p.table
  blobs : p.blobs = (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList
  order : ∃ original, decodeRecords limits (sortedRecords artifact) = .ok original ∧
    CompleteOrder artifact (Ixon.CheckOrder.wholeEnv p.table p.pre original.toArray) p.records

theorem WholeCoverage.rows (h : WholeCoverage artifact limits p) :
    p.records.Perm (artifact.consts.toList.map fun (a, c) => (a, c.rawBytes)) := by
  obtain ⟨_, _, hc⟩ := h.order
  exact hc.rows

theorem WholeCoverage.unique (h : WholeCoverage artifact limits p) :
    (p.records.map Prod.fst).Nodup := by
  obtain ⟨_, _, hc⟩ := h.order
  rw [hc.keys]
  exact hc.unique

theorem WholeCoverage.mem_iff (h : WholeCoverage artifact limits p) {a : Address} {bytes : ByteArray} :
    (a, bytes) ∈ p.records ↔ (artifact.consts[a]?).map Ixon.LazyConstant.rawBytes = some bytes := by
  rw [h.rows.mem_iff]
  simp only [List.mem_map, Prod.exists, Prod.mk.injEq, Option.map_eq_some_iff]
  constructor
  · rintro ⟨key, value, present, rfl, rfl⟩
    exact ⟨value, Std.HashMap.mem_toList_iff_getElem?_eq_some.mp present, rfl⟩
  · rintro ⟨value, found, rfl⟩
    exact ⟨a, value, Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl, rfl⟩

/-- Every value under a map key contributes its exact raw bytes, including
keys that have no exported name. -/
theorem WholeCoverage.at_key (h : WholeCoverage artifact limits p)
    {a : Address} {raw : Ixon.LazyConstant} (found : artifact.consts[a]? = some raw) :
    (a, raw.rawBytes) ∈ p.records := by
  apply h.mem_iff.mpr
  rw [found]
  rfl

theorem WholeCoverage.keys (h : WholeCoverage artifact limits p) :
    (p.records.map Prod.fst).Perm artifact.consts.keys := by
  simpa only [List.map_map, Function.comp_def, Std.HashMap.map_fst_toList_eq_keys] using
    h.rows.map Prod.fst

theorem prepareRecords_complete (accepted : prepareRecords artifact limits = .ok input) :
    WholeCoverage artifact limits input.prepared ∧
    decodeRecords limits input.prepared.records = .ok input.constants := by
  obtain ⟨binding, admitted, blobs, original, decoded, _, replay⟩ := prepareRecords_wholeEnv accepted
  exact ⟨⟨binding, admitted, blobs, original, decoded, prepareRecordsAt_complete replay⟩,
    prepareRecordsAt_reading replay⟩

theorem prepare_complete (accepted : prepare artifact limits = .ok p) :
    WholeCoverage artifact limits p := by
  unfold prepare prepareFor at accepted
  obtain ⟨input, first, rest⟩ := except_bind_ok.mp accepted
  obtain ⟨⟨_, _⟩, _, rest⟩ := except_bind_ok.mp rest
  obtain ⟨⟨⟩, _, returned⟩ := except_bind_ok.mp rest
  cases returned
  exact (prepareRecords_complete first).1

theorem prepareTiered_complete (accepted : prepareTiered artifact limits = .ok p) :
    WholeCoverage artifact limits p := by
  unfold prepareTiered prepareTieredFor at accepted
  obtain ⟨input, first, rest⟩ := except_bind_ok.mp accepted
  have inputOk : prepareRecords artifact limits = .ok input := unmapError first
  dsimp only at rest
  generalize partitionTier input.constants = parts at rest
  obtain ⟨logical, tier⟩ := parts
  split at rest
  case isFalse => cases rest
  split at rest
  · cases rest
  · obtain ⟨⟨_, _⟩, _, rest⟩ := except_bind_ok.mp rest
    obtain ⟨⟨⟩, _, returned⟩ := except_bind_ok.mp rest
    cases returned
    exact (prepareRecords_complete inputOk).1

theorem Receipt.complete (receipt : Receipt artifact limits) :
    WholeCoverage artifact limits receipt.prepared :=
  prepare_complete receipt.preparedFrom

theorem TierReceipt.complete (receipt : TierReceipt artifact limits) :
    WholeCoverage artifact limits receipt.prepared :=
  prepareTiered_complete receipt.preparedFrom

end Ix.RoleBinding.Artifact
