import IxCK.Kernel.Admission.PrepareStored
import IxCK.Kernel.Admission.StoredRead
import IxCK.Kernel.Verify.Frontend.PrepareStored
import IxCK.Kernel.Ixon.PreludeStoredSpec

/-! # Provenance of the paired declarations after prelude selection -/

namespace Ix.Kernel.Admission

open Ix.Kernel (ConstRef Evidences Key BlockRecords Declaration ReducibilityHint RoleTable)
open Ix.Kernel.Reader
open Ix.Kernel.Frontend

/-- Erasing the records preserves the exact declaration order. Every input declaration
keeps its input lookup, and each lookup resolves precisely the records of that reading.
Only the additional declarations use the committed prelude's records. -/
theorem prepareStoredStream_spec {hash : ByteArray → Address} {t : RoleTable}
    {constants : List (Address × Ixon.Constant)} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option ReducibilityHint}
    {ev : Evidences .anon} {out : Array (WithStored .anon)}
    (h : prepareStoredStream hash t constants blobs hint = .ok (ev, out)) :
    ∃ pre pinned ds input, ∃ (p i : StoredIndex .anon) (extra : List (Declaration .anon)),
      preludeForWithStored t = .ok (pre, pinned) ∧
      readStreamBareWithStored hash t pre constants blobs hint = .ok (ev, ds, input) ∧
      preludeFor t = .ok pre ∧ readStreamBare hash t pre constants blobs hint = .ok (ev, ds) ∧
      out.map Prod.fst = preparePrelude pre.ix ds ∧
      (∀ k b, p[k]? = some b ↔ (k, b) ∈ pinned) ∧
      (∀ k b, i[k]? = some b ↔ (k, b) ∈ input) ∧
      (∀ d ∈ extra, d ∈ pre.ix.decls.toList) ∧
      out.toList.Perm (ds.toList.map (attachStored i) ++ extra.map (attachStored p)) := by
  unfold prepareStoredStream at h
  split at h
  · cases h
  rename_i pre pinned hp
  split at h
  · cases h
  rename_i ev' ds input hi
  split at h
  · cases h
  rename_i pairs hprep
  cases h
  obtain ⟨p, i, extra, hpin, hin, hextra, perm⟩ := preparePreludeWithStored_perm hprep
  refine ⟨pre, pinned, ds, input, p, i, extra, hp, hi, (preludeForWithStored_spec hp).1, ?_,
    preparePreludeWithStored_map hprep, indexStored_spec hpin, indexStored_spec hin, hextra, perm⟩
  rw [← readStreamBareWithStored_map, hi]
  rfl

end Ix.Kernel.Admission
