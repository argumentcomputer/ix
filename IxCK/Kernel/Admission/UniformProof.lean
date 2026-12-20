import IxCK.Kernel.Admission.Uniform
import IxCK.Kernel.Admission.Theorems
import IxCK.Kernel.Admission.StoredRead
import IxCK.Kernel.Verify.Cached.StoredSound
import IxCK.Kernel.Verify.Frontend.PrepareStored

/-! # The authenticated uniform checker on the artifact's prelude -/

namespace Ix.Kernel.Admission

open Ix.Kernel.Reader
open Ix.Kernel.Frontend

universe u
variable {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
  {limits : Limits} {records : Records} {blobs : Ingress.Blobs}
  {hint : ConstRef Address → Option ReducibilityHint} {env : Env .anon}

private theorem unmap {α β γ : Type} {r : Except α β} {f : α → γ} {x : β}
    (h : r.mapError f = .ok x) : r = .ok x := by
  cases r <;> simp_all [Except.mapError]

theorem prepareUniformWith_reading {ev : Evidences .anon} {ds : Array (WithStored .anon)}
    (h : prepareUniformWith hash binding pre limits records blobs hint = .ok (ev, ds)) :
    WithinBatch limits records blobs ∧ UniqueKeys records blobs ∧ Authentic hash records blobs ∧
    ∃ t constants, BindingAdmitted hash binding t ∧ RecordsRead limits records constants ∧
      Hashed hash constants ∧ readUniform hash t pre constants blobs hint = .ok (ev, ds) := by
  unfold prepareUniformWith at h
  obtain ⟨_, hf, h⟩ := bind_ok h
  obtain ⟨_, hu, h⟩ := bind_ok h
  obtain ⟨_, ha, h⟩ := bind_ok h
  obtain ⟨t, ht, h⟩ := bind_ok h
  obtain ⟨constants, hd, hr⟩ := bind_ok h
  have auth := (authenticate_ok_iff _ _ _).mp (unmap ha)
  have read := (decodeRecords_ok_iff _ _ _).mp (decodeWithin_decodeRecords (unmap hd))
  exact ⟨(preflight_ok_iff _ _ _).mp (unmap hf), (uniqueKeys_ok_iff _ _).mp (unmap hu),
    auth, t, constants, (admitBinding_ok_iff _ _ _).mp (unmap ht), read, read.hashed auth.1, hr⟩

theorem readUniform_nonempty {t : RoleTable} {constants : Ingress.Constants}
    {batch : StoredBatch}
    (h : readUniform hash t pre constants blobs hint = .ok batch)
    {a : Address} {c : Ixon.Constant} (hm : (a, c) ∈ constants)
    {ms : Array Ixon.MutConst} (hc : c.info = .muts ms) : ms.isEmpty = false := by
  unfold readUniform at h
  split at h
  · cases h
  · rename_i hnone
    have hmiss : constants.findIdx? (fun (_, c) => emptyMutual c) = none := by
      cases he : constants.findIdx? (fun (_, c) => emptyMutual c) with
      | none => rfl
      | some i => exact (hnone i he).elim
    have hvalid := List.findIdx?_eq_none_iff.mp hmiss (a, c) hm
    simpa only [emptyMutual, hc] using hvalid

theorem readUniform_spec {t : RoleTable} {constants : Ingress.Constants}
    {ev : Evidences .anon} {ds : Array (WithStored .anon)}
    (h : readUniform hash t pre constants blobs hint = .ok (ev, ds)) :
    ∃ raw stored pinned, ∃ (preRead : Prelude .anon), ∃ (p i : StoredIndex .anon) (extra : List (Declaration .anon)),
      readStreamBareWithStored hash t pre constants blobs hint = .ok (ev, raw, stored) ∧
      readPreludeWithStored t pre.records pre.evidence pre.blobs = .ok (preRead, pinned) ∧
      ds.map Prod.fst = preparePrelude pre.ix raw ∧
      (∀ k b, (p : StoredIndex .anon)[k]? = some b ↔ (k, b) ∈ pinned) ∧
      (∀ k b, (i : StoredIndex .anon)[k]? = some b ↔ (k, b) ∈ stored) ∧
      (∀ d ∈ extra, d ∈ pre.ix.decls.toList) ∧
      ds.toList.Perm (raw.toList.map (attachStored i) ++ extra.map (attachStored p)) := by
  unfold readUniform at h
  split at h
  · cases h
  obtain ⟨⟨ev', raw, stored⟩, hr, h⟩ := bind_ok h
  obtain ⟨⟨preRead, pinned⟩, hpre, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · cases h
  · rename_i _ hprep
    cases h
    obtain ⟨p, i, extra, hp, hi, hextra, perm⟩ := preparePreludeWithStored_perm hprep
    exact ⟨raw, stored, pinned, preRead, p, i, extra, hr, unmap hpre, preparePreludeWithStored_map hprep,
      indexStored_spec hp, indexStored_spec hi, hextra, perm⟩

theorem checkUniformWith_run
    (h : checkUniformWith hash binding pre limits records blobs hint = .ok env) :
    ∃ ev ds, prepareUniformWith hash binding pre limits records blobs hint = .ok (ev, ds) ∧
      Cached.checkDeclsStored .verified .strict ev ds limits.fold = .ok env := by
  unfold checkUniformWith at h
  obtain ⟨⟨ev, ds⟩, hp, hc⟩ := bind_ok h
  exact ⟨ev, ds, hp, unmap hc⟩

theorem checkUniformWith_authentic
    (h : checkUniformWith hash binding pre limits records blobs hint = .ok env) :
    Authentic hash records blobs ∧ hash binding.bytes = binding.address := by
  obtain ⟨_, _, hp, _⟩ := checkUniformWith_run h
  obtain ⟨_, _, ha, _, _, ht, _⟩ := prepareUniformWith_reading hp
  exact ⟨ha, ht.authentic⟩

theorem checkUniformWith_strongModel (V : Type u) [SetTheory V]
    (h : checkUniformWith hash binding pre limits records blobs hint = .ok env) :
    Nonempty (Cached.StrongModel V env) := by
  obtain ⟨_, _, _, hc⟩ := checkUniformWith_run h
  obtain ⟨⟨mp, _⟩, _⟩ := (Cached.checkDeclsStored_sound V rfl hc).1
  exact ⟨⟨mp⟩⟩

theorem checkUniformWith_no_proof_of_False (V : Type u) [SetTheory V]
    (h : checkUniformWith hash binding pre limits records blobs hint = .ok env) :
    ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (roleKey .false) [] → False := by
  obtain ⟨m⟩ := checkUniformWith_strongModel V h
  exact Model.no_constant_of_False m.internal

end Ix.Kernel.Admission
