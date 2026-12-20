import Ix.HostAdmission.Theorems
import Ix.RoleBinding.ArtifactCoverage
import IxCK.Kernel.Ixon.ReaderSpec

/-! # Inductive families of a host receipt

The prelude is selected from the artifact's decoded records. Its reader
rejects mixed inductive and definition blocks, so none of its inductive
families can be removed by the tier partition.
-/

namespace Ix.HostAdmission

open Ix.Kernel Ix.Kernel.Admission Ix.Kernel.Reader Ix.RoleBinding Ix.CompileCert.Loop

variable {artifact : Ixon.Env} {limits : Limits}

/-- The logical entry checks all records. The tiered entry partitions only
after decoding and authenticating the entire input. -/
def Run.logicalRecords (run : Run artifact limits) (cs : Ingress.Constants) : Ingress.Constants :=
  match run with
  | .logical _ => cs
  | .tiered _ => (partitionTier cs).1

private abbrev Rows := Array (Address × Ixon.Constant)

private def Selected (store : Store) (s : Array Address × Rows) : Prop :=
  ∀ row ∈ s.2, store row.1 = some row.2

private theorem selected_records {t : RoleTable} {s : Store} {groups : List (List Role)} {rows : Rows}
    (h : Ix.RoleBinding.preludeRecords t s groups = .ok rows) :
    ∀ row ∈ rows, s row.1 = some row.2 := by
  unfold Ix.RoleBinding.preludeRecords at h
  obtain ⟨out, loop, ret⟩ := except_bind_ok.mp h
  obtain rfl := except_pure_ok ret
  change Selected s out
  refine forIn_inv (fun _ => Selected s) _ groups ?_ groups [] _ _ rfl (by simp [Selected]) loop
  intro _ group _ st r _ init step
  obtain ⟨next, inner, ret⟩ := except_bind_ok.mp step
  refine ⟨next, (except_pure_ok ret).symm, ?_⟩
  refine forIn_inv (fun _ => Selected s) _ group ?_ group [] _ _ rfl init inner
  intro _ role _ st r _ init step
  split at step
  case h_2 => cases step
  split at step
  case h_2 => cases step
  split at step
  case h_2 => cases step
  obtain ⟨next, inner, ret⟩ := except_bind_ok.mp step
  refine ⟨next, (except_pure_ok ret).symm, ?_⟩
  refine forIn_inv_array (fun _ => Selected s) _ _ ?_ init inner
  intro _ a _ st r _ init step
  dsimp only at step
  split at step
  · cases step
    exact ⟨st, rfl, init⟩
  split at step
  case h_2 => cases step
  rename_i v hv
  cases step
  refine ⟨_, rfl, ?_⟩
  intro row mem
  rcases Array.mem_push.mp mem with old | rfl
  · exact init _ old
  · exact hv

/-- The artifact map overwrites and the reader keeps the first occurrence.
Both maps can only return rows drawn from their inputs. -/
private theorem fold_origin {rows : Ingress.Constants} {m : Ixon.CheckOrder.RecordStore}
    {a : Address} {c : Ixon.Constant}
    {f : Ixon.CheckOrder.RecordStore → Address × Ixon.Constant → Ixon.CheckOrder.RecordStore}
    (step : ∀ acc p, f acc p = acc ∨ f acc p = acc.insert p.1 p.2)
    (h : (rows.foldl f m)[a]? = some c) :
    m[a]? = some c ∨ (a, c) ∈ rows := by
  induction rows generalizing m with
  | nil => exact .inl h
  | cons p rows ih =>
    rcases ih h with old | later
    · rcases step m p with keep | put
      · exact .inl (keep ▸ old)
      rw [put, Std.HashMap.getElem?_insert] at old
      split at old
      · rename_i same
        exact .inr (List.mem_cons.mpr (.inl (Prod.ext (eq_of_beq same).symm (Option.some.inj old).symm)))
      exact .inl old
    · exact .inr (List.mem_cons_of_mem _ later)

private theorem unmap {ε ε' α : Type} {x : Except ε α} {f : ε → ε'} {v : α}
    (h : x.mapError f = .ok v) : x = .ok v := by
  cases x <;> cases h
  rfl

private theorem runInput (run : Run artifact limits) :
    ∃ input, Artifact.prepareRecords artifact limits = .ok input ∧ input.prepared = run.prepared := by
  cases run with
  | logical receipt =>
    have h := receipt.preparedFrom
    unfold Artifact.prepare Artifact.prepareFor at h
    obtain ⟨input, first, rest⟩ := except_bind_ok.mp h
    obtain ⟨⟨_, _⟩, _, rest⟩ := except_bind_ok.mp rest
    obtain ⟨⟨⟩, _, ret⟩ := except_bind_ok.mp rest
    exact ⟨input, first, except_pure_ok ret⟩
  | tiered receipt =>
    have h := receipt.preparedFrom
    unfold Artifact.prepareTiered Artifact.prepareTieredFor at h
    obtain ⟨input, first, rest⟩ := except_bind_ok.mp h
    refine ⟨input, unmap first, ?_⟩
    dsimp only at rest
    generalize partitionTier input.constants = parts at rest
    obtain ⟨logical, tier⟩ := parts
    split at rest
    case isFalse => cases rest
    split at rest
    · cases rest
    obtain ⟨⟨_, _⟩, _, rest⟩ := except_bind_ok.mp rest
    obtain ⟨⟨⟩, _, ret⟩ := except_bind_ok.mp rest
    exact except_pure_ok ret

private theorem preludeSource {order : Array Address} {input : Artifact.PreparedRecords}
    (ok : Artifact.prepareRecordsAt artifact limits order = .ok input)
    {a : Address} {c : Ixon.Constant}
    (mem : (a, c) ∈ input.prepared.pre.records ++ input.prepared.pre.evidence) :
    (a, c) ∈ input.constants ∧ ∃ cx st r, readRecord (md := .anon) cx st a c = .ok r := by
  obtain ⟨size, original, decoded, mat⟩ := Artifact.prepareRecordsAt_order ok
  unfold Artifact.prepareRecordsAt Artifact.prepareRecordsFor at ok
  cases raw : artifact.roleBinding with
  | none => simp [raw] at ok
  | some binding =>
    simp only [raw] at ok
    obtain ⟨_, _, rest⟩ := except_bind_ok.mp ok
    obtain ⟨_, _, rest⟩ := except_bind_ok.mp rest
    obtain ⟨_, _, rest⟩ := except_bind_ok.mp rest
    obtain ⟨table, _, rest⟩ := except_bind_ok.mp rest
    obtain ⟨constants, hd, rest⟩ := except_bind_ok.mp rest
    obtain ⟨_, _, rest⟩ := except_bind_ok.mp rest
    obtain ⟨_, _, rest⟩ := except_bind_ok.mp rest
    obtain ⟨preRecords, hs, rest⟩ := except_bind_ok.mp rest
    obtain ⟨pre, hp, rest⟩ := except_bind_ok.mp rest
    obtain ⟨_, _, rest⟩ := except_bind_ok.mp rest
    obtain ⟨_, _, rest⟩ := except_bind_ok.mp rest
    obtain ⟨_, _, rest⟩ := except_bind_ok.mp rest
    split at rest
    case isFalse => cases rest
    obtain ⟨⟨_, _⟩, _, ret⟩ := except_bind_ok.mp rest
    cases ret
    cases Except.ok.inj ((decodeWithin_decodeRecords (unmap hd)).symm.trans decoded)
    have read := unmap hp
    unfold readPrelude at read
    dsimp only at read
    split at read
    case h_2 => cases read
    rename_i st ds hread
    cases read
    simp only [Array.append_empty] at mem
    have stored := selected_records (unmap hs) (a, c) mem
    obtain ⟨s, r, hr, _⟩ := (readRecords_spec hread).mem (Array.mem_toList_iff.mpr mem)
    refine ⟨?_, _, s, r, hr⟩
    have present : (a, c) ∈ original := by
      rcases fold_origin (fun _ _ => .inr rfl) stored with empty | found
      · simp at empty
      · exact found
    have key : a ∈ original.map Prod.fst := List.mem_map.mpr ⟨_, present, rfl⟩
    rw [← ((decodeRecords_ok_iff ..).mp (decodeWithin_decodeRecords (unmap hd))).keys] at key
    obtain ⟨⟨b, bytes⟩, hrow, rfl⟩ := List.mem_map.mp key
    obtain ⟨⟨b', lc⟩, before, pair⟩ :=
      Array.mem_map.mp (Ix.CompileCert.Canon.mem_qsort.mp (Array.mem_toList_iff.mp hrow))
    cases pair
    have inOrder : b' ∈ order.toList := by
      rw [← mat.recordKeys]
      exact List.mem_map.mpr ⟨_, (mat.complete size).mem_iff.mpr (List.mem_map.mpr
        ⟨(b', lc), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr
          (Std.HashMap.mem_toArray_iff_getElem?_eq_some.mp before), rfl⟩), rfl⟩
    rw [← mat.constantKeys] at inOrder
    obtain ⟨⟨k, v⟩, hv, rfl⟩ := List.mem_map.mp inOrder
    cases Option.some.inj ((mat.decoded _ hv).symm.trans stored)
    exact hv

private theorem tierLogical {cs : Ingress.Constants} {a : Address} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst} (mem : (a, c) ∈ cs) (info : c.info = .muts ms)
    (safe : isTierInfo c.info = false) : (a, c) ∈ (partitionTier cs).1 := by
  unfold partitionTier
  dsimp only [Id.run, bind, pure]
  generalize forIn (m := Id) cs _ _ = owners
  have item : ∃ j, ((a, c), j) ∈ cs.zipIdx := by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨j, List.mem_zipIdx_iff_getElem?.mpr hj⟩
  generalize cs.zipIdx = xs at item ⊢
  generalize (#[], #[]) = acc
  suffices (a, c) ∈ acc.1 ∨ (∃ j, ((a, c), j) ∈ xs) → _ from this (.inr item)
  clear item
  induction xs generalizing acc with
  | nil => simp [pure]
  | cons x xs ih =>
    rw [List.forIn_cons]
    obtain ⟨⟨b, d⟩, i⟩ := x
    dsimp only
    split
    · rename_i tier
      intro hi
      apply ih (acc.1, acc.2.push (i, b, d))
      rcases hi with h | ⟨j, hj⟩
      · exact .inl h
      rcases List.mem_cons.mp hj with eq | later
      · cases eq
        rw [safe, info] at tier
        cases tier
      · exact .inr ⟨j, later⟩
    · intro hi
      apply ih (acc.1.push (b, d), acc.2)
      rcases hi with h | ⟨j, hj⟩
      · exact .inl (Array.mem_push.mpr (.inl h))
      rcases List.mem_cons.mp hj with eq | later
      · cases eq
        exact .inl (Array.mem_push.mpr (.inr rfl))
      · exact .inr ⟨j, later⟩

variable {cs : Ingress.Constants} {block : Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}

theorem Run.familyRecords (run : Run artifact limits)
    (hd : decodeRecords limits run.prepared.records = .ok cs)
    (mem : (block, c) ∈ run.prepared.pre.records ++ run.prepared.pre.evidence)
    (info : c.info = .muts ms) (inds : ms.any (fun | .indc _ => true | _ => false) = true) :
    (block, c) ∈ run.logicalRecords cs := by
  obtain ⟨input, hi, prep⟩ := runInput run
  obtain ⟨_, _, _, _, _, _, order⟩ := Artifact.prepareRecords_wholeEnv hi
  rw [← prep] at hd mem
  cases Except.ok.inj ((Artifact.prepareRecordsAt_reading order).symm.trans hd)
  obtain ⟨present, cx, st, r, read⟩ := preludeSource order mem
  cases run with
  | logical => exact present
  | tiered =>
    apply tierLogical present info
    simp only [readRecord, info] at read
    split at read
    case isFalse h => exact (h inds).elim
    split at read
    · cases read
    rename_i noDefs
    simp only [info, isTierInfo]
    apply Bool.eq_false_iff.mpr
    intro tier
    obtain ⟨m, hm, h⟩ := Array.any_eq_true'.mp tier
    cases m with
    | defn d => exact noDefs (Array.any_eq_true'.mpr ⟨_, hm, rfl⟩)
    | _ => cases h

private theorem recordMap_mem {rows : Rows} (h : (recordMap rows)[block]? = some c) :
    (block, c) ∈ rows := by
  unfold recordMap at h
  rw [← Array.foldl_toList] at h
  apply Array.mem_toList_iff.mp
  have origin := fold_origin (f := fun acc p => if acc.contains p.1 then acc else acc.insert p.1 p.2)
    (by intro acc p; split <;> simp) h
  simpa using origin

/-- Even a family found by fallback lookup has its own logical input record. -/
theorem Run.familyStored (run : Run artifact limits)
    (hd : decodeRecords limits run.prepared.records = .ok cs)
    (stored : (streamContext Address.admissionHash run.prepared.table run.prepared.pre
      (run.logicalRecords cs) run.prepared.blobs run.prepared.hints.lookup).store block = some c)
    (info : c.info = .muts ms) (inds : ms.any (fun | .indc _ => true | _ => false) = true) :
    (block, c) ∈ run.logicalRecords cs := by
  change ((recordMap (run.logicalRecords cs).toArray)[block]? <|>
    ((recordMap (run.prepared.pre.records ++ run.prepared.pre.evidence))[block]? <|> none)) = some c at stored
  cases hs : (recordMap (run.logicalRecords cs).toArray)[block]? with
  | some v =>
    rw [hs] at stored
    cases stored
    exact List.mem_toArray.mp (recordMap_mem hs)
  | none =>
    rw [hs] at stored
    exact run.familyRecords hd (recordMap_mem (by simpa using stored)) info inds

end Ix.HostAdmission
