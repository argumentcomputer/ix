import Ix.HostAdmission.TheoremConsumer
import IxVM_A_Refinement.Assembly.ReadBare

/-! # Projection rewrites in a checked host stream

The host reads the artifact's own prelude. Its shape check excludes
generated declarations, so the table of generated projection levels starts
empty. The bare reader preserves it through every subsequent prefix.
-/

namespace Ix.HostAdmission

open Ix.Kernel Ix.Kernel.Admission Ix.Kernel.Reader Ix.RoleBinding
open IxVM.Refinement.Assembly

open private Ix.HostAdmission.runInput Ix.HostAdmission.unmap from Ix.HostAdmission.FamilyRecords

variable {artifact : Ixon.Env} {limits : Limits} {statement : Statement}

private theorem prelude_levels {t : RoleTable} {records : Array (Address × Ixon.Constant)}
    {blobs : Ingress.Blobs} {pre : Prelude .anon}
    (read : readPrelude t records #[] blobs = .ok pre)
    (shape : checkPreludeShape pre = .ok ()) :
    ∀ k : CName .anon, pre.state.projLevels[k]? = none := by
  unfold readPrelude at read
  dsimp only at read
  split at read
  case h_2 => cases read
  rename_i st ds hread
  cases read
  refine streamRead_projLevels_empty_of_no_generated (readRecords_spec hread) (by simp) ?_
  intro d hd
  have mem := List.mem_map_of_mem (f := Declaration.names) hd
  have names := checkPreludeShape_ok shape
  dsimp only at names
  rw [names] at mem
  obtain ⟨roles, _, eq⟩ := List.mem_map.mp mem
  unfold Declaration.isGenerated
  rw [← eq]
  cases roles <;> simp [Key.isAux]

private theorem run_levels (run : Run artifact limits) :
    ∀ k : CName .anon, run.prepared.pre.state.projLevels[k]? = none := by
  obtain ⟨input, prepared, eq⟩ := Ix.HostAdmission.runInput run
  rw [← eq]
  unfold Artifact.prepareRecords Artifact.prepareRecordsFor at prepared
  cases hb : artifact.roleBinding with
  | none => simp [hb] at prepared
  | some raw =>
    simp only [hb] at prepared
    obtain ⟨_, _, rest⟩ := bind_ok prepared
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨table, _, rest⟩ := bind_ok rest
    obtain ⟨constants, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨preRecords, _, rest⟩ := bind_ok rest
    obtain ⟨pre, read, rest⟩ := bind_ok rest
    obtain ⟨⟨⟩, shape, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    split at rest
    case isFalse => cases rest
    obtain ⟨⟨_, _⟩, _, ret⟩ := bind_ok rest
    cases ret
    exact prelude_levels (Ix.HostAdmission.unmap read) (Ix.HostAdmission.unmap shape)

private theorem prefix_levels {cx : Ctx .anon} {start stop : State .anon}
    {rows : Ingress.Constants} {ds stored}
    (prefixRead : StoredStreamRead (readRecordBare cx) start rows stop ds stored)
    (empty : ∀ k : CName .anon, start.projLevels[k]? = none) :
    ∀ k : CName .anon, stop.projLevels[k]? = none := by
  induction prefixRead with
  | nil => exact empty
  | cons read _ ih =>
    apply ih
    intro k
    rw [projLevels_commit_of_generated_zero _ (readRecordBare_generated_zero read)]
    exact empty k

/-- At any bare-reader prefix starting from the host's checked prelude,
the effective body is the raw expression. This covers both host routes. -/
theorem Checked.projRewrite_none (checked : Checked statement artifact limits)
    {cx : Ctx .anon} {rows : Ingress.Constants} {st : State .anon} {ds stored}
    (prefixRead : StoredStreamRead (readRecordBare cx) checked.run.prepared.pre.state
      rows st ds stored) (cv : CVal .anon) (raw : Ix.Kernel.Expr .anon) :
    projRewrite st cv raw = none :=
  projRewrite_eq_none (prefix_levels prefixRead (run_levels checked.run)) cv raw

/-- Every physical definition slot in the logical stream is checked with
its raw value. In particular the theorem case installs that exact proof. -/
theorem Checked.rawValues (V : Type u) [SetTheory V]
    (checked : Checked statement artifact limits) :
    let run := checked.run
    let p := run.prepared
    ∃ cs ev ds, decodeRecords limits p.records = .ok cs ∧
      LogicalFidelity V Address.admissionHash p.table p.pre (run.logicalRecords cs)
        p.blobs p.hints.lookup limits.fold run.logicalEnv ev ds ∧
      let cx := streamContext Address.admissionHash p.table p.pre (run.logicalRecords cs)
        p.blobs p.hints.lookup
      ∃ model : Cached.StrongModel V run.logicalEnv,
        ∀ owner c i d, (owner, c) ∈ run.logicalRecords cs → DefinitionAt c i d →
        ∃ decl name ty raw before after F,
          cx.memberKey (.member owner i) = .ok name ∧
          (definitionMemberReader cx owner c).read d.typ = .ok ty ∧
          (definitionMemberReader cx owner c).read d.value = .ok raw ∧
          (decl, none) ∈ ds.toList ∧
          checkDeclU .verified (fueledOps .verified F) ev before decl none = .ok after ∧
          let cv : CVal .anon := ⟨name, singletonLps d.lvls, ty⟩
          DefinitionDecl cv raw none d.kind decl ∧
          Cached.ValueInstalled model before after F cv raw none d.kind decl := by
  obtain ⟨_, _, _, _, cs, ev, ds, decoded, fidelity, _⟩ := checked.fidelity V
  obtain ⟨m, all⟩ := fidelity.values
  refine ⟨cs, ev, ds, decoded, fidelity, m, ?_⟩
  intro owner c i d mem pos
  obtain ⟨_, _, _, _, _, _, decl, _, _, name, ty, raw, before, after, F,
    _, pre, _, _, _, key, typ, value, inFold, step, _, _, form, installed⟩ :=
    all owner c i d mem pos
  rw [checked.projRewrite_none pre] at form installed
  exact ⟨decl, name, ty, raw, before, after, F, key, typ, value, inFold, step, form, installed⟩

/-- In an explicit singleton or member opening, the final theorem lookup
retains the proof that was read from the value slot. -/
theorem Checked.rawTheoremAt (V : Type u) [SetTheory V]
    (checked : Checked statement artifact limits)
    {subject owner : Address} {target c : Ixon.Constant} {i : Nat} {d : Ixon.Definition}
    (slot : TheoremSlot artifact limits subject target owner c i d) :
    let run := checked.run
    let p := run.prepared
    subject = Address.admissionHash (Ixon.serConstant target) ∧
    owner = Address.admissionHash (Ixon.serConstant c) ∧
    ∃ cs, decodeRecords limits p.records = .ok cs ∧
      (subject, target) ∈ cs ∧ (owner, c) ∈ run.logicalRecords cs ∧
      let cx := streamContext Address.admissionHash p.table p.pre (run.logicalRecords cs)
        p.blobs p.hints.lookup
      ∃ name declared raw ty,
        cx.memberKey (.member owner i) = .ok name ∧
        (definitionMemberReader cx owner c).read d.typ = .ok declared ∧
        (definitionMemberReader cx owner c).read d.value = .ok raw ∧
        run.logicalEnv.find? name = some (.thmInfo ⟨name, singletonLps d.lvls, ty⟩ raw) ∧
        TheoremAt V run.logicalEnv name (singletonLps d.lvls) declared raw := by
  obtain ⟨_, _, sh, oh, cs, _, _, decoded, here, logical, _, _, _, _, st, _, _,
    name, declared, raw, _, _, _, ty, _, _, pre, key, typ, value, _, _, _, _, _, _, _, _, _, _,
    _, found, meaning⟩ := checked.theoremAt V slot
  rw [checked.projRewrite_none pre] at found meaning
  exact ⟨sh, oh, cs, decoded, here, logical, name, declared, raw, ty, key, typ, value, found, meaning⟩

end Ix.HostAdmission

#guard_kernel_axioms Ix.HostAdmission.Checked.projRewrite_none [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.HostAdmission.Checked.rawValues [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.HostAdmission.Checked.rawTheoremAt [propext, Classical.choice, Quot.sound]
