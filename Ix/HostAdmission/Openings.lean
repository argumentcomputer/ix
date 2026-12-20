import Ix.HostAdmission.FileFrameProof
import Ix.HostAdmission.Singletons
import Ix.Cert.RecordTransfer

/-! # A selected file row and the effect of hints

An opening uses the constant section rows proved to occupy the original
file. The hint lookup affects reduction during checking. Changing it while
reading a fixed statement or proof slot cannot change that expression.
No claim is made that changing hints preserves the verdict.
-/

namespace Ix.HostAdmission

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission

variable {artifact : Ixon.Env} {limits : Limits} {statement : Statement}
  {file : ByteArray} {pins : RolePins} {checked : Checked statement artifact limits}
  {rows : Records} {a owner : Address} {target c : Ixon.Constant} {i : Nat} {d : Ixon.Definition}

open private Ix.HostAdmission.runInput Ix.HostAdmission.unmap from Ix.HostAdmission.FamilyRecords

/-- The file-prefix commitment ends before the hint section. -/
theorem FileFrame.check_change_hints (newHints : Std.HashMap Address Lean.ReducibilityHints)
    (root : Address) :
    FileFrame.check file { artifact with anonHints := newHints } root =
      FileFrame.check file artifact root := rfl

/-- Hints for the installed stream are computed from the loaded artifact's
hint map and the first authenticated decoding of the records. -/
theorem Checked.hints_source (checked : Checked statement artifact limits) :
    ∃ cs, decodeRecords limits (Ix.RoleBinding.Artifact.sortedRecords artifact) = .ok cs ∧
      checked.run.prepared.hints = Benchmarks.Kernel.CheckIxeStep.Hints.ofStore
        (cs.foldl (fun m row => m.insert row.1 row.2) {}) artifact.anonHints := by
  obtain ⟨input, ok, eq⟩ := Ix.HostAdmission.runInput checked.run
  rw [← eq]
  unfold Ix.RoleBinding.Artifact.prepareRecords Ix.RoleBinding.Artifact.prepareRecordsFor at ok
  cases hb : artifact.roleBinding with
  | none => simp [hb] at ok
  | some raw =>
    simp only [hb] at ok
    obtain ⟨_, _, rest⟩ := bind_ok ok
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨rows, decoded, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    obtain ⟨_, _, rest⟩ := bind_ok rest
    split at rest
    case isFalse => cases rest
    obtain ⟨⟨_, _⟩, _, ret⟩ := bind_ok rest
    cases ret
    exact ⟨rows, decodeWithin_decodeRecords (Ix.HostAdmission.unmap decoded), rfl⟩

private theorem row_decoded
    (perm : rows.Perm (artifact.consts.toList.map fun row => (row.1, row.2.rawBytes)))
    (opened : OpensRecord rows limits a c) : DecodedAt artifact limits a c := by
  obtain ⟨b, found, decoded⟩ := opened
  obtain ⟨⟨key, lc⟩, held, eq⟩ := List.mem_map.mp (perm.mem_iff.mp found)
  cases eq
  exact ⟨lc, Std.HashMap.mem_toList_iff_getElem?_eq_some.mp held, decoded⟩

private theorem row_slot
    (perm : rows.Perm (artifact.consts.toList.map fun row => (row.1, row.2.rawBytes)))
    (opening : TheoremOpening rows limits a target owner c i d) :
    TheoremSlot artifact limits a target owner c i d ∧ DefinitionAt c i d := by
  cases opening with
  | single opened info kind =>
    exact ⟨.single (row_decoded perm opened) info kind, .single info⟩
  | projected opened proj block info slot kind =>
    exact ⟨.projected (row_decoded perm opened) proj (row_decoded perm block) info slot kind,
      .member info slot⟩

theorem read_with_hints {t : RoleTable} {pre : Prelude .anon} {cs : Ingress.Constants}
    {blobs : Ingress.Blobs} {hash : ByteArray → Address} {e : Ixon.Expr} {result : CExpr .anon}
    {hint : ConstRef Address → Option ReducibilityHint} (slot : DefinitionAt c i d)
    (read : (definitionMemberReader (streamContext hash t pre cs blobs hint) owner c).read e =
      .ok result) (other : ConstRef Address → Option ReducibilityHint) :
    (definitionMemberReader (streamContext hash t pre cs blobs other) owner c).read e =
      .ok result := by
  have updated : streamContext hash t pre cs blobs other =
      { streamContext hash t pre cs blobs hint with hint := other } := rfl
  rw [updated]
  generalize streamContext hash t pre cs blobs hint = cx at read ⊢
  have agree : Ix.Cert.RecordTransfer.RefsLe c cx { cx with hint := other } := by
    constructor
    · intro x _ k h
      unfold Ctx.keyAt at h ⊢
      exact h
    · exact fun _ _ _ h => h
  have member : ∀ q, ({ cx with hint := other } : Ctx .anon).memberKey q = cx.memberKey q := by
    intro q
    unfold Ctx.memberKey Ctx.addressOf
    rfl
  cases slot with
  | single info =>
    simp only [definitionMemberReader, info, definitionReader, member] at read ⊢
    exact Ix.Cert.RecordTransfer.read_le agree _ _ _ read
  | member info =>
    simp only [definitionMemberReader, info, member] at read ⊢
    exact Ix.Cert.RecordTransfer.read_le agree _ _ _ read

/-- The complete, consecutive file rows support every theorem selection.
The selected raw type and proof are independent of reducibility hints.
The actual declaration check and final lookup use the artifact's own hints. -/
theorem FileFidelity.openings {V : Type u} [SetTheory V]
    (h : FileFidelity V file pins checked) :
    let run := checked.run
    let p := run.prepared
    file.extract 1 33 = statement.contentRoot.hash ∧
    ∃ blobs rows start stop, blobs.Perm artifact.blobs.toList ∧ rows.Perm p.records ∧
      FileFrame.Section file (33 + (FileFrame.fields artifact).size) blobs start ∧
      FileFrame.Section file start rows stop ∧
      ∀ a target owner c i d, TheoremOpening rows limits a target owner c i d →
        a = Address.admissionHash (Ixon.serConstant target) ∧
        owner = Address.admissionHash (Ixon.serConstant c) ∧
        (∃ off, FileFrame.RowAt file off a (Ixon.serConstant target)) ∧
        (∃ off, FileFrame.RowAt file off owner (Ixon.serConstant c)) ∧
        ∃ cs ev ds declared raw, decodeRecords limits p.records = .ok cs ∧
          TheoremReading V (streamContext Address.admissionHash p.table p.pre (run.logicalRecords cs)
            p.blobs p.hints.lookup) p.pre.state (run.logicalRecords cs) run.logicalEnv ev ds
            a target owner c i d ∧
          ∀ hint : ConstRef Address → Option ReducibilityHint,
            let cx := streamContext Address.admissionHash p.table p.pre (run.logicalRecords cs)
              p.blobs hint
            (definitionMemberReader cx owner c).read d.typ = .ok declared ∧
            (definitionMemberReader cx owner c).read d.value = .ok raw := by
  obtain ⟨_, _, _, root, _, blobs, rows, start, stop, bp, rp, bsec, rsec⟩ := h.framing
  refine ⟨root, blobs, rows, start, stop, bp, rp.trans h.admitted.2.2.1.rows.symm, bsec, rsec, ?_⟩
  intro a target owner c i d opened
  obtain ⟨slot, pos⟩ := row_slot rp opened
  obtain ⟨_, hash, ownerHash, atTarget, atOwner, cs, ev, ds, decoded, _, _, _, reading⟩ :=
    h.theoremAt slot
  have proof := reading
  obtain ⟨_, _, _, _, _, _, _, declared, raw, _, _, _, _, _, _, _, _, typ, value, _⟩ := reading
  exact ⟨hash, ownerHash, atTarget, atOwner, cs, ev, ds, declared, raw, decoded, proof,
    fun hint => ⟨read_with_hints pos typ hint, read_with_hints pos value hint⟩⟩

end Ix.HostAdmission

#guard_kernel_axioms Ix.HostAdmission.FileFidelity.openings [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.HostAdmission.Checked.hints_source [propext, Classical.choice, Quot.sound]
