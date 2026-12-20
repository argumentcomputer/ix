import Ix.HostAdmission.FileFrame
import Ix.HostAdmission.Pins
import Ix.HostAdmission.TheoremConsumer

/-! # Exact input spans for admitted host statements

The length and address headers determine consecutive file spans. The
coverage proof preserves the original row bytes, including records that
have no exported name or produce no declaration.
-/

namespace Ix.HostAdmission.FileFrame

open Ix.Kernel.Admission

/-- A complete in-bounds file segment. -/
def Span (file : ByteArray) (off : Nat) (bytes : ByteArray) : Prop :=
  off + bytes.size ≤ file.size ∧ file.extract off (off + bytes.size) = bytes

/-- The header and the immediately following payload at a section entry. -/
def RowAt (file : ByteArray) (off : Nat) (addr : Address) (body : ByteArray) : Prop :=
  let hdr := rowHeader addr body.size
  addr.hash.size = 32 ∧ body.size < UInt64.size ∧
    Span file off hdr ∧ Span file (off + hdr.size) body

inductive Rows (file : ByteArray) : Nat → Records → Nat → Prop where
  | nil (off : Nat) : Rows file off [] off
  | cons {off stop addr body rows} (here : RowAt file off addr body)
      (rest : Rows file (off + (rowHeader addr body.size).size + body.size) rows stop) :
      Rows file off ((addr, body) :: rows) stop

def Section (file : ByteArray) (off : Nat) (rows : Records) (stop : Nat) : Prop :=
  rows.length < UInt64.size ∧ Span file off (countBytes rows.length) ∧
    Rows file (off + (countBytes rows.length).size) rows stop

/-- The file contains the admitted tag, root, main, assumptions and role
binding followed immediately by the complete blob and constant sections. -/
def Covers (file : ByteArray) (artifact : Ixon.Env) (root : Address) : Prop :=
  (tag artifact).size = 1 ∧ Span file 0 (tag artifact) ∧
  root.hash.size = 32 ∧ file.extract 1 33 = root.hash ∧
  Span file 33 (fields artifact) ∧
  ∃ blobs rows offset stop,
    blobs.Perm artifact.blobs.toList ∧
    rows.Perm (artifact.consts.toList.map fun row => (row.1, row.2.rawBytes)) ∧
    Section file (33 + (fields artifact).size) blobs offset ∧ Section file offset rows stop

variable {file : ByteArray} {artifact : Ixon.Env} {root : Address}
  {off stop : Nat} {rows : Records} {a : Address} {body : ByteArray}

private theorem span {bytes : ByteArray} (ok : atOffset file off bytes = true) :
    Span file off bytes := by
  obtain ⟨fits, same⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true fits, ?_⟩
  generalize file.extract off (off + bytes.size) = part at same ⊢
  cases part
  cases bytes
  exact congrArg ByteArray.mk (eq_of_beq same)

private theorem scan_ok {α : Type} {f : α → ByteArray} {xs : List (Address × α)}
    (h : scan file f off xs = some stop) :
    Rows file off (xs.map fun x => (x.1, f x.2)) stop := by
  induction xs generalizing off with
  | nil =>
    cases h
    exact .nil _
  | cons pair xs ih =>
    obtain ⟨addr, val⟩ := pair
    rw [scan] at h
    split at h
    · rename_i ok
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
      exact .cons ⟨ok.1.1.1, ok.1.1.2, span ok.1.2, span ok.2⟩ (ih h)
    · cases h

private theorem section_ok {α : Type} {f : α → ByteArray} {xs : List (Address × α)}
    (h : sectionEnd file f off xs = some stop) :
    ∃ rows : Records, rows.Perm (xs.map fun x => (x.1, f x.2)) ∧ Section file off rows stop := by
  unfold sectionEnd at h
  dsimp only at h
  split at h
  · rename_i ok
    have perm : (sorted xs).Perm xs := List.mergeSort_perm _ _
    refine ⟨_, perm.map (fun x => (x.1, f x.2)), ?_⟩
    unfold Section
    rw [List.length_map, perm.length_eq]
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1,
      span (Bool.and_eq_true_iff.mp ok).2, scan_ok h⟩
  · cases h

theorem check_covers (h : check file artifact root = true) : Covers file artifact root := by
  unfold check at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨width, start⟩, header⟩, main⟩, rest⟩ := h
  have one : (tag artifact).size = 1 := by
    unfold tag Ixon.Env.envelopeVersion
    split <;> rfl
  have hash := (span header).2
  rw [width] at hash
  refine ⟨one, span start, width, hash, span main, ?_⟩
  split at rest
  · cases rest
  rename_i offset blobsOk
  obtain ⟨stop, rowsOk⟩ := Option.isSome_iff_exists.mp rest
  obtain ⟨blobs, bp, first⟩ := section_ok blobsOk
  obtain ⟨rows, rp, second⟩ := section_ok rowsOk
  refine ⟨blobs, rows, offset, stop, ?_, rp, first, second⟩
  simpa using bp

theorem Rows.rowAt (h : Rows file off rows stop) (mem : (a, body) ∈ rows) :
    ∃ pos, RowAt file pos a body := by
  induction h with
  | nil => cases mem
  | cons first _ ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      exact ⟨_, first⟩
    · exact ih tail

theorem Covers.record (h : Covers file artifact root) {lc : Ixon.LazyConstant}
    (selected : artifact.consts[a]? = some lc) : ∃ pos, RowAt file pos a lc.rawBytes := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, perm, _, _, _, exactRows⟩ := h
  exact exactRows.rowAt (perm.mem_iff.mpr (List.mem_map.mpr
    ⟨(a, lc), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr selected, rfl⟩))

theorem Covers.blob (h : Covers file artifact root)
    (selected : artifact.blobs[a]? = some body) : ∃ pos, RowAt file pos a body := by
  obtain ⟨_, _, _, _, _, _, _, _, _, perm, _, ⟨_, _, exactRows⟩, _⟩ := h
  exact exactRows.rowAt (perm.mem_iff.mpr (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr selected))

end Ix.HostAdmission.FileFrame

#guard_kernel_axioms Ix.HostAdmission.FileFrame.check_covers [propext, Classical.choice, Quot.sound]

namespace Ix.HostAdmission

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission

variable {artifact : Ixon.Env} {statement : Statement} {limits : Limits}
    {file : ByteArray} {pins : RolePins} {checked : Checked statement artifact limits}

/-- Both fields describe one admission. In particular, the root in the
original file is the root computed by the checked host statement. -/
structure FileFidelity (V : Type u) [SetTheory V] (file : ByteArray) (pins : RolePins)
    (checked : Checked statement artifact limits) : Prop where
  framing : FileFrame.Covers file artifact statement.contentRoot
  admitted : PinnedFidelity V pins checked

variable {V : Type u} [SetTheory V] {subject owner : Address} {target c : Ixon.Constant}
    {i : Nat} {d : Ixon.Definition}

theorem FileFidelity.record (h : FileFidelity V file pins checked)
    (selected : DecodedAt artifact limits subject target) :
    ∃ off, FileFrame.RowAt file off subject (Ixon.serConstant target) := by
  obtain ⟨lc, found, decoded⟩ := selected
  have encoded := ((Ixon.Verify.Canonical.deConstant_reads_iff ..).mp decoded).encoded
  rw [encoded]
  exact h.framing.record found

/-- The actual bytes at the requested address and its owner coincide with
the two canonical openings used by the checked declaration and its proof. -/
theorem FileFidelity.theoremAt (h : FileFidelity V file pins checked)
    (slot : TheoremSlot artifact limits subject target owner c i d) :
    let run := checked.run
    let p := run.prepared
    file.extract 1 33 = statement.contentRoot.hash ∧
    subject = Address.admissionHash (Ixon.serConstant target) ∧
    owner = Address.admissionHash (Ixon.serConstant c) ∧
    (∃ pos, FileFrame.RowAt file pos subject (Ixon.serConstant target)) ∧
    (∃ pos, FileFrame.RowAt file pos owner (Ixon.serConstant c)) ∧
    ∃ cs ev ds, decodeRecords limits p.records = .ok cs ∧
      (subject, target) ∈ cs ∧ (owner, c) ∈ run.logicalRecords cs ∧
      LogicalFidelity V Address.admissionHash p.table p.pre (run.logicalRecords cs)
        p.blobs p.hints.lookup limits.fold run.logicalEnv ev ds ∧
      TheoremReading V (streamContext Address.admissionHash p.table p.pre (run.logicalRecords cs)
        p.blobs p.hints.lookup) p.pre.state (run.logicalRecords cs) run.logicalEnv ev ds
        subject target owner c i d := by
  obtain ⟨_, _, atSubject, atOwner, rest⟩ := checked.theoremAt V slot
  have both : DecodedAt artifact limits subject target ∧ DecodedAt artifact limits owner c := by
    cases slot with
    | single found => exact ⟨found, found⟩
    | projected found _ block => exact ⟨found, block⟩
  exact ⟨h.framing.2.2.2.1, atSubject, atOwner, h.record both.1, h.record both.2, rest⟩

end Ix.HostAdmission

#guard_kernel_axioms Ix.HostAdmission.FileFidelity.theoremAt [propext, Classical.choice, Quot.sound]
