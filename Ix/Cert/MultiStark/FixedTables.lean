import Ix.Cert.MultiStark.FixedTablesCore
import CertiFriProofs.Exec.Stark.FixedKey
import Aiur.Execution.Bytecode

/-! # The fixed traces of a compiled Aiur program (`Ix.Cert.MultiStark.FixedTables`)

CertiFRI's soundness statements for generated keys are about a key whose fixed-table commitment
is the root `fixedRoot sys T` of explicit fixed traces `T`. An Ix key carries only the root. This
file computes `T` from the compiled program, as the Aiur compiler does
(`aiur::trace::stark::tables::fixed_tables`), and states the check a key consumer runs.

## The fixed tables

The maps of the program are grouped by the row count of their input table, in program order:
a map joins the first group whose input table has as many rows as its own, or starts a new one.
Each group is one circuit. Its fixed trace has `max (2 ^ ⌈log₂ n⌉) minHeight` rows, `n` the row
count, or none when `n = 0`; each row is `1` followed by the rows of the group's tables, each
table once, in the order the maps of the group first name them (input, then output). The rows
past `n` repeat row `0`.

The fixed-table circuits follow the function circuits and precede the memory circuits, and they
are the only circuits of an Aiur key with a fixed trace: the `k`-th circuit with a position under
the commitment carries the `k`-th group with rows (`fixedTrace`).

## The check

`fixedCheck key T`: the pinned system of the key accepts `T` (`fixedTraceOk`) and the key
commits to it (`fixedRoot sys T` is the key's root). It gives the hypotheses `hks`, `hT` and
`hroot` of `Pinned.soundness_verifyBatchBytes_imported_field_base_tight` (`fixedCheck_spec`).

`fixedRoot` computes the low-degree extension of each column by a radix-2 transform on its
coset.

The computation itself, without Mathlib, is in `Ix.Cert.MultiStark.FixedTablesCore`, where
`ix verify` runs it (`programFixedCheck`); this file proves it equal to the checks the
statements name (`fixedTraceOkExec_eq`, `fixedCheckExec_eq`, `programFixedCheck_spec`).
-/

namespace Ix.Cert.MultiStark.FixedTables

open CertiFri CertiFri.P3 CertiFri.Stark
open CertiFri.P3.Wire (Key)

/-- The source of an Aiur bytecode program over the naturals. -/
def Source.ofBytecode (b : Aiur.Execution.Bytecode Nat) : Source where
  tables := b.tables.toArray.map fun t => t.rows.toArray.map List.toArray
  maps := b.maps.toArray.map fun m => (m.input, m.output)

/-- Row `r` of table `t` (empty when either is missing). -/
def Source.row (s : Source) (t r : Nat) : Array Nat := (s.tables.getD t #[]).getD r #[]

/-- Every table a map names has, up to the row count of the map's input table, rows of the width
of its first row. -/
def Source.shapeOk (s : Source) : Bool :=
  s.maps.all fun (i, o) => [i, o].all fun t =>
    (List.range (s.rowCount i)).all fun r => (s.row t r).size == s.tableWidth t

/-- **The check of a key consumer**: the key commits to one root `d₀`, its pinned system accepts
the fixed traces `T` (`fixedTraceOk`), and `d₀` is their root. -/
def fixedCheck (key : Key) (T : FixedKeygen.FixedTrace Goldilocks) : Bool :=
  match key.preprocessedCommit, key.toPinnedSystem with
  | some cap, some sys =>
    cap.size == 1 && Exec.Stark.fixedTraceOk sys T && cap[0]? == some (FixedKeygen.fixedRoot sys T)
  | _, _ => false

/-- What `fixedCheck` says: the key's pinned system `sys`, the shape check of `T`, and a
one-root commitment that is the root of `T`. -/
theorem fixedCheck_spec {key : Key} {T : FixedKeygen.FixedTrace Goldilocks}
    (h : fixedCheck key T = true) :
    ∃ sys, key.toPinnedSystem = some sys ∧
      Exec.Stark.fixedTraceOk sys T = true ∧
      key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] := by
  unfold fixedCheck at h
  split at h
  · rename_i cap sys hc hs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hsize, hT⟩, hroot⟩ := h
    refine ⟨sys, hs, hT, ?_⟩
    rw [hc]
    congr 1
    apply Array.ext
    · simpa using hsize
    · intro i hi _
      have hi0 : i = 0 := by omega
      subst hi0
      rw [Array.getElem?_eq_getElem hi] at hroot
      simpa using hroot
  · cases h

/-- The runnable shape check is CertiFRI's `fixedTraceOk`. -/
theorem fixedTraceOkExec_eq {D : Type} (sys : System Goldilocks D)
    (T : FixedKeygen.FixedTrace Goldilocks) :
    fixedTraceOkExec sys T = Exec.Stark.fixedTraceOk sys T := rfl

/-- The runnable consumer check is `fixedCheck`. -/
theorem fixedCheckExec_eq (key : Key) (T : FixedKeygen.FixedTrace Goldilocks) :
    fixedCheckExec key T = fixedCheck key T := by
  simp only [fixedCheckExec, fixedCheck, fixedTraceOkExec_eq]
  cases key.preprocessedCommit <;> cases key.toPinnedSystem <;> rfl

/-- **What the fixed-trace check of `ix verify` establishes**: the key decodes, and either has no
fixed trace or commits by one root to fixed traces `T` that its pinned system accepts, the
traces computed from the program's fixed tables. -/
theorem programFixedCheck_spec {keyBytes sourceBytes : ByteArray}
    (h : programFixedCheck keyBytes sourceBytes = true) :
    ∃ key, Wire.decodeKey keyBytes = some key ∧
      (Pinned.noFixedOk key = true ∨
        ∃ sys src, Source.ofBytes sourceBytes = some src ∧
          key.toPinnedSystem = some sys ∧
          Exec.Stark.fixedTraceOk sys (fixedTrace sys src.fixedTables) = true ∧
          key.preprocessedCommit =
            some #[FixedKeygen.fixedRoot sys (fixedTrace sys src.fixedTables)]) := by
  unfold programFixedCheck at h
  cases hk : Wire.decodeKey keyBytes with
  | none => simp [hk] at h
  | some key =>
    cases hsrc : Source.ofBytes sourceBytes with
    | none => simp [hk, hsrc] at h
    | some src =>
      simp only [hk, hsrc] at h
      refine ⟨key, rfl, ?_⟩
      by_cases hnf : Pinned.noFixedOk key = true
      · exact Or.inl hnf
      · right
        simp only [hnf, Bool.false_eq_true, ↓reduceIte] at h
        cases hs : key.toPinnedSystem with
        | none => simp [hs] at h
        | some sys =>
          simp only [hs] at h
          rw [fixedCheckExec_eq] at h
          obtain ⟨sys', hs', hT, hc⟩ := fixedCheck_spec h
          rw [hs] at hs'
          cases hs'
          exact ⟨sys, src, rfl, rfl, hT, hc⟩

end Ix.Cert.MultiStark.FixedTables
