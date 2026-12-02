import Ix.Cert.MultiStark.PinnedVerifier
import CertiFriP3.FixedKeygen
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

`fixedCheck key T`: the template system of the key (`Pinned.templateKey`) accepts `T`
(`fixedTraceOk`) and the key commits to it (`fixedRoot sys T` is the key's root). It gives the
hypotheses `hs` and `hT` of `Pinned.soundness_verifyBatchBytes_pinned_keyed_field`, for a key
that is the member of its family at the root of `T` (`fixedCheck_spec`).

`fixedRoot` computes the low-degree extension of each column by a radix-2 transform on its
coset.
-/

namespace Ix.Cert.MultiStark.FixedTables

open CertiFri CertiFri.P3 CertiFri.Stark
open CertiFri.P3.Wire (Key)

/-- The fixed data of a compiled Aiur program: the rows of every table, and the input and output
table of every map. -/
structure Source where
  tables : Array (Array (Array Nat))
  maps : Array (Nat × Nat)

/-- One fixed-table circuit: its height, its fixed width and its rows (none for height `0`). -/
structure Table where
  height : Nat
  width : Nat
  rows : Array (Array Goldilocks)
  deriving Inhabited

/-- The source of an Aiur bytecode program over the naturals. -/
def Source.ofBytecode (b : Aiur.Execution.Bytecode Nat) : Source where
  tables := b.tables.toArray.map fun t => t.rows.toArray.map List.toArray
  maps := b.maps.toArray.map fun m => (m.input, m.output)

/-- The row count of table `t`. -/
def Source.rowCount (s : Source) (t : Nat) : Nat := (s.tables.getD t #[]).size

/-- The width of table `t`: the length of its first row. -/
def Source.tableWidth (s : Source) (t : Nat) : Nat := ((s.tables.getD t #[]).getD 0 #[]).size

/-- Row `r` of table `t` (empty when either is missing). -/
def Source.row (s : Source) (t r : Nat) : Array Nat := (s.tables.getD t #[]).getD r #[]

/-- Every table a map names has, up to the row count of the map's input table, rows of the width
of its first row. -/
def Source.shapeOk (s : Source) : Bool :=
  s.maps.all fun (i, o) => [i, o].all fun t =>
    (List.range (s.rowCount i)).all fun r => (s.row t r).size == s.tableWidth t

/-- The groups of maps: the input table of the first map of the group, and the maps. -/
def Source.groups (s : Source) : Array (Nat × Array Nat) :=
  s.maps.zipIdx.foldl (init := #[]) fun gs (m, id) =>
    match gs.findIdx? (fun g => s.rowCount g.1 == s.rowCount m.1) with
    | some i => gs.modify i fun g => (g.1, g.2.push id)
    | none => gs.push (m.1, #[id])

/-- The tables of a group, each once, in the order its maps name them, with the first column of
each: the columns start at `1`, after the constant column. -/
def Source.columns (s : Source) (maps : Array Nat) : Array (Nat × Nat) × Nat :=
  maps.foldl (init := (#[], 1)) fun (cols, width) mi =>
    let (i, o) := s.maps.getD mi (0, 0)
    [i, o].foldl (init := (cols, width)) fun (cols, width) t =>
      if cols.any (·.1 == t) then (cols, width) else (cols.push (t, width), width + s.tableWidth t)

/-- **The fixed tables of a program**, one per group of maps, in circuit order. -/
def Source.fixedTables (s : Source) (minHeight : Nat := 0) : Array Table :=
  s.groups.map fun (input, maps) =>
    let real := s.rowCount input
    if real == 0 then { height := 0, width := 0, rows := #[] }
    else
      let height := max real.nextPowerOfTwo minHeight
      let (cols, width) := s.columns maps
      let rows := (Array.range height).map fun r =>
        let src := if r < real then r else 0
        cols.foldl (init := #[Goldilocks.ofNat 1]) fun row (t, _) =>
          row ++ (((s.tables.getD t #[]).getD src #[]).map Goldilocks.ofNat)
      { height, width, rows }

/-- **The fixed traces of a system** from the fixed tables: the `k`-th circuit with a position
under the commitment has the `k`-th table with rows; every other circuit has none. -/
def fixedTrace {D : Type} (sys : System Goldilocks D) (tables : Array Table) :
    FixedKeygen.FixedTrace Goldilocks :=
  let filled := tables.filter (·.height != 0)
  ((List.range sys.circuits.size).foldl (init := (#[], 0)) fun (T, k) ci =>
    if (sys.preprocessedIndices.getD ci none).isSome then
      (T.push ((filled.getD k { height := 0, width := 0, rows := #[] }).rows), k + 1)
    else (T.push #[], k)).1

/-- **The check of a key consumer**: the key commits to one root `d₀`, its template system accepts
the fixed traces `T` (`fixedTraceOk`), and `d₀` is their root. -/
def fixedCheck (key : Key) (T : FixedKeygen.FixedTrace Goldilocks) : Bool :=
  match key.preprocessedCommit, (Pinned.templateKey key).toPinnedSystem with
  | some cap, some sys =>
    cap.size == 1 && Exec.Stark.fixedTraceOk sys T && cap[0]? == some (FixedKeygen.fixedRoot sys T)
  | _, _ => false

/-- What `fixedCheck` says: the template's pinned system `sys`, the shape check of `T`, and a
one-root commitment that is the root of `T`. -/
theorem fixedCheck_spec {key : Key} {T : FixedKeygen.FixedTrace Goldilocks}
    (h : fixedCheck key T = true) :
    ∃ sys, (Pinned.templateKey key).toPinnedSystem = some sys ∧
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

end Ix.Cert.MultiStark.FixedTables
