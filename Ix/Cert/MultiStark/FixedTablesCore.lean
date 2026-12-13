import Ix.Cert.MultiStark.PinnedVerifier
import Ix.Cert.MultiStark.PinnedProductionVerifier
import Ix.Cert.MultiStark.OuterCompact
import Ix.Cert.MultiStark.KeyBoundsCore
import CertiFriP3.FixedKeygen
import CertiFriP3.KeyChecks

/-! # The fixed traces of a compiled Aiur program, runnable (`Ix.Cert.MultiStark.FixedTablesCore`)

The computation of `Ix.Cert.MultiStark.FixedTables` without Mathlib, for the command line: the
fixed tables of a program (`Source.fixedTables`), their placement on a system (`fixedTrace`), the
shape check of fixed traces (`fixedTraceOkExec`, CertiFRI's `fixedTraceOk`) and the key
consumer's check (`fixedCheckExec`) and the key check of `ix verify` (`programKeyCheck`, CertiFRI's
bundled checker). `Ix.Cert.MultiStark.FixedTables`
proves them equal to the checks the soundness statements name. -/

set_option autoImplicit false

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


/-- The row count of table `t`. -/
def Source.rowCount (s : Source) (t : Nat) : Nat := (s.tables.getD t #[]).size

/-- The width of table `t`: the length of its first row. -/
def Source.tableWidth (s : Source) (t : Nat) : Nat := ((s.tables.getD t #[]).getD 0 #[]).size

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

/-- The shape check of fixed traces: CertiFRI's `fixedTraceOk` at the Goldilocks field
(`Ix.Cert.MultiStark.FixedTables.fixedTraceOkExec_eq`). -/
def fixedTraceOkExec {D : Type} (sys : System Goldilocks D)
    (T : FixedKeygen.FixedTrace Goldilocks) : Bool :=
  T.size == sys.circuits.size
    && decide (sys.preprocessedIndices.size ≤ sys.circuits.size)
    && (List.range sys.circuits.size).all fun ci =>
      if (sys.preprocessedIndices.getD ci none).isSome then
        (sys.circuits.getD ci default).preprocessedHeight ==
            2 ^ Nat.log2 (sys.circuits.getD ci default).preprocessedHeight
          && decide (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight +
              sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
          && (FixedKeygen.fixedRows T ci).size == (sys.circuits.getD ci default).preprocessedHeight
          && (FixedKeygen.fixedRows T ci).all fun row =>
            row.size == (sys.circuits.getD ci default).preprocessedWidth
      else (FixedKeygen.fixedRows T ci).isEmpty

/-- **The check of a key consumer**: the key commits to one root `d₀`, its pinned system accepts
the fixed traces `T` (`fixedTraceOkExec`), and `d₀` is their root. -/
def fixedCheckExec (key : Key) (T : FixedKeygen.FixedTrace Goldilocks) : Bool :=
  match key.preprocessedCommit, key.toPinnedSystem with
  | some cap, some sys =>
    cap.size == 1 && fixedTraceOkExec sys T && cap[0]? == some (FixedKeygen.fixedRoot sys T)
  | _, _ => false

/-- The `u64` at byte `pos`, little-endian. -/
private def readU64 (b : ByteArray) (pos : Nat) : Option Nat :=
  if pos + 8 ≤ b.size then
    some ((List.range 8).foldl (fun acc i => acc + (b.get! (pos + i)).toNat <<< (8 * i)) 0)
  else none

/-- The source of a program from its little-endian `u64` encoding
(`Ix.FormalProver.System.fixedSource`): the table count, per table its row count, row width and
rows, the map count, per map its input and output table; no trailing bytes. -/
def Source.ofBytes (b : ByteArray) : Option Source := do
  let mut pos := 0
  let nTables ← readU64 b pos
  pos := pos + 8
  let mut tables : Array (Array (Array Nat)) := #[]
  for _ in [0:nTables] do
    let rows ← readU64 b pos
    let width ← readU64 b (pos + 8)
    pos := pos + 16
    let mut t : Array (Array Nat) := #[]
    for _ in [0:rows] do
      let mut row : Array Nat := #[]
      for _ in [0:width] do
        row := row.push (← readU64 b pos)
        pos := pos + 8
      t := t.push row
    tables := tables.push t
  let nMaps ← readU64 b pos
  pos := pos + 8
  let mut maps : Array (Nat × Nat) := #[]
  for _ in [0:nMaps] do
    let i ← readU64 b pos
    let o ← readU64 b (pos + 8)
    pos := pos + 16
    maps := maps.push (i, o)
  if pos != b.size then none
  return { tables, maps }

/-- **The core of the key check `ix verify` runs** on a key and its program's source:
CertiFRI's bundled checker of the pinned theorems at the binary preset, with balance in the
field and plain constraints, under the key's Aiur profile (`Pinned.aiurProfile`). A key without
fixed traces runs `Profile.keyChecksPinnedNoFixed`; a key with fixed traces runs
`Profile.keyChecksPinnedImported` on the fixed traces the program's fixed tables give on the
key's pinned system, which recomputes the key's root from them. `programKeyCheck` adds the per-key bounds
(`programKeyBoundsOk`). -/
def programKeyCheckCore (keyBytes sourceBytes : ByteArray) : Bool :=
  match Wire.decodeKey keyBytes with
  | none => false
  | some key =>
    if Pinned.noFixedOk key then
      (Pinned.aiurProfile key).keyChecksPinnedNoFixed .binary key false true
    else
      match key.toPinnedSystem, Source.ofBytes sourceBytes with
      | some sys, some src =>
        (Pinned.aiurProfile key).keyChecksPinnedImported .binary keyBytes
          (fixedTrace sys src.fixedTables) false true
      | _, _ => false

/-- **The per-key bounds** of a key: its pinned system passes `KeyBounds.tensorKeyOk` over the
cubic extension, so that every shard passes CertiFRI's tensor cap
(`KeyBounds.tensorCapOk_of_keyOk`). -/
def programKeyBoundsOk (keyBytes : ByteArray) : Bool :=
  match Wire.decodeKey keyBytes with
  | none => false
  | some key =>
    match key.toPinnedSystem with
    | some sys => KeyBounds.tensorKeyOk sys 3
    | none => false

/-- **The key check `ix verify` runs**: `programKeyCheckCore` and `programKeyBoundsOk`. -/
def programKeyCheck (keyBytes sourceBytes : ByteArray) : Bool :=
  programKeyCheckCore keyBytes sourceBytes && programKeyBoundsOk keyBytes

/-- **The core key check at a profile and preset**: `programKeyCheckCore` with the key's profile
`prof key` and the CertiFRI preset `pre` in place of `Pinned.aiurProfile key` and `.binary`, with
the same fixed traces (the program's fixed tables on the key's pinned system). -/
def programKeyCheckCoreWith (prof : Key → Profile) (pre : Preset)
    (keyBytes sourceBytes : ByteArray) : Bool :=
  match Wire.decodeKey keyBytes with
  | none => false
  | some key =>
    if Pinned.noFixedOk key then
      (prof key).keyChecksPinnedNoFixed pre key false true
    else
      match key.toPinnedSystem, Source.ofBytes sourceBytes with
      | some sys, some src =>
        (prof key).keyChecksPinnedImported pre keyBytes
          (fixedTrace sys src.fixedTables) false true
      | _, _ => false

/-- The key check at a profile and preset: `programKeyCheckCoreWith` and the per-key bounds. -/
def programKeyCheckWith (prof : Key → Profile) (pre : Preset)
    (keyBytes sourceBytes : ByteArray) : Bool :=
  programKeyCheckCoreWith prof pre keyBytes sourceBytes && programKeyBoundsOk keyBytes

/-- The CertiFRI preset of a multi-arity hop key, from its pinned Johnson list size
(`PinnedVerifier.runtimeListSize?`): `8` is `balanced`, `10` is `ultraZk`; any other key has
none. -/
def hopPreset? (key : Key) : Option Preset :=
  match PinnedVerifier.runtimeListSize? key.params with
  | some 8 => some .balanced
  | some 10 => some .ultraZk
  | _ => none

/-- **The key check of a compiled hop**: the key's hop preset (`hopPreset?`) under the key's
runtime profile (`PinnedVerifier.runtimeProfile`), the profile the pinned verifier derives from
the key. -/
def programKeyCheckHop (keyBytes sourceBytes : ByteArray) : Bool :=
  match Wire.decodeKey keyBytes with
  | none => false
  | some key =>
    match hopPreset? key with
    | none => false
    | some pre =>
      programKeyCheckWith (fun k => PinnedVerifier.runtimeProfile k) pre keyBytes sourceBytes

/-- **The key check of a compiled hop on a given fixed trace**: `programKeyCheckHop` with the
fixed trace decoded from `traceBytes` (`OuterCompact.fixedTraceOfBytes`, the encoding of
`stark_shrinker::fixed_trace_bytes`) in place of the one built from a program's
fixed tables. CertiFRI's checker recomputes the key's root from the trace, so a trace the key does
not commit to fails the check. -/
def programKeyCheckHopTrace (keyBytes traceBytes : ByteArray) : Bool :=
  match Wire.decodeKey keyBytes, OuterCompact.fixedTraceOfBytes traceBytes with
  | some key, some T =>
    match hopPreset? key with
    | none => false
    | some pre =>
      (if Pinned.noFixedOk key then
        (PinnedVerifier.runtimeProfile key).keyChecksPinnedNoFixed pre key false true
      else
        (PinnedVerifier.runtimeProfile key).keyChecksPinnedImported pre keyBytes T false true)
        && programKeyBoundsOk keyBytes
  | _, _ => false

/-- The row budgets of `B` cover those of one shard of `sys` (`KeyChecks.oneShardBounds`): every
circuit active once at the largest trace height, for the rows, and times its number of lookups,
for the lookup rows. -/
def oneShardRowsOk {D : Type} (sys : System Goldilocks D) (B : BatchBounds) : Bool :=
  decide ((KeyChecks.oneShardBounds sys B).rows ≤ B.rows) &&
    decide ((KeyChecks.oneShardBounds sys B).lookupRows ≤ B.lookupRows)

/-- **The key check of a compiled hop on a given fixed trace, at a profile**: the key's hop preset
under the profile `prof key`, CertiFRI's bundled checker on the fixed trace decoded from
`traceBytes` (`OuterCompact.fixedTraceOfBytes`), the tensor cap of the key's pinned system
(`KeyBounds.tensorKeyOk`), and row budgets of the profile that cover one shard of that system
(`oneShardRowsOk`). -/
def programKeyCheckHopTraceWith (prof : Key → Profile) (keyBytes traceBytes : ByteArray) : Bool :=
  match Wire.decodeKey keyBytes, OuterCompact.fixedTraceOfBytes traceBytes with
  | some key, some T =>
    match hopPreset? key, key.toPinnedSystem with
    | some pre, some sys =>
      (if Pinned.noFixedOk key then (prof key).keyChecksPinnedNoFixed pre key false true
      else (prof key).keyChecksPinnedImported pre keyBytes T false true)
        && KeyBounds.tensorKeyOk sys 3 && oneShardRowsOk sys (prof key).bounds
    | _, _ => false
  | _, _ => false

/-- **The one-shard profile of a compiled hop**: CertiFRI's one-shard profile
(`Profile.oneShard`: one shard, no messages) of the key's runtime profile
(`PinnedVerifier.runtimeProfile`). The same profile states the hop's soundness as a child (verified
in-circuit by the next hop) and as an outer proof. -/
def hopOneShardProfile (key : Key) : Profile :=
  (PinnedVerifier.runtimeProfile key).oneShard

theorem hopOneShardProfile_eq_oneShard (key : Key) :
    hopOneShardProfile key = (PinnedVerifier.runtimeProfile key).oneShard := rfl

theorem hopOneShardProfile_messages (key : Key) : (hopOneShardProfile key).bounds.messages = 0 :=
  rfl

theorem hopOneShardProfile_rejectInactivePreprocessed (key : Key) :
    (hopOneShardProfile key).rejectInactivePreprocessed = true := rfl

theorem hopOneShardProfile_shards (key : Key) : (hopOneShardProfile key).bounds.shards = 1 := rfl

theorem hopOneShardProfile_statementChecks (key : Key) :
    (hopOneShardProfile key).statementChecks = false := rfl

/-- The key check of a compiled hop at its one-shard profile (`hopOneShardProfile`). -/
def programKeyCheckHopOneShard (keyBytes traceBytes : ByteArray) : Bool :=
  programKeyCheckHopTraceWith hopOneShardProfile keyBytes traceBytes

end Ix.Cert.MultiStark.FixedTables
