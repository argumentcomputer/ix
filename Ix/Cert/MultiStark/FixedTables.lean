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
`ix verify` runs CertiFRI's bundled key checker on the fixed traces it computes
(`programKeyCheck`); this file proves the computation equal to the checks the statements name
(`fixedTraceOkExec_eq`, `fixedCheckExec_eq`) and states what the key check gives
(`programKeyCheck_spec`).
-/

set_option autoImplicit false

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

/-- **What the key check of `ix verify` establishes**: the key decodes, and either it has no fixed
trace and passes CertiFRI's `keyChecksPinnedNoFixed`, or it has fixed traces and the bytes pass
`keyChecksPinnedImported` on the fixed traces the program's fixed tables give on its pinned
system, both at the binary preset with balance in the field and plain constraints, under its
Aiur profile. -/
theorem programKeyCheck_spec {keyBytes sourceBytes : ByteArray}
    (h' : programKeyCheck keyBytes sourceBytes = true) :
    ∃ key, Wire.decodeKey keyBytes = some key ∧
      ((Pinned.noFixedOk key = true ∧
          (Pinned.aiurProfile key).keyChecksPinnedNoFixed .binary key false true = true) ∨
        (Pinned.noFixedOk key = false ∧ ∃ sys src, Source.ofBytes sourceBytes = some src ∧
          key.toPinnedSystem = some sys ∧
          (Pinned.aiurProfile key).keyChecksPinnedImported .binary keyBytes
            (fixedTrace sys src.fixedTables) false true = true)) := by
  have h := ((Bool.and_eq_true _ _).mp h').1
  unfold programKeyCheckCore at h
  cases hk : Wire.decodeKey keyBytes with
  | none => simp [hk] at h
  | some key =>
    simp only [hk] at h
    refine ⟨key, rfl, ?_⟩
    by_cases hnf : Pinned.noFixedOk key = true
    · simp only [hnf, ↓reduceIte] at h
      exact Or.inl ⟨hnf, h⟩
    · simp only [hnf, Bool.false_eq_true, ↓reduceIte] at h
      right
      refine ⟨by simpa using hnf, ?_⟩
      cases hs : key.toPinnedSystem with
      | none => simp [hs] at h
      | some sys =>
        cases hsrc : Source.ofBytes sourceBytes with
        | none => simp [hs, hsrc] at h
        | some src =>
          simp only [hs, hsrc] at h
          exact ⟨sys, src, rfl, rfl, h⟩

/-- **The per-key bounds of a checked key**: the key decodes, has a pinned system, and the system
passes `KeyBounds.tensorKeyOk` over the cubic extension. -/
theorem programKeyCheck_bounds {keyBytes sourceBytes : ByteArray}
    (h : programKeyCheck keyBytes sourceBytes = true) :
    ∃ key sys, Wire.decodeKey keyBytes = some key ∧ key.toPinnedSystem = some sys ∧
      KeyBounds.tensorKeyOk sys 3 = true := by
  have hb := ((Bool.and_eq_true _ _).mp h).2
  unfold programKeyBoundsOk at hb
  cases hk : Wire.decodeKey keyBytes with
  | none => simp [hk] at hb
  | some key =>
    cases hs : key.toPinnedSystem with
    | none => simp [hk, hs] at hb
    | some sys =>
      simp only [hk, hs] at hb
      exact ⟨key, sys, rfl, hs, hb⟩

/-- **What the key check at a profile and preset establishes**: `programKeyCheck_spec` with
`prof key` and `pre` in place of `Pinned.aiurProfile key` and `.binary`, and the per-key bounds. -/
theorem programKeyCheckWith_spec {prof : Key → Profile} {pre : Preset}
    {keyBytes sourceBytes : ByteArray}
    (h' : programKeyCheckWith prof pre keyBytes sourceBytes = true) :
    ∃ key, Wire.decodeKey keyBytes = some key ∧
      ((Pinned.noFixedOk key = true ∧
          (prof key).keyChecksPinnedNoFixed pre key false true = true) ∨
        (Pinned.noFixedOk key = false ∧ ∃ sys src, Source.ofBytes sourceBytes = some src ∧
          key.toPinnedSystem = some sys ∧
          (prof key).keyChecksPinnedImported pre keyBytes
            (fixedTrace sys src.fixedTables) false true = true)) := by
  have h := ((Bool.and_eq_true _ _).mp h').1
  unfold programKeyCheckCoreWith at h
  cases hk : Wire.decodeKey keyBytes with
  | none => simp [hk] at h
  | some key =>
    simp only [hk] at h
    refine ⟨key, rfl, ?_⟩
    by_cases hnf : Pinned.noFixedOk key = true
    · simp only [hnf, ↓reduceIte] at h
      exact Or.inl ⟨hnf, h⟩
    · simp only [hnf, Bool.false_eq_true, ↓reduceIte] at h
      right
      refine ⟨by simpa using hnf, ?_⟩
      cases hs : key.toPinnedSystem with
      | none => simp [hs] at h
      | some sys =>
        cases hsrc : Source.ofBytes sourceBytes with
        | none => simp [hs, hsrc] at h
        | some src =>
          simp only [hs, hsrc] at h
          exact ⟨sys, src, rfl, rfl, h⟩

/-- **What the key check of a compiled hop establishes**: the key decodes, its hop preset `pre`
is `balanced` or `ultraZk`, and the key passes CertiFRI's bundled checker at `pre` under its
runtime profile, on the fixed traces of the program's fixed tables: the `imported` hypothesis of
`HopNativeBound.hop_imported_consumer_bound` and its corollaries, with `T` those traces. A key
without fixed traces passes `keyChecksPinnedNoFixed` instead. -/
theorem programKeyCheckHop_spec {keyBytes sourceBytes : ByteArray}
    (h : programKeyCheckHop keyBytes sourceBytes = true) :
    ∃ key pre, Wire.decodeKey keyBytes = some key ∧ hopPreset? key = some pre ∧
      (pre = .balanced ∨ pre = .ultraZk) ∧
      ((Pinned.noFixedOk key = true ∧
          (PinnedVerifier.runtimeProfile key).keyChecksPinnedNoFixed pre key false true = true) ∨
        (Pinned.noFixedOk key = false ∧ ∃ sys src, Source.ofBytes sourceBytes = some src ∧
          key.toPinnedSystem = some sys ∧
          (PinnedVerifier.runtimeProfile key).keyChecksPinnedImported pre keyBytes
            (fixedTrace sys src.fixedTables) false true = true)) := by
  unfold programKeyCheckHop at h
  cases hk : Wire.decodeKey keyBytes with
  | none => simp [hk] at h
  | some key =>
    simp only [hk] at h
    cases hp : hopPreset? key with
    | none => simp [hp] at h
    | some pre =>
      simp only [hp] at h
      have hpre : pre = .balanced ∨ pre = .ultraZk := by
        unfold hopPreset? at hp
        split at hp <;> simp_all
      obtain ⟨key', hk', hrest⟩ := programKeyCheckWith_spec h
      have e : key' = key := Option.some.inj (hk'.symm.trans hk)
      subst e
      exact ⟨key', pre, rfl, hp, hpre, hrest⟩

/-- **What the key check of a compiled hop on a given fixed trace establishes**: the key and the
trace decode, the key's hop preset `pre` is `balanced` or `ultraZk`, and the key passes
CertiFRI's bundled checker at `pre` under its runtime profile on that trace (the `imported`
hypothesis of `HopNativeBound.hop_imported_consumer_bound`), or has no fixed trace and passes
`keyChecksPinnedNoFixed`. -/
theorem programKeyCheckHopTrace_spec {keyBytes traceBytes : ByteArray}
    (h : programKeyCheckHopTrace keyBytes traceBytes = true) :
    ∃ key pre T, Wire.decodeKey keyBytes = some key ∧ OuterCompact.fixedTraceOfBytes traceBytes = some T ∧
      hopPreset? key = some pre ∧ (pre = .balanced ∨ pre = .ultraZk) ∧
      ((Pinned.noFixedOk key = true ∧
          (PinnedVerifier.runtimeProfile key).keyChecksPinnedNoFixed pre key false true = true) ∨
        (Pinned.noFixedOk key = false ∧
          (PinnedVerifier.runtimeProfile key).keyChecksPinnedImported pre keyBytes T false true =
            true)) := by
  unfold programKeyCheckHopTrace at h
  cases hk : Wire.decodeKey keyBytes with
  | none => simp [hk] at h
  | some key =>
    cases hT : OuterCompact.fixedTraceOfBytes traceBytes with
    | none => simp [hk, hT] at h
    | some T =>
      simp only [hk, hT] at h
      cases hp : hopPreset? key with
      | none => simp [hp] at h
      | some pre =>
        simp only [hp, Bool.and_eq_true] at h
        have hpre : pre = .balanced ∨ pre = .ultraZk := by
          unfold hopPreset? at hp
          split at hp <;> simp_all
        refine ⟨key, pre, T, rfl, rfl, hp, hpre, ?_⟩
        by_cases hnf : Pinned.noFixedOk key = true
        · simp only [hnf, ↓reduceIte] at h
          exact Or.inl ⟨hnf, h.1⟩
        · simp only [hnf, Bool.false_eq_true, ↓reduceIte] at h
          exact Or.inr ⟨by simpa using hnf, h.1⟩

theorem oneShardRowsOk_spec {D : Type} {sys : System Goldilocks D} {B : BatchBounds} :
    oneShardRowsOk sys B = true ↔
      (KeyChecks.oneShardBounds sys B).rows ≤ B.rows ∧
        (KeyChecks.oneShardBounds sys B).lookupRows ≤ B.lookupRows := by
  simp [oneShardRowsOk]

/-- **What the key check of a compiled hop on a given fixed trace, at a profile, establishes**:
the key and the trace decode, the key has a pinned system `sys` and a hop preset `pre` (`balanced`
or `ultraZk`), the key passes CertiFRI's bundled checker at `pre` under `prof key` on the trace
(or has no fixed trace and passes `keyChecksPinnedNoFixed`), `sys` passes the tensor cap, and the
row budgets of `prof key` cover one shard of `sys`. -/
theorem programKeyCheckHopTraceWith_spec {prof : Key → Profile} {keyBytes traceBytes : ByteArray}
    (h : programKeyCheckHopTraceWith prof keyBytes traceBytes = true) :
    ∃ key pre T sys, Wire.decodeKey keyBytes = some key ∧
      OuterCompact.fixedTraceOfBytes traceBytes = some T ∧ key.toPinnedSystem = some sys ∧
      hopPreset? key = some pre ∧ (pre = .balanced ∨ pre = .ultraZk) ∧
      ((Pinned.noFixedOk key = true ∧
          (prof key).keyChecksPinnedNoFixed pre key false true = true) ∨
        (Pinned.noFixedOk key = false ∧
          (prof key).keyChecksPinnedImported pre keyBytes T false true = true)) ∧
      KeyBounds.tensorKeyOk sys 3 = true ∧ oneShardRowsOk sys (prof key).bounds = true := by
  unfold programKeyCheckHopTraceWith at h
  cases hk : Wire.decodeKey keyBytes with
  | none => simp [hk] at h
  | some key =>
    cases hT : OuterCompact.fixedTraceOfBytes traceBytes with
    | none => simp [hk, hT] at h
    | some T =>
      simp only [hk, hT] at h
      cases hp : hopPreset? key with
      | none => simp [hp] at h
      | some pre =>
        cases hs : key.toPinnedSystem with
        | none => simp [hp, hs] at h
        | some sys =>
          simp only [hp, hs, Bool.and_eq_true] at h
          have hpre : pre = .balanced ∨ pre = .ultraZk := by
            unfold hopPreset? at hp
            split at hp <;> simp_all
          refine ⟨key, pre, T, sys, rfl, rfl, hs, hp, hpre, ?_, h.1.2, h.2⟩
          by_cases hnf : Pinned.noFixedOk key = true
          · simp only [hnf, ↓reduceIte] at h
            exact Or.inl ⟨hnf, h.1.1⟩
          · simp only [hnf, Bool.false_eq_true, ↓reduceIte] at h
            exact Or.inr ⟨by simpa using hnf, h.1.1⟩

/-- **The system checks of an accepted hop key check**: the key's pinned system `sys` and the
profile `prof key` pass `KeyChecks.pinnedSysOk` (without balance, with plain constraints) and
`KeyChecks.pinnedGateOk`, in both the fixed-trace and the no-fixed-trace branch. -/
theorem programKeyCheckHopTraceWith_sysOk {prof : Key → Profile} {keyBytes traceBytes : ByteArray}
    (h : programKeyCheckHopTraceWith prof keyBytes traceBytes = true) :
    ∃ key pre T sys, Wire.decodeKey keyBytes = some key ∧
      OuterCompact.fixedTraceOfBytes traceBytes = some T ∧ key.toPinnedSystem = some sys ∧
      hopPreset? key = some pre ∧ (pre = .balanced ∨ pre = .ultraZk) ∧
      KeyChecks.pinnedSysOk (prof key) pre sys false true = true ∧
      KeyChecks.pinnedGateOk (prof key) sys = true ∧
      KeyBounds.tensorKeyOk sys 3 = true ∧ oneShardRowsOk sys (prof key).bounds = true := by
  obtain ⟨key, pre, T, sys, hk, hT, hs, hp, hpre, hchk, htensor, hrows⟩ :=
    programKeyCheckHopTraceWith_spec h
  refine ⟨key, pre, T, sys, hk, hT, hs, hp, hpre, ?_, ?_, htensor, hrows⟩ <;>
  · rcases hchk with ⟨-, hc⟩ | ⟨-, hc⟩
    · simp only [Profile.keyChecksPinnedNoFixed, hs, Bool.and_eq_true] at hc
      first | exact hc.1.2 | exact hc.2
    · simp only [Profile.keyChecksPinnedImported, hk, hs, Bool.and_eq_true] at hc
      first | exact hc.1.2 | exact hc.2

theorem programKeyCheckHopOneShard_sysOk {keyBytes traceBytes : ByteArray}
    (h : programKeyCheckHopOneShard keyBytes traceBytes = true) :
    ∃ key pre T sys, Wire.decodeKey keyBytes = some key ∧
      OuterCompact.fixedTraceOfBytes traceBytes = some T ∧ key.toPinnedSystem = some sys ∧
      hopPreset? key = some pre ∧ (pre = .balanced ∨ pre = .ultraZk) ∧
      KeyChecks.pinnedSysOk (hopOneShardProfile key) pre sys false true = true ∧
      KeyChecks.pinnedGateOk (hopOneShardProfile key) sys = true ∧
      KeyBounds.tensorKeyOk sys 3 = true ∧
      oneShardRowsOk sys (hopOneShardProfile key).bounds = true :=
  programKeyCheckHopTraceWith_sysOk h

end Ix.Cert.MultiStark.FixedTables
