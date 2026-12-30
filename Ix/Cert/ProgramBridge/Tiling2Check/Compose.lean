import Ix.Cert.ProgramBridge.OuterTiling2Assemble
import Ix.Cert.ProgramBridge.OuterTiling2FixedRoot
import Ix.Cert.ProgramBridge.Tiling2FastColumns
import Ix.Cert.ProgramBridge.Tiling2Check.BuildBase
import Ix.Cert.ProgramBridge.Tiling2Check.Links
import Ix.Cert.ProgramBridge.SegOuterProfile

set_option autoImplicit false

/-! # A tiling2 Mixed link from what a run evaluates

The pieces of a certified `OuterTiling2MixedLink` are proved by four lanes, each in the shape of
`notes/t2-interface.md`:

* the key-independent export data `E : Tiling2MixedExport`, from the pure builder
  `buildTiling2Mixed` (`Tiling2Check/BuildBase.lean`);
* the circuit semantics of every key circuit, from the Boolean `mixedSemB`
  (`Tiling2Check/Links.lean`);
* the fixed traces by construction and their shape, from `tiling2FixedShapeB`
  (`OuterTiling2Fixed.lean`), and the key's fixed-trace root, from the Boolean of a root run
  `tiling2FixedRootB` (`OuterTiling2FixedRoot.lean`);
* the key-side bounds, from `tiling2MixedBoundsB` (`OuterTiling2Assemble.lean`).

This file puts them together for one hop with system `sys` and export `E`. Every hypothesis is a
Boolean equal to `true` on values a runner computes from the key bytes and the hop's tiling input,
or an equation saying that a value is what a named function returns:

* `tiling2LinkChecksOfRun`: the record `Tiling2MixedLinkChecks` (hence the link) from
  `tiling2MixedBoundsB`, `mixedSemB` and `tiling2ExportShapeB`;
* `tiling2LinkChecksOfRunClosed`: the same with `tiling2SemClosedB` (lane `t2sem`'s
  `mixedSemClosedB` on the builder's own width, shard count, offsets and bus entries) in place of
  `mixedSemB`, which is quadratic in the shards; the one the ladder uses;
* `tiling2ExportRootB_root`, `tiling2ExportRootB_fixedTraceOk`: the root equation and CertiFRI's
  trace-shape check of the constructed fixed traces, from the root Boolean
  `tiling2ExportRootB` (with the fast column source of `Tiling2FastColumns`, whose `hcol` is
  `Tiling2FastColumns.col_eq` under the conjunct `tiling2FastOkB`, so no further hypothesis on
  the columns);
* `tiling2KeyChecksPinned_of_run`: CertiFRI's bundled pinned key check (hops 2 and 3) from its
  cheap conjuncts and the root Boolean;
* `tiling2PinnedProfileB`: the profile facts of a pinned tiling2 hop package.

Nothing here evaluates anything; `Scripts/CheckTiling2Links.lean` does.
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.Wire (Key decodeKey)
open Ix.Cert.MultiStark (Fp)
open Aiur.Tiling hiding Circuit Lookup System

/-! ## The fixed matrices of an export, at the key's heights -/

/-- The heights of the compact tables, read off the key (key order: shards, wide units, tables). -/
def tiling2TableHeights (sys : System Goldilocks Digest) (E : Tiling2MixedExport) : ℕ → ℕ :=
  fun t => tiling2KeyHeight sys (E.base.S.shards.length + E.wideUnits.length + t)

/-- **The fixed matrices of a hop**, one per key circuit, at the key's heights. -/
def tiling2ExportSpecs (sys : System Goldilocks Digest) (E : Tiling2MixedExport) :
    List TilingFixedSpec :=
  tiling2MixedFixedSpecs E.base.S (tiling2KeyHeight sys) (tiling2TableHeights sys E) E.wideUnits
    E.base.tables

/-- **The fixed traces of a hop**: the trace `T` of its hop package. -/
def tiling2ExportTrace (sys : System Goldilocks Digest) (E : Tiling2MixedExport) :
    FixedTrace Goldilocks :=
  tiling2MixedFixedTrace E.base.S (tiling2KeyHeight sys) (tiling2TableHeights sys E) E.wideUnits
    E.base.tables

theorem tiling2ExportTrace_eq (sys : System Goldilocks Digest) (E : Tiling2MixedExport) :
    tiling2ExportTrace sys E = tiling2FixedTraceOfSpecs (tiling2ExportSpecs sys E) :=
  rfl

/-- **The shape check of a key against the fixed matrices of a hop** (reads no entry). -/
def tiling2ExportShapeB (sys : System Goldilocks Digest) (E : Tiling2MixedExport) : Bool :=
  tiling2FixedShapeB sys (tiling2ExportSpecs sys E)

theorem tiling2ExportShapeB_mixed {sys : System Goldilocks Digest} {E : Tiling2MixedExport}
    (h : tiling2ExportShapeB sys E = true) :
    tiling2MixedFixedShapeB E.base.S (tiling2KeyHeight sys) (tiling2TableHeights sys E)
      E.wideUnits E.base.tables sys = true :=
  h

/-- The fast column source of the hop's matrices (`Tiling2FastColumns`, lane `t2fixed`). -/
def tiling2ExportColumns (sys : System Goldilocks Digest) (E : Tiling2MixedExport) :
    ℕ → ℕ → Array Goldilocks :=
  Tiling2FastColumns.col (Tiling2FastColumns.mk E.base.S (tiling2KeyHeight sys)
    (tiling2TableHeights sys E) E.wideUnits E.base.tables)

/-- **The Boolean of a root run for a hop**: the side condition of the fast column source, and
`tiling2FixedRootB` at the hop's matrices and that source. `commit` is the key's
`preprocessedCommit`. -/
def tiling2ExportRootB (p : FixedRootStream.StreamPar) (sys : System Goldilocks Digest)
    (commit : Option (Array Digest)) (E : Tiling2MixedExport) : Bool :=
  Tiling2FastColumns.tiling2FastOkB E.base.S &&
    tiling2FixedRootB p sys commit (tiling2ExportSpecs sys E) (tiling2ExportColumns sys E)

section Root

variable {p : FixedRootStream.StreamPar} {sys : System Goldilocks Digest}
  {commit : Option (Array Digest)} {E : Tiling2MixedExport}

theorem tiling2ExportRootB_parts (h : tiling2ExportRootB p sys commit E = true) :
    Tiling2FastColumns.tiling2FastOkB E.base.S = true ∧
      tiling2FixedRootB p sys commit (tiling2ExportSpecs sys E) (tiling2ExportColumns sys E) =
        true := by
  simpa only [tiling2ExportRootB, Bool.and_eq_true] using h

theorem tiling2ExportRootB_shape (h : tiling2ExportRootB p sys commit E = true) :
    tiling2ExportShapeB sys E = true :=
  tiling2FixedRootB_shape (tiling2ExportRootB_parts h).2

/-- `KeyChecks.fixedTraceOk` of the hop's fixed traces, from the root Boolean. -/
theorem tiling2ExportRootB_fixedTraceOk (h : tiling2ExportRootB p sys commit E = true) :
    KeyChecks.fixedTraceOk sys (tiling2ExportTrace sys E) = true :=
  tiling2FixedRootB_fixedTraceOk (tiling2ExportRootB_parts h).2

/-- **The root equation of a hop, from the root Boolean**: the commitment is
`FixedKeygen.fixedRoot` of the hop's fixed traces. -/
theorem tiling2ExportRootB_root (h : tiling2ExportRootB p sys commit E = true) :
    commit = some #[FixedKeygen.fixedRoot sys (tiling2ExportTrace sys E)] :=
  tiling2FixedRootB_root_fast (S := E.base.S) (H := tiling2KeyHeight sys)
    (HT := tiling2TableHeights sys E) (wideUnits := E.wideUnits) (tables := E.base.tables)
    (tiling2ExportRootB_parts h).1 (tiling2ExportRootB_parts h).2

end Root

/-! ## The link -/

/-- **The parts of a hop's Mixed link, from three Booleans** on the key's system `sys` and the
builder's export `E`: the key-side bounds, the circuit semantics of every key circuit, and the
shape of the fixed traces. -/
def tiling2LinkChecksOfRun (sys : System Goldilocks Digest) (E : Tiling2MixedExport)
    (hB : tiling2MixedBoundsB sys E.base E.wideUnits.length = true)
    (hSem : mixedSemB sys E.base.S E.base.idOf E.wideUnits E.base.tables = true)
    (hShape : tiling2ExportShapeB sys E = true) :
    Tiling2MixedLinkChecks sys (tiling2ExportTrace sys E) where
  base := E.base
  wideUnits := E.wideUnits
  wideIn := E.wideIn
  wideOk := E.wideOk
  capacity := E.capacity
  lookups := E.lookups
  parts := E.parts
  bounds := hB
  sem := mixedSem_of_checkB hSem
  shardFixed := tiling2Mixed_shardFixed (tiling2ExportShapeB_mixed hShape)
  wideFixed := tiling2Mixed_wideFixed (tiling2ExportShapeB_mixed hShape)
  tableFixed := tiling2Mixed_tableFixed (tiling2ExportShapeB_mixed hShape)

@[simp] theorem tiling2LinkChecksOfRun_base (sys : System Goldilocks Digest)
    (E : Tiling2MixedExport) (hB) (hSem) (hShape) :
    (tiling2LinkChecksOfRun sys E hB hSem hShape).base = E.base :=
  rfl

@[simp] theorem tiling2LinkChecksOfRun_link_base (sys : System Goldilocks Digest)
    (E : Tiling2MixedExport) (hB) (hSem) (hShape) :
    (tiling2LinkChecksOfRun sys E hB hSem hShape).link.base = E.base :=
  rfl

/-! ## The circuit semantics by the closed-form Boolean

`mixedSemB` on the builder's `E.base.S` evaluates `S.circuit k`, which builds the shadow of every
earlier shard (about `2 ^ 24` places each): quadratic in the shards. Lane `t2sem`'s
`mixedSemClosedB` takes the shard count, width, bus entries and per-shard offsets as values, and
`mixedSem_of_closedB` transfers it to any `S` with those values and closed-form shard circuits.
Here the values are read off the builder's own `E.base.S`, so the transfer needs no relation to a
layout file: `hn`, `hw`, `hb` are `rfl`, and the closed form of the shard circuits is `t2base`'s
`Sharded.circuit_of_check_replicate`, from `E.base.ok` and the replicated shards of the builder. -/

/-- The label offset between two shards of a sharded system, read off its first layout (the
expression of `Sharded.circuit_of_check_replicate`). -/
def tiling2LabelsPer (S : Aiur.Tiling.Periodic.Sharded Fp) : ℕ :=
  (((S.layout 0).templates.zip (S.layout 0).caps).map fun (T, c) => c * T.slots.length).sum + 1

/-- The id offset between two shards, read off the first layout. -/
def tiling2IdsPer (S : Aiur.Tiling.Periodic.Sharded Fp) : ℕ :=
  (S.layout 0).caps.sum

theorem shards_replicate_layout {S : Aiur.Tiling.Periodic.Sharded Fp} {n : ℕ}
    {L : Aiur.Tiling.Periodic.Layout Fp} (h : S.shards = List.replicate n L) :
    S.shards = List.replicate S.shards.length (S.layout 0) := by
  simp only [Aiur.Tiling.Periodic.Sharded.layout, h, List.length_replicate]
  cases n with
  | zero => rfl
  | succ n => simp [List.replicate_succ]

/-- The builder's sharded system is `shards` copies of one layout. -/
theorem buildTiling2Mixed_replicate {source : Aiur.Generic.Source Fp} {entries : List String}
    {input : Tiling2Input} {E : Tiling2MixedExport}
    (h : buildTiling2Mixed source entries input = .ok E) :
    E.base.S.shards = List.replicate E.base.S.shards.length (E.base.S.layout 0) := by
  obtain ⟨K, _, rfl⟩ := buildTiling2Mixed_core h
  exact shards_replicate_layout (n := K.input.shards) rfl

/-- The shard circuits of an accepted replicated system in closed form. -/
theorem tiling2_circuit_closed {S : Aiur.Tiling.Periodic.Sharded Fp} (ok : S.check = true)
    (hrep : S.shards = List.replicate S.shards.length (S.layout 0)) :
    ∀ k < S.shards.length, S.circuit k =
      Aiur.Tiling.Periodic.narrowCircuit S.width (k * tiling2LabelsPer S) (k * tiling2IdsPer S) :=
  fun _ hk => Aiur.Tiling.Periodic.Sharded.circuit_of_check_replicate (S := S) (ok := ok)
    (hS := hrep) (hk := hk)

/-- **The closed-form circuit Boolean of a hop**, on the builder's own values. -/
def tiling2SemClosedB (sys : System Goldilocks Digest) (E : Tiling2MixedExport) : Bool :=
  mixedSemClosedB sys E.base.S.width E.base.S.shards.length (tiling2LabelsPer E.base.S)
    (tiling2IdsPer E.base.S) E.base.S.buses E.base.idOf E.wideUnits E.base.tables

/-- **The parts of a hop's Mixed link, with the closed-form circuit Boolean**, for an export
`E` the builder returned (`hrep` is `buildTiling2Mixed_replicate`). -/
def tiling2LinkChecksOfRunClosed (sys : System Goldilocks Digest) (E : Tiling2MixedExport)
    (hrep : E.base.S.shards = List.replicate E.base.S.shards.length (E.base.S.layout 0))
    (hB : tiling2MixedBoundsB sys E.base E.wideUnits.length = true)
    (hSem : tiling2SemClosedB sys E = true)
    (hShape : tiling2ExportShapeB sys E = true) :
    Tiling2MixedLinkChecks sys (tiling2ExportTrace sys E) where
  base := E.base
  wideUnits := E.wideUnits
  wideIn := E.wideIn
  wideOk := E.wideOk
  capacity := E.capacity
  lookups := E.lookups
  parts := E.parts
  bounds := hB
  sem := mixedSem_of_closedB rfl rfl rfl (tiling2_circuit_closed E.base.ok hrep) hSem
  shardFixed := tiling2Mixed_shardFixed (tiling2ExportShapeB_mixed hShape)
  wideFixed := tiling2Mixed_wideFixed (tiling2ExportShapeB_mixed hShape)
  tableFixed := tiling2Mixed_tableFixed (tiling2ExportShapeB_mixed hShape)

@[simp] theorem tiling2LinkChecksOfRunClosed_base (sys : System Goldilocks Digest)
    (E : Tiling2MixedExport) (hrep) (hB) (hSem) (hShape) :
    (tiling2LinkChecksOfRunClosed sys E hrep hB hSem hShape).base = E.base :=
  rfl

/-! ## The key checks and the profile of a pinned hop (hops 2 and 3) -/

/-- **CertiFRI's bundled pinned key check for the hop's fixed traces**, from its cheap conjuncts
(wire, key, system and gate checks) and the root Boolean, which gives the trace-shape and root
conjuncts. -/
theorem tiling2KeyChecksPinned_of_run {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {balance plain : Bool} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar} {E : Tiling2MixedExport}
    (hdec : decodeKey vkBytes = some k) (hsys : k.toPinnedSystem = some sys)
    (hw : k.wireOk = true) (hck : k.check = true)
    (hroot : tiling2ExportRootB p sys k.preprocessedCommit E = true)
    (hsysOk : KeyChecks.pinnedSysOk P pre sys balance plain = true)
    (hgate : KeyChecks.pinnedGateOk P sys = true) :
    P.keyChecksPinnedImported pre vkBytes (tiling2ExportTrace sys E) balance plain = true :=
  keyChecksPinnedImported_of_parts hdec hsys hw hck (tiling2ExportRootB_fixedTraceOk hroot)
    (tiling2ExportRootB_root hroot) hsysOk hgate

/-- **The profile facts of a pinned tiling2 hop package** (`ShippedMixedStrictPinnedHop.hpre`,
`hS1`, `hM0`, `hrej`): a pinned preset, one shard, no boundary messages, inactive fixed tables
rejected. -/
def tiling2PinnedProfileB (Pf : Profile) (pre : Preset) : Bool :=
  decide (pre = .balanced ∨ pre = .ultraZk) && decide (Pf.bounds.shards = 1) &&
    decide (Pf.bounds.messages = 0) && Pf.rejectInactivePreprocessed

theorem tiling2PinnedProfileB_spec {Pf : Profile} {pre : Preset}
    (h : tiling2PinnedProfileB Pf pre = true) :
    (pre = .balanced ∨ pre = .ultraZk) ∧ Pf.bounds.shards = 1 ∧ Pf.bounds.messages = 0 ∧
      Pf.rejectInactivePreprocessed = true := by
  simp only [tiling2PinnedProfileB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-! ## The profile of a pinned tiling2 hop

Hops 2 and 3 are verified by the next hop's circuit, `StarkVerifier::verify_batch_at` of
`MultiStark/MultiStark/Modules/StarkVerifierOuterHop.lean`, the same verifier that verifies hop 1
inside hop 2. Lane `hop1seg` models that verifier at the compact preset as `segHopProfile`
(`SegOuterProfile.lean`). `tiling2HopProfile` is that profile with the three fields a tiling2 key
changes, each with the circuit line that motivates it (by reading; no theorem relates the
circuit's checks to a CertiFRI `Profile`):

* one shard: the unsegmented-ROM gate, `circuit_has_unsegmented_rom` / `sys_has_unsegmented_rom`
  (`StarkVerifierOuterHop.lean:3614-3660`), measured `true` on the hop keys by
  `Scripts/CheckTiling2Keys.lean`;
* no message: closure messages only at MEMSEG or ROM widths, `assert_closure_widths_ok` (`:3395`),
  none on a tiling2 key;
* inactive fixed tables rejected: an inactive circuit must have no preprocessed index,
  `select_active_prep` (`:542-553`, the pattern `OptIdx::NoIdx` at `b = 0`);

and the row budgets recomputed at one shard and no message. The FRI parameters stay those of
`segHopProfile` (`FriParams.ultraCompact400KBZk`); the circuit admits them as its `Preset.ultraZk`
tuple (`:3809-3829`), and `pinnedGateOk` checks that the key's are equal to them. -/

/-- The size bounds of a pinned tiling2 hop: `aiurSizeBounds` at one shard and no message. -/
def tiling2HopSizeBounds (key : Key) : BatchBounds :=
  { Ix.Cert.MultiStark.Pinned.aiurSizeBounds key with shards := 1, messages := 0 }

/-- The bounds of a pinned tiling2 hop: the row budget at the compact preset's list bound and the
largest admissible lookup-row budget at those size bounds (as `segHopBounds`). -/
def tiling2HopBounds (key : Key) (sys : System Goldilocks Digest) : BatchBounds :=
  { tiling2HopSizeBounds key with
    rows := segRowsBudget Preset.ultraZk.listBound
    lookupRows := Ix.Cert.MultiStark.Pinned.lookupRowsBudget sys (tiling2HopSizeBounds key) }

/-- **The profile of a pinned tiling2 hop (hops 2 and 3)**: `segHopProfile` with the bounds of a
tiling2 hop and inactive fixed tables rejected. -/
def tiling2HopProfile (key : Key) (sys : System Goldilocks Digest) : Profile :=
  { segHopProfile key sys with
    bounds := tiling2HopBounds key sys
    rejectInactivePreprocessed := true }

/-- The profile facts of a pinned hop package hold at `tiling2HopProfile` and the compact
preset. -/
theorem tiling2HopProfile_profileB (key : Key) (sys : System Goldilocks Digest) :
    tiling2PinnedProfileB (tiling2HopProfile key sys) .ultraZk = true := by
  simp [tiling2PinnedProfileB, tiling2HopProfile, tiling2HopBounds, tiling2HopSizeBounds]

/-! ## Axiom fences -/

/-- info: 'Ix.Cert.ProgramBridge.tiling2ExportRootB_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2ExportRootB_root

/-- info: 'Ix.Cert.ProgramBridge.tiling2LinkChecksOfRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2LinkChecksOfRun

/-- info: 'Ix.Cert.ProgramBridge.tiling2LinkChecksOfRunClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2LinkChecksOfRunClosed

/-- info: 'Ix.Cert.ProgramBridge.tiling2KeyChecksPinned_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2KeyChecksPinned_of_run

/-- info: 'Ix.Cert.ProgramBridge.tiling2PinnedProfileB_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2PinnedProfileB_spec

/-- info: 'Ix.Cert.ProgramBridge.tiling2HopProfile_profileB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2HopProfile_profileB

end Ix.Cert.ProgramBridge
