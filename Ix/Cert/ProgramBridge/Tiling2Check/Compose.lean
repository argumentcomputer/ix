import Ix.Cert.ProgramBridge.OuterTiling2Assemble
import Ix.Cert.ProgramBridge.OuterTiling2FixedRoot
import Ix.Cert.ProgramBridge.Tiling2FastColumns
import Ix.Cert.ProgramBridge.Tiling2Check.BuildBase
import Ix.Cert.ProgramBridge.Tiling2Check.Links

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

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Exec.Stark
open CertiFri.P3.Wire (Key decodeKey)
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

/-! ## Axiom fences -/

/-- info: 'Ix.Cert.ProgramBridge.tiling2ExportRootB_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2ExportRootB_root

/-- info: 'Ix.Cert.ProgramBridge.tiling2LinkChecksOfRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2LinkChecksOfRun

/-- info: 'Ix.Cert.ProgramBridge.tiling2KeyChecksPinned_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2KeyChecksPinned_of_run

/-- info: 'Ix.Cert.ProgramBridge.tiling2PinnedProfileB_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2PinnedProfileB_spec

end Ix.Cert.ProgramBridge
