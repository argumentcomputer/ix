import Ix.Cert.ProgramBridge.Tiling2Check.Build

set_option autoImplicit false

/-! # `Tiling2ExportBase` from the pure builder

`Tiling2Core.toBase` packs the builder's core (`Tiling2Check/Build.lean`) into the
`Tiling2ExportBase` of `OuterTiling2Link.lean`, and `buildTiling2Mixed` returns the part of
`OuterTiling2MixedLink` that does not mention the verifying key.

This file is written against the restated base, in which
`certified : Physical.Prepared.DepthCertified compiled prepared cfg` and
`enablesOk : ∀ c ∈ plan.singles, checkEnables bound c = true ∨ checkChipEnables c = true`.
It does not elaborate against the base with the strict certificate and `checkEnables` alone:
those two fields are false for the shipped fixed-hop programs.

Sorry-free; axioms within `[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Cert.ProgramBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Ix.Cert.MultiStark (Fp)
open Aiur.Tiling hiding Circuit Lookup System
open Aiur.Tiling.Bridge (encode unitCircuit unitOk checkEnables checkChipEnables)

/-- **The export base of a core.** Every field is a field or a theorem of the core. -/
def Tiling2Core.toBase {source : Generic.Source Fp} {entries : List String}
    (K : Tiling2Core source entries) : Tiling2ExportBase where
  source := source
  entries := entries
  specialized := K.compiled.specialized
  compiled := K.compiled.compiled
  prepared := K.compiled.prepared
  cfg := K.compiled.cfg
  certified := K.depthCertified
  id := t2Id
  plan := K.plan
  activated := K.activated
  callables := K.callables
  idOf := K.idOf
  hid := K.hid
  S := K.S
  ok := K.ok
  units := K.units
  chipsIn := K.chipsIn
  unrolled := K.unrolled
  wide := K.wide
  groups := K.groups
  circuits := K.circuits
  wideEq := K.wideEq
  lenG := K.lenG
  merged := K.merged
  ν := t2ν
  tables := K.tables
  tablesOk := K.tablesOk
  mapsIn := K.mapsIn
  bound := K.bound
  hbound := K.hbound
  tags := K.tags
  codesBound := K.codesBound
  labels := K.labels
  shadowBound := K.shadowBound
  ids := K.ids
  hbits := K.hbits
  enablesOk := K.enablesFast

/-- The part of `OuterTiling2MixedLink` that does not mention the key. -/
structure Tiling2MixedExport where
  base : Tiling2ExportBase
  wideUnits : List (Periodic.WideUnit Fp)
  wideIn : ∀ u ∈ wideUnits, u.chip ∈ base.plan.singles
  wideOk : Periodic.checkMixed base.S base.idOf base.ν base.tables wideUnits = true
  capacity : Aiur.Tiling.Bridge.capacityRowsU base.units base.S.system +
    Periodic.mixedRows wideUnits ≤ 2 ^ 39
  lookups : Aiur.Tiling.Bridge.capacityLookupsU base.units base.S.system +
    Periodic.mixedLookups wideUnits < base.bound
  parts : (base.S.system.enumerate base.S.system.lookupCount).length + 1 +
    (base.tables.map (·.parts.length)).sum + Periodic.mixedPartCount wideUnits < base.bound

/-- The key-independent part of the Mixed link of a core. With no wide units this is also what
the Single link needs (`base`, and the bounds with `wideUnits = []`). -/
def Tiling2Core.toMixedExport {source : Generic.Source Fp} {entries : List String}
    (K : Tiling2Core source entries) : Tiling2MixedExport where
  base := K.toBase
  wideUnits := K.wideUnits
  wideIn := K.wideIn
  wideOk := K.wideOk
  capacity := K.capacity
  lookups := K.lookups
  parts := K.parts

/-- **The pure builder of the key-independent part of a `LeanTiling2V1` Mixed link**, from the
program source, its entries and the exporter's configuration. -/
def buildTiling2Mixed (source : Generic.Source Fp) (entries : List String) (input : Tiling2Input) :
    Except String Tiling2MixedExport :=
  (buildTiling2Core source entries input).map Tiling2Core.toMixedExport

/-- An accepted build is the export of a core of the same source and entries. -/
theorem buildTiling2Mixed_core {source : Generic.Source Fp} {entries : List String}
    {input : Tiling2Input} {E : Tiling2MixedExport}
    (h : buildTiling2Mixed source entries input = .ok E) :
    ∃ K : Tiling2Core source entries,
      buildTiling2Core source entries input = .ok K ∧ E = K.toMixedExport := by
  unfold buildTiling2Mixed at h
  cases hK : buildTiling2Core source entries input with
  | error e => rw [hK] at h; exact absurd h (by simp [Except.map])
  | ok K =>
    rw [hK] at h
    exact ⟨K, rfl, by simpa [Except.map] using h.symm⟩

theorem buildTiling2Mixed_source {source : Generic.Source Fp} {entries : List String}
    {input : Tiling2Input} {E : Tiling2MixedExport}
    (h : buildTiling2Mixed source entries input = .ok E) : E.base.source = source := by
  obtain ⟨K, _, rfl⟩ := buildTiling2Mixed_core h
  rfl

theorem buildTiling2Mixed_entries {source : Generic.Source Fp} {entries : List String}
    {input : Tiling2Input} {E : Tiling2MixedExport}
    (h : buildTiling2Mixed source entries input = .ok E) : E.base.entries = entries := by
  obtain ⟨K, _, rfl⟩ := buildTiling2Mixed_core h
  rfl

/-- `eids` of `Tiling2RootSpec K.toBase` for every root on the entry's channel. -/
theorem Tiling2Core.toBase_exportedIds {source : Generic.Source Fp} {entries : List String}
    (K : Tiling2Core source entries) {root : Message Fp} (h : root.channel = K.entry) :
    Aiur.Tiling.Claims.ExportedIds K.toBase.compiled K.toBase.prepared K.toBase.cfg
      K.toBase.callables K.toBase.bound root :=
  K.exportedIds h

/-! ## Axiom audit -/

/-- info: 'Ix.Cert.ProgramBridge.Tiling2Core.toBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.ProgramBridge.Tiling2Core.toBase

/-- info: 'Ix.Cert.ProgramBridge.buildTiling2Mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.ProgramBridge.buildTiling2Mixed

/-- info: 'Ix.Cert.ProgramBridge.buildTiling2Mixed_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.ProgramBridge.buildTiling2Mixed_source

end Ix.Cert.ProgramBridge
