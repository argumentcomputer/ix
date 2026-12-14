import Ix.Cert.ProgramBridge.Tiling2Check.SemCheck

set_option autoImplicit false

/-! # The `TilingCircuitSem` fields of the tiling2 links, from Boolean checks

`OuterTiling2MixedLink` asks for `TilingCircuitSem` of every circuit of the system in three
families: the narrow shards (`shardSem`), the wide units (`wideSem`) and the compact tables
(`tableSem`). Here is one Boolean per family, `tilingCircuitSemB` on each of its circuits at the
position the link gives it, with the theorem that returns the field in the link's own shape.
`mixedSemB` is the three together.

`OuterTiling2SingleLink` has one such field, `packedSem`, on circuit `0`; it is
`tilingCircuitSem_of_checkB` itself, at
`C := (pack (compactSystemAirs base.S H base.tables HT) rows).circuit`.

The Booleans take the pieces of the link they read (`S`, `idOf`, the wide units, the tables)
rather than a link, so they can be evaluated before a link exists.
-/

namespace Ix.Cert.ProgramBridge

open CertiFri CertiFri.P3 CertiFri.Stark
open Ix.Cert.MultiStark (Fp)

/-- `tilingCircuitSemB` on every narrow shard: circuit `k` against `S.circuit k`. -/
def shardSemB (sys : System Goldilocks Digest) (S : Aiur.Tiling.Periodic.Sharded Fp) : Bool :=
  (List.range S.shards.length).all fun k =>
    tilingCircuitSemB (sys.circuits.getD k default) (S.circuit k)

/-- The field `shardSem` of `OuterTiling2MixedLink`. -/
theorem shardSem_of_checkB {sys : System Goldilocks Digest}
    {S : Aiur.Tiling.Periodic.Sharded Fp} (h : shardSemB sys S = true) :
    ∀ k < S.shards.length, TilingCircuitSem (sys.circuits.getD k default) (S.circuit k) := by
  intro k hk
  exact tilingCircuitSem_of_checkB (List.all_eq_true.mp h k (List.mem_range.mpr hk))

/-- `tilingCircuitSemB` on every wide unit: circuit `S.shards.length + t` against the circuit of
unit `t`. -/
def wideSemB (sys : System Goldilocks Digest) (S : Aiur.Tiling.Periodic.Sharded Fp)
    (idOf : String → ℕ) (wideUnits : List (Aiur.Tiling.Periodic.WideUnit Fp)) : Bool :=
  (List.range wideUnits.length).all fun t =>
    match wideUnits[t]? with
    | some u =>
      tilingCircuitSemB (sys.circuits.getD (S.shards.length + t) default)
        (u.circuit idOf S.buses S.width)
    | none => true

/-- The field `wideSem` of `OuterTiling2MixedLink`. -/
theorem wideSem_of_checkB {sys : System Goldilocks Digest}
    {S : Aiur.Tiling.Periodic.Sharded Fp} {idOf : String → ℕ}
    {wideUnits : List (Aiur.Tiling.Periodic.WideUnit Fp)}
    (h : wideSemB sys S idOf wideUnits = true) :
    ∀ t (ht : t < wideUnits.length),
      TilingCircuitSem (sys.circuits.getD (S.shards.length + t) default)
        ((wideUnits[t]'ht).circuit idOf S.buses S.width) := by
  intro t ht
  have ht' := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simp only [List.getElem?_eq_getElem ht] at ht'
  exact tilingCircuitSem_of_checkB ht'

/-- `tilingCircuitSemB` on every compact table: circuit `S.shards.length + nWide + t` against
the circuit of table `t`. -/
def tableSemB (sys : System Goldilocks Digest) (S : Aiur.Tiling.Periodic.Sharded Fp)
    (nWide : ℕ) (tables : List (Aiur.Tiling.Periodic.Compact Fp)) : Bool :=
  (List.range tables.length).all fun t =>
    match tables[t]? with
    | some T =>
      tilingCircuitSemB (sys.circuits.getD (S.shards.length + nWide + t) default)
        (T.circuit S.width)
    | none => true

/-- The field `tableSem` of `OuterTiling2MixedLink` (at `nWide := wideUnits.length`). -/
theorem tableSem_of_checkB {sys : System Goldilocks Digest}
    {S : Aiur.Tiling.Periodic.Sharded Fp} {nWide : ℕ}
    {tables : List (Aiur.Tiling.Periodic.Compact Fp)}
    (h : tableSemB sys S nWide tables = true) :
    ∀ t (ht : t < tables.length),
      TilingCircuitSem (sys.circuits.getD (S.shards.length + nWide + t) default)
        ((tables[t]'ht).circuit S.width) := by
  intro t ht
  have ht' := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simp only [List.getElem?_eq_getElem ht] at ht'
  exact tilingCircuitSem_of_checkB ht'

/-- The three families of an Option B system at once. -/
def mixedSemB (sys : System Goldilocks Digest) (S : Aiur.Tiling.Periodic.Sharded Fp)
    (idOf : String → ℕ) (wideUnits : List (Aiur.Tiling.Periodic.WideUnit Fp))
    (tables : List (Aiur.Tiling.Periodic.Compact Fp)) : Bool :=
  shardSemB sys S && wideSemB sys S idOf wideUnits && tableSemB sys S wideUnits.length tables

/-- **The three `TilingCircuitSem` fields of `OuterTiling2MixedLink` from one Boolean.** -/
theorem mixedSem_of_checkB {sys : System Goldilocks Digest}
    {S : Aiur.Tiling.Periodic.Sharded Fp} {idOf : String → ℕ}
    {wideUnits : List (Aiur.Tiling.Periodic.WideUnit Fp)}
    {tables : List (Aiur.Tiling.Periodic.Compact Fp)}
    (h : mixedSemB sys S idOf wideUnits tables = true) :
    (∀ k < S.shards.length, TilingCircuitSem (sys.circuits.getD k default) (S.circuit k)) ∧
    (∀ t (ht : t < wideUnits.length),
      TilingCircuitSem (sys.circuits.getD (S.shards.length + t) default)
        ((wideUnits[t]'ht).circuit idOf S.buses S.width)) ∧
    (∀ t (ht : t < tables.length),
      TilingCircuitSem (sys.circuits.getD (S.shards.length + wideUnits.length + t) default)
        ((tables[t]'ht).circuit S.width)) := by
  simp only [mixedSemB, Bool.and_eq_true] at h
  exact ⟨shardSem_of_checkB h.1.1, wideSem_of_checkB h.1.2, tableSem_of_checkB h.2⟩

/-- info: 'Ix.Cert.ProgramBridge.mixedSem_of_checkB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mixedSem_of_checkB

end Ix.Cert.ProgramBridge
