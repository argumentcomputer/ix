import Ix.Cert.ProgramBridge.OuterTiling2Link

/-!
# The tiling2 links from their parts

`OuterTiling2MixedLink sys T` (Option B) and `OuterTiling2SingleLink sys T` (Option C) relate a
verifying key's system `sys` and fixed traces `T` to the Lean tiling description of a program.
This file builds each from parts that are either evaluated or proved elsewhere:

* the export data that does not mention the key (`base`, the wide units and their bounds): from a
  pure builder of the export;
* the bounds that do mention the key (`size_eq`, `twoMax`, `tall`, `tallT`): the Booleans
  `tiling2MixedBoundsB` and `tiling2SingleBoundsB` below, with the heights `H`, `HT` of the Mixed
  link read off the key (`tiling2KeyHeight`);
* the agreement of every key circuit with its Lean circuit (`TilingCircuitSem`) and of the fixed
  traces with the Lean fixed matrices (`TilingFixedMatch`): hypotheses here, in the shape in which
  a circuit checker and a constructed fixed trace conclude them.

Nothing here evaluates anything about the key's circuits or the fixed trace's entries; the
definitions only arrange the parts, so that a hop package can be stated on runnable facts.
-/

set_option autoImplicit false

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark GoldilocksExt3
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.IxVMBridge
open Aiur.Tiling hiding Circuit Lookup System
open Aiur.Tiling.SingleCircuit (compactSystemAirs pack)

/-- The height of the fixed trace of key circuit `i`. -/
def tiling2KeyHeight (sys : System Goldilocks Digest) (i : Nat) : Nat :=
  (sys.circuits.getD i default).preprocessedHeight

/-! ## Option B (Mixed) -/

/-- **The bounds of the Mixed link that mention the key**, with the heights read off the key:
the circuit count, the two-adicity bound, every shard's shadow fits its circuit's height, every
table fits its circuit's height. `nWide` is the number of wide units. -/
def tiling2MixedBoundsB (sys : System Goldilocks Digest) (base : Tiling2ExportBase)
    (nWide : Nat) : Bool :=
  decide (sys.circuits.size = base.S.shards.length + nWide + base.tables.length) &&
  decide (sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) &&
  decide (∀ k, k < base.S.shards.length →
    ((base.S.layout k).shadow base.S.width).places.length ≤ tiling2KeyHeight sys k) &&
  decide (∀ t, ∀ ht : t < base.tables.length,
    (base.tables[t]'ht).rows ≤ tiling2KeyHeight sys (base.S.shards.length + nWide + t))

theorem tiling2MixedBounds_of_checkB {sys : System Goldilocks Digest}
    {base : Tiling2ExportBase} {nWide : Nat}
    (h : tiling2MixedBoundsB sys base nWide = true) :
    sys.circuits.size = base.S.shards.length + nWide + base.tables.length ∧
    sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) ∧
    (∀ k < base.S.shards.length,
      ((base.S.layout k).shadow base.S.width).places.length ≤ tiling2KeyHeight sys k) ∧
    (∀ t Tb, base.tables[t]? = some Tb →
      Tb.rows ≤ tiling2KeyHeight sys (base.S.shards.length + nWide + t)) := by
  unfold tiling2MixedBoundsB at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsz, htwo⟩, htall⟩, htallT⟩ := h
  refine ⟨of_decide_eq_true hsz, of_decide_eq_true htwo, of_decide_eq_true htall,
    fun t Tb hT => ?_⟩
  obtain ⟨ht, rfl⟩ := List.getElem?_eq_some_iff.mp hT
  exact of_decide_eq_true htallT t ht

/-- **The Mixed link from its parts.** `base` to `parts` are the fields of the export that do not
mention the key; `hB` is the key-side Boolean; `hsem` is the conclusion of a circuit check on the
three families of key circuits (shards, wide units, tables, in key order); `shardFixed`,
`wideFixed`, `tableFixed` are the conclusions about the fixed trace `T`, at the key's heights. -/
def OuterTiling2MixedLink.ofChecks {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (base : Tiling2ExportBase) (wideUnits : List (Periodic.WideUnit Fp))
    (wideIn : ∀ u ∈ wideUnits, u.chip ∈ base.plan.singles)
    (wideOk : Periodic.checkMixed base.S base.idOf base.ν base.tables wideUnits = true)
    (capacity : Aiur.Tiling.Bridge.capacityRowsU base.units base.S.system +
      Periodic.mixedRows wideUnits ≤ 2 ^ 39)
    (lookups : Aiur.Tiling.Bridge.capacityLookupsU base.units base.S.system +
      Periodic.mixedLookups wideUnits < base.bound)
    (parts : (base.S.system.enumerate base.S.system.lookupCount).length + 1 +
      (base.tables.map (·.parts.length)).sum + Periodic.mixedPartCount wideUnits < base.bound)
    (hB : tiling2MixedBoundsB sys base wideUnits.length = true)
    (hsem :
      (∀ k < base.S.shards.length,
        TilingCircuitSem (sys.circuits.getD k default) (base.S.circuit k)) ∧
      (∀ t (ht : t < wideUnits.length),
        TilingCircuitSem (sys.circuits.getD (base.S.shards.length + t) default)
          ((wideUnits[t]'ht).circuit base.idOf base.S.buses base.S.width)) ∧
      (∀ t (ht : t < base.tables.length),
        TilingCircuitSem
          (sys.circuits.getD (base.S.shards.length + wideUnits.length + t) default)
          ((base.tables[t]'ht).circuit base.S.width)))
    (shardFixed : ∀ k < base.S.shards.length,
      TilingFixedMatch sys T k (tiling2KeyHeight sys k) (base.S.fixedAt (base.S.layout k)))
    (wideFixed : ∀ t (ht : t < wideUnits.length),
      TilingFixedMatch sys T (base.S.shards.length + t) (wideUnits[t]'ht).rows
        (fun r j => if j = 0 then (((wideUnits[t]'ht).keyBase + r : Nat) : Fp) else 0))
    (tableFixed : ∀ t (ht : t < base.tables.length),
      TilingFixedMatch sys T (base.S.shards.length + wideUnits.length + t)
        (tiling2KeyHeight sys (base.S.shards.length + wideUnits.length + t))
        ((base.tables[t]'ht).fixedAt base.S.buses)) :
    OuterTiling2MixedLink sys T where
  base := base
  wideUnits := wideUnits
  wideIn := wideIn
  wideOk := wideOk
  capacity := capacity
  lookups := lookups
  parts := parts
  H := fun k => tiling2KeyHeight sys k
  HT := fun t => tiling2KeyHeight sys (base.S.shards.length + wideUnits.length + t)
  tall := (tiling2MixedBounds_of_checkB hB).2.2.1
  tallT := (tiling2MixedBounds_of_checkB hB).2.2.2
  twoMax := (tiling2MixedBounds_of_checkB hB).2.1
  size_eq := (tiling2MixedBounds_of_checkB hB).1
  shardSem := hsem.1
  shardFixed := shardFixed
  wideSem := hsem.2.1
  wideFixed := wideFixed
  tableSem := hsem.2.2
  tableFixed := tableFixed

/-! ## Option C (Single) -/

/-- **The bounds of the Single link that mention the key or the packing**: one circuit, the
two-adicity bound, every shard's shadow fits `H k ≤ rows`, every table fits `HT t ≤ rows`. -/
def tiling2SingleBoundsB (sys : System Goldilocks Digest) (base : Tiling2ExportBase)
    (H HT : Nat → Nat) (rows : Nat) : Bool :=
  decide (sys.circuits.size = 1) &&
  decide (sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) &&
  decide (∀ k, k < base.S.shards.length →
    ((base.S.layout k).shadow base.S.width).places.length ≤ H k ∧ H k ≤ rows) &&
  decide (∀ t, ∀ ht : t < base.tables.length, (base.tables[t]'ht).rows ≤ HT t ∧ HT t ≤ rows)

theorem tiling2SingleBounds_of_checkB {sys : System Goldilocks Digest}
    {base : Tiling2ExportBase} {H HT : Nat → Nat} {rows : Nat}
    (h : tiling2SingleBoundsB sys base H HT rows = true) :
    sys.circuits.size = 1 ∧
    sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks) ∧
    (∀ k < base.S.shards.length,
      ((base.S.layout k).shadow base.S.width).places.length ≤ H k ∧ H k ≤ rows) ∧
    (∀ t, ∀ ht : t < base.tables.length, (base.tables[t]'ht).rows ≤ HT t ∧ HT t ≤ rows) := by
  unfold tiling2SingleBoundsB at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsz, htwo⟩, htall⟩, htallT⟩ := h
  exact ⟨of_decide_eq_true hsz, of_decide_eq_true htwo, of_decide_eq_true htall,
    of_decide_eq_true htallT⟩

/-- **The Single link from its parts.** -/
def OuterTiling2SingleLink.ofChecks {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (base : Tiling2ExportBase)
    (capacity : Aiur.Tiling.Bridge.capacityRowsU base.units base.S.system ≤ 2 ^ 39)
    (lookups : Aiur.Tiling.Bridge.capacityLookupsU base.units base.S.system < base.bound)
    (parts : (base.S.system.enumerate base.S.system.lookupCount).length + 1 +
      (base.tables.map (·.parts.length)).sum < base.bound)
    (H HT : Nat → Nat) (rows : Nat)
    (hB : tiling2SingleBoundsB sys base H HT rows = true)
    (packedSem : TilingCircuitSem (sys.circuits.getD 0 default)
      (pack (compactSystemAirs base.S H base.tables HT) rows).circuit)
    (packedFixed : TilingFixedMatch sys T 0 rows
      (pack (compactSystemAirs base.S H base.tables HT) rows).fixed) :
    OuterTiling2SingleLink sys T where
  base := base
  capacity := capacity
  lookups := lookups
  parts := parts
  H := H
  HT := HT
  rows := rows
  tall := fun k hk => ((tiling2SingleBounds_of_checkB hB).2.2.1 k hk).1
  tallT := fun t Tb hT => by
    obtain ⟨ht, rfl⟩ := List.getElem?_eq_some_iff.mp hT
    exact ((tiling2SingleBounds_of_checkB hB).2.2.2 t ht).1
  shardsFit := fun k hk => ((tiling2SingleBounds_of_checkB hB).2.2.1 k hk).2
  tablesFit := fun t ht => ((tiling2SingleBounds_of_checkB hB).2.2.2 t ht).2
  twoMax := (tiling2SingleBounds_of_checkB hB).2.1
  size_eq := (tiling2SingleBounds_of_checkB hB).1
  packedSem := packedSem
  packedFixed := packedFixed

@[simp] theorem OuterTiling2MixedLink.ofChecks_base {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (base : Tiling2ExportBase)
    (wideUnits : List (Periodic.WideUnit Fp)) (wideIn) (wideOk) (capacity) (lookups) (parts)
    (hB) (hsem) (shardFixed) (wideFixed) (tableFixed) :
    (OuterTiling2MixedLink.ofChecks (sys := sys) (T := T) base wideUnits wideIn wideOk capacity
      lookups parts hB hsem shardFixed wideFixed tableFixed).base = base :=
  rfl

/-! ## The parts of a Mixed link as one record -/

/-- **What a run establishes about a Mixed link for `(sys, T)`**: the export that does not mention
the key, the key-side bounds, and the conclusions of the circuit check and of the fixed-trace
construction. `link` is the `OuterTiling2MixedLink`. -/
structure Tiling2MixedLinkChecks (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) where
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
  bounds : tiling2MixedBoundsB sys base wideUnits.length = true
  sem :
    (∀ k < base.S.shards.length,
      TilingCircuitSem (sys.circuits.getD k default) (base.S.circuit k)) ∧
    (∀ t (ht : t < wideUnits.length),
      TilingCircuitSem (sys.circuits.getD (base.S.shards.length + t) default)
        ((wideUnits[t]'ht).circuit base.idOf base.S.buses base.S.width)) ∧
    (∀ t (ht : t < base.tables.length),
      TilingCircuitSem
        (sys.circuits.getD (base.S.shards.length + wideUnits.length + t) default)
        ((base.tables[t]'ht).circuit base.S.width))
  shardFixed : ∀ k < base.S.shards.length,
    TilingFixedMatch sys T k (tiling2KeyHeight sys k) (base.S.fixedAt (base.S.layout k))
  wideFixed : ∀ t (ht : t < wideUnits.length),
    TilingFixedMatch sys T (base.S.shards.length + t) (wideUnits[t]'ht).rows
      (fun r j => if j = 0 then (((wideUnits[t]'ht).keyBase + r : Nat) : Fp) else 0)
  tableFixed : ∀ t (ht : t < base.tables.length),
    TilingFixedMatch sys T (base.S.shards.length + wideUnits.length + t)
      (tiling2KeyHeight sys (base.S.shards.length + wideUnits.length + t))
      ((base.tables[t]'ht).fixedAt base.S.buses)

/-- The Mixed link of a record of checks. -/
def Tiling2MixedLinkChecks.link {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (c : Tiling2MixedLinkChecks sys T) : OuterTiling2MixedLink sys T :=
  .ofChecks c.base c.wideUnits c.wideIn c.wideOk c.capacity c.lookups c.parts c.bounds c.sem
    c.shardFixed c.wideFixed c.tableFixed

@[simp] theorem Tiling2MixedLinkChecks.link_base {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (c : Tiling2MixedLinkChecks sys T) : c.link.base = c.base :=
  rfl

@[simp] theorem OuterTiling2SingleLink.ofChecks_base {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (base : Tiling2ExportBase)
    (capacity) (lookups) (parts) (H HT : Nat → Nat) (rows : Nat)
    (hB) (packedSem) (packedFixed) :
    (OuterTiling2SingleLink.ofChecks (sys := sys) (T := T) base capacity lookups parts
      H HT rows hB packedSem packedFixed).base = base :=
  rfl

/-! ## The parts of a Single link as one record -/

/-- **What a run establishes about a Single (`SingleCircuit`, Option C) link for `(sys, T)`**:
the key-independent export base, key-side packing bounds, packed circuit semantics, and fixed-trace
match. `link` is the `OuterTiling2SingleLink`. -/
structure Tiling2SingleLinkChecks (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) where
  base : Tiling2ExportBase
  capacity : Aiur.Tiling.Bridge.capacityRowsU base.units base.S.system ≤ 2 ^ 39
  lookups : Aiur.Tiling.Bridge.capacityLookupsU base.units base.S.system < base.bound
  parts : (base.S.system.enumerate base.S.system.lookupCount).length + 1 +
    (base.tables.map (·.parts.length)).sum < base.bound
  H : Nat → Nat
  HT : Nat → Nat
  rows : Nat
  bounds : tiling2SingleBoundsB sys base H HT rows = true
  packedSem : TilingCircuitSem (sys.circuits.getD 0 default)
    (pack (compactSystemAirs base.S H base.tables HT) rows).circuit
  packedFixed : TilingFixedMatch sys T 0 rows
    (pack (compactSystemAirs base.S H base.tables HT) rows).fixed

/-- The Single link of a record of checks. -/
def Tiling2SingleLinkChecks.link {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (c : Tiling2SingleLinkChecks sys T) : OuterTiling2SingleLink sys T :=
  .ofChecks c.base c.capacity c.lookups c.parts c.H c.HT c.rows c.bounds c.packedSem c.packedFixed

@[simp] theorem Tiling2SingleLinkChecks.link_base {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (c : Tiling2SingleLinkChecks sys T) : c.link.base = c.base :=
  rfl

/-! ## Axiom fences -/

/-- info: 'Ix.Cert.ProgramBridge.OuterTiling2MixedLink.ofChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OuterTiling2MixedLink.ofChecks

/-- info: 'Ix.Cert.ProgramBridge.OuterTiling2SingleLink.ofChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OuterTiling2SingleLink.ofChecks

/-- info: 'Ix.Cert.ProgramBridge.Tiling2SingleLinkChecks.link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Tiling2SingleLinkChecks.link

end Ix.Cert.ProgramBridge
