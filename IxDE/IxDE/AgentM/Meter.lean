import IxDE.AgentM.Wire

/-!
# `IxDE.AgentM.Meter` — 12-D Restart-Safe `Meter`, Disjoint Accounting & Reserved `Stop` Lane

Implements the IxDE 0.7 §6.1 / §7.3 resource accounting model:
1. **12-D `Meter` (including `cloudCents : UInt64`):**
   Exact 12 `UInt64` dimensions:
   `localOps`, `kernelTicks`, `checkedBytes`, `projectionCpuMillis`, `projectionWallMillis`,
   `projectionPeakRssBytes`, `inputTokens`, `outputTokens`, `cloudCents`,
   `externalReserved`, `externalSettled`, `spawnedChildGrants`.
   Proved reflexive, transitive, and antisymmetric (`Meter.le_refl`, `Meter.le_trans`,
   `Meter.le_antisymm`) with overflow-safe `checkedAdd`, `checkedSub`, `checkedScale`,
   and canonical 96-byte binary codec (ZERO JSON).
2. **Disjoint Budget Accounting (`BudgetAccount`):**
   Enforces the invariant **`charged + reserved + delegated ≤ grant`** across every transition
   (`reserve`, `settle`, `releaseReservation`, `delegate`, `reclaimDelegated`), with machine-checked
   preservation proofs.
3. **Reserved `Stop` / Failure / Settlement Lane (`ControlOp`):**
   Kernel-proved theorem **`stopLane_never_blocked`**: `.stop`, `.recordFailure`,
   `.settlePending`, and `.emergencyTerminateInfra` ALWAYS succeed even when `charged = grant`
   (0 remaining `cloudCents`/token/op budget!) and under arbitrary inbox flooding, while
   preserving `BudgetAccount.WellFormed`.

Zero `sorry`, zero Mathlib, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxDE.AgentM

/-! ## 1. 12-D `Meter` Structure & Partial Order -/

/-- 12-dimensional restart-safe resource meter (all `UInt64`, including `cloudCents`). -/
structure Meter where
  localOps               : UInt64 := 0
  kernelTicks            : UInt64 := 0
  checkedBytes           : UInt64 := 0
  projectionCpuMillis    : UInt64 := 0
  projectionWallMillis   : UInt64 := 0
  projectionPeakRssBytes : UInt64 := 0
  inputTokens            : UInt64 := 0
  outputTokens           : UInt64 := 0
  cloudCents             : UInt64 := 0
  externalReserved       : UInt64 := 0
  externalSettled        : UInt64 := 0
  spawnedChildGrants     : UInt64 := 0
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Meter

def zero : Meter := {}

def isZero (m : Meter) : Bool := m == zero

/-- Componentwise partial order on all 12 axes (`Prop`). -/
structure Le (a b : Meter) : Prop where
  localOps               : a.localOps ≤ b.localOps
  kernelTicks            : a.kernelTicks ≤ b.kernelTicks
  checkedBytes           : a.checkedBytes ≤ b.checkedBytes
  projectionCpuMillis    : a.projectionCpuMillis ≤ b.projectionCpuMillis
  projectionWallMillis   : a.projectionWallMillis ≤ b.projectionWallMillis
  projectionPeakRssBytes : a.projectionPeakRssBytes ≤ b.projectionPeakRssBytes
  inputTokens            : a.inputTokens ≤ b.inputTokens
  outputTokens           : a.outputTokens ≤ b.outputTokens
  cloudCents             : a.cloudCents ≤ b.cloudCents
  externalReserved       : a.externalReserved ≤ b.externalReserved
  externalSettled        : a.externalSettled ≤ b.externalSettled
  spawnedChildGrants     : a.spawnedChildGrants ≤ b.spawnedChildGrants

/-- Executable componentwise `≤` check on all 12 axes. -/
def leB (a b : Meter) : Bool :=
  decide (a.localOps ≤ b.localOps) &&
  decide (a.kernelTicks ≤ b.kernelTicks) &&
  decide (a.checkedBytes ≤ b.checkedBytes) &&
  decide (a.projectionCpuMillis ≤ b.projectionCpuMillis) &&
  decide (a.projectionWallMillis ≤ b.projectionWallMillis) &&
  decide (a.projectionPeakRssBytes ≤ b.projectionPeakRssBytes) &&
  decide (a.inputTokens ≤ b.inputTokens) &&
  decide (a.outputTokens ≤ b.outputTokens) &&
  decide (a.cloudCents ≤ b.cloudCents) &&
  decide (a.externalReserved ≤ b.externalReserved) &&
  decide (a.externalSettled ≤ b.externalSettled) &&
  decide (a.spawnedChildGrants ≤ b.spawnedChildGrants)

theorem leB_iff_le {a b : Meter} : a.leB b = true ↔ a.Le b := by
  constructor
  · intro h
    simp only [leB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · intro h
    cases h
    simp only [leB, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> assumption

theorem le_refl (m : Meter) : m.Le m :=
  ⟨UInt64.le_refl _, UInt64.le_refl _, UInt64.le_refl _, UInt64.le_refl _,
   UInt64.le_refl _, UInt64.le_refl _, UInt64.le_refl _, UInt64.le_refl _,
   UInt64.le_refl _, UInt64.le_refl _, UInt64.le_refl _, UInt64.le_refl _⟩

theorem le_trans {a b c : Meter} (hab : a.Le b) (hbc : b.Le c) : a.Le c :=
  ⟨UInt64.le_trans hab.localOps hbc.localOps,
   UInt64.le_trans hab.kernelTicks hbc.kernelTicks,
   UInt64.le_trans hab.checkedBytes hbc.checkedBytes,
   UInt64.le_trans hab.projectionCpuMillis hbc.projectionCpuMillis,
   UInt64.le_trans hab.projectionWallMillis hbc.projectionWallMillis,
   UInt64.le_trans hab.projectionPeakRssBytes hbc.projectionPeakRssBytes,
   UInt64.le_trans hab.inputTokens hbc.inputTokens,
   UInt64.le_trans hab.outputTokens hbc.outputTokens,
   UInt64.le_trans hab.cloudCents hbc.cloudCents,
   UInt64.le_trans hab.externalReserved hbc.externalReserved,
   UInt64.le_trans hab.externalSettled hbc.externalSettled,
   UInt64.le_trans hab.spawnedChildGrants hbc.spawnedChildGrants⟩

theorem le_antisymm {a b : Meter} (hab : a.Le b) (hba : b.Le a) : a = b := by
  cases a; cases b
  congr 1
  · exact UInt64.le_antisymm hab.localOps hba.localOps
  · exact UInt64.le_antisymm hab.kernelTicks hba.kernelTicks
  · exact UInt64.le_antisymm hab.checkedBytes hba.checkedBytes
  · exact UInt64.le_antisymm hab.projectionCpuMillis hba.projectionCpuMillis
  · exact UInt64.le_antisymm hab.projectionWallMillis hba.projectionWallMillis
  · exact UInt64.le_antisymm hab.projectionPeakRssBytes hba.projectionPeakRssBytes
  · exact UInt64.le_antisymm hab.inputTokens hba.inputTokens
  · exact UInt64.le_antisymm hab.outputTokens hba.outputTokens
  · exact UInt64.le_antisymm hab.cloudCents hba.cloudCents
  · exact UInt64.le_antisymm hab.externalReserved hba.externalReserved
  · exact UInt64.le_antisymm hab.externalSettled hba.externalSettled
  · exact UInt64.le_antisymm hab.spawnedChildGrants hba.spawnedChildGrants

theorem zero_le (m : Meter) : zero.Le m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)

/-! ## 2. Fail-Closed Overflow-Checked Arithmetic -/

/-- Exact overflow-checked `UInt64` addition: succeeds iff `a.toNat + b.toNat < 2^64`. -/
def addU64? (a b : UInt64) : Option UInt64 :=
  if a.toNat + b.toNat < UInt64.size then some (a + b) else none

/-- Exact underflow-checked `UInt64` subtraction: succeeds iff `b ≤ a`. -/
def subU64? (a b : UInt64) : Option UInt64 :=
  if b ≤ a then some (a - b) else none

/-- Exact overflow-checked `UInt64` multiplication: succeeds iff `a.toNat * b.toNat < 2^64`. -/
def mulU64? (a b : UInt64) : Option UInt64 :=
  if a.toNat * b.toNat < UInt64.size then some (a * b) else none

theorem addU64?_some_iff {a b c : UInt64} :
    addU64? a b = some c ↔ a.toNat + b.toNat < UInt64.size ∧ c.toNat = a.toNat + b.toNat := by
  unfold addU64?
  constructor
  · intro h
    split at h
    · rename_i hlt
      cases h
      refine ⟨hlt, ?_⟩
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hlt]
    · cases h
  · rintro ⟨hlt, hval⟩
    simp only [hlt, ↓reduceIte, Option.some.injEq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hlt, hval]

theorem subU64?_some_iff {a b c : UInt64} :
    subU64? a b = some c ↔ b.toNat ≤ a.toNat ∧ c.toNat = a.toNat - b.toNat := by
  unfold subU64?
  constructor
  · intro h
    split at h
    · rename_i hle
      cases h
      have hle' : b.toNat ≤ a.toNat := UInt64.le_iff_toNat_le.mp hle
      exact ⟨hle', UInt64.toNat_sub_of_le a b hle⟩
    · cases h
  · rintro ⟨hle, hval⟩
    have hle' : b ≤ a := UInt64.le_iff_toNat_le.mpr hle
    simp only [hle', ↓reduceIte, Option.some.injEq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le a b hle', hval]

/-- Componentwise overflow-checked addition on all 12 axes. -/
def checkedAdd (a b : Meter) : Option Meter := do
  return {
    localOps               := ← addU64? a.localOps b.localOps
    kernelTicks            := ← addU64? a.kernelTicks b.kernelTicks
    checkedBytes           := ← addU64? a.checkedBytes b.checkedBytes
    projectionCpuMillis    := ← addU64? a.projectionCpuMillis b.projectionCpuMillis
    projectionWallMillis   := ← addU64? a.projectionWallMillis b.projectionWallMillis
    projectionPeakRssBytes := ← addU64? a.projectionPeakRssBytes b.projectionPeakRssBytes
    inputTokens            := ← addU64? a.inputTokens b.inputTokens
    outputTokens           := ← addU64? a.outputTokens b.outputTokens
    cloudCents             := ← addU64? a.cloudCents b.cloudCents
    externalReserved       := ← addU64? a.externalReserved b.externalReserved
    externalSettled        := ← addU64? a.externalSettled b.externalSettled
    spawnedChildGrants     := ← addU64? a.spawnedChildGrants b.spawnedChildGrants
  }

/-- Componentwise underflow-checked subtraction on all 12 axes. -/
def checkedSub (a b : Meter) : Option Meter := do
  return {
    localOps               := ← subU64? a.localOps b.localOps
    kernelTicks            := ← subU64? a.kernelTicks b.kernelTicks
    checkedBytes           := ← subU64? a.checkedBytes b.checkedBytes
    projectionCpuMillis    := ← subU64? a.projectionCpuMillis b.projectionCpuMillis
    projectionWallMillis   := ← subU64? a.projectionWallMillis b.projectionWallMillis
    projectionPeakRssBytes := ← subU64? a.projectionPeakRssBytes b.projectionPeakRssBytes
    inputTokens            := ← subU64? a.inputTokens b.inputTokens
    outputTokens           := ← subU64? a.outputTokens b.outputTokens
    cloudCents             := ← subU64? a.cloudCents b.cloudCents
    externalReserved       := ← subU64? a.externalReserved b.externalReserved
    externalSettled        := ← subU64? a.externalSettled b.externalSettled
    spawnedChildGrants     := ← subU64? a.spawnedChildGrants b.spawnedChildGrants
  }

/-- Componentwise overflow-checked scaling by `factor`. -/
def checkedScale (m : Meter) (factor : UInt64) : Option Meter := do
  return {
    localOps               := ← mulU64? m.localOps factor
    kernelTicks            := ← mulU64? m.kernelTicks factor
    checkedBytes           := ← mulU64? m.checkedBytes factor
    projectionCpuMillis    := ← mulU64? m.projectionCpuMillis factor
    projectionWallMillis   := ← mulU64? m.projectionWallMillis factor
    projectionPeakRssBytes := ← mulU64? m.projectionPeakRssBytes factor
    inputTokens            := ← mulU64? m.inputTokens factor
    outputTokens           := ← mulU64? m.outputTokens factor
    cloudCents             := ← mulU64? m.cloudCents factor
    externalReserved       := ← mulU64? m.externalReserved factor
    externalSettled        := ← mulU64? m.externalSettled factor
    spawnedChildGrants     := ← mulU64? m.spawnedChildGrants factor
  }

/-- Componentwise maximum (join) on all 12 axes. -/
def join (a b : Meter) : Meter :=
  { localOps               := Max.max a.localOps b.localOps
    kernelTicks            := Max.max a.kernelTicks b.kernelTicks
    checkedBytes           := Max.max a.checkedBytes b.checkedBytes
    projectionCpuMillis    := Max.max a.projectionCpuMillis b.projectionCpuMillis
    projectionWallMillis   := Max.max a.projectionWallMillis b.projectionWallMillis
    projectionPeakRssBytes := Max.max a.projectionPeakRssBytes b.projectionPeakRssBytes
    inputTokens            := Max.max a.inputTokens b.inputTokens
    outputTokens           := Max.max a.outputTokens b.outputTokens
    cloudCents             := Max.max a.cloudCents b.cloudCents
    externalReserved       := Max.max a.externalReserved b.externalReserved
    externalSettled        := Max.max a.externalSettled b.externalSettled
    spawnedChildGrants     := Max.max a.spawnedChildGrants b.spawnedChildGrants }

/-- Reservation headroom also reserves its settlement marker. -/
def settlementMaximum (m : Meter) : Meter :=
  { m with externalSettled := m.externalReserved }

/-- True iff `before + required` does not overflow and fits within `budget`. -/
def fitsAfter (before required budget : Meter) : Bool :=
  match before.checkedAdd required with
  | some total => total.leB budget
  | none => false

/-! ## 3. Exact 12-Axis `Nat` Sum Invariant Helper -/

/-- Exact mathematical non-overflowing sum predicate `a + b + c ≤ g` on a single `UInt64` axis. -/
def AxisSumLe (a b c g : UInt64) : Prop :=
  a.toNat + b.toNat + c.toNat ≤ g.toNat

/-- Exact 12-axis disjoint budget invariant **`charged + reserved + delegated ≤ grant`**
    in mathematical `Nat` (so overflow is impossible because `g.toNat < 2^64`). -/
structure Sum3Le (a b c g : Meter) : Prop where
  localOps               : AxisSumLe a.localOps b.localOps c.localOps g.localOps
  kernelTicks            : AxisSumLe a.kernelTicks b.kernelTicks c.kernelTicks g.kernelTicks
  checkedBytes           : AxisSumLe a.checkedBytes b.checkedBytes c.checkedBytes g.checkedBytes
  projectionCpuMillis    : AxisSumLe a.projectionCpuMillis b.projectionCpuMillis c.projectionCpuMillis g.projectionCpuMillis
  projectionWallMillis   : AxisSumLe a.projectionWallMillis b.projectionWallMillis c.projectionWallMillis g.projectionWallMillis
  projectionPeakRssBytes : AxisSumLe a.projectionPeakRssBytes b.projectionPeakRssBytes c.projectionPeakRssBytes g.projectionPeakRssBytes
  inputTokens            : AxisSumLe a.inputTokens b.inputTokens c.inputTokens g.inputTokens
  outputTokens           : AxisSumLe a.outputTokens b.outputTokens c.outputTokens g.outputTokens
  cloudCents             : AxisSumLe a.cloudCents b.cloudCents c.cloudCents g.cloudCents
  externalReserved       : AxisSumLe a.externalReserved b.externalReserved c.externalReserved g.externalReserved
  externalSettled        : AxisSumLe a.externalSettled b.externalSettled c.externalSettled g.externalSettled
  spawnedChildGrants     : AxisSumLe a.spawnedChildGrants b.spawnedChildGrants c.spawnedChildGrants g.spawnedChildGrants

/-- Executable check of `charged + reserved + delegated ≤ grant` (overflow-free via `Nat`). -/
def sum3LeB (a b c g : Meter) : Bool :=
  decide (a.localOps.toNat + b.localOps.toNat + c.localOps.toNat ≤ g.localOps.toNat) &&
  decide (a.kernelTicks.toNat + b.kernelTicks.toNat + c.kernelTicks.toNat ≤ g.kernelTicks.toNat) &&
  decide (a.checkedBytes.toNat + b.checkedBytes.toNat + c.checkedBytes.toNat ≤ g.checkedBytes.toNat) &&
  decide (a.projectionCpuMillis.toNat + b.projectionCpuMillis.toNat + c.projectionCpuMillis.toNat ≤ g.projectionCpuMillis.toNat) &&
  decide (a.projectionWallMillis.toNat + b.projectionWallMillis.toNat + c.projectionWallMillis.toNat ≤ g.projectionWallMillis.toNat) &&
  decide (a.projectionPeakRssBytes.toNat + b.projectionPeakRssBytes.toNat + c.projectionPeakRssBytes.toNat ≤ g.projectionPeakRssBytes.toNat) &&
  decide (a.inputTokens.toNat + b.inputTokens.toNat + c.inputTokens.toNat ≤ g.inputTokens.toNat) &&
  decide (a.outputTokens.toNat + b.outputTokens.toNat + c.outputTokens.toNat ≤ g.outputTokens.toNat) &&
  decide (a.cloudCents.toNat + b.cloudCents.toNat + c.cloudCents.toNat ≤ g.cloudCents.toNat) &&
  decide (a.externalReserved.toNat + b.externalReserved.toNat + c.externalReserved.toNat ≤ g.externalReserved.toNat) &&
  decide (a.externalSettled.toNat + b.externalSettled.toNat + c.externalSettled.toNat ≤ g.externalSettled.toNat) &&
  decide (a.spawnedChildGrants.toNat + b.spawnedChildGrants.toNat + c.spawnedChildGrants.toNat ≤ g.spawnedChildGrants.toNat)

theorem sum3LeB_iff {a b c g : Meter} : sum3LeB a b c g = true ↔ Sum3Le a b c g := by
  constructor
  · intro h
    simp only [sum3LeB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · intro h
    cases h
    simp only [sum3LeB, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> assumption

/-- `Sum3Le a b c g` implies `checkedAdd` never overflows and `a + b + c ≤ g` as `Meter`s. -/
theorem Sum3Le.to_checkedAdd {a b c g : Meter} (h : Sum3Le a b c g) :
    ∃ ab total, a.checkedAdd b = some ab ∧ ab.checkedAdd c = some total ∧ total.Le g := by
  have step : ∀ {x y z u : UInt64}, AxisSumLe x y z u →
      x.toNat + y.toNat < UInt64.size ∧
      (x + y).toNat + z.toNat < UInt64.size ∧
      (x + y + z) ≤ u := by
    intro x y z u hxyz
    have hu : u.toNat < UInt64.size := u.toBitVec.isLt
    have hxy : x.toNat + y.toNat < UInt64.size := by unfold AxisSumLe at hxyz; omega
    have hxyEq : (x + y).toNat = x.toNat + y.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hxy]
    have hxyzLt : (x + y).toNat + z.toNat < UInt64.size := by
      unfold AxisSumLe at hxyz; omega
    have hle : (x + y + z) ≤ u := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hxyzLt, hxyEq]
      exact hxyz
    exact ⟨hxy, hxyzLt, hle⟩
  have s1 := step h.localOps
  have s2 := step h.kernelTicks
  have s3 := step h.checkedBytes
  have s4 := step h.projectionCpuMillis
  have s5 := step h.projectionWallMillis
  have s6 := step h.projectionPeakRssBytes
  have s7 := step h.inputTokens
  have s8 := step h.outputTokens
  have s9 := step h.cloudCents
  have s10 := step h.externalReserved
  have s11 := step h.externalSettled
  have s12 := step h.spawnedChildGrants
  refine ⟨
    { localOps := a.localOps + b.localOps
      kernelTicks := a.kernelTicks + b.kernelTicks
      checkedBytes := a.checkedBytes + b.checkedBytes
      projectionCpuMillis := a.projectionCpuMillis + b.projectionCpuMillis
      projectionWallMillis := a.projectionWallMillis + b.projectionWallMillis
      projectionPeakRssBytes := a.projectionPeakRssBytes + b.projectionPeakRssBytes
      inputTokens := a.inputTokens + b.inputTokens
      outputTokens := a.outputTokens + b.outputTokens
      cloudCents := a.cloudCents + b.cloudCents
      externalReserved := a.externalReserved + b.externalReserved
      externalSettled := a.externalSettled + b.externalSettled
      spawnedChildGrants := a.spawnedChildGrants + b.spawnedChildGrants },
    { localOps := a.localOps + b.localOps + c.localOps
      kernelTicks := a.kernelTicks + b.kernelTicks + c.kernelTicks
      checkedBytes := a.checkedBytes + b.checkedBytes + c.checkedBytes
      projectionCpuMillis := a.projectionCpuMillis + b.projectionCpuMillis + c.projectionCpuMillis
      projectionWallMillis := a.projectionWallMillis + b.projectionWallMillis + c.projectionWallMillis
      projectionPeakRssBytes := a.projectionPeakRssBytes + b.projectionPeakRssBytes + c.projectionPeakRssBytes
      inputTokens := a.inputTokens + b.inputTokens + c.inputTokens
      outputTokens := a.outputTokens + b.outputTokens + c.outputTokens
      cloudCents := a.cloudCents + b.cloudCents + c.cloudCents
      externalReserved := a.externalReserved + b.externalReserved + c.externalReserved
      externalSettled := a.externalSettled + b.externalSettled + c.externalSettled
      spawnedChildGrants := a.spawnedChildGrants + b.spawnedChildGrants + c.spawnedChildGrants },
    ?_, ?_, ?_⟩
  · simp only [checkedAdd, addU64?, bind, Option.bind, pure,
      s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1, s8.1, s9.1, s10.1, s11.1, s12.1, ↓reduceIte]
  · simp only [checkedAdd, addU64?, bind, Option.bind, pure,
      s1.2.1, s2.2.1, s3.2.1, s4.2.1, s5.2.1, s6.2.1, s7.2.1, s8.2.1, s9.2.1, s10.2.1, s11.2.1, s12.2.1, ↓reduceIte]
  · exact ⟨s1.2.2, s2.2.2, s3.2.2, s4.2.2, s5.2.2, s6.2.2, s7.2.2, s8.2.2, s9.2.2, s10.2.2, s11.2.2, s12.2.2⟩

/-! ## 4. Canonical 96-Byte Binary Codec (ZERO JSON) -/

open Wire in
def encodeBytes (m : Meter) : List UInt8 :=
  encU64LE m.localOps ++
  encU64LE m.kernelTicks ++
  encU64LE m.checkedBytes ++
  encU64LE m.projectionCpuMillis ++
  encU64LE m.projectionWallMillis ++
  encU64LE m.projectionPeakRssBytes ++
  encU64LE m.inputTokens ++
  encU64LE m.outputTokens ++
  encU64LE m.cloudCents ++
  encU64LE m.externalReserved ++
  encU64LE m.externalSettled ++
  encU64LE m.spawnedChildGrants

open Wire in
def decodeBytes (bs : List UInt8) : Option (Meter × List UInt8) := do
  let (localOps, r1) ← decU64LE bs
  let (kernelTicks, r2) ← decU64LE r1
  let (checkedBytes, r3) ← decU64LE r2
  let (projectionCpuMillis, r4) ← decU64LE r3
  let (projectionWallMillis, r5) ← decU64LE r4
  let (projectionPeakRssBytes, r6) ← decU64LE r5
  let (inputTokens, r7) ← decU64LE r6
  let (outputTokens, r8) ← decU64LE r7
  let (cloudCents, r9) ← decU64LE r8
  let (externalReserved, r10) ← decU64LE r9
  let (externalSettled, r11) ← decU64LE r10
  let (spawnedChildGrants, r12) ← decU64LE r11
  return ({
    localOps, kernelTicks, checkedBytes,
    projectionCpuMillis, projectionWallMillis, projectionPeakRssBytes,
    inputTokens, outputTokens, cloudCents,
    externalReserved, externalSettled, spawnedChildGrants
  }, r12)

theorem decodeBytes_encodeBytes (m : Meter) (rest : List UInt8) :
    decodeBytes (m.encodeBytes ++ rest) = some (m, rest) := by
  cases m
  simp only [encodeBytes, decodeBytes, List.append_assoc,
    Wire.decU64LE_encU64LE, bind, Option.bind, pure]

end Meter

/-! ## 5. Disjoint Budget Account (`charged + reserved + delegated ≤ grant`) & Reserved `Stop` Lane -/

/-- Classification of runtime control operations: ordinary discretionary work vs.
    the reserved `Stop` / failure / settlement control lane. -/
inductive ControlOp where
  | ordinaryWork (cost : Meter)
  | stop
  | recordFailure
  | settlePending
  | emergencyTerminateInfra
  deriving Repr, BEq, DecidableEq

/-- True iff `op` routes on the reserved `Stop` / failure / settlement control lane. -/
def ControlOp.isStopLane : ControlOp → Bool
  | .ordinaryWork _ => false
  | .stop | .recordFailure | .settlePending | .emergencyTerminateInfra => true

/-- Disjoint 12-D budget account enforcing **`charged + reserved + delegated ≤ grant`**
    alongside a strictly isolated reserved `Stop` / failure / settlement lane. -/
structure BudgetAccount where
  grant          : Meter
  charged        : Meter := Meter.zero
  reserved       : Meter := Meter.zero
  delegated      : Meter := Meter.zero
  stopped        : Bool  := false
  maxInboxDepth  : Nat   := 1024
  stopLaneEvents : Nat   := 0
  deriving Repr, BEq, DecidableEq, Inhabited

namespace BudgetAccount

/-- Core disjoint accounting invariant: `charged + reserved + delegated ≤ grant`
    on every one of the 12 dimensions (including `cloudCents`). -/
def WellFormed (acct : BudgetAccount) : Prop :=
  Meter.Sum3Le acct.charged acct.reserved acct.delegated acct.grant

def init (grant : Meter) (maxInboxDepth : Nat := 1024) : BudgetAccount :=
  { grant, charged := Meter.zero, reserved := Meter.zero, delegated := Meter.zero,
    stopped := false, maxInboxDepth, stopLaneEvents := 0 }

theorem init_wf (grant : Meter) (maxInboxDepth : Nat := 1024) :
    (init grant maxInboxDepth).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Nat.zero_le _

/-- Remaining unallocated cloud budget in cents (saturated at 0). -/
def remainingCloudCents (acct : BudgetAccount) : Nat :=
  acct.grant.cloudCents.toNat -
    (acct.charged.cloudCents.toNat + acct.reserved.cloudCents.toNat + acct.delegated.cloudCents.toNat)

/-- Check if adding `delta` to `reserved` stays within `charged + (reserved + delta) + delegated ≤ grant`. -/
def canReserve (acct : BudgetAccount) (delta : Meter) : Bool :=
  match acct.reserved.checkedAdd delta with
  | none => false
  | some res' => Meter.sum3LeB acct.charged res' acct.delegated acct.grant

/-- Reserve headroom `delta` before dispatching a boundary operation. -/
def reserve (acct : BudgetAccount) (delta : Meter) : Option BudgetAccount := do
  let res' ← acct.reserved.checkedAdd delta
  if Meter.sum3LeB acct.charged res' acct.delegated acct.grant then
    some { acct with reserved := res' }
  else
    none

theorem reserve_preserves_wf {acct acct' : BudgetAccount} {delta : Meter}
    (h : acct.reserve delta = some acct') : acct'.WellFormed := by
  unfold reserve at h
  cases hadd : acct.reserved.checkedAdd delta with
  | none => simp [hadd, bind, Option.bind] at h
  | some res' =>
    simp only [hadd, bind, Option.bind] at h
    split at h
    · rename_i hok
      cases h
      exact Meter.sum3LeB_iff.mp hok
    · cases h

/-- Settle a previously reserved amount `reservedAmt` with actual charge `actual ≤ reservedAmt`,
    returning any unused slack back to unallocated headroom. -/
def settle (acct : BudgetAccount) (reservedAmt actual : Meter) : Option BudgetAccount := do
  if !actual.leB reservedAmt then none
  let res' ← acct.reserved.checkedSub reservedAmt
  let chg' ← acct.charged.checkedAdd actual
  if Meter.sum3LeB chg' res' acct.delegated acct.grant then
    some { acct with charged := chg', reserved := res' }
  else
    none

theorem settle_preserves_wf {acct acct' : BudgetAccount} {reservedAmt actual : Meter}
    (h : acct.settle reservedAmt actual = some acct') : acct'.WellFormed := by
  unfold settle at h
  split at h
  · cases h
  · cases hsub : acct.reserved.checkedSub reservedAmt with
    | none => simp [hsub, bind, Option.bind] at h
    | some res' =>
      simp only [hsub, bind, Option.bind] at h
      cases hadd : acct.charged.checkedAdd actual with
      | none => simp [hadd] at h
      | some chg' =>
        simp only [hadd] at h
        split at h
        · rename_i hok
          cases h
          exact Meter.sum3LeB_iff.mp hok
        · cases h

/-- Release a reservation without charging (e.g., cancelled/abandoned before dispatch). -/
def releaseReservation (acct : BudgetAccount) (reservedAmt : Meter) : Option BudgetAccount := do
  let res' ← acct.reserved.checkedSub reservedAmt
  if Meter.sum3LeB acct.charged res' acct.delegated acct.grant then
    some { acct with reserved := res' }
  else
    none

theorem releaseReservation_preserves_wf {acct acct' : BudgetAccount} {reservedAmt : Meter}
    (h : acct.releaseReservation reservedAmt = some acct') : acct'.WellFormed := by
  unfold releaseReservation at h
  cases hsub : acct.reserved.checkedSub reservedAmt with
  | none => simp [hsub, bind, Option.bind] at h
  | some res' =>
    simp only [hsub, bind, Option.bind] at h
    split at h
    · rename_i hok
      cases h
      exact Meter.sum3LeB_iff.mp hok
    · cases h

/-- Delegate budget `childGrant` from parent's unallocated headroom to a spawned child. -/
def delegate (acct : BudgetAccount) (childGrant : Meter) : Option BudgetAccount := do
  let del' ← acct.delegated.checkedAdd childGrant
  if Meter.sum3LeB acct.charged acct.reserved del' acct.grant then
    some { acct with delegated := del' }
  else
    none

theorem delegate_preserves_wf {acct acct' : BudgetAccount} {childGrant : Meter}
    (h : acct.delegate childGrant = some acct') : acct'.WellFormed := by
  unfold delegate at h
  cases hadd : acct.delegated.checkedAdd childGrant with
  | none => simp [hadd, bind, Option.bind] at h
  | some del' =>
    simp only [hadd, bind, Option.bind] at h
    split at h
    · rename_i hok
      cases h
      exact Meter.sum3LeB_iff.mp hok
    · cases h

/-- Reclaim delegated budget upon child completion, charging `childActual ≤ childDelegated`. -/
def reclaimDelegated (acct : BudgetAccount) (childDelegated childActual : Meter) :
    Option BudgetAccount := do
  if !childActual.leB childDelegated then none
  let del' ← acct.delegated.checkedSub childDelegated
  let chg' ← acct.charged.checkedAdd childActual
  if Meter.sum3LeB chg' acct.reserved del' acct.grant then
    some { acct with charged := chg', delegated := del' }
  else
    none

theorem reclaimDelegated_preserves_wf {acct acct' : BudgetAccount}
    {childDelegated childActual : Meter}
    (h : acct.reclaimDelegated childDelegated childActual = some acct') : acct'.WellFormed := by
  unfold reclaimDelegated at h
  split at h
  · cases h
  · cases hsub : acct.delegated.checkedSub childDelegated with
    | none => simp [hsub, bind, Option.bind] at h
    | some del' =>
      simp only [hsub, bind, Option.bind] at h
      cases hadd : acct.charged.checkedAdd childActual with
      | none => simp [hadd] at h
      | some chg' =>
        simp only [hadd] at h
        split at h
        · rename_i hok
          cases h
          exact Meter.sum3LeB_iff.mp hok
        · cases h

/-- Admission gate for control vs. ordinary operations.
    - **Reserved `Stop` / failure / settlement lane:** ALWAYS admitted, unconditionally,
      even when `charged = grant` (0 remaining budget) or `inboxDepth > maxInboxDepth`!
    - **Ordinary work:** requires `!stopped`, `inboxDepth ≤ maxInboxDepth`, and disjoint headroom. -/
def admitControlOp (acct : BudgetAccount) (inboxDepth : Nat) (op : ControlOp) : Bool :=
  match op with
  | .stop | .recordFailure | .settlePending | .emergencyTerminateInfra => true
  | .ordinaryWork cost =>
      !acct.stopped && decide (inboxDepth ≤ acct.maxInboxDepth) && acct.canReserve cost

/-- Record a `Stop` transition on the reserved control lane without touching discretionary meters. -/
def applyStop (acct : BudgetAccount) : BudgetAccount :=
  { acct with stopped := true, stopLaneEvents := acct.stopLaneEvents + 1 }

/-- **Headline Reserved `Stop`-Lane Theorem:** stop, failure recording, settlement, and
    emergency infra termination are NEVER blocked — not by exhausted budget (0 remaining
    `cloudCents`/tokens/ops), not by already-stopped state, and not by arbitrary inbox flooding! -/
theorem stopLane_never_blocked (acct : BudgetAccount) (inboxDepth : Nat) (op : ControlOp)
    (h : op.isStopLane = true) :
    acct.admitControlOp inboxDepth op = true := by
  cases op <;> simp [ControlOp.isStopLane, admitControlOp] at h ⊢

/-- Corollary: even when `charged = grant` (zero remaining headroom across all 12 axes) and
    `inboxDepth` exceeds `maxInboxDepth` by any amount, `.stop` and `.emergencyTerminateInfra`
    still pass admission! -/
theorem stop_never_blocked_at_zero_budget (grant : Meter) (inboxDepth : Nat) :
    let exhausted : BudgetAccount := { grant, charged := grant, reserved := Meter.zero, delegated := Meter.zero }
    exhausted.admitControlOp inboxDepth .stop = true ∧
    exhausted.admitControlOp inboxDepth .emergencyTerminateInfra = true ∧
    exhausted.admitControlOp inboxDepth .settlePending = true ∧
    exhausted.admitControlOp inboxDepth .recordFailure = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Ordinary work IS blocked whenever the inbox is flooded beyond `maxInboxDepth`. -/
theorem ordinaryWork_blocked_on_inbox_flood (acct : BudgetAccount) (cost : Meter)
    (inboxDepth : Nat) (hflood : acct.maxInboxDepth < inboxDepth) :
    acct.admitControlOp inboxDepth (.ordinaryWork cost) = false := by
  have hnot : ¬ (inboxDepth ≤ acct.maxInboxDepth) := by omega
  simp [admitControlOp, hnot]

private theorem checkedAdd_some_cloudCents {a b c : Meter}
    (h : a.checkedAdd b = some c) :
    c.cloudCents.toNat = a.cloudCents.toNat + b.cloudCents.toNat := by
  unfold Meter.checkedAdd at h
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c9, h9, _, _, _, _, _, _, hEq⟩
  subst hEq
  exact (Meter.addU64?_some_iff.mp h9).2

/-- Ordinary cloud work IS blocked when `charged = grant` (0 remaining `cloudCents`) and `cost.cloudCents > 0`. -/
theorem ordinaryWork_blocked_when_cloud_exhausted (grant cost : Meter) (inboxDepth : Nat)
    (hpos : 0 < cost.cloudCents.toNat) :
    let exhausted : BudgetAccount :=
      { grant, charged := grant, reserved := Meter.zero, delegated := Meter.zero }
    exhausted.admitControlOp inboxDepth (.ordinaryWork cost) = false := by
  intro exhausted
  simp only [admitControlOp, canReserve]
  cases hadd : exhausted.reserved.checkedAdd cost with
  | none => simp
  | some res' =>
    have hcloud : res'.cloudCents.toNat = cost.cloudCents.toNat := by
      have h := checkedAdd_some_cloudCents hadd
      simpa [exhausted, Meter.zero] using h
    have hfalse : Meter.sum3LeB exhausted.charged res' exhausted.delegated exhausted.grant = false := by
      cases hs : Meter.sum3LeB exhausted.charged res' exhausted.delegated exhausted.grant with
      | false => rfl
      | true =>
        exfalso
        have hsum := Meter.sum3LeB_iff.mp hs
        have hc := hsum.cloudCents
        unfold Meter.AxisSumLe at hc
        simp only [exhausted, Meter.zero] at hc
        omega
    simp [hfalse]

/-- Applying `Stop` preserves `charged + reserved + delegated ≤ grant` unconditionally. -/
theorem applyStop_preserves_wf {acct : BudgetAccount} (hwf : acct.WellFormed) :
    acct.applyStop.WellFormed := hwf

end BudgetAccount

end IxDE.AgentM
