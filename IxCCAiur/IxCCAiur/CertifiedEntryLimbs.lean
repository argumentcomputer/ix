import IxCCAiur.CertifiedEntryGate
import IxCCAiur.BigNatGlAddProof
import IxCCAiur.Compression.Refine.SysDes.GuardedGlMulChain

/-! # Guarded Goldilocks limb bindings for the entry gate

With `fastGoldilocksAdd` / `fastGoldilocksLimbs`, BigNat lowering binds each matched
Goldilocks limb addition / multiplication function `g` to the chip `qualified (funName g)`,
realized in the prepared world by a guard, a native byte conversion and a saved
arbitrary-precision fallback. This module discharges the entry gate's
`EntryGateObligations.boundSound` for such bindings by a decidable check.

`checkGuardedLimbBindings l sBig bindings fuel` runs BigNat lowering of the export-free working
FIR once (`entryBigLowering l`, the same lowering the gate uses) and, for each
`(g, chip) ∈ bindings`, requires `chip = qualified (funName g)` and rebuilds the selection
evidence (`BigNatGlAdd.RetainedAdd` or `GoldilocksLimbMul.RetainedMul`) from that lowering,
then runs `SelectedAddContract.checkGuardedAdd` or `SelectedMulContract.checkGuardedMul`
against `sBig`. The evidence's plan is the gate's plan because both come from the same
`lowerProgramWithBigNat` call (`RetainedAdd.plan_eq_of_lowering`,
`RetainedMul.plan_eq_of_lowering`).

* `boundSound_of_checkGuardedLimbBindings`: success gives `BigBoundSoundRelative … 0 0` for
  each binding, hence (`BigBoundSoundRelative.mono`) for any `bindSlope`, `bindSlack`.
* `EntryGateObligations.guardedLimbs`: the obligations for an unfused build (`sBig` the final
  linked source, post-BigNat chain the identity) with checked limb bindings.
* `evaluateEntryLimbChecks` / `entryLimbChecks_implies_linked`: the entry gate together with
  the limb-binding check, constructing `CertifiedEntryLinked` from the front recheck alone. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedEntryLimbs

open Aiur Aiur.Generic
open Driver (F)
open Fir (Program FunId)
open Fir.Shape (ShapeCert)
open TypedLower (LoweredProgram)
open BigNatLower (BigNatPlan)
open BigNatChainBridge (BigBoundSoundRelative)
open Lower (qualified funName)
open CertifiedPassChain (EntryAbi CertifiedEntryLinked CertifiedBuildOptions)
open CertifiedEntryGate (entryBigLowering EntryGateObligations evaluateEntryCertifiedChecks
  entryChecks_implies_linked)

/-! ## Selection evidence from a given lowering -/

/-- `BigNatGlAdd.selectRetainedAdd?` over an already computed lowering `(lp, plan)`. -/
def retainedAddOf? {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    (g : FunId) (lp : LoweredProgram) (plan : BigNatPlan)
    (compiled : BigNatLower.lowerProgramWithBigNat P cert sched true = .ok (lp, plan)) :
    Option (BigNatGlAdd.RetainedAdd P cert sched g) :=
  match sourceAt : P.fun? g with
  | none => none
  | some source =>
    if ok : GoldilocksLimbMul.matchesAdd source = true ∧ plan.isEmpty = false ∧
        source.params.all (fun p => plan.isBigVar g p.1) = true ∧ plan.isBigRet g = true then
      match loweredAt : lp.program.functions.find? (·.name == Lower.funName g) with
      | none => none
      | some lowered =>
        match loweredChecked : BigNatGlAdd.layout? lowered with
        | none => none
        | some layout => some ⟨lp, plan, source, lowered, layout, compiled, sourceAt,
            ok.1, ok.2.1, ok.2.2.1, ok.2.2.2, loweredAt, loweredChecked⟩
    else none

/-- `GoldilocksLimbMul.selectRetainedMul?` over an already computed lowering `(lp, plan)`. -/
def retainedMulOf? {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    (g : FunId) (lp : LoweredProgram) (plan : BigNatPlan)
    (compiled : BigNatLower.lowerProgramWithBigNat P cert sched true = .ok (lp, plan)) :
    Option (GoldilocksLimbMul.RetainedMul P cert sched g) :=
  match sourceAt : P.fun? g with
  | none => none
  | some source =>
    if ok : GoldilocksLimbMul.matchesMul source = true ∧ plan.isEmpty = false ∧
        source.params.all (fun p => plan.isBigVar g p.1) = true ∧ plan.isBigRet g = true then
      match loweredAt : lp.program.functions.find? (·.name == Lower.funName g) with
      | none => none
      | some lowered =>
        match loweredChecked : BigNatGlMul.layout? lowered with
        | none => none
        | some layout => some ⟨lp, plan, source, lowered, layout, compiled, sourceAt,
            ok.1, ok.2.1, ok.2.2.1, ok.2.2.2, loweredAt, loweredChecked⟩
    else none

/-- Any addition selection evidence carries the plan of the (deterministic) lowering. -/
theorem RetainedAdd.plan_eq_of_lowering {P : Program} {cert : ShapeCert}
    {sched : Schedule.CircuitSchedule} {g : FunId} (r : BigNatGlAdd.RetainedAdd P cert sched g)
    {lp : LoweredProgram} {plan : BigNatPlan}
    (h : BigNatLower.lowerProgramWithBigNat P cert sched true = .ok (lp, plan)) :
    r.plan = plan := by
  rw [r.compiled] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2

/-- Any multiplication selection evidence carries the plan of the (deterministic) lowering. -/
theorem RetainedMul.plan_eq_of_lowering {P : Program} {cert : ShapeCert}
    {sched : Schedule.CircuitSchedule} {g : FunId} (r : GoldilocksLimbMul.RetainedMul P cert sched g)
    {lp : LoweredProgram} {plan : BigNatPlan}
    (h : BigNatLower.lowerProgramWithBigNat P cert sched true = .ok (lp, plan)) :
    r.plan = plan := by
  rw [r.compiled] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2

/-! ## The check -/

/-- One binding `(g, chip)` against the lowering `(lp, plan)`: `chip` is `g`'s own qualified
name and `g` is a guarded Goldilocks limb addition or multiplication whose prepared guard,
byte conversion and fallback check in `s`. -/
def checkGuardedLimbBinding {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    (s : Source F) (lp : LoweredProgram) (plan : BigNatPlan)
    (compiled : BigNatLower.lowerProgramWithBigNat P cert sched true = .ok (lp, plan))
    (fuel : Nat) (g : FunId) (chip : String) : Bool :=
  chip == qualified (funName g) &&
    ((match retainedAddOf? g lp plan compiled with
      | some r => SelectedAddContract.checkGuardedAdd s r fuel
      | none => false) ||
     (match retainedMulOf? g lp plan compiled with
      | some r => SelectedMulContract.checkGuardedMul s r fuel
      | none => false))

theorem boundSound_of_checkGuardedLimbBinding {P : Program} {cert : ShapeCert}
    {sched : Schedule.CircuitSchedule} {s : Source F} {lp : LoweredProgram} {plan : BigNatPlan}
    {compiled : BigNatLower.lowerProgramWithBigNat P cert sched true = .ok (lp, plan)}
    {fuel : Nat} {g : FunId} {chip : String}
    (h : checkGuardedLimbBinding s lp plan compiled fuel g chip = true) :
    BigBoundSoundRelative P cert plan s.world g chip 0 0 := by
  unfold checkGuardedLimbBinding at h
  obtain ⟨hchip, hop⟩ := (Bool.and_eq_true _ _).mp h
  have hchip : chip = qualified (funName g) := beq_iff_eq.mp hchip
  subst hchip
  rcases (Bool.or_eq_true _ _).mp hop with hadd | hmul
  · split at hadd
    case h_1 r _ =>
      have hp := RetainedAdd.plan_eq_of_lowering r compiled
      exact hp ▸ SelectedAddContract.guardedAddRelative r hadd
    case h_2 => cases hadd
  · split at hmul
    case h_1 r _ =>
      have hp := RetainedMul.plan_eq_of_lowering r compiled
      exact hp ▸ SelectedMulContract.guardedRelative r hmul
    case h_2 => cases hmul

/-- **Guarded limb-binding check** for the entry gate: re-run the gate's BigNat lowering of
the working FIR and check every `(g, chip) ∈ bindings` with `checkGuardedLimbBinding` against
`sBig` (`fuel` bounds the native byte-agreement check). -/
def checkGuardedLimbBindings (l : Driver.TypedLinked) (sBig : Source F)
    (bindings : List (FunId × String)) (fuel : Nat) : Bool :=
  match hlow : entryBigLowering l with
  | .error _ => false
  | .ok (lp, plan) =>
    bindings.all fun b => checkGuardedLimbBinding sBig lp plan hlow fuel b.1 b.2

/-- A passing limb-binding check discharges `EntryGateObligations.boundSound` at any slope and
slack. -/
theorem boundSound_of_checkGuardedLimbBindings {l : Driver.TypedLinked} {sBig : Source F}
    {bindings : List (FunId × String)} {fuel : Nat}
    (h : checkGuardedLimbBindings l sBig bindings fuel = true) (bindSlope bindSlack : Nat) :
    ∀ lp plan, entryBigLowering l = .ok (lp, plan) →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelative (StructuredEntry.functionsOnly l.firWork) l.lowered.cert plan
          sBig.world g chip bindSlope bindSlack := by
  intro lp plan hlow g chip hmem
  unfold checkGuardedLimbBindings at h
  split at h
  case h_1 => cases h
  case h_2 lp' plan' hlow' =>
    have heq : (Except.ok (lp, plan) : Except String (LoweredProgram × BigNatPlan)) =
        .ok (lp', plan') := hlow.symm.trans hlow'
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hb := List.all_eq_true.mp h (g, chip) hmem
    exact BigBoundSoundRelative.mono (Nat.zero_le _) (Nat.zero_le _)
      (boundSound_of_checkGuardedLimbBinding hb)

/-- Unfused build (`sBig` the final linked source, identity post-BigNat chain) whose chip
bindings all pass `checkGuardedLimbBindings`: no obligation remains. -/
def _root_.IxCC.AiurBackend.CertifiedEntryGate.EntryGateObligations.guardedLimbs
    (l : Driver.TypedLinked) (i : Nat) (bindings : List (FunId × String)) (fuel : Nat)
    (h : checkGuardedLimbBindings l l.prepared.environment.source bindings fuel = true) :
    EntryGateObligations l i l.prepared.environment.source bindings :=
  .unfused l i bindings 0 0 (boundSound_of_checkGuardedLimbBindings h 0 0)

/-! ## Gate with checked limb bindings -/

/-- The entry gate over the final linked source with the guarded limb-binding check. -/
def evaluateEntryLimbChecks (abi : EntryAbi) (l : Driver.TypedLinked) (front : Driver.Front)
    (i : Nat) (opts : CertifiedBuildOptions) (srcWit : abi.SrcWit) (fuelEraseMin : Nat)
    (bindings : List (FunId × String)) (fuel : Nat) : Except String Unit := do
  evaluateEntryCertifiedChecks abi l front i opts srcWit fuelEraseMin
    l.prepared.environment.source bindings
  unless checkGuardedLimbBindings l l.prepared.environment.source bindings fuel do
    throw "entry gate: guarded Goldilocks limb bindings failed their checks"

/-- **Soundness of the entry gate with guarded limb bindings**: the front recheck and a
passing `evaluateEntryLimbChecks` construct `CertifiedEntryLinked abi front i` over `l`. -/
theorem entryLimbChecks_implies_linked {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {bindings : List (FunId × String)} {fuel : Nat}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (h : evaluateEntryLimbChecks abi l front i opts srcWit fuelEraseMin bindings fuel = .ok ()) :
    ∃ c : CertifiedEntryLinked abi front i,
      c.levels = front.levels ∧ c.P4 = l.firWork ∧ c.linked.lowered = l.lowered ∧
      c.linked.prepared.environment.source.world = l.prepared.environment.source.world := by
  unfold evaluateEntryLimbChecks at h
  cases hg : evaluateEntryCertifiedChecks abi l front i opts srcWit fuelEraseMin
      l.prepared.environment.source bindings with
  | error e => rw [hg] at h; cases h
  | ok u =>
    cases u
    rw [hg] at h
    cases hl : checkGuardedLimbBindings l l.prepared.environment.source bindings fuel with
    | false => simp [hl] at h
    | true =>
      exact entryChecks_implies_linked hFront
        (EntryGateObligations.guardedLimbs l i bindings fuel hl) hg

/-- info: 'IxCC.AiurBackend.CertifiedEntryLimbs.boundSound_of_checkGuardedLimbBindings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundSound_of_checkGuardedLimbBindings

/-- info: 'IxCC.AiurBackend.CertifiedEntryLimbs.entryLimbChecks_implies_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryLimbChecks_implies_linked

end IxCC.AiurBackend.CertifiedEntryLimbs
