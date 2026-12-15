import IxCCAiur.CertifiedEntryGate
import IxCCAiur.BigNatGlAddProof
import IxCCAiur.Compression.Refine.SysDes.GuardedGlMulChain
import IxCCAiur.InlineFuseDriverBridge
import IxCCAiur.BigNatGlSubProof
import IxCCAiur.BigNatExtGlProof
import IxCCAiur.BigNatU64BytesProof
import IxCCAiur.BigNatRoFoldProof

/-! # Guarded Goldilocks limb bindings for the entry gate

With `fastGoldilocksAdd` / `fastGoldilocksLimbs`, BigNat lowering binds each matched
Goldilocks limb operation `g` (`field.mul`, `field.add`, `field.sub`,
`goldilocks.ext_{add,sub,mul}`, `goldilocks.to_u64_bytes`, `field.of_u64_bytes`,
`goldilocks.ro_fold{2,3}pt`) to the chip
`qualified (funName g)`, realized in the prepared world by a native guarded wrapper (plus a saved
arbitrary-precision fallback for `field.mul` and `field.add`, and tail-recursive raw-field loop +
out-of-line `ExtGl` encoder for `goldilocks.ro_fold{2,3}pt`). This module discharges the entry
gate's `EntryGateObligations.boundSound` for all ten bindings by a decidable check.

* `boundSound_of_checkGuardedLimbBindings`: success gives `BigBoundSoundRelative … bindSlope
  bindSlack` for any `bindSlack ≥ 1`.
* `boundSound_of_checkGuardedLimbBindingsOn`: world-transferred version over `unfusedWorldExcept`
  for field-lowered and fused builds (`bindSlack ≥ 1`).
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

/-! ## Base-field callee predicates and struct-layout extraction -/

/-- Decidable `glSub` predicate on `P`'s function ids using `BigNatGlSubProof.matchesSub`. -/
def isSubFn (P : Program) (fid : FunId) : Bool :=
  match P.fun? fid with
  | some f => BigNatGlSubProof.matchesSub f
  | none => false

private theorem isAddFn_sound_glf {P : Program} (fid : FunId) (a b : Nat)
    (h : BigNatU64BytesProof.isAddFn P fid = true) :
    Fir.run P 1 fid [.lit (.nat a), .lit (.nat b)] =
      .ok (.lit (.nat (((a : CompressionIntrinsicsProof.GLF) +
        (b : CompressionIntrinsicsProof.GLF)).val))) := by
  rw [BigNatU64BytesProof.isAddFn_sound h a b]
  change Sem.Result.ok (Fir.Val.lit (.nat ((a + b) % StarkWire.glPrime))) = _
  rw [← Nat.cast_add, ZMod.val_natCast]
  rfl

private theorem isSubFn_sound_glf {P : Program} (fid : FunId) (a b : Nat)
    (h : isSubFn P fid = true) :
    Fir.run P 1 fid [.lit (.nat a), .lit (.nat b)] =
      .ok (.lit (.nat (((a : CompressionIntrinsicsProof.GLF) -
        (b : CompressionIntrinsicsProof.GLF)).val))) := by
  unfold isSubFn at h
  cases hf : P.fun? fid with
  | none => simp [hf] at h
  | some f =>
    simp only [hf] at h
    exact BigNatGlSubProof.matchesSub_sound hf h a b

private theorem isMulFn_sound_glf {P : Program} (fid : FunId) (a b : Nat)
    (h : BigNatU64BytesProof.isMulFn P fid = true) :
    Fir.run P 1 fid [.lit (.nat a), .lit (.nat b)] =
      .ok (.lit (.nat (((a : CompressionIntrinsicsProof.GLF) *
        (b : CompressionIntrinsicsProof.GLF)).val))) := by
  rw [BigNatU64BytesProof.isMulFn_sound h a b]
  change Sem.Result.ok (Fir.Val.lit (.nat ((a * b) % StarkWire.glPrime))) = _
  rw [← Nat.cast_mul, ZMod.val_natCast]
  rfl

private def findCtorIdx? (ctors : List IxCC.Lam.CtorInfo) (k : Key.CtorKey) : Option Nat :=
  go 0 ctors
where
  go (i : Nat) : List IxCC.Lam.CtorInfo → Option Nat
    | [] => none
    | e :: rest => if decide (e.key = k) then some i else go (i + 1) rest

private def dataLayoutTriple? (P : Program) (cert : ShapeCert) (d : Nat) :
    Option (Nat × Nat × Key.CtorKey) :=
  match cert.data? d with
  | some D =>
    match D.ctors with
    | [(k, _)] => (findCtorIdx? P.ctors k).map fun idx => (d, idx, k)
    | _ => none
  | none => none

private def retDataLayoutTriple? (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (g : FunId) : Option (Nat × Nat × Key.CtorKey) :=
  match BigNatWholeProof.retBigRep cert plan (BigNatWholeProof.bigFast P cert) g with
  | .base (.data d) => dataLayoutTriple? P cert d
  | _ => none

/-! ## Direct-source checks for all ten guarded Goldilocks operations -/

private def checkGuardedExtSource (s : Source F) (P : Program) (cert : ShapeCert)
    (plan : BigNatPlan) (g : FunId) (fuel : Nat) : Bool :=
  match retDataLayoutTriple? P cert plan g, s.program.findFunction? (qualified (funName g)) with
  | some (d, idx, k), some f =>
    match f.params with
    | [(a, _), (b, _)] =>
      BigNatExtGlProof.checkGuardedExtAdd s P cert plan (BigNatU64BytesProof.isAddFn P)
        g d idx k a b fuel ||
      BigNatExtGlProof.checkGuardedExtSub s P cert plan (isSubFn P)
        g d idx k a b fuel ||
      BigNatExtGlProof.checkGuardedExtMul s P cert plan
        (BigNatU64BytesProof.isAddFn P) (isSubFn P) (BigNatU64BytesProof.isMulFn P)
        g d idx k a b fuel
    | _ => false
  | _, _ => false

private theorem boundSound_of_checkGuardedExtSource {s : Source F} {P : Program}
    {cert : ShapeCert} {plan : BigNatPlan} {g : FunId} {fuel : Nat}
    (h : checkGuardedExtSource s P cert plan g fuel = true) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) 0 1 := by
  unfold checkGuardedExtSource at h
  split at h
  · next d idx k f _ _ =>
    split at h
    · next a _ b _ _ =>
      rcases (Bool.or_eq_true _ _).mp h with h12 | h3
      · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
        · exact BigNatExtGlProof.guardedExtAddRelative isAddFn_sound_glf h1
        · exact BigNatExtGlProof.guardedExtSubRelative isSubFn_sound_glf h2
      · exact BigNatExtGlProof.guardedExtMulRelative
          isAddFn_sound_glf isSubFn_sound_glf isMulFn_sound_glf h3
    · cases h
  · cases h

private def checkGuardedU64BytesSource (s : Source F) (P : Program) (cert : ShapeCert)
    (plan : BigNatPlan) (g : FunId) (fuel : Nat) : Bool :=
  match P.fun? g, BigNatWholeProof.retBigRep cert plan (BigNatWholeProof.bigFast P cert) g with
  | some fd, .base (.data d) =>
    match dataLayoutTriple? P cert d, s.program.findFunction? (qualified (funName g)) with
    | some (_, idx, k), some f =>
      match f.params with
      | [(x, _)] =>
        let wrapFn : Lower.Fn :=
          { name := funName g
            params := [(x, BigNatLower.limbsTy)]
            result := .named (TypedRep.dataName d) []
            isInline := false
            body := GoldilocksLimbMul.guardedU64BytesBody
              (TypedRep.dataName d) (Lower.ctorNameOf idx k) x }
        BigNatU64BytesProof.matchesU64BytesOfNat k fd &&
        GlLimbPrimProof.checkByteStructLayout P cert plan d k idx &&
        decide (BigNatWholeProof.paramBigReps cert plan (BigNatWholeProof.bigFast P cert) g fd =
          [.bigNat]) &&
        NativeGlBytesProof.checkAgreement s fuel &&
        KernelPrimSpec.checkKernelPrimWorld s &&
        GlLimbPrimProof.checkGlLowU64FieldsPrim s &&
        World.checkFunction s wrapFn
      | _ => false
    | _, _ => false
  | _, _ => false

private theorem boundSound_of_checkGuardedU64BytesSource {s : Source F} {P : Program}
    {cert : ShapeCert} {plan : BigNatPlan} {g : FunId} {fuel : Nat}
    (h : checkGuardedU64BytesSource s P cert plan g fuel = true) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) 0 0 := by
  unfold checkGuardedU64BytesSource at h
  split at h
  · next fd d hfd hret =>
    split at h
    · next _ idx k f _ _ =>
      split at h
      · next x _ _ =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨hmatch, hlay⟩, hargs⟩, hbytes⟩, hkern⟩, hlow⟩, hwrap⟩ := h
        exact BigNatU64BytesProof.guardedU64BytesRelative_world hfd hmatch
          (GlLimbPrimProof.byteStructLayout_of_check hlay) hargs hret
          (NativeGlBytesProof.agreement_of_check hbytes)
          (KernelPrimSpec.kernelPrimWorld_of_check Gadgets.goldilocks_fieldCompatible hkern)
          (GlLimbPrimProof.worldHasFn_of_checkGlLowU64FieldsPrim hlow)
          (World.worldHasFn_of_check s
            (by simp [qualified, Lower.moduleName, String.toList_append]) hwrap)
      · cases h
    · cases h
  · cases h

private def checkGuardedGlValBytesSource (s : Source F) (P : Program) (cert : ShapeCert)
    (plan : BigNatPlan) (g : FunId) (fuel : Nat) : Bool :=
  match P.fun? g with
  | none => false
  | some fd =>
    match BigNatWholeProof.paramBigReps cert plan (BigNatWholeProof.bigFast P cert) g fd with
    | [.base (.data d)] =>
      match dataLayoutTriple? P cert d, s.program.findFunction? (qualified (funName g)) with
      | some (_, idx, k), some f =>
        match f.params with
        | [(x, _)] =>
          let wrapFn : Lower.Fn :=
            { name := funName g
              params := [(x, .named (TypedRep.dataName d) [])]
              result := BigNatLower.limbsTy
              isInline := false
              body := GoldilocksLimbMul.guardedGlValBytesBody
                (TypedRep.dataName d) (Lower.ctorNameOf idx k) x }
          BigNatU64BytesProof.matchesGlValBytes
            (BigNatU64BytesProof.isAddFn P) (BigNatU64BytesProof.isMulFn P) k fd &&
          GlLimbPrimProof.checkByteStructLayout P cert plan d k idx &&
          decide (BigNatWholeProof.retBigRep cert plan (BigNatWholeProof.bigFast P cert) g =
            .bigNat) &&
          NativeGlBytesProof.checkAgreement s fuel &&
          KernelPrimSpec.checkKernelPrimWorld s &&
          World.checkFunction s wrapFn
        | _ => false
      | _, _ => false
    | _ => false

private theorem boundSound_of_checkGuardedGlValBytesSource {s : Source F} {P : Program}
    {cert : ShapeCert} {plan : BigNatPlan} {g : FunId} {fuel : Nat}
    (h : checkGuardedGlValBytesSource s P cert plan g fuel = true) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) 0 1 := by
  unfold checkGuardedGlValBytesSource at h
  split at h
  · cases h
  · next fd hfd =>
    split at h
    · next d hargs =>
      split at h
      · next _ idx k f _ _ =>
        split at h
        · next x _ _ =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨⟨hmatch, hlay⟩, hret⟩, hbytes⟩, hkern⟩, hwrap⟩ := h
          exact BigNatU64BytesProof.guardedGlValBytesRelative_world hfd hmatch
            (fun _ hf a b => BigNatU64BytesProof.isAddFn_sound hf a b)
            (fun _ hf a b => BigNatU64BytesProof.isMulFn_sound hf a b)
            (GlLimbPrimProof.byteStructLayout_of_check hlay) hargs hret
            (NativeGlBytesProof.agreement_of_check hbytes)
            (KernelPrimSpec.kernelPrimWorld_of_check Gadgets.goldilocks_fieldCompatible hkern)
            (World.worldHasFn_of_check s
              (by simp [qualified, Lower.moduleName, String.toList_append]) hwrap)
        · cases h
      · cases h
    · cases h

/-- One binding `(g, chip)` against the lowering `(lp, plan)`: `chip` is `g`'s own qualified
name and `g` matches one of the ten certified guarded Goldilocks operations in `s`. -/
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
      | none => false) ||
     BigNatGlSubProof.checkGuardedSubOn s P cert plan g fuel ||
     checkGuardedExtSource s P cert plan g fuel ||
     checkGuardedU64BytesSource s P cert plan g fuel ||
     checkGuardedGlValBytesSource s P cert plan g fuel ||
     BigNatRoFoldProof.checkGuardedRoFold2 s P cert plan g fuel ||
     BigNatRoFoldProof.checkGuardedRoFold3 s P cert plan g fuel)

theorem boundSound_of_checkGuardedLimbBinding {P : Program} {cert : ShapeCert}
    {sched : Schedule.CircuitSchedule} {s : Source F} {lp : LoweredProgram} {plan : BigNatPlan}
    {compiled : BigNatLower.lowerProgramWithBigNat P cert sched true = .ok (lp, plan)}
    {fuel : Nat} {g : FunId} {chip : String}
    (h : checkGuardedLimbBinding s lp plan compiled fuel g chip = true) :
    BigBoundSoundRelative P cert plan s.world g chip 0 1 := by
  unfold checkGuardedLimbBinding at h
  obtain ⟨hchip, hop⟩ := (Bool.and_eq_true _ _).mp h
  have hchip : chip = qualified (funName g) := beq_iff_eq.mp hchip
  subst hchip
  rcases (Bool.or_eq_true _ _).mp hop with hop17 | hro3
  · rcases (Bool.or_eq_true _ _).mp hop17 with hop16 | hro2
    · rcases (Bool.or_eq_true _ _).mp hop16 with hop15 | hglVal
      · rcases (Bool.or_eq_true _ _).mp hop15 with hop14 | hu64
        · rcases (Bool.or_eq_true _ _).mp hop14 with hop13 | hext
          · rcases (Bool.or_eq_true _ _).mp hop13 with hop12 | hsub
            · rcases (Bool.or_eq_true _ _).mp hop12 with hadd | hmul
              · split at hadd
                case h_1 r _ =>
                  have hp := RetainedAdd.plan_eq_of_lowering r compiled
                  exact BigBoundSoundRelative.mono (Nat.le_refl _) (Nat.zero_le 1)
                    (hp ▸ SelectedAddContract.guardedAddRelative r hadd)
                case h_2 => cases hadd
              · split at hmul
                case h_1 r _ =>
                  have hp := RetainedMul.plan_eq_of_lowering r compiled
                  exact BigBoundSoundRelative.mono (Nat.le_refl _) (Nat.zero_le 1)
                    (hp ▸ SelectedMulContract.guardedRelative r hmul)
                case h_2 => cases hmul
            · exact BigBoundSoundRelative.mono (Nat.le_refl _) (Nat.zero_le 1)
                (BigNatGlSubProof.guardedSubRelative_of_checkOn hsub)
          · exact boundSound_of_checkGuardedExtSource hext
        · exact BigBoundSoundRelative.mono (Nat.le_refl _) (Nat.zero_le 1)
            (boundSound_of_checkGuardedU64BytesSource hu64)
      · exact boundSound_of_checkGuardedGlValBytesSource hglVal
    · exact BigNatRoFoldProof.guardedRoFold2Relative hro2
  · exact BigNatRoFoldProof.guardedRoFold3Relative hro3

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
any slack `≥ 1`. -/
theorem boundSound_of_checkGuardedLimbBindings {l : Driver.TypedLinked} {sBig : Source F}
    {bindings : List (FunId × String)} {fuel : Nat}
    (h : checkGuardedLimbBindings l sBig bindings fuel = true) (bindSlope bindSlack : Nat)
    (hSlack : 1 ≤ bindSlack := by omega) :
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
    exact BigBoundSoundRelative.mono (Nat.zero_le _) hSlack
      (boundSound_of_checkGuardedLimbBinding hb)

/-- Unfused build (`sBig` the final linked source, identity post-BigNat chain) whose chip
bindings all pass `checkGuardedLimbBindings`: no obligation remains. -/
def _root_.IxCC.AiurBackend.CertifiedEntryGate.EntryGateObligations.guardedLimbs
    (l : Driver.TypedLinked) (i : Nat) (bindings : List (FunId × String)) (fuel : Nat)
    (h : checkGuardedLimbBindings l l.prepared.environment.source bindings fuel = true) :
    EntryGateObligations l i l.prepared.environment.source bindings :=
  .unfused l i bindings 0 1 (boundSound_of_checkGuardedLimbBindings h 0 1 (Nat.le_refl 1))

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

/-! ## World-transferred guarded limb bindings for `unfusedWorldExcept` -/

theorem agree_unfusedWorldExcept {skip : List String} {s : Source F} {fns : List Lower.Fn}
    (hskip : NativeGlBytesProof.byteNames.all (fun nm => !skip.contains nm) = true)
    (hag : MultiStarkSource.Transfer.Agree s.world MultiStarkSource.Aggregate.W
      (· ∈ NativeGlBytesProof.byteNames)) :
    MultiStarkSource.Transfer.Agree
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns)
      MultiStarkSource.Aggregate.W (· ∈ NativeGlBytesProof.byteNames) :=
  GlLimbPrimProof.agree_unfusedWorldExcept hskip hag

theorem kernelPrimWorld_unfusedWorldExcept {skip : List String} {s : Source F}
    {fns : List Lower.Fn}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (src : KernelPrimSpec.KernelPrimWorld s.world) :
    KernelPrimSpec.KernelPrimWorld
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) :=
  GlLimbPrimProof.kernelPrimWorld_unfusedWorldExcept hlib src

def checkGuardedLimbBindingOn {P : Program} {cert : ShapeCert}
    {sched : Schedule.CircuitSchedule} (fnsRun : List Lower.Fn)
    (hasGlDec hasGlToField hasGlLowU64 : Bool)
    (lp : LoweredProgram) (plan : BigNatPlan)
    (compiled : BigNatLower.lowerProgramWithBigNat P cert sched true = .ok (lp, plan))
    (g : FunId) (chip : String) : Bool :=
  chip == qualified (funName g) &&
    ((hasGlDec &&
      match retainedAddOf? g lp plan compiled with
      | some r =>
        decide (BigNatWholeProof.paramBigReps cert r.plan (BigNatWholeProof.bigFast P cert) g r.source =
          [.bigNat, .bigNat]) &&
        decide (BigNatWholeProof.retBigRep cert r.plan (BigNatWholeProof.bigFast P cert) g = .bigNat) &&
        LinkPasses.fnMemB (GuardedGlAdd.fallbackAddFn r.lowered g) fnsRun &&
        LinkPasses.fnMemB (GuardedGlAdd.wrapperAddFn r.lowered g) fnsRun
      | none => false) ||
     (hasGlDec &&
      match retainedMulOf? g lp plan compiled with
      | some r =>
        decide (BigNatWholeProof.paramBigReps cert r.plan (BigNatWholeProof.bigFast P cert) g r.source =
          [.bigNat, .bigNat]) &&
        decide (BigNatWholeProof.retBigRep cert r.plan (BigNatWholeProof.bigFast P cert) g = .bigNat) &&
        LinkPasses.fnMemB (GuardedGlMul.fallbackFn r.lowered g) fnsRun &&
        LinkPasses.fnMemB (GuardedGlMul.wrapperFn r.lowered g) fnsRun
      | none => false) ||
     (hasGlToField &&
      BigNatGlSubProof.checkGuardedSubBindingOn fnsRun P cert plan g) ||
     (hasGlToField &&
      match retDataLayoutTriple? P cert plan g with
      | some (d, idx, k) =>
        BigNatExtGlProof.checkGuardedExtAddOn P cert plan fnsRun
          (BigNatU64BytesProof.isAddFn P) g d idx k ||
        BigNatExtGlProof.checkGuardedExtSubOn P cert plan fnsRun
          (isSubFn P) g d idx k ||
        BigNatExtGlProof.checkGuardedExtMulOn P cert plan fnsRun
          (BigNatU64BytesProof.isAddFn P) (isSubFn P) (BigNatU64BytesProof.isMulFn P) g d idx k
      | none => false) ||
     (hasGlLowU64 &&
      BigNatU64BytesProof.checkGuardedU64BytesOn P cert plan fnsRun g) ||
     BigNatU64BytesProof.checkGuardedGlValBytesOn P cert plan fnsRun g ||
     (hasGlToField &&
      (BigNatRoFoldProof.checkGuardedRoFold2On P cert plan fnsRun g ||
       BigNatRoFoldProof.checkGuardedRoFold3On P cert plan fnsRun g)))

def checkGuardedLimbBindingsOn (l : Driver.TypedLinked) (skip : List String)
    (fnsRun : List Lower.Fn) (bindings : List (FunId × String)) (fuel : Nat) : Bool :=
  bindings.isEmpty ||
    match hlow : entryBigLowering l with
    | .error _ => false
    | .ok (lp, plan) =>
      let s := l.prepared.environment.source
      let hasGlDec := GuardedGlMul.checkGlDecodePrim s &&
        LinkPasses.fnMemB GoldilocksLimbMul.decodeFn fnsRun
      let hasGlToField := GlLimbPrimProof.checkGlToFieldPrim s
      let hasGlLowU64 := GlLimbPrimProof.checkGlLowU64FieldsPrim s
      NativeGlBytesProof.checkAgreement s fuel &&
      KernelPrimSpec.checkKernelPrimWorld s &&
      InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s &&
      NativeGlBytesProof.byteNames.all (fun nm => !skip.contains nm) &&
      decide ((fnsRun.map (·.name)).Nodup) &&
      bindings.all fun b =>
        checkGuardedLimbBindingOn fnsRun hasGlDec hasGlToField hasGlLowU64 lp plan hlow b.1 b.2

theorem boundSound_of_checkGuardedLimbBindingsOn {l : Driver.TypedLinked} {skip : List String}
    {fnsRun : List Lower.Fn} {bindings : List (FunId × String)} {fuel : Nat}
    (h : checkGuardedLimbBindingsOn l skip fnsRun bindings fuel = true) (bindSlope bindSlack : Nat)
    (hSlack : 1 ≤ bindSlack := by omega) :
    ∀ lp plan, entryBigLowering l = .ok (lp, plan) →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelative (StructuredEntry.functionsOnly l.firWork) l.lowered.cert plan
          (InlineFuseDriverBridge.unfusedWorldExcept skip l.prepared.environment.source.world fnsRun)
          g chip bindSlope bindSlack := by
  intro lp plan hlow g chip hmem
  have hne : bindings.isEmpty = false := by
    cases bindings with
    | nil => cases hmem
    | cons _ _ => rfl
  unfold checkGuardedLimbBindingsOn at h
  simp only [hne, Bool.false_or] at h
  split at h
  case h_1 => cases h
  case h_2 lp' plan' hlow' =>
    have heq : (Except.ok (lp, plan) : Except String (LoweredProgram × BigNatPlan)) =
        .ok (lp', plan') := hlow.symm.trans hlow'
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hbytes, hkern⟩, hlib⟩, hskip⟩, hnd⟩, hall⟩ := h
    have hasFns : InlineFuseProof.WorldHasFns
        (InlineFuseDriverBridge.unfusedWorldExcept skip l.prepared.environment.source.world fnsRun)
        fnsRun :=
      InlineFuseProof.overlayWorld_hasFns _ hnd
    have agree := agree_unfusedWorldExcept (fns := fnsRun) hskip
      (NativeGlBytesProof.agreement_of_check hbytes)
    have kw := kernelPrimWorld_unfusedWorldExcept (fns := fnsRun) hlib
      (KernelPrimSpec.kernelPrimWorld_of_check Gadgets.goldilocks_fieldCompatible hkern)
    have hb := List.all_eq_true.mp hall (g, chip) hmem
    unfold checkGuardedLimbBindingOn at hb
    obtain ⟨hchip, hop⟩ := (Bool.and_eq_true _ _).mp hb
    have hchip : chip = qualified (funName g) := beq_iff_eq.mp hchip
    subst hchip
    rcases (Bool.or_eq_true _ _).mp hop with hop16 | hro
    · rcases (Bool.or_eq_true _ _).mp hop16 with hop15 | hglVal
      · rcases (Bool.or_eq_true _ _).mp hop15 with hop14 | hu64
        · rcases (Bool.or_eq_true _ _).mp hop14 with hop13 | hext
          · rcases (Bool.or_eq_true _ _).mp hop13 with hop12 | hsub
            · rcases (Bool.or_eq_true _ _).mp hop12 with hadd | hmul
              · obtain ⟨hdecAll, hadd⟩ := (Bool.and_eq_true _ _).mp hadd
                obtain ⟨hglDec, hdec⟩ := (Bool.and_eq_true _ _).mp hdecAll
                have wfPrim := GlLimbPrimProof.glDecodePrim_unfusedWorldExcept (skip := skip)
                  (fns := fnsRun) (GuardedGlMul.worldHasFn_of_checkGlDecodePrim hglDec)
                have wfDec := hasFns GoldilocksLimbMul.decodeFn (LinkPasses.mem_of_fnMemB hdec)
                split at hadd
                case h_1 r _ =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hadd
                  obtain ⟨⟨⟨hargs, hret⟩, hcopy⟩, hwrap⟩ := hadd
                  have hp := RetainedAdd.plan_eq_of_lowering r hlow'
                  have wfCopy := hasFns _ (LinkPasses.mem_of_fnMemB hcopy)
                  have wfWrap := hasFns _ (LinkPasses.mem_of_fnMemB hwrap)
                  exact BigBoundSoundRelative.mono (Nat.zero_le _) (Nat.zero_le _)
                    (hp ▸ SelectedAddContract.guardedAddRelative_world r hargs hret agree kw
                      wfPrim wfDec wfCopy wfWrap)
                case h_2 => cases hadd
              · obtain ⟨hdecAll, hmul⟩ := (Bool.and_eq_true _ _).mp hmul
                obtain ⟨hglDec, hdec⟩ := (Bool.and_eq_true _ _).mp hdecAll
                have wfPrim := GlLimbPrimProof.glDecodePrim_unfusedWorldExcept (skip := skip)
                  (fns := fnsRun) (GuardedGlMul.worldHasFn_of_checkGlDecodePrim hglDec)
                have wfDec := hasFns GoldilocksLimbMul.decodeFn (LinkPasses.mem_of_fnMemB hdec)
                split at hmul
                case h_1 r _ =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmul
                  obtain ⟨⟨⟨hargs, hret⟩, hcopy⟩, hwrap⟩ := hmul
                  have hp := RetainedMul.plan_eq_of_lowering r hlow'
                  have wfCopy := hasFns _ (LinkPasses.mem_of_fnMemB hcopy)
                  have wfWrap := hasFns _ (LinkPasses.mem_of_fnMemB hwrap)
                  exact BigBoundSoundRelative.mono (Nat.zero_le _) (Nat.zero_le _)
                    (hp ▸ SelectedMulContract.guardedRelative_world r hargs hret agree kw
                      wfPrim wfDec wfCopy wfWrap)
                case h_2 => cases hmul
            · obtain ⟨htoField, hsub⟩ := (Bool.and_eq_true _ _).mp hsub
              have gw := GlLimbPrimProof.glToFieldWorld_unfusedWorldExcept (skip := skip)
                (fns := fnsRun) (GlLimbPrimProof.glToFieldWorld_of_check htoField)
              exact BigBoundSoundRelative.mono (Nat.zero_le _) (Nat.zero_le _)
                (BigNatGlSubProof.guardedSubRelative_of_bindingOn agree kw gw hasFns hsub)
          · obtain ⟨htoField, hext⟩ := (Bool.and_eq_true _ _).mp hext
            have gw := GlLimbPrimProof.glToFieldWorld_unfusedWorldExcept (skip := skip)
              (fns := fnsRun) (GlLimbPrimProof.glToFieldWorld_of_check htoField)
            split at hext
            · next d idx k _ =>
              rcases (Bool.or_eq_true _ _).mp hext with hext12 | hextMul
              · rcases (Bool.or_eq_true _ _).mp hext12 with hextAdd | hextSub
                · exact BigBoundSoundRelative.mono (Nat.zero_le _) hSlack
                    (BigNatExtGlProof.guardedExtAddRelative_of_checkOn
                      isAddFn_sound_glf hasFns agree kw gw hextAdd)
                · exact BigBoundSoundRelative.mono (Nat.zero_le _) hSlack
                    (BigNatExtGlProof.guardedExtSubRelative_of_checkOn
                      isSubFn_sound_glf hasFns agree kw gw hextSub)
              · exact BigBoundSoundRelative.mono (Nat.zero_le _) hSlack
                  (BigNatExtGlProof.guardedExtMulRelative_of_checkOn
                    isAddFn_sound_glf isSubFn_sound_glf isMulFn_sound_glf
                    hasFns agree kw gw hextMul)
            · cases hext
        · obtain ⟨hlowPrim, hu64⟩ := (Bool.and_eq_true _ _).mp hu64
          have wfLow := GlLimbPrimProof.glLowU64FieldsPrim_unfusedWorldExcept (skip := skip)
            (fns := fnsRun) (GlLimbPrimProof.worldHasFn_of_checkGlLowU64FieldsPrim hlowPrim)
          exact BigBoundSoundRelative.mono (Nat.zero_le _) (Nat.zero_le _)
            (BigNatU64BytesProof.guardedU64BytesRelative_of_checkOn hu64 agree kw wfLow hasFns)
      · exact BigBoundSoundRelative.mono (Nat.zero_le _) hSlack
          (BigNatU64BytesProof.guardedGlValBytesRelative_of_checkOn hglVal agree kw hasFns)
    · obtain ⟨htoField, hro⟩ := (Bool.and_eq_true _ _).mp hro
      have gw := GlLimbPrimProof.glToFieldWorld_unfusedWorldExcept (skip := skip)
        (fns := fnsRun) (GlLimbPrimProof.glToFieldWorld_of_check htoField)
      rcases (Bool.or_eq_true _ _).mp hro with hro2 | hro3
      · exact BigBoundSoundRelative.mono (Nat.zero_le _) hSlack
          (BigNatRoFoldProof.guardedRoFold2Relative_of_checkOn hasFns agree kw gw hro2)
      · exact BigBoundSoundRelative.mono (Nat.zero_le _) hSlack
          (BigNatRoFoldProof.guardedRoFold3Relative_of_checkOn hasFns agree kw gw hro3)

/-- info: 'IxCC.AiurBackend.CertifiedEntryLimbs.boundSound_of_checkGuardedLimbBindingsOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundSound_of_checkGuardedLimbBindingsOn

end IxCC.AiurBackend.CertifiedEntryLimbs
