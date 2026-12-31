import IxCCAiur.BigNatWholeProof
import IxCCAiur.BigNatChainBridge
import IxCCAiur.CertifiedBindings23
import IxCCAiur.IxVMCertChain
import IxCCAiur.Translate.PureVerifyBridge
import IxCCAiur.CertifiedBuildBridges
import IxCCAiur.BoundAdapters
import IxCC.Recheck.Proof.ClockedFront

/-! # End-to-End Depth-Capped `BigBoundHookBelow` Chain & `hBody`/`hbud` Discharge Helpers

Provides the depth-capped `BigBoundHookBelow` backward simulation chain and compiler-side
`hBody`/`hbud` discharge helpers in a modular satellite module:

1. **Section 1 (`BigBoundHookBelow ↔ BigBoundHookCap` & Depth Arithmetic):**
   - `bigBoundHookCap_of_bigBoundHookBelow` / `bigBoundHookBelow_of_bigBoundHookCap` /
     `bigBoundHookCap_iff_bigBoundHookBelow`: definitional equivalence between
     `CodecBytesBoundSound.BigBoundHookBelow` and `BigNatWholeProof.BigBoundHookCap`.
   - Monotonicity lemmas (`bigBoundHookCap_mono`, `bigBoundHookBelow_mono`) and direct
     `CertifiedBindings23Cert` lifting (`bigBoundHookCap_of_certifiedBindings23`).
   - `groupedCallDepth` and automatic depth-cap discharge lemmas for grouped Goldilocks traces
     (`groupedCircuitDepth_le_groupedCallDepth`, `groupedCircuitDepth_add_one_le_of_minFuel55`,
     `groupedCircuitDepth_add_one_le_of_checkStaticHfuel55`).

2. **Section 2 (Depth-Capped BigNat Backward Simulation & Goldilocks Circuit Soundness):**
   - `typed_backward_sound_big_bound_nonempty_relative_below` and
     `typed_entry_backward_sound_big_bound_relative_below` (via
     `bFunSoundN_of_bCodeSound_cap` + `eval_tCodeBigE_sound_N_cap`, requiring only `d + 1 ≤ maxDepth`).
   - `typed_entry_backward_sound_big_bound_firChain_relative_below` and
     `typed_circuit_sound_big_firChain_bound_relative_below_goldilocks` (discharging
     `d + 1 ≤ maxDepth` automatically from `rows.length ≤ rowCap` and
     `groupedCallDepth rowCap fnCount maxExpand + 1 ≤ maxDepth`, e.g. `maxDepth = natLimit = 2^56`).

3. **Section 3 (End-to-End `IxVMCertChain` Soundness with `BigBoundHookBelow` & All 23 Bindings):**
   - `ixvmC_sound_below`, `ixvmC_sound_of_rowCap_below`, `ixvmC_sound_of_minFuel55_below`, and
     `ixvmC_sound_of_certifiedBindings23` accepting `CertifiedBindings23Cert` directly across ALL
     23 bindings (including `ixvm.prim.str_byte_size`, `blake3.hash`, `blake3.hash_words`).

4. **Section 4 (`Translate.PureVerifyBridge` Driver-Certified `H10` & `VSet.{u}` `no-False` Chain):**
   - `ixvmC_sound_alias_below`, `h10_ixvmC_sound_of_certifiedCutover_below`,
     `h10_ixvmC_sound_of_driverCertified_below`, `h10_ixvmC_sound_of_driverCertified_translator_below`,
     and `h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_below`, plus `strictOk` variants
     simultaneously discharging `hBound` (via `CertifiedBindings23Cert`) and `hbud` (via `strictOk`).

5. **Section 5 (Systematic `hBody` & `hbud` Discharge Helpers):**
   - `firClockBound_of_clockedFront_firChain` (plus literal, exact dead-free structured, and
     relative-bound corollaries): composes Square 2's
     `IxCC.Recheck.front_fir_structured_forward_clocked_explicit_of_arity` with Square 3's
     `FirPassCompose.evalCall_firChain_fwd` to discharge per-function `hBody` bounds from clocked
     source evaluation bounds.
   - `ixvmC_sound_of_certifiedBindings23_checkReflEq`: automatically discharges BOTH `hBound`
     (from `CertifiedBindings23Cert`) AND `hbud` (from `CertifiedBuild.checkActivePtrEqCtorBounded`
     covering both empty `activePtrEqWraps` and `PtrEqReflect.checkReflEqProgramCtorBounded`).

6. **Section 6 (Concrete Goldilocks Non-Vacuity Witness):**
   - `sq5_boundHookBelow_nonvacuous`: constructs a real non-empty `BigNatPlan` program over
     `Goldilocks.F` with a genuine bound precompile (`boundFids = [1]`), inhabits `BigLoweredWorld`,
     `BigBoundHookBelow` / `BigBoundHookCap` at `maxDepth = natLimit = 2^56`, and runs
     `BigNatWholeProof.typed_backward_sound_big_bound_cap`,
     `typed_backward_sound_big_bound_nonempty_relative_below`,
     `typed_entry_backward_sound_big_bound_relative_below`, and
     `typed_entry_backward_sound_big_bound_firChain_relative_below` end-to-end with ZERO `sorry`.

7. **Section 7 (Mechanical Axiom Fences):**
   - `#guard_msgs in #print axioms` on all headline theorems confirming strictly
     `[propext, Classical.choice, Quot.sound]`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BoundHookBelow

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape)
open IxCC.Fir (Program FunId Fun Val Var evalCall)
open IxCC.Fir.Shape (ShapeCert ValsOk)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Lower
  (funName entryName entryParamName qualified qualifyExprF qualifyExpr qualifyName
   callE vE seqE natLimit isPlainExpr isPlainExpr_qualifyExprF qualifyName_funName)
open IxCC.AiurBackend.Backward (EvalFnN EvalArgsN evalFnN_plain_inv evalExprN_call_inv)
open IxCC.AiurBackend.Gadgets (WorldHasFn U64Contracts)
open IxCC.AiurBackend.TypedRep (Rep scanFeatures repOf)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldCompatible64_goldilocks ByteCheckSpec)
open IxCC.AiurBackend.TypedWorld (U32LibraryContracts)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedBackward
  (dummyEnc isCleanNoU32 isCleanNoU32List isPeepholeU32Name isPlainExpr_of_isCleanNoU32
   isNatCoreRep exportParamsOk typed_backward_sound_bounded typed_entry_backward_sound_bounded)
open IxCC.AiurBackend.BigNatLower
  (BigNatPlan BigRep BLowerM coerceBigE lowerProgramWithBigNat)
open IxCC.AiurBackend.BigNatWholeProof
  (GuardedBoundHookCap GuardedHookBelow bFunSoundN_of_bCodeSound_guarded eval_tCodeBigE_sound_N_guarded
   BigLoweredWorld BigBoundHook BigBoundHookCap BigPtrEqClockBudgetOn BigPtrEqClockBudgetRelative
   RelClockBound HeapBelow BTVR BTVRs bigFast paramBigReps retBigRep varBigRep bigCoreProgram
   firValCtorDepth bigProgramState_of_lowered bFunSoundN_of_bCodeSound_cap
   eval_tCodeBigE_sound_N_cap typed_backward_sound_big_bound_cap
   bigPtrEqClockBudgetOn_of_relative bigPtrEqClockBudgetRelative_of_wraps_nil
   bigPtrEqClockBudgetRelative_of_checkReflEq activePtrEqWraps activePtrEqCands
   bigCoreProgram_checked bigCoreProgram_fastOk fastPtrMatch_of_bigCoreProgram_empty
   fastPtrMatch_fun natCoreProgram_of_bigCoreProgram_empty coreProgram_of_bigCoreProgram_empty
   bigCoreProgram_funInfo fastRepEnvOk_datasNatCoreReps
   paramsOk_eq_map_b isCleanNoU32_entryBigArgs isPeepholeU32Name_funName_b
   eval_tEntryBig_args_aux args_eq_map_field_of_forall2_b exportParam_le_of_exportParamsOk
   isBigCoreRep_varBigRep isUnboundFnName)
open IxCC.AiurBackend.BigNatChainBridge
  (groupedCircuitDepth decodedTraceROM romValDepthBound btvr_firValCtorDepth_le_romValDepthBound
   prepared_depth_grouped_activated_heap_sound_bounded_cells
   bigPtrEqClockBudgetRelative_to_ptrEqClockBudget)
open IxCC.AiurBackend.CodecBytesBoundSound
  (BigBoundHookBelow BigBoundSoundRelativeBelow bigBoundHookBelow_of_list)
open IxCC.AiurBackend.CertifiedBindings23
  (CertifiedBindings23Cert certifiedBindings23_bigBoundHookBelow
   certifiedBindings23_bigBoundHookBelow_of_subset)
open IxCC.AiurBackend.FirPassCompose
  (FirChain FirChainExact evalCall_firChain evalCall_firChain_fwd
   evalCall_firChain_fwd_lit evalCall_firChain_fwd_eq_of_deadFree)
open IxCC.AiurBackend.WitnessIO (IxVMIOWorld)
open IxCC.AiurBackend.ParamsEntry
  (ParamsDesc ParamsReadersWorld paramsEntryParamNames paramsEntryBody
   firEncParams firEncDigestArgs paramsEntry_eval_root_N)
open IxCC.AiurBackend.IxVMCertChain
  (IxVMKernelConclusion CD3RootAgreement goldilocksDigestWords ixvmGroupedClockBound
   ixvmGroupedClockBound_le_of_rowCap ixvmGroupedClockBound_le_two_pow_55 paramsBigRepClean
   represents_tuple_nil_eq digestWords_eq_goldilocks paramsAndDigest_to_btvrs_valsOk
   btvr_fieldNat_eq_one tvr_fieldNat_eq_one_cc evalFnN_alias_step
   verify_eq_one_of_fir_run_one ixvmKernelConclusion_of_verify_eq_one
   compiledOfCertified compiledOfCertified_spec)

/-- Alias for the Goldilocks prime field (`Aiur.Library.U32.Goldilocks.F`). -/
abbrev GF : Type := IxVMCertChain.G

/-! ## Section 1: Exact Equivalence `BigBoundHookBelow ↔ BigBoundHookCap` & Depth Arithmetic -/

section HookEquivalenceAndDepth

variable {F : Type} [Field F] [DecidableEq F]

/-- Exact definitional conversion from `CodecBytesBoundSound.BigBoundHookBelow` to
`BigNatWholeProof.BigBoundHookCap` (`S5-02`). -/
theorem bigBoundHookCap_of_bigBoundHookBelow {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    {oB : Option (Nat × Nat)} {maxDepth : Nat}
    (h : BigBoundHookBelow P cert plan world boundFids oB maxDepth) :
    BigBoundHookCap P cert plan world boundFids oB maxDepth :=
  h

/-- Exact definitional conversion from `BigNatWholeProof.BigBoundHookCap` to
`CodecBytesBoundSound.BigBoundHookBelow`. -/
theorem bigBoundHookBelow_of_bigBoundHookCap {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    {oB : Option (Nat × Nat)} {maxDepth : Nat}
    (h : BigBoundHookCap P cert plan world boundFids oB maxDepth) :
    BigBoundHookBelow P cert plan world boundFids oB maxDepth :=
  h

/-- Exact definitional equivalence between `BigNatWholeProof.BigBoundHookCap` and
`CodecBytesBoundSound.BigBoundHookBelow`. -/
theorem bigBoundHookCap_iff_bigBoundHookBelow (P : Program) (cert : ShapeCert)
    (plan : BigNatPlan) (world : World F) (boundFids : List FunId)
    (oB : Option (Nat × Nat)) (maxDepth : Nat) :
    BigBoundHookCap P cert plan world boundFids oB maxDepth ↔
      BigBoundHookBelow P cert plan world boundFids oB maxDepth :=
  Iff.rfl

/-- Parameter and depth-cap monotonicity for `BigBoundHookCap`. -/
theorem bigBoundHookCap_mono {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {boundFids : List FunId} {s₁ s₂ b₁ b₂ maxDepth₁ maxDepth₂ : Nat}
    (hs : s₁ ≤ s₂) (hb : b₁ ≤ b₂) (hd : maxDepth₂ ≤ maxDepth₁)
    (h : BigBoundHookCap P cert plan world boundFids (some (s₁, b₁)) maxDepth₁) :
    BigBoundHookCap P cert plan world boundFids (some (s₂, b₂)) maxDepth₂ := by
  intro f hf fd hfun hsz d' hdLt vs ws h1 r1 h2 hbtvrs hvsOk evN
  obtain ⟨k, v, hk, hcall, hbtvr⟩ :=
    h f hf fd hfun hsz d' (Nat.lt_of_lt_of_le hdLt hd) vs ws h1 r1 h2 hbtvrs hvsOk evN
  exact ⟨k, v, RelClockBound.mono_params hs hb hk, hcall, hbtvr⟩

/-- Parameter and depth-cap monotonicity for `BigBoundHookBelow`. -/
theorem bigBoundHookBelow_mono {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {boundFids : List FunId} {s₁ s₂ b₁ b₂ maxDepth₁ maxDepth₂ : Nat}
    (hs : s₁ ≤ s₂) (hb : b₁ ≤ b₂) (hd : maxDepth₂ ≤ maxDepth₁)
    (h : BigBoundHookBelow P cert plan world boundFids (some (s₁, b₁)) maxDepth₁) :
    BigBoundHookBelow P cert plan world boundFids (some (s₂, b₂)) maxDepth₂ :=
  bigBoundHookBelow_of_bigBoundHookCap (bigBoundHookCap_mono hs hb hd (bigBoundHookCap_of_bigBoundHookBelow h))

/-- Every unconditional `BigBoundHook` satisfies `BigBoundHookCap` at every `maxDepth`. -/
theorem bigBoundHookCap_of_bigBoundHook {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {boundFids : List FunId} {oB : Option (Nat × Nat)}
    (maxDepth : Nat) (h : BigBoundHook P cert plan world boundFids oB) :
    BigBoundHookCap P cert plan world boundFids oB maxDepth :=
  fun f hf fd hfun hsz d' _ vs ws h1 r1 h2 hbtvrs hvsOk evN =>
    h f hf fd hfun hsz d' vs ws h1 r1 h2 hbtvrs hvsOk evN

/-- Lift `CertifiedBindings23Cert` directly into `BigNatWholeProof.BigBoundHookCap` across all
23 certified-linked `IxVM` bindings (`S5-02`). -/
theorem bigBoundHookCap_of_certifiedBindings23 {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings23Cert P cert plan s slope slack maxDepth) :
    BigBoundHookCap P cert plan s.world (c.bindings23.map Prod.fst) (some (slope, slack)) maxDepth :=
  bigBoundHookCap_of_bigBoundHookBelow (certifiedBindings23_bigBoundHookBelow c)

/-- Subset-generalized lift of `CertifiedBindings23Cert` into `BigNatWholeProof.BigBoundHookCap`
supporting both 22-binding shipped builds (without `blake3.hash`) and 23-binding builds. -/
theorem bigBoundHookCap_of_certifiedBindings23_subset {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings23Cert P cert plan s slope slack maxDepth)
    {boundFids : List FunId}
    (hSub : ∀ fid ∈ boundFids, fid ∈ c.bindings23.map Prod.fst) :
    BigBoundHookCap P cert plan s.world boundFids (some (slope, slack)) maxDepth :=
  bigBoundHookCap_of_bigBoundHookBelow (certifiedBindings23_bigBoundHookBelow_of_subset c hSub)

/-- Static call-depth bound for a grouped depth-checked trace with at most `rowCap` rows,
`fnCount` inlined functions, and maximum inline expansion depth `maxExpand`. -/
def groupedCallDepth (rowCap fnCount maxExpand : Nat) : Nat :=
  (rowCap * fnCount) * (maxExpand + 1) + maxExpand

/-- Monotonicity linking `BigNatChainBridge.groupedCircuitDepth` on an actual trace `rows` to
the static `groupedCallDepth` bound for any `rows.length ≤ rowCap`. -/
theorem groupedCircuitDepth_le_groupedCallDepth
    {moduleProg : Aiur.Modules.Program F} {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared) {numRows rowCap : Nat}
    (hrows : numRows ≤ rowCap) :
    groupedCircuitDepth compiled numRows ≤
      groupedCallDepth rowCap
        compiled.circuit.inlined.program.functions.length
        compiled.circuit.inlined.maxExpandDepth := by
  unfold groupedCircuitDepth groupedCallDepth
  have h1 : numRows * compiled.circuit.inlined.program.functions.length ≤
      rowCap * compiled.circuit.inlined.program.functions.length :=
    Nat.mul_le_mul_right _ hrows
  have h2 : (numRows * compiled.circuit.inlined.program.functions.length) *
        (compiled.circuit.inlined.maxExpandDepth + 1) ≤
      (rowCap * compiled.circuit.inlined.program.functions.length) *
        (compiled.circuit.inlined.maxExpandDepth + 1) :=
    Nat.mul_le_mul_right _ h1
  omega

/-- Automatic `groupedCircuitDepth + 1 ≤ maxDepth` discharge from the `minFuel55` caps
(`rows.length ≤ 2^39`, slope cap `≤ 2^15`, slack cap `≤ 2^54`) whenever `2^55 + 1 ≤ maxDepth`
(in particular for `maxDepth = natLimit = 2^56`). -/
theorem groupedCircuitDepth_add_one_le_of_minFuel55
    {moduleProg : Aiur.Modules.Program F} {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    {numRows bindSlope bindSlack ptrSlope ptrSlack romDepth maxDepth : Nat}
    (hrows : numRows ≤ 2 ^ 39)
    (hSlopeCap : (bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
      (compiled.circuit.inlined.maxExpandDepth + 1) ≤ 2 ^ 15)
    (hSlackCap : (bindSlope + 1) * compiled.circuit.inlined.maxExpandDepth +
      Nat.max bindSlack (ptrSlope * romDepth + ptrSlack) ≤ 2 ^ 54)
    (hMaxDepth : 2 ^ 55 + 1 ≤ maxDepth) :
    groupedCircuitDepth compiled numRows + 1 ≤ maxDepth := by
  unfold groupedCircuitDepth
  have hfn : compiled.circuit.inlined.program.functions.length *
      (compiled.circuit.inlined.maxExpandDepth + 1) ≤ 2 ^ 15 := by
    have hpos : 1 ≤ bindSlope + 1 := Nat.succ_pos bindSlope
    have hmul : 1 * compiled.circuit.inlined.program.functions.length *
        (compiled.circuit.inlined.maxExpandDepth + 1) ≤
        (bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
        (compiled.circuit.inlined.maxExpandDepth + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpos)
    simpa only [Nat.one_mul] using hmul.trans hSlopeCap
  have hlin : (numRows * compiled.circuit.inlined.program.functions.length) *
      (compiled.circuit.inlined.maxExpandDepth + 1) ≤ 2 ^ 39 * 2 ^ 15 := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul hrows hfn
  have hexp : compiled.circuit.inlined.maxExpandDepth ≤ 2 ^ 54 := by
    have h1 : compiled.circuit.inlined.maxExpandDepth ≤
        (bindSlope + 1) * compiled.circuit.inlined.maxExpandDepth :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos bindSlope)
    omega
  have h54 : 2 ^ 39 * 2 ^ 15 + 2 ^ 54 ≤ 2 ^ 55 := by decide
  omega

/-- Automatic `groupedCircuitDepth + 1 ≤ maxDepth` discharge directly from
`CertifiedBuild.checkStaticHfuel55 false ... = true`, `numRows ≤ 2^39`, and `2^55 + 1 ≤ maxDepth`
(satisfied automatically at `maxDepth = natLimit = 2^56`). -/
theorem groupedCircuitDepth_add_one_le_of_checkStaticHfuel55
    {moduleProg : Aiur.Modules.Program F} {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    {minFuel numRows bindSlope bindSlack ptrSlope ptrSlack romDepth maxDepth : Nat}
    (hchk : CertifiedBuild.checkStaticHfuel55 false minFuel
      compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth 0 bindSlope bindSlack ptrSlope ptrSlack romDepth = true)
    (hrows : numRows ≤ 2 ^ 39)
    (hMaxDepth : 2 ^ 55 + 1 ≤ maxDepth) :
    groupedCircuitDepth compiled numRows + 1 ≤ maxDepth := by
  unfold CertifiedBuild.checkStaticHfuel55 at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact groupedCircuitDepth_add_one_le_of_minFuel55 compiled hrows hchk.1.2 hchk.2 hMaxDepth

/-- Convenience lemma: `2^55 + 1 ≤ natLimit` (`natLimit = 2^56`). -/
theorem two_pow_55_succ_le_natLimit : 2 ^ 55 + 1 ≤ natLimit := by
  unfold natLimit; omega

end HookEquivalenceAndDepth

/-! ## Section 2: Depth-Capped BigNat Backward Simulation & Goldilocks Circuit Soundness -/

section DepthCappedBigNat

variable {F : Type} [Field F] [DecidableEq F]

/-- **Depth-Capped Call-Depth-Relative Bound-Precompile BigNat Backward Simulation
(`typed_backward_sound_big_bound_nonempty_relative_below`):**
Upgrades `BigNatChainBridge.typed_backward_sound_big_bound_nonempty_relative` to accept
`CodecBytesBoundSound.BigBoundHookBelow ... maxDepth` directly (using
`bFunSoundN_of_bCodeSound_cap` + `eval_tCodeBigE_sound_N_cap`), requiring only `d + 1 ≤ maxDepth`. -/
theorem typed_backward_sound_big_bound_nonempty_relative_below {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {boundFids : List FunId} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (hne : plan.isEmpty = false)
    (hbc : bigCoreProgram P cert plan = true)
    {d bindSlope bindSlack ptrSlope ptrSlack valCap maxDepth : Nat} {H : Heap F}
    (hbud : BigPtrEqClockBudgetRelative P cert sched plan ptrSlope ptrSlack)
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P cert).isPtrData dId = true →
      BTVR P cert plan (bigFast P cert) H (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (hBound : BigBoundHookBelow P cert plan world boundFids (some (bindSlope, bindSlack)) maxDepth)
    (hd : d + 1 ≤ maxDepth)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hBelow : Heap.Extends h' H)
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h
      (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h') :
    ∃ k v,
      k ≤ (bindSlope + 1) * (d + 1) + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      Fir.run P k f vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  obtain ⟨ps⟩ := bigProgramState_of_lowered lw.lowered hne
  set slack : Nat := Nat.max bindSlack (ptrSlope * valCap + ptrSlack)
  have hbudOn : BigPtrEqClockBudgetOn P cert sched plan (some H) (some (bindSlope, slack)) :=
    bigPtrEqClockBudgetOn_of_relative hne hbud hcap (Nat.le_max_right _ _)
  have hHookCap : BigBoundHookCap P cert plan world boundFids (some (bindSlope, slack)) maxDepth :=
    bigBoundHookCap_mono (Nat.le_refl bindSlope) (Nat.le_max_left _ _) (Nat.le_refl maxDepth)
      (bigBoundHookCap_of_bigBoundHookBelow hBound)
  obtain ⟨k, v, hk, hcall, hbtvr⟩ :=
    bFunSoundN_of_bCodeSound_cap fc lw ps hbc hbudOn hHookCap (Nat.le_refl maxDepth)
      (fun d' hd' => eval_tCodeBigE_sound_N_cap fc lw ps hbc hbudOn hHookCap d' (Nat.le_of_lt hd'))
      d hd f fd hfun hsz vs ws h r h' hbtvrs hvsOk evN hBelow
  exact ⟨k, v, hk, by rw [IxCC.Fir.run_eq]; exact hcall, hbtvr⟩

/-- The guarded hook suffices at an unbound entry. The backward simulation
establishes the call invariant for internal invocations of bound functions. -/
theorem typed_backward_sound_big_bound_nonempty_relative_below_guarded {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {boundFids : List FunId} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (hne : plan.isEmpty = false)
    (hbc : bigCoreProgram P cert plan = true)
    {d bindSlope bindSlack ptrSlope ptrSlack valCap maxDepth : Nat} {H : Heap F}
    (hbud : BigPtrEqClockBudgetRelative P cert sched plan ptrSlope ptrSlack)
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P cert).isPtrData dId = true →
      BTVR P cert plan (bigFast P cert) H (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (hBound : GuardedHookBelow P cert plan world boundFids (some (bindSlope, bindSlack)) maxDepth)
    (hd : d + 1 ≤ maxDepth)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hUnbound : f ∉ boundFids)
    (hBelow : Heap.Extends h' H)
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h
      (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h') :
    ∃ k v,
      k ≤ (bindSlope + 1) * (d + 1) + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      Fir.run P k f vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  obtain ⟨ps⟩ := bigProgramState_of_lowered lw.lowered hne
  set slack : Nat := Nat.max bindSlack (ptrSlope * valCap + ptrSlack)
  have hbudOn : BigPtrEqClockBudgetOn P cert sched plan (some H) (some (bindSlope, slack)) :=
    bigPtrEqClockBudgetOn_of_relative hne hbud hcap (Nat.le_max_right _ _)
  obtain ⟨guard, hAllowed, hHook⟩ := hBound
  have hHookCap : GuardedBoundHookCap P cert plan world boundFids (some (bindSlope, slack))
      maxDepth guard := by
    intro g hg gd hfd hgSz d' hdLt args ws' h1 r1 h2 reps ok ev allowed
    obtain ⟨k, v, hk, hcall, hres⟩ :=
      hHook g hg gd hfd hgSz d' hdLt args ws' h1 r1 h2 reps ok ev allowed
    exact ⟨k, v, RelClockBound.mono_params (Nat.le_refl _) (Nat.le_max_left _ _) hk, hcall, hres⟩
  obtain ⟨k, v, hk, hcall, hbtvr⟩ :=
    bFunSoundN_of_bCodeSound_guarded fc lw ps hbc hbudOn guard hHookCap (Nat.le_refl maxDepth)
      (fun d' hd' => eval_tCodeBigE_sound_N_guarded fc lw ps hbc hbudOn guard hHookCap d'
        (Nat.le_of_lt hd'))
      d hd f fd hfun hsz vs ws h r h' hbtvrs hvsOk evN hBelow (hAllowed f hUnbound vs)
  exact ⟨k, v, hk, by rw [IxCC.Fir.run_eq]; exact hcall, hbtvr⟩

/-- Private helper mirroring `BigNatChainBridge.unpack_entryBig_nonempty` for arbitrary `boundFids`. -/
private theorem unpack_entryBig_nonempty_below {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {boundFids : List FunId} {world : World F}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (hne : plan.isEmpty = false)
    (hbc : bigCoreProgram P cert plan = true)
    (hexpOk : exportParamsOk P cert = true)
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F} {d : Nat}
    (evN : EvalFnN world d (qualified (entryName i)) args [] r h') :
    ∃ (fd : Fun) (ns : List Nat) (d' : Nat) (ws : List (SourceValue F)) (hm : Heap F),
      P.fun? f = some fd ∧ f < P.size ∧ d' < d ∧
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      lp.exportReps[i]? = some (retBigRep cert plan (bigFast P cert) f).toBaseRep ∧
      ValsOk cert dummyEnc (cert.fn f).params (ns.map fun n => .lit (.nat n)) ∧
      BTVRs P cert plan (bigFast P cert) hm
        (paramBigReps cert plan (bigFast P cert) f fd) (ns.map fun n => .lit (.nat n)) ws ∧
      EvalFnN world d' (qualified (funName f)) ws hm r h' := by
  obtain ⟨ps⟩ := bigProgramState_of_lowered lw.lowered hne
  have hchk := bigCoreProgram_checked hbc
  have hwf := hchk.wf
  have hdatas := fastRepEnvOk_datasNatCoreReps (bigCoreProgram_fastOk hbc)
  obtain ⟨fd, st1, st2, argEs, hfun, hsz, hrepGet, hchk56, hmap, hdem2, hfl2, hwfEnt⟩ :=
    ps.hasEntry lw hexp
  obtain ⟨_, _, hparamInfo, _, _, _⟩ := bigCoreProgram_funInfo hbc hfun hsz
  obtain ⟨hpsOk, _⟩ := hchk.funs f fd hfun
  have hparamsEq : (cert.fn f).params = (fd.params.map Prod.fst).map (cert.fn f).var :=
    paramsOk_eq_map_b hpsOk
  have hcleanArgs : isCleanNoU32List argEs = true :=
    (isCleanNoU32_entryBigArgs hdatas (fun p hp => by
      obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip hp).2
      rw [← hqEq]
      exact isBigCoreRep_varBigRep (hparamInfo q hq).1 (hparamInfo q hq).2) hmap).2
  have hnotU32Fun : isPeepholeU32Name (funName f) = false := isPeepholeU32Name_funName_b f
  have hplain : isPlainExpr (qualifyExprF F (callE (funName f) argEs)) = true := by
    rw [isPlainExpr_qualifyExprF]
    exact isPlainExpr_of_isCleanNoU32 (by simp [callE, isCleanNoU32, hnotU32Fun, hcleanArgs])
  obtain ⟨hlen, evBody⟩ := evalFnN_plain_inv hwfEnt hplain evN
  simp only [callE, qualifyExprF, qualifyExpr, qualifyName_funName, Option.map_some,
    Aiur.Generic.Expr.map, List.map_map] at evBody
  obtain ⟨d', ws, hm, hd', hargsEv, hcal⟩ := evalExprN_call_inv evBody
  have hargsEv' : EvalArgsN world d [] (((List.range fd.params.length).map entryParamName).zip args)
      (argEs.map (qualifyExprF F)) [] ws hm := hargsEv
  set pVars := fd.params.map Prod.fst
  have hlenPV : pVars.length = fd.params.length := by simp [pVars]
  have hitemsMap :
      (((List.range fd.params.length).zip pVars).map fun (j, v) => (j, varBigRep cert plan (bigFast P cert) f v)) =
      (List.range fd.params.length).zip (pVars.map fun p => varBigRep cert plan (bigFast P cert) f p) := by
    have hzipMap : ∀ {α β γ : Type} (l1 : List α) (l2 : List β) (g : β → γ),
        (l1.zip l2).map (fun (a, b) => (a, g b)) = l1.zip (l2.map g) := by
      intro _ _ _ l1; induction l1 with
      | nil => intro _ _; rfl
      | cons _ tl ih => intro l2 g; cases l2 with | nil => rfl | cons _ tl2 => simp [ih]
    exact hzipMap _ _ _
  have hmap' : ((((List.range fd.params.length).zip pVars).map
      fun (j, v) => (j, varBigRep cert plan (bigFast P cert) f v)).mapM (m := BLowerM)
      fun (j, pr) =>
        coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
          (.base (.nat natLimit)) pr
          (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) st1 =
      .ok (argEs, st2) := by
    rw [hitemsMap]; exact hmap
  have hchk56Items : ((List.range fd.params.length).zip pVars) ≠ [] → lp.demand.needCheckU56 = true := by
    intro hneL; apply hchk56
    cases hlen0 : fd.params.length with
    | zero => simp [hlen0] at hneL
    | succ _ => omega
  have hallItems : ∀ p ∈ (List.range fd.params.length).zip pVars,
      (Shape.natLt natLimit).le ((cert.fn f).var p.2) = true ∧
      (bigFast P cert).repOf ((cert.fn f).var p.2) =
        repOf P cert (scanFeatures P) ((cert.fn f).var p.2) ∧
      isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn f).var p.2)) = true := by
    intro p hp
    have hpMem : p.2 ∈ pVars := (List.of_mem_zip hp).2
    exact ⟨exportParam_le_of_exportParamsOk hexpOk hexp hfun p.2 hpMem,
      (hparamInfo p.2 hpMem).1, (hparamInfo p.2 hpMem).2⟩
  obtain ⟨ns, hns, hlocs, hvalsOk, hbtvrs, _⟩ :=
    eval_tEntryBig_args_aux fc lw ps hbc hwf hchk56Items hallItems hmap' hdem2 hfl2 hargsEv'
  have hlenA : args.length = pVars.length := by
    simp only [List.length_map, List.length_range] at hlen; omega
  have hargsEq : args = ns.map (fun n => .field (n : F)) := by
    have hlocs' : List.Forall₂ (fun (p : Nat × Var) (n : Nat) =>
        (((List.range pVars.length).map entryParamName).zip args).find? (·.1 == entryParamName p.1) =
          some (entryParamName p.1, .field (n : F)))
        ((List.range pVars.length).zip pVars) ns := by
      rw [hlenPV]; exact hlocs
    exact args_eq_map_field_of_forall2_b hlenA hlocs'
  have hmapSnd : ((List.range fd.params.length).zip pVars).map Prod.snd = pVars :=
    List.map_snd_zip (by simp [hlenPV])
  have hvalsOk' : ValsOk cert dummyEnc (cert.fn f).params (ns.map fun n => .lit (.nat n)) := by
    have hmapV : (((List.range fd.params.length).zip pVars).map fun p => (cert.fn f).var p.2) =
        pVars.map (cert.fn f).var := by
      have : (((List.range fd.params.length).zip pVars).map fun p => (cert.fn f).var p.2) =
          (((List.range fd.params.length).zip pVars).map Prod.snd).map (cert.fn f).var := by
        rw [List.map_map]; rfl
      rw [this, hmapSnd]
    rw [hparamsEq, ← hmapV]; exact hvalsOk
  have hbtvrs' : BTVRs P cert plan (bigFast P cert) hm
      (paramBigReps cert plan (bigFast P cert) f fd) (ns.map fun n => .lit (.nat n)) ws := by
    have hmapR : (((List.range fd.params.length).zip pVars).map
        fun p => varBigRep cert plan (bigFast P cert) f p.2) =
        paramBigReps cert plan (bigFast P cert) f fd := by
      have : (((List.range fd.params.length).zip pVars).map
          fun p => varBigRep cert plan (bigFast P cert) f p.2) =
          (((List.range fd.params.length).zip pVars).map Prod.snd).map (varBigRep cert plan (bigFast P cert) f) := by
        rw [List.map_map]; rfl
      rw [this, hmapSnd]; rfl
    rwa [← hmapR]
  exact ⟨fd, ns, d', ws, hm, hfun, hsz, hd', hns, hargsEq, hrepGet, hvalsOk', hbtvrs', hcal⟩

omit [Field F] [DecidableEq F] in
private theorem bigRetRep_empty_eq_below {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (hbc : bigCoreProgram P cert plan = true) (hemp : plan.isEmpty = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    retBigRep cert plan (bigFast P cert) f =
      .base (repOf P cert (scanFeatures P) (cert.fn f).ret) := by
  have hpm := fastPtrMatch_of_bigCoreProgram_empty hbc hemp
  obtain ⟨_, _, _, hrepRet, _, _⟩ := bigCoreProgram_funInfo hbc hfun hsz
  obtain ⟨hretNotBig, _⟩ := fastPtrMatch_fun hpm hfun hsz
  unfold BigNatWholeProof.retBigRep; rw [hrepRet]
  cases repOf P cert (scanFeatures P) (cert.fn f).ret <;> simp [hretNotBig]

/-- **Depth-Capped Call-Depth-Relative Bound-Precompile Entrypoint Theorem (`Prog::main<i>`, `S5-02`):**
Accepts `BigBoundHookBelow ... maxDepth` on arbitrary `boundFids` and requires only `d + 1 ≤ maxDepth`. -/
theorem typed_entry_backward_sound_big_bound_relative_below {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {boundFids : List FunId} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (hbc : bigCoreProgram P cert plan = true)
    (hexpOk : exportParamsOk P cert = true)
    {d bindSlope bindSlack ptrSlope ptrSlack valCap maxDepth : Nat}
    (hbud : BigPtrEqClockBudgetRelative P cert sched plan ptrSlope ptrSlack)
    (hBound : plan.isEmpty = false →
      BigBoundHookBelow P cert plan world boundFids (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : plan.isEmpty = true → boundFids = [])
    (hd : d + 1 ≤ maxDepth)
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P cert).isPtrData dId = true →
      BTVR P cert plan (bigFast P cert) h' (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (evN : EvalFnN world d (qualified (entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ (bindSlope + 1) * d + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert plan (bigFast P cert) f).toBaseRep ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  cases hemp : plan.isEmpty with
  | false =>
    obtain ⟨fd, ns, d', ws, hm, hfun, hsz, hd', hns, hargsEq, hrepGet, hvalsOk', hbtvrs', hcal⟩ :=
      unpack_entryBig_nonempty_below fc lw hemp hbc hexpOk hexp evN
    obtain ⟨k, v, hk, hrun, hbtvr⟩ :=
      typed_backward_sound_big_bound_nonempty_relative_below fc lw hemp hbc hbud hcap (hBound hemp)
        (by omega : d' + 1 ≤ maxDepth) hfun hsz (Heap.Extends.refl h') hbtvrs' hvalsOk' hcal
    have hmul : (bindSlope + 1) * (d' + 1) ≤ (bindSlope + 1) * d :=
      Nat.mul_le_mul_left (bindSlope + 1) hd'
    exact ⟨ns, k, v, hns, hargsEq, by omega, hrun, hrepGet, hbtvr⟩
  | true =>
    have hbnil := hEmpty hemp
    subst hbnil
    have hfok := bigCoreProgram_fastOk hbc
    have hpm := fastPtrMatch_of_bigCoreProgram_empty hbc hemp
    have hnc := natCoreProgram_of_bigCoreProgram_empty hbc hemp hexpOk
    obtain ⟨ns, k, v, hns, hargs, hk, hrun, hrepGet, htvr⟩ :=
      typed_entry_backward_sound_bounded fc (lw.toTypedLoweredWorld hemp) hnc hexp
        (bigPtrEqClockBudgetRelative_to_ptrEqClockBudget hbc hemp hbud hcap) evN
    have ⟨fd, hfun, hsz⟩ : ∃ fd, P.fun? f = some fd ∧ f < P.size := by
      obtain ⟨fd, _, _, _, hfun, hsz, _, _, _, _, _⟩ := (lw.toTypedLoweredWorld hemp).hasEntry hexp
      exact ⟨fd, hfun, hsz⟩
    have hretEq := bigRetRep_empty_eq_below hbc hemp hfun hsz
    have hdLe : d ≤ (bindSlope + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos bindSlope)
    have hmaxR : ptrSlope * valCap + ptrSlack ≤ Nat.max bindSlack (ptrSlope * valCap + ptrSlack) :=
      Nat.le_max_right _ _
    exact ⟨ns, k, v, hns, hargs, by omega, hrun, by rw [hretEq]; exact hrepGet,
      hretEq ▸ BTVR.ofTVR hfok hpm htvr⟩

/-- **Depth-Capped BigNat + `BigBoundHookBelow` Entrypoint Soundness through `FirChain`:**
Composes `typed_entry_backward_sound_big_bound_relative_below` with `FirPassCompose.evalCall_firChain`. -/
theorem typed_entry_backward_sound_big_bound_firChain_relative_below {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {boundFids : List FunId} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan world boundFids)
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    {d bindSlope bindSlack ptrSlope ptrSlack valCap maxDepth : Nat}
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false →
      BigBoundHookBelow P4 cert bigPlan world boundFids (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : bigPlan.isEmpty = true → boundFids = [])
    (hd : d + 1 ≤ maxDepth)
    {i : Nat} {f : FunId} (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (evN : EvalFnN world d (qualified (entryName i)) args [] r h')
    (hfuel :
      (bindSlope + 1) * d + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel) :
    ∃ (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ (bindSlope + 1) * d + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep cert bigPlan (bigFast P4 cert) f) v r ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨ns, k, v, hns, hargs, hk, hrun, hrepGet, hbtvr⟩ :=
    typed_entry_backward_sound_big_bound_relative_below fc lw hbc hexpOk hbud hBound hEmpty
      hd hexp4 hcap evN
  have hkMin : k ≤ minFuel := hk.trans hfuel
  have heval4 : evalCall P4 k f (ns.map fun n => .lit (.nat n)) = .ok v := by
    rwa [IxCC.Fir.run_eq] at hrun
  obtain ⟨v0, h0, hrel⟩ := evalCall_firChain hc hkMin hplan hexp0 heval4
  have hmin4 : evalCall P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v :=
    (IxCC.Fir.evalCall_agrees P4 hkMin f _ (by rw [heval4]; intro h; cases h)).trans heval4
  have hmin0 : evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
    (IxCC.Fir.evalCall_agrees P0 hkMin f _ (by rw [h0]; intro h; cases h)).trans h0
  exact ⟨ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, h0, hrel,
    by rw [IxCC.Fir.run_eq]; exact hmin4, hmin0⟩

/-- **Goldilocks Depth-Capped End-to-End Circuit Soundness
(`typed_circuit_sound_big_firChain_bound_relative_below_goldilocks`, `S5-02`):**
Accepts `BigBoundHookBelow ... maxDepth` and discharges `d + 1 ≤ maxDepth` automatically from
`rows.length ≤ rowCap` whenever `groupedCallDepth rowCap fnCount maxExpand + 1 ≤ maxDepth`
(e.g. `maxDepth = natLimit = 2^56`, automatically satisfied for all `rowCap ≤ 2^39` on real
circuits). -/
theorem typed_circuit_sound_big_firChain_bound_relative_below_goldilocks
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {boundFids : List FunId}
    {moduleProg : Aiur.Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world boundFids)
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {args : List (SourceValue GF)} {result : Aiur.Value GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    {rowCap bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat}
    (hrows : rows.length ≤ rowCap)
    (hRowCapLe39 : rowCap ≤ 2 ^ 39)
    (hDepthCap :
      groupedCallDepth rowCap
        compiled.circuit.inlined.program.functions.length
        compiled.circuit.inlined.maxExpandDepth + 1 ≤ maxDepth)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false →
      BigBoundHookBelow P4 cert bigPlan prepared.environment.source.world boundFids
        (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : bigPlan.isEmpty = true → boundFids = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
        minFuel) :
    ∃ (value : SourceValue GF) (heap : Heap GF) (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : GF)) ∧
      k ≤ (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨value, heap, hevalBnd, hrep, hcells, hromValid⟩ :=
    prepared_depth_grouped_activated_heap_sound_bounded_cells prepared compiled physical
      certified bits groupPlan activated selected valid signed rooted outside
      (hrows.trans hRowCapLe39) Aiur.Optimized.Depth.goldilocks_characteristic
      checked arguments decoded
  rw [hname] at hevalBnd
  have hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue GF),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (.base (.data dId)) v w →
      firValCtorDepth v ≤ romValDepthBound (decodedTraceROM compiled rom) :=
    fun _ _ _ hptr hbtvr => btvr_firValCtorDepth_le_romValDepthBound hromValid hcells hptr hbtvr
  have hd : groupedCircuitDepth compiled rows.length + 1 ≤ maxDepth :=
    Nat.le_trans (Nat.add_le_add_right (groupedCircuitDepth_le_groupedCallDepth compiled hrows) 1)
      hDepthCap
  obtain ⟨ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, h0, hrel, hmin4, hmin0⟩ :=
    typed_entry_backward_sound_big_bound_firChain_relative_below hc fieldCompatible64_goldilocks
      lw hbc hexpOk hbud hBound hEmpty hd hexp4 hplan hexp0 hcap
      (Backward.EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  exact ⟨value, heap, ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, hrep, h0, hrel,
    hmin4, hmin0⟩

/-- Automatic `hbud`-discharged companion of
`typed_circuit_sound_big_firChain_bound_relative_below_goldilocks` using
`CertifiedBuild.checkActivePtrEqCtorBounded` (handles both empty `activePtrEqWraps` and
`PtrEqReflect.checkReflEqProgramCtorBounded`). -/
theorem typed_circuit_sound_big_firChain_bound_relative_below_goldilocks_of_checkReflEq
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {boundFids : List FunId}
    {moduleProg : Aiur.Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world boundFids)
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hPtrEq : CertifiedBuild.checkActivePtrEqCtorBounded P4 cert sched bigPlan = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {args : List (SourceValue GF)} {result : Aiur.Value GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    {rowCap bindSlope bindSlack maxDepth : Nat}
    (hrows : rows.length ≤ rowCap)
    (hRowCapLe39 : rowCap ≤ 2 ^ 39)
    (hDepthCap :
      groupedCallDepth rowCap
        compiled.circuit.inlined.program.functions.length
        compiled.circuit.inlined.maxExpandDepth + 1 ≤ maxDepth)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false →
      BigBoundHookBelow P4 cert bigPlan prepared.environment.source.world boundFids
        (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : bigPlan.isEmpty = true → boundFids = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (CertifiedBuild.activePtrEqSlope P4 cert sched bigPlan *
              romValDepthBound (decodedTraceROM compiled rom) +
            CertifiedBuild.activePtrEqSlack P4 cert sched bigPlan) ≤
        minFuel) :
    ∃ (value : SourceValue GF) (heap : Heap GF) (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : GF)) ∧
      k ≤ (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (CertifiedBuild.activePtrEqSlope P4 cert sched bigPlan *
              romValDepthBound (decodedTraceROM compiled rom) +
            CertifiedBuild.activePtrEqSlack P4 cert sched bigPlan) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
  typed_circuit_sound_big_firChain_bound_relative_below_goldilocks hc prepared lw hbc hexpOk
    compiled physical certified bits groupPlan activated selected hname hexp4 hplan hexp0
    valid signed rooted outside hrows hRowCapLe39 hDepthCap checked arguments decoded
    (CertifiedBuild.bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
      (bigCoreProgram_checked hbc) hPtrEq)
    hBound hEmpty hfuel

end DepthCappedBigNat

/-! ## Section 3: End-to-End `IxVMCertChain` Theorems with `BigBoundHookBelow` & `CertifiedBindings23Cert` -/

section IxVMCertChainBelow

universe w

/-- Depth-capped counterpart of `IxVMCertChain.paramsEntry_backward_big_bound_firChain_bounded`:
accepts `BigBoundHookBelow ... maxDepth` and requires only `depth ≤ maxDepth`. -/
theorem paramsEntry_backward_big_bound_firChain_bounded_below
    {F : Type} [Field F] [DecidableEq F]
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {boundFids : List FunId} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan world boundFids)
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld world)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (Lower.qualifyExprF F (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld world desc)
    {depth bindSlope bindSlack ptrSlope ptrSlack valCap maxDepth : Nat}
    {ds : List F} {h' : Heap F}
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false →
      BigBoundHookBelow P4 cert bigPlan world boundFids (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : bigPlan.isEmpty = true → boundFids = [])
    (hDepth : depth ≤ maxDepth)
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h')
    (hfuel :
      (bindSlope + 1) * depth + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel) :
    ∃ (p : ParamsEntry.VerifyParams) (d : IxCCAiur.IxVM.Wire.Addr64) (k : Nat),
      k ≤ (bindSlope + 1) * depth + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      ds = ParamsEntry.digestToFields d ∧
      ParamsEntry.claimDigestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P4 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) ∧
      Fir.run P0 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) ∧
      Fir.run P0 minFuel root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
  obtain ⟨p, d, vp, h1, dRoot, hlt, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hreaders hentry ev
  have hStep : ∃ k : Nat,
      k ≤ (bindSlope + 1) * depth + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      Fir.run P4 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
    cases hemp : bigPlan.isEmpty with
    | false =>
      obtain ⟨hbtvrs, hvalsOk, hRetEq, hRetFn⟩ :=
        paramsAndDigest_to_btvrs_valsOk hfun hdesc hclean hKeys hHints hPRel hdLt
      obtain ⟨k, v, hk, hrun4, hbtvr⟩ :=
        typed_backward_sound_big_bound_nonempty_relative_below fc lw hemp hbc hbud hcap
          (hBound hemp) (Nat.le_trans hlt hDepth) hfun hsz (Heap.Extends.refl h')
          hbtvrs hvalsOk evRoot
      rw [hRetEq] at hbtvr
      have hv1 : v = .lit (.nat 1) := btvr_fieldNat_eq_one fc hRetFn hbtvr
      subst hv1
      have hmul : (bindSlope + 1) * (dRoot + 1) ≤ (bindSlope + 1) * depth :=
        Nat.mul_le_mul_left (bindSlope + 1) hlt
      exact ⟨k, by omega, hrun4⟩
    | true =>
      have hbindNil : boundFids = [] := hEmpty hemp
      subst hbindNil
      obtain ⟨htvrs, hvalsOk, hRetFn⟩ :=
        ParamsEntry.paramsAndDigest_to_tvrs_valsOk hfun hdesc hKeys hHints hPRel hdLt
      have hcore := coreProgram_of_bigCoreProgram_empty hbc hemp
      obtain ⟨k, v, hk, hrun4, htvr⟩ :=
        typed_backward_sound_bounded fc (lw.toTypedLoweredWorld hemp) hcore hfun hsz
          (bigPtrEqClockBudgetRelative_to_ptrEqClockBudget hbc hemp hbud hcap) htvrs hvalsOk evRoot
      have hv1 : v = .lit (.nat 1) := tvr_fieldNat_eq_one_cc fc hRetFn htvr
      subst hv1
      have hdLe : depth ≤ (bindSlope + 1) * depth :=
        Nat.le_mul_of_pos_left depth (Nat.succ_pos bindSlope)
      have hmaxR : ptrSlope * valCap + ptrSlack ≤ Nat.max bindSlack (ptrSlope * valCap + ptrSlack) :=
        Nat.le_max_right _ _
      exact ⟨k, by omega, hrun4⟩
  obtain ⟨k, hk, hrun4⟩ := hStep
  have hkMin : k ≤ minFuel := hk.trans hfuel
  have heval4 : evalCall P4 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
    rwa [IxCC.Fir.run_eq] at hrun4
  obtain ⟨v0, h0, hrel⟩ := evalCall_firChain hc hkMin hplan hexp0 heval4
  have hv01 : v0 = .lit (.nat 1) := DeadFieldErase.ValRel.eq_of_lit hrel
  subst hv01
  have hmin0 : evalCall P0 minFuel root (firEncParams P4 desc p :: firEncDigestArgs d) =
      .ok (.lit (.nat 1)) :=
    (IxCC.Fir.evalCall_agrees P0 hkMin root _ (by rw [h0]; intro h; cases h)).trans h0
  exact ⟨p, d, k, hk, hds, hdLt, hKeys, hHints, hrun4,
    by rw [IxCC.Fir.run_eq]; exact h0,
    by rw [IxCC.Fir.run_eq]; exact hmin0⟩

/-- **Depth-Capped Goldilocks End-to-End `ixvmC_sound_below` (`S5-02`):**
Upgrades `IxVMCertChain.ixvmC_sound` to accept `CodecBytesBoundSound.BigBoundHookBelow ... maxDepth`
directly on arbitrary `boundFids`, requiring only `groupedCircuitDepth compiled rows.length + 1 ≤ maxDepth`. -/
theorem ixvmC_sound_below (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {boundFids : List FunId}
    {moduleProg : Aiur.Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world boundFids)
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF GF (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    {bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false →
      BigBoundHookBelow P4 cert bigPlan prepared.environment.source.world boundFids
        (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : bigPlan.isEmpty = true → boundFids = [])
    (hDepth : groupedCircuitDepth compiled rows.length + 1 ≤ maxDepth)
    (hfuel : ixvmGroupedClockBound compiled rom rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  obtain ⟨value, heap, hevalBnd, hrep, hcells, hromValid⟩ :=
    prepared_depth_grouped_activated_heap_sound_bounded_cells prepared compiled physical
      certified bits groupPlan activated selected valid signed rooted outside hrows
      Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded
  have hvalUnit : value = .tuple [] := represents_tuple_nil_eq hrep
  subst hvalUnit
  rw [hname] at hevalBnd
  have hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue GF),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (.base (.data dId)) v w →
      firValCtorDepth v ≤ romValDepthBound (decodedTraceROM compiled rom) :=
    fun _ _ _ hptr hbtvr => btvr_firValCtorDepth_le_romValDepthBound hromValid hcells hptr hbtvr
  obtain ⟨p, d, k, _, hds, hdLt, hKeys, hHints, _, hrun0, _⟩ :=
    paramsEntry_backward_big_bound_firChain_bounded_below hc fieldCompatible64_goldilocks
      lw hbc hix hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders hbud hBound hEmpty
      (Nat.le_of_succ_le hDepth) hcap (EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  obtain ⟨hdEq, hdLt'⟩ := digestWords_eq_goldilocks hds hdLt
  subst hdEq
  have hrunFront : IxCC.Fir.run front.fir k root
      (firEncParams P4 desc p :: firEncDigestArgs (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)) =
      .ok (.lit (.nat 1)) := by
    rwa [hP0]
  have hv := verify_eq_one_of_fir_run_one hFront hsrc hexpFront hCD3 hKeys hHints hdLt' hrunFront
  exact ⟨p, ixvmKernelConclusion_of_verify_eq_one V hdLt' hKeys hHints hv⟩

/-- **Parametric Row-Cap Corollary (`ixvmC_sound_of_rowCap_below`, `S5-02`):**
Automatically discharges both `hfuel` and `groupedCircuitDepth compiled rows.length + 1 ≤ maxDepth`
from `rows.length ≤ rowCap ≤ 2^39` and `groupedCallDepth rowCap fnCount maxExpand + 1 ≤ maxDepth`. -/
theorem ixvmC_sound_of_rowCap_below (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {boundFids : List FunId}
    {moduleProg : Aiur.Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world boundFids)
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF GF (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    {bindSlope bindSlack ptrSlope ptrSlack rowCap slopeCap slackCap maxDepth : Nat}
    (hrows : rows.length ≤ rowCap)
    (hRowCapLe39 : rowCap ≤ 2 ^ 39)
    (hDepthCap :
      groupedCallDepth rowCap
        compiled.circuit.inlined.program.functions.length
        compiled.circuit.inlined.maxExpandDepth + 1 ≤ maxDepth)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false →
      BigBoundHookBelow P4 cert bigPlan prepared.environment.source.world boundFids
        (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : bigPlan.isEmpty = true → boundFids = [])
    (hSlopeCap : (bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
      (compiled.circuit.inlined.maxExpandDepth + 1) ≤ slopeCap)
    (hSlackCap : (bindSlope + 1) * compiled.circuit.inlined.maxExpandDepth +
      Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
      slackCap)
    (hBudget : rowCap * slopeCap + slackCap ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) :=
  ixvmC_sound_below V hc prepared lw hbc hix compiled physical certified bits groupPlan activated
    selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders hFront hP0 hsrc
    hexpFront hCD3 valid signed rooted outside (hrows.trans hRowCapLe39) checked arguments decoded
    hbud hBound hEmpty
    (Nat.le_trans (Nat.add_le_add_right (groupedCircuitDepth_le_groupedCallDepth compiled hrows) 1)
      hDepthCap)
    (ixvmGroupedClockBound_le_of_rowCap compiled rom hrows hSlopeCap hSlackCap hBudget)

/-- **Specialized `minFuel ≥ 2^55` Corollary (`ixvmC_sound_of_minFuel55_below`, `S5-02`):**
Automatically discharges BOTH `hfuel` AND `groupedCircuitDepth compiled rows.length + 1 ≤ maxDepth`
whenever `2^55 + 1 ≤ maxDepth` (satisfied immediately by `maxDepth = natLimit = 2^56`). -/
theorem ixvmC_sound_of_minFuel55_below (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {boundFids : List FunId}
    {moduleProg : Aiur.Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world boundFids)
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF GF (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    {bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false →
      BigBoundHookBelow P4 cert bigPlan prepared.environment.source.world boundFids
        (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : bigPlan.isEmpty = true → boundFids = [])
    (hminFuel : 2 ^ 55 ≤ minFuel)
    (hMaxDepth : 2 ^ 55 + 1 ≤ maxDepth)
    (hSlopeCap : (bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
      (compiled.circuit.inlined.maxExpandDepth + 1) ≤ 2 ^ 15)
    (hSlackCap : (bindSlope + 1) * compiled.circuit.inlined.maxExpandDepth +
      Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
      2 ^ 54) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) :=
  ixvmC_sound_below V hc prepared lw hbc hix compiled physical certified bits groupPlan activated
    selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders hFront hP0 hsrc
    hexpFront hCD3 valid signed rooted outside hrows checked arguments decoded hbud hBound hEmpty
    (groupedCircuitDepth_add_one_le_of_minFuel55 compiled hrows hSlopeCap hSlackCap hMaxDepth)
    (ixvmGroupedClockBound_le_two_pow_55 compiled rom hrows hminFuel hSlopeCap hSlackCap)

/-- **Master All-23-Bindings `ixvmC_sound_of_certifiedBindings23`:**
Accepts `CertifiedBindings23Cert P4 cert bigPlan prepared.environment.source bindSlope bindSlack maxDepth`
directly across all 23 certified bindings (including
`ixvm.prim.str_byte_size`, `blake3.hash`, `blake3.hash_words`). -/
theorem ixvmC_sound_of_certifiedBindings23 (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {moduleProg : Aiur.Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    {bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat}
    (c : CertifiedBindings23Cert P4 cert bigPlan prepared.environment.source
      bindSlope bindSlack maxDepth)
    (hNe : bigPlan.isEmpty = false)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (c.bindings23.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF GF (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hDepth : groupedCircuitDepth compiled rows.length + 1 ≤ maxDepth)
    (hfuel : ixvmGroupedClockBound compiled rom rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) :=
  ixvmC_sound_below V hc prepared lw hbc hix compiled physical certified bits groupPlan activated
    selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders hFront hP0 hsrc
    hexpFront hCD3 valid signed rooted outside hrows checked arguments decoded hbud
    (fun _ => certifiedBindings23_bigBoundHookBelow c)
    (fun h => absurd h (by rw [hNe]; decide))
    hDepth hfuel

end IxVMCertChainBelow

/-! ## Section 4: `Translate.PureVerifyBridge` Driver-Certified `H10` & `VSet.{u}` `no-False` Chain -/

section PureVerifyBridgeBelow

universe w u

private theorem certifiedBuild_paramsBigRepClean_eq_below (P : Program)
    (cert : ShapeCert) (plan : BigNatPlan) (desc : ParamsDesc) (root : FunId) :
    CertifiedBuild.paramsBigRepClean P cert plan desc root =
      IxVMCertChain.paramsBigRepClean P cert plan desc root := rfl

/-- Depth-capped counterpart of `Translate.ixvmC_sound_alias` accepting
`BigBoundHookBelow ... maxDepth` directly on `boundFids`. -/
theorem ixvmC_sound_alias_below (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {exportsLow : List FunId}
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {boundFids : List FunId}
    {moduleProg : Aiur.Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld { P4 with exports := exportsLow } cert sched lp bigPlan
      prepared.environment.source.world boundFids)
    (hbc : bigCoreProgram { P4 with exports := exportsLow } cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hAlias : WorldHasFn prepared.environment.source.world entry.resolved.name
      paramsEntryParamNames
      (.call (qualified entryName) (some [])
        (paramsEntryParamNames.map (Aiur.Generic.Expr.var (α := GF)))))
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches { P4 with exports := exportsLow } cert root = true)
    (hclean : paramsBigRepClean { P4 with exports := exportsLow } cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF GF (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    {bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative { P4 with exports := exportsLow } cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false →
      BigBoundHookBelow { P4 with exports := exportsLow } cert bigPlan prepared.environment.source.world
        boundFids (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : bigPlan.isEmpty = true → boundFids = [])
    (hDepth : groupedCircuitDepth compiled rows.length + 1 ≤ maxDepth)
    (hfuel : ixvmGroupedClockBound compiled rom rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  let P4Low : Program := { P4 with exports := exportsLow }
  obtain ⟨value, heap, hevalBnd, hrep, hcells, hromValid⟩ :=
    prepared_depth_grouped_activated_heap_sound_bounded_cells prepared compiled physical
      certified bits groupPlan activated selected valid signed rooted outside hrows
      Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded
  have hvalUnit : value = .tuple [] := represents_tuple_nil_eq hrep
  subst hvalUnit
  obtain ⟨dAlias, hltAlias, evEntry⟩ :=
    evalFnN_alias_step (by decide : paramsEntryParamNames.Nodup) hAlias
      (EvalFnN.ofEvalFnBounded hevalBnd)
  have hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue GF),
      (bigFast P4Low cert).isPtrData dId = true →
      BTVR P4Low cert bigPlan (bigFast P4Low cert) heap (.base (.data dId)) v w →
      firValCtorDepth v ≤ romValDepthBound (decodedTraceROM compiled rom) :=
    fun _ _ _ hptr hbtvr => btvr_firValCtorDepth_le_romValDepthBound hromValid hcells hptr hbtvr
  obtain ⟨p, d, _, _, dRoot, hlt, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hreaders hentry
      (EvalFnN.mono (Nat.le_of_lt hltAlias) evEntry)
  have hStep : ∃ k : Nat,
      k ≤ ixvmGroupedClockBound compiled rom rows.length bindSlope bindSlack ptrSlope ptrSlack ∧
      Fir.run P4Low k root (firEncParams P4Low desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
    cases hemp : bigPlan.isEmpty with
    | false =>
      obtain ⟨hbtvrs, hvalsOk, hRetEq, hRetFn⟩ :=
        paramsAndDigest_to_btvrs_valsOk (P := P4Low) hfun hdesc hclean hKeys hHints hPRel hdLt
      obtain ⟨k, v, hk, hrun4, hbtvr⟩ :=
        typed_backward_sound_big_bound_nonempty_relative_below fieldCompatible64_goldilocks
          lw hemp hbc hbud hcap (hBound hemp) (by omega : dRoot + 1 ≤ maxDepth)
          hfun hsz (Heap.Extends.refl heap) hbtvrs hvalsOk evRoot
      rw [hRetEq] at hbtvr
      have hv1 : v = .lit (.nat 1) := btvr_fieldNat_eq_one fieldCompatible64_goldilocks hRetFn hbtvr
      subst hv1
      have hmul : (bindSlope + 1) * (dRoot + 1) ≤
          (bindSlope + 1) * groupedCircuitDepth compiled rows.length :=
        Nat.mul_le_mul_left (bindSlope + 1) hlt
      exact ⟨k, by unfold ixvmGroupedClockBound; omega, hrun4⟩
    | true =>
      have hbindNil : boundFids = [] := hEmpty hemp
      subst hbindNil
      obtain ⟨htvrs, hvalsOk, hRetFn⟩ :=
        ParamsEntry.paramsAndDigest_to_tvrs_valsOk (P := P4Low) hfun hdesc hKeys hHints hPRel hdLt
      have hcore := coreProgram_of_bigCoreProgram_empty (P := P4Low) hbc hemp
      obtain ⟨k, v, hk, hrun4, htvr⟩ :=
        typed_backward_sound_bounded fieldCompatible64_goldilocks
          (lw.toTypedLoweredWorld hemp) hcore hfun hsz
          (bigPtrEqClockBudgetRelative_to_ptrEqClockBudget hbc hemp hbud hcap)
          htvrs hvalsOk evRoot
      have hv1 : v = .lit (.nat 1) := tvr_fieldNat_eq_one_cc fieldCompatible64_goldilocks hRetFn htvr
      subst hv1
      have hdLe : groupedCircuitDepth compiled rows.length ≤
          (bindSlope + 1) * groupedCircuitDepth compiled rows.length :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos bindSlope)
      have hmaxR : ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack ≤
          Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) :=
        Nat.le_max_right _ _
      exact ⟨k, by unfold ixvmGroupedClockBound; omega, hrun4⟩
  obtain ⟨k, hk, hrun4Low⟩ := hStep
  have hrun4 : Fir.run P4 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
    dsimp only [P4Low] at hrun4Low
    rw [Translate.firRun_withExports P4 exportsLow, Translate.firEncParams_withExports P4 exportsLow] at hrun4Low
    exact hrun4Low
  have hkMin : k ≤ minFuel := hk.trans hfuel
  have heval4 : evalCall P4 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
    rwa [IxCC.Fir.run_eq] at hrun4
  obtain ⟨v0, h0, hrel⟩ := evalCall_firChain hc hkMin hplan hexp0 heval4
  have hv01 : v0 = .lit (.nat 1) := DeadFieldErase.ValRel.eq_of_lit hrel
  subst hv01
  obtain ⟨hdEq, hdLt'⟩ := digestWords_eq_goldilocks hds hdLt
  subst hdEq
  have hrunFront : Fir.run front.fir k root
      (firEncParams P4 desc p :: firEncDigestArgs (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)) =
      .ok (.lit (.nat 1)) := by
    rw [hP0, IxCC.Fir.run_eq]
    exact h0
  have hv := verify_eq_one_of_fir_run_one hFront hsrc hexpFront hCD3 hKeys hHints hdLt' hrunFront
  exact ⟨p, ixvmKernelConclusion_of_verify_eq_one V hdLt' hKeys hHints hv⟩

/-- Optimized depth-capped counterpart of `ixvmC_sound_alias_below` supporting certified
`DeadJpErase` (`FirPassCompose.DeadJpStep`, 0 slack) and optional certified `--const-fold`
(`ConstFoldProof.ConstFoldStep`, `+1024` fuel slack when `constFold = true`). -/
theorem ixvmC_sound_alias_opt_below (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 PSplit PBase P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 PSplit fuelPlan minFuel isDead origOf)
    (hdj : FirPassCompose.DeadJpStep PSplit PBase)
    {exportsLow : List FunId}
    {cert : ShapeCert} {constFold : Bool}
    (hcf : ConstFoldProof.ConstFoldStep PBase P4 cert constFold)
    {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {boundFids : List FunId}
    {moduleProg : Aiur.Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld { P4 with exports := exportsLow } cert sched lp bigPlan
      prepared.environment.source.world boundFids)
    (hbc : bigCoreProgram { P4 with exports := exportsLow } cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hAlias : WorldHasFn prepared.environment.source.world entry.resolved.name
      paramsEntryParamNames
      (.call (qualified entryName) (some [])
        (paramsEntryParamNames.map (Aiur.Generic.Expr.var (α := GF)))))
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches { P4 with exports := exportsLow } cert root = true)
    (hclean : paramsBigRepClean { P4 with exports := exportsLow } cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF GF (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    {bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative { P4 with exports := exportsLow } cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false →
      BigBoundHookBelow { P4 with exports := exportsLow } cert bigPlan prepared.environment.source.world
        boundFids (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : bigPlan.isEmpty = true → boundFids = [])
    (hDepth : groupedCircuitDepth compiled rows.length + 1 ≤ maxDepth)
    (hfuel : ixvmGroupedClockBound compiled rom rows.length
      bindSlope bindSlack ptrSlope ptrSlack +
      ConstFoldProof.constFoldFuelSlack constFold ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  let P4Low : Program := { P4 with exports := exportsLow }
  obtain ⟨value, heap, hevalBnd, hrep, hcells, hromValid⟩ :=
    prepared_depth_grouped_activated_heap_sound_bounded_cells prepared compiled physical
      certified bits groupPlan activated selected valid signed rooted outside hrows
      Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded
  have hvalUnit : value = .tuple [] := represents_tuple_nil_eq hrep
  subst hvalUnit
  obtain ⟨dAlias, hltAlias, evEntry⟩ :=
    evalFnN_alias_step (by decide : paramsEntryParamNames.Nodup) hAlias
      (EvalFnN.ofEvalFnBounded hevalBnd)
  have hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue GF),
      (bigFast P4Low cert).isPtrData dId = true →
      BTVR P4Low cert bigPlan (bigFast P4Low cert) heap (.base (.data dId)) v w →
      firValCtorDepth v ≤ romValDepthBound (decodedTraceROM compiled rom) :=
    fun _ _ _ hptr hbtvr => btvr_firValCtorDepth_le_romValDepthBound hromValid hcells hptr hbtvr
  obtain ⟨p, d, _, _, dRoot, hlt, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hreaders hentry
      (EvalFnN.mono (Nat.le_of_lt hltAlias) evEntry)
  have hStep : ∃ k : Nat,
      k ≤ ixvmGroupedClockBound compiled rom rows.length bindSlope bindSlack ptrSlope ptrSlack ∧
      ValsOk cert (IxCC.AiurBackend.TypedBackward.dummyEnc) (cert.fn root).params
        (firEncParams P4Low desc p :: firEncDigestArgs d) ∧
      Fir.run P4Low k root (firEncParams P4Low desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
    cases hemp : bigPlan.isEmpty with
    | false =>
      obtain ⟨hbtvrs, hvalsOk, hRetEq, hRetFn⟩ :=
        paramsAndDigest_to_btvrs_valsOk (P := P4Low) hfun hdesc hclean hKeys hHints hPRel hdLt
      obtain ⟨k, v, hk, hrun4, hbtvr⟩ :=
        typed_backward_sound_big_bound_nonempty_relative_below fieldCompatible64_goldilocks
          lw hemp hbc hbud hcap (hBound hemp) (by omega : dRoot + 1 ≤ maxDepth)
          hfun hsz (Heap.Extends.refl heap) hbtvrs hvalsOk evRoot
      rw [hRetEq] at hbtvr
      have hv1 : v = .lit (.nat 1) := btvr_fieldNat_eq_one fieldCompatible64_goldilocks hRetFn hbtvr
      subst hv1
      have hmul : (bindSlope + 1) * (dRoot + 1) ≤
          (bindSlope + 1) * groupedCircuitDepth compiled rows.length :=
        Nat.mul_le_mul_left (bindSlope + 1) hlt
      exact ⟨k, by unfold ixvmGroupedClockBound; omega, hvalsOk, hrun4⟩
    | true =>
      have hbindNil : boundFids = [] := hEmpty hemp
      subst hbindNil
      obtain ⟨htvrs, hvalsOk, hRetFn⟩ :=
        ParamsEntry.paramsAndDigest_to_tvrs_valsOk (P := P4Low) hfun hdesc hKeys hHints hPRel hdLt
      have hcore := coreProgram_of_bigCoreProgram_empty (P := P4Low) hbc hemp
      obtain ⟨k, v, hk, hrun4, htvr⟩ :=
        typed_backward_sound_bounded fieldCompatible64_goldilocks
          (lw.toTypedLoweredWorld hemp) hcore hfun hsz
          (bigPtrEqClockBudgetRelative_to_ptrEqClockBudget hbc hemp hbud hcap)
          htvrs hvalsOk evRoot
      have hv1 : v = .lit (.nat 1) := tvr_fieldNat_eq_one_cc fieldCompatible64_goldilocks hRetFn htvr
      subst hv1
      have hdLe : groupedCircuitDepth compiled rows.length ≤
          (bindSlope + 1) * groupedCircuitDepth compiled rows.length :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos bindSlope)
      have hmaxR : ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack ≤
          Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) :=
        Nat.le_max_right _ _
      exact ⟨k, by unfold ixvmGroupedClockBound; omega, hvalsOk, hrun4⟩
  obtain ⟨k, hk, hvalsOkLow, hrun4Low⟩ := hStep
  have hEncEq : firEncParams P4Low desc p = firEncParams P4 desc p :=
    Translate.firEncParams_withExports P4 exportsLow desc p
  have hvalsOk : ValsOk cert (IxCC.AiurBackend.TypedBackward.dummyEnc) (cert.fn root).params
      (firEncParams P4 desc p :: firEncDigestArgs d) := hEncEq ▸ hvalsOkLow
  have hrun4Fn : Fir.run (StructuredEntry.functionsOnly P4) k root
      (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
    dsimp only [P4Low] at hrun4Low
    rw [Translate.firRun_withExports P4 exportsLow, Translate.firEncParams_withExports P4 exportsLow] at hrun4Low
    rw [StructuredEntry.functionsOnly, StructuredEntry.run_withExports]
    exact hrun4Low
  have hrunBase := hcf.run_backward hvalsOk hrun4Fn
  have hevalBase : evalCall PBase (k + ConstFoldProof.constFoldFuelSlack constFold) root
      (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
    rw [StructuredEntry.functionsOnly, StructuredEntry.run_withExports] at hrunBase
    rwa [IxCC.Fir.run_eq] at hrunBase
  have hkMin : k + ConstFoldProof.constFoldFuelSlack constFold ≤ minFuel :=
    Nat.le_trans (Nat.add_le_add_right hk _) hfuel
  have h0 := FirPassCompose.evalCall_firChain_deadJp_lit hc hdj hkMin hplan hexp0 hevalBase
  obtain ⟨hdEq, hdLt'⟩ := digestWords_eq_goldilocks hds hdLt
  subst hdEq
  have hrunFront : Fir.run front.fir (k + ConstFoldProof.constFoldFuelSlack constFold) root
      (firEncParams P4 desc p :: firEncDigestArgs (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)) =
      .ok (.lit (.nat 1)) := by
    rw [hP0, IxCC.Fir.run_eq]
    exact h0
  have hv := verify_eq_one_of_fir_run_one hFront hsrc hexpFront hCD3 hKeys hHints hdLt' hrunFront
  exact ⟨p, ixvmKernelConclusion_of_verify_eq_one V hdLt' hKeys hHints hv⟩

/-- Gate-composed `H10` template accepting `CertifiedBindings23Cert` directly (`S5-02`). -/
theorem h10_ixvmC_sound_of_certifiedCutover_below (V : Type w) [Ix.Kernel.SetTheory V]
    (l : Driver.TypedLinked) (fr : Driver.Front) (fuelEraseMin rootIdx : Nat)
    (hCut : CertifiedBuild.CertifiedCutoverHyps l fuelEraseMin false rootIdx (some fr))
    {lpOrig : LoweredProgram} (hRaw : l.loweredRaw? = some lpOrig)
    (hlow : lowerProgramWithBigNat { l.firWork with exports := [] } l.lowered.cert l.resolvedSched true profileRows =
      .ok (lpOrig, l.bigNatPlan))
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    {cids : CertifiedBuild.FrontPureVerifyCIds}
    (hRoot : fr.levels.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hCIds : CertifiedBuild.FrontPureVerifyCIds.ofEnvSrc? fr.input.env fr.levels.src = some cids)
    (hFront : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k srcRoot
        [Translate.encVerifyParams (Translate.toPureVerifyCIds cids) p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative { l.firWork with exports := [] } l.lowered.cert l.resolvedSched
      l.bigNatPlan ptrSlope ptrSlack)
    (hDepth : groupedCircuitDepth
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp) rows.length + 1 ≤ maxDepth)
    (hfuel : ixvmGroupedClockBound
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp)
      rom rows.length bindSlope bindSlack ptrSlope ptrSlack ≤ fuelEraseMin) :
    let compiled := compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      (∃ replays maxChosenDeg,
        Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk = .ok (compiled, replays, maxChosenDeg)) ∧
      ∃ p : ParamsEntry.VerifyParams,
        IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  obtain ⟨hValid, hEqOk⟩ := compiledOfCertified_spec l.prepared compCfg
    perChipDegreeBudget logBlowup extDegree isZk hcomp
  obtain ⟨desc, hDesc⟩ := hCut.paramsActive
  obtain ⟨spec, hAliasSpec, hSpecEntry, entry, selected, hEntryEq⟩ := hCut.aliasSelected
  obtain ⟨hFirEq, _⟩ := hCut.frontHyps fr rfl desc hDesc
  obtain ⟨root, fd, hexp0Get, hexp0Mem, hfun, hsz, hplan⟩ := hCut.rootInfo
  obtain ⟨lpRaw, hRaw', hUnfChk⟩ := hCut.unfusedHyps
  rw [hRaw, Option.some.injEq] at hRaw'
  subst hRaw'
  have lw : BigLoweredWorld { l.firWork with exports := [] } l.lowered.cert l.resolvedSched lpOrig
      l.bigNatPlan l.prepared.environment.source.world l.boundFunIds :=
    CertifiedBuild.bigLoweredWorld_of_checkUnfused fieldCompatible64_goldilocks
      hlow l.prepared.environment.source hUnfChk
  have hc : FirChain l.firInput l.fuelErase.program l.firDead l.firPoly l.firWork
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf := by
    rw [hCut.constFoldEq]
    exact hCut.firChain
  obtain ⟨_, _, hbcLow, hdescLow, hcleanLow, hreaders, hentry, hAliasAll⟩ :=
    hCut.paramsHyps desc hDesc root hexp0Get
  rw [certifiedBuild_paramsBigRepClean_eq_below] at hcleanLow
  have hAlias : WorldHasFn l.prepared.environment.source.world entry.resolved.name
      paramsEntryParamNames
      (.call (qualified (l.paramsEntryName?.getD (entryName 0))) (some [])
        (paramsEntryParamNames.map (Aiur.Generic.Expr.var (α := GF)))) := by
    rw [hEntryEq, ← hSpecEntry]
    exact hAliasAll spec hAliasSpec
  have hCD3 := Translate.cd3RootAgreement_of_certifiedCutoverHyps hCut hDesc hRoot hCIds hRun
  have hexpFront : fr.levels.fir.exports[rootIdx]? = some root := by
    rw [hFirEq]
    exact hexp0Get
  have hHook : BigBoundHookBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
      l.prepared.environment.source.world l.boundFunIds (some (bindSlope, bindSlack)) maxDepth :=
    certifiedBindings23_bigBoundHookBelow_of_subset c23 hBindFids
  rw [← hEntryEq] at signed rooted
  exact ⟨hValid, hEqOk,
    ixvmC_sound_alias_below V hc l.prepared lw hbcLow hCut.ixvmIOWorld
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp)
      physical certified bits groupPlan activated selected hAlias hfun hsz hplan hexp0Mem
      desc hdescLow hcleanLow hentry hreaders hFront hFirEq hRoot hexpFront hCD3 valid signed rooted
      outside hrows checked arguments decoded hbud (fun _ => hHook) hCut.emptyBindings hDepth hfuel⟩

/-- **Driver-Discharged End-to-End Soundness with `CertifiedBindings23Cert`
(`h10_ixvmC_sound_of_driverCertified_below`):**
Composes `Driver.frontCertified`, `Driver.linkTypedWithEnv`,
`CertifiedBuild.evaluateCertifiedCutoverChecks`, and `CertifiedBindings23Cert` directly
across all 23 certified bindings. -/
theorem h10_ixvmC_sound_of_driverCertified_below (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    {cids : CertifiedBuild.FrontPureVerifyCIds}
    (hRoot : fr.levels.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hCIds : CertifiedBuild.FrontPureVerifyCIds.ofEnvSrc? fr.input.env fr.levels.src = some cids)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k srcRoot
        [Translate.encVerifyParams (Translate.toPureVerifyCIds cids) p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative { l.firWork with exports := [] } l.lowered.cert l.resolvedSched
      l.bigNatPlan ptrSlope ptrSlack)
    (hDepth : groupedCircuitDepth
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp) rows.length + 1 ≤ maxDepth)
    (hfuel : ixvmGroupedClockBound
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp)
      rom rows.length bindSlope bindSlack ptrSlope ptrSlack ≤ fuelEraseMin) :
    let compiled := compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      (∃ replays maxChosenDeg,
        Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk = .ok (compiled, replays, maxChosenDeg)) ∧
      ∃ p : ParamsEntry.VerifyParams,
        IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  have hCut := CertifiedBuild.certifiedCutoverChecks_implies_hyps l fuelEraseMin false rootIdx (some fr) hGate
  have hFront := Driver.frontCertified_runFir hFrontDrv
  obtain ⟨_, lpOrig, hRaw, hlow⟩ := Driver.linkTypedWithEnv_certified_low hLinkDrv
  exact h10_ixvmC_sound_of_certifiedCutover_below V l fr fuelEraseMin rootIdx hCut hRaw hlow
    hRoot hCIds hFront hRun hcomp physical certified bits groupPlan activated c23 hBindFids
    valid signed rooted outside hrows checked arguments decoded hbud hDepth hfuel

/-- Translator-aligned + static-`2^55`-fuel driver-discharged `H10` soundness with
`CertifiedBindings23Cert` (automatically discharging `hRoot`, `hCIds`, `hfuel`, and `hDepth`
whenever `2^55 + 1 ≤ maxDepth`, e.g. `maxDepth = natLimit`). -/
theorem h10_ixvmC_sound_of_driverCertified_translator_below (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : Translate.PureVerifyCIds}
    (hBind : Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [Translate.encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    (hMaxDepth : 2 ^ 55 + 1 ≤ maxDepth)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative { l.firWork with exports := [] } l.lowered.cert l.resolvedSched
      l.bigNatPlan ptrSlope ptrSlack)
    (hStatic55 : CertifiedBuild.checkStaticHfuel55 false fuelEraseMin
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      0 bindSlope bindSlack ptrSlope ptrSlack
      (romValDepthBound
        (decodedTraceROM
          (compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) rom)) = true) :
    let compiled := compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      (∃ replays maxChosenDeg,
        Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk = .ok (compiled, replays, maxChosenDeg)) ∧
      ∃ p : ParamsEntry.VerifyParams,
        IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  obtain ⟨⟨_rootAddr, hRoot⟩, cids, hCIds, hEqC⟩ := Translate.checkTranslatorBinding_sound hBind
  let compiled := compiledOfCertified l.prepared compCfg perChipDegreeBudget
    logBlowup extDegree isZk hcomp
  have hfuel := Translate.ixvmGroupedClockBound_le_of_checkStaticHfuel55 compiled rom hStatic55 hrows
  have hDepth := groupedCircuitDepth_add_one_le_of_checkStaticHfuel55 compiled hStatic55 hrows hMaxDepth
  exact h10_ixvmC_sound_of_driverCertified_below V hFrontDrv hLinkDrv hGate hRoot hCIds
    (by rw [hEqC]; exact hRunTrans) hcomp physical certified bits groupPlan activated c23 hBindFids
    valid signed rooted outside hrows checked arguments decoded hbud hDepth hfuel

/-- **Driver-Discharged Consumer-Usable `VSet.{u}` `H10` `no-False` Corollary with
`CertifiedBindings23Cert` (`h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_below`, `S5-02`):**
Composes `Driver.frontCertified` + `Driver.linkTypedWithEnv` + `evaluateCertifiedCutoverChecks` +
`checkTranslatorBinding` + `checkStaticHfuel55` + `CertifiedBindings23Cert` directly to
`ArtifactValid` and consumer-usable `VSet.{u}` `no-False` across all 23 certified bindings. -/
theorem h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_below
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : Translate.PureVerifyCIds}
    (hBind : Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [Translate.encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    (hMaxDepth : 2 ^ 55 + 1 ≤ maxDepth)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative { l.firWork with exports := [] } l.lowered.cert l.resolvedSched
      l.bigNatPlan ptrSlope ptrSlack)
    (hStatic55 : CertifiedBuild.checkStaticHfuel55 false fuelEraseMin
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      0 bindSlope bindSlack ptrSlope ptrSlack
      (romValDepthBound
        (decodedTraceROM
          (compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) rom)) = true)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let compiled := compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      ∃ p : ParamsEntry.VerifyParams,
        let p' := IxVMCertChain.toPureVerifyParams p
        let d := goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
        IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk p' ∧
        IxCCAiur.IxVM.verify p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
          d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
        IxCCAiur.IxVM.b2m16PureAddr64 p'.claim = d ∧
        @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p d ∧
        (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision p' refClaim ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision p'
           (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
             (IxCCAiur.IxVM.Wire.parseClaimHeader
               (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision p' refConstBytes) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hValid, _, p, hConc⟩ :=
    h10_ixvmC_sound_of_driverCertified_translator_below.{u + 1} Ix.Kernel.VSet.{u} hFrontDrv
      hLinkDrv hGate hBind hRunTrans hcomp physical certified bits groupPlan activated
      c23 hBindFids hMaxDepth valid signed rooted outside hrows checked arguments decoded
      hbud hStatic55
  exact ⟨hValid, p, IxVMCertChain.paramsByteListOk_toPureVerifyParams p, hConc.2.2.2.2.1,
    hConc.2.2.2.2.2.1, hConc,
    IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_VSet hΩ hRef hConc
      hKind hSC hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- Strict-gate driver-certified `VSet.{u}` `no-False` corollary discharging BOTH `hBound`
(via `CertifiedBindings23Cert`) AND `hbud` (automatically from `strictOk = true` via
`CertifiedBuild.certifiedCutoverChecks_strict_implies_hyps`, `S5-02` + `S5-10`). -/
theorem h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_strict_below
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    (hGateStrict : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : Translate.PureVerifyCIds}
    (hBind : Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [Translate.encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    (hMaxDepth : 2 ^ 55 + 1 ≤ maxDepth)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hStatic55 : CertifiedBuild.checkStaticHfuel55 false fuelEraseMin
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      0 bindSlope bindSlack
      (CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] } l.lowered.cert l.resolvedSched l.bigNatPlan)
      (CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] } l.lowered.cert l.resolvedSched l.bigNatPlan)
      (romValDepthBound
        (decodedTraceROM
          (compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) rom)) = true)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let compiled := compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      ∃ p : ParamsEntry.VerifyParams,
        let p' := IxVMCertChain.toPureVerifyParams p
        let d := goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
        IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk p' ∧
        IxCCAiur.IxVM.verify p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
          d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
        IxCCAiur.IxVM.b2m16PureAddr64 p'.claim = d ∧
        @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p d ∧
        (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision p' refClaim ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision p'
           (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
             (IxCCAiur.IxVM.Wire.parseClaimHeader
               (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision p' refConstBytes) := by
  have hStrict := CertifiedBuild.certifiedCutoverChecks_strict_implies_hyps l fuelEraseMin false
    rootIdx (some fr) hGateStrict
  have hMand : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true := by
    unfold CertifiedBuild.CertifiedCutoverReport.strictOk at hGateStrict
    simp only [Bool.and_eq_true] at hGateStrict
    exact hGateStrict.1.1
  exact h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_below hΩ hFrontDrv hLinkDrv hMand
    hBind hRunTrans hcomp physical certified bits groupPlan activated c23 hBindFids hMaxDepth
    valid signed rooted outside hrows checked arguments decoded hStrict.ptrEqClockBudget hStatic55
    hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst

end PureVerifyBridgeBelow

/-! ## Section 5: `S5-10` Systematic `hBody` & `hbud` Discharge Helpers -/

section S510DischargeHelpers

universe w

/-- **Constructive `hBody` Compiler-Side Discharge (`firClockBound_of_clockedFront_firChain`, `S5-10`):**
Composes Square 2's `IxCC.Recheck.front_fir_structured_forward_clocked_explicit_of_arity`
(`Src → Lam → Anf → Fir`) with Square 3's `FirPassCompose.evalCall_firChain_fwd`
(`P0 → P1 → P2 → P3 → P4`) to discharge per-function `Fir` clock bounds directly from clocked
source evaluations. -/
theorem firClockBound_of_clockedFront_firChain
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir}
    (hFront : IxCC.Recheck.runFir cfg Psrc c = .ok front)
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : front.src.roots[idx]? = some (addr, root))
    (hexp : front.fir.exports[idx]? = some g)
    (hplan : fuelPlan.get? g = none)
    {srcArgs : List IxCC.Src.Value} {firArgs : List Fir.Val} {anfArgs : List IxCC.Anf.Val}
    (hfo : ∀ v ∈ anfArgs, IxCC.Anf.isFirstOrderVal v = true)
    (hsrcLam : ∀ G, IxCC.Lam.Erase.Proof.Forall2
      (IxCC.Lam.Erase.Proof.VR (IxCC.Lam.Erase.Input.ofProgram front.src front.checked) G)
      srcArgs (anfArgs.map IxCC.Anf.lamOfFO))
    (hanfFir : IxCC.Fir.Proof.VRs front.anf anfArgs firArgs)
    (hcov : front.CoveredFO cfg c idx firArgs.length)
    (har : ∀ gd, front.anf.global? g = some gd → firArgs.length = gd.ps.length)
    {fLam fAnf : Nat → Nat}
    (hLamClk : ∀ gLam, front.lam.roots[idx]? = some gLam →
      ∀ k v, IxCC.Src.run front.src k root srcArgs = .ok v →
        ∃ v', IxCC.Lam.run front.lam (fLam k) gLam (anfArgs.map IxCC.Anf.lamOfFO) = .ok v')
    (hAnfClk : ∀ gLam, front.lam.roots[idx]? = some gLam →
      ∀ k vLam, IxCC.Lam.run front.lam k gLam (anfArgs.map IxCC.Anf.lamOfFO) = .ok vLam →
        ∃ vAnf, IxCC.Anf.run front.anf (fAnf k) g anfArgs = .ok vAnf)
    {kSrc bound : Nat} {vSrc : IxCC.Src.Value}
    (hSrcRun : IxCC.Src.run front.src kSrc root srcArgs = .ok vSrc)
    (hkBound : fAnf (fLam kSrc) ≤ bound)
    (hkMin : fAnf (fLam kSrc) ≤ minFuel) :
    ∃ k vAnf w0 w4,
      k ≤ bound ∧
      Fir.run P4 k g firArgs = .ok w4 ∧
      DeadFieldErase.ValRel isDead w4 w0 ∧
      IxCC.Fir.Proof.VR front.anf vAnf w0 ∧
      IxCC.Recheck.StructuredOutRel front vSrc w0 ∧
      front.srcObs vSrc = IxCC.Fir.obsV w0 ∧
      front.fir.ctors = front.anf.ctors := by
  obtain ⟨vAnf, w0, hFir0, hvr, hRel, hObs, hCtors⟩ :=
    IxCC.Recheck.front_fir_structured_forward_clocked_explicit_of_arity
      hFront hsrc hexp hfo hsrcLam hanfFir hcov har hLamClk hAnfClk hSrcRun
  have heval0 : evalCall front.fir (fAnf (fLam kSrc)) g firArgs = .ok w0 := by
    rwa [IxCC.Fir.run_eq] at hFir0
  have hexpMem : g ∈ front.fir.exports := List.mem_of_getElem? hexp
  obtain ⟨w4, heval4, hvalRel⟩ := evalCall_firChain_fwd hc hkMin hplan hexpMem heval0
  exact ⟨fAnf (fLam kSrc), vAnf, w0, w4, hkBound, by rw [IxCC.Fir.run_eq]; exact heval4,
    hvalRel, hvr, hRel, hObs, hCtors⟩

/-- Exact literal-return `hBody` corollary (e.g. `ixvm.prim.str_byte_size`, `bitvec_to_nat`,
`int_nat_abs`): directly produces `∃ k, k ≤ bound ∧ Fir.run P4 k g firArgs = .ok (.lit (.nat n))`. -/
theorem firClockBound_lit_of_clockedFront_firChain
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir}
    (hFront : IxCC.Recheck.runFir cfg Psrc c = .ok front)
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : front.src.roots[idx]? = some (addr, root))
    (hexp : front.fir.exports[idx]? = some g)
    (hplan : fuelPlan.get? g = none)
    {srcArgs : List IxCC.Src.Value} {firArgs : List Fir.Val} {anfArgs : List IxCC.Anf.Val}
    (hfo : ∀ v ∈ anfArgs, IxCC.Anf.isFirstOrderVal v = true)
    (hsrcLam : ∀ G, IxCC.Lam.Erase.Proof.Forall2
      (IxCC.Lam.Erase.Proof.VR (IxCC.Lam.Erase.Input.ofProgram front.src front.checked) G)
      srcArgs (anfArgs.map IxCC.Anf.lamOfFO))
    (hanfFir : IxCC.Fir.Proof.VRs front.anf anfArgs firArgs)
    (hcov : front.CoveredFO cfg c idx firArgs.length)
    (har : ∀ gd, front.anf.global? g = some gd → firArgs.length = gd.ps.length)
    {fLam fAnf : Nat → Nat}
    (hLamClk : ∀ gLam, front.lam.roots[idx]? = some gLam →
      ∀ k v, IxCC.Src.run front.src k root srcArgs = .ok v →
        ∃ v', IxCC.Lam.run front.lam (fLam k) gLam (anfArgs.map IxCC.Anf.lamOfFO) = .ok v')
    (hAnfClk : ∀ gLam, front.lam.roots[idx]? = some gLam →
      ∀ k vLam, IxCC.Lam.run front.lam k gLam (anfArgs.map IxCC.Anf.lamOfFO) = .ok vLam →
        ∃ vAnf, IxCC.Anf.run front.anf (fAnf k) g anfArgs = .ok vAnf)
    {kSrc bound n : Nat} {vSrc : IxCC.Src.Value}
    (hSrcRun : IxCC.Src.run front.src kSrc root srcArgs = .ok vSrc)
    (hObsNat : front.srcObs vSrc = some (.nat n))
    (hkBound : fAnf (fLam kSrc) ≤ bound)
    (hkMin : fAnf (fLam kSrc) ≤ minFuel) :
    ∃ k, k ≤ bound ∧ Fir.run P4 k g firArgs = .ok (.lit (.nat n)) := by
  obtain ⟨k, _, w0, w4, hk, hrun4, hvalRel, _, _, hObsEq, _⟩ :=
    firClockBound_of_clockedFront_firChain hFront hc hsrc hexp hplan hfo hsrcLam hanfFir
      hcov har hLamClk hAnfClk hSrcRun hkBound hkMin
  have hw0Obs : IxCC.Fir.obsV w0 = some (.nat n) := hObsEq.symm.trans hObsNat
  have hw0Eq : w0 = .lit (.nat n) := by
    cases w0 with
    | erased => simp [IxCC.Fir.obsV] at hw0Obs
    | ctor c fields =>
      simp only [IxCC.Fir.obsV] at hw0Obs
      cases hkey : c.key with
      | src cid =>
        rw [hkey] at hw0Obs
        cases hlist : IxCC.Fir.obsList fields <;> simp [hlist] at hw0Obs
      | _ => rw [hkey] at hw0Obs; simp at hw0Obs
    | lit l =>
      cases l with
      | nat m =>
        simp only [IxCC.Fir.obsV, Option.some.injEq, IxCC.Sem.Obs.nat.injEq] at hw0Obs
        rw [hw0Obs]
      | str _ => simp [IxCC.Fir.obsV] at hw0Obs
  subst hw0Eq
  have hw4Eq : w4 = .lit (.nat n) := hvalRel.eq_of_lit_right
  subst hw4Eq
  exact ⟨k, hk, hrun4⟩

/-- Exact structured-return `hBody` corollary under dead-free exports (`blake3.hash`,
`blake3.hash_words`, `int_*`, `str_append`): pins the exact `Fir.Val` `expected` via
`IxCC.Fir.Proof.vr_obsV_injective` + `evalCall_firChain_fwd_eq_of_deadFree`. -/
theorem firClockBound_exact_of_clockedFront_firChain_deadFree
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir}
    (hFront : IxCC.Recheck.runFir cfg Psrc c = .ok front)
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : front.src.roots[idx]? = some (addr, root))
    (hexp : front.fir.exports[idx]? = some g)
    (hplan : fuelPlan.get? g = none)
    {srcArgs : List IxCC.Src.Value} {firArgs : List Fir.Val} {anfArgs : List IxCC.Anf.Val}
    (hnd : DeadFieldErase.NoDeadFieldsList isDead firArgs)
    (hfo : ∀ v ∈ anfArgs, IxCC.Anf.isFirstOrderVal v = true)
    (hsrcLam : ∀ G, IxCC.Lam.Erase.Proof.Forall2
      (IxCC.Lam.Erase.Proof.VR (IxCC.Lam.Erase.Input.ofProgram front.src front.checked) G)
      srcArgs (anfArgs.map IxCC.Anf.lamOfFO))
    (hanfFir : IxCC.Fir.Proof.VRs front.anf anfArgs firArgs)
    (hcov : front.CoveredFO cfg c idx firArgs.length)
    (har : ∀ gd, front.anf.global? g = some gd → firArgs.length = gd.ps.length)
    {fLam fAnf : Nat → Nat}
    (hLamClk : ∀ gLam, front.lam.roots[idx]? = some gLam →
      ∀ k v, IxCC.Src.run front.src k root srcArgs = .ok v →
        ∃ v', IxCC.Lam.run front.lam (fLam k) gLam (anfArgs.map IxCC.Anf.lamOfFO) = .ok v')
    (hAnfClk : ∀ gLam, front.lam.roots[idx]? = some gLam →
      ∀ k vLam, IxCC.Lam.run front.lam k gLam (anfArgs.map IxCC.Anf.lamOfFO) = .ok vLam →
        ∃ vAnf, IxCC.Anf.run front.anf (fAnf k) g anfArgs = .ok vAnf)
    {kSrc bound : Nat} {vSrc : IxCC.Src.Value} {expected : Fir.Val} {o : IxCC.Sem.Obs}
    (hSrcRun : IxCC.Src.run front.src kSrc root srcArgs = .ok vSrc)
    (hVRexp : ∃ vAnf0, IxCC.Fir.Proof.VR front.anf vAnf0 expected)
    (hoSrc : front.srcObs vSrc = some o)
    (hoExp : IxCC.Fir.obsV expected = some o)
    (hkBound : fAnf (fLam kSrc) ≤ bound)
    (hkMin : fAnf (fLam kSrc) ≤ minFuel) :
    ∃ k, k ≤ bound ∧ Fir.run P4 k g firArgs = .ok expected := by
  obtain ⟨vAnf, w0, hFir0, hvrW, _, hObsEq, _⟩ :=
    IxCC.Recheck.front_fir_structured_forward_clocked_explicit_of_arity
      hFront hsrc hexp hfo hsrcLam hanfFir hcov har hLamClk hAnfClk hSrcRun
  obtain ⟨vAnf0, hvrExp⟩ := hVRexp
  have hoW : IxCC.Fir.obsV w0 = some o := hObsEq.symm.trans hoSrc
  have hwEq : w0 = expected := IxCC.Fir.Proof.vr_obsV_injective hvrW hvrExp hoW hoExp
  rw [hwEq] at hFir0
  have heval0 : evalCall front.fir (fAnf (fLam kSrc)) g firArgs = .ok expected := by
    rwa [IxCC.Fir.run_eq] at hFir0
  have hexpMem : g ∈ front.fir.exports := List.mem_of_getElem? hexp
  have heval4 := evalCall_firChain_fwd_eq_of_deadFree hc hdf hkMin hplan hexpMem hnd heval0
  exact ⟨fAnf (fLam kSrc), hkBound, by rw [IxCC.Fir.run_eq]; exact heval4⟩

/-- **Simultaneous `hBound` + `hbud` Discharged Headline
(`ixvmC_sound_of_certifiedBindings23_checkReflEq`, `S5-02` + `S5-10`):**
Automatically discharges BOTH `hBound` (from `CertifiedBindings23Cert` across all 23 certified
bindings) AND `hbud` (`BigPtrEqClockBudgetRelative`, from `CertifiedBuild.checkActivePtrEqCtorBounded`
which handles both empty `activePtrEqWraps` and `PtrEqReflect.checkReflEqProgramCtorBounded`). -/
theorem ixvmC_sound_of_certifiedBindings23_checkReflEq (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {moduleProg : Aiur.Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    {bindSlope bindSlack maxDepth : Nat}
    (c : CertifiedBindings23Cert P4 cert bigPlan prepared.environment.source
      bindSlope bindSlack maxDepth)
    (hNe : bigPlan.isEmpty = false)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (c.bindings23.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hPtrEq : CertifiedBuild.checkActivePtrEqCtorBounded P4 cert sched bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF GF (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hDepth : groupedCircuitDepth compiled rows.length + 1 ≤ maxDepth)
    (hfuel : ixvmGroupedClockBound compiled rom rows.length bindSlope bindSlack
      (CertifiedBuild.activePtrEqSlope P4 cert sched bigPlan)
      (CertifiedBuild.activePtrEqSlack P4 cert sched bigPlan) ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) :=
  ixvmC_sound_of_certifiedBindings23 V hc prepared c hNe lw hbc hix compiled physical certified
    bits groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders
    hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside hrows checked arguments decoded
    (CertifiedBuild.bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
      (bigCoreProgram_checked hbc) hPtrEq)
    hDepth hfuel

end S510DischargeHelpers

/-! ## Section 6: Concrete Goldilocks Non-Vacuity Witness (`S5-02` + `S5-10`) -/

section ConcreteGoldilocksNonVacuity

/-- Minimal 3-function `Fir.Program` over `Goldilocks.F`:
- `f0()` (exported `[0]`): calls `f1()` and returns the result (`42`),
- `f1()` (**bound** in `boundFids = [1]`): returns `42` (discharged via external chip `DemoChip::answer`),
- `f2()`: returns `0` with schedule `.limbs 64 1`, forcing a genuine non-empty `BigNatPlan`. -/
def demoBigProg : Program :=
  { funs := IxCC.Src.NatMap.ofList
      [ (0, { key := .const 200 []
              params := []
              body := .tcall 1 []
              vars := 0
              joins := 0 })
      , (1, { key := .const 201 []
              params := []
              body := .ret (.lit (.nat 42))
              vars := 0
              joins := 0 })
      , (2, { key := .const 202 []
              params := []
              body := .ret (.lit (.nat 0))
              vars := 0
              joins := 0 }) ]
    size := 3
    exports := [0]
    ctors := []
    known := {} }

/-- Matching `ShapeCert` for `demoBigProg`. -/
def demoBigCert : ShapeCert :=
  { funs := IxCC.Src.NatMap.ofList
      [ (0, { params := []
              ret := .nat
              vars := .leaf
              joins := .leaf })
      , (1, { params := []
              ret := .nat
              vars := .leaf
              joins := .leaf })
      , (2, { params := []
              ret := .nat
              vars := .leaf
              joins := .leaf }) ]
    datas := []
    enums := [] }

/-- Schedule marking `f2` as `.limbs 64 1` so `BigNatLower.lowerProgramWithBigNat` produces a
genuine non-empty `BigNatPlan` (`demoBigPlan.isEmpty = false`), with `autoInline := false`
and non-`ixvm.prim.*` intrinsic markers so `inferBigNatPlanFast` terminates on round 1. -/
def demoBigSched : CircuitSchedule :=
  { autoInline := false
    byFun :=
      [ (0, { intrinsic := some "demo.f0" })
      , (1, { intrinsic := some "demo.f1" })
      , (2, { repr := some (.limbs 64 1), intrinsic := some "demo.f2" }) ] }

/-- Explicit canonical non-empty `BigNatPlan` inferred for `(demoBigProg, demoBigCert, demoBigSched)`. -/
def demoBigPlan : BigNatPlan :=
  { bigVars := ∅, bigRets := (∅ : Std.HashSet Nat).insert 2, bigDataFields := ∅ }

private def demoBigFastVal : BigNatLower.FastRepEnv :=
  { feat := scanFeatures demoBigProg
    datasArr := #[], validDataArr := #[], validEnumSet := ∅, ctorSrcMap := ∅
    ptrDataArr := #[], ptrNeeds := ∅, datasHasW32 := false }

private theorem demoBig_funList : demoBigProg.funList =
    [ (0, { key := .const 200 [], params := [], body := .tcall 1 [], vars := 0, joins := 0 })
    , (1, { key := .const 201 [], params := [], body := .ret (.lit (.nat 42)), vars := 0, joins := 0 })
    , (2, { key := .const 202 [], params := [], body := .ret (.lit (.nat 0)), vars := 0, joins := 0 }) ] := rfl

private theorem demoBig_cfn0 : demoBigCert.fn 0 = { params := [], ret := .nat, vars := .leaf, joins := .leaf } := rfl
private theorem demoBig_cfn1 : demoBigCert.fn 1 = { params := [], ret := .nat, vars := .leaf, joins := .leaf } := rfl
private theorem demoBig_cfn2 : demoBigCert.fn 2 = { params := [], ret := .nat, vars := .leaf, joins := .leaf } := rfl
private theorem demoBig_fun0 : demoBigProg.fun? 0 =
    some { key := .const 200 [], params := [], body := .tcall 1 [], vars := 0, joins := 0 } := rfl
private theorem demoBig_fun1 : demoBigProg.fun? 1 =
    some { key := .const 201 [], params := [], body := .ret (.lit (.nat 42)), vars := 0, joins := 0 } := rfl

private theorem demoBig_bigFast_eq : bigFast demoBigProg demoBigCert = demoBigFastVal := by
  unfold bigFast BigNatLower.buildFastRepEnv demoBigFastVal
  simp [demoBigProg, demoBigCert]

private theorem demoBig_forIn_range'_done {α : Type} (n : Nat) (s : α) (f : α → α) :
    forIn (m := Id) (List.range' 0 (n + 1)) s (fun _ s' => pure (ForInStep.done (f s'))) = pure (f s) := by
  rw [List.range'_succ]
  rfl

private theorem demoBig_inferPlan_eq :
    BigNatLower.inferBigNatPlanFast demoBigProg demoBigCert demoBigSched (bigFast demoBigProg demoBigCert) =
      demoBigPlan := by
  rw [demoBig_bigFast_eq]
  unfold BigNatLower.inferBigNatPlanFast demoBigPlan demoBigFastVal
  rw [demoBig_funList]
  have hDatas : demoBigCert.datas = [] := rfl
  have hLeafSz : (IxCC.Src.NatMap.leaf : IxCC.Src.NatMap Shape).size = 0 := rfl
  have hf0 : ∀ st fd fs,
      BigNatLower.inferBody { feat := scanFeatures demoBigProg } true (some "demo.f0") st 0 fd fs = false :=
    fun _ _ _ => BigNatLower.inferBody_eq_false_of_nonField _ _ _ _ _ _ _ rfl (by simp)
  have hf1 : ∀ st fd fs,
      BigNatLower.inferBody { feat := scanFeatures demoBigProg } true (some "demo.f1") st 1 fd fs = false :=
    fun _ _ _ => BigNatLower.inferBody_eq_false_of_nonField _ _ _ _ _ _ _ rfl (by simp)
  have hf2 : ∀ st fd fs,
      BigNatLower.inferBody { feat := scanFeatures demoBigProg } true (some "demo.f2") st 2 fd fs = false :=
    fun _ _ _ => BigNatLower.inferBody_eq_false_of_nonField _ _ _ _ _ _ _ rfl (by simp)
  simp [demoBig_cfn0, demoBig_cfn1, demoBig_cfn2, hDatas, hLeafSz,
    demoBigSched, CircuitSchedule.forFun,
    BigNatLower.FastRepEnv.isW64, BigNatLower.FastRepEnv.isUnboundedNat,
    BigNatLower.FastRepEnv.repOf, hf0, hf1, hf2,
    Std.HashSet.contains_empty, demoBig_forIn_range'_done]
  refine ⟨?_, ?_, ?_⟩ <;> (conv => lhs; arg 1; whnf) <;>
    (generalize hb : (∅ : Std.HashSet Nat).contains 2 = b;
     have hbf : b = false := hb ▸ Std.HashSet.contains_empty; subst hbf;
     generalize he1 : (∅ : Std.HashSet (FunId × Var)).isEmpty = b1;
     have h1 : b1 = true := he1 ▸ Std.HashSet.isEmpty_empty; subst h1;
     generalize he2 : ((∅ : Std.HashSet Nat).insert 2).isEmpty = b2;
     have h2 : b2 = false := he2 ▸ Std.HashSet.isEmpty_insert; subst h2;
     rfl)

theorem demoBig_plan_nonempty : demoBigPlan.isEmpty = false := by
  simp [demoBigPlan, BigNatPlan.isEmpty]

theorem demoBig_bigCore : bigCoreProgram demoBigProg demoBigCert demoBigPlan = true := by
  unfold bigCoreProgram
  dsimp only
  have hbf := demoBig_bigFast_eq
  unfold bigFast at hbf
  rw [hbf]
  simp only [demoBigPlan, BigNatPlan.isEmpty, Std.HashSet.isEmpty_insert, Bool.and_false,
    Bool.false_and, Bool.not_false, Bool.true_or, Bool.and_true]
  decide

theorem demoBig_exportParamsOk : exportParamsOk demoBigProg demoBigCert = true := by
  decide

theorem demoBig_activePtrEqWraps_nil :
    activePtrEqWraps demoBigProg demoBigCert demoBigSched demoBigPlan = [] := by
  unfold activePtrEqWraps BigNatWholeProof.bigPtrEqWraps
  rw [demoBig_plan_nonempty]
  have hCands : PtrEqReflect.discoverPtrEqCands demoBigProg demoBigCert = [] := rfl
  rw [hCands]
  rfl

theorem demoBig_checkActivePtrEq :
    CertifiedBuild.checkActivePtrEqCtorBounded demoBigProg demoBigCert demoBigSched demoBigPlan = true := by
  unfold CertifiedBuild.checkActivePtrEqCtorBounded
  rw [demoBig_activePtrEqWraps_nil]
  rfl

private abbrev demoBigCx : BigNatLower.BigCx :=
  { base := { P := demoBigProg, cert := demoBigCert, feat := scanFeatures demoBigProg, sched := demoBigSched }
    bigPlan := demoBigPlan
    fast := demoBigFastVal }

private theorem demoBig_natDigits_0 : Lower.natDigits 0 = ['0'] := by unfold Lower.natDigits; simp
private theorem demoBig_natDigits_1 : Lower.natDigits 1 = ['1'] := by unfold Lower.natDigits; simp
private theorem demoBig_natDigits_2 : Lower.natDigits 2 = ['2'] := by unfold Lower.natDigits; simp

private theorem demoBig_entry0_eq : entryName 0 = "main0" := by simp [entryName, demoBig_natDigits_0]
private theorem demoBig_fun0_eq : funName 0 = "f0" := by simp [funName, demoBig_natDigits_0]
private theorem demoBig_fun1_eq : funName 1 = "f1" := by simp [funName, demoBig_natDigits_1]

private theorem demoBig_hret0 : demoBigCx.retRep 0 = .base (.nat natLimit) := by
  simp [demoBigPlan, BigNatLower.BigCx.retRep, BigNatPlan.isBigRet,
    TypedLower.TCx.funShapes, demoBig_cfn0, BigNatLower.FastRepEnv.repOf]

private theorem demoBig_hret1 : demoBigCx.retRep 1 = .base (.nat natLimit) := by
  simp [demoBigPlan, BigNatLower.BigCx.retRep, BigNatPlan.isBigRet,
    TypedLower.TCx.funShapes, demoBig_cfn1, BigNatLower.FastRepEnv.repOf]

private theorem demoBig_hret2 : demoBigCx.retRep 2 = .bigNat := by
  simp [demoBigPlan, BigNatLower.BigCx.retRep, BigNatPlan.isBigRet,
    TypedLower.TCx.funShapes, demoBig_cfn2, BigNatLower.FastRepEnv.repOf]

private def demoBigFinalSt : BigNatLower.BState :=
  { base := { demand := { needU64Bitwise := true } }, needBigNat := true }

private theorem demoBig_tFun0 :
    BigNatLower.tFunBigE demoBigCx 0
      { key := .const 200 [], params := [], body := .tcall 1 [], vars := 0, joins := 0 } none {} =
      .ok ([{ name := "f0", typeParams := [], params := [], result := .field,
              body := .call "f1" (some []) [], isInline := false }], {}) := by
  unfold BigNatLower.tFunBigE
  have h1 : demoBigCx.base.P.fun? 1 =
      some { key := .const 201 [], params := [], body := .ret (.lit (.nat 42)), vars := 0, joins := 0 } :=
    demoBig_fun1
  have hsz : 1 < demoBigCx.base.P.size := by decide
  have hinl : TypedRep.shouldInlineFun demoBigCx.base.P demoBigCx.base.sched 0
      { key := .const 200 [], params := [], body := .tcall 1 [], vars := 0, joins := 0 } = false := rfl
  simp only [demoBig_hret0, demoBig_hret1, h1, hsz, hinl, BigNatLower.tCodeBigE, coerceBigE,
    BigNatLower.BigCx.aiurTy, TypedRep.Rep.aiurTy, Lower.funName, demoBig_natDigits_0, demoBig_natDigits_1,
    callE, BEq.rfl, ↓reduceIte, List.mapM, List.zip, List.map,
    Bind.bind, Pure.pure, StateT.bind, StateT.pure, Except.bind, Except.pure,
    get, getThe, MonadStateOf.get, StateT.get]
  rfl

private theorem demoBig_tFun1 :
    BigNatLower.tFunBigE demoBigCx 1
      { key := .const 201 [], params := [], body := .ret (.lit (.nat 42)), vars := 0, joins := 0 } none {} =
      .ok ([{ name := "f1", typeParams := [], params := [], result := .field,
              body := .literal 42, isInline := false }], {}) := by
  unfold BigNatLower.tFunBigE
  have hinl : TypedRep.shouldInlineFun demoBigCx.base.P demoBigCx.base.sched 1
      { key := .const 201 [], params := [], body := .ret (.lit (.nat 42)), vars := 0, joins := 0 } = false := rfl
  simp only [demoBig_hret1, hinl, BigNatLower.tCodeBigE, BigNatLower.tArgBigE, coerceBigE,
    BigNatLower.BigCx.aiurTy, TypedRep.Rep.aiurTy, Lower.funName, demoBig_natDigits_1,
    List.zip, List.map, Bind.bind, Pure.pure, StateT.bind, StateT.pure, Except.bind, Except.pure,
    get, getThe, MonadStateOf.get, StateT.get]
  rfl

private theorem demoBig_tFun2 :
    BigNatLower.tFunBigE demoBigCx 2
      { key := .const 202 [], params := [], body := .ret (.lit (.nat 0)), vars := 0, joins := 0 } none {} =
      .ok ([{ name := "f2", typeParams := [], params := [], result := BigNatLower.limbsTy,
              body := .call "KernelPrim::klimbs_nil" (some []) [], isInline := false }],
           demoBigFinalSt) := by
  unfold BigNatLower.tFunBigE demoBigFinalSt
  have hinl : TypedRep.shouldInlineFun demoBigCx.base.P demoBigCx.base.sched 2
      { key := .const 202 [], params := [], body := .ret (.lit (.nat 0)), vars := 0, joins := 0 } = false := rfl
  have h0limbs : BigNatLower.natToKlimbsExpr 0 = .call "KernelPrim::klimbs_nil" (some []) [] := by
    unfold BigNatLower.natToKlimbsExpr BigNatLower.natToLimbs BigNatLower.limbsToKlimbsExpr
    simp; rfl
  simp only [demoBig_hret2, hinl, BigNatLower.tCodeBigE, BigNatLower.tArgBigE,
    BigNatLower.BigCx.aiurTy, Lower.funName, demoBig_natDigits_2, h0limbs,
    List.zip, List.map, Bind.bind, Pure.pure, StateT.bind, StateT.pure, Except.bind, Except.pure,
    get, getThe, MonadStateOf.get, StateT.get]
  rfl

private theorem demoBig_tEntry0 (st : BigNatLower.BState) :
    BigNatLower.tEntryBigE demoBigCx 0 0 st =
      .ok (({ name := "main0", typeParams := [], params := [], result := .field,
              body := .call "f0" (some []) [], isInline := false },
            .nat natLimit), st) := by
  unfold BigNatLower.tEntryBigE
  have h0 : demoBigCx.base.P.fun? 0 =
      some { key := .const 200 [], params := [], body := .tcall 1 [], vars := 0, joins := 0 } :=
    demoBig_fun0
  have hsz : 0 < demoBigCx.base.P.size := by decide
  simp [h0, hsz, demoBig_hret0, BigNatLower.BigCx.aiurTy, TypedRep.Rep.aiurTy,
    BigRep.toBaseRep, Lower.entryName, Lower.funName, demoBig_natDigits_0, callE]
  rfl

private theorem demoBig_runBody :
    ((StateT.pure PUnit.unit).bind fun _ =>
      StateT.bind (demoBigProg.funList.mapM fun x => BigNatLower.tFunBigE demoBigCx x.1 x.2 none) fun fnGroups =>
      StateT.bind (((List.range demoBigProg.exports.length).zip demoBigProg.exports).mapM fun x =>
        BigNatLower.tEntryBigE demoBigCx x.1 x.2) fun entries =>
      StateT.pure (fnGroups.flatten, entries) : BLowerM _).run {} =
    .ok (([ { name := "f0", typeParams := [], params := [], result := .field,
              body := .call "f1" (some []) [], isInline := false }
          , { name := "f1", typeParams := [], params := [], result := .field,
              body := .literal 42, isInline := false }
          , { name := "f2", typeParams := [], params := [], result := BigNatLower.limbsTy,
              body := .call "KernelPrim::klimbs_nil" (some []) [], isInline := false } ],
          [({ name := "main0", typeParams := [], params := [], result := .field,
              body := .call "f0" (some []) [], isInline := false },
            .nat natLimit)]), demoBigFinalSt) := by
  have hexps : demoBigProg.exports = [0] := rfl
  rw [demoBig_funList, hexps]
  simp only [List.length_singleton, List.range_one, List.zip_cons_cons, List.zip_nil_left,
    Bind.bind, Pure.pure, StateT.run, StateT.bind, StateT.pure, Except.bind, Except.pure,
    List.mapM, List.mapM.loop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.append_nil, List.flatten_cons, List.flatten_nil,
    demoBig_tFun0, demoBig_tFun1, demoBig_tFun2, demoBig_tEntry0]

private theorem demoBig_lowered_exists :
    ∃ lp, lowerProgramWithBigNat demoBigProg demoBigCert demoBigSched = .ok (lp, demoBigPlan) ∧
      lp.program.functions =
        [ { name := "main0", typeParams := [], params := [], result := .field,
            body := .call "f0" (some []) [], isInline := false }
        , { name := "f0", typeParams := [], params := [], result := .field,
            body := .call "f1" (some []) [], isInline := false }
        , { name := "f1", typeParams := [], params := [], result := .field,
            body := .literal 42, isInline := false }
        , { name := "f2", typeParams := [], params := [], result := BigNatLower.limbsTy,
            body := .call "KernelPrim::klimbs_nil" (some []) [], isInline := false } ] := by
  unfold lowerProgramWithBigNat
  have hbf := demoBig_bigFast_eq
  unfold bigFast at hbf
  have hpl := demoBig_inferPlan_eq
  unfold bigFast at hpl
  dsimp only
  rw [hpl, hbf]
  have hCands : PtrEqReflect.discoverPtrEqCands demoBigProg demoBigCert = [] := rfl
  have hWraps : ∀ isP rD rE, PtrEqReflect.buildPtrEqWraps demoBigProg demoBigCert demoBigSched isP rD rE [] = [] :=
    fun _ _ _ => rfl
  have hctors : Lower.allDistinct (demoBigProg.ctors.map (·.key)) = true := rfl
  have hobj : Lower.allDistinct (Lower.objCtorNames demoBigProg) = true := rfl
  have hdatas : demoBigCert.datas = [] := rfl
  rw [demoBig_plan_nonempty, hCands, hWraps, hctors, hobj, hdatas]
  simp only [Bool.false_eq_true, ↓reduceIte, List.zipIdx_nil, List.forIn_nil, List.find?,
    Pure.pure, Bind.bind, Except.bind, Except.pure]
  rw [demoBig_runBody]
  refine ⟨_, rfl, ?_⟩
  have hrw : List.map Peephole.rewriteFn
      [ { name := "f0", typeParams := [], params := [], result := .field,
          body := .call "f1" (some []) [], isInline := false }
      , { name := "f1", typeParams := [], params := [], result := .field,
          body := .literal 42, isInline := false }
      , { name := "f2", typeParams := [], params := [], result := BigNatLower.limbsTy,
          body := .call "KernelPrim::klimbs_nil" (some []) [], isInline := false } ] =
      [ { name := "f0", typeParams := [], params := [], result := .field,
          body := .call "f1" (some []) [], isInline := false }
      , { name := "f1", typeParams := [], params := [], result := .field,
          body := .literal 42, isInline := false }
      , { name := "f2", typeParams := [], params := [], result := BigNatLower.limbsTy,
          body := .call "KernelPrim::klimbs_nil" (some []) [], isInline := false } ] := rfl
  have hdem : TypedLower.demandedHelpers demoBigFinalSt.base.demand true = [] := rfl
  have hco : BigNatLower.bigDemandedDataCoerceFns demoBigCx demoBigFinalSt.needBigNat demoBigFinalSt.base.demand = [] := by
    simp [BigNatLower.bigDemandedDataCoerceFns, demoBigFinalSt]
  have htier : (if (!demoBigSched.demandLink) = true then TypedRep.TableTier.u64
      else if (demoBigFinalSt.base.demand.needU64Bitwise || demoBigFinalSt.needBigNat) = true then
        TypedRep.TableTier.u64
      else TypedRep.tableTier (scanFeatures demoBigProg) demoBigSched
        (demoBigFinalSt.base.demand.needCheckU56 || demoBigFinalSt.base.demand.needCheckU16 ||
         demoBigFinalSt.base.demand.needCheckU24 || demoBigFinalSt.base.demand.needSubBorrow56 ||
         demoBigFinalSt.base.demand.needMul56 || demoBigFinalSt.base.demand.needDivMod56)) =
      TypedRep.TableTier.u64 := rfl
  dsimp only
  rw [hrw, htier]
  change _ ++ _ ++ (TypedLower.demandedHelpers demoBigFinalSt.base.demand true ++
      BigNatLower.bigDemandedDataCoerceFns demoBigCx demoBigFinalSt.needBigNat demoBigFinalSt.base.demand) = _
  rw [hdem, hco]
  rfl

/-- External precompile chip `DemoChip::answer` implementing bound function `f1`. -/
def demoChipAnswerFn : Aiur.Generic.Function GF :=
  { name := "DemoChip::answer"
    typeParams := []
    params := []
    result := .field
    body := .literal (42 : GF)
    isInline := false }

/-- Bound-function redirect stub for `Prog::f1` calling `DemoChip::answer()`. -/
def demoBoundF1Fn : Aiur.Generic.Function GF :=
  { name := "Prog::f1"
    typeParams := []
    params := []
    result := .field
    body := .call "DemoChip::answer" (some []) []
    isInline := false }

/-- Concrete unbound lowered functions in `demoBigLp.program.functions` (`main0`, `f0`, `f2`). -/
private def demoBigUnboundFns : List Lower.Fn :=
  [ { name := "main0", typeParams := [], params := [], result := .field,
      body := .call "f0" (some []) [], isInline := false }
  , { name := "f0", typeParams := [], params := [], result := .field,
      body := .call "f1" (some []) [], isInline := false }
  , { name := "f2", typeParams := [], params := [], result := BigNatLower.limbsTy,
      body := .call "KernelPrim::klimbs_nil" (some []) [], isInline := false } ]

/-- Concrete `Generic.Source Goldilocks.F` combining all unbound lowered functions
(`Prog::main0`, `Prog::f0`, `Prog::f2`), the bound redirect stub `Prog::f1`, and the external chip
`DemoChip::answer`. -/
def demoBigSource : Aiur.Generic.Source GF :=
  let qualifiedUnbound : List (Aiur.Generic.Function GF) :=
    demoBigUnboundFns.map fun f =>
      { name := qualified f.name
        typeParams := []
        params := f.params
        result := f.result
        body := qualifyExprF GF f.body
        isInline := f.isInline }
  { program := { functions := qualifiedUnbound ++ [demoBoundF1Fn, demoChipAnswerFn]
                 structs := []
                 enums := [] }
    tables := { functions := [] }
    tablesChecked := rfl }

private theorem demoBigSource_findFunction?_of_not_mem (nm : String)
    (hnm : nm ∉ ["Prog::main0", "Prog::f0", "Prog::f2", "Prog::f1", "DemoChip::answer"]) :
    demoBigSource.program.findFunction? nm = none := by
  have hnames : demoBigSource.program.functions.map (·.name) =
      ["Prog::main0", "Prog::f0", "Prog::f2", "Prog::f1", "DemoChip::answer"] := by
    decide
  have hnotMem : ∀ f ∈ demoBigSource.program.functions, (f.name == nm) = false := by
    intro f hf
    have hfName : f.name ∈ demoBigSource.program.functions.map (·.name) :=
      List.mem_map_of_mem hf
    rw [hnames] at hfName
    exact beq_false_of_ne (fun heq => hnm (heq ▸ hfName))
  unfold Aiur.Generic.Program.findFunction?
  exact List.find?_eq_none.mpr fun f hf => by simp [hnotMem f hf]

private theorem ofSymbol_of_head_ne_dollar {nm : String}
    (hnoDollar : nm.toList.head? ≠ some '$') :
    Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
  unfold Instance.ofSymbol
  cases hl : nm.toList with
  | nil => rfl
  | cons c cs =>
    rw [hl] at hnoDollar
    have hc : c ≠ '$' := by simpa using hnoDollar
    simp [hc]

private theorem demoBigSource_prepare_err (nm : String)
    (hnm : nm ∉ ["Prog::main0", "Prog::f0", "Prog::f2", "Prog::f1", "DemoChip::answer"])
    (hnoDollar : nm.toList.head? ≠ some '$') {args : List (SourceValue GF)}
    {res : Types × Environment GF Nat × Aiur.Generic.Expr GF}
    (hprep : demoBigSource.world.prepare nm args = .ok res) : False := by
  simp only [Aiur.Generic.Source.world, sourceWorld] at hprep
  have hsf : demoBigSource.program.sourceFunction? nm = none := by
    unfold Aiur.Generic.Program.sourceFunction?
    have hof : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := ofSymbol_of_head_ne_dollar hnoDollar
    have hfind := demoBigSource_findFunction?_of_not_mem nm hnm
    simp [hof, hfind, Except.toOption, bind]
  simp only [hsf, bind, Except.bind, pure, Except.pure] at hprep
  cases hlook : lookupMap demoBigSource.tables nm args with
  | error _ => simp [hlook] at hprep
  | ok _ =>
    obtain ⟨_, _, hfm, _⟩ := Aiur.lookupMap_spec hlook
    cases hfm

private theorem demoBigSource_no_evalFn_simple (nm : String)
    (hnm : nm ∉ ["Prog::main0", "Prog::f0", "Prog::f2", "Prog::f1", "DemoChip::answer"])
    (hnoDollar : nm.toList.head? ≠ some '$')
    {args : List (SourceValue GF)} {h h' : Heap GF} {r : SourceValue GF}
    (ev : EvalFn demoBigSource.world nm args h r h') : False := by
  cases ev with
  | intro hprep _ => exact demoBigSource_prepare_err nm hnm hnoDollar hprep
  | returned hprep _ => exact demoBigSource_prepare_err nm hnm hnoDollar hprep

private theorem demoBigSource_u64Contracts : U64Contracts demoBigSource.world where
  to_field := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  from_field := fun _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  is_zero := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  sub_with_borrow := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  mul := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  and := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  or := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  xor := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)

private theorem demoBigSource_u32Contracts : U32LibraryContracts demoBigSource.world where
  u8_to_field := fun _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  u8_from_fields := fun _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  u8_xor := fun _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  u8_and := fun _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  u8_or := fun _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  u8_raw_xor := fun _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  u8_raw_and := fun _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  u8_raw_or := fun _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  from_bytes := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  to_bytes := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  compact := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  compact_field := fun _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  from_fields := fun _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  from_field := fun _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  add := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  add3 := fun _ _ _ _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  sub_borrow := fun _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  sub := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  compact_less_than := fun _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  less_than := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  xor := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  and := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  or := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  rotr8 := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  rotr16 := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)

private theorem demoBigSource_kprimContracts :
    KernelPrimSpec.KernelPrimContracts demoBigSource.world where
  u64 := demoBigSource_u64Contracts
  u8_to_field := fun _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  u8_from_field := fun _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  u64_from_fields := fun _ _ _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  u32_from_bytes := fun _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  u64_byte := fun _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  klimbs_nil := fun _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  klimbs_cons := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  klimbs_step := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  klimbs_of_u64 := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  klimbs_to_u64 := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  klimbs_of_field := fun _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  klimbs_to_field := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  klimbs_of_u32 := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  klimbs_to_u32 := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  klimbs_low_u64 := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  klimbs_low_u32 := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  klimbs_low_u16 := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  klimbs_low_u8 := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_is_zero := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_normalize := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_succ := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_pred := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_add := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_sub := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_mul := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_div_mod := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_div := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_mod := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_gcd := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_pow := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_beq := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_ble := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_blt := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_land := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_lor := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_xor := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_shl := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  nat_shr := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  int_neg := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  int_nat_abs := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  int_add := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  int_sub := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  int_mul := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  int_emod := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  int_ediv := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  int_bmod := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  int_bdiv := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  int_pow := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  bitvec_to_nat := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  bitvec_ult := fun _ _ _ _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  str_eq := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  str_append := fun _ _ _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  str_byte_size := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  str_utf8_valid := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  str_utf8_encode := fun _ _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  str_last_char := fun _ _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)

private theorem demoBigSource_byteCheck :
    ∀ b : Bool, ByteCheckSpec demoBigSource.world b
  | false => fun _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)
  | true => fun _ _ _ _ _ ev => False.elim (demoBigSource_no_evalFn_simple _ (by decide) (by decide) ev)

private theorem demoBigSource_worldHasFn_of_mem {g : Lower.Fn}
    (hg : g ∈ demoBigUnboundFns) :
    WorldHasFn demoBigSource.world (qualified g.name) (g.params.map Prod.fst)
      (qualifyExprF GF g.body) := by
  have hnd : (qualified g.name).toList.head? ≠ some '$' := by
    simp [qualified, Lower.moduleName, String.toList_append]
  simp only [demoBigUnboundFns, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact Gadgets.worldHasFn_of_findFunction? demoBigSource hnd rfl rfl
  · exact Gadgets.worldHasFn_of_findFunction? demoBigSource hnd rfl rfl
  · exact Gadgets.worldHasFn_of_findFunction? demoBigSource hnd rfl rfl

private theorem demoBigSource_prepare_of_find {nm : String} {body : Aiur.Generic.Expr GF}
    (hnoDollar : nm.toList.head? ≠ some '$')
    (hfind : demoBigSource.program.findFunction? nm =
      some { name := nm, typeParams := [], params := [], result := .field, body := body, isInline := false }) :
    demoBigSource.world.prepare nm [] = .ok ([], [], body) := by
  have hof : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := ofSymbol_of_head_ne_dollar hnoDollar
  have hsf : demoBigSource.program.sourceFunction? nm =
      some { types := [], params := [], body := body } := by
    unfold Aiur.Generic.Program.sourceFunction?
    rw [hof]
    simp [Except.toOption, hfind, Aiur.Generic.arguments, pure, Except.pure, bind, Except.bind]
  simp [Aiur.Generic.Source.world, sourceWorld, hsf, SourceFunction.prepare]

private theorem demoBigSource_prepare_chip :
    demoBigSource.world.prepare "DemoChip::answer" [] =
      .ok ([], [], .literal (42 : GF)) :=
  demoBigSource_prepare_of_find (by decide) rfl

private theorem demoBigSource_prepare_f1 :
    demoBigSource.world.prepare (qualified (funName 1)) [] =
      .ok ([], [], .call "DemoChip::answer" (some []) []) := by
  rw [demoBig_fun1_eq]
  exact demoBigSource_prepare_of_find (by decide) rfl

private theorem demoBigSource_prepare_f0 :
    demoBigSource.world.prepare (qualified (funName 0)) [] =
      .ok ([], [], .call (qualified (funName 1)) (some []) []) := by
  rw [demoBig_fun0_eq, demoBig_fun1_eq]
  refine demoBigSource_prepare_of_find (by decide) ?_
  have hq : qualifyName "f1" = "Prog::f1" := by
    simpa [demoBig_fun1_eq, qualified, Lower.moduleName] using Lower.qualifyName_funName 1
  change demoBigSource.program.findFunction? "Prog::f0" =
      some { name := "Prog::f0", typeParams := [], params := [], result := .field,
             body := .call "Prog::f1" (some []) [], isInline := false }
  simp only [demoBigSource, demoBigUnboundFns, Aiur.Generic.Program.findFunction?,
    qualified, Lower.moduleName, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
    Option.map_some, List.map, hq]
  rfl

private theorem demoBigSource_prepare_main0 :
    demoBigSource.world.prepare (qualified (entryName 0)) [] =
      .ok ([], [], .call (qualified (funName 0)) (some []) []) := by
  rw [demoBig_entry0_eq, demoBig_fun0_eq]
  refine demoBigSource_prepare_of_find (by decide) ?_
  have hq : qualifyName "f0" = "Prog::f0" := by
    simpa [demoBig_fun0_eq, qualified, Lower.moduleName] using Lower.qualifyName_funName 0
  change demoBigSource.program.findFunction? "Prog::main0" =
      some { name := "Prog::main0", typeParams := [], params := [], result := .field,
             body := .call "Prog::f0" (some []) [], isInline := false }
  simp only [demoBigSource, demoBigUnboundFns, Aiur.Generic.Program.findFunction?,
    qualified, Lower.moduleName, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
    Option.map_some, List.map, hq]
  rfl

private theorem demoBig_retBigRep_0 :
    retBigRep demoBigCert demoBigPlan (bigFast demoBigProg demoBigCert) 0 =
      .base (.nat natLimit) := by
  rw [demoBig_bigFast_eq]
  simp [retBigRep, demoBigPlan, BigNatPlan.isBigRet, demoBig_cfn0,
    BigNatLower.FastRepEnv.repOf]

private theorem demoBig_retBigRep_1 :
    retBigRep demoBigCert demoBigPlan (bigFast demoBigProg demoBigCert) 1 =
      .base (.nat natLimit) := by
  rw [demoBig_bigFast_eq]
  simp [retBigRep, demoBigPlan, BigNatPlan.isBigRet, demoBig_cfn1,
    BigNatLower.FastRepEnv.repOf]

private theorem demoBig_noPtrData (dId : Nat) :
    (bigFast demoBigProg demoBigCert).isPtrData dId = false := by
  rw [demoBig_bigFast_eq]
  rfl

/-- Constructive `BigBoundHookBelow` (and `BigBoundHookCap`) witness for bound function `f1` at
`maxDepth = natLimit` (`= 2^56`) over `Goldilocks.F`. -/
theorem demoBig_boundHookBelow :
    BigBoundHookBelow demoBigProg demoBigCert demoBigPlan demoBigSource.world [1]
      (some (0, 0)) natLimit := by
  intro f hf fd hfun _ d' _ vs ws h1 r1 h2 hbtvrs _ evN
  have hf1 : f = 1 := List.mem_singleton.mp hf
  subst hf1
  have hfd : fd = { key := .const 201 [], params := [], body := .ret (.lit (.nat 42)), vars := 0, joins := 0 } := by
    rw [demoBig_fun1] at hfun; exact Option.some.inj hfun.symm
  subst hfd
  have hparNil : paramBigReps demoBigCert demoBigPlan (bigFast demoBigProg demoBigCert) 1
      { key := .const 201 [], params := [], body := .ret (.lit (.nat 42)), vars := 0, joins := 0 } = [] := rfl
  rw [hparNil] at hbtvrs
  cases hbtvrs
  cases evN with
  | returned hprep evExit =>
    rw [demoBigSource_prepare_f1] at hprep
    injection hprep with hprepEq
    injection hprepEq with hts hrest
    injection hrest with hlocs hbody
    subst hts; subst hlocs; subst hbody
    exact False.elim (Gadgets.no_evalExit_of_plain rfl evExit.toEvalExit)
  | intro hprep evBody =>
    rw [demoBigSource_prepare_f1] at hprep
    injection hprep with hprepEq
    injection hprepEq with hts hrest
    injection hrest with hlocs hbody
    subst hts; subst hlocs; subst hbody
    cases evBody with
    | call _ hargs evChip =>
      cases hargs
      have hsym : instanceName [] "DemoChip::answer" (some []) = "DemoChip::answer" := rfl
      rw [hsym] at evChip
      cases evChip with
      | returned hprepC evExitC =>
        rw [demoBigSource_prepare_chip] at hprepC
        injection hprepC with hEqC
        injection hEqC with htsC hrestC
        injection hrestC with hlocsC hbodyC
        subst htsC; subst hlocsC; subst hbodyC
        exact False.elim (Gadgets.no_evalExit_of_plain rfl evExitC.toEvalExit)
      | intro hprepC evBodyC =>
        rw [demoBigSource_prepare_chip] at hprepC
        injection hprepC with hEqC
        injection hEqC with htsC hrestC
        injection hrestC with hlocsC hbodyC
        subst htsC; subst hlocsC; subst hbodyC
        cases evBodyC
        refine ⟨1, .lit (.nat 42), ?_, ?_, ?_⟩
        · simp only [RelClockBound]; omega
        · simp [evalCall, hfun, IxCC.Fir.eval]; rfl
        · rw [demoBig_retBigRep_1]
          exact BTVR.nat (by unfold natLimit; omega)

private theorem demoBig_evalFnN_f0 :
    EvalFnN demoBigSource.world 2 (qualified (funName 0)) [] [] (.field (42 : GF)) [] := by
  have evChip : EvalFnN demoBigSource.world 0 "DemoChip::answer" [] [] (.field (42 : GF)) [] :=
    .intro demoBigSource_prepare_chip .literal
  have evF1 : EvalFnN demoBigSource.world 1 (qualified (funName 1)) [] [] (.field (42 : GF)) [] :=
    .intro demoBigSource_prepare_f1
      (.call (Nat.lt_succ_self 0) .nil (by simpa [instanceName, Instance.symbol] using evChip))
  exact .intro demoBigSource_prepare_f0
    (.call (Nat.lt_succ_self 1) .nil (by simpa [instanceName, Instance.symbol] using evF1))

private theorem demoBig_evalFnN_main0 :
    EvalFnN demoBigSource.world 3 (qualified (entryName 0)) [] [] (.field (42 : GF)) [] :=
  .intro demoBigSource_prepare_main0
    (.call (Nat.lt_succ_self 2) .nil (by simpa [instanceName, Instance.symbol] using demoBig_evalFnN_f0))

/-- Concrete Goldilocks arithmetic check showing `groupedCallDepth` stays well below
`maxDepth = natLimit = 2^56` even at the maximum `2^39` Goldilocks row cap for realistic circuits. -/
theorem goldilocks_groupedCallDepth_lt_natLimit_witness :
    groupedCallDepth (2 ^ 39) 128 3 + 1 ≤ natLimit := by
  unfold groupedCallDepth natLimit
  decide

/-- **Concrete Goldilocks Non-Vacuity Witness (`sq5_boundHookBelow_nonvacuous`, `S5-02` + `S5-10`):**
Constructively inhabits a non-empty `BigNatPlan` program over `Goldilocks.F` with a real bound
precompile (`boundFids = [1]`), `BigLoweredWorld`, `BigBoundHookBelow` / `BigBoundHookCap` at
`maxDepth = natLimit`, and exercises:
1. `BigNatWholeProof.typed_backward_sound_big_bound_cap`,
2. `typed_backward_sound_big_bound_nonempty_relative_below`,
3. `typed_entry_backward_sound_big_bound_relative_below`, and
4. `typed_entry_backward_sound_big_bound_firChain_relative_below`
with ZERO `sorry` and strictly `[propext, Classical.choice, Quot.sound]`. -/
theorem sq5_boundHookBelow_nonvacuous :
    demoBigPlan.isEmpty = false ∧
    BigBoundHookCap demoBigProg demoBigCert demoBigPlan demoBigSource.world [1] (some (0, 0)) natLimit ∧
    (∃ k, k ≤ 3 ∧ Fir.run demoBigProg k 0 [] = .ok (.lit (.nat 42))) ∧
    (∃ k, k ≤ 3 ∧
      Fir.run demoBigProg k 0 [] = .ok (.lit (.nat 42)) ∧
      evalCall demoBigProg (2 ^ 55) 0 [] = .ok (.lit (.nat 42))) := by
  obtain ⟨lp, hlow, hlpFns⟩ := demoBig_lowered_exists
  have hLw : BigLoweredWorld demoBigProg demoBigCert demoBigSched lp demoBigPlan
      demoBigSource.world [1] :=
    { lowered := ⟨_, hlow⟩
      byteCheck := fun _ => demoBigSource_byteCheck _
      u64 := fun _ => demoBigSource_u64Contracts
      u32Lib := fun _ => demoBigSource_u32Contracts
      kprim := fun _ => demoBigSource_kprimContracts
      hasFn := by
        intro g hg hunb
        have hne1 : g.name ≠ "f1" := by
          have hne := (hunb 1 (List.mem_singleton_self 1)).1
          rwa [demoBig_fun1_eq] at hne
        rw [hlpFns] at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        have hgUnb : g ∈ demoBigUnboundFns := by
          rcases hg with rfl | rfl | rfl | rfl
          · simp [demoBigUnboundFns]
          · simp [demoBigUnboundFns]
          · exact absurd rfl hne1
          · simp [demoBigUnboundFns]
        exact demoBigSource_worldHasFn_of_mem hgUnb }
  have hHookCap := bigBoundHookCap_of_bigBoundHookBelow demoBig_boundHookBelow
  have hbud : BigPtrEqClockBudgetRelative demoBigProg demoBigCert demoBigSched demoBigPlan 0 0 :=
    bigPtrEqClockBudgetRelative_of_wraps_nil demoBig_activePtrEqWraps_nil
  have hbudOn : BigPtrEqClockBudgetOn demoBigProg demoBigCert demoBigSched demoBigPlan
      (some ([] : Heap GF)) (some (0, 0)) :=
    bigPtrEqClockBudgetOn_of_relative (valCap := 0) demoBig_plan_nonempty hbud
      (fun dId _ _ hptr _ => absurd hptr (by rw [demoBig_noPtrData dId]; decide)) (Nat.le_refl 0)
  have hpar0 : paramBigReps demoBigCert demoBigPlan (bigFast demoBigProg demoBigCert) 0
      { key := .const 200 [], params := [], body := .tcall 1 [], vars := 0, joins := 0 } = [] := rfl
  -- 1. Direct invocation of `typed_backward_sound_big_bound_cap`
  obtain ⟨kCap, vCap, hkCap, hcallCap, hbtvrCap⟩ :=
    typed_backward_sound_big_bound_cap fieldCompatible64_goldilocks hLw
      demoBig_plan_nonempty demoBig_bigCore hbudOn hHookCap
      (by unfold natLimit; omega : 2 < natLimit)
      demoBig_fun0 (by decide : 0 < demoBigProg.size) (Heap.Extends.refl [])
      (vs := []) (ws := []) (by rw [hpar0]; exact BigNatWholeProof.BTVRs.nil)
      (by rw [demoBig_cfn0]; exact IxCC.Fir.Shape.ValsOk.nil) demoBig_evalFnN_f0
  rw [demoBig_retBigRep_0] at hbtvrCap
  have hvCapEq : vCap = .lit (.nat 42) := by
    generalize hw : (.field (42 : GF) : SourceValue GF) = w at hbtvrCap
    cases hbtvrCap with
    | @nat _ n hlt =>
      have hnLt : n < natLimit := lt_of_lt_of_le hlt (Nat.min_le_right _ _)
      have h42lt : 42 < natLimit := by unfold natLimit; omega
      have hn : n = 42 :=
        fieldCompatible64_goldilocks.natCast_inj56 hnLt h42lt (Value.field.inj hw.symm)
      subst hn; rfl
  subst hvCapEq
  -- 2. Direct invocation of `typed_entry_backward_sound_big_bound_firChain_relative_below`
  have hChain : FirChain demoBigProg demoBigProg demoBigProg demoBigProg demoBigProg
      .leaf (2 ^ 55) (fun _ _ => false) #[] :=
    ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  obtain ⟨ns, kEnt, vEnt, v0Ent, _, hargs, hkEnt, hrunEnt, _, hbtvrEnt, _, hrelEnt, _, hmin0⟩ :=
    typed_entry_backward_sound_big_bound_firChain_relative_below hChain
      fieldCompatible64_goldilocks hLw demoBig_bigCore demoBig_exportParamsOk
      hbud (fun _ => demoBig_boundHookBelow)
      (fun h => absurd h (by rw [demoBig_plan_nonempty]; decide))
      (by unfold natLimit; omega : 3 + 1 ≤ natLimit)
      (i := 0) (f := 0) rfl (by rfl) (by decide)
      (valCap := 0) (fun dId _ _ hptr _ => absurd hptr (by rw [demoBig_noPtrData dId]; decide))
      demoBig_evalFnN_main0 (by simp)
  cases ns with
  | cons _ _ => simp at hargs
  | nil =>
    rw [demoBig_retBigRep_0] at hbtvrEnt
    have hvEntEq : vEnt = .lit (.nat 42) := by
      generalize hw : (.field (42 : GF) : SourceValue GF) = w at hbtvrEnt
      cases hbtvrEnt with
      | @nat _ n hlt =>
        have hnLt : n < natLimit := lt_of_lt_of_le hlt (Nat.min_le_right _ _)
        have h42lt : 42 < natLimit := by unfold natLimit; omega
        have hn : n = 42 :=
          fieldCompatible64_goldilocks.natCast_inj56 hnLt h42lt (Value.field.inj hw.symm)
        subst hn; rfl
    subst hvEntEq
    have hv0Eq : v0Ent = .lit (.nat 42) := DeadFieldErase.ValRel.eq_of_lit hrelEnt
    subst hv0Eq
    refine ⟨demoBig_plan_nonempty, hHookCap, ⟨kCap, ?_, ?_⟩, ⟨kEnt, ?_, hrunEnt, hmin0⟩⟩
    · simp only [RelClockBound] at hkCap; omega
    · rw [IxCC.Fir.run_eq]; exact hcallCap
    · simp only [Nat.zero_add, Nat.one_mul, Nat.mul_zero, Nat.max_self] at hkEnt; omega

/-- **Concrete Goldilocks Circuit Instantiation (`sq5_boundHookBelow_circuit_instantiation`):**
Instantiates `typed_circuit_sound_big_firChain_bound_relative_below_goldilocks` (and its automatic
`checkActivePtrEqCtorBounded` companion) directly on the concrete `demoBigProg` / `demoBigCert` /
`demoBigPlan` / `demoBigSource` witness at `maxDepth = natLimit`, discharging ALL compiler-side
hypotheses (`BigLoweredWorld`, `bigCoreProgram`, `exportParamsOk`, `checkActivePtrEqCtorBounded`,
`BigBoundHookBelow` at `maxDepth = natLimit`, and `FirChain`) with zero `sorry`. -/
theorem sq5_boundHookBelow_circuit_instantiation
    {moduleProg : Aiur.Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hsrc : prepared.environment.source = demoBigSource)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified (entryName 0))
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {args : List (SourceValue GF)} {result : Aiur.Value GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    {rowCap : Nat}
    (hrows : rows.length ≤ rowCap)
    (hRowCapLe39 : rowCap ≤ 2 ^ 39)
    (hDepthCap :
      groupedCallDepth rowCap
        compiled.circuit.inlined.program.functions.length
        compiled.circuit.inlined.maxExpandDepth + 1 ≤ natLimit)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel : groupedCircuitDepth compiled rows.length ≤ 2 ^ 55) :
    ∃ (value : SourceValue GF) (heap : Heap GF) (k : Nat) (v : Fir.Val),
      args = [] ∧
      k ≤ groupedCircuitDepth compiled rows.length ∧
      Fir.run demoBigProg k 0 [] = .ok v ∧
      BTVR demoBigProg demoBigCert demoBigPlan (bigFast demoBigProg demoBigCert) heap
        (.base (.nat natLimit)) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      Fir.run demoBigProg (2 ^ 55) 0 [] = .ok v ∧
      evalCall demoBigProg (2 ^ 55) 0 [] = .ok v := by
  obtain ⟨lp, hlow, hlpFns⟩ := demoBig_lowered_exists
  have hLwDemo : BigLoweredWorld demoBigProg demoBigCert demoBigSched lp demoBigPlan
      demoBigSource.world [1] :=
    { lowered := ⟨_, hlow⟩
      byteCheck := fun _ => demoBigSource_byteCheck _
      u64 := fun _ => demoBigSource_u64Contracts
      u32Lib := fun _ => demoBigSource_u32Contracts
      kprim := fun _ => demoBigSource_kprimContracts
      hasFn := by
        intro g hg hunb
        have hne1 : g.name ≠ "f1" := by
          have hne := (hunb 1 (List.mem_singleton_self 1)).1
          rwa [demoBig_fun1_eq] at hne
        rw [hlpFns] at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        have hgUnb : g ∈ demoBigUnboundFns := by
          rcases hg with rfl | rfl | rfl | rfl
          · simp [demoBigUnboundFns]
          · simp [demoBigUnboundFns]
          · exact absurd rfl hne1
          · simp [demoBigUnboundFns]
        exact demoBigSource_worldHasFn_of_mem hgUnb }
  have hLw : BigLoweredWorld demoBigProg demoBigCert demoBigSched lp demoBigPlan
      prepared.environment.source.world [1] := by
    simpa [hsrc] using hLwDemo
  have hHook : BigBoundHookBelow demoBigProg demoBigCert demoBigPlan
      prepared.environment.source.world [1] (some (0, 0)) natLimit := by
    simpa [hsrc] using demoBig_boundHookBelow
  have hChain : FirChain demoBigProg demoBigProg demoBigProg demoBigProg demoBigProg
      .leaf (2 ^ 55) (fun _ _ => false) #[] :=
    ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  have hbud : BigPtrEqClockBudgetRelative demoBigProg demoBigCert demoBigSched demoBigPlan 0 0 :=
    bigPtrEqClockBudgetRelative_of_wraps_nil demoBig_activePtrEqWraps_nil
  obtain ⟨value, heap, ns, k, v, v0, _, hargs, hk, hrun, _, hbtvr, hrep, _, hrel, hmin4, hmin0⟩ :=
    typed_circuit_sound_big_firChain_bound_relative_below_goldilocks hChain prepared hLw
      demoBig_bigCore demoBig_exportParamsOk compiled physical certified bits groupPlan activated
      selected hname (i := 0) (f := 0) rfl (by rfl) (by decide) valid signed rooted outside
      hrows hRowCapLe39 hDepthCap checked arguments decoded hbud (fun _ => hHook)
      (fun h => absurd h (by rw [demoBig_plan_nonempty]; decide))
      (by simpa only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.max_self, Nat.add_zero] using hfuel)
  cases ns with
  | cons _ _ =>
    exfalso
    rw [IxCC.Fir.run_eq] at hrun
    simp [evalCall, demoBig_fun0] at hrun
  | nil =>
    rw [demoBig_retBigRep_0] at hbtvr
    have hvEq : v0 = v := by
      cases hbtvr with
      | @nat _ n _ => exact DeadFieldErase.ValRel.eq_of_lit hrel
    rw [hvEq] at hmin0
    exact ⟨value, heap, k, v, by simpa using hargs,
      by simpa only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.max_self, Nat.add_zero] using hk,
      hrun, hbtvr, hrep, hmin4, hmin0⟩

end ConcreteGoldilocksNonVacuity

/-! ## Section 7: Mechanical Axiom Fences (`[propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.AiurBackend.BoundHookBelow.bigBoundHookCap_of_bigBoundHookBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigBoundHookCap_of_bigBoundHookBelow

/-- info: 'IxCC.AiurBackend.BoundHookBelow.typed_backward_sound_big_bound_nonempty_relative_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_backward_sound_big_bound_nonempty_relative_below

/-- info: 'IxCC.AiurBackend.BoundHookBelow.typed_entry_backward_sound_big_bound_relative_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_entry_backward_sound_big_bound_relative_below

/-- info: 'IxCC.AiurBackend.BoundHookBelow.typed_circuit_sound_big_firChain_bound_relative_below_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_circuit_sound_big_firChain_bound_relative_below_goldilocks

/-- info: 'IxCC.AiurBackend.BoundHookBelow.ixvmC_sound_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_below

/-- info: 'IxCC.AiurBackend.BoundHookBelow.ixvmC_sound_of_rowCap_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_of_rowCap_below

/-- info: 'IxCC.AiurBackend.BoundHookBelow.ixvmC_sound_of_minFuel55_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_of_minFuel55_below

/-- info: 'IxCC.AiurBackend.BoundHookBelow.ixvmC_sound_of_certifiedBindings23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_of_certifiedBindings23

/-- info: 'IxCC.AiurBackend.BoundHookBelow.h10_ixvmC_sound_of_driverCertified_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_sound_of_driverCertified_below

/-- info: 'IxCC.AiurBackend.BoundHookBelow.h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_below

/-- info: 'IxCC.AiurBackend.BoundHookBelow.h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_strict_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_strict_below

/-- info: 'IxCC.AiurBackend.BoundHookBelow.firClockBound_of_clockedFront_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firClockBound_of_clockedFront_firChain

/-- info: 'IxCC.AiurBackend.BoundHookBelow.firClockBound_lit_of_clockedFront_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firClockBound_lit_of_clockedFront_firChain

/-- info: 'IxCC.AiurBackend.BoundHookBelow.firClockBound_exact_of_clockedFront_firChain_deadFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firClockBound_exact_of_clockedFront_firChain_deadFree

/-- info: 'IxCC.AiurBackend.BoundHookBelow.ixvmC_sound_of_certifiedBindings23_checkReflEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_of_certifiedBindings23_checkReflEq

/-- info: 'IxCC.AiurBackend.BoundHookBelow.sq5_boundHookBelow_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sq5_boundHookBelow_nonvacuous

/-- info: 'IxCC.AiurBackend.BoundHookBelow.sq5_boundHookBelow_circuit_instantiation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sq5_boundHookBelow_circuit_instantiation

/-- info: 'IxCC.AiurBackend.BoundHookBelow.bigBoundHookCap_of_certifiedBindings23_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigBoundHookCap_of_certifiedBindings23_subset

/-- info: 'IxCC.AiurBackend.BoundHookBelow.ixvmC_sound_alias_opt_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_alias_opt_below

end IxCC.AiurBackend.BoundHookBelow
