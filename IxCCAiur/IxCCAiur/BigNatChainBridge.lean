import IxCCAiur.BigNatChainBridgeCore
import IxCCAiur.RomDepthCore
import IxCCAiur.InlineFuseDriverBridge
import IxCCAiur.FirPassCompose
import IxCCAiur.Compose
import IxCCAiur.Progress
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatChainBridge

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId Var Arg Rhs Code Alt CtorInfo Env evalCall)
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert FunShapes Checked ValOk ValsOk EnvOk)
open IxCC.AiurBackend.Lower
  (natLimit objQName bytesQName funName entryName entryParamName ctorNameOf
   qualified qualifyExpr qualifyExprF isPlainExpr isPlainExpr_qualifyExprF
   callE vE seqE qualifyName_funName)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets (FieldCompatible U64Contracts WorldHasFn)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower (TCx TState TLowerM LoweredProgram coerceE)
open IxCC.AiurBackend.TypedWorld (U32LibraryContracts)
open IxCC.AiurBackend.TypedGadgets
  (FieldCompatible64 fieldCompatible64_goldilocks ByteCheckSpec eval_check_u56)
open IxCC.AiurBackend.Backward
  (EvalFnN EvalArgsN evalFnN_plain_inv evalExprN_call_inv evalExprN_let_wildcard_inv
   evalExprN_var_inv)
open IxCC.AiurBackend.TypedBackward
  (TVR TVRs DemandLe TStateLe TypedLoweredWorld ClockBound PtrEqClockBudget
   ptrEqClockBudget_of_wraps_nil
   isNatCoreRep exportParamsOk coreProgram natCoreProgram natCoreProgram_coreProgram
   natCoreProgram_checked natCoreProgram_datasNatCoreReps natCoreProgram_funInfo
   natCoreProgram_exportParam_le tier_ne_none_of_usesRangeCheck
   isCleanNoU32 isCleanNoU32List isPlainExpr_of_isCleanNoU32 isPeepholeU32Name
   CoerceTargetOk coerceE_spec evalExprN_call1_inv
   dummyEnc typedLowerProgram_inv tEntryE_spec
   typed_backward_sound typed_backward_sound_bounded
   typed_entry_backward_sound typed_entry_backward_sound_bounded)
open IxCC.AiurBackend.KernelPrimSpec (KernelPrimContracts checkKernelPrimWorld)
open IxCC.AiurBackend.BigNatLower
open IxCC.AiurBackend.BigNatWholeProof
open IxCC.AiurBackend.FirPassCompose
  (FirChain evalCall_firChain firChain_of_run_exists firChain_of_run_bounded)
open IxCC.AiurBackend.InlineFuse (optimizeFns pruneUnreachable inlineAndFoldOnce)
open IxCC.AiurBackend.InlineFuseProof
  (U32WorldSpec isFieldOnlyTy isProgQName qualified_inj WorldHasFns overlayWorld_hasFns
   checkInlineFuseSideCond checkInlineFuseSideCond_sound)
open IxCC.AiurBackend.InlineFuseDriverBridge
  (stripProgWorld unfusedWorld stripProgAndSkipWorld unfusedWorldExcept
   checkInlineFuseDriver checkInlineFuseDriverExcept checkTypedTier
   checkLibNoProgCalls checkLibNoProgCallsExcept checkNoCallsTo
   checkPrunedFunctions checkOnlyPruned checkNoDollarCalls checkProgNonGeneric checkNoDollarMaps
   checkHelpersSelfContained exprCallsSatisfy
   evalFn_unfusedWorld_to_source evalFnN_unfusedWorld_to_source
   evalFn_unfusedWorldExcept_to_source evalFnN_unfusedWorldExcept_to_source
   byteCheckSpec_transfer u64Contracts_transfer
   u32LibraryContracts_transfer inlineFuse_driver_entry_backward
   U32WorldSpecBounded inlineFuseDepthBound
   inlineFuse_driver_entry_backward_bounded inlineFuse_driver_entry_backward_except_bounded
   worldHasFns_of_checkPrunedFunctions onlyPruned_of_checkOnlyPruned
   onlyPruned_of_checkOnlyPruned_skip
   head?_ne_dollar_of_qualified stripBogusProgDollar_prepare_of_noDollar
   stripBogusProgDollarAndSkip_prepare_of_noDollar_notSkipped)
open IxCC.AiurBackend.BoundLink
  (funParamReps funRetRep ChipSpec BoundSound BoundLoweredWorld
   isBoundFunQName isUserFunSymbol maskBoundWorld maskBoundWorld_prepare_of_false
   eval_coerceE_bound typed_backward_sound_bound
   DigestWordsLayout firDigestWords blake3HashWordsBody
   isPlainExpr_blake3HashWordsBody blake3_hash_pack_digest_eval
   blake3_pack_word_chipSpec)
open IxCC.AiurBackend.Blake3Spec (Blake3Contracts checkBlake3World Stream)

open private tBind_step_inv_b from IxCCAiur.BigNatChainBridgeCore

/-! ## Section 4: `InlineFuseDriverBridge` Bridge for `BigNat` & `BigBoundSound` -/

section BigInlineFuse

variable {F : Type} [Field F] [DecidableEq F]

/-- Discharge `BigLoweredWorld` for `unfusedWorld s.world fnsRun` directly from computable
checks on the pruned source `s`, without preparing a duplicate unfused source. Supports
arbitrary `boundFids` whenever `fnsRun` retains all unbound functions of `lpOrig`. -/
theorem bigLoweredWorld_unfusedWorld (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig : LoweredProgram} {plan : BigNatPlan} {boundFids : List FunId}
    (hlow : lowerProgramWithBigNat P cert sched true profileRows = .ok (lpOrig, plan))
    {s : Generic.Source F} {fnsRun : List Lower.Fn}
    (htier : checkTypedTier s lpOrig.tier = true)
    (hKp : plan.isEmpty = false → checkKernelPrimWorld s = true)
    (hlib : checkLibNoProgCalls s = true)
    (hnd : (fnsRun.map (·.name)).Nodup)
    (hsub : ∀ g ∈ lpOrig.program.functions, isUnboundFnName boundFids g.name → g ∈ fnsRun) :
    BigLoweredWorld P cert sched lpOrig plan (unfusedWorld s.world fnsRun) boundFids := by
  have htr : ∀ nm args h r h', isProgQName nm = false →
      EvalFn (unfusedWorld s.world fnsRun) nm args h r h' → EvalFn s.world nm args h r h' :=
    fun _ _ _ _ _ hnp ev => evalFn_unfusedWorld_to_source hlib fnsRun hnp ev
  refine ⟨⟨_, hlow⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    apply byteCheckSpec_transfer htr
    cases ht : lpOrig.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htier
      exact TypedGadgets.byteCheckSpec_false_of_check htier
    | u32 =>
      rw [ht] at htier
      simp only [checkTypedTier, Bool.and_eq_true] at htier
      exact (TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1 htier.2).u8_from_fields
    | u64 =>
      rw [ht] at htier
      simp only [checkTypedTier, Bool.and_eq_true] at htier
      exact TypedGadgets.byteCheckSpec_true_of_u64LibraryWorld
        (World.u64LibraryWorld_of_check s (World.u8TablesMatch_of_check htier.1.1) htier.2)
  · intro hu64
    apply u64Contracts_transfer htr
    rw [hu64] at htier
    simp only [checkTypedTier, Bool.and_eq_true] at htier
    exact U64Contracts.ofLibraryWorld
      (World.u64LibraryWorld_of_check s (World.u8TablesMatch_of_check htier.1.1) htier.2)
      fc.toFieldCompatible
  · intro hu64
    apply u32LibraryContracts_transfer htr
    rw [hu64] at htier
    simp only [checkTypedTier, Bool.and_eq_true] at htier
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1.1 htier.1.2
  · intro hne
    apply kernelPrimContracts_transfer htr
    exact KernelPrimContracts.ofCheck fc.toFieldCompatible (hKp hne)
  · intro g hg hUnb
    exact overlayWorld_hasFns (stripProgWorld s.world) hnd g (hsub g hg hUnb)

/-- Transfer any `BigChipSpec` for a non-`"Prog::"` library chip (e.g. `"Blake3::*"`) from
`s.world` to `unfusedWorld s.world fnsRun`. -/
theorem BigChipSpec.toUnfusedWorld {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {fnsRun : List Lower.Fn}
    {g : FunId} {chip : String} {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hlib : checkLibNoProgCalls s = true)
    (hnp : isProgQName chip = false)
    (hchip : BigChipSpec P cert plan s.world g chip firSpec) :
    BigChipSpec P cert plan (unfusedWorld s.world fnsRun) g chip firSpec where
  chip_spec := fun fd hfun vs ws h r h' hbtvrs hvsOk ev =>
    hchip.chip_spec fd hfun vs ws h r h' hbtvrs hvsOk
      (evalFn_unfusedWorld_to_source hlib fnsRun hnp ev)

/-- Discharge `BigLoweredWorld` for `unfusedWorldExcept skip s.world fnsRun` directly from
computable checks on the pruned source `s`, exempting outer wrappers in `skip` (`A1-7`). -/
theorem bigLoweredWorld_unfusedWorldExcept (fc : FieldCompatible64 F)
    {skip : List String}
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig : LoweredProgram} {plan : BigNatPlan} {boundFids : List FunId}
    (hlow : lowerProgramWithBigNat P cert sched true profileRows = .ok (lpOrig, plan))
    {s : Generic.Source F} {fnsRun : List Lower.Fn}
    (htier : checkTypedTier s lpOrig.tier = true)
    (hKp : plan.isEmpty = false → checkKernelPrimWorld s = true)
    (hlib : checkLibNoProgCallsExcept skip s = true)
    (hnd : (fnsRun.map (·.name)).Nodup)
    (hsub : ∀ g ∈ lpOrig.program.functions, isUnboundFnName boundFids g.name → g ∈ fnsRun) :
    BigLoweredWorld P cert sched lpOrig plan (unfusedWorldExcept skip s.world fnsRun) boundFids := by
  have htr : ∀ nm args h r h', isProgQName nm = false →
      EvalFn (unfusedWorldExcept skip s.world fnsRun) nm args h r h' →
      EvalFn s.world nm args h r h' :=
    fun _ _ _ _ _ hnp ev => evalFn_unfusedWorldExcept_to_source hlib fnsRun hnp ev
  refine ⟨⟨_, hlow⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    apply byteCheckSpec_transfer htr
    cases ht : lpOrig.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htier
      exact TypedGadgets.byteCheckSpec_false_of_check htier
    | u32 =>
      rw [ht] at htier
      simp only [checkTypedTier, Bool.and_eq_true] at htier
      exact (TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1 htier.2).u8_from_fields
    | u64 =>
      rw [ht] at htier
      simp only [checkTypedTier, Bool.and_eq_true] at htier
      exact TypedGadgets.byteCheckSpec_true_of_u64LibraryWorld
        (World.u64LibraryWorld_of_check s (World.u8TablesMatch_of_check htier.1.1) htier.2)
  · intro hu64
    apply u64Contracts_transfer htr
    rw [hu64] at htier
    simp only [checkTypedTier, Bool.and_eq_true] at htier
    exact U64Contracts.ofLibraryWorld
      (World.u64LibraryWorld_of_check s (World.u8TablesMatch_of_check htier.1.1) htier.2)
      fc.toFieldCompatible
  · intro hu64
    apply u32LibraryContracts_transfer htr
    rw [hu64] at htier
    simp only [checkTypedTier, Bool.and_eq_true] at htier
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1.1 htier.1.2
  · intro hne
    apply kernelPrimContracts_transfer htr
    exact KernelPrimContracts.ofCheck fc.toFieldCompatible (hKp hne)
  · intro g hg hUnb
    exact overlayWorld_hasFns (stripProgAndSkipWorld skip s.world) hnd g (hsub g hg hUnb)

/-- Transfer any `BigChipSpec` for a non-`"Prog::"` library chip from `s.world` to
`unfusedWorldExcept skip s.world fnsRun`. -/
theorem BigChipSpec.toUnfusedWorldExcept {skip : List String}
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {fnsRun : List Lower.Fn}
    {g : FunId} {chip : String} {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hlib : checkLibNoProgCallsExcept skip s = true)
    (hnp : isProgQName chip = false)
    (hchip : BigChipSpec P cert plan s.world g chip firSpec) :
    BigChipSpec P cert plan (unfusedWorldExcept skip s.world fnsRun) g chip firSpec where
  chip_spec := fun fd hfun vs ws h r h' hbtvrs hvsOk ev =>
    hchip.chip_spec fd hfun vs ws h r h' hbtvrs hvsOk
      (evalFn_unfusedWorldExcept_to_source hlib fnsRun hnp ev)

/-- Exact-depth transfer of any `BigChipSpecN` for a non-`"Prog::"` library chip from `s.world`
to `unfusedWorld s.world fnsRun`. -/
theorem BigChipSpecN.toUnfusedWorld {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {fnsRun : List Lower.Fn}
    {g : FunId} {chip : String} {firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hlib : checkLibNoProgCalls s = true)
    (hnp : isProgQName chip = false)
    (hchip : BigChipSpecN P cert plan s.world g chip firSpec) :
    BigChipSpecN P cert plan (unfusedWorld s.world fnsRun) g chip firSpec where
  chip_specN := fun fd hfun d' vs ws h r h' hbtvrs hvsOk evN =>
    hchip.chip_specN fd hfun d' vs ws h r h' hbtvrs hvsOk
      (evalFnN_unfusedWorld_to_source hlib fnsRun hnp evN)

/-- Exact-depth transfer of any `BigChipSpecN` for a non-`"Prog::"` library chip from `s.world`
to `unfusedWorldExcept skip s.world fnsRun`. -/
theorem BigChipSpecN.toUnfusedWorldExcept {skip : List String}
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {fnsRun : List Lower.Fn}
    {g : FunId} {chip : String} {firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hlib : checkLibNoProgCallsExcept skip s = true)
    (hnp : isProgQName chip = false)
    (hchip : BigChipSpecN P cert plan s.world g chip firSpec) :
    BigChipSpecN P cert plan (unfusedWorldExcept skip s.world fnsRun) g chip firSpec where
  chip_specN := fun fd hfun d' vs ws h r h' hbtvrs hvsOk evN =>
    hchip.chip_specN fd hfun d' vs ws h r h' hbtvrs hvsOk
      (evalFnN_unfusedWorldExcept_to_source hlib fnsRun hnp evN)

private theorem unpack_checkInlineFuseDriver_b {sPruned : Generic.Source F} {roots : List String}
    {lpRun : LoweredProgram} (h : checkInlineFuseDriver sPruned roots lpRun = true) :
    checkInlineFuseSideCond lpRun.program.enums lpRun.program.functions = true ∧
    checkTypedTier sPruned lpRun.tier = true ∧
    checkPrunedFunctions sPruned roots lpRun.program.functions = true ∧
    checkOnlyPruned sPruned roots lpRun.program.functions = true ∧
    checkNoDollarCalls sPruned = true ∧
    checkProgNonGeneric sPruned = true ∧
    checkNoDollarMaps sPruned = true ∧
    checkLibNoProgCalls sPruned = true ∧
    checkHelpersSelfContained lpRun.program.functions = true := by
  unfold checkInlineFuseDriver at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

omit [Field F] [DecidableEq F] in
private theorem inlineAndFoldOnce_preserves_sig (fns : List Lower.Fn) (c : Nat)
    (profileRows : Std.HashMap String Nat := {})
    {f : Lower.Fn} (hf : f ∈ fns) :
    ∃ f' ∈ (inlineAndFoldOnce fns c profileRows).1, f'.name = f.name ∧ f'.params = f.params := by
  unfold inlineAndFoldOnce
  dsimp only
  split
  · exact ⟨{ f with body := InlineFuse.simpExpr 16 [] [] [] f.body },
      List.mem_map.mpr ⟨f, hf, rfl⟩, rfl, rfl⟩
  · have hfold : ∀ (xs acc : List Lower.Fn) (c0 : Nat),
        (∀ x ∈ acc, ∃ y ∈ (xs.foldl (init := (acc, c0)) fun (a, c1) g =>
          let imapHere := (InlineFuse.buildInlineMap fns (profileRows := profileRows)).filter fun p => p.1 != g.name
          let (inlined, c') := (InlineFuse.inlineCallsM imapHere g.body).run c1
          let folded := InlineFuse.simpExpr 32 [] [] [] inlined
          (a ++ [{ g with body := folded }], c')).1, y.name = x.name ∧ y.params = x.params) ∧
        (∀ x ∈ xs, ∃ y ∈ (xs.foldl (init := (acc, c0)) fun (a, c1) g =>
          let imapHere := (InlineFuse.buildInlineMap fns (profileRows := profileRows)).filter fun p => p.1 != g.name
          let (inlined, c') := (InlineFuse.inlineCallsM imapHere g.body).run c1
          let folded := InlineFuse.simpExpr 32 [] [] [] inlined
          (a ++ [{ g with body := folded }], c')).1, y.name = x.name ∧ y.params = x.params) := by
      intro xs
      induction xs with
      | nil => intro acc c0; exact ⟨fun x hx => ⟨x, hx, rfl, rfl⟩, fun _ hx => by cases hx⟩
      | cons g gs ih =>
        intro acc c0
        simp only [List.foldl_cons]
        set step :=
          let imapHere := (InlineFuse.buildInlineMap fns (profileRows := profileRows)).filter fun p => p.1 != g.name
          let (inlined, c') := (InlineFuse.inlineCallsM imapHere g.body).run c0
          let folded := InlineFuse.simpExpr 32 [] [] [] inlined
          (acc ++ [{ g with body := folded }], c')
        obtain ⟨hAcc, hGs⟩ := ih step.1 step.2
        refine ⟨fun x hx => hAcc x (List.mem_append_left _ hx), fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxTl
        · obtain ⟨y, hy, hyn, hyp⟩ := hAcc _ (List.mem_append_right _ List.mem_cons_self)
          exact ⟨y, hy, hyn, hyp⟩
        · exact hGs x hxTl
    exact (hfold fns [] c).2 f hf

omit [Field F] [DecidableEq F] in
private theorem hoistMatchTailCallsFns_preserves_sig (fns : List Lower.Fn) (c : Nat)
    {f : Lower.Fn} (hf : f ∈ fns) :
    ∃ f' ∈ (InlineFuse.hoistMatchTailCallsFns fns c).1, f'.name = f.name ∧ f'.params = f.params := by
  unfold InlineFuse.hoistMatchTailCallsFns
  have hfold : ∀ (xs acc : List Lower.Fn) (c0 : Nat),
      (∀ x ∈ acc, ∃ y ∈ (xs.foldl (init := (acc, c0)) fun (a, c1) g =>
        let (body', c') := (InlineFuse.hoistMatchTailCallM g.body).run c1
        (a ++ [{ g with body := body' }], c')).1, y.name = x.name ∧ y.params = x.params) ∧
      (∀ x ∈ xs, ∃ y ∈ (xs.foldl (init := (acc, c0)) fun (a, c1) g =>
        let (body', c') := (InlineFuse.hoistMatchTailCallM g.body).run c1
        (a ++ [{ g with body := body' }], c')).1, y.name = x.name ∧ y.params = x.params) := by
    intro xs
    induction xs with
    | nil => intro acc c0; exact ⟨fun x hx => ⟨x, hx, rfl, rfl⟩, fun _ hx => by cases hx⟩
    | cons g gs ih =>
      intro acc c0
      simp only [List.foldl_cons]
      set step :=
        let (body', c') := (InlineFuse.hoistMatchTailCallM g.body).run c0
        (acc ++ [{ g with body := body' }], c')
      obtain ⟨hAcc, hGs⟩ := ih step.1 step.2
      refine ⟨fun x hx => hAcc x (List.mem_append_left _ hx), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxTl
      · obtain ⟨y, hy, hyn, hyp⟩ := hAcc _ (List.mem_append_right _ List.mem_cons_self)
        exact ⟨y, hy, hyn, hyp⟩
      · exact hGs x hxTl
  exact (hfold fns [] c).2 f hf

omit [Field F] [DecidableEq F] in
private theorem optimizeFns_preserves_sig (fns : List Lower.Fn)
    (profileRows : Std.HashMap String Nat := {})
    {f : Lower.Fn} (hf : f ∈ fns) :
    ∃ f' ∈ optimizeFns fns profileRows, f'.name = f.name ∧ f'.params = f.params := by
  unfold optimizeFns
  obtain ⟨f0, hf0, hn0, hp0⟩ := hoistMatchTailCallsFns_preserves_sig fns 0 hf
  obtain ⟨f1, hf1, hn1, hp1⟩ := inlineAndFoldOnce_preserves_sig _ _ profileRows hf0
  obtain ⟨f1h, hf1h, hn1h, hp1h⟩ := hoistMatchTailCallsFns_preserves_sig _ _ hf1
  obtain ⟨f2, hf2, hn2, hp2⟩ := inlineAndFoldOnce_preserves_sig _ _ profileRows hf1h
  obtain ⟨f2h, hf2h, hn2h, hp2h⟩ := hoistMatchTailCallsFns_preserves_sig _ _ hf2
  obtain ⟨f3, hf3, hn3, hp3⟩ := inlineAndFoldOnce_preserves_sig _ _ profileRows hf2h
  exact ⟨_, List.mem_map.mpr ⟨f3, hf3, rfl⟩,
    by rw [hn3, hn2h, hn2, hn1h, hn1, hn0],
    by rw [hp3, hp2h, hp2, hp1h, hp1, hp0]⟩

/-- Automatic argument-length discharge for any function `f ∈ lpRun.program.functions` evaluated
in `sPruned.world` under `checkInlineFuseDriver`. -/
private theorem evalFn_args_length_of_checkInlineFuseDriver {sPruned : Generic.Source F}
    {roots : List String} {lpRun : LoweredProgram}
    (hdrv : checkInlineFuseDriver sPruned roots lpRun = true)
    {f : Lower.Fn} (hf : f ∈ lpRun.program.functions)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn sPruned.world (qualified f.name) args h r h') :
    args.length = f.params.length := by
  obtain ⟨_, _, hpruned, honly, _, _, _, _, _⟩ := unpack_checkInlineFuseDriver_b hdrv
  obtain ⟨f', hf'Opt, hf'Name, hf'Params⟩ := optimizeFns_preserves_sig lpRun.program.functions {} hf
  have hprep : ∃ res, sPruned.world.prepare (qualified f.name) args = .ok res := by
    cases ev with
    | intro hp _ => exact ⟨_, hp⟩
    | returned hp _ => exact ⟨_, hp⟩
  obtain ⟨res, hprep⟩ := hprep
  by_cases hIn : f' ∈ pruneUnreachable roots (optimizeFns lpRun.program.functions)
  · have hwf := worldHasFns_of_checkPrunedFunctions hpruned f' hIn
    rw [hf'Name] at hwf
    obtain ⟨_, hlen, _, _⟩ := hwf args res.1 res.2.1 res.2.2 hprep
    rw [hf'Params, List.length_map] at hlen
    exact hlen
  · exfalso
    have hno := onlyPruned_of_checkOnlyPruned honly f' hf'Opt hIn args res
    rw [stripBogusProgDollar_prepare_of_noDollar sPruned.world
      (head?_ne_dollar_of_qualified f'.name), hf'Name] at hno
    exact hno hprep

omit [Field F] [DecidableEq F] in
private theorem getElem?_mapM_stateT_c {α β : Type} {f : α → TLowerM β} :
    ∀ {xs : List α} {ys : List β} {s0 sEnd : TState},
      xs.mapM (m := TLowerM) f s0 = .ok (ys, sEnd) →
      ∀ (i : Nat) (x : α), xs[i]? = some x →
        ∃ y s1 s2, ys[i]? = some y ∧ f x s1 = .ok (y, s2)
  | [], ys, s0, sEnd, h, i, x, hx => by cases hx
  | a :: as, ys, s0, sEnd, h, i, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨y0, s1, h1, h⟩ := tBind_step_inv_b h
    obtain ⟨ys1, s2, h2, h⟩ := tBind_step_inv_b h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      exact ⟨y0, s0, s1, by simp, h1⟩
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hx
      obtain ⟨y, sa, sb, hy, hfy⟩ := getElem?_mapM_stateT_c h2 i' x hx
      exact ⟨y, sa, sb, by simpa using hy, hfy⟩

omit [Field F] [DecidableEq F] in
/-- Extract the entry function `ef ∈ lpOrig.program.functions` for export `i` on BOTH empty and
non-empty `BigNatPlan`s, together with `ef.name = entryName i` and `∀ p ∈ ef.params, isFieldOnlyTy p.2 = true`. -/
theorem lowerProgramWithBigNat_mem_entryFn {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lpOrig : LoweredProgram} {plan : BigNatPlan}
    (hlow : lowerProgramWithBigNat P cert sched true profileRows = .ok (lpOrig, plan))
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f) :
    ∃ ef ∈ lpOrig.program.functions,
      ef.name = entryName i ∧ ∀ p ∈ ef.params, isFieldOnlyTy p.2 = true := by
  cases hemp : plan.isEmpty with
  | false =>
    obtain ⟨ps⟩ := bigProgramState_of_lowered ⟨_, hlow⟩ hemp
    obtain ⟨ef, hefMem, hefName, hefParams⟩ := ps.mem_entryFn hexp
    exact ⟨ef, hefMem, hefName, fun p hp => by rw [hefParams p hp]; rfl⟩
  | true =>
    have hlowT := BigNatProof.lowerProgramWithBigNat_lowered_of_planEmpty hlow hemp
    obtain ⟨_, _, _, _, _, _, entries, _, _, hen, _, _, _, _, hfuncs⟩ := typedLowerProgram_inv hlowT
    have hiLt : i < P.exports.length := (List.getElem?_eq_some_iff.mp hexp).1
    have hget : P.exports[i] = f := (List.getElem?_eq_some_iff.mp hexp).2
    have hzipGet : ((List.range P.exports.length).zip P.exports)[i]? = some (i, f) :=
      List.getElem?_eq_some_iff.mpr ⟨by simp [hiLt], by simp [hget]⟩
    obtain ⟨⟨ef, _⟩, _, _, hentGet, hentE⟩ := getElem?_mapM_stateT_c hen i (i, f) hzipGet
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hefEq⟩ := tEntryE_spec hentE
    have hmemEf : ef ∈ lpOrig.program.functions := by
      rw [hfuncs]
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨(ef, _), List.mem_of_getElem? hentGet, rfl⟩
    refine ⟨ef, hmemEf, by rw [hefEq], fun p hp => ?_⟩
    rw [hefEq] at hp
    simp only [List.mem_map] at hp
    obtain ⟨_, _, rfl⟩ := hp
    rfl

/-- **End-to-End Driver Bridge Composing `InlineFuse` + `BigNat` + `BigBoundSound` + `FirChain`:**
Lifts an execution of `Prog::main<i>` in the fused & pruned source `sPruned.world` through
`InlineFuseDriverBridge.inlineFuse_driver_entry_backward`, `bigLoweredWorld_unfusedWorld`,
`typed_entry_backward_sound_big_bound`, and `FirPassCompose.firChain_of_run_exists` all the way
back to the original unoptimized Fir program `P0`. -/
theorem inlineFuse_driver_big_entry_firChain (fc : FieldCompatible64 F)
    {P0 P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {sPruned : Generic.Source F} {roots : List String}
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld sPruned = true)
    (hdrv : checkInlineFuseDriver sPruned roots lpRun = true)
    (spec0 : U32WorldSpec (unfusedWorld sPruned.world lpRun.program.functions))
    (hBoundBig : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSound P4 cert bigPlan (unfusedWorld sPruned.world lpRun.program.functions) g chip)
    (hBoundEmpty : bigPlan.isEmpty = true →
      (∀ g chip, (g, chip) ∈ bindings →
        BoundSound P4 cert (unfusedWorld sPruned.world lpRun.program.functions) g chip) ∧
      (∀ nm args ts locs body, isUserFunSymbol nm = false →
        (unfusedWorld sPruned.world lpRun.program.functions).prepare nm args = .ok (ts, locs, body) →
        exprCallsSatisfy (fun c => isUserFunSymbol c = false) ts body))
    {i : Nat} {f : FunId} (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFn sPruned.world (qualified (entryName i)) args [] r h')
    (hclock : ∀ ns : List Nat, (∀ n ∈ ns, n < natLimit) →
      args = ns.map (fun n => .field (n : F)) →
      evalCall P4 minFuel f (ns.map fun n => .lit (.nat n)) ≠ .timeout) :
    ∃ (ns : List Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lpOrig.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep cert bigPlan (bigFast P4 cert) f) v r ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 := by
  obtain ⟨hchk, htierRun, _, _, _, _, _, hlib, _⟩ := unpack_checkInlineFuseDriver_b hdrv
  have htierOrig : checkTypedTier sPruned lpOrig.tier = true := hRunTier ▸ htierRun
  have hndRun := (checkInlineFuseSideCond_sound hchk).nodup
  have lwOrig : BigLoweredWorld P4 cert sched lpOrig bigPlan
      (unfusedWorld sPruned.world lpRun.program.functions) (bindings.map Prod.fst) :=
    bigLoweredWorld_unfusedWorld fc hlow htierOrig hKp hlib hndRun hRunSub
  obtain ⟨ef, hefOrig, hefName, hefFO⟩ := lowerProgramWithBigNat_mem_entryFn hlow hexp4
  have hUnbEf : isUnboundFnName (bindings.map Prod.fst) ef.name :=
    isUnboundFnName_of_head?_ne_f (by rw [hefName]; simp [entryName, String.toList_ofList])
  have hefRun : ef ∈ lpRun.program.functions := hRunSub ef hefOrig hUnbEf
  have evEf : EvalFn sPruned.world (qualified ef.name) args [] r h' := by
    rw [hefName]; exact ev
  have hlen := evalFn_args_length_of_checkInlineFuseDriver hdrv hefRun evEf
  have evUnfused : EvalFn (unfusedWorld sPruned.world lpRun.program.functions)
      (qualified (entryName i)) args [] r h' := by
    rw [← hefName]
    exact inlineFuse_driver_entry_backward hdrv spec0 hefRun hefFO hlen evEf
  exact typed_entry_backward_sound_big_bound_firChain hc fc lwOrig hbc hexpOk hBoundBig
    hBoundEmpty hexp4 hplan hexp0 evUnfused hclock

private theorem unpack_checkInlineFuseDriverExcept_b {skip : List String}
    {sPruned : Generic.Source F} {roots : List String} {lpRun : LoweredProgram}
    (h : checkInlineFuseDriverExcept skip sPruned roots lpRun = true) :
    skip.all (fun nm => !isProgQName nm) = true ∧
    checkInlineFuseSideCond lpRun.program.enums lpRun.program.functions = true ∧
    checkTypedTier sPruned lpRun.tier = true ∧
    checkPrunedFunctions sPruned roots lpRun.program.functions = true ∧
    checkOnlyPruned sPruned roots lpRun.program.functions = true ∧
    checkNoDollarCalls sPruned = true ∧
    checkNoCallsTo skip sPruned = true ∧
    checkProgNonGeneric sPruned = true ∧
    checkNoDollarMaps sPruned = true ∧
    checkLibNoProgCallsExcept skip sPruned = true ∧
    checkHelpersSelfContained lpRun.program.functions = true := by
  unfold checkInlineFuseDriverExcept at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem evalFn_args_length_of_checkInlineFuseDriverExcept {skip : List String}
    {sPruned : Generic.Source F} {roots : List String} {lpRun : LoweredProgram}
    (hdrv : checkInlineFuseDriverExcept skip sPruned roots lpRun = true)
    {f : Lower.Fn} (hf : f ∈ lpRun.program.functions)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn sPruned.world (qualified f.name) args h r h') :
    args.length = f.params.length := by
  obtain ⟨hskipNP, _, _, hpruned, honly, _, _, _, _, _, _⟩ :=
    unpack_checkInlineFuseDriverExcept_b hdrv
  obtain ⟨f', hf'Opt, hf'Name, hf'Params⟩ := optimizeFns_preserves_sig lpRun.program.functions {} hf
  have hprep : ∃ res, sPruned.world.prepare (qualified f.name) args = .ok res := by
    cases ev with
    | intro hp _ => exact ⟨_, hp⟩
    | returned hp _ => exact ⟨_, hp⟩
  obtain ⟨res, hprep⟩ := hprep
  by_cases hIn : f' ∈ pruneUnreachable roots (optimizeFns lpRun.program.functions)
  · have hwf := worldHasFns_of_checkPrunedFunctions hpruned f' hIn
    rw [hf'Name] at hwf
    obtain ⟨_, hlen, _, _⟩ := hwf args res.1 res.2.1 res.2.2 hprep
    rw [hf'Params, List.length_map] at hlen
    exact hlen
  · exfalso
    have hno := onlyPruned_of_checkOnlyPruned_skip hskipNP honly f' hf'Opt hIn args res
    have hns : skip.contains (qualified f'.name) = false := by
      cases hc : skip.contains (qualified f'.name) with
      | false => rfl
      | true =>
        have hm := List.contains_iff_mem.mp hc
        have h1 := List.all_eq_true.mp hskipNP (qualified f'.name) hm
        rw [InlineFuseProof.isProgQName_qualified] at h1
        cases h1
    rw [stripBogusProgDollarAndSkip_prepare_of_noDollar_notSkipped skip sPruned.world
      (head?_ne_dollar_of_qualified f'.name) hns, hf'Name] at hno
    exact hno hprep

/-- **Clock-Discharged Depth-Bounded `InlineFuse` + `BigNat` + `BigBoundSoundRelative` +
`FirChain` Driver Bridge (`H4` + `H5`):**
Lifts `EvalFnN sPruned.world d (qualified (entryName i))` through
`inlineFuse_driver_entry_backward_bounded` (`inlineFuseDepthBound u32D d`),
`bigLoweredWorld_unfusedWorld`, and `typed_entry_backward_sound_big_bound_firChain_relative`
with ZERO `hclock` hypothesis. -/
theorem inlineFuse_driver_big_entry_firChain_relative (fc : FieldCompatible64 F)
    {P0 P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {sPruned : Generic.Source F} {roots : List String}
    {u32D d bindSlope bindSlack ptrSlope ptrSlack valCap : Nat}
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld sPruned = true)
    (hdrv : checkInlineFuseDriver sPruned roots lpRun = true)
    (spec0 : U32WorldSpecBounded (unfusedWorld sPruned.world lpRun.program.functions) u32D)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorld sPruned.world lpRun.program.functions) g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {i : Nat} {f : FunId} (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (evN : EvalFnN sPruned.world d (qualified (entryName i)) args [] r h')
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32D d +
        Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel) :
    ∃ (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ (bindSlope + 1) * inlineFuseDepthBound u32D d +
        Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lpOrig.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep cert bigPlan (bigFast P4 cert) f) v r ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨hchk, htierRun, _, _, _, _, _, hlib, _⟩ := unpack_checkInlineFuseDriver_b hdrv
  have htierOrig : checkTypedTier sPruned lpOrig.tier = true := hRunTier ▸ htierRun
  have hndRun := (checkInlineFuseSideCond_sound hchk).nodup
  have lwOrig : BigLoweredWorld P4 cert sched lpOrig bigPlan
      (unfusedWorld sPruned.world lpRun.program.functions) (bindings.map Prod.fst) :=
    bigLoweredWorld_unfusedWorld fc hlow htierOrig hKp hlib hndRun hRunSub
  obtain ⟨ef, hefOrig, hefName, hefFO⟩ := lowerProgramWithBigNat_mem_entryFn hlow hexp4
  have hUnbEf : isUnboundFnName (bindings.map Prod.fst) ef.name :=
    isUnboundFnName_of_head?_ne_f (by rw [hefName]; simp [entryName, String.toList_ofList])
  have hefRun : ef ∈ lpRun.program.functions := hRunSub ef hefOrig hUnbEf
  have evEf : EvalFnN sPruned.world d (qualified ef.name) args [] r h' := by
    rw [hefName]; exact evN
  have hlen := evalFn_args_length_of_checkInlineFuseDriver hdrv hefRun evEf.toEvalFn
  have evUnfused : EvalFnN (unfusedWorld sPruned.world lpRun.program.functions)
      (inlineFuseDepthBound u32D d) (qualified (entryName i)) args [] r h' := by
    rw [← hefName]
    exact inlineFuse_driver_entry_backward_bounded hdrv spec0 hefRun hefFO hlen evEf
  exact typed_entry_backward_sound_big_bound_firChain_relative hc fc lwOrig hbc hexpOk hbud
    hBound hEmpty hexp4 hplan hexp0 hcap evUnfused hfuel

/-- **Clock-Discharged Depth-Bounded `InlineFuse` + `BigNat` + `BigBoundSoundRelative` +
`FirChain` Driver Bridge with Wrapper Exemption (`A1-7` + `H4` + `H5`):**
Same as `inlineFuse_driver_big_entry_firChain_relative`, exempting outer non-`"Prog::"` wrappers
listed in `skip` (e.g. `skip := ["IxVM::verify_claim"]`). -/
theorem inlineFuse_driver_big_entry_firChain_except_relative (fc : FieldCompatible64 F)
    {skip : List String}
    {P0 P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {sPruned : Generic.Source F} {roots : List String}
    {u32D d bindSlope bindSlack ptrSlope ptrSlack valCap : Nat}
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld sPruned = true)
    (hdrv : checkInlineFuseDriverExcept skip sPruned roots lpRun = true)
    (spec0 : U32WorldSpecBounded
      (unfusedWorldExcept skip sPruned.world lpRun.program.functions) u32D)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorldExcept skip sPruned.world lpRun.program.functions) g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {i : Nat} {f : FunId} (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (evN : EvalFnN sPruned.world d (qualified (entryName i)) args [] r h')
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32D d +
        Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel) :
    ∃ (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ (bindSlope + 1) * inlineFuseDepthBound u32D d +
        Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lpOrig.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep cert bigPlan (bigFast P4 cert) f) v r ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨_, hchk, htierRun, _, _, _, _, _, _, hlib, _⟩ :=
    unpack_checkInlineFuseDriverExcept_b hdrv
  have htierOrig : checkTypedTier sPruned lpOrig.tier = true := hRunTier ▸ htierRun
  have hndRun := (checkInlineFuseSideCond_sound hchk).nodup
  have lwOrig : BigLoweredWorld P4 cert sched lpOrig bigPlan
      (unfusedWorldExcept skip sPruned.world lpRun.program.functions) (bindings.map Prod.fst) :=
    bigLoweredWorld_unfusedWorldExcept fc hlow htierOrig hKp hlib hndRun hRunSub
  obtain ⟨ef, hefOrig, hefName, hefFO⟩ := lowerProgramWithBigNat_mem_entryFn hlow hexp4
  have hUnbEf : isUnboundFnName (bindings.map Prod.fst) ef.name :=
    isUnboundFnName_of_head?_ne_f (by rw [hefName]; simp [entryName, String.toList_ofList])
  have hefRun : ef ∈ lpRun.program.functions := hRunSub ef hefOrig hUnbEf
  have evEf : EvalFnN sPruned.world d (qualified ef.name) args [] r h' := by
    rw [hefName]; exact evN
  have hlen := evalFn_args_length_of_checkInlineFuseDriverExcept hdrv hefRun evEf.toEvalFn
  have evUnfused : EvalFnN (unfusedWorldExcept skip sPruned.world lpRun.program.functions)
      (inlineFuseDepthBound u32D d) (qualified (entryName i)) args [] r h' := by
    rw [← hefName]
    exact inlineFuse_driver_entry_backward_except_bounded hdrv spec0 hefRun hefFO hlen evEf
  exact typed_entry_backward_sound_big_bound_firChain_relative hc fc lwOrig hbc hexpOk hbud
    hBound hEmpty hexp4 hplan hexp0 hcap evUnfused hfuel

end BigInlineFuse

/-! ## Section 5: Headline End-to-End Certified Circuit Soundness Theorems -/

section BigCircuitHeadlines

variable {F : Type} [Field F] [DecidableEq F]

/-- **End-to-End Clock-Discharged BigNat + `BigBoundSoundBounded` Circuit Soundness through
`FirChain` (`Depth.Certified`):**
Connects `Aiur.Modules.Prepared.depth_grouped_activated_heap_sound_certified_bounded` directly to
`typed_entry_backward_sound_big_bound_firChain_bounded` with zero `hclock` hypothesis. -/
theorem typed_circuit_sound_big_bound_firChain_certified_bounded {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program F}
    {id : String → Except String Nat}
    (fc : FieldCompatible64 F)
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Depth.Certified cfg physical.system)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} {N B : Nat} (hrows : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P4 cert bigPlan prepared.environment.source.world g chip B)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel) :
    ∃ (value : SourceValue F) (heap : Heap F) (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨value, heap, ⟨entry', hsel', hevalBnd⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_certified_bounded compiled physical certified
      groupPlan activated selected valid signed rooted outside hrows characteristic checked
      arguments decoded
  rw [selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [hname] at hevalBnd
  obtain ⟨ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, h0, hrel, hmin4, hmin0⟩ :=
    typed_entry_backward_sound_big_bound_firChain_bounded hc fc lw hbc hexpOk hbud hBound hEmpty
      hexp4 hplan hexp0 (Backward.EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  exact ⟨value, heap, ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, hrep, h0, hrel,
    hmin4, hmin0⟩

/-- **Goldilocks Clock-Discharged BigNat Circuit Soundness through `FirChain` (`Depth.Certified`,
`ptrEq`-free core):** discharges `FieldCompatible64`, the depth-pass characteristic bound,
`BigPtrEqClockBudget`, and the `FirChain` clock obligation with zero `hclock`. -/
theorem typed_circuit_sound_big_firChain_certified_noPtrEq_goldilocks {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world)
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hwraps : activePtrEqWraps P4 cert sched bigPlan = [])
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Depth.Certified cfg physical.system)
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
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth ≤ minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      k ≤ rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨value, heap, ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, hrep, h0, hrel,
      hmin4, hmin0⟩ :=
    typed_circuit_sound_big_bound_firChain_certified_bounded (bindings := []) hc
      fieldCompatible64_goldilocks prepared lw hbc hexpOk compiled physical certified
      groupPlan activated selected hname hexp4 hplan hexp0 valid signed rooted outside hrows
      (Aiur.Optimized.Depth.goldilocks_bound bits) checked arguments decoded
      (bigPtrEqClockBudget_of_wraps_nil hwraps) (fun _ _ _ hm => nomatch hm) (fun _ => rfl)
      (by omega)
  exact ⟨value, heap, ns, k, v, v0, hns, hargs, by omega, hrun, hrepGet, hbtvr, hrep, h0, hrel,
    hmin4, hmin0⟩

/-- **End-to-End Clock-Discharged BigNat + `BigBoundSoundBounded` Circuit Soundness through
`FirChain` (`Physical.Prepared.DepthCertified`, with exempt SCCs):**
Connects `Aiur.Modules.Prepared.depth_grouped_activated_heap_sound_bounded` directly to
`typed_entry_backward_sound_big_bound_firChain_bounded` with zero `hclock` hypothesis. -/
theorem typed_circuit_sound_big_bound_firChain_bounded {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program F}
    {id : String → Except String Nat}
    (fc : FieldCompatible64 F)
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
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
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} {N B : Nat} (hrows : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ 24 → (n : F) ≠ 0)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P4 cert bigPlan prepared.environment.source.world g chip B)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (rows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel) :
    ∃ (value : SourceValue F) (heap : Heap F) (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ (rows.length * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth + B ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨value, heap, ⟨entry', hsel', hevalBnd⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded compiled physical certified bits
      groupPlan activated selected valid signed rooted outside hrows characteristic checked
      arguments decoded
  rw [selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [hname] at hevalBnd
  obtain ⟨ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, h0, hrel, hmin4, hmin0⟩ :=
    typed_entry_backward_sound_big_bound_firChain_bounded hc fc lw hbc hexpOk hbud hBound hEmpty
      hexp4 hplan hexp0 (Backward.EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  exact ⟨value, heap, ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, hrep, h0, hrel,
    hmin4, hmin0⟩

/-- **Goldilocks Clock-Discharged BigNat + `BigBoundSoundBounded` Circuit Soundness through
`FirChain` (`Physical.Prepared.DepthCertified`):** zero `hclock` hypothesis, discharging
`FieldCompatible64` and `goldilocks_characteristic`. -/
theorem typed_circuit_sound_big_bound_firChain_goldilocks {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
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
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)} {B : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P4 cert bigPlan prepared.environment.source.world g chip B)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (rows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      k ≤ (rows.length * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth + B ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
  typed_circuit_sound_big_bound_firChain_bounded hc fieldCompatible64_goldilocks prepared lw hbc
    hexpOk compiled physical certified bits groupPlan activated selected hname hexp4 hplan hexp0
    valid signed rooted outside hrows Aiur.Optimized.Depth.goldilocks_characteristic checked
    arguments decoded hbud hBound hEmpty hfuel

/-- **Full Stage 8↔9↔10↔12 End-to-End Circuit Soundness (General `FieldCompatible64 F`):**
Composes `Aiur.Modules.Prepared.depth_grouped_activated_heap_sound` + `InlineFuseDriverBridge` +
`BigNatWholeProof` + `BigBoundSound` + `FirPassCompose.FirChain` from a verified grouped depth-checked
circuit trace on the fused & pruned Aiur source all the way back to the original Fir program `P0`. -/
theorem typed_circuit_sound_big_firChain_inlineFuse {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program F}
    {id : String → Except String Nat}
    (fc : FieldCompatible64 F)
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    (spec0 : U32WorldSpec (unfusedWorld prepared.environment.source.world lpRun.program.functions))
    (hBoundBig : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSound P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip)
    (hBoundEmpty : bigPlan.isEmpty = true →
      (∀ g chip, (g, chip) ∈ bindings →
        BoundSound P4 cert
          (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip) ∧
      (∀ nm args ts locs body, isUserFunSymbol nm = false →
        (unfusedWorld prepared.environment.source.world lpRun.program.functions).prepare nm args =
          .ok (ts, locs, body) →
        exprCallsSatisfy (fun c => isUserFunSymbol c = false) ts body))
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
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} (bound : rows.length ≤ 2 ^ 39)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : F) ≠ 0)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hclock : ∀ ns : List Nat, (∀ n ∈ ns, n < natLimit) →
      args = ns.map (fun n => .field (n : F)) →
      evalCall P4 minFuel f (ns.map fun n => .lit (.nat n)) ≠ .timeout) :
    ∃ (value : SourceValue F) (heap : Heap F) (ns : List Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lpOrig.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 := by
  obtain ⟨value, heap, ⟨entry', hsel', hevalFn⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound compiled physical certified bits groupPlan activated
      selected valid signed rooted outside bound characteristic checked arguments decoded
  rw [selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [hname] at hevalFn
  obtain ⟨ns, v, v0, hns, hargs, hmin4, hrepGet, hbtvr, hmin0, hrel⟩ :=
    inlineFuse_driver_big_entry_firChain fc hc hlow hbc hexpOk hRunTier hRunSub hKp hdrv spec0
      hBoundBig hBoundEmpty hexp4 hplan hexp0 hevalFn hclock
  exact ⟨value, heap, ns, v, v0, hns, hargs, hmin4, hrepGet, hbtvr, hrep, hmin0, hrel⟩

/-- **Goldilocks Stage 8↔9↔10↔12 Keystone Headline Theorem
(`typed_circuit_sound_big_firChain_inlineFuse_goldilocks`):**
Composes `BigNatWholeProof` + `BigBoundSound` + `InlineFuseDriverBridge` + `FirPassCompose` +
`Aiur.Modules.Prepared.depth_grouped_activated_heap_sound` over `Aiur.Library.U32.Goldilocks.F`,
automatically discharging both `FieldCompatible64` and `goldilocks_characteristic`. -/
theorem typed_circuit_sound_big_firChain_inlineFuse_goldilocks {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    (spec0 : U32WorldSpec (unfusedWorld prepared.environment.source.world lpRun.program.functions))
    (hBoundBig : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSound P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip)
    (hBoundEmpty : bigPlan.isEmpty = true →
      (∀ g chip, (g, chip) ∈ bindings →
        BoundSound P4 cert
          (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip) ∧
      (∀ nm args ts locs body, isUserFunSymbol nm = false →
        (unfusedWorld prepared.environment.source.world lpRun.program.functions).prepare nm args =
          .ok (ts, locs, body) →
        exprCallsSatisfy (fun c => isUserFunSymbol c = false) ts body))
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
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hclock : ∀ ns : List Nat, (∀ n ∈ ns, n < natLimit) →
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) →
      evalCall P4 minFuel f (ns.map fun n => .lit (.nat n)) ≠ .timeout) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F) (ns : List Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lpOrig.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 :=
  typed_circuit_sound_big_firChain_inlineFuse hc fieldCompatible64_goldilocks prepared hlow hbc
    hexpOk hRunTier hRunSub hKp hdrv spec0 hBoundBig hBoundEmpty compiled physical certified bits
    groupPlan activated selected hname hexp4 hplan hexp0 valid signed rooted outside bound
    Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded hclock

/-- **Call-Depth-Relative End-to-End Circuit Soundness (`Depth.Certified`, `H5`):**
Replaces uniform `B` with `BigBoundSoundRelative` + `BigPtrEqClockBudgetRelative`, discharging
the constructor-depth cap automatically via ROM pigeonhole `romValDepthBound (decodedTraceROM compiled rom)`. -/
theorem typed_circuit_sound_big_bound_firChain_certified_relative {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program F}
    {id : String → Except String Nat}
    (fc : FieldCompatible64 F)
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Depth.Certified cfg physical.system)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} {N bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * certifiedCircuitDepth compiled rows.length +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
        minFuel) :
    ∃ (value : SourceValue F) (heap : Heap F) (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ (bindSlope + 1) * certifiedCircuitDepth compiled rows.length +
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
    prepared_depth_grouped_activated_heap_sound_certified_bounded_cells prepared compiled physical
      certified groupPlan activated selected valid signed rooted outside hrows characteristic
      checked arguments decoded
  rw [hname] at hevalBnd
  have hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (.base (.data dId)) v w →
      firValCtorDepth v ≤ romValDepthBound (decodedTraceROM compiled rom) :=
    fun _ _ _ hptr hbtvr => btvr_firValCtorDepth_le_romValDepthBound hromValid hcells hptr hbtvr
  obtain ⟨ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, h0, hrel, hmin4, hmin0⟩ :=
    typed_entry_backward_sound_big_bound_firChain_relative hc fc lw hbc hexpOk hbud hBound hEmpty
      hexp4 hplan hexp0 hcap (Backward.EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  exact ⟨value, heap, ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, hrep, h0, hrel,
    hmin4, hmin0⟩

/-- **Call-Depth-Relative End-to-End Circuit Soundness (`Physical.Prepared.DepthCertified`, `H5`):**
Replaces uniform `B` with `BigBoundSoundRelative` + `BigPtrEqClockBudgetRelative`, discharging
the constructor-depth cap automatically via ROM pigeonhole `romValDepthBound (decodedTraceROM compiled rom)`. -/
theorem typed_circuit_sound_big_bound_firChain_relative {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program F}
    {id : String → Except String Nat}
    (fc : FieldCompatible64 F)
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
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
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} {N bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ 24 → (n : F) ≠ 0)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
        minFuel) :
    ∃ (value : SourceValue F) (heap : Heap F) (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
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
      certified bits groupPlan activated selected valid signed rooted outside hrows characteristic
      checked arguments decoded
  rw [hname] at hevalBnd
  have hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (.base (.data dId)) v w →
      firValCtorDepth v ≤ romValDepthBound (decodedTraceROM compiled rom) :=
    fun _ _ _ hptr hbtvr => btvr_firValCtorDepth_le_romValDepthBound hromValid hcells hptr hbtvr
  obtain ⟨ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, h0, hrel, hmin4, hmin0⟩ :=
    typed_entry_backward_sound_big_bound_firChain_relative hc fc lw hbc hexpOk hbud hBound hEmpty
      hexp4 hplan hexp0 hcap (Backward.EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  exact ⟨value, heap, ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, hrep, h0, hrel,
    hmin4, hmin0⟩

/-- **Goldilocks Call-Depth-Relative Circuit Soundness (`Physical.Prepared.DepthCertified`, `H5`):**
discharges `FieldCompatible64`, `goldilocks_characteristic`, and ROM constructor-depth pigeonhole. -/
theorem typed_circuit_sound_big_bound_firChain_relative_goldilocks {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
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
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
        minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      k ≤ (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
  typed_circuit_sound_big_bound_firChain_relative hc fieldCompatible64_goldilocks prepared lw hbc
    hexpOk compiled physical certified bits groupPlan activated selected hname hexp4 hplan hexp0
    valid signed rooted outside hrows Aiur.Optimized.Depth.goldilocks_characteristic checked
    arguments decoded hbud hBound hEmpty hfuel

/-- **Clock-Discharged Depth-Bounded `InlineFuse` End-to-End Circuit Soundness (`H4` + `H5`):**
Eliminates the unsatisfiable universal `hclock` hypothesis from
`typed_circuit_sound_big_firChain_inlineFuse` by composing
`prepared_depth_grouped_activated_heap_sound_bounded_cells`,
`inlineFuse_driver_big_entry_firChain_relative`, and ROM pigeonhole `romValDepthBound`. -/
theorem typed_circuit_sound_big_firChain_inlineFuse_relative {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program F}
    {id : String → Except String Nat}
    (fc : FieldCompatible64 F)
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorld prepared.environment.source.world lpRun.program.functions) u32D)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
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
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ 24 → (n : F) ≠ 0)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
        minFuel) :
    ∃ (value : SourceValue F) (heap : Heap F) (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lpOrig.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨value, heap, hevalBnd, hrep, hcells, hromValid⟩ :=
    prepared_depth_grouped_activated_heap_sound_bounded_cells prepared compiled physical
      certified bits groupPlan activated selected valid signed rooted outside bound characteristic
      checked arguments decoded
  rw [hname] at hevalBnd
  have hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (.base (.data dId)) v w →
      firValCtorDepth v ≤ romValDepthBound (decodedTraceROM compiled rom) :=
    fun _ _ _ hptr hbtvr => btvr_firValCtorDepth_le_romValDepthBound hromValid hcells hptr hbtvr
  obtain ⟨ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, h0, hrel, hmin4, hmin0⟩ :=
    inlineFuse_driver_big_entry_firChain_relative fc hc hlow hbc hexpOk hRunTier hRunSub hKp
      hdrv spec0 hbud hBound hEmpty hexp4 hplan hexp0 hcap
      (Backward.EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  exact ⟨value, heap, ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, hrep, h0, hrel,
    hmin4, hmin0⟩

/-- **Goldilocks Clock-Discharged `InlineFuse` Keystone Headline (`H4` + `H5`):**
Zero universal `hclock`, call-depth-relative `BigBoundSoundRelative` + `BigPtrEqClockBudgetRelative`,
and automatic ROM pigeonhole constructor-depth bound. -/
theorem typed_circuit_sound_big_firChain_inlineFuse_relative_goldilocks {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorld prepared.environment.source.world lpRun.program.functions) u32D)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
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
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
        minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      k ≤ (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lpOrig.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
  typed_circuit_sound_big_firChain_inlineFuse_relative hc fieldCompatible64_goldilocks prepared
    hlow hbc hexpOk hRunTier hRunSub hKp hdrv spec0 hbud hBound hEmpty compiled physical certified
    bits groupPlan activated selected hname hexp4 hplan hexp0 valid signed rooted outside bound
    Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded hfuel

/-- **Clock-Discharged Depth-Bounded `InlineFuse` Circuit Soundness with Wrapper Exemption
(`A1-7` + `H4` + `H5`):**
Same as `typed_circuit_sound_big_firChain_inlineFuse_relative`, exempting outer non-`"Prog::"`
wrappers listed in `skip` (e.g. `skip := ["IxVM::verify_claim"]`). -/
theorem typed_circuit_sound_big_firChain_inlineFuse_except_relative {skip : List String}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program F}
    {id : String → Except String Nat}
    (fc : FieldCompatible64 F)
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    (hdrv : checkInlineFuseDriverExcept skip prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) u32D)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions)
        g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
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
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ 24 → (n : F) ≠ 0)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
        minFuel) :
    ∃ (value : SourceValue F) (heap : Heap F) (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lpOrig.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨value, heap, hevalBnd, hrep, hcells, hromValid⟩ :=
    prepared_depth_grouped_activated_heap_sound_bounded_cells prepared compiled physical
      certified bits groupPlan activated selected valid signed rooted outside bound characteristic
      checked arguments decoded
  rw [hname] at hevalBnd
  have hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (.base (.data dId)) v w →
      firValCtorDepth v ≤ romValDepthBound (decodedTraceROM compiled rom) :=
    fun _ _ _ hptr hbtvr => btvr_firValCtorDepth_le_romValDepthBound hromValid hcells hptr hbtvr
  obtain ⟨ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, h0, hrel, hmin4, hmin0⟩ :=
    inlineFuse_driver_big_entry_firChain_except_relative fc hc hlow hbc hexpOk hRunTier hRunSub hKp
      hdrv spec0 hbud hBound hEmpty hexp4 hplan hexp0 hcap
      (Backward.EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  exact ⟨value, heap, ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, hrep, h0, hrel,
    hmin4, hmin0⟩

/-- **Goldilocks Clock-Discharged `InlineFuse` Keystone Headline with Wrapper Exemption
(`A1-7` + `H4` + `H5`).** -/
theorem typed_circuit_sound_big_firChain_inlineFuse_except_relative_goldilocks {skip : List String}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    (hdrv : checkInlineFuseDriverExcept skip prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) u32D)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions)
        g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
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
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
        minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      k ≤ (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lpOrig.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
  typed_circuit_sound_big_firChain_inlineFuse_except_relative hc fieldCompatible64_goldilocks
    prepared hlow hbc hexpOk hRunTier hRunSub hKp hdrv spec0 hbud hBound hEmpty compiled physical
    certified bits groupPlan activated selected hname hexp4 hplan hexp0 valid signed rooted outside
    bound Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded hfuel

end BigCircuitHeadlines

/-! ## Section 5b: Automatic `checkReflEqProgramCtorBounded` Discharge (`S3-5`) -/

section CheckReflEqDischarge

variable {F : Type} [Field F] [DecidableEq F]

/-- **Clock-Discharged Relative Entrypoint Soundness via `checkReflEqProgramCtorBounded` (`S3-5`):**
automatically discharges `BigPtrEqClockBudgetRelative` via
`BigNatWholeProof.bigPtrEqClockBudgetRelative_of_checkReflEq` — zero open `hbud` hypothesis
even when `activePtrEqWraps P4 cert sched bigPlan ≠ []`. -/
theorem typed_entry_backward_sound_big_bound_firChain_relative_of_checkReflEq
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan world (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    {d bindSlope bindSlack valCap : Nat}
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan world g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {i : Nat} {f : FunId} (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (evN : EvalFnN world d (qualified (entryName i)) args [] r h')
    (hfuel :
      (bindSlope + 1) * d +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) * valCap +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel) :
    ∃ (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ (bindSlope + 1) * d +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) * valCap +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep cert bigPlan (bigFast P4 cert) f) v r ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
  typed_entry_backward_sound_big_bound_firChain_relative hc fc lw hbc hexpOk
    (bigPtrEqClockBudgetRelative_of_checkReflEq (bigCoreProgram_checked hbc) hrefl)
    hBound hEmpty hexp4 hplan hexp0 hcap evN hfuel

/-- **Goldilocks Relative Circuit Soundness via `checkReflEqProgramCtorBounded` (`S3-5`):**
automatically discharges `BigPtrEqClockBudgetRelative` via
`bigPtrEqClockBudgetRelative_of_checkReflEq` — zero open `hbud` hypothesis even when
`activePtrEqWraps P4 cert sched bigPlan ≠ []`. -/
theorem typed_circuit_sound_big_bound_firChain_relative_goldilocks_of_checkReflEq
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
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
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      k ≤ (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
  typed_circuit_sound_big_bound_firChain_relative_goldilocks hc prepared lw hbc hexpOk compiled
    physical certified bits groupPlan activated selected hname hexp4 hplan hexp0 valid signed
    rooted outside hrows checked arguments decoded
    (bigPtrEqClockBudgetRelative_of_checkReflEq (bigCoreProgram_checked hbc) hrefl)
    hBound hEmpty hfuel

/-- **Goldilocks `InlineFuse` Relative Circuit Soundness via `checkReflEqProgramCtorBounded` (`S3-5`):**
automatically discharges `BigPtrEqClockBudgetRelative` — zero open `hbud` hypothesis even when
`activePtrEqWraps P4 cert sched bigPlan ≠ []`. -/
theorem typed_circuit_sound_big_firChain_inlineFuse_relative_goldilocks_of_checkReflEq
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorld prepared.environment.source.world lpRun.program.functions) u32D)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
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
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      k ≤ (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lpOrig.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
  typed_circuit_sound_big_firChain_inlineFuse_relative_goldilocks hc prepared hlow hbc hexpOk
    hRunTier hRunSub hKp hdrv spec0
    (bigPtrEqClockBudgetRelative_of_checkReflEq (bigCoreProgram_checked hbc) hrefl)
    hBound hEmpty compiled physical certified bits groupPlan activated selected hname hexp4
    hplan hexp0 valid signed rooted outside bound checked arguments decoded hfuel

/-- **Goldilocks `InlineFuse` Wrapper-Exempt Relative Circuit Soundness via
`checkReflEqProgramCtorBounded` (`S3-5`):**
automatically discharges `BigPtrEqClockBudgetRelative` — zero open `hbud` hypothesis even when
`activePtrEqWraps P4 cert sched bigPlan ≠ []`. -/
theorem typed_circuit_sound_big_firChain_inlineFuse_except_relative_goldilocks_of_checkReflEq
    {skip : List String} {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    (hdrv : checkInlineFuseDriverExcept skip prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) u32D)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions)
        g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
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
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      k ≤ (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lpOrig.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
  typed_circuit_sound_big_firChain_inlineFuse_except_relative_goldilocks hc prepared hlow hbc hexpOk
    hRunTier hRunSub hKp hdrv spec0
    (bigPtrEqClockBudgetRelative_of_checkReflEq (bigCoreProgram_checked hbc) hrefl)
    hBound hEmpty compiled physical certified bits groupPlan activated selected hname hexp4
    hplan hexp0 valid signed rooted outside bound checked arguments decoded hfuel

end CheckReflEqDischarge

/-! ## Section 5c: General End-to-End Source Soundness (`Recheck.front_fir` + `FirChain` + `BigNat`, `S3-8`) -/

section BigCircuitSourceSound

/-- Any list of `Nat` arguments is automatically aligned as `Recheck.StructuredArgs` across
`Src`, `Lam`, `Anf`, and `Fir`. -/
theorem structuredArgs_nats (front : IxCC.Recheck.FrontFir) :
    ∀ ns : List Nat,
      IxCC.Recheck.StructuredArgs front (ns.map IxCC.Src.Value.lit)
        (ns.map fun n => .lit (.nat n))
  | [] => IxCC.Recheck.StructuredArgs.nil front
  | n :: ns =>
    IxCC.Recheck.StructuredArgs.cons (IxCC.Recheck.StructuredVal.nat front n)
      (structuredArgs_nats front ns)

/-- **General End-to-End BigNat Circuit-to-Source Backward Soundness (with stuck-source disjunct, `S3-8`):**
composes `Recheck.front_fir` (`Compose.source_of_fir_run`) + `FirChain` + `BigNat` backward
simulation + automatic `bigPtrEqClockBudgetRelative_of_checkReflEq` discharge over Goldilocks
for ANY Ix source function `f`. -/
theorem big_circuit_source_backward_firChain_goldilocks
    {rcfg : IxCC.Recheck.Config} {srcP : IxCC.Src.Program} {rc : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir}
    (hf : IxCC.Recheck.runFir rcfg srcP rc = .ok front)
    {P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none)
    (hexp0 : front.fir.exports[i]? = some f)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall front.fir k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      (front.Covered rc (i, ns) →
        (∃ k' vSrc,
            IxCC.Sem.Lang.run (⟨front.src, front.checked⟩ : IxCC.Lam.Erase.Proof.CheckedProgram)
              (i, ns) k' = .ok vSrc ∧
            IxCC.Sem.Lang.ObsEq (S := IxCC.Lam.Erase.Proof.CheckedProgram) (T := Fir.Program)
              vSrc v0) ∨
          ∃ k',
            IxCC.Sem.Lang.run (⟨front.src, front.checked⟩ : IxCC.Lam.Erase.Proof.CheckedProgram)
              (i, ns) k' = .stuck) := by
  obtain ⟨value, heap, ns, k, v, v0, hns, hargs, _, hrun4, hrepGet, hbtvr, hrep, h0, hrel, _, _⟩ :=
    typed_circuit_sound_big_bound_firChain_relative_goldilocks_of_checkReflEq hc prepared lw hbc
      hexpOk hrefl compiled physical certified bits groupPlan activated selected hname hexp4 hplan
      (List.mem_of_getElem? hexp0) valid signed rooted outside hrows checked arguments decoded
      hBound hEmpty hfuel
  have hrun0 : Fir.run front.fir k f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
    rw [IxCC.Fir.run_eq]; exact h0
  exact ⟨value, heap, ns, k, v, v0, hns, hargs, hrun4, hrepGet, hbtvr, hrep, h0, hrel,
    fun hcov => IxCC.AiurBackend.Compose.source_of_fir_run hf hexp0 hrun0 hcov⟩

/-- **General End-to-End BigNat Circuit-to-Source Soundness Headline (`S3-8` #1):**
composes `Recheck.front_fir` (`Compose.source_of_fir_run_of_neverStuck`) + `FirChain` +
`BigNatChainBridge` + automatic `bigPtrEqClockBudgetRelative_of_checkReflEq` discharge over
Goldilocks for ANY Ix function `f` (not hardcoded to `IxVM.verify`), with zero open `hbud`
hypothesis even when `activePtrEqWraps ≠ []` and zero `.stuck` disjunct under `NeverStuck`. -/
theorem big_circuit_source_sound_firChain_goldilocks
    {rcfg : IxCC.Recheck.Config} {srcP : IxCC.Src.Program} {rc : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir}
    (hf : IxCC.Recheck.runFir rcfg srcP rc = .ok front)
    {P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none)
    (hexp0 : front.fir.exports[i]? = some f)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel)
    (hp : ∀ ns : List Nat,
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) →
      IxCC.AiurBackend.Compose.NeverStuck ⟨front.src, front.checked⟩ (i, ns)) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall front.fir k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      (front.Covered rc (i, ns) →
        ∃ k' vSrc,
          IxCC.Sem.Lang.run (⟨front.src, front.checked⟩ : IxCC.Lam.Erase.Proof.CheckedProgram)
            (i, ns) k' = .ok vSrc ∧
          IxCC.Sem.Lang.ObsEq (S := IxCC.Lam.Erase.Proof.CheckedProgram) (T := Fir.Program)
            vSrc v0) := by
  obtain ⟨value, heap, ns, k, v, v0, hns, hargs, hrun4, hrepGet, hbtvr, hrep, h0, hrel, hsrc⟩ :=
    big_circuit_source_backward_firChain_goldilocks hf hc prepared lw hbc hexpOk hrefl compiled
      physical certified bits groupPlan activated selected hname hexp4 hplan hexp0 valid signed
      rooted outside hrows checked arguments decoded hBound hEmpty hfuel
  refine ⟨value, heap, ns, k, v, v0, hns, hargs, hrun4, hrepGet, hbtvr, hrep, h0, hrel,
    fun hcov => ?_⟩
  rcases hsrc hcov with hok | ⟨k', hst⟩
  · exact hok
  · exact absurd hst (hp ns hargs k')

/-- **General End-to-End `InlineFuse` BigNat Circuit-to-Source Soundness (`S3-8` #1):**
composes `Recheck.front_fir` + `FirChain` + `InlineFuse` + `BigNat` + automatic
`bigPtrEqClockBudgetRelative_of_checkReflEq` discharge over Goldilocks for ANY Ix function `f`. -/
theorem big_circuit_source_sound_firChain_inlineFuse_goldilocks
    {rcfg : IxCC.Recheck.Config} {srcP : IxCC.Src.Program} {rc : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir}
    (hf : IxCC.Recheck.runFir rcfg srcP rc = .ok front)
    {P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorld prepared.environment.source.world lpRun.program.functions) u32D)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none)
    (hexp0 : front.fir.exports[i]? = some f)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel)
    (hp : ∀ ns : List Nat,
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) →
      IxCC.AiurBackend.Compose.NeverStuck ⟨front.src, front.checked⟩ (i, ns)) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lpOrig.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall front.fir k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      (front.Covered rc (i, ns) →
        ∃ k' vSrc,
          IxCC.Sem.Lang.run (⟨front.src, front.checked⟩ : IxCC.Lam.Erase.Proof.CheckedProgram)
            (i, ns) k' = .ok vSrc ∧
          IxCC.Sem.Lang.ObsEq (S := IxCC.Lam.Erase.Proof.CheckedProgram) (T := Fir.Program)
            vSrc v0) := by
  obtain ⟨value, heap, ns, k, v, v0, hns, hargs, _, hrun4, hrepGet, hbtvr, hrep, h0, hrel, _, _⟩ :=
    typed_circuit_sound_big_firChain_inlineFuse_relative_goldilocks_of_checkReflEq hc prepared hlow
      hbc hexpOk hrefl hRunTier hRunSub hKp hdrv spec0 hBound hEmpty compiled physical certified
      bits groupPlan activated selected hname hexp4 hplan (List.mem_of_getElem? hexp0) valid signed
      rooted outside bound checked arguments decoded hfuel
  have hrun0 : Fir.run front.fir k f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
    rw [IxCC.Fir.run_eq]; exact h0
  exact ⟨value, heap, ns, k, v, v0, hns, hargs, hrun4, hrepGet, hbtvr, hrep, h0, hrel,
    fun hcov => IxCC.AiurBackend.Compose.source_of_fir_run_of_neverStuck hf hexp0 hrun0 hcov
      (hp ns hargs)⟩

/-- **Structured General End-to-End BigNat Circuit-to-Source Backward Soundness (`S3-8` #1):**
composes `Recheck.front_fir_structured_backward` + `FirChain` + `BigNatChainBridge` +
automatic `bigPtrEqClockBudgetRelative_of_checkReflEq` discharge over Goldilocks for ANY Ix
function `f`. -/
theorem big_circuit_source_structured_backward_firChain_goldilocks
    {rcfg : IxCC.Recheck.Config} {srcP : IxCC.Src.Program} {rc : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir}
    (hf : IxCC.Recheck.runFir rcfg srcP rc = .ok front)
    {P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {addr : Ixon.Address} {srcRoot : IxCC.Src.CId} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hsrc : front.src.roots[i]? = some (addr, srcRoot))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none)
    (hexp0 : front.fir.exports[i]? = some f)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall front.fir k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      (front.CoveredFO rcfg rc i ns.length →
        (∃ k' vSrc,
            IxCC.Src.run front.src k' srcRoot (ns.map IxCC.Src.Value.lit) = .ok vSrc ∧
            front.srcObs vSrc = IxCC.Fir.obsV v0) ∨
          ∃ k', IxCC.Src.run front.src k' srcRoot (ns.map IxCC.Src.Value.lit) = .stuck) := by
  obtain ⟨value, heap, ns, k, v, v0, hns, hargs, _, hrun4, hrepGet, hbtvr, hrep, h0, hrel, _, _⟩ :=
    typed_circuit_sound_big_bound_firChain_relative_goldilocks_of_checkReflEq hc prepared lw hbc
      hexpOk hrefl compiled physical certified bits groupPlan activated selected hname hexp4 hplan
      (List.mem_of_getElem? hexp0) valid signed rooted outside hrows checked arguments decoded
      hBound hEmpty hfuel
  have hrun0 : Fir.run front.fir k f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
    rw [IxCC.Fir.run_eq]; exact h0
  refine ⟨value, heap, ns, k, v, v0, hns, hargs, hrun4, hrepGet, hbtvr, hrep, h0, hrel,
    fun hcov => ?_⟩
  exact IxCC.Recheck.front_fir_structured_backward hf hsrc hexp0 (structuredArgs_nats front ns)
    (by simpa using hcov) hrun0

/-- **Structured General End-to-End BigNat Circuit-to-Source Soundness (`S3-8` #1):**
eliminates the `.stuck` disjunct of `big_circuit_source_structured_backward_firChain_goldilocks`
via `Recheck.front_fir_structured_backward_safe` (dischargeable from `Progress.checkShapeStructured`). -/
theorem big_circuit_source_structured_sound_firChain_goldilocks
    {rcfg : IxCC.Recheck.Config} {srcP : IxCC.Src.Program} {rc : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir}
    (hf : IxCC.Recheck.runFir rcfg srcP rc = .ok front)
    {P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {addr : Ixon.Address} {srcRoot : IxCC.Src.CId} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hsrc : front.src.roots[i]? = some (addr, srcRoot))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none)
    (hexp0 : front.fir.exports[i]? = some f)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel)
    (hnsSrc : ∀ ns : List Nat,
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) →
      ∀ k', IxCC.Src.run front.src k' srcRoot (ns.map IxCC.Src.Value.lit) ≠ .stuck) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall front.fir k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      (front.CoveredFO rcfg rc i ns.length →
        ∃ k' vSrc,
          IxCC.Src.run front.src k' srcRoot (ns.map IxCC.Src.Value.lit) = .ok vSrc ∧
          front.srcObs vSrc = IxCC.Fir.obsV v0) := by
  obtain ⟨value, heap, ns, k, v, v0, hns, hargs, hrun4, hrepGet, hbtvr, hrep, h0, hrel, hback⟩ :=
    big_circuit_source_structured_backward_firChain_goldilocks hf hc prepared lw hbc hexpOk hrefl
      compiled physical certified bits groupPlan activated selected hname hsrc hexp4 hplan hexp0
      valid signed rooted outside hrows checked arguments decoded hBound hEmpty hfuel
  refine ⟨value, heap, ns, k, v, v0, hns, hargs, hrun4, hrepGet, hbtvr, hrep, h0, hrel,
    fun hcov => ?_⟩
  rcases hback hcov with hok | ⟨k', hst⟩
  · exact hok
  · exact absurd hst (hnsSrc ns hargs k')

/-- **Arbitrary-Structured-Argument BigNat Function-to-Source Soundness (`S3-8` + `S3-5`):**
for any non-empty BigNat plan and ANY structured first-order inputs `(srcArgs, firArgs)` related
by `Recheck.StructuredArgs front srcArgs firArgs`, composes `typed_backward_sound_big_bound_nonempty_relative`
+ `bigPtrEqClockBudgetRelative_of_checkReflEq` + `evalCall_firChain` + `Recheck.front_fir_structured_backward_safe`. -/
theorem big_fun_source_structured_sound_firChain_of_checkReflEq
    {F : Type} [Field F] [DecidableEq F]
    {rcfg : IxCC.Recheck.Config} {srcP : IxCC.Src.Program} {rc : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir}
    (hf : IxCC.Recheck.runFir rcfg srcP rc = .ok front)
    {P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan world (bindings.map Prod.fst))
    (hne : bigPlan.isEmpty = false)
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    {d bindSlope bindSlack valCap : Nat} {H : Heap F}
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) H (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (hBound : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan world g chip bindSlope bindSlack)
    {idx : Nat} {addr : Ixon.Address} {srcRoot : IxCC.Src.CId} {f : FunId} {fd : Fun}
    (hsrc : front.src.roots[idx]? = some (addr, srcRoot))
    (hexp0 : front.fir.exports[idx]? = some f)
    (hfun : P4.fun? f = some fd) (hsz : f < P4.size)
    (hplan : fuelPlan.get? f = none)
    {srcArgs : List IxCC.Src.Value} {firArgs : List Fir.Val}
    {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : IxCC.Recheck.StructuredArgs front srcArgs firArgs)
    (hcov : front.CoveredFO rcfg rc idx firArgs.length)
    (hBelow : Heap.Extends h' H)
    (hbtvrs : BTVRs P4 cert bigPlan (bigFast P4 cert) h
      (paramBigReps cert bigPlan (bigFast P4 cert) f fd) firArgs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params firArgs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h')
    (hfuel :
      (bindSlope + 1) * (d + 1) +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) * valCap +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel)
    (hnsSrc : ∀ k', IxCC.Src.run front.src k' srcRoot srcArgs ≠ .stuck) :
    ∃ k v v0 k' vSrc,
      Fir.run P4 k f firArgs = .ok v ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep cert bigPlan (bigFast P4 cert) f) v r ∧
      evalCall front.fir k f firArgs = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      IxCC.Src.run front.src k' srcRoot srcArgs = .ok vSrc ∧
      front.srcObs vSrc = IxCC.Fir.obsV v0 := by
  have hbud := bigPtrEqClockBudgetRelative_of_checkReflEq (bigCoreProgram_checked hbc) hrefl
  obtain ⟨k, v, hk, hrun4, hbtvr⟩ :=
    typed_backward_sound_big_bound_nonempty_relative fc lw hne hbc hbud hcap hBound
      hfun hsz hBelow hbtvrs hvsOk evN
  have hkMin : k ≤ minFuel := hk.trans hfuel
  have heval4 : evalCall P4 k f firArgs = .ok v := by rwa [IxCC.Fir.run_eq] at hrun4
  obtain ⟨v0, h0, hrel⟩ := evalCall_firChain hc hkMin hplan (List.mem_of_getElem? hexp0) heval4
  have hrun0 : Fir.run front.fir k f firArgs = .ok v0 := by rw [IxCC.Fir.run_eq]; exact h0
  obtain ⟨k', vSrc, hSrcOk, hObs⟩ :=
    IxCC.Recheck.front_fir_structured_backward_safe hf hsrc hexp0 hargs hcov hrun0 hnsSrc
  exact ⟨k, v, v0, k', vSrc, hrun4, hbtvr, h0, hrel, hSrcOk, hObs⟩

/-- **Shape-Certified Escape-Free Structured BigNat Circuit-to-Source Soundness (`S3-8` #1):**
eliminates `.stuck` directly from `Progress.checkShapeStructured` + `SrcShape.argsOk` via
`Progress.front_fir_structured_backward_of_shape`. -/
theorem big_circuit_source_structured_sound_firChain_of_shape_goldilocks
    {rcfg : IxCC.Recheck.Config} {srcP : IxCC.Src.Program} {rc : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir}
    (hf : IxCC.Recheck.runFir rcfg srcP rc = .ok front)
    {P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {addr : Ixon.Address} {srcRoot : IxCC.Src.CId} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hsrc : front.src.roots[i]? = some (addr, srcRoot))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none)
    (hexp0 : front.fir.exports[i]? = some f)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel)
    {shapes : IxCC.SrcShape.Cert} {argTys : List Shape}
    (hshape : IxCC.AiurBackend.Progress.checkShapeStructured front.src shapes i argTys = true)
    (hargOk : ∀ ns : List Nat,
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) →
      IxCC.SrcShape.argsOk front.src shapes (ns.map IxCC.Src.Value.lit) argTys) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall front.fir k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      (front.CoveredFO rcfg rc i ns.length →
        ∃ k' vSrc,
          IxCC.Src.run front.src k' srcRoot (ns.map IxCC.Src.Value.lit) = .ok vSrc ∧
          front.srcObs vSrc = IxCC.Fir.obsV v0) :=
  big_circuit_source_structured_sound_firChain_goldilocks hf hc prepared lw hbc hexpOk hrefl
    compiled physical certified bits groupPlan activated selected hname hsrc hexp4 hplan hexp0
    valid signed rooted outside hrows checked arguments decoded hBound hEmpty hfuel
    (fun ns hargs k' =>
      (IxCC.AiurBackend.Progress.neverStuck_of_checkShapeStructured hsrc hshape (hargOk ns hargs) k').1)

end BigCircuitSourceSound

/-! ## Section 6: Standard Axiom Fences -/

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_backward_sound_big_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_backward_sound_big_bounded

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_backward_sound_big_bounded_noPtrEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_backward_sound_big_bounded_noPtrEq

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_backward_sound_big_bound_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_backward_sound_big_bound_bounded

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_backward_sound_big_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_backward_sound_big_bound

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_entry_backward_sound_big_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_entry_backward_sound_big_bounded

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_entry_backward_sound_big_bound_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_entry_backward_sound_big_bound_bounded

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.blake3_pack_word_bigBoundSoundBounded_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_pack_word_bigBoundSoundBounded_of_check

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.blake3_pack_word_bigBoundSoundRelative_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_pack_word_bigBoundSoundRelative_of_check

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.bigBoundHook_of_bigBoundSoundRelative_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigBoundHook_of_bigBoundSoundRelative_list

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.blake3_hash_words_bigChipSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_hash_words_bigChipSpec

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.btvr_firValCtorDepth_le_romValDepthBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms btvr_firValCtorDepth_le_romValDepthBound

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_entry_backward_sound_big_bound_firChain_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_entry_backward_sound_big_bound_firChain_relative

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.inlineFuse_driver_big_entry_firChain_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_big_entry_firChain_relative

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.inlineFuse_driver_big_entry_firChain_except_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_big_entry_firChain_except_relative

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_circuit_sound_big_firChain_certified_noPtrEq_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_circuit_sound_big_firChain_certified_noPtrEq_goldilocks

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_circuit_sound_big_bound_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_circuit_sound_big_bound_firChain_goldilocks

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_circuit_sound_big_bound_firChain_relative_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_circuit_sound_big_bound_firChain_relative_goldilocks

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_circuit_sound_big_firChain_inlineFuse_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_circuit_sound_big_firChain_inlineFuse_goldilocks

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_circuit_sound_big_firChain_inlineFuse_relative_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_circuit_sound_big_firChain_inlineFuse_relative_goldilocks

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_circuit_sound_big_firChain_inlineFuse_except_relative_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_circuit_sound_big_firChain_inlineFuse_except_relative_goldilocks

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_entry_backward_sound_big_bound_firChain_relative_of_checkReflEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_entry_backward_sound_big_bound_firChain_relative_of_checkReflEq

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_circuit_sound_big_bound_firChain_relative_goldilocks_of_checkReflEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_circuit_sound_big_bound_firChain_relative_goldilocks_of_checkReflEq

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_circuit_sound_big_firChain_inlineFuse_relative_goldilocks_of_checkReflEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_circuit_sound_big_firChain_inlineFuse_relative_goldilocks_of_checkReflEq

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.typed_circuit_sound_big_firChain_inlineFuse_except_relative_goldilocks_of_checkReflEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_circuit_sound_big_firChain_inlineFuse_except_relative_goldilocks_of_checkReflEq

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.big_circuit_source_backward_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_circuit_source_backward_firChain_goldilocks

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.big_circuit_source_sound_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_circuit_source_sound_firChain_goldilocks

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.big_circuit_source_sound_firChain_inlineFuse_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_circuit_source_sound_firChain_inlineFuse_goldilocks

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.big_circuit_source_structured_backward_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_circuit_source_structured_backward_firChain_goldilocks

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.big_circuit_source_structured_sound_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_circuit_source_structured_sound_firChain_goldilocks

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.big_circuit_source_structured_sound_firChain_of_shape_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_circuit_source_structured_sound_firChain_of_shape_goldilocks

/-- info: 'IxCC.AiurBackend.BigNatChainBridge.big_fun_source_structured_sound_firChain_of_checkReflEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_fun_source_structured_sound_firChain_of_checkReflEq

end IxCC.AiurBackend.BigNatChainBridge
