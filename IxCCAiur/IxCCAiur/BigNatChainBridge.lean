import Aiur.Memory.Cells
import IxCCAiur.BigNatWholeProof
import IxCCAiur.FirPassCompose
import IxCCAiur.InlineFuseDriverBridge
import IxCCAiur.BoundSound

/-! # Stage 8↔9↔10↔12 Keystone Bridge (`BigNatChainBridge`)

Connects `IxCCAiur.BigNatWholeProof` (whole-program BigNat backward simulation) directly to:
- **Clock-bounded `EvalFnN` backward simulation** (`k ≤ d + 1 + B` for internal functions,
  `k ≤ d + B` for `Prog::main<i>` entrypoints, and exact `k ≤ d + 1` / `k ≤ d` when
  `activePtrEqWraps P cert sched plan = []`), discharging `FuelErase`'s `k ≤ minFuel` clock
  obligation with zero `hclock` hypothesis;
- **Bound external precompile link rule (`BigChipSpec`, `BigBoundSound`, `BigBoundSoundBounded`)**
  on non-empty BigNat plans (including `Blake3` `pack_word` / `hash_words` instantiations and
  generic `BoundLink.ChipSpec` / `BoundLink.BoundSound` bridges for BLAKE3 / Codec / Bytes /
  Container);
- **Certified Fir-to-Fir pass chain (`FirPassCompose.FirChain`)** (`FuelErase`, `DeadFieldErase`,
  `PolyFunSpecialize`, `SplitFastpath`);
- **`InlineFuse` driver bridge (`InlineFuseDriverBridge`)** (`unfusedWorld`,
  `kernelPrimContracts_transfer`, `bigLoweredWorld_unfusedWorld`, automatic entry arity
  discharge, and composed `inlineFuse_driver_big_entry_firChain`);
- **End-to-end Goldilocks certified circuit soundness theorems**, including both clock-discharged
  zero-`hclock` theorems (`typed_circuit_sound_big_firChain_certified_noPtrEq_goldilocks`,
  `typed_circuit_sound_big_bound_firChain_goldilocks`) and the full composed headline theorem
  `typed_circuit_sound_big_firChain_inlineFuse_goldilocks`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatChainBridge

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

/-! ## Section 1: `BigChipSpec`, `BigBoundSound`, and `BigBoundSoundBounded` -/

section BigBoundSpec

variable {F : Type} [Field F] [DecidableEq F]

/-- BigNat-aware chip-level behavioral contract connecting an external/library Aiur chip `chip`
to a relational Fir specification `firSpec` under `BTVRs` / `BTVR`. Supports arbitrary BigNat
(`KernelPrim::Limbs`), scalar, enum, data, and `Obj` parameter/return slots. -/
structure BigChipSpec (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (world : World F)
    (g : FunId) (chip : String) (firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop) : Prop where
  chip_spec : ∀ (fd : Fun), P.fun? g = some fd →
    ∀ (vs : List IxCC.Fir.Val) (ws : List (SourceValue F)) (h : Heap F)
      (r : SourceValue F) (h' : Heap F),
      BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws →
      ValsOk cert dummyEnc (cert.fn g).params vs →
      EvalFn world chip ws h r h' →
      ∃ v, firSpec vs v ∧
        BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r

/-- Unbounded specification-level link rule for binding a Fir function `g` to an external/library
Aiur chip `chip` under `BigNatLower`:
- `chip_spec`: `EvalFn world chip` produces a `BTVR`-related value satisfying `firSpec`;
- `body_spec`: every `(vs, v)` satisfying `firSpec` is computed by `Fir.run P k g vs = .ok v`;
- `redirect`: calls to `Prog::f<g>` in `world` evaluate via `chip`. -/
def BigBoundSound (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (world : World F)
    (g : FunId) (chip : String) : Prop :=
  ∃ (firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop),
    (∀ (fd : Fun), P.fun? g = some fd →
      ∀ (vs : List IxCC.Fir.Val) (ws : List (SourceValue F)) (h : Heap F)
        (r : SourceValue F) (h' : Heap F),
        BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws →
        ValsOk cert dummyEnc (cert.fn g).params vs →
        EvalFn world chip ws h r h' →
        ∃ v, firSpec vs v ∧
          BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r) ∧
    (∀ (vs : List IxCC.Fir.Val) (v : IxCC.Fir.Val),
      firSpec vs v → ∃ k, IxCC.Fir.run P k g vs = .ok v) ∧
    (∀ (ws : List (SourceValue F)) (h : Heap F) (r : SourceValue F) (h' : Heap F),
      EvalFn world (qualified (funName g)) ws h r h' → EvalFn world chip ws h r h')

/-- Clock-bounded specification-level link rule for binding a Fir function `g` to an external/library
Aiur chip `chip` with Fir call-depth clock budget `B` (`k ≤ B`), composing directly with
`ClockBound (some B)` and `FuelErase` (`k ≤ minFuel`). -/
def BigBoundSoundBounded (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (world : World F)
    (g : FunId) (chip : String) (B : Nat) : Prop :=
  ∃ (firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop),
    (∀ (fd : Fun), P.fun? g = some fd →
      ∀ (vs : List IxCC.Fir.Val) (ws : List (SourceValue F)) (h : Heap F)
        (r : SourceValue F) (h' : Heap F),
        BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws →
        ValsOk cert dummyEnc (cert.fn g).params vs →
        EvalFn world chip ws h r h' →
        ∃ v, firSpec vs v ∧
          BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r) ∧
    (∀ (vs : List IxCC.Fir.Val) (v : IxCC.Fir.Val),
      firSpec vs v → ∃ k, k ≤ B ∧ IxCC.Fir.run P k g vs = .ok v) ∧
    (∀ (ws : List (SourceValue F)) (h : Heap F) (r : SourceValue F) (h' : Heap F),
      EvalFn world (qualified (funName g)) ws h r h' → EvalFn world chip ws h r h')

theorem BigBoundSound.ofChipAndBody {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String}
    {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : BigChipSpec P cert plan world g chip firSpec)
    (hbody : ∀ vs v, firSpec vs v → ∃ k, IxCC.Fir.run P k g vs = .ok v)
    (hred : ∀ ws h r h', EvalFn world (qualified (funName g)) ws h r h' →
      EvalFn world chip ws h r h') :
    BigBoundSound P cert plan world g chip :=
  ⟨firSpec, hchip.chip_spec, hbody, hred⟩

theorem BigBoundSoundBounded.ofChipAndBody {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {B : Nat}
    {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : BigChipSpec P cert plan world g chip firSpec)
    (hbody : ∀ vs v, firSpec vs v → ∃ k, k ≤ B ∧ IxCC.Fir.run P k g vs = .ok v)
    (hred : ∀ ws h r h', EvalFn world (qualified (funName g)) ws h r h' →
      EvalFn world chip ws h r h') :
    BigBoundSoundBounded P cert plan world g chip B :=
  ⟨firSpec, hchip.chip_spec, hbody, hred⟩

theorem BigBoundSoundBounded.mono_budget {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {B₁ B₂ : Nat}
    (hle : B₁ ≤ B₂) (hb : BigBoundSoundBounded P cert plan world g chip B₁) :
    BigBoundSoundBounded P cert plan world g chip B₂ := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := hb
  refine ⟨firSpec, hchip, fun vs v hs => ?_, hred⟩
  obtain ⟨k, hk, hrun⟩ := hbody vs v hs
  exact ⟨k, hk.trans hle, hrun⟩

theorem BigBoundSoundBounded.toBigBoundSound {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {B : Nat}
    (hb : BigBoundSoundBounded P cert plan world g chip B) :
    BigBoundSound P cert plan world g chip := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := hb
  exact ⟨firSpec, hchip, fun vs v hs => let ⟨k, _, hrun⟩ := hbody vs v hs; ⟨k, hrun⟩, hred⟩

theorem BigBoundSound.evalFn_sound {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String}
    (hb : BigBoundSound P cert plan world g chip) {fd : Fun} (hfun : P.fun? g = some fd)
    {vs : List IxCC.Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn g).params vs)
    (ev : EvalFn world (qualified (funName g)) ws h r h') :
    ∃ k v, IxCC.Fir.run P k g vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r := by
  obtain ⟨_, hchip, hbody, hred⟩ := hb
  obtain ⟨v, hspec, hbtvr⟩ := hchip fd hfun vs ws h r h' hbtvrs hvsOk (hred ws h r h' ev)
  obtain ⟨k, hrun⟩ := hbody vs v hspec
  exact ⟨k, v, hrun, hbtvr⟩

theorem BigBoundSoundBounded.evalFn_sound {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {B : Nat}
    (hb : BigBoundSoundBounded P cert plan world g chip B) {fd : Fun} (hfun : P.fun? g = some fd)
    {vs : List IxCC.Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn g).params vs)
    (ev : EvalFn world (qualified (funName g)) ws h r h') :
    ∃ k v, k ≤ B ∧ IxCC.Fir.run P k g vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r := by
  obtain ⟨_, hchip, hbody, hred⟩ := hb
  obtain ⟨v, hspec, hbtvr⟩ := hchip fd hfun vs ws h r h' hbtvrs hvsOk (hred ws h r h' ev)
  obtain ⟨k, hk, hrun⟩ := hbody vs v hspec
  exact ⟨k, v, hk, hrun, hbtvr⟩

/-- Generic bridge lifting any `BoundLink.ChipSpec` (stated in terms of `TypedBackward.TVR`)
into a `BigChipSpec` on an arbitrary (possibly non-empty) `BigNatPlan`, given slot conversion
bridges on `g`'s parameter and return representations. -/
theorem BigChipSpec.ofChipSpec {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String}
    {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : ChipSpec P cert world g chip firSpec)
    (hParams : ∀ fd, P.fun? g = some fd → ∀ (h : Heap F) (vs : List IxCC.Fir.Val)
      (ws : List (SourceValue F)),
      BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws →
      TVRs P cert (scanFeatures P) h (funParamReps P cert g fd) vs ws)
    (hRet : ∀ (h : Heap F) (v : IxCC.Fir.Val) (r : SourceValue F),
      TVR P cert (scanFeatures P) h (funRetRep P cert g) v r →
      BTVR P cert plan (bigFast P cert) h (retBigRep cert plan (bigFast P cert) g) v r) :
    BigChipSpec P cert plan world g chip firSpec where
  chip_spec := by
    intro fd hfun vs ws h r h' hbtvrs hvsOk ev
    obtain ⟨v, hspec, htvr⟩ := hchip.chip_spec fd hfun vs ws h r h' (hParams fd hfun h vs ws hbtvrs) hvsOk ev
    exact ⟨v, hspec, hRet h' v r htvr⟩

/-- Generic bridge lifting any `BoundLink.BoundSound` into a `BigBoundSound` on an arbitrary
(possibly non-empty) `BigNatPlan`. -/
theorem BigBoundSound.ofBoundSound {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String}
    (hb : BoundSound P cert world g chip)
    (hParams : ∀ fd, P.fun? g = some fd → ∀ (h : Heap F) (vs : List IxCC.Fir.Val)
      (ws : List (SourceValue F)),
      BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws →
      TVRs P cert (scanFeatures P) h (funParamReps P cert g fd) vs ws)
    (hRet : ∀ (h : Heap F) (v : IxCC.Fir.Val) (r : SourceValue F),
      TVR P cert (scanFeatures P) h (funRetRep P cert g) v r →
      BTVR P cert plan (bigFast P cert) h (retBigRep cert plan (bigFast P cert) g) v r) :
    BigBoundSound P cert plan world g chip := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := hb
  exact BigBoundSound.ofChipAndBody
    (BigChipSpec.ofChipSpec ⟨hchip⟩ hParams hRet) hbody hred

/-- Direct `BigChipSpec` instantiation for `Blake3::pack_word` (`.w32 → .nat b` with `2^32 ≤ b`)
on an arbitrary (possibly non-empty) `BigNatPlan` when `g`'s return slot is un-upgraded. -/
theorem blake3_pack_word_bigChipSpec {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {b : Nat}
    (hb3 : Blake3Contracts world)
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.w32])
    (hParamBig : ∀ fd, P.fun? g = some fd →
      paramBigReps cert plan (bigFast P cert) g fd = [.base .w32])
    (hRet : funRetRep P cert g = .nat b)
    (hRetBig : retBigRep cert plan (bigFast P cert) g = .base (.nat b))
    (hb : U32.base ≤ b) :
    BigChipSpec P cert plan world g "Blake3::pack_word"
      (fun vs v => ∃ n, n < U32.base ∧ vs = [.lit (.nat n)] ∧ v = .lit (.nat n)) := by
  refine BigChipSpec.ofChipSpec (blake3_pack_word_chipSpec hb3 hParam hRet hb) ?_ ?_
  · intro fd hfun h vs ws hbtvrs
    rw [hParamBig fd hfun] at hbtvrs
    rw [hParam fd hfun]
    cases hbtvrs with
    | cons hd tl =>
      cases tl
      cases hd with
      | w32 hw => exact .cons (.w32 hw) .nil
  · intro h v r htvr
    rw [hRet] at htvr
    rw [hRetBig]
    cases htvr with
    | nat hlt => exact .nat hlt

/-- Direct `BigBoundSoundBounded` instantiation for `Blake3::pack_word` on a (possibly non-empty)
`BigNatPlan` directly from `checkBlake3World s = true` and `FieldCompatible64 F`. -/
theorem blake3_pack_word_bigBoundSoundBounded_of_check {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {b B : Nat}
    (fc : FieldCompatible64 F)
    (hchk : checkBlake3World s = true)
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.w32])
    (hParamBig : ∀ fd, P.fun? g = some fd →
      paramBigReps cert plan (bigFast P cert) g fd = [.base .w32])
    (hRet : funRetRep P cert g = .nat b)
    (hRetBig : retBigRep cert plan (bigFast P cert) g = .base (.nat b))
    (hb : U32.base ≤ b)
    (hBody : ∀ n, n < U32.base → ∃ k, k ≤ B ∧ IxCC.Fir.run P k g [.lit (.nat n)] = .ok (.lit (.nat n)))
    (hRed : ∀ ws h r h',
      EvalFn s.world (qualified (funName g)) ws h r h' →
      EvalFn s.world "Blake3::pack_word" ws h r h') :
    BigBoundSoundBounded P cert plan s.world g "Blake3::pack_word" B :=
  BigBoundSoundBounded.ofChipAndBody
    (blake3_pack_word_bigChipSpec (Blake3Contracts.ofCheck64 fc hchk)
      hParam hParamBig hRet hRetBig hb)
    (fun _ _ ⟨n, hn, hvs, hv⟩ => by subst hvs; subst hv; exact hBody n hn)
    hRed

/-- Depth-indexed BigNat-aware chip-level behavioral contract connecting an external/library
Aiur chip `chip` to a depth-indexed relational Fir specification `firSpec d' vs v` under
`BTVRs` / `BTVR`. Allows recursive chips (e.g. `addrNatInsert`, `skipBytesN`, `blake3Hash`)
to bound their Fir clock proportionally to the Aiur call depth `d'`. -/
structure BigChipSpecN (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (world : World F)
    (g : FunId) (chip : String) (firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop) : Prop where
  chip_specN : ∀ (fd : Fun), P.fun? g = some fd →
    ∀ (d' : Nat) (vs : List IxCC.Fir.Val) (ws : List (SourceValue F)) (h : Heap F)
      (r : SourceValue F) (h' : Heap F),
      BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws →
      ValsOk cert dummyEnc (cert.fn g).params vs →
      EvalFnN world d' chip ws h r h' →
      ∃ v, firSpec d' vs v ∧
        BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r

theorem BigChipSpec.toBigChipSpecN {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String}
    {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : BigChipSpec P cert plan world g chip firSpec) :
    BigChipSpecN P cert plan world g chip (fun _ vs v => firSpec vs v) where
  chip_specN := fun fd hfun _ vs ws h r h' hbtvrs hvsOk evN =>
    hchip.chip_spec fd hfun vs ws h r h' hbtvrs hvsOk evN.toEvalFn

/-- **Call-Depth-Relative Clock-Bounded Link Rule (`BigBoundSoundRelative`, closes `H5`/`R1-2`):**
Every `EvalFnN` call to `Prog::f<g>` at call depth `d'` simulates `Fir.run P k g vs = .ok v`
within `k ≤ (slope + 1) * (d' + 1) + slack` Fir clock steps, composing directly with
`RelClockBound (some (slope, slack)) (d' + 1) k`.

Because `firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop` is indexed by the `EvalFnN`
depth `d'`, recursive bound precompiles (`addrNatInsert`, `skipBytesN`, `read_bytes_slice`,
`blake3Hash`, `bytestream_*`, `utf8_last_codepoint`) can expose depth-derived input-size or
step bounds inside `firSpec d' vs v` so `hbody` is satisfiable under fuel erasure (unlike
depth-independent `BigBoundSoundBounded` / `ofBigChipSpec`, which are only for O(1) chips). -/
def BigBoundSoundRelative (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (world : World F)
    (g : FunId) (chip : String) (slope slack : Nat) : Prop :=
  ∃ (firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop),
    (∀ (fd : Fun), P.fun? g = some fd →
      ∀ (d' : Nat) (vs : List IxCC.Fir.Val) (ws : List (SourceValue F)) (h : Heap F)
        (r : SourceValue F) (h' : Heap F),
        BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws →
        ValsOk cert dummyEnc (cert.fn g).params vs →
        EvalFnN world d' chip ws h r h' →
        ∃ v, firSpec d' vs v ∧
          BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r) ∧
    (∀ (d' : Nat) (vs : List IxCC.Fir.Val) (v : IxCC.Fir.Val),
      firSpec d' vs v → ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run P k g vs = .ok v) ∧
    (∀ (d' : Nat) (ws : List (SourceValue F)) (h : Heap F) (r : SourceValue F) (h' : Heap F),
      EvalFnN world d' (qualified (funName g)) ws h r h' → EvalFnN world d' chip ws h r h')

/-- Lift a depth-decreasing redirect (`∃ d'' ≤ d', EvalFnN world d'' chip ...`) into the
exact-depth redirect expected by `BigBoundSoundRelative`, via `EvalFnN.mono`. -/
theorem evalFnN_redirect_of_le {world : World F} {g : FunId} {chip : String}
    (hred : ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      EvalFnN world d' chip ws h r h' := by
  intro d' ws h r h' evN
  obtain ⟨d'', hd'', evChip⟩ := hred d' ws h r h' evN
  exact evChip.mono hd''

theorem BigBoundSoundRelative.ofChipAndBody {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    {firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : BigChipSpecN P cert plan world g chip firSpec)
    (hbody : ∀ d' vs v, firSpec d' vs v →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run P k g vs = .ok v)
    (hred : ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' → EvalFnN world d' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  ⟨firSpec, hchip.chip_specN, hbody, hred⟩

/-- Variant of `BigBoundSoundRelative.ofChipAndBody` accepting a depth-non-increasing redirect
`∃ d'' ≤ d', EvalFnN world d'' chip ...` (discharged via `EvalFnN.mono`). -/
theorem BigBoundSoundRelative.ofChipAndBodyLe {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    {firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : BigChipSpecN P cert plan world g chip firSpec)
    (hbody : ∀ d' vs v, firSpec d' vs v →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run P k g vs = .ok v)
    (hred : ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  BigBoundSoundRelative.ofChipAndBody hchip hbody (evalFnN_redirect_of_le hred)

/-- Lift a depth-independent `BigChipSpec` (for O(1) non-recursive chips) into
`BigBoundSoundRelative`. For recursive chips, construct `BigChipSpecN` and use
`BigBoundSoundRelative.ofChipAndBody` / `ofChipAndBodyLe` instead. -/
theorem BigBoundSoundRelative.ofBigChipSpec {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : BigChipSpec P cert plan world g chip firSpec)
    (hbody : ∀ vs v, firSpec vs v → ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g vs = .ok v)
    (hred : ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' → EvalFnN world d' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack :=
  BigBoundSoundRelative.ofChipAndBody hchip.toBigChipSpecN
    (fun _ vs v hs => let ⟨k, hk, hrun⟩ := hbody vs v hs; ⟨k, by omega, hrun⟩)
    hred

theorem BigBoundSoundRelative.ofBigBoundSoundBounded {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {chip : String} {B slope slack : Nat}
    (hB : B ≤ slack)
    (hb : BigBoundSoundBounded P cert plan world g chip B)
    (hred : ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' → EvalFnN world d' chip ws h r h') :
    BigBoundSoundRelative P cert plan world g chip slope slack := by
  obtain ⟨firSpec, hchip, hbody, _⟩ := hb
  refine ⟨fun _ vs v => firSpec vs v,
    fun fd hfun _ vs ws h r h' hbtvrs hvsOk evN =>
      hchip fd hfun vs ws h r h' hbtvrs hvsOk evN.toEvalFn,
    fun _ vs v hs => ?_, hred⟩
  obtain ⟨k, hk, hrun⟩ := hbody vs v hs
  exact ⟨k, by omega, hrun⟩

theorem BigBoundSoundRelative.mono {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {s₁ s₂ b₁ b₂ : Nat}
    (hs : s₁ ≤ s₂) (hb : b₁ ≤ b₂)
    (h : BigBoundSoundRelative P cert plan world g chip s₁ b₁) :
    BigBoundSoundRelative P cert plan world g chip s₂ b₂ := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := h
  refine ⟨firSpec, hchip, fun d' vs v hsp => ?_, hred⟩
  obtain ⟨k, hk, hrun⟩ := hbody d' vs v hsp
  have hm : (s₁ + 1) * (d' + 1) ≤ (s₂ + 1) * (d' + 1) :=
    Nat.mul_le_mul_right (d' + 1) (Nat.add_le_add_right hs 1)
  exact ⟨k, by omega, hrun⟩

theorem BigBoundSoundRelative.toBigBoundSound {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    (h : BigBoundSoundRelative P cert plan world g chip slope slack) :
    BigBoundSound P cert plan world g chip := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := h
  refine ⟨fun vs v => ∃ d', firSpec d' vs v, ?_, ?_, ?_⟩
  · intro fd hfun vs ws h1 r1 h2 hbtvrs hvsOk ev
    obtain ⟨d', evN⟩ := EvalFnN.ofEvalFn ev
    obtain ⟨v, hsp, hbtvr⟩ := hchip fd hfun d' vs ws h1 r1 h2 hbtvrs hvsOk evN
    exact ⟨v, ⟨d', hsp⟩, hbtvr⟩
  · intro vs v ⟨d', hsp⟩
    obtain ⟨k, _, hrun⟩ := hbody d' vs v hsp
    exact ⟨k, hrun⟩
  · intro ws h1 r1 h2 ev
    obtain ⟨d', evN⟩ := EvalFnN.ofEvalFn ev
    exact (hred d' ws h1 r1 h2 evN).toEvalFn

theorem BigBoundSoundRelative.evalFnN_sound {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    (hb : BigBoundSoundRelative P cert plan world g chip slope slack)
    {fd : Fun} (hfun : P.fun? g = some fd)
    {d' : Nat} {vs : List IxCC.Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F}
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn g).params vs)
    (evN : EvalFnN world d' (qualified (funName g)) ws h r h') :
    ∃ k v, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run P k g vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r := by
  obtain ⟨_, hchip, hbody, hred⟩ := hb
  obtain ⟨v, hspec, hbtvr⟩ := hchip fd hfun d' vs ws h r h' hbtvrs hvsOk (hred d' ws h r h' evN)
  obtain ⟨k, hk, hrun⟩ := hbody d' vs v hspec
  exact ⟨k, v, hk, hrun, hbtvr⟩

/-- Assemble `BigNatWholeProof.BigBoundHook P cert plan world (bindings.map Prod.fst) (some (slope, slack))`
directly from per-binding `BigBoundSoundRelative` proofs. -/
theorem bigBoundHook_of_bigBoundSoundRelative_list {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {bindings : List (FunId × String)} {slope slack : Nat}
    (hAll : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P cert plan world g chip slope slack) :
    BigBoundHook P cert plan world (bindings.map Prod.fst) (some (slope, slack)) := by
  intro f hf fd hfun _ d' vs ws h r h' hbtvrs hvsOk evN
  obtain ⟨⟨g, chip⟩, hmem, rfl⟩ := List.mem_map.mp hf
  exact (hAll g chip hmem).evalFnN_sound hfun hbtvrs hvsOk evN

/-- Direct `BigBoundSoundRelative` instantiation for `Blake3::pack_word` on a (possibly non-empty)
`BigNatPlan` directly from `checkBlake3World s = true` and `FieldCompatible64 F`. -/
theorem blake3_pack_word_bigBoundSoundRelative_of_check {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {b slope slack : Nat}
    (fc : FieldCompatible64 F)
    (hchk : checkBlake3World s = true)
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.w32])
    (hParamBig : ∀ fd, P.fun? g = some fd →
      paramBigReps cert plan (bigFast P cert) g fd = [.base .w32])
    (hRet : funRetRep P cert g = .nat b)
    (hRetBig : retBigRep cert plan (bigFast P cert) g = .base (.nat b))
    (hb : U32.base ≤ b)
    (hBody : ∀ n, n < U32.base → ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [.lit (.nat n)] = .ok (.lit (.nat n)))
    (hRed : ∀ d' ws h r h',
      EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      EvalFnN s.world d' "Blake3::pack_word" ws h r h') :
    BigBoundSoundRelative P cert plan s.world g "Blake3::pack_word" slope slack :=
  BigBoundSoundRelative.ofBigChipSpec
    (blake3_pack_word_bigChipSpec (Blake3Contracts.ofCheck64 fc hchk)
      hParam hParamBig hRet hRetBig hb)
    (fun _ _ ⟨n, hn, hvs, hv⟩ => by subst hvs; subst hv; exact hBody n hn)
    hRed

omit [DecidableEq F] in
/-- Local `BTVRDataFields` builder for an 8-word `UInt32` digest whose constructor fields remain
un-upgraded `.base (.nat b)` under `plan`. -/
private theorem BTVRDataFields_u32Words {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {h : Heap F} {dOut ci b : Nat} (hb : U32.base ≤ b) :
    ∀ {fi : Nat} {fl : List Shape} {ws : List UInt32},
      fl.length = ws.length →
      (∀ (j : Nat) (sh : Shape), fl[j]? = some sh →
        bigDataFieldRep plan (bigFast P cert) dOut ci (fi + j) sh = .base (.nat b)) →
      BTVRDataFields P cert plan (bigFast P cert) h dOut ci fi fl
        (ws.map fun w => .lit (.nat w.toNat))
        (ws.map fun w => .field (w.toNat : F))
  | _, [], [], _, _ => .nil
  | fi, sh :: fl, w :: ws, hlen, hreps => by
    have hsh : bigDataFieldRep plan (bigFast P cert) dOut ci fi sh = .base (.nat b) := by
      simpa using hreps 0 sh (by simp)
    have htl := BTVRDataFields_u32Words (P := P) (cert := cert) (plan := plan)
      (h := h) (dOut := dOut) (ci := ci) (fi := fi + 1) hb
      (Nat.succ.inj hlen) (fun j s hs => by
        have h1 := hreps (j + 1) s (by simpa using hs)
        have hidx : fi + (j + 1) = fi + 1 + j := by omega
        rwa [hidx] at h1)
    have hwLt : w.toNat < U32.base := by
      have := w.toNat_lt
      unfold U32.base
      omega
    have hmin : w.toNat < min b natLimit := by
      have h32 : U32.base < natLimit := by decide
      omega
    refine .consInline (by rw [hsh]; rfl) (by rw [hsh]; exact .nat hmin) htl
  | _, [], _ :: _, hlen, _ => by cases hlen
  | _, _ :: _, [], hlen, _ => by cases hlen

omit [DecidableEq F] in
private theorem packDigest_toList_map_b (cv : Blake3.Pure.CV) :
    (Aiur.Library.Blake3.packDigest F cv).toList.map Value.field =
      cv.toList.map fun w => (.field (w.toNat : F) : SourceValue F) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [Aiur.Library.Blake3.packDigest]

private theorem evalArgs_index_list_b {world : World F} {locals : Environment F Nat}
    {nm : String} {xs : List (SourceValue F)}
    (hlook : locals.find? (·.1 == nm) = some (nm, .tuple xs)) :
    ∀ {is : List Nat} {vs : List (SourceValue F)} {h h' : Heap F},
      (∀ i ∈ is, i < xs.length) →
      EvalArgs world [] locals (is.map fun i => Aiur.Generic.Expr.index (.var nm) i) h vs h' →
      h' = h ∧ vs = is.map fun i => xs.getD i (.tuple [])
  | [], _, _, _, _, .nil => ⟨rfl, rfl⟩
  | i :: rest, _, _, _, hlt, .cons hd tl => by
    obtain ⟨_, evV, hproj⟩ := Gadgets.evalExpr_index_inv hd
    obtain ⟨hl, rfl⟩ := Gadgets.evalExpr_var_inv evV
    rw [hlook, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨_, rfl⟩ := hl
    have hi : i < xs.length := hlt i List.mem_cons_self
    simp only [projectValue, List.getElem?_eq_getElem hi, pure, Except.pure, Except.ok.injEq] at hproj
    subst hproj
    obtain ⟨rfl, rfl⟩ := evalArgs_index_list_b hlook (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) tl
    simp [List.getD_eq_getElem?_getD, hi]

omit [Field F] [DecidableEq F] in
private theorem map_getD_range_b {α : Type} (d : α) (xs : List α) :
    (List.range xs.length).map (fun i => xs.getD i d) = xs := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, h2]

/-- Direct `BigChipSpec` instantiation for a Blake3-hash 8-word digest adapter on a (possibly
non-empty) `BigNatPlan` (for both unboxed and heap-boxed `D<dOut>` digest layouts). -/
theorem blake3_hash_words_bigChipSpec {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip argNm : String} {rInB : BigRep}
    {dOut ci idx b : Nat} {cOut : CtorInfo} {entry : Lam.CtorInfo}
    {firBytes : IxCC.Fir.Val → List UInt8 → Prop}
    (hb3 : Blake3Contracts world)
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    (hci : hlay.D.ctors[ci]? = some (cOut.key, hlay.fl))
    (hFieldBig : ∀ (j : Nat) (sh : Shape), hlay.fl[j]? = some sh →
      bigDataFieldRep plan (bigFast P cert) dOut ci j sh = .base (.nat b))
    (hwf : WorldHasFn world chip [argNm]
      (blake3HashWordsBody (F := F) dOut (ctorNameOf idx cOut.key)
        ((bigFast P cert).isPtrData dOut) argNm))
    (hParamBig : ∀ fd, P.fun? g = some fd →
      paramBigReps cert plan (bigFast P cert) g fd = [rInB])
    (hRetBig : retBigRep cert plan (bigFast P cert) g = .base (.data dOut))
    (hInput : ∀ (v0 : IxCC.Fir.Val) (w0 : SourceValue F) (h : Heap F),
      BTVR P cert plan (bigFast P cert) h rInB v0 w0 →
      ∃ bytes, firBytes v0 bytes ∧ Stream h bytes w0 ∧ Blake3.Pure.NativeInput bytes) :
    BigChipSpec P cert plan world g chip
      (fun vs v => ∃ v0 bytes, vs = [v0] ∧ firBytes v0 bytes ∧
        Blake3.Pure.NativeInput bytes ∧
        v = firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes) ∧
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes) where
  chip_spec := by
    intro fd hfun vs ws h r h' hbtvrs _ ev
    rw [hParamBig fd hfun] at hbtvrs
    cases hbtvrs with
    | @cons _ _ v0 _ w0 _ hbtvr0 rest =>
      cases rest
      obtain ⟨bytes, hfb, hstr, hnat⟩ := hInput v0 w0 h hbtvr0
      obtain ⟨_, evBody⟩ := Gadgets.evalFn_plain_inv hwf
        (isPlainExpr_blake3HashWordsBody dOut (ctorNameOf idx cOut.key) _ argNm) ev
      unfold blake3HashWordsBody at evBody
      obtain ⟨_, h1, evCall, evNode⟩ := Gadgets.evalExpr_let_bind_inv evBody
      obtain ⟨_, _, evHashExpr, evPack⟩ := Gadgets.evalExpr_call1_inv evCall
      obtain ⟨_, _, evVar, evHash⟩ := Gadgets.evalExpr_call1_inv evHashExpr
      obtain ⟨hlArg, rfl⟩ := Gadgets.evalExpr_var_inv evVar
      simp only [List.zip_cons_cons, List.find?_cons, beq_self_eq_true, Option.some.injEq,
        Prod.mk.injEq] at hlArg
      obtain ⟨_, rfl⟩ := hlArg
      obtain ⟨_, rfl, hdig⟩ := blake3_hash_pack_digest_eval hb3 hstr hnat evHash evPack
      set xs : List (SourceValue F) :=
        (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bytes)).toList.map .field
      have hxsLen : xs.length = 8 := by simp [xs]
      have hNodeEval : ∀ {hA hB : Heap F} {rN : SourceValue F},
          EvalExpr world [] [("_b3_out", .tuple xs), (argNm, w0)]
            (.construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
              ((List.range 8).map fun i => .index (.var "_b3_out") i)) hA rN hB →
          hB = hA ∧ rN = .construct (dataQName dOut) (ctorNameOf idx cOut.key) xs := by
        intro hA hB rN evC
        cases evC with
        | construct hargs =>
          obtain ⟨rfl, rfl⟩ := evalArgs_index_list_b (nm := "_b3_out") (xs := xs) (by simp)
            (fun i hi => by simp only [List.mem_range] at hi; omega) hargs
          refine ⟨rfl, ?_⟩
          simp only [instanceName, Option.getD_some, List.map_nil, Instance.symbol,
            List.isEmpty_nil, ↓reduceIte]
          congr 1
          rw [← hxsLen]
          exact map_getD_range_b (.tuple []) xs
      have hlenCv : (Aiur.Library.Blake3.hashModel bytes).toList.length = 8 := by simp
      have hxsMap : xs = (Aiur.Library.Blake3.hashModel bytes).toList.map fun w => .field (w.toNat : F) :=
        packDigest_toList_map_b _
      rw [hRetBig]
      cases hptr : (bigFast P cert).isPtrData dOut with
      | false =>
        simp only [hptr, Bool.false_eq_true, ↓reduceIte] at evNode
        obtain ⟨rfl, rfl⟩ := hNodeEval evNode
        refine ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
          ⟨v0, bytes, rfl, hfb, hnat, rfl, hdig⟩, ?_⟩
        rw [hxsMap]
        exact .dataVal hptr hlay.hdata hci hlay.atIdx hlay.keyEq
          (by simp [hlay.arityEq]) (by rw [hlay.flLen, hlay.arityEq])
          (BTVRDataFields_u32Words hlay.hb (by rw [hlay.flLen, hlenCv])
            (fun j sh hget => by simpa using hFieldBig j sh hget))
      | true =>
        simp only [hptr, ↓reduceIte] at evNode
        obtain ⟨_, hm, evC, rfl, rfl⟩ := Blake3Spec.evalExpr_store_inv evNode
        obtain ⟨_, rfl⟩ := hNodeEval evC
        have hat : (hm ++ [(.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs : SourceValue F)])[hm.length]? =
            some (.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs) := by simp
        rw [hxsMap] at hat ⊢
        refine ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
          ⟨v0, bytes, rfl, hfb, hnat, rfl, hdig⟩, ?_⟩
        simpa [Value.type, firDigestWords] using
          BTVR.dataPtrVal (P := P) (cert := cert) (plan := plan) (fast := bigFast P cert)
            hptr hat hlay.hdata hci hlay.atIdx hlay.keyEq
            (by simp [hlay.arityEq]) (by rw [hlay.flLen, hlay.arityEq])
            (BTVRDataFields_u32Words hlay.hb (by rw [hlay.flLen, hlenCv])
              (fun j sh hget => by simpa using hFieldBig j sh hget))

end BigBoundSpec

/-! ## Section 2: Clock-Bounded & Bound-Hooked BigNat Backward Simulation -/

section BoundedAndBoundBackward

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- On the empty-plan fast path (`plan.isEmpty = true`), `BigPtrEqClockBudget` implies
`TypedBackward.PtrEqClockBudget` on every heap `H`. -/
theorem bigPtrEqClockBudget_to_ptrEqClockBudget {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {plan : BigNatPlan} {B : Nat}
    (hEmpty : plan.isEmpty = true)
    (hbud : BigPtrEqClockBudget P cert sched plan (some B))
    (H : Heap F) :
    PtrEqClockBudget P cert sched H (some B) := by
  intro w hw pfxVals v₁ v₂ _ _ hpfx _ _ hvs hkeq
  have hwAct : w ∈ activePtrEqWraps P cert sched plan := by
    simp only [activePtrEqWraps, hEmpty, ↓reduceIte]; exact hw
  exact hbud w hwAct pfxVals v₁ v₂ hpfx hvs hkeq

omit [DecidableEq F] in
/-- On the empty-plan fast path (`plan.isEmpty = true`), `BigPtrEqClockBudgetRelative` plus a
per-heap constructor-depth cap on pointer-boxed data values implies `TypedBackward.PtrEqClockBudget`
on `H` with slack `ptrSlope * valCap + ptrSlack`. -/
theorem bigPtrEqClockBudgetRelative_to_ptrEqClockBudget {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {plan : BigNatPlan} {H : Heap F}
    {ptrSlope ptrSlack valCap : Nat}
    (hbc : bigCoreProgram P cert plan = true)
    (hEmpty : plan.isEmpty = true)
    (hbud : BigPtrEqClockBudgetRelative P cert sched plan ptrSlope ptrSlack)
    (hcap : ∀ (d : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P cert).isPtrData d = true →
      BTVR P cert plan (bigFast P cert) H (.base (.data d)) v w →
      firValCtorDepth v ≤ valCap) :
    PtrEqClockBudget P cert sched H (some (ptrSlope * valCap + ptrSlack)) := by
  intro w hw pfxVals v₁ v₂ w₁ _ hpfx htvr1 _ hvs hkeq
  have hwAct : w ∈ activePtrEqWraps P cert sched plan := by
    simp only [activePtrEqWraps, hEmpty, ↓reduceIte]; exact hw
  have hPlanOk := PtrEqReflect.discoverPtrEqPlan_checked P cert (scanFeatures P) sched
  unfold PtrEqReflect.checkPtrEqPlan at hPlanOk
  simp only [Bool.and_eq_true, List.all_eq_true] at hPlanOk
  have hwrap := hPlanOk.2 w hw
  unfold PtrEqReflect.checkWrapSpec at hwrap
  simp only [Bool.and_eq_true] at hwrap
  obtain ⟨⟨⟨⟨_, hdip⟩, _⟩, _⟩, _⟩ := hwrap
  have hwLt : w.dataId < cert.datas.length := by
    cases htvr1 with
    | dataVal _ hdata => exact (List.getElem?_eq_some_iff.mp hdata).1
    | dataPtrVal _ _ hdata => exact (List.getElem?_eq_some_iff.mp hdata).1
  have hpm := fastPtrMatch_of_bigCoreProgram_empty hbc hEmpty
  have hptr : (bigFast P cert).isPtrData w.dataId = true := by
    unfold fastPtrMatch at hpm
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hpm
    have hmem : w.dataId ∈ List.range cert.datas.length := List.mem_range.mpr hwLt
    rw [hpm.1.1 w.dataId hmem, hdip]
  have hbtvr1 : BTVR P cert plan (bigFast P cert) H (.base (.data w.dataId)) v₁ w₁ :=
    BTVR.ofTVR (bigCoreProgram_fastOk hbc) hpm htvr1
  have hdep : firValCtorDepth v₁ ≤ valCap := hcap w.dataId v₁ w₁ hptr hbtvr1
  obtain ⟨k, ci, hk, hcall, hkey⟩ := hbud w hwAct pfxVals v₁ v₂ hpfx hvs hkeq
  have hmul : ptrSlope * firValCtorDepth v₁ ≤ ptrSlope * valCap :=
    Nat.mul_le_mul_left ptrSlope hdep
  exact ⟨k, ci, by omega, hcall, hkey⟩

omit [Field F] [DecidableEq F] in
private theorem bigParamReps_empty_eq {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (hbc : bigCoreProgram P cert plan = true) (hemp : plan.isEmpty = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    paramBigReps cert plan (bigFast P cert) f fd =
      ((fd.params.map Prod.fst).map fun p =>
        repOf P cert (scanFeatures P) ((cert.fn f).var p)).map BigRep.base := by
  have hpm := fastPtrMatch_of_bigCoreProgram_empty hbc hemp
  obtain ⟨_, _, hparamInfo, _, _, _⟩ := bigCoreProgram_funInfo hbc hfun hsz
  obtain ⟨_, hparamNotBig⟩ := fastPtrMatch_fun hpm hfun hsz
  have h1 : ∀ (ps : List Var),
      (∀ p ∈ ps, (bigFast P cert).repOf ((cert.fn f).var p) =
        repOf P cert (scanFeatures P) ((cert.fn f).var p)) →
      (∀ p ∈ ps, plan.isBigVar f p = false) →
      ps.map (varBigRep cert plan (bigFast P cert) f) =
        (ps.map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)).map BigRep.base := by
    intro ps; induction ps with
    | nil => intro _ _; rfl
    | cons p pt ih =>
      intro hr hnb
      simp only [List.map_cons]
      refine congrArg₂ List.cons ?_ (ih (fun q hq => hr q (List.mem_cons_of_mem _ hq))
        (fun q hq => hnb q (List.mem_cons_of_mem _ hq)))
      unfold BigNatWholeProof.varBigRep; rw [hr p List.mem_cons_self]
      cases repOf P cert (scanFeatures P) ((cert.fn f).var p) <;> simp [hnb p List.mem_cons_self]
  exact h1 (fd.params.map Prod.fst) (fun p hp => (hparamInfo p hp).1) hparamNotBig

omit [Field F] [DecidableEq F] in
private theorem bigRetRep_empty_eq {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (hbc : bigCoreProgram P cert plan = true) (hemp : plan.isEmpty = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    retBigRep cert plan (bigFast P cert) f =
      .base (repOf P cert (scanFeatures P) (cert.fn f).ret) := by
  have hpm := fastPtrMatch_of_bigCoreProgram_empty hbc hemp
  obtain ⟨_, _, _, hrepRet, _, _⟩ := bigCoreProgram_funInfo hbc hfun hsz
  obtain ⟨hretNotBig, _⟩ := fastPtrMatch_fun hpm hfun hsz
  unfold BigNatWholeProof.retBigRep; rw [hrepRet]
  cases repOf P cert (scanFeatures P) (cert.fn f).ret <;> simp [hretNotBig]

omit [Field F] [DecidableEq F] in
private theorem isUnboundFnName_of_isBoundFunQName_false {boundFids : List FunId} {nm : String}
    (h : isBoundFunQName boundFids (qualified nm) = false) :
    isUnboundFnName boundFids nm := by
  unfold isBoundFunQName at h
  rw [List.any_eq_false] at h
  intro fid hfid
  have h1 := h fid hfid
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h1
  exact ⟨fun heq => h1.1 (heq ▸ rfl), fun heq => h1.2 (heq ▸ rfl)⟩

/-- Convert a `BigLoweredWorld` on an empty plan (`plan.isEmpty = true`) with arbitrary
`bindings` into `BoundLink.BoundLoweredWorld`. -/
theorem BigLoweredWorld.toBoundLoweredWorld {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (lw : BigLoweredWorld P cert sched lp plan world (bindings.map Prod.fst))
    (hEmpty : plan.isEmpty = true)
    (hHelpersClosed : ∀ nm args ts locs body,
      isUserFunSymbol nm = false →
      world.prepare nm args = .ok (ts, locs, body) →
      exprCallsSatisfy (fun c => isUserFunSymbol c = false) ts body) :
    BoundLoweredWorld P cert sched lp bindings world :=
  ⟨BigNatProof.lowerProgramWithBigNat_lowered_of_planEmpty lw.lowered hEmpty,
   lw.byteCheck, lw.u64, lw.u32Lib,
   fun g hg hnb => lw.hasFn g hg (isUnboundFnName_of_isBoundFunQName_false hnb),
   hHelpersClosed⟩

/-- **Clock-Bounded Bound-Precompile BigNat Backward Simulation (Non-Empty Plan, Internal Functions):**
Every `EvalFnN` derivation at call depth `d` in a `BigLoweredWorld` with external precompiles
`bindings` (each satisfying `BigBoundSoundBounded ... B`) and `BigPtrEqClockBudget ... (some B)`
yields `Fir.run P k f vs = .ok v` with `k ≤ d + 1 + B` and `BTVR`-related result. -/
theorem typed_backward_sound_big_bound_nonempty_bounded {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P cert sched lp plan world (bindings.map Prod.fst))
    (hne : plan.isEmpty = false)
    (hbc : bigCoreProgram P cert plan = true)
    {d B : Nat}
    (hbud : BigPtrEqClockBudget P cert sched plan (some B))
    (hBound : ∀ g chip, (g, chip) ∈ bindings → BigBoundSoundBounded P cert plan world g chip B)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h
      (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h') :
    ∃ k v, k ≤ d + 1 + B ∧ Fir.run P k f vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  obtain ⟨ps⟩ := bigProgramState_of_lowered lw.lowered hne
  have hbudOn : BigPtrEqClockBudgetOn P cert sched plan (none : Option (Heap F)) (some (0, B)) :=
    bigPtrEqClockBudgetOn_of_uniform (Nat.le_refl B) hbud
  have hHook : BigBoundHook P cert plan world (bindings.map Prod.fst) (some (0, B)) := by
    intro g hg gd hfunG hszG d' vs' ws' h1 r1 h2 hbtvrs' hvsOk' evFn'
    obtain ⟨⟨g', chip⟩, hmem, hgf⟩ := List.mem_map.mp hg
    dsimp only at hgf; subst hgf
    obtain ⟨k, v, hkB, hrun, hbtvr⟩ :=
      (hBound g' chip hmem).evalFn_sound hfunG hbtvrs' hvsOk' evFn'.toEvalFn
    exact ⟨k, v, (RelClockBound.of_le_slack hkB).mono_bound (Nat.zero_le _),
      by rwa [IxCC.Fir.run_eq] at hrun, hbtvr⟩
  obtain ⟨k, v, hk, hcall, hbtvr⟩ :=
    bFunSoundN_of_bCodeSound fc lw ps hbc hbudOn hHook
      (fun d' _ => eval_tCodeBigE_sound_N fc lw ps hbc hbudOn hHook d')
      d (Nat.lt_succ_self d) f fd hfun hsz vs ws h r h' hbtvrs hvsOk evN (HeapBelow.none h')
  exact ⟨k, v, by simp only [RelClockBound, Nat.zero_add, Nat.one_mul] at hk; exact hk,
    by rw [IxCC.Fir.run_eq]; exact hcall, hbtvr⟩

/-- **Call-Depth-Relative Bound-Precompile BigNat Backward Simulation (Non-Empty Plan, Internal Functions):**
Replaces the uniform `B` budget with call-depth-relative `BigBoundSoundRelative` and
constructor-depth-relative `BigPtrEqClockBudgetRelative` over an ambient final heap `H`,
yielding `k ≤ (bindSlope + 1) * (d + 1) + Nat.max bindSlack (ptrSlope * valCap + ptrSlack)`. -/
theorem typed_backward_sound_big_bound_nonempty_relative {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P cert sched lp plan world (bindings.map Prod.fst))
    (hne : plan.isEmpty = false)
    (hbc : bigCoreProgram P cert plan = true)
    {d bindSlope bindSlack ptrSlope ptrSlack valCap : Nat} {H : Heap F}
    (hbud : BigPtrEqClockBudgetRelative P cert sched plan ptrSlope ptrSlack)
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P cert).isPtrData dId = true →
      BTVR P cert plan (bigFast P cert) H (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (hBound : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P cert plan world g chip bindSlope bindSlack)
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
  have hHook : BigBoundHook P cert plan world (bindings.map Prod.fst) (some (bindSlope, slack)) := by
    intro g hg gd hfunG hszG d' vs' ws' h1 r1 h2 hbtvrs' hvsOk' evFn'
    obtain ⟨⟨g', chip⟩, hmem, hgf⟩ := List.mem_map.mp hg
    dsimp only at hgf; subst hgf
    obtain ⟨k, v, hkRel, hrun, hbtvr⟩ :=
      (hBound g' chip hmem).evalFnN_sound hfunG hbtvrs' hvsOk' evFn'
    exact ⟨k, v,
      RelClockBound.mono_params (Nat.le_refl bindSlope) (Nat.le_max_left _ _) hkRel,
      by rwa [IxCC.Fir.run_eq] at hrun, hbtvr⟩
  obtain ⟨k, v, hk, hcall, hbtvr⟩ :=
    bFunSoundN_of_bCodeSound fc lw ps hbc hbudOn hHook
      (fun d' _ => eval_tCodeBigE_sound_N fc lw ps hbc hbudOn hHook d')
      d (Nat.lt_succ_self d) f fd hfun hsz vs ws h r h' hbtvrs hvsOk evN hBelow
  exact ⟨k, v, hk, by rw [IxCC.Fir.run_eq]; exact hcall, hbtvr⟩

/-- **Unbounded Bound-Precompile BigNat Backward Simulation (Non-Empty Plan, Internal Functions):**
Extends `BigNatWholeProof.typed_backward_sound_big_nonempty` to arbitrary external precompile
bindings `(g, chip) ∈ bindings` discharged via `BigBoundSound`. -/
theorem typed_backward_sound_big_bound_nonempty {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P cert sched lp plan world (bindings.map Prod.fst))
    (hne : plan.isEmpty = false)
    (hbc : bigCoreProgram P cert plan = true)
    (hBound : ∀ g chip, (g, chip) ∈ bindings → BigBoundSound P cert plan world g chip)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h
      (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (ev : EvalFn world (qualified (funName f)) ws h r h') :
    ∃ k v, Fir.run P k f vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  obtain ⟨ps⟩ := bigProgramState_of_lowered lw.lowered hne
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  have hbudOn := bigPtrEqClockBudgetOn_none P cert sched plan (none : Option (Heap F))
  have hHook : BigBoundHook P cert plan world (bindings.map Prod.fst) none := by
    intro g hg gd hfunG hszG d' vs' ws' h1 r1 h2 hbtvrs' hvsOk' evFn'
    obtain ⟨⟨g', chip⟩, hmem, hgf⟩ := List.mem_map.mp hg
    dsimp only at hgf; subst hgf
    obtain ⟨k, v, hrun, hbtvr⟩ :=
      (hBound g' chip hmem).evalFn_sound hfunG hbtvrs' hvsOk' evFn'.toEvalFn
    exact ⟨k, v, trivial, by rwa [IxCC.Fir.run_eq] at hrun, hbtvr⟩
  obtain ⟨k, v, _, hcall, hbtvr⟩ :=
    bFunSoundN_of_bCodeSound fc lw ps hbc hbudOn hHook
      (fun d' _ => eval_tCodeBigE_sound_N fc lw ps hbc hbudOn hHook d')
      d (Nat.lt_succ_self d) f fd hfun hsz vs ws h r h' hbtvrs hvsOk evN (HeapBelow.none h')
  exact ⟨k, v, by rw [IxCC.Fir.run_eq]; exact hcall, hbtvr⟩

/-- **Clock-Bounded BigNat Backward Simulation (Unified Empty + Non-Empty Plans, Internal Functions):**
Given an `EvalFnN` derivation at call depth `d` and `BigPtrEqClockBudget P cert sched plan (some B)`
(vacuous with `B = 0` when `activePtrEqWraps = []`), yields `Fir.run P k f vs = .ok v` with
`k ≤ d + 1 + B` and `BTVR`-related result. Does NOT require `exportParamsOk`. -/
theorem typed_backward_sound_big_bounded {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan} {world : World F}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world)
    (hbc : bigCoreProgram P cert plan = true)
    {d B : Nat}
    (hbud : BigPtrEqClockBudget P cert sched plan (some B))
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hEmpty : plan.isEmpty = true → noObjBNHeap h = true ∧ noObjBNVals ws = true)
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h
      (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h') :
    ∃ k v, k ≤ d + 1 + B ∧ Fir.run P k f vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  cases hemp : plan.isEmpty with
  | false =>
    exact typed_backward_sound_big_bound_nonempty_bounded (bindings := []) fc lw hemp hbc hbud
      (fun _ _ hm => nomatch hm) hfun hsz hbtvrs hvsOk evN
  | true =>
    obtain ⟨hnoH, hnoW⟩ := hEmpty hemp
    have hfok := bigCoreProgram_fastOk hbc
    have hpm := fastPtrMatch_of_bigCoreProgram_empty hbc hemp
    have hcore := coreProgram_of_bigCoreProgram_empty hbc hemp
    have hparamEq := bigParamReps_empty_eq hbc hemp hfun hsz
    have hretEq := bigRetRep_empty_eq hbc hemp hfun hsz
    have htvrs := BTVRs.toTVRs hfok hpm hnoH hnoW (hparamEq ▸ hbtvrs)
    obtain ⟨k, v, hk, hrun, htvr⟩ :=
      typed_backward_sound_bounded fc (lw.toTypedLoweredWorld hemp) hcore hfun hsz
        (bigPtrEqClockBudget_to_ptrEqClockBudget hemp hbud h') htvrs hvsOk evN
    exact ⟨k, v, hk, hrun, hretEq ▸ BTVR.ofTVR hfok hpm htvr⟩

/-- **Unconditional Clock-Bounded BigNat Backward Simulation (`ptrEq`-Free Core):**
When `activePtrEqWraps P cert sched plan = []`, yields exact `k ≤ d + 1`. -/
theorem typed_backward_sound_big_bounded_noPtrEq {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan} {world : World F}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world)
    (hbc : bigCoreProgram P cert plan = true)
    (hwraps : activePtrEqWraps P cert sched plan = [])
    {d : Nat} {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hEmpty : plan.isEmpty = true → noObjBNHeap h = true ∧ noObjBNVals ws = true)
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h
      (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h') :
    ∃ k v, k ≤ d + 1 ∧ Fir.run P k f vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  obtain ⟨k, v, hk, hrun, hbtvr⟩ :=
    typed_backward_sound_big_bounded fc lw hbc (bigPtrEqClockBudget_of_wraps_nil hwraps)
      hfun hsz hEmpty hbtvrs hvsOk evN
  exact ⟨k, v, by omega, hrun, hbtvr⟩

/-- **Unified Clock-Bounded Bound-Precompile BigNat Backward Simulation (`typed_backward_sound_big_bound_bounded`):**
Covers non-empty BigNat plans with arbitrary external precompile bindings `bindings` (discharged
via `BigBoundSoundBounded ... B`) and empty plans with `bindings = []`, yielding `k ≤ d + 1 + B`. -/
theorem typed_backward_sound_big_bound_bounded {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P cert sched lp plan world (bindings.map Prod.fst))
    (hbc : bigCoreProgram P cert plan = true)
    {d B : Nat}
    (hbud : BigPtrEqClockBudget P cert sched plan (some B))
    (hBound : plan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P cert plan world g chip B)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hEmpty : plan.isEmpty = true →
      bindings = [] ∧ noObjBNHeap h = true ∧ noObjBNVals ws = true)
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h
      (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h') :
    ∃ k v, k ≤ d + 1 + B ∧ Fir.run P k f vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  cases hemp : plan.isEmpty with
  | false =>
    exact typed_backward_sound_big_bound_nonempty_bounded fc lw hemp hbc hbud
      (hBound hemp) hfun hsz hbtvrs hvsOk evN
  | true =>
    obtain ⟨rfl, hnoH, hnoW⟩ := hEmpty hemp
    exact typed_backward_sound_big_bounded fc lw hbc hbud hfun hsz
      (fun _ => ⟨hnoH, hnoW⟩) hbtvrs hvsOk evN

/-- **Unified Unbounded Bound-Precompile BigNat Backward Simulation (Empty + Non-Empty Plans):**
Supports arbitrary external precompile bindings `bindings` on BOTH `plan.isEmpty = false`
(via `BigBoundSound`) and `plan.isEmpty = true` (delegating to `BoundLink.typed_backward_sound_bound`). -/
theorem typed_backward_sound_big_bound {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P cert sched lp plan world (bindings.map Prod.fst))
    (hbc : bigCoreProgram P cert plan = true)
    (hBoundBig : plan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSound P cert plan world g chip)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hBoundEmpty : plan.isEmpty = true →
      exportParamsOk P cert = true ∧
      noObjBNHeap h = true ∧ noObjBNVals ws = true ∧
      (∀ g chip, (g, chip) ∈ bindings → BoundSound P cert world g chip) ∧
      (∀ nm args ts locs body, isUserFunSymbol nm = false →
        world.prepare nm args = .ok (ts, locs, body) →
        exprCallsSatisfy (fun c => isUserFunSymbol c = false) ts body))
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h
      (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (ev : EvalFn world (qualified (funName f)) ws h r h') :
    ∃ k v, Fir.run P k f vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  cases hemp : plan.isEmpty with
  | false =>
    exact typed_backward_sound_big_bound_nonempty fc lw hemp hbc (hBoundBig hemp)
      hfun hsz hbtvrs hvsOk ev
  | true =>
    obtain ⟨hexpOk, hnoH, hnoW, hBoundE, hClosed⟩ := hBoundEmpty hemp
    have hfok := bigCoreProgram_fastOk hbc
    have hpm := fastPtrMatch_of_bigCoreProgram_empty hbc hemp
    have hnc := natCoreProgram_of_bigCoreProgram_empty hbc hemp hexpOk
    have hparamEq := bigParamReps_empty_eq hbc hemp hfun hsz
    have hretEq := bigRetRep_empty_eq hbc hemp hfun hsz
    have htvrs := BTVRs.toTVRs hfok hpm hnoH hnoW (hparamEq ▸ hbtvrs)
    have blw := BigLoweredWorld.toBoundLoweredWorld lw hemp hClosed
    obtain ⟨k, v, hrun, htvr⟩ :=
      typed_backward_sound_bound fc blw hBoundE hnc hfun hsz htvrs hvsOk ev
    exact ⟨k, v, hrun, hretEq ▸ BTVR.ofTVR hfok hpm htvr⟩

/-! ### Entrypoint (`Prog::main<i>`) Clock-Bounded & Bound-Hooked Theorems -/

/-- Shared non-empty entrypoint body unpacking for `Prog::main<i>`: validates all raw `Field`
inputs `< 2^56`, produces `BTVRs` + `ValsOk`, and returns the inner `EvalFnN` call to `Prog::f<f>`
at strictly smaller call depth `d' < d`. Works for arbitrary `boundFids`. -/
private theorem unpack_entryBig_nonempty {P : Program} {cert : ShapeCert}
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

/-- **Clock-Bounded Bound-Precompile BigNat Entrypoint Backward Simulation (Non-Empty Plan):**
Calling `Prog::f<f>` inside `Prog::main<i>` consumes one `EvalFnN` depth step, yielding
`k ≤ d + B` (`k ≤ d` when `B = 0`). -/
theorem typed_entry_backward_sound_big_bound_nonempty_bounded {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P cert sched lp plan world (bindings.map Prod.fst))
    (hne : plan.isEmpty = false)
    (hbc : bigCoreProgram P cert plan = true)
    (hexpOk : exportParamsOk P cert = true)
    {d B : Nat}
    (hbud : BigPtrEqClockBudget P cert sched plan (some B))
    (hBound : ∀ g chip, (g, chip) ∈ bindings → BigBoundSoundBounded P cert plan world g chip B)
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (evN : EvalFnN world d (qualified (entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ d + B ∧
      Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert plan (bigFast P cert) f).toBaseRep ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  obtain ⟨fd, ns, d', ws, hm, hfun, hsz, hd', hns, hargsEq, hrepGet, hvalsOk', hbtvrs', hcal⟩ :=
    unpack_entryBig_nonempty fc lw hne hbc hexpOk hexp evN
  obtain ⟨k, v, hk, hrun, hbtvr⟩ :=
    typed_backward_sound_big_bound_nonempty_bounded fc lw hne hbc hbud hBound
      hfun hsz hbtvrs' hvalsOk' hcal
  exact ⟨ns, k, v, hns, hargsEq, by omega, hrun, hrepGet, hbtvr⟩

/-- **Clock-Bounded BigNat Entrypoint Backward Simulation (`Prog::main<i>`, Unified Empty + Non-Empty):**
Yields `k ≤ d + B` (`k ≤ d` when `activePtrEqWraps = []`). -/
theorem typed_entry_backward_sound_big_bounded {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan} {world : World F}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world)
    (hbc : bigCoreProgram P cert plan = true)
    (hexpOk : exportParamsOk P cert = true)
    {d B : Nat}
    (hbud : BigPtrEqClockBudget P cert sched plan (some B))
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (evN : EvalFnN world d (qualified (entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ d + B ∧
      Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert plan (bigFast P cert) f).toBaseRep ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  cases hemp : plan.isEmpty with
  | false =>
    exact typed_entry_backward_sound_big_bound_nonempty_bounded (bindings := []) fc lw hemp hbc
      hexpOk hbud (fun _ _ hm => nomatch hm) hexp evN
  | true =>
    have hfok := bigCoreProgram_fastOk hbc
    have hpm := fastPtrMatch_of_bigCoreProgram_empty hbc hemp
    have hnc := natCoreProgram_of_bigCoreProgram_empty hbc hemp hexpOk
    obtain ⟨ns, k, v, hns, hargs, hk, hrun, hrepGet, htvr⟩ :=
      typed_entry_backward_sound_bounded fc (lw.toTypedLoweredWorld hemp) hnc hexp
        (bigPtrEqClockBudget_to_ptrEqClockBudget hemp hbud h') evN
    have ⟨fd, hfun, hsz⟩ : ∃ fd, P.fun? f = some fd ∧ f < P.size := by
      obtain ⟨fd, _, _, _, hfun, hsz, _, _, _, _, _⟩ := (lw.toTypedLoweredWorld hemp).hasEntry hexp
      exact ⟨fd, hfun, hsz⟩
    have hretEq := bigRetRep_empty_eq hbc hemp hfun hsz
    exact ⟨ns, k, v, hns, hargs, hk, hrun, by rw [hretEq]; exact hrepGet,
      hretEq ▸ BTVR.ofTVR hfok hpm htvr⟩

/-- **Unconditional Clock-Bounded BigNat Entrypoint Backward Simulation (`ptrEq`-Free Core):**
When `activePtrEqWraps P cert sched plan = []`, yields exact `k ≤ d`. -/
theorem typed_entry_backward_sound_big_bounded_noPtrEq {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan} {world : World F}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world)
    (hbc : bigCoreProgram P cert plan = true)
    (hexpOk : exportParamsOk P cert = true)
    (hwraps : activePtrEqWraps P cert sched plan = [])
    {d : Nat} {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (evN : EvalFnN world d (qualified (entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ d ∧
      Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert plan (bigFast P cert) f).toBaseRep ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  obtain ⟨ns, k, v, hns, hargs, hk, hrun, hrepGet, hbtvr⟩ :=
    typed_entry_backward_sound_big_bounded fc lw hbc hexpOk
      (bigPtrEqClockBudget_of_wraps_nil hwraps) hexp evN
  exact ⟨ns, k, v, hns, hargs, by omega, hrun, hrepGet, hbtvr⟩

/-- **Unified Clock-Bounded Bound-Precompile Entrypoint Theorem (`Prog::main<i>`):**
Covers non-empty plans with arbitrary `bindings` (`BigBoundSoundBounded ... B`) and empty plans
with `bindings = []`, yielding `k ≤ d + B`. -/
theorem typed_entry_backward_sound_big_bound_bounded {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P cert sched lp plan world (bindings.map Prod.fst))
    (hbc : bigCoreProgram P cert plan = true)
    (hexpOk : exportParamsOk P cert = true)
    {d B : Nat}
    (hbud : BigPtrEqClockBudget P cert sched plan (some B))
    (hBound : plan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P cert plan world g chip B)
    (hEmpty : plan.isEmpty = true → bindings = [])
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (evN : EvalFnN world d (qualified (entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ d + B ∧
      Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert plan (bigFast P cert) f).toBaseRep ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  cases hemp : plan.isEmpty with
  | false =>
    exact typed_entry_backward_sound_big_bound_nonempty_bounded fc lw hemp hbc hexpOk hbud
      (hBound hemp) hexp evN
  | true =>
    have hbnil := hEmpty hemp
    subst hbnil
    exact typed_entry_backward_sound_big_bounded fc lw hbc hexpOk hbud hexp evN

/-- **Unified Call-Depth-Relative Bound-Precompile Entrypoint Theorem (`Prog::main<i>`):**
Covers non-empty plans with arbitrary `bindings` (`BigBoundSoundRelative ... bindSlope bindSlack`)
and empty plans with `bindings = []`, using `BigPtrEqClockBudgetRelative` plus a constructor-depth
cap `hcap` on the final heap `h'`. Yields
`k ≤ (bindSlope + 1) * d + Nat.max bindSlack (ptrSlope * valCap + ptrSlack)`. -/
theorem typed_entry_backward_sound_big_bound_relative {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P cert sched lp plan world (bindings.map Prod.fst))
    (hbc : bigCoreProgram P cert plan = true)
    (hexpOk : exportParamsOk P cert = true)
    {d bindSlope bindSlack ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative P cert sched plan ptrSlope ptrSlack)
    (hBound : plan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P cert plan world g chip bindSlope bindSlack)
    (hEmpty : plan.isEmpty = true → bindings = [])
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
      unpack_entryBig_nonempty fc lw hemp hbc hexpOk hexp evN
    obtain ⟨k, v, hk, hrun, hbtvr⟩ :=
      typed_backward_sound_big_bound_nonempty_relative fc lw hemp hbc hbud hcap (hBound hemp)
        hfun hsz (Heap.Extends.refl h') hbtvrs' hvalsOk' hcal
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
    have hretEq := bigRetRep_empty_eq hbc hemp hfun hsz
    have hdLe : d ≤ (bindSlope + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos bindSlope)
    have hmaxR : ptrSlope * valCap + ptrSlack ≤ Nat.max bindSlack (ptrSlope * valCap + ptrSlack) :=
      Nat.le_max_right _ _
    exact ⟨ns, k, v, hns, hargs, by omega, hrun, by rw [hretEq]; exact hrepGet,
      hretEq ▸ BTVR.ofTVR hfok hpm htvr⟩

omit [Field F] [DecidableEq F] in
/-- Helper: lift `WorldHasFn` from `maskBoundWorld world boundFids` back to `world` for any
non-bound symbol. -/
private theorem worldHasFn_of_mask {world : World F} {boundFids : List FunId}
    {nm : String} {pns : List String} {body : Aiur.Generic.Expr F}
    (h : isBoundFunQName boundFids nm = false)
    (hwf : WorldHasFn (maskBoundWorld world boundFids) nm pns body) :
    WorldHasFn world nm pns body := by
  intro args ts locs expr hprep
  exact hwf args ts locs expr (by rw [maskBoundWorld_prepare_of_false world boundFids h]; exact hprep)

omit [Field F] [DecidableEq F] in
private theorem isBoundFunQName_of_head?_ne_f {boundFids : List FunId} {nm : String}
    (h : nm.toList.head? ≠ some 'f') :
    isBoundFunQName boundFids (qualified nm) = false := by
  unfold isBoundFunQName
  rw [List.any_eq_false]
  intro fid _
  simp only [Bool.or_eq_true, beq_iff_eq, not_or]
  exact ⟨fun heq => by rw [qualified_inj heq] at h; simp [funName, String.toList_ofList] at h,
    fun heq => by rw [qualified_inj heq] at h; simp [PtrEqReflect.slowFunName, String.toList_ofList] at h⟩

omit [Field F] [DecidableEq F] in
private theorem tBind_step_inv_b {α β : Type} {m : TLowerM α} {k : α → TLowerM β}
    {s0 s2 : TState} {b : β}
    (h : (m >>= k) s0 = .ok (b, s2)) :
    ∃ a s1, m s0 = .ok (a, s1) ∧ k a s1 = .ok (b, s2) := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases hm : m s0 with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

omit [Field F] [DecidableEq F] in
private theorem isCleanNoU32_entryArgs_b {cx : TCx}
    (hdatas : TypedBackward.datasNatCoreReps cx.P cx.cert cx.feat = true) :
    ∀ {ls : List (Nat × Rep)} {s0 s1 : TState} {es : List Lower.Expr},
      (∀ p ∈ ls, isNatCoreRep p.2 = true) →
      (ls.mapM (m := TLowerM) fun (j, pr) =>
        coerceE cx (.nat natLimit) pr
          (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) s0 =
        .ok (es, s1) →
      TStateLe s0 s1 ∧ isCleanNoU32List es = true
  | [], s0, s1, es, _, h => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨TStateLe.refl _, rfl⟩
  | (j, pr) :: tl, s0, s1, es, hcore, h => by
    rw [List.mapM_cons] at h
    obtain ⟨e1, sm, hco, h⟩ := tBind_step_inv_b h
    obtain ⟨es2, s2, htl, h⟩ := tBind_step_inv_b h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hle1, hcl1⟩ := coerceE_spec hco
    obtain ⟨hle2, hcl2⟩ := isCleanNoU32_entryArgs_b hdatas
      (fun p hp => hcore p (List.mem_cons_of_mem _ hp)) htl
    have hchkClean : isCleanNoU32
        (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j))) = true := by
      simp [seqE, callE, vE, isCleanNoU32, isCleanNoU32List, TypedBackward.isSimplePat,
        isPeepholeU32Name]
    exact ⟨hle1.trans hle2, by
      simp [isCleanNoU32List, hcl1 rfl (hcore _ List.mem_cons_self) hdatas hchkClean, hcl2]⟩

private theorem eval_tEntry_args_bound {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F) (blw : BoundLoweredWorld P cert sched lp bindings world)
    (hwf : cert.WF) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (Lower.objCtorNames P).Nodup)
    (hdatas : TypedBackward.datasNatCoreReps P cert (scanFeatures P) = true)
    {d : Nat} {locals : Environment F Nat} :
    ∀ {items : List (Nat × Shape)} {st1 st2 : TState} {argEs : List Lower.Expr}
      {h h' : Heap F} {ws : List (SourceValue F)},
      (items ≠ [] → lp.demand.needCheckU56 = true) →
      (∀ p ∈ items, (Shape.natLt natLimit).le p.2 = true ∧
        isNatCoreRep (repOf P cert (scanFeatures P) p.2) = true) →
      ((items.map fun (j, σ) => (j, repOf P cert (scanFeatures P) σ)).mapM (m := TLowerM)
        fun (j, pr) =>
          coerceE { P, cert, feat := scanFeatures P, sched } (.nat natLimit) pr
            (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) st1 =
        .ok (argEs, st2) →
      DemandLe st2.demand lp.demand →
      EvalArgsN world d [] locals (argEs.map (qualifyExprF F)) h ws h' →
      ∃ ns : List Nat,
        (∀ n ∈ ns, n < natLimit) ∧
        List.Forall₂ (fun (p : Nat × Shape) (n : Nat) => locals.find? (·.1 == entryParamName p.1) =
          some (entryParamName p.1, .field (n : F))) items ns ∧
        ValsOk cert dummyEnc (items.map Prod.snd) (ns.map fun n => .lit (.nat n)) ∧
        TVRs P cert (scanFeatures P) h'
          (items.map fun p => repOf P cert (scanFeatures P) p.2)
          (ns.map fun n => .lit (.nat n)) ws ∧
        Heap.Extends h h'
  | [], st1, st2, argEs, h, h', ws, _, _, hmap, _, ev => by
    simp only [List.map_nil, List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    cases ev
    exact ⟨[], by simp, .nil, .nil, .nil, Heap.Extends.refl _⟩
  | (j, σ) :: rest, st1, st2, argEs, h, h', ws, hchk56, hall, hmap, hdem, ev => by
    simp only [List.map_cons] at hmap
    rw [List.mapM_cons] at hmap
    obtain ⟨e1, sm, hco, hmap⟩ := tBind_step_inv_b hmap
    obtain ⟨esRest, s2, hrest, hmap⟩ := tBind_step_inv_b hmap
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    simp only [List.map_cons] at ev
    cases ev with
    | cons ev1 evRest =>
      have ⟨hleσ, hcoreσ⟩ := hall (j, σ) List.mem_cons_self
      have h56 : lp.demand.needCheckU56 = true := hchk56 (by simp)
      have hneNone : lp.tier ≠ .none :=
        tier_ne_none_of_usesRangeCheck blw.lowered (by simp [h56])
      have hleRest := (isCleanNoU32_entryArgs_b hdatas (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact (hall q (List.mem_cons_of_mem _ hq)).2) hrest).1
      have hdemSm : DemandLe sm.demand lp.demand := hleRest.demand.trans hdem
      have hwf56 : WorldHasFn world (qualified "check_u56") ["x"]
          (qualifyExprF F (TypedLower.checkU56Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
        worldHasFn_of_mask (isBoundFunQName_of_head?_ne_f (by decide))
          (blw.toMaskWorld.hasCheckU56 (Or.inl h56))
      obtain ⟨v1, ⟨n1, hn1, rfl, hloc1⟩, htvr1, ext1⟩ :=
        eval_coerceE_bound fc blw hwf hkeys hnd hdatas hco rfl hcoreσ hdemSm ev1
          (Q := fun v => ∃ n, n < natLimit ∧ v = .lit (.nat n) ∧
            locals.find? (·.1 == entryParamName j) = some (entryParamName j, .field (n : F)))
          (fun _ _ evSeq => by
            simp only [seqE, callE, vE, qualifyExprF, qualifyExpr, Lower.qualifyPat,
              TypedGadgets.qualifyName_check_u56, Option.map_some, Aiur.Generic.Expr.map,
              Aiur.Generic.Pattern.map, List.map] at evSeq
            obtain ⟨_, _, evCall, evVar2⟩ := evalExprN_let_wildcard_inv evSeq
            obtain ⟨_, _, _, _, evVar1, hcal⟩ := evalExprN_call1_inv evCall
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evVar1
            obtain ⟨_, rfl, n0, hn0, rfl⟩ :=
              eval_check_u56 (blw.byteCheck hneNone) hwf56 hcal.toEvalFn
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evVar2
            rw [hl1, Option.some.injEq, Prod.mk.injEq] at hl2
            obtain ⟨_, rfl⟩ := hl2
            exact ⟨.lit (.nat n0), ⟨n0, hn0, rfl, hl1⟩,
              .nat (Nat.lt_min.mpr ⟨hn0, hn0⟩), Heap.Extends.refl _⟩)
          (fun _ ⟨n0, hn0, hvEq, _⟩ => by
            subst hvEq
            exact CoerceTargetOk.of_valOk
              (Fir.Proof.Shape.leSound dummyEnc cert _ _ _ hleσ (.natLt hn0)))
      obtain ⟨nsRest, hnsRest, hlocsRest, hvalsRest, htvrsRest, ext2⟩ :=
        eval_tEntry_args_bound fc blw hwf hkeys hnd hdatas
          (fun _ => h56)
          (fun p hp => hall p (List.mem_cons_of_mem _ hp))
          hrest hdem evRest
      refine ⟨n1 :: nsRest, ?_, .cons hloc1 hlocsRest,
        .cons (Fir.Proof.Shape.leSound dummyEnc cert _ _ _ hleσ (.natLt hn1)) hvalsRest,
        .cons (htvr1.extend ext2) htvrsRest, ext1.trans ext2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hn1
      · exact hnsRest x htl

omit [Field F] [DecidableEq F] in
private theorem find?_zip_entryParams_c {args : List (SourceValue F)} :
    ∀ {k n : Nat} (hk : k < n) (hlen : args.length = n),
      (((List.range n).map entryParamName).zip args).find? (·.1 == entryParamName k) =
        some (entryParamName k, args[k]'(by omega)) := by
  intro k n hk hlen
  have hnd : ((List.range n).map entryParamName).Nodup :=
    List.Nodup.map (fun _ _ heq => Lower.entryParamName_inj heq) List.nodup_range
  have hget : (((List.range n).map entryParamName).zip args)[k]? =
      some (entryParamName k, args[k]'(by omega)) := by
    have hkZip : k < (((List.range n).map entryParamName).zip args).length := by simp [hlen, hk]
    rw [List.getElem?_eq_getElem hkZip]; simp [List.getElem_zip]
  exact TypedBackward.find?_zip_of_nodup hnd (List.mem_of_getElem? hget)

omit [DecidableEq F] in
private theorem args_eq_map_field_of_forall2_c {args : List (SourceValue F)} {σs : List Shape}
    {ns : List Nat} (hlenA : args.length = σs.length)
    (hfa : List.Forall₂ (fun (p : Nat × Shape) (n : Nat) =>
      (((List.range σs.length).map entryParamName).zip args).find? (·.1 == entryParamName p.1) =
        some (entryParamName p.1, .field (n : F)))
      ((List.range σs.length).zip σs) ns) :
    args = ns.map (fun n => .field (n : F)) := by
  have hlenNs : ns.length = σs.length := by
    have h1 := hfa.length_eq
    simp only [List.length_zip, List.length_range, Nat.min_self] at h1
    exact h1.symm
  apply List.ext_getElem (by simp [hlenA, hlenNs])
  intro k hk1 hk2
  have hkLt : k < σs.length := by omega
  have hgetRel : ∀ {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β},
      List.Forall₂ R l1 l2 → ∀ (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length), R l1[i] l2[i] := by
    intro _ _ _ l1 l2 h; induction h with
    | nil => intro _ h1 _; simp at h1
    | cons hd _ ih => intro i h1 h2; cases i with | zero => exact hd | succ i' => exact ih i' _ _
  have hrel := hgetRel hfa k (by simp [hkLt]) (by omega)
  have hzipGet : ((List.range σs.length).zip σs)[k]'(by simp [hkLt]) = (k, σs[k]'hkLt) := by simp
  rw [hzipGet] at hrel
  rw [find?_zip_entryParams_c hkLt hlenA, Option.some.injEq, Prod.mk.injEq] at hrel
  simpa using hrel.2

/-- Bound-precompile entrypoint simulation (`Prog::main<i>`) for `BoundLink.BoundLoweredWorld`
(used for the empty-plan branch of `typed_entry_backward_sound_big_bound`). -/
theorem typed_entry_backward_sound_bound {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {bindings : List (FunId × String)}
    {world : World F}
    (fc : FieldCompatible64 F)
    (blw : BoundLoweredWorld P cert sched lp bindings world)
    (hBound : ∀ g chip, (g, chip) ∈ bindings → BoundSound P cert world g chip)
    (hnc : natCoreProgram P cert = true)
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world (qualified (entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (repOf P cert (scanFeatures P) (cert.fn f).ret) ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn f).ret) v r := by
  have hchk := natCoreProgram_checked hnc
  have hwf := hchk.wf
  have hkeys := blw.toMaskWorld.ctors_keys_nodup
  have hnd := blw.toMaskWorld.ctors_names_nodup
  have hdatas := natCoreProgram_datasNatCoreReps hnc
  obtain ⟨fd, st1, st2, argEs, hfun, hsz, hrepGet, hchk56, hmap, hdem2, hwfEntMask⟩ :=
    blw.toMaskWorld.hasEntry hexp
  have hwfEnt := worldHasFn_of_mask
    (isBoundFunQName_of_head?_ne_f (by simp [entryName, String.toList_ofList])) hwfEntMask
  obtain ⟨_, _, _, _, hparamCore, _⟩ := natCoreProgram_funInfo hnc hfun hsz
  obtain ⟨hpsOk, _⟩ := hchk.funs f fd hfun
  have hparamsEq : (cert.fn f).params = (fd.params.map Prod.fst).map (cert.fn f).var :=
    paramsOk_eq_map_b hpsOk
  have hcleanArgs : isCleanNoU32List argEs = true :=
    (isCleanNoU32_entryArgs_b hdatas (fun p hp => by
      obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip hp).2
      rw [← hqEq]; exact hparamCore q hq) hmap).2
  have hplain : isPlainExpr (qualifyExprF F (callE (funName f) argEs)) = true := by
    rw [isPlainExpr_qualifyExprF]
    exact isPlainExpr_of_isCleanNoU32
      (by simp [callE, isCleanNoU32, isPeepholeU32Name_funName_b, hcleanArgs])
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨hlen, evBody⟩ := evalFnN_plain_inv hwfEnt hplain evN
  simp only [callE, qualifyExprF, qualifyExpr, qualifyName_funName, Option.map_some,
    Aiur.Generic.Expr.map, List.map_map] at evBody
  obtain ⟨_, ws, hm, _, hargsEv, hcal⟩ := evalExprN_call_inv evBody
  have hargsEv' : EvalArgsN world d [] (((List.range fd.params.length).map entryParamName).zip args)
      (argEs.map (qualifyExprF F)) [] ws hm := hargsEv
  set σs := (fd.params.map Prod.fst).map (cert.fn f).var
  have hlenσs : σs.length = fd.params.length := by simp [σs]
  have hitemsMap :
      (((List.range fd.params.length).zip σs).map fun (j, σ) => (j, repOf P cert (scanFeatures P) σ)) =
      (List.range fd.params.length).zip
        ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)) := by
    have hzipMap : ∀ {α β γ : Type} (l1 : List α) (l2 : List β) (g : β → γ),
        (l1.zip l2).map (fun (a, b) => (a, g b)) = l1.zip (l2.map g) := by
      intro _ _ _ l1; induction l1 with
      | nil => intro _ _; rfl
      | cons _ tl ih => intro l2 g; cases l2 with | nil => rfl | cons _ tl2 => simp [ih]
    rw [hzipMap, List.map_map]; rfl
  have hmap' : ((((List.range fd.params.length).zip σs).map
      fun (j, σ) => (j, repOf P cert (scanFeatures P) σ)).mapM (m := TLowerM)
      fun (j, pr) =>
        coerceE { P, cert, feat := scanFeatures P, sched } (.nat natLimit) pr
          (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) st1 =
      .ok (argEs, st2) := by
    rw [hitemsMap]; exact hmap
  have hchk56Items : ((List.range fd.params.length).zip σs) ≠ [] → lp.demand.needCheckU56 = true := by
    intro hne; apply hchk56
    cases hlen0 : fd.params.length with
    | zero => simp [hlen0] at hne
    | succ _ => omega
  have hallItems : ∀ p ∈ (List.range fd.params.length).zip σs,
      (Shape.natLt natLimit).le p.2 = true ∧
      isNatCoreRep (repOf P cert (scanFeatures P) p.2) = true := by
    intro p hp
    obtain ⟨v, hv, hvEq⟩ := List.mem_map.mp (List.of_mem_zip hp).2
    rw [← hvEq]
    exact ⟨natCoreProgram_exportParam_le hnc hexp hfun v hv, hparamCore v hv⟩
  obtain ⟨ns, hns, hlocs, hvalsOk, htvrs, _⟩ :=
    eval_tEntry_args_bound fc blw hwf hkeys hnd hdatas hchk56Items hallItems hmap' hdem2 hargsEv'
  have hlenA : args.length = σs.length := by
    simp only [List.length_map, List.length_range] at hlen; omega
  have hargsEq : args = ns.map (fun n => .field (n : F)) := by
    have hlocs' : List.Forall₂ (fun (p : Nat × Shape) (n : Nat) =>
        (((List.range σs.length).map entryParamName).zip args).find? (·.1 == entryParamName p.1) =
          some (entryParamName p.1, .field (n : F)))
        ((List.range σs.length).zip σs) ns := by
      rw [hlenσs]; exact hlocs
    exact args_eq_map_field_of_forall2_c hlenA hlocs'
  have hmapSnd : ((List.range fd.params.length).zip σs).map Prod.snd = σs :=
    List.map_snd_zip (by simp [hlenσs])
  have hvalsOk' : ValsOk cert dummyEnc (cert.fn f).params (ns.map fun n => .lit (.nat n)) := by
    rw [hparamsEq, ← hmapSnd]; exact hvalsOk
  have htvrs' : TVRs P cert (scanFeatures P) hm (funParamReps P cert f fd)
      (ns.map fun n => .lit (.nat n)) ws := by
    have hmapRep : (((List.range fd.params.length).zip σs).map
        fun p => repOf P cert (scanFeatures P) p.2) = funParamReps P cert f fd := by
      have : (((List.range fd.params.length).zip σs).map fun p => repOf P cert (scanFeatures P) p.2) =
          (((List.range fd.params.length).zip σs).map Prod.snd).map (repOf P cert (scanFeatures P)) := by
        rw [List.map_map]; rfl
      rw [this, hmapSnd, List.map_map]; rfl
    rwa [← hmapRep]
  obtain ⟨k, v, hrun, htvr⟩ :=
    typed_backward_sound_bound fc blw hBound hnc hfun hsz htvrs' hvalsOk' hcal.toEvalFn
  exact ⟨ns, k, v, hns, hargsEq, hrun, hrepGet, htvr⟩

/-- **Unified Unbounded Bound-Precompile Entrypoint Theorem (`Prog::main<i>`):**
Covers BOTH non-empty BigNat plans (via `BigBoundSound`) and empty plans (via
`typed_entry_backward_sound_bound` / `BoundLink.BoundSound`). -/
theorem typed_entry_backward_sound_big_bound {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P cert sched lp plan world (bindings.map Prod.fst))
    (hbc : bigCoreProgram P cert plan = true)
    (hexpOk : exportParamsOk P cert = true)
    (hBoundBig : plan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSound P cert plan world g chip)
    (hBoundEmpty : plan.isEmpty = true →
      (∀ g chip, (g, chip) ∈ bindings → BoundSound P cert world g chip) ∧
      (∀ nm args ts locs body, isUserFunSymbol nm = false →
        world.prepare nm args = .ok (ts, locs, body) →
        exprCallsSatisfy (fun c => isUserFunSymbol c = false) ts body))
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world (qualified (entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert plan (bigFast P cert) f).toBaseRep ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  cases hemp : plan.isEmpty with
  | false =>
    obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
    obtain ⟨fd, ns, _, ws, hm, hfun, hsz, _, hns, hargsEq, hrepGet, hvalsOk', hbtvrs', hcal⟩ :=
      unpack_entryBig_nonempty fc lw hemp hbc hexpOk hexp evN
    obtain ⟨k, v, hrun, hbtvr⟩ :=
      typed_backward_sound_big_bound_nonempty fc lw hemp hbc (hBoundBig hemp)
        hfun hsz hbtvrs' hvalsOk' hcal.toEvalFn
    exact ⟨ns, k, v, hns, hargsEq, hrun, hrepGet, hbtvr⟩
  | true =>
    obtain ⟨hBoundE, hClosed⟩ := hBoundEmpty hemp
    have hfok := bigCoreProgram_fastOk hbc
    have hpm := fastPtrMatch_of_bigCoreProgram_empty hbc hemp
    have hnc := natCoreProgram_of_bigCoreProgram_empty hbc hemp hexpOk
    have blw := BigLoweredWorld.toBoundLoweredWorld lw hemp hClosed
    obtain ⟨ns, k, v, hns, hargs, hrun, hrepGet, htvr⟩ :=
      typed_entry_backward_sound_bound fc blw hBoundE hnc hexp ev
    have ⟨fd, hfun, hsz⟩ : ∃ fd, P.fun? f = some fd ∧ f < P.size := by
      obtain ⟨fd, _, _, _, hfun, hsz, _, _, _, _, _⟩ := blw.toMaskWorld.hasEntry hexp
      exact ⟨fd, hfun, hsz⟩
    have hretEq := bigRetRep_empty_eq hbc hemp hfun hsz
    exact ⟨ns, k, v, hns, hargs, hrun, by rw [hretEq]; exact hrepGet,
      hretEq ▸ BTVR.ofTVR hfok hpm htvr⟩

end BoundedAndBoundBackward

/-! ## Section 3: `FirPassCompose` Bridge (Clock-Discharged & Bound-Precompile) -/

section BigFirChain

variable {F : Type} [Field F] [DecidableEq F]

/-- **Clock-discharged BigNat backward soundness through `FirChain` (internal functions):**
Given `EvalFnN` at call depth `d`, `BigPtrEqClockBudget ... (some B)`, and `d + 1 + B ≤ minFuel`,
discharges `FuelErase` with zero `hclock` hypothesis. -/
theorem typed_backward_sound_big_firChain_bounded {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {world : World F}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P4 cert sched lp bigPlan world)
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    {d B : Nat}
    (hbud : BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    {f : FunId} {fd : Fun} (hfun : P4.fun? f = some fd) (hsz : f < P4.size)
    (hplan : fuelPlan.get? f = none) (hexp : f ∈ P0.exports)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hEmpty : bigPlan.isEmpty = true → noObjBNHeap h = true ∧ noObjBNVals ws = true)
    (hbtvrs : BTVRs P4 cert bigPlan (bigFast P4 cert) h
      (paramBigReps cert bigPlan (bigFast P4 cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h')
    (hfuel : d + 1 + B ≤ minFuel) :
    ∃ k v v0, k ≤ d + 1 + B ∧ Fir.run P4 k f vs = .ok v ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep cert bigPlan (bigFast P4 cert) f) v r ∧
      evalCall P0 k f vs = .ok v0 ∧ DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f vs = .ok v ∧ evalCall P0 minFuel f vs = .ok v0 := by
  obtain ⟨k, v, hk, hrun, hbtvr⟩ :=
    typed_backward_sound_big_bounded fc lw hbc hbud hfun hsz hEmpty hbtvrs hvsOk evN
  have hkMin : k ≤ minFuel := hk.trans hfuel
  have heval4 : evalCall P4 k f vs = .ok v := by rwa [IxCC.Fir.run_eq] at hrun
  obtain ⟨v0, h0, hrel⟩ := evalCall_firChain hc hkMin hplan hexp heval4
  have hmin4 : evalCall P4 minFuel f vs = .ok v :=
    (IxCC.Fir.evalCall_agrees P4 hkMin f vs (by rw [heval4]; intro h; cases h)).trans heval4
  have hmin0 : evalCall P0 minFuel f vs = .ok v0 :=
    (IxCC.Fir.evalCall_agrees P0 hkMin f vs (by rw [h0]; intro h; cases h)).trans h0
  exact ⟨k, v, v0, hk, hrun, hbtvr, h0, hrel, by rw [IxCC.Fir.run_eq]; exact hmin4, hmin0⟩

/-- **Unconditional clock-discharged BigNat backward soundness through `FirChain` (`ptrEq`-free):**
Requires only `activePtrEqWraps P4 cert sched bigPlan = []` and `d + 1 ≤ minFuel`. -/
theorem typed_backward_sound_big_firChain_bounded_noPtrEq {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {world : World F}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P4 cert sched lp bigPlan world)
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hwraps : activePtrEqWraps P4 cert sched bigPlan = [])
    {d : Nat} {f : FunId} {fd : Fun} (hfun : P4.fun? f = some fd) (hsz : f < P4.size)
    (hplan : fuelPlan.get? f = none) (hexp : f ∈ P0.exports)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hEmpty : bigPlan.isEmpty = true → noObjBNHeap h = true ∧ noObjBNVals ws = true)
    (hbtvrs : BTVRs P4 cert bigPlan (bigFast P4 cert) h
      (paramBigReps cert bigPlan (bigFast P4 cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h')
    (hfuel : d + 1 ≤ minFuel) :
    ∃ k v v0, k ≤ d + 1 ∧ Fir.run P4 k f vs = .ok v ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep cert bigPlan (bigFast P4 cert) f) v r ∧
      evalCall P0 k f vs = .ok v0 ∧ DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f vs = .ok v ∧ evalCall P0 minFuel f vs = .ok v0 := by
  obtain ⟨k, v, v0, hk, hrun, hbtvr, h0, hrel, hmin4, hmin0⟩ :=
    typed_backward_sound_big_firChain_bounded hc fc lw hbc
      (bigPtrEqClockBudget_of_wraps_nil hwraps) hfun hsz hplan hexp hEmpty hbtvrs hvsOk evN
      (by omega)
  exact ⟨k, v, v0, by omega, hrun, hbtvr, h0, hrel, hmin4, hmin0⟩

/-- **Clock-discharged BigNat + `BigBoundSoundBounded` entrypoint backward soundness through `FirChain`:**
Composes `typed_entry_backward_sound_big_bound_bounded` directly with `FirPassCompose.evalCall_firChain`
when `d + B ≤ minFuel` (zero `hclock` hypothesis). -/
theorem typed_entry_backward_sound_big_bound_firChain_bounded {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan world (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    {d B : Nat}
    (hbud : BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P4 cert bigPlan world g chip B)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {i : Nat} {f : FunId} (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (evN : EvalFnN world d (qualified (entryName i)) args [] r h')
    (hfuel : d + B ≤ minFuel) :
    ∃ (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ d + B ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep cert bigPlan (bigFast P4 cert) f) v r ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨ns, k, v, hns, hargs, hk, hrun, hrepGet, hbtvr⟩ :=
    typed_entry_backward_sound_big_bound_bounded fc lw hbc hexpOk hbud hBound hEmpty hexp4 evN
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

/-- **Unbounded BigNat + `BigBoundSound` entrypoint backward soundness through `FirChain`:**
Composes `typed_entry_backward_sound_big_bound` with `FirPassCompose.firChain_of_run_exists`
under `hclock` (ready for post-composition with `InlineFuseDriverBridge`). -/
theorem typed_entry_backward_sound_big_bound_firChain {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan world (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hBoundBig : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSound P4 cert bigPlan world g chip)
    (hBoundEmpty : bigPlan.isEmpty = true →
      (∀ g chip, (g, chip) ∈ bindings → BoundSound P4 cert world g chip) ∧
      (∀ nm args ts locs body, isUserFunSymbol nm = false →
        world.prepare nm args = .ok (ts, locs, body) →
        exprCallsSatisfy (fun c => isUserFunSymbol c = false) ts body))
    {i : Nat} {f : FunId} (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world (qualified (entryName i)) args [] r h')
    (hclock : ∀ ns : List Nat, (∀ n ∈ ns, n < natLimit) →
      args = ns.map (fun n => .field (n : F)) →
      evalCall P4 minFuel f (ns.map fun n => .lit (.nat n)) ≠ .timeout) :
    ∃ (ns : List Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (retBigRep cert bigPlan (bigFast P4 cert) f) v r ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 := by
  obtain ⟨ns, k, v, hns, hargs, hrun, hrepGet, hbtvr⟩ :=
    typed_entry_backward_sound_big_bound fc lw hbc hexpOk hBoundBig hBoundEmpty hexp4 ev
  obtain ⟨v', v0, hmin4, hbtvr', hmin0, hrel⟩ :=
    firChain_of_run_exists hc hplan hexp0 (hclock ns hns hargs)
      (Q := fun v => BTVR P4 cert bigPlan (bigFast P4 cert) h'
        (retBigRep cert bigPlan (bigFast P4 cert) f) v r)
      ⟨k, v, hrun, hbtvr⟩
  exact ⟨ns, v', v0, hns, hargs, hmin4, hrepGet, hbtvr', hmin0, hrel⟩

/-- **Call-Depth-Relative BigNat + `BigBoundSoundRelative` Entrypoint Soundness through `FirChain`:**
Composes `typed_entry_backward_sound_big_bound_relative` with `FirPassCompose.evalCall_firChain`
under a purely arithmetic `hfuel` bound, eliminating BOTH uniform `B` (`H5`) and universal
`hclock` (`H4`). -/
theorem typed_entry_backward_sound_big_bound_firChain_relative {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan world (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    {d bindSlope bindSlack ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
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
    typed_entry_backward_sound_big_bound_relative fc lw hbc hexpOk hbud hBound hEmpty
      hexp4 hcap evN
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

end BigFirChain

/-! ## Section 4: `InlineFuseDriverBridge` Bridge for `BigNat` & `BigBoundSound` -/

section BigInlineFuse

variable {F : Type} [Field F] [DecidableEq F]

/-- Transfer `KernelPrimContracts` across any world simulation preserving non-`"Prog::"` calls. -/
theorem kernelPrimContracts_transfer {w1 w2 : World F}
    (htr : ∀ nm args h r h', isProgQName nm = false →
      EvalFn w1 nm args h r h' → EvalFn w2 nm args h r h')
    (hc : KernelPrimContracts w2) : KernelPrimContracts w1 where
  u64 := u64Contracts_transfer htr hc.u64
  u8_to_field := fun v h r h' ev =>
    hc.u8_to_field v h r h' (htr "UInt8::to_field" [v] h r h' (by decide) ev)
  u8_from_field := fun v h r h' ev =>
    hc.u8_from_field v h r h' (htr "UInt8::from_field" [v] h r h' (by decide) ev)
  u64_from_fields := fun v0 v1 v2 v3 v4 v5 v6 v7 h r h' ev =>
    hc.u64_from_fields v0 v1 v2 v3 v4 v5 v6 v7 h r h'
      (htr "UInt64::from_fields" _ h r h' (by decide) ev)
  u32_from_bytes := fun v h r h' ev =>
    hc.u32_from_bytes v h r h' (htr "UInt32::from_bytes" [v] h r h' (by decide) ev)
  u64_byte := fun b h r h' hb ev =>
    hc.u64_byte b h r h' hb (htr "KernelPrim::u64_byte" _ h r h' (by decide) ev)
  klimbs_nil := fun h r h' ev =>
    hc.klimbs_nil h r h' (htr "KernelPrim::klimbs_nil" [] h r h' (by decide) ev)
  klimbs_cons := fun l ls vw vp h r h' hw hp ev =>
    hc.klimbs_cons l ls vw vp h r h' hw hp
      (htr "KernelPrim::klimbs_cons" [vw, vp] h r h' (by decide) ev)
  klimbs_step := fun ls p h r h' hp ev =>
    hc.klimbs_step ls p h r h' hp (htr "KernelPrim::klimbs_step" [p] h r h' (by decide) ev)
  klimbs_of_u64 := fun n vw h r h' hw ev =>
    hc.klimbs_of_u64 n vw h r h' hw (htr "KernelPrim::klimbs_of_u64" [vw] h r h' (by decide) ev)
  klimbs_to_u64 := fun n px h r h' hx ev =>
    hc.klimbs_to_u64 n px h r h' hx (htr "KernelPrim::klimbs_to_u64" [px] h r h' (by decide) ev)
  klimbs_of_field := fun vx h r h' ev =>
    hc.klimbs_of_field vx h r h' (htr "KernelPrim::klimbs_of_field" [vx] h r h' (by decide) ev)
  klimbs_to_field := fun n px h r h' hx ev =>
    hc.klimbs_to_field n px h r h' hx
      (htr "KernelPrim::klimbs_to_field" [px] h r h' (by decide) ev)
  klimbs_of_u32 := fun n vw h r h' hw ev =>
    hc.klimbs_of_u32 n vw h r h' hw (htr "KernelPrim::klimbs_of_u32" [vw] h r h' (by decide) ev)
  klimbs_to_u32 := fun n px h r h' hx ev =>
    hc.klimbs_to_u32 n px h r h' hx (htr "KernelPrim::klimbs_to_u32" [px] h r h' (by decide) ev)
  klimbs_low_u64 := fun n px h r h' hx ev =>
    hc.klimbs_low_u64 n px h r h' hx (htr "KernelPrim::klimbs_low_u64" [px] h r h' (by decide) ev)
  klimbs_low_u32 := fun n px h r h' hx ev =>
    hc.klimbs_low_u32 n px h r h' hx (htr "KernelPrim::klimbs_low_u32" [px] h r h' (by decide) ev)
  klimbs_low_u16 := fun n px h r h' hx ev =>
    hc.klimbs_low_u16 n px h r h' hx (htr "KernelPrim::klimbs_low_u16" [px] h r h' (by decide) ev)
  klimbs_low_u8 := fun n px h r h' hx ev =>
    hc.klimbs_low_u8 n px h r h' hx (htr "KernelPrim::klimbs_low_u8" [px] h r h' (by decide) ev)
  nat_is_zero := fun n p h r h' hp ev =>
    hc.nat_is_zero n p h r h' hp (htr "KernelPrim::klimbs_is_zero" [p] h r h' (by decide) ev)
  nat_normalize := fun n p h r h' hp ev =>
    hc.nat_normalize n p h r h' hp (htr "KernelPrim::klimbs_normalize" [p] h r h' (by decide) ev)
  nat_succ := fun n p h r h' hp ev =>
    hc.nat_succ n p h r h' hp (htr "KernelPrim::klimbs_succ" [p] h r h' (by decide) ev)
  nat_pred := fun n p h r h' hp ev =>
    hc.nat_pred n p h r h' hp (htr "KernelPrim::klimbs_dec" [p] h r h' (by decide) ev)
  nat_add := fun a b pa pb h r h' ha hb ev =>
    hc.nat_add a b pa pb h r h' ha hb
      (htr "KernelPrim::klimbs_add" [pa, pb] h r h' (by decide) ev)
  nat_sub := fun a b pa pb h r h' ha hb ev =>
    hc.nat_sub a b pa pb h r h' ha hb
      (htr "KernelPrim::klimbs_sub" [pa, pb] h r h' (by decide) ev)
  nat_mul := fun a b pa pb h r h' ha hb ev =>
    hc.nat_mul a b pa pb h r h' ha hb
      (htr "KernelPrim::klimbs_mul" [pa, pb] h r h' (by decide) ev)
  nat_div_mod := fun a b pa pb h r h' ha hb ev =>
    hc.nat_div_mod a b pa pb h r h' ha hb
      (htr "KernelPrim::klimbs_div_mod" [pa, pb] h r h' (by decide) ev)
  nat_div := fun a b pa pb h r h' ha hb ev =>
    hc.nat_div a b pa pb h r h' ha hb
      (htr "KernelPrim::klimbs_div" [pa, pb] h r h' (by decide) ev)
  nat_mod := fun a b pa pb h r h' ha hb ev =>
    hc.nat_mod a b pa pb h r h' ha hb
      (htr "KernelPrim::klimbs_mod" [pa, pb] h r h' (by decide) ev)
  nat_gcd := fun a b pa pb h r h' ha hb ev =>
    hc.nat_gcd a b pa pb h r h' ha hb
      (htr "KernelPrim::klimbs_gcd" [pa, pb] h r h' (by decide) ev)
  nat_pow := fun a b pa pb h r h' ha hb ev =>
    hc.nat_pow a b pa pb h r h' ha hb
      (htr "KernelPrim::klimbs_pow" [pa, pb] h r h' (by decide) ev)
  nat_beq := fun a b pa pb h r h' ha hb ev =>
    hc.nat_beq a b pa pb h r h' ha hb
      (htr "KernelPrim::klimbs_beq" [pa, pb] h r h' (by decide) ev)
  nat_ble := fun a b pa pb h r h' ha hb ev =>
    hc.nat_ble a b pa pb h r h' ha hb
      (htr "KernelPrim::klimbs_le" [pa, pb] h r h' (by decide) ev)
  nat_blt := fun a b pa pb h r h' ha hb ev =>
    hc.nat_blt a b pa pb h r h' ha hb
      (htr "KernelPrim::klimbs_lt" [pa, pb] h r h' (by decide) ev)
  nat_land := fun a b pa pb h r h' ha hb ev =>
    hc.nat_land a b pa pb h r h' ha hb
      (htr "KernelPrim::klimbs_land" [pa, pb] h r h' (by decide) ev)
  nat_lor := fun a b pa pb h r h' ha hb ev =>
    hc.nat_lor a b pa pb h r h' ha hb
      (htr "KernelPrim::klimbs_lor" [pa, pb] h r h' (by decide) ev)
  nat_xor := fun a b pa pb h r h' ha hb ev =>
    hc.nat_xor a b pa pb h r h' ha hb
      (htr "KernelPrim::klimbs_xor" [pa, pb] h r h' (by decide) ev)
  nat_shl := fun a b pa pb h r h' ha hb ev =>
    hc.nat_shl a b pa pb h r h' ha hb
      (htr "KernelPrim::klimbs_shl" [pa, pb] h r h' (by decide) ev)
  nat_shr := fun a b pa pb h r h' ha hb ev =>
    hc.nat_shr a b pa pb h r h' ha hb
      (htr "KernelPrim::klimbs_shr" [pa, pb] h r h' (by decide) ev)
  int_neg := fun za va h r h' ha ev =>
    hc.int_neg za va h r h' ha (htr "KernelPrim::int_neg" [va] h r h' (by decide) ev)
  int_nat_abs := fun za va h r h' ha ev =>
    hc.int_nat_abs za va h r h' ha (htr "KernelPrim::int_nat_abs" [va] h r h' (by decide) ev)
  int_add := fun za zb va vb h r h' ha hb ev =>
    hc.int_add za zb va vb h r h' ha hb (htr "KernelPrim::int_add" [va, vb] h r h' (by decide) ev)
  int_sub := fun za zb va vb h r h' ha hb ev =>
    hc.int_sub za zb va vb h r h' ha hb (htr "KernelPrim::int_sub" [va, vb] h r h' (by decide) ev)
  int_mul := fun za zb va vb h r h' ha hb ev =>
    hc.int_mul za zb va vb h r h' ha hb (htr "KernelPrim::int_mul" [va, vb] h r h' (by decide) ev)
  int_emod := fun za zb va vb h r h' ha hb ev =>
    hc.int_emod za zb va vb h r h' ha hb
      (htr "KernelPrim::int_emod" [va, vb] h r h' (by decide) ev)
  int_ediv := fun za zb va vb h r h' ha hb ev =>
    hc.int_ediv za zb va vb h r h' ha hb
      (htr "KernelPrim::int_ediv" [va, vb] h r h' (by decide) ev)
  int_bmod := fun za nm va pm h r h' ha hm ev =>
    hc.int_bmod za nm va pm h r h' ha hm
      (htr "KernelPrim::int_bmod" [va, pm] h r h' (by decide) ev)
  int_bdiv := fun za nm va pm h r h' ha hm ev =>
    hc.int_bdiv za nm va pm h r h' ha hm
      (htr "KernelPrim::int_bdiv" [va, pm] h r h' (by decide) ev)
  int_pow := fun za ne va pe h r h' ha he ev =>
    hc.int_pow za ne va pe h r h' ha he (htr "KernelPrim::int_pow" [va, pe] h r h' (by decide) ev)
  bitvec_to_nat := fun nw nn pw pn h r h' hw hn ev =>
    hc.bitvec_to_nat nw nn pw pn h r h' hw hn
      (htr "KernelPrim::bitvec_to_nat" [pw, pn] h r h' (by decide) ev)
  bitvec_ult := fun nw nl nr pw pl pr h r h' hw hl hr ev =>
    hc.bitvec_ult nw nl nr pw pl pr h r h' hw hl hr
      (htr "KernelPrim::bitvec_ult" [pw, pl, pr] h r h' (by decide) ev)
  str_eq := fun sa sb pa pb h r h' ha hb ev =>
    hc.str_eq sa sb pa pb h r h' ha hb
      (htr "KernelPrim::bytestream_eq" [pa, pb] h r h' (by decide) ev)
  str_append := fun sa sb pa pb h r h' ha hb ev =>
    hc.str_append sa sb pa pb h r h' ha hb
      (htr "KernelPrim::bytestream_concat" [pa, pb] h r h' (by decide) ev)
  str_byte_size := fun sa pa h r h' ha ev =>
    hc.str_byte_size sa pa h r h' ha (htr "KernelPrim::bytestream_len" [pa] h r h' (by decide) ev)
  str_utf8_valid := fun bs p h r h' hp ev =>
    hc.str_utf8_valid bs p h r h' hp
      (htr "KernelPrim::utf8_validate" [p] h r h' (by decide) ev)
  str_utf8_encode := fun ch bs ptail h r h' hp ev =>
    hc.str_utf8_encode ch bs ptail h r h' hp
      (htr "KernelPrim::utf8_encode_prepend" _ h r h' (by decide) ev)
  str_last_char := fun bs p h r h' hp ev =>
    hc.str_last_char bs p h r h' hp
      (htr "KernelPrim::utf8_last_codepoint" [p] h r h' (by decide) ev)

/-- Discharge `BigLoweredWorld` for `unfusedWorld s.world fnsRun` directly from computable
checks on the pruned source `s`, without preparing a duplicate unfused source. Supports
arbitrary `boundFids` whenever `fnsRun` retains all unbound functions of `lpOrig`. -/
theorem bigLoweredWorld_unfusedWorld (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig : LoweredProgram} {plan : BigNatPlan} {boundFids : List FunId}
    (hlow : lowerProgramWithBigNat P cert sched = .ok (lpOrig, plan))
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
  refine ⟨hlow, ?_, ?_, ?_, ?_, ?_⟩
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
    (hlow : lowerProgramWithBigNat P cert sched = .ok (lpOrig, plan))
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
  refine ⟨hlow, ?_, ?_, ?_, ?_, ?_⟩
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
    {f : Lower.Fn} (hf : f ∈ fns) :
    ∃ f' ∈ (inlineAndFoldOnce fns c).1, f'.name = f.name ∧ f'.params = f.params := by
  unfold inlineAndFoldOnce
  dsimp only
  split
  · exact ⟨{ f with body := InlineFuse.simpExpr 16 [] [] [] f.body },
      List.mem_map.mpr ⟨f, hf, rfl⟩, rfl, rfl⟩
  · have hfold : ∀ (xs acc : List Lower.Fn) (c0 : Nat),
        (∀ x ∈ acc, ∃ y ∈ (xs.foldl (init := (acc, c0)) fun (a, c1) g =>
          let imapHere := (InlineFuse.buildInlineMap fns).filter fun p => p.1 != g.name
          let (inlined, c') := (InlineFuse.inlineCallsM imapHere g.body).run c1
          let folded := InlineFuse.simpExpr 32 [] [] [] inlined
          (a ++ [{ g with body := folded }], c')).1, y.name = x.name ∧ y.params = x.params) ∧
        (∀ x ∈ xs, ∃ y ∈ (xs.foldl (init := (acc, c0)) fun (a, c1) g =>
          let imapHere := (InlineFuse.buildInlineMap fns).filter fun p => p.1 != g.name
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
          let imapHere := (InlineFuse.buildInlineMap fns).filter fun p => p.1 != g.name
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
private theorem optimizeFns_preserves_sig (fns : List Lower.Fn)
    {f : Lower.Fn} (hf : f ∈ fns) :
    ∃ f' ∈ optimizeFns fns, f'.name = f.name ∧ f'.params = f.params := by
  unfold optimizeFns
  obtain ⟨f1, hf1, hn1, hp1⟩ := inlineAndFoldOnce_preserves_sig fns 0 hf
  obtain ⟨f2, hf2, hn2, hp2⟩ := inlineAndFoldOnce_preserves_sig _ _ hf1
  obtain ⟨f3, hf3, hn3, hp3⟩ := inlineAndFoldOnce_preserves_sig _ _ hf2
  exact ⟨_, List.mem_map.mpr ⟨f3, hf3, rfl⟩, by rw [hn3, hn2, hn1], by rw [hp3, hp2, hp1]⟩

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
  obtain ⟨f', hf'Opt, hf'Name, hf'Params⟩ := optimizeFns_preserves_sig lpRun.program.functions hf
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
    (hlow : lowerProgramWithBigNat P cert sched = .ok (lpOrig, plan))
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f) :
    ∃ ef ∈ lpOrig.program.functions,
      ef.name = entryName i ∧ ∀ p ∈ ef.params, isFieldOnlyTy p.2 = true := by
  cases hemp : plan.isEmpty with
  | false =>
    obtain ⟨ps⟩ := bigProgramState_of_lowered hlow hemp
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
  obtain ⟨f', hf'Opt, hf'Name, hf'Params⟩ := optimizeFns_preserves_sig lpRun.program.functions hf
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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

/-! ## Section 4b: ROM Pigeonhole Depth Bound & Bounded Heap-Cells Soundness (`H5`/`R1-3`) -/

section ROMPigeonholeAndCells

variable {F : Type}

mutual

/-- Inline constructor nesting depth of an Aiur `Value F` (counting `.construct` layers only,
not following `.ptr` hops). -/
def aiurValInlineDepth : Aiur.Value F → Nat
  | .field _ => 0
  | .ptr _ _ => 0
  | .tuple vs => aiurValListInlineDepth vs
  | .construct _ _ vs => 1 + aiurValListInlineDepth vs

/-- Maximum inline constructor depth across a list of Aiur `Value F`s. -/
def aiurValListInlineDepth : List (Aiur.Value F) → Nat
  | [] => 0
  | v :: vs => Nat.max (aiurValInlineDepth v) (aiurValListInlineDepth vs)

end

/-- Maximum inline constructor depth across all cells stored in a decoded `Aiur.ROM F`. -/
def romMaxInlineDepth (rom : Aiur.ROM F) : Nat :=
  rom.entries.foldl (fun acc p => Nat.max acc (aiurValInlineDepth p.2)) 0

/-- Pigeonhole upper bound on the `firValCtorDepth` of any heap-allocated value represented in a
valid decoded `Aiur.ROM F`: at most `rom.entries.length` distinct ROM pointer hops, each
contributing at most `romMaxInlineDepth rom` inline constructor layers. -/
def romValDepthBound (rom : Aiur.ROM F) : Nat :=
  rom.entries.length * romMaxInlineDepth rom

private theorem foldl_max_ge_init {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat), init ≤ xs.foldl (fun acc x => Nat.max acc (f x)) init
  | [], _ => Nat.le_refl _
  | _ :: xs, _ => Nat.le_trans (Nat.le_max_left _ _) (foldl_max_ge_init f xs _)

private theorem foldl_max_ge_mem {α : Type} (f : α → Nat) :
    ∀ {xs : List α} (init : Nat) {x : α}, x ∈ xs →
      f x ≤ xs.foldl (fun acc y => Nat.max acc (f y)) init
  | [], _, _, h => nomatch h
  | _ :: ys, init, x, hx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init f ys _)
    · exact foldl_max_ge_mem f _ hmem

theorem aiurValInlineDepth_le_romMaxInlineDepth {rom : Aiur.ROM F}
    {addr : F} {enc : Aiur.Value F} (hcell : (addr, enc) ∈ rom.entries) :
    aiurValInlineDepth enc ≤ romMaxInlineDepth rom :=
  foldl_max_ge_mem (fun p : F × Aiur.Value F => aiurValInlineDepth p.2) 0 hcell

private theorem nodup_subset_length_le {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  classical
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a as ih =>
    intro l₂ hnd hsub
    obtain ⟨haNot, hasNd⟩ := List.nodup_cons.mp hnd
    have haMem : a ∈ l₂ := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => haNot (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hih := ih hasNd hsub'
    have hlenErase : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem haMem]
      have hpos : 0 < l₂.length := List.length_pos_of_mem haMem
      omega
    simp only [List.length_cons]
    omega

mutual

/-- Simultaneous pointer-dereference depth `p` and constructor-nesting depth `c` along a
`Represents rom heap s v` derivation. -/
private inductive RepDepths (rom : Aiur.ROM F) (heap : Heap F) :
    SourceValue F → Aiur.Value F → Nat → Nat → Prop where
  | field {x : F} : RepDepths rom heap (.field x) (.field x) 0 0
  | tuple {ss : List (SourceValue F)} {vs : List (Aiur.Value F)} {p c : Nat}
      (items : RepDepthsList rom heap ss vs p c) :
      RepDepths rom heap (.tuple ss) (.tuple vs) p c
  | construct {e ctor : String} {ss : List (SourceValue F)} {vs : List (Aiur.Value F)} {p c : Nat}
      (items : RepDepthsList rom heap ss vs p c) :
      RepDepths rom heap (.construct e ctor ss) (.construct e ctor vs) p (c + 1)
  | ptr {loc : Nat} {stored : SourceValue F} {addr : F} {enc : Aiur.Value F} {p c : Nat}
      (source : heap[loc]? = some stored)
      (cell : (addr, enc) ∈ rom.entries)
      (contents : RepDepths rom heap stored enc p c) :
      RepDepths rom heap (.ptr stored.type loc) (.ptr enc.type addr) (p + 1) c

private inductive RepDepthsList (rom : Aiur.ROM F) (heap : Heap F) :
    List (SourceValue F) → List (Aiur.Value F) → Nat → Nat → Prop where
  | nil : RepDepthsList rom heap [] [] 0 0
  | cons {s : SourceValue F} {v : Aiur.Value F} {ss : List (SourceValue F)}
      {vs : List (Aiur.Value F)} {p₁ c₁ p₂ c₂ : Nat}
      (head : RepDepths rom heap s v p₁ c₁)
      (tail : RepDepthsList rom heap ss vs p₂ c₂) :
      RepDepthsList rom heap (s :: ss) (v :: vs) (Nat.max p₁ p₂) (Nat.max c₁ c₂)

end

private theorem RepDepths.of_represents {rom : Aiur.ROM F} {heap : Heap F}
    {s : SourceValue F} {v : Aiur.Value F} (hrep : Aiur.Represents rom heap s v) :
    ∃ p c, RepDepths rom heap s v p c := by
  induction hrep using Aiur.Represents.rec
    (motive_2 := fun ss vs _ => ∃ p c, RepDepthsList rom heap ss vs p c) with
  | field => exact ⟨0, 0, .field⟩
  | tuple _ ih => obtain ⟨p, c, h⟩ := ih; exact ⟨p, c, .tuple h⟩
  | construct _ ih => obtain ⟨p, c, h⟩ := ih; exact ⟨p, c + 1, .construct h⟩
  | ptr source cell _ ih => obtain ⟨p, c, h⟩ := ih; exact ⟨p + 1, c, .ptr source cell h⟩
  | nil => exact ⟨0, 0, .nil⟩
  | cons _ _ ih1 ih2 =>
    obtain ⟨p₁, c₁, h₁⟩ := ih1
    obtain ⟨p₂, c₂, h₂⟩ := ih2
    exact ⟨Nat.max p₁ p₂, Nat.max c₁ c₂, .cons h₁ h₂⟩

private theorem RepDepths.ptr_unique {rom : Aiur.ROM F} (valid : rom.Valid) {h₁ : Heap F} :
    ∀ {s₁ : SourceValue F} {v : Aiur.Value F} {p₁ c₁ : Nat},
      RepDepths rom h₁ s₁ v p₁ c₁ →
      ∀ {h₂ : Heap F} {s₂ : SourceValue F} {p₂ c₂ : Nat},
        RepDepths rom h₂ s₂ v p₂ c₂ → p₁ = p₂ := by
  intro _ _ _ _ hd₁
  induction hd₁ using RepDepths.rec
    (motive_2 := fun _ vs p₁ _ _ =>
      ∀ {h₂ : Heap F} {ss₂ : List (SourceValue F)} {p₂ c₂ : Nat},
        RepDepthsList rom h₂ ss₂ vs p₂ c₂ → p₁ = p₂) with
  | field =>
    intro _ _ _ _ hd₂
    generalize hv : Aiur.Value.field _ = v0 at hd₂
    cases hd₂ <;> cases hv; rfl
  | tuple _ ih =>
    intro _ _ _ _ hd₂
    generalize hv : Aiur.Value.tuple _ = v0 at hd₂
    cases hd₂ with
    | tuple h2 => cases hv; exact ih h2
    | field | construct | ptr => cases hv
  | construct _ ih =>
    intro _ _ _ _ hd₂
    generalize hv : Aiur.Value.construct _ _ _ = v0 at hd₂
    cases hd₂ with
    | construct h2 => cases hv; exact ih h2
    | field | tuple | ptr => cases hv
  | @ptr _ _ addr enc₁ _ _ _ cell₁ _ ih =>
    intro _ _ _ _ hd₂
    generalize hv : Aiur.Value.ptr enc₁.type addr = v0 at hd₂
    cases hd₂ with
    | @ptr _ _ _ enc₂ _ _ _ cell₂ contents₂ =>
      obtain ⟨hty, rfl⟩ := Aiur.Value.ptr.inj hv
      have henc : enc₁ = enc₂ := Aiur.ROM.functional valid cell₁ cell₂ hty
      subst henc
      exact congrArg (· + 1) (ih contents₂)
    | field | tuple | construct => cases hv
  | nil =>
    rename_i hd₂
    cases hd₂; rfl
  | cons _ _ ih1 ih2 =>
    rename_i hd₂
    cases hd₂ with
    | cons h1 h2 => rw [ih1 h1, ih2 h2]

private theorem RepDepths.ptr_add_seen_le {rom : Aiur.ROM F} (valid : rom.Valid) {heap : Heap F} :
    ∀ {s : SourceValue F} {v : Aiur.Value F} {p c : Nat},
      RepDepths rom heap s v p c →
      ∀ (seen : List (F × Aiur.Value F)),
        seen.Nodup →
        (∀ e ∈ seen, e ∈ rom.entries) →
        (∀ e ∈ seen, ∀ (h' : Heap F) (s' : SourceValue F) (p' c' : Nat),
          RepDepths rom h' s' e.2 p' c' → p ≤ p') →
        p + seen.length ≤ rom.entries.length := by
  intro _ _ _ _ hd
  induction hd using RepDepths.rec
    (motive_2 := fun _ _ p _ _ =>
      ∀ (seen : List (F × Aiur.Value F)),
        seen.Nodup →
        (∀ e ∈ seen, e ∈ rom.entries) →
        (∀ e ∈ seen, ∀ (h' : Heap F) (s' : SourceValue F) (p' c' : Nat),
          RepDepths rom h' s' e.2 p' c' → p ≤ p') →
        p + seen.length ≤ rom.entries.length) with
  | field =>
    intro seen hnd hsub _
    have hlen := nodup_subset_length_le hnd hsub
    omega
  | tuple _ ih => exact ih
  | construct _ ih => exact ih
  | @ptr _ stored addr enc pSub cSub _ cell contents ih =>
    intro seen hnd hsub hge
    have hNotMem : (addr, enc) ∉ seen := by
      intro hmem
      have hcontra := hge (addr, enc) hmem heap stored pSub cSub contents
      omega
    have hnd' : ((addr, enc) :: seen).Nodup := List.nodup_cons.mpr ⟨hNotMem, hnd⟩
    have hsub' : ∀ e ∈ (addr, enc) :: seen, e ∈ rom.entries := by
      intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact cell
      · exact hsub e htl
    have hge' : ∀ e ∈ (addr, enc) :: seen, ∀ (h' : Heap F) (s' : SourceValue F) (p' c' : Nat),
        RepDepths rom h' s' e.2 p' c' → pSub ≤ p' := by
      intro e he h' s' p' c' hd'
      rcases List.mem_cons.mp he with rfl | htl
      · have heq := RepDepths.ptr_unique valid contents hd'
        omega
      · have hle := hge e htl h' s' p' c' hd'
        omega
    have hih := ih ((addr, enc) :: seen) hnd' hsub' hge'
    simp only [List.length_cons] at hih
    omega
  | nil =>
    rename_i seen hnd hsub _
    have hlen := nodup_subset_length_le hnd hsub
    omega
  | @cons _ _ _ _ p₁ _ p₂ _ _ _ ih1 ih2 =>
    rename_i seen hnd hsub hge
    have h1 := ih1 seen hnd hsub (fun e he h' s' p' c' hd' =>
      Nat.le_trans (Nat.le_max_left _ _) (hge e he h' s' p' c' hd'))
    have h2 := ih2 seen hnd hsub (fun e he h' s' p' c' hd' =>
      Nat.le_trans (Nat.le_max_right _ _) (hge e he h' s' p' c' hd'))
    have hmax : Nat.max p₁ p₂ ≤ rom.entries.length - seen.length :=
      Nat.max_le.mpr ⟨by omega, by omega⟩
    have hseen : seen.length ≤ rom.entries.length := by omega
    omega

private theorem RepDepths.ctor_le_inline_add_ptr {rom : Aiur.ROM F} {heap : Heap F} :
    ∀ {s : SourceValue F} {v : Aiur.Value F} {p c : Nat},
      RepDepths rom heap s v p c →
      c ≤ aiurValInlineDepth v + p * romMaxInlineDepth rom := by
  intro _ _ _ _ hd
  induction hd using RepDepths.rec
    (motive_2 := fun _ vs p c _ =>
      c ≤ aiurValListInlineDepth vs + p * romMaxInlineDepth rom) with
  | field => exact Nat.zero_le _
  | tuple _ ih => simpa [aiurValInlineDepth] using ih
  | construct _ ih => simp only [aiurValInlineDepth]; omega
  | ptr _ cell _ ih =>
    have hcellLe := aiurValInlineDepth_le_romMaxInlineDepth cell
    simp only [aiurValInlineDepth, Nat.zero_add, Nat.add_mul, Nat.one_mul]
    omega
  | nil => exact Nat.zero_le _
  | @cons _ v _ vs p₁ _ p₂ _ _ _ ih1 ih2 =>
    simp only [aiurValListInlineDepth]
    have hl1 : aiurValInlineDepth v ≤ Nat.max (aiurValInlineDepth v) (aiurValListInlineDepth vs) :=
      Nat.le_max_left _ _
    have hl2 : aiurValListInlineDepth vs ≤ Nat.max (aiurValInlineDepth v) (aiurValListInlineDepth vs) :=
      Nat.le_max_right _ _
    have hm1 : p₁ * romMaxInlineDepth rom ≤ Nat.max p₁ p₂ * romMaxInlineDepth rom :=
      Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
    have hm2 : p₂ * romMaxInlineDepth rom ≤ Nat.max p₁ p₂ * romMaxInlineDepth rom :=
      Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
    exact Nat.max_le.mpr ⟨by omega, by omega⟩

variable [Field F] [DecidableEq F]

omit [DecidableEq F] in
private theorem BVR_firValCtorDepth_le_repCtor {P : Program} {e be : String}
    {rom : Aiur.ROM F} {H h' : Heap F} (hpref : h' <+: H) :
    ∀ {v : Fir.Val} {w : SourceValue F}, BVR P e be H v w →
      ∀ {enc : Aiur.Value F} {p c : Nat}, RepDepths rom h' w enc p c →
        firValCtorDepth v ≤ c := by
  intro _ _ hbvr
  induction hbvr using BVR.rec
    (motive_2 := fun vs ps _ =>
      ∀ {encs : List (Aiur.Value F)} {p c : Nat}, RepDepthsList rom h' ps encs p c →
        firValCtorDepthList vs ≤ c) with
  | erased | nat _ | natBig _ | str _ =>
    intro _ _ _ _; exact Nat.zero_le _
  | ctor _ _ _ _ ih =>
    intro _ _ _ hrep
    generalize hw : (Aiur.Value.construct _ _ _ : SourceValue F) = w0 at hrep
    cases hrep with
    | construct items =>
      obtain ⟨_, _, rfl⟩ := Aiur.Value.construct.inj hw
      have hle := ih items
      simp only [firValCtorDepth]
      omega
    | field | tuple | ptr => cases hw
  | nil =>
    exact Nat.zero_le _
  | cons atAddr _ _ ihHead ihTail =>
    rename_i hrep
    cases hrep with
    | cons hHead hTail =>
      generalize hw : (Aiur.Value.ptr _ _ : SourceValue F) = w0 at hHead
      cases hHead with
      | ptr source _ contents =>
        obtain ⟨_, rfl⟩ := Aiur.Value.ptr.inj hw
        have hH := Aiur.heap_get_of_prefix hpref source
        rw [atAddr, Option.some.injEq] at hH
        subst hH
        have h1 := ihHead contents
        have h2 := ihTail hTail
        simp only [firValCtorDepthList]
        exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _),
          Nat.le_trans h2 (Nat.le_max_right _ _)⟩
      | field | tuple | construct => cases hw

omit [DecidableEq F] in
private theorem BTVR_firValCtorDepth_le_repCtor {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {fast : FastRepEnv}
    {rom : Aiur.ROM F} {H h' : Heap F} (hpref : h' <+: H) :
    ∀ {br : BigRep} {v : Fir.Val} {w : SourceValue F}, BTVR P cert plan fast H br v w →
      ∀ {enc : Aiur.Value F} {p c : Nat}, RepDepths rom h' w enc p c →
        firValCtorDepth v ≤ c := by
  intro _ _ _ hbtvr
  induction hbtvr using BTVR.rec
    (motive_2 := fun _ _ _ _ vs ws _ =>
      ∀ {encs : List (Aiur.Value F)} {p c : Nat}, RepDepthsList rom h' ws encs p c →
        firValCtorDepthList vs ≤ c) with
  | bigNat _ | irr | nat _ | w8 _ | w16 _ | w32 _ | w64 _ =>
    intro _ _ _ _; exact Nat.zero_le _
  | enumVal _ _ _ _ _ =>
    intro _ _ _ hrep
    generalize hw : (Aiur.Value.construct _ _ [] : SourceValue F) = w0 at hrep
    cases hrep with
    | construct _ => simp only [firValCtorDepth, firValCtorDepthList]; omega
    | field | tuple | ptr => cases hw
  | dataVal _ _ _ _ _ _ _ _ ih =>
    intro _ _ _ hrep
    generalize hw : (Aiur.Value.construct _ _ _ : SourceValue F) = w0 at hrep
    cases hrep with
    | construct items =>
      obtain ⟨_, _, rfl⟩ := Aiur.Value.construct.inj hw
      have hle := ih items
      simp only [firValCtorDepth]
      omega
    | field | tuple | ptr => cases hw
  | dataPtrVal _ atAddr _ _ _ _ _ _ _ ih =>
    intro _ _ _ hrep
    generalize hw : (Aiur.Value.ptr _ _ : SourceValue F) = w0 at hrep
    cases hrep with
    | ptr source _ contents =>
      obtain ⟨_, rfl⟩ := Aiur.Value.ptr.inj hw
      have hH := Aiur.heap_get_of_prefix hpref source
      rw [atAddr, Option.some.injEq] at hH
      subst hH
      generalize hw2 : (Aiur.Value.construct _ _ _ : SourceValue F) = w1 at contents
      cases contents with
      | construct items =>
        obtain ⟨_, _, rfl⟩ := Aiur.Value.construct.inj hw2
        have hle := ih items
        simp only [firValCtorDepth]
        omega
      | field | tuple | ptr => cases hw2
    | field | tuple | construct => cases hw
  | obj hbvr =>
    intro _ _ _ hrep
    exact BVR_firValCtorDepth_le_repCtor hpref hbvr hrep
  | nil =>
    exact Nat.zero_le _
  | consInline _ _ _ ihHead ihTail =>
    rename_i hrep
    cases hrep with
    | cons hHead hTail =>
      have h1 := ihHead hHead
      have h2 := ihTail hTail
      simp only [firValCtorDepthList]
      exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _),
        Nat.le_trans h2 (Nat.le_max_right _ _)⟩
  | consPtr _ atAddr _ _ ihHead ihTail =>
    rename_i hrep
    cases hrep with
    | cons hHead hTail =>
      generalize hw : (Aiur.Value.ptr _ _ : SourceValue F) = w0 at hHead
      cases hHead with
      | ptr source _ contents =>
        obtain ⟨_, rfl⟩ := Aiur.Value.ptr.inj hw
        have hH := Aiur.heap_get_of_prefix hpref source
        rw [atAddr, Option.some.injEq] at hH
        subst hH
        have h1 := ihHead contents
        have h2 := ihTail hTail
        simp only [firValCtorDepthList]
        exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _),
          Nat.le_trans h2 (Nat.le_max_right _ _)⟩
      | field | tuple | construct => cases hw

omit [DecidableEq F] in
/-- **ROM Pigeonhole Bound on Constructor Depth (`btvr_firValCtorDepth_le_romValDepthBound`):**
For any pointer-boxed data type `d` (`fast.isPtrData d = true`) and any `BTVR`-related value `v`
on a ROM-realized heap (`Aiur.HeapInROM rom H`, `rom.Valid`), the Fir constructor depth of `v` is
bounded unconditionally by `romValDepthBound rom = rom.entries.length * romMaxInlineDepth rom`.
No acyclicity assumption is required: `rom.Valid` ensures pointer-dereference depth is unique per
ROM cell, so no ROM entry can repeat along any `Represents` path. -/
theorem btvr_firValCtorDepth_le_romValDepthBound {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {fast : FastRepEnv} {rom : Aiur.ROM F} {H : Heap F}
    (valid : rom.Valid) (hheap : Aiur.HeapInROM rom H)
    {d : Nat} {v : Fir.Val} {w : SourceValue F}
    (hptr : fast.isPtrData d = true)
    (hbtvr : BTVR P cert plan fast H (.base (.data d)) v w) :
    firValCtorDepth v ≤ romValDepthBound rom := by
  generalize hbr : BigRep.base (.data d) = br at hbtvr
  cases hbtvr with
  | dataVal hnoPtr =>
    cases hbr; rw [hptr] at hnoPtr; cases hnoPtr
  | @dataPtrVal _ _ _ c _ idx _ fs ws addr _ atAddr hdata hctor atIdx keyEq arityEq flLen fields =>
    cases hbr
    obtain ⟨address, encoded, hcell, hrep⟩ := hheap addr _ (Nat.zero_le addr) atAddr
    obtain ⟨p, depC, hrd⟩ := RepDepths.of_represents hrep
    have hatTake : (H.take (addr + 1))[addr]? =
        some (.construct (dataQName d) (ctorNameOf idx c.key) ws) := by
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self addr)]
      exact atAddr
    have hrdPtr : RepDepths rom (H.take (addr + 1))
        (.ptr (Aiur.Value.construct (dataQName d) (ctorNameOf idx c.key) ws : SourceValue F).type addr)
        (.ptr encoded.type address) (p + 1) depC :=
      .ptr hatTake hcell hrd
    have hptrBound : p + 1 ≤ rom.entries.length := by
      simpa using RepDepths.ptr_add_seen_le valid hrdPtr [] List.nodup_nil
        (fun _ h => nomatch h) (fun _ h => nomatch h)
    have hctorBound : depC ≤ (p + 1) * romMaxInlineDepth rom := by
      simpa [aiurValInlineDepth] using RepDepths.ctor_le_inline_add_ptr hrdPtr
    have hbtvr' : BTVR P cert plan fast H (.base (.data d)) (.ctor c fs)
        (.ptr (.enum (dataQName d)) addr) :=
      .dataPtrVal hptr atAddr hdata hctor atIdx keyEq arityEq flLen fields
    have hpref : H.take (addr + 1) <+: H := ⟨H.drop (addr + 1), List.take_append_drop (addr + 1) H⟩
    have htyEq : (Aiur.Value.construct (dataQName d) (ctorNameOf idx c.key) ws : SourceValue F).type =
        .enum (dataQName d) := by rw [Aiur.Value.type]
    have hrdPtr' : RepDepths rom (H.take (addr + 1))
        (.ptr (.enum (dataQName d)) addr)
        (.ptr encoded.type address) (p + 1) depC :=
      htyEq ▸ hrdPtr
    have hfirLe : firValCtorDepth (.ctor c fs) ≤ depC :=
      BTVR_firValCtorDepth_le_repCtor hpref hbtvr' hrdPtr'
    have hmul : (p + 1) * romMaxInlineDepth rom ≤ rom.entries.length * romMaxInlineDepth rom :=
      Nat.mul_le_mul_right _ hptrBound
    exact Nat.le_trans hfirLe (Nat.le_trans hctorBound hmul)
  | bigNat | irr | nat | w8 | w16 | w32 | w64 | enumVal | obj => cases hbr

private theorem option_rel_some_b {α β : Type} {R : α → β → Prop} {source : Option α} {target : β}
    (related : Option.Rel R source (some target)) : ∃ value, source = some value ∧ R value target := by
  cases related with
  | some relation => exact ⟨_, rfl, relation⟩

private theorem romEvalExprWith_realizeCells {rom : Aiur.ROM F} (valid : rom.Valid)
    {program : Aiur.Program F} {calls : Aiur.CallRelation F} {sourceCalls : Aiur.Generic.CallRelation F}
    (realizeCall : ∀ name targets result, calls name targets result →
      ∀ heap sources, Aiur.RepresentsArgs rom heap sources targets →
        ∃ source after, sourceCalls name sources heap source after ∧ heap <+: after ∧
          Aiur.Represents rom after source result ∧ Aiur.CellsInROM rom heap.length after)
    {locals : Aiur.Environment F} {expr : Aiur.Expr F} {target : Aiur.Value F}
    (evaluated : Aiur.ROMEvalExprWith program.enums rom calls locals expr target) :
    ∀ heap sourceLocals, Aiur.RepresentsEnv rom heap sourceLocals locals →
      ∃ source after,
        Aiur.Generic.OpenCore.EvalExpr (.ofProgram program) sourceCalls sourceLocals expr heap source after ∧
        heap <+: after ∧ Aiur.Represents rom after source target ∧ Aiur.CellsInROM rom heap.length after := by
  induction evaluated using Aiur.ROMEvalExprWith.rec
    (motive_2 := fun locals exprs targets _ => ∀ heap sourceLocals,
      Aiur.RepresentsEnv rom heap sourceLocals locals →
      ∃ sources after,
        Aiur.Generic.OpenCore.EvalArgs (.ofProgram program) sourceCalls sourceLocals exprs heap sources after ∧
        heap <+: after ∧ Aiur.RepresentsArgs rom after sources targets ∧
        Aiur.CellsInROM rom heap.length after) with
  | literal =>
    intro heap _ _
    exact ⟨_, heap, .literal, List.prefix_refl _, .field, Aiur.CellsInROM.empty heap⟩
  | var found =>
    intro heap locals related
    obtain ⟨source, lookup, related⟩ := related.lookup found
    exact ⟨source, heap, .var lookup, List.prefix_refl _, related, Aiur.CellsInROM.empty heap⟩
  | tuple _ ih =>
    intro heap locals related
    obtain ⟨sources, after, evaluated, grows, results, cells⟩ := ih heap locals related
    exact ⟨.tuple sources, after, .tuple evaluated, grows, .tuple results, cells⟩
  | construct _ ih =>
    intro heap locals related
    obtain ⟨sources, after, evaluated, grows, results, cells⟩ := ih heap locals related
    exact ⟨_, after, .construct evaluated, grows, .construct results, cells⟩
  | project _ projected ih =>
    intro heap locals related
    obtain ⟨source, after, evaluated, grows, result, cells⟩ := ih heap locals related
    obtain ⟨value, projected, result⟩ := result.project projected
    exact ⟨value, after, .project evaluated projected, grows, result, cells⟩
  | letValue _ matched _ valueIH bodyIH =>
    intro heap locals related
    obtain ⟨source, middle, valueEval, first, input, cells₁⟩ := valueIH heap locals related
    obtain ⟨bindings, matchSource, bindingRep⟩ := option_rel_some_b
      (by rw [← matched]; exact Aiur.Pattern.represents _ input)
    obtain ⟨result, after, bodyEval, second, output, cells₂⟩ :=
      bodyIH middle (bindings ++ locals) (List.rel_append bindingRep (related.mono first))
    exact ⟨result, after, .letValue valueEval matchSource bodyEval, first.trans second, output,
      cells₁.trans cells₂ second⟩
  | store _ cell ih =>
    intro heap locals related
    obtain ⟨source, middle, evaluated, grows, result, cells⟩ := ih heap locals related
    have appends : middle <+: middle ++ [source] := ⟨[source], rfl⟩
    exact ⟨.ptr source.type middle.length, middle ++ [source], .store evaluated,
      grows.trans appends, .ptr (by simp) cell (result.mono appends),
      cells.snoc cell (result.mono appends)⟩
  | load _ cell shape ih =>
    intro heap locals related
    obtain ⟨pointer, after, evaluated, grows, pointerRep, cells⟩ := ih heap locals related
    cases pointerRep with
    | ptr source stored content =>
      have same := Aiur.ROM.functional valid stored cell shape.symm
      subst_vars
      exact ⟨_, after, .load evaluated
        (by simp [Aiur.loadValue, source, pure, Except.pure, bind, Except.bind]),
        grows, content, cells⟩
  | neg _ operation ih =>
    intro heap locals related
    obtain ⟨source, after, evaluated, grows, result, cells⟩ := ih heap locals related
    obtain ⟨value, operation, result⟩ := result.neg operation
    exact ⟨value, after, .neg evaluated operation, grows, result, cells⟩
  | @hint _ _ _ _ _ _ constant typed ih =>
    intro heap sourceLocals related
    obtain ⟨_, after, keyEval, grows, _, cells⟩ := ih heap sourceLocals related
    refine ⟨constant.toValue, after, .hint keyEval typed, grows, ?_, cells⟩
    simpa only [Aiur.Constant.toValue_mapAddress] using
      (Aiur.Represents.of_pointerFree (rom := rom) (heap := after) constant.toValue
        (Aiur.Constant.toValue_pointerFree constant) (fun _ => (0 : F)))
  | assertEq _ _ operation leftIH rightIH =>
    intro heap locals related
    obtain ⟨left, middle, leftEval, first, leftRep, cells₁⟩ := leftIH heap locals related
    obtain ⟨right, after, rightEval, second, rightRep, cells₂⟩ :=
      rightIH middle locals (related.mono first)
    obtain ⟨value, operation, result⟩ := (leftRep.mono second).assertEq rightRep operation
    exact ⟨value, after, .assertEq leftEval rightEval operation, first.trans second, result,
      cells₁.trans cells₂ second⟩
  | @ptrEq _ _ target a₁ _ a₂ _ _ leftIH rightIH =>
    intro heap locals related
    obtain ⟨left, middle, leftEval, first, leftRep, cells₁⟩ := leftIH heap locals related
    obtain ⟨right, after, rightEval, second, rightRep, cells₂⟩ :=
      rightIH middle locals (related.mono first)
    have leftRepAfter := leftRep.mono second
    generalize hw₁ : Aiur.Value.ptr target a₁ = w₁ at leftRepAfter
    cases leftRepAfter with
    | field => cases hw₁
    | tuple => cases hw₁
    | construct => cases hw₁
    | @ptr l₁ s₁ _ _ h₁ cell₁ c₁ =>
      obtain ⟨hty₁, rfl⟩ := Aiur.Value.ptr.inj hw₁
      generalize hw₂ : Aiur.Value.ptr target a₂ = w₂ at rightRep
      cases rightRep with
      | field => cases hw₂
      | tuple => cases hw₂
      | construct => cases hw₂
      | @ptr l₂ s₂ _ _ h₂ cell₂ c₂ =>
        obtain ⟨hty₂, rfl⟩ := Aiur.Value.ptr.inj hw₂
        have hts₁ : s₁.type = target := c₁.type.trans hty₁.symm
        have hts₂ : s₂.type = target := c₂.type.trans hty₂.symm
        have h1 : l₁ < after.length := (List.getElem?_eq_some_iff.mp h₁).1
        have h2 : l₂ < after.length := (List.getElem?_eq_some_iff.mp h₂).1
        have hsound : decide (a₁ = a₂) = true → Aiur.HeapValueEq after (.ptr target l₁) (.ptr target l₂) := by
          intro hdec
          have haeq : a₁ = a₂ := of_decide_eq_true hdec
          subst haeq
          have hsame := Aiur.ROM.functional valid cell₁ cell₂ (hty₁.symm.trans hty₂)
          subst hsame
          exact .ptr h₁ h₂ hts₁ hts₂ (Aiur.Represents.heapValueEq valid c₁ c₂)
        have hres : (if decide (a₁ = a₂) then (1 : F) else 0) = (if a₁ = a₂ then 1 else 0) := by
          by_cases h : a₁ = a₂ <;> simp [h]
        refine ⟨.field (if decide (a₁ = a₂) then 1 else 0), after,
          .ptrEq (hts₁ ▸ leftEval) (hts₂ ▸ rightEval) h1 h2 hsound,
          first.trans second, ?_, cells₁.trans cells₂ second⟩
        rw [hres]
        exact .field
  | binary _ _ operation leftIH rightIH =>
    intro heap locals related
    obtain ⟨left, middle, leftEval, first, leftRep, cells₁⟩ := leftIH heap locals related
    obtain ⟨right, after, rightEval, second, rightRep, cells₂⟩ :=
      rightIH middle locals (related.mono first)
    obtain ⟨value, operation, result⟩ := (leftRep.mono second).binary rightRep operation
    exact ⟨value, after, .binary leftEval rightEval operation, first.trans second, result,
      cells₁.trans cells₂ second⟩
  | call _ callee argsIH =>
    intro heap locals related
    obtain ⟨args, middle, argsEval, first, argsRep, cells₁⟩ := argsIH heap locals related
    obtain ⟨value, after, callEval, second, result, cells₂⟩ :=
      realizeCall _ _ _ callee middle args argsRep
    exact ⟨value, after, .call argsEval callEval, first.trans second, result,
      cells₁.trans cells₂ second⟩
  | matchValue _ selected _ valueIH bodyIH =>
    intro heap locals related
    obtain ⟨source, middle, valueEval, first, input, cells₁⟩ := valueIH heap locals related
    obtain ⟨⟨bindings, body⟩, selectedSource, bindingRep, same⟩ := option_rel_some_b
      (by rw [← selected]; exact Aiur.selectArm_represents input _)
    dsimp at same
    subst body
    obtain ⟨result, after, bodyEval, second, output, cells₂⟩ :=
      bodyIH middle (bindings ++ locals) (List.rel_append bindingRep (related.mono first))
    exact ⟨result, after, .matchValue valueEval selectedSource bodyEval, first.trans second, output,
      cells₁.trans cells₂ second⟩
  | nil =>
    rename_i heap _ _
    exact ⟨[], heap, .nil, List.prefix_refl _, .nil, Aiur.CellsInROM.empty heap⟩
  | cons _ _ headIH tailIH =>
    rename_i heap locals related
    obtain ⟨head, middle, headEval, first, headRep, cells₁⟩ := headIH heap locals related
    obtain ⟨tail, after, tailEval, second, tailRep, cells₂⟩ :=
      tailIH middle locals (related.mono first)
    exact ⟨head :: tail, after, .cons headEval tailEval, first.trans second,
      .cons (headRep.mono second) tailRep, cells₁.trans cells₂ second⟩

private theorem romEvalCallN_realizeCells {rom : Aiur.ROM F} (valid : rom.Valid)
    {program : Aiur.Program F} :
    ∀ {d name args result}, Aiur.ROMEvalCallN rom program d name args result →
      ∀ {heap sources}, Aiur.RepresentsArgs rom heap sources args →
        ∃ source after, Aiur.Generic.OpenCore.CoreEvalFnN program d name sources heap source after ∧
          heap <+: after ∧ Aiur.Represents rom after source result ∧ Aiur.CellsInROM rom heap.length after
  | 0, _, _, _, ⟨_, _, prepared, body⟩, heap, _, related => by
    obtain ⟨locals, prepareSource, environment⟩ := Aiur.prepareCall_represents related prepared
    obtain ⟨source, after, evaluated, grows, output, cells⟩ :=
      romEvalExprWith_realizeCells valid (fun _ _ _ h => False.elim h) body heap locals environment
    exact ⟨source, after, ⟨locals, _, prepareSource, evaluated⟩, grows, output, cells⟩
  | d + 1, _, _, _, ⟨_, _, prepared, body⟩, heap, _, related => by
    obtain ⟨locals, prepareSource, environment⟩ := Aiur.prepareCall_represents related prepared
    obtain ⟨source, after, evaluated, grows, output, cells⟩ :=
      romEvalExprWith_realizeCells (calls := Aiur.ROMEvalCallN rom program d)
        (sourceCalls := Aiur.Generic.OpenCore.CoreEvalFnN program d) valid
        (fun _ _ _ h _ _ hr => romEvalCallN_realizeCells valid h hr)
        body heap locals environment
    exact ⟨source, after, ⟨locals, _, prepareSource, evaluated⟩, grows, output, cells⟩

private theorem genericArtifact_heap_sound_of_romEvalCallN_cells
    {source : Generic.Source F} {entries : List String}
    {prepared : Generic.Specialized source entries}
    (compiled : Aiur.Optimized.GenericArtifact prepared) {name : String} (selected : name ∈ entries)
    {rom : Aiur.WireROM F} (valid : rom.Valid) {bound : Nat}
    {args : List (SourceValue F)} {result : Aiur.Value F}
    (evaluated : Aiur.ROMEvalCallN (rom.decode prepared.program.enums) compiled.inlined.program
      bound name (Aiur.entryValues args) result) :
    ∃ value heap,
      Aiur.Generic.OpenSource.EvalFnBounded source.world
        (bound * (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth)
        name args [] value heap ∧
      Aiur.Represents (rom.decode prepared.program.enums) heap value result ∧
      Aiur.HeapInROM (rom.decode prepared.program.enums) heap := by
  have entry := (compiled.inlined.valid.2.2 name selected).2
  have free : ∀ value ∈ args, value.pointerFree = true := by
    intro value member
    have formed := evaluated.toROMEvalCall.publicArguments entry (value.mapAddress (fun _ => 0))
      (List.mem_map.mpr ⟨value, member, rfl⟩)
    exact Aiur.Value.pointerFree_of_type (by simpa using formed.1) (by simpa using formed.2)
  have relatedArgs : Aiur.RepresentsArgs (rom.decode prepared.program.enums) [] args (Aiur.entryValues args) := by
    apply List.forall₂_map_right_iff.mpr
    exact List.forall₂_same.mpr (fun value member => Aiur.Represents.of_pointerFree value (free value member) _)
  obtain ⟨value, heap, coreEval, _, related, cells⟩ :=
    romEvalCallN_realizeCells (Aiur.WireROM.decode_valid valid) evaluated relatedArgs
  exact ⟨value, heap,
    prepared.native_entry_sound_bounded selected (compiled.inlined.entry_sound_bounded selected coreEval),
    related, cells⟩

/-- Decoded trace ROM associated with a compiled `ModulesArtifact` and raw `WidthROM`. -/
def decodedTraceROM {moduleProg : Aiur.Modules.Program F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared) (rom : Aiur.WidthROM F) : Aiur.ROM F :=
  (Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode compiled.specialized.program.enums

/-- Call-depth bound delivered by `Depth.Certified` (no exempt SCCs) on a trace with `numRows` rows. -/
def certifiedCircuitDepth {moduleProg : Aiur.Modules.Program F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared) (numRows : Nat) : Nat :=
  numRows * (compiled.circuit.inlined.maxExpandDepth + 1) + compiled.circuit.inlined.maxExpandDepth

/-- Call-depth bound delivered by `Physical.Prepared.DepthCertified` (with exempt SCCs) on a trace
with `numRows` rows. -/
def groupedCircuitDepth {moduleProg : Aiur.Modules.Program F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared) (numRows : Nat) : Nat :=
  (numRows * compiled.circuit.inlined.program.functions.length) *
      (compiled.circuit.inlined.maxExpandDepth + 1) +
    compiled.circuit.inlined.maxExpandDepth

/-- Call-depth-bounded module-level heap soundness for `Depth.Certified` ALSO returning
`Aiur.HeapInROM (decodedTraceROM compiled rom) heap` and `(decodedTraceROM compiled rom).Valid`. -/
theorem prepared_depth_grouped_activated_heap_sound_certified_bounded_cells
    {moduleProg : Aiur.Modules.Program F} {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg) (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config} (certified : Aiur.Optimized.Depth.Certified cfg physical.system)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap,
      Aiur.Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        (certifiedCircuitDepth compiled rows.length) entry.resolved.name args [] value heap ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      Aiur.HeapInROM (decodedTraceROM compiled rom) heap ∧
      (decodedTraceROM compiled rom).Valid := by
  have hmem := Aiur.Modules.Prepared.entry_mem selected
  have hwireValid : (Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).Valid :=
    rom.toWireROM_valid valid _ _
  have hderPhys : Aiur.Circuit.DerivesBounded physical.system (Aiur.Circuit.Erasure.rawROM rom)
      rows.length (Aiur.Circuit.Erasure.message compiled.circuit.system
        ⟨entry.resolved.name, wires, output⟩) :=
    rooted ▸ Aiur.Optimized.Depth.plan_checkMemo_sound_bounded certified groupPlan activated
      bound characteristic checked outside
  have hderArt := physical.derives_bounded_backward
    (by simpa only [compiled.circuit.valid.entries_eq] using hmem) signed hderPhys
  have hderOrig := compiled.circuit.artifact.dedup_derives_bounded_backward
    (by simpa only [compiled.circuit.valid.entries_eq] using hmem) hderArt
  have hentry : Aiur.checkEntry compiled.circuit.inlined.program entry.resolved.name = .ok () :=
    (compiled.circuit.inlined.valid.2.2 entry.resolved.name hmem).2
  have hmodel := compiled.circuit.valid.semanticModel
  have publicArgs := hmodel.publicArguments
    (message := ⟨entry.resolved.name, wires, output⟩) hentry hderOrig.toDerives
  have encodedFree : ∀ value ∈ Aiur.entryValues args, value.pointerFree = true := by
    intro value member
    have typeMember : value.type ∈ wires.map Aiur.WireValue.type := by
      rw [← arguments.types]
      exact List.mem_map.mpr ⟨value, member, rfl⟩
    obtain ⟨wire, wireMember, same⟩ := List.mem_map.mp typeMember
    exact Aiur.Value.pointerFree_of_type (same ▸ publicArgs wire wireMember)
      (arguments.wellFormed value member)
  have trusted : ∀ value ∈ Aiur.entryValues args,
      ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.circuit.inlined.program.enums).Provenance value :=
    fun value member => .of_pointerFree value (encodedFree value member)
  have hromEval := hmodel.sound_encoded_bounded hwireValid hderOrig arguments decoded trusted
  obtain ⟨value, heap, heval, hrep, hcells⟩ :=
    genericArtifact_heap_sound_of_romEvalCallN_cells compiled.circuit hmem hwireValid hromEval
  exact ⟨value, heap, heval, hrep, hcells, Aiur.WireROM.decode_valid hwireValid⟩

/-- Call-depth-bounded module-level heap soundness for `Physical.Prepared.DepthCertified` (with
exempt SCCs) ALSO returning `Aiur.HeapInROM (decodedTraceROM compiled rom) heap` and
`(decodedTraceROM compiled rom).Valid`. -/
theorem prepared_depth_grouped_activated_heap_sound_bounded_cells
    {moduleProg : Aiur.Modules.Program F} {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg) (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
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
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap,
      Aiur.Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        (groupedCircuitDepth compiled rows.length) entry.resolved.name args [] value heap ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      Aiur.HeapInROM (decodedTraceROM compiled rom) heap ∧
      (decodedTraceROM compiled rom).Valid := by
  have hmem := Aiur.Modules.Prepared.entry_mem selected
  have hwireValid : (Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).Valid :=
    rom.toWireROM_valid valid _ _
  have hromEval := physical.depth_checkMemo_sound_bounded compiled.circuit certified bits
    groupPlan activated hmem valid signed rooted outside bound characteristic checked
    arguments decoded
  obtain ⟨value, heap, heval, hrep, hcells⟩ :=
    genericArtifact_heap_sound_of_romEvalCallN_cells compiled.circuit hmem hwireValid hromEval
  exact ⟨value, heap, heval, hrep, hcells, Aiur.WireROM.decode_valid hwireValid⟩

end ROMPigeonholeAndCells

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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
