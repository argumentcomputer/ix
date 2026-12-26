import IxCCAiur.BigNatWholeProof
import IxCCAiur.FirPassComposeDefs
import IxCCAiur.BoundSound

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatChainBridge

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
open IxCC.AiurBackend.InlineFuseProof (isProgQName qualified_inj)
open IxCC.AiurBackend.InlineFuseDriverBridge (u64Contracts_transfer exprCallsSatisfy)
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
  ⟨lw.lowered.elim fun _ hlowE =>
     ⟨_, BigNatProof.lowerProgramWithBigNat_lowered_of_planEmpty hlowE hEmpty⟩,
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


section KernelPrimTransfer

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


end KernelPrimTransfer

end IxCC.AiurBackend.BigNatChainBridge
