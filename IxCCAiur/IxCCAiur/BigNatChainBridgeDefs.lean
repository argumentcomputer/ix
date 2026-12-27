import IxCCAiur.BigNatWholeCore
import IxCCAiur.BoundSoundDefs
import IxCCAiur.WorldMask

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
  (TVR TVRs DemandLe TStateLe TypedLoweredWorld ClockBound
   isNatCoreRep exportParamsOk coreProgram natCoreProgram natCoreProgram_coreProgram
   isCleanNoU32 isCleanNoU32List isPlainExpr_of_isCleanNoU32 isPeepholeU32Name
   evalExprN_call1_inv dummyEnc typedLowerProgram_inv)
open IxCC.AiurBackend.KernelPrimSpec (KernelPrimContracts checkKernelPrimWorld)
open IxCC.AiurBackend.BigNatLower
open IxCC.AiurBackend.BigNatWholeProof
open IxCC.AiurBackend.InlineFuseProof (isProgQName qualified_inj)
open IxCC.AiurBackend.InlineFuseDriverBridge (u64Contracts_transfer exprCallsSatisfy)
open IxCC.AiurBackend.BoundLink
  (funParamReps funRetRep ChipSpec BoundSound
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
