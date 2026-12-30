import IxCCAiur.CodecBytesBoundBytes
import IxCCAiur.CodecBytesBoundCodec
import IxCCAiur.CodecBytesBoundContainer
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace IxCC.AiurBackend.CodecBytesBoundSound

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.Key (CtorKey)
open IxCC.AiurBackend.Lower
  (natLimit qualified qualifyName qualifyPat qualifyExpr qualifyExprF
   hasDoubleColon hasDoubleColon_false_of_no_colon natDigits
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF ctorNameOf)
open IxCC.AiurBackend.Gadgets
  (FieldCompatible WorldHasFn
   evalFn_plain_inv evalExpr_var_inv evalExpr_literal_inv evalExpr_index_inv
   evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_let_bind_inv evalExpr_let_tuple2_inv)
open IxCC.AiurBackend.Backward
  (EvalFnN evalFnN_plain_inv evalExprN_var_inv evalExprN_load_inv evalExprN_store_inv)
open IxCC.AiurBackend.KernelPrimSpec (evalExprN_call1_inv evalExprN_match_inv)
open IxCC.AiurBackend.Blake3Spec
  (bv byteStreamEnum evalExpr_load_inv evalExpr_store_inv evalExpr_match_inv
   evalExpr_match_lit_wild_inv evalExpr_call5_inv selectArm_cons_inv)
open IxCC.AiurBackend.TypedRep
  (Rep repOf scanFeatures dataName dataQName enumQName dataIsPtr dataFieldNeedsPtr)
open IxCC.AiurBackend.TypedBackward
  (TVR TVRs TVRDataFields TVRDataNode
   TVR_nat_inv TVR_w8_inv TVR_data_noPtr_inv TVR_data_ptr_inv)
open IxCC.AiurBackend.BoundLink
  (funParamReps funRetRep ChipSpec BoundSound BoundSound.ofChipAndBody
   DigestWordsLayout firDigestWords TVR_firDigestWords_unboxed TVR_firDigestWords_boxed)
open IxCC.AiurBackend.WitnessIO (ByteStreamRel DataByteListRel)
open IxCC.AiurBackend.BytesPrimSpec
  (BytesPrimContracts checkBytesPrimWorld digestWordsVal
   words8ToDigest64 words32ToBlock128 digest64LoWords digest64HiWords)
open IxCC.AiurBackend.CodecPrimSpec
  (CodecPrimBaseContracts CodecPrimContracts checkCodecPrimWorld
   checkCodecPrimBaseTables checkCodecPrimBaseFns codecPrimBaseContracts_of_check
   split56 u64Limit decodeTagN0 decodeTagN2 decodeTagN4 decodeU64LE decodeAddr32
   takeBytesSlice skipBytesN encodeU32LE encodeTagN0 encodeTagN4)
open IxCC.AiurBackend.CodecPrimLink
  (MonoByteListDesc codecDataByteListToStreamName codecStreamToDataByteListName
   codecDataByteListToStreamBody codecStreamToDataByteListBody
   eval_codecStreamToDataByteList_sound)
open IxCC.AiurBackend.ContainerPrimSpec
  (ContainerPrimContracts checkContainerPrimWorld
   AddrRefRel addressOfWords8 RadixMap RepRadixMap
   radixNodeEnum addrBucketEnum genericFnSym)

open private OptionOutLayout.eval_wrapExpr_arm_inv from IxCCAiur.CodecBytesBoundContainer

/-! ## Section 5: Standard Axiom Fences -/

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.bytesPrim_digest_words_eq_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bytesPrim_digest_words_eq_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.bytesPrim_byte_crumbs4_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bytesPrim_byte_crumbs4_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.bytesPrim_blake3_hash_leaf33_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bytesPrim_blake3_hash_leaf33_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.bytesPrim_blake3_hash_node65_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bytesPrim_blake3_hash_node65_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.bytesPrim_blake3_hash_proj_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bytesPrim_blake3_hash_proj_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.codecPrim_read_tag0_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrim_read_tag0_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.codecPrim_read_tag4_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrim_read_tag4_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.codecPrim_read_addr32_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrim_read_addr32_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.codecPrim_read_bytes_slice_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrim_read_bytes_slice_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.codecPrim_write_tag4_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrim_write_tag4_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.containerPrim_addr_insert_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms containerPrim_addr_insert_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.containerPrim_addr_find_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms containerPrim_addr_find_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.containerPrim_addr_find_or_zero_boundSound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms containerPrim_addr_find_or_zero_boundSound_of_check

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.eval_codecDataByteListToStream_of_TVR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_codecDataByteListToStream_of_TVR

/-! ## Section 6: Call-Relative `BigBoundCallRel` Bridges (`H5` / `H7` / `C3-2`) -/

section BigNatCallRelativeBridges

open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof
  (bigFast BTVR BTVRs paramBigReps retBigRep BigBoundHook)
open IxCC.AiurBackend.TypedBackward (ClockBound dummyEnc)
open IxCC.Fir.Shape (ValsOk)
open IxCC.AiurBackend.Lower (funName)
open IxCC.AiurBackend.KernelPrimSpec
  (RepLimbs RepLimbsC RepSignedNat KernelPrimIxCKContracts checkKernelPrimWorld)

variable {F : Type} [Field F] [DecidableEq F]

/-- Slot conversion bridge relating `BigNatWholeProof.BTVR`/`BTVRs` to `TypedBackward.TVR`/`TVRs`
for a single function `g` under a (possibly non-empty) `BigNatPlan`. Discharged automatically
whenever `g`'s parameter and return slots are un-upgraded `.base _` representations. -/
structure BigSlotBridge (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (g : FunId) : Prop where
  params_to_tvr : ∀ fd, P.fun? g = some fd →
    ∀ (h : Heap F) (vs : List IxCC.Fir.Val) (ws : List (SourceValue F)),
      BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws →
      TVRs P cert (scanFeatures P) h (funParamReps P cert g fd) vs ws
  ret_to_btvr : ∀ (h : Heap F) (v : IxCC.Fir.Val) (r : SourceValue F),
    TVR P cert (scanFeatures P) h (funRetRep P cert g) v r →
    BTVR P cert plan (bigFast P cert) h (retBigRep cert plan (bigFast P cert) g) v r

/-- Call-depth-relative BigNat binding soundness (`BigBoundCallRel`):
connects `BigNatWholeProof.BTVR`/`BTVRs` and `EvalFnN world d'` directly to `Fir.evalCall P k g vs = .ok v`
with Fir clock `k ≤ budget d'` (supporting both constant-time `budget d' = B` and recursive
`budget d' = (slope + 1) * (d' + 1) + slack`, closing `H5` / `C3-5`). -/
def BigBoundCallRel (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (world : World F)
    (g : FunId) (chip : String) (budget : Nat → Nat) : Prop :=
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
      firSpec d' vs v → ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g vs = .ok v) ∧
    (∀ (d' : Nat) (ws : List (SourceValue F)) (h : Heap F) (r : SourceValue F) (h' : Heap F),
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h')

/-- Lift a depth-independent `BoundLink.ChipSpec` (for O(1) non-recursive chips) into
`BigBoundCallRel` over an arbitrary `BigNatPlan`. For recursive chips, prefer the depth-indexed
`*_bigBoundSoundRelative` theorems in Section 8, which expose `EvalFnN`-derived input bounds
inside `hBody`. -/
theorem BigBoundCallRel.ofChipSpec {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {budget : Nat → Nat}
    {firSpec : List IxCC.Fir.Val → IxCC.Fir.Val → Prop}
    (hchip : ChipSpec P cert world g chip firSpec)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hbody : ∀ d' vs v, firSpec vs v → ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g vs = .ok v)
    (hred : ∀ d' ws h r h',
      EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundCallRel P cert plan world g chip budget :=
  ⟨fun _ => firSpec,
   fun fd hfun _ vs ws h r h' hbtvrs hvsOk evN => by
     obtain ⟨v, hsp, htvr⟩ :=
       hchip.chip_spec fd hfun vs ws h r h' (hslots.params_to_tvr fd hfun h vs ws hbtvrs) hvsOk evN.toEvalFn
     exact ⟨v, hsp, hslots.ret_to_btvr h' v r htvr⟩,
   hbody, hred⟩

/-- Lift any `BoundLink.BoundSoundCallRel` into `BigBoundCallRel` via `BigSlotBridge`. -/
theorem BigBoundCallRel.ofBoundSoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {budget : Nat → Nat}
    (hb : BoundLink.BoundSoundCallRel P cert world g chip budget)
    (hslots : BigSlotBridge (F := F) P cert plan g) :
    BigBoundCallRel P cert plan world g chip budget := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := hb
  exact ⟨firSpec,
    fun fd hfun d' vs ws h r h' hbtvrs hvsOk evN => by
      obtain ⟨v, hsp, htvr⟩ :=
        hchip fd hfun d' vs ws h r h' (hslots.params_to_tvr fd hfun h vs ws hbtvrs) hvsOk evN
      exact ⟨v, hsp, hslots.ret_to_btvr h' v r htvr⟩,
    hbody, hred⟩

/-- Monotonicity of `BigBoundCallRel` under pointwise larger call-depth budgets. -/
theorem BigBoundCallRel.mono_budget {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {b₁ b₂ : Nat → Nat}
    (hle : ∀ d, b₁ d ≤ b₂ d)
    (hb : BigBoundCallRel P cert plan world g chip b₁) :
    BigBoundCallRel P cert plan world g chip b₂ := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := hb
  refine ⟨firSpec, hchip, fun d' vs v hs => ?_, hred⟩
  obtain ⟨k, hk, hcall⟩ := hbody d' vs v hs
  exact ⟨k, hk.trans (hle d'), hcall⟩

/-- Soundness step for `BigBoundCallRel`: any `EvalFnN world d'` call to `Prog::f<g>` simulates
`Fir.evalCall P k g vs = .ok v` with `k ≤ budget d'`. -/
theorem BigBoundCallRel.evalFnN_sound {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {budget : Nat → Nat}
    (hmono : ∀ d₁ d₂, d₁ ≤ d₂ → budget d₁ ≤ budget d₂)
    (hb : BigBoundCallRel P cert plan world g chip budget)
    {fd : Fun} (hfun : P.fun? g = some fd)
    {d' : Nat} {vs : List IxCC.Fir.Val} {ws : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F}
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn g).params vs)
    (evN : EvalFnN world d' (qualified (funName g)) ws h r h') :
    ∃ k v, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r := by
  obtain ⟨_, hchip, hbody, hred⟩ := hb
  obtain ⟨d'', hd'', evChip⟩ := hred d' ws h r h' evN
  obtain ⟨v, hspec, hbtvr⟩ := hchip fd hfun d'' vs ws h r h' hbtvrs hvsOk evChip
  obtain ⟨k, hk, hcall⟩ := hbody d'' vs v hspec
  exact ⟨k, v, hk.trans (hmono d'' d' hd''), hcall, hbtvr⟩

/-- Assemble `BigNatWholeProof.BigBoundHook P cert plan world (bindings.map Prod.fst) (some (slope, slack))`
directly from a per-binding list of `BigBoundCallRel` proofs with call-relative budget
`(slope + 1) * (d' + 1) + slack`. -/
theorem bigBoundHook_of_callRel_list {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {bindings : List (FunId × String)} {slope slack : Nat}
    (hAll : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundCallRel P cert plan world g chip (fun d' => (slope + 1) * (d' + 1) + slack)) :
    BigBoundHook P cert plan world (bindings.map Prod.fst) (some (slope, slack)) := by
  intro f hf fd hfun _ d' vs ws h r h' hbtvrs hvsOk evN
  obtain ⟨⟨g, chip⟩, hmem, rfl⟩ := List.mem_map.mp hf
  exact (hAll g chip hmem).evalFnN_sound
    (fun _ _ hle => Nat.add_le_add_right (Nat.mul_le_mul_left (slope + 1) (Nat.add_le_add_right hle 1)) slack)
    hfun hbtvrs hvsOk evN

/-- Assemble `BigNatWholeProof.BigBoundHook` in unbounded mode (`oB = none`) from arbitrary
per-binding `BigBoundCallRel` proofs with any monotone budget function `budget g`. -/
theorem bigBoundHook_none_of_callRel_list {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {bindings : List (FunId × String)} {budget : FunId → Nat → Nat}
    (hmono : ∀ g d₁ d₂, d₁ ≤ d₂ → budget g d₁ ≤ budget g d₂)
    (hAll : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundCallRel P cert plan world g chip (budget g)) :
    BigBoundHook P cert plan world (bindings.map Prod.fst) none := by
  intro f hf fd hfun _ d' vs ws h r h' hbtvrs hvsOk evN
  obtain ⟨⟨g, chip⟩, hmem, rfl⟩ := List.mem_map.mp hf
  obtain ⟨k, v, _, hcall, hbtvr⟩ :=
    (hAll g chip hmem).evalFnN_sound (hmono g) hfun hbtvrs hvsOk evN
  exact ⟨k, v, trivial, hcall, hbtvr⟩

/-! ### Section 6.1: Call-Relative BigNat Lifting for ALL 23 Existing `BytesPrim` / `Blake3` / `CodecPrim` / `ContainerPrim` Templates -/

/-- `BigBoundCallRel` for `ixvm.bytes.digest_words_eq` (`BytesPrim::digest_words_eq`). -/
theorem bytesPrim_digest_words_eq_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip aNm bNm : String} {budget : Nat → Nat} {rBool : Rep}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (LBool : BoolOutLayout P cert rBool)
    (hab : aNm ≠ bNm)
    (hbFresh : bNm ∉ (List.range 8).map fun i => s!"_bp_{"a"}_{i}")
    (hwf : WorldHasFn world chip [aNm, bNm]
      (bytesDigestWordsEqBody (F := F) LBool dIn (ctorNameOf idx cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) aNm bNm))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, .data dIn])
    (hRet : funRetRep P cert g = rBool)
    (hBody : ∀ d' (cA cB : CtorInfo) (nsA nsB : List Nat),
      cA.key = cIn.key → cB.key = cIn.key → nsA.length = 8 → nsB.length = 8 →
      (∀ x ∈ nsA, x < min b natLimit) → (∀ x ∈ nsB, x < min b natLimit) →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [firDigestWordsNat cA nsA, firDigestWordsNat cB nsB] =
          .ok (LBool.firBool (decide (nsA = nsB))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundCallRel P cert plan world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_digest_words_eq_chipSpec fc hbp
      hlay LBool hab hbFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨cA, cB, nsA, nsB, hkA, hkB, hlenA, hlenB, hltA, hltB, hvs, hv⟩ => by
      subst hvs; subst hv; exact hBody d' cA cB nsA nsB hkA hkB hlenA hlenB hltA hltB)
    hRed

/-- `BigBoundCallRel` for `ixvm.bytes.byte_crumbs4` (`BytesPrim::byte_crumbs4`). -/
theorem bytesPrim_byte_crumbs4_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip argNm : String} {budget : Nat → Nat} {rIn : Rep}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : QuadFieldLayout P cert dOut cOut idx entry b)
    (hIn : rIn = .w8 ∨ ∃ bIn, rIn = .nat bIn)
    (hwf : WorldHasFn world chip [argNm]
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::byte_crumbs4" (some []) [.var argNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat), n < 256 →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [.lit (.nat n)] =
          .ok (firQuad4 cOut (n % 4) ((n / 4) % 4) ((n / 16) % 4) ((n / 64) % 4)))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundCallRel P cert plan world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_byte_crumbs4_chipSpec fc hbp
      hlay hIn hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨n, hn, hvs, hv⟩ => by subst hvs; subst hv; exact hBody d' n hn)
    hRed

/-- `BigBoundCallRel` for `ixvm.bytes.digest_to_stream` (`BytesPrim::digest_to_stream`). -/
theorem bytesPrim_digest_to_stream_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip argNm : String} {budget : Nat → Nat} {rOut : Rep}
    {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hwf : WorldHasFn s.world chip [argNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var argNm) fun ed =>
        .call "BytesPrim::digest_to_stream" (some []) [ed]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ d' (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
          .ok (sOut.firOut (Blake3.Pure.cvBytes ws).toList))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_digest_to_stream_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hlay sOut hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨c', ws, hk, hvs, hv⟩ => by subst hvs; subst hv; exact hBody d' c' ws hk)
    hRed

/-- `BigBoundCallRel` for `ixvm.bytes.prepend_digest` (`BytesPrim::prepend_digest`). -/
theorem bytesPrim_prepend_digest_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip dNm tNm : String} {budget : Nat → Nat}
    {rTail rOut : Rep} {dIn idx b : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sIn : StreamInBridge P cert s.world rTail)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hdt : dNm ≠ tNm)
    (htFresh : tNm ∉ (List.range 8).map fun i => s!"_bp_{"d"}_{i}")
    (hwf : WorldHasFn s.world chip [dNm, tNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
        .call "BytesPrim::prepend_digest" (some []) [ed, sIn.unwrapExpr tNm]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, rTail])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ d' (c' : CtorInfo) (ws : Vector UInt32 8) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      c'.key = cIn.key → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat), vTail] =
          .ok (sOut.firOut ((Blake3.Pure.cvBytes ws).toList ++ tailBs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_prepend_digest_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hlay sIn sOut hdt htFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨c', ws, vT, tailBs, hk, hfb, hvs, hv⟩ => by
      subst hvs; subst hv; exact hBody d' c' ws vT tailBs hk hfb)
    hRed

/-- `BigBoundCallRel` for `blake3.hash_leaf33` (`BytesPrim::blake3_hash_leaf33`). -/
theorem bytesPrim_blake3_hash_leaf33_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip dNm : String} {budget : Nat → Nat}
    {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hwf : WorldHasFn world chip [dNm]
      (unpackDigestWordsBody dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
          .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundCallRel P cert plan world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_blake3_hash_leaf33_chipSpec fc hbp
      hIn hOut hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨c', ws, hk, hvs, hv, _⟩ => by subst hvs; subst hv; exact hBody d' c' ws hk)
    hRed

/-- `BigBoundCallRel` for `blake3.hash_node65` (`BytesPrim::blake3_hash_node65`). -/
theorem bytesPrim_blake3_hash_node65_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip lNm rNm : String} {budget : Nat → Nat}
    {dL idxL bL dR idxR bR dOut idxOut bOut : Nat}
    {cL cR cOut : CtorInfo} {eL eR eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hL : DigestWordsInLayout P cert dL cL idxL eL bL)
    (hR : DigestWordsInLayout P cert dR cR idxR eR bR)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hlr : lNm ≠ rNm)
    (hrFresh : rNm ∉ (List.range 8).map fun i => s!"_bp_{"l"}_{i}")
    (hwf : WorldHasFn world chip [lNm, rNm]
      (unpackDigestWordsBody dL (ctorNameOf idxL cL.key)
        (dataIsPtr P cert (scanFeatures P) dL) "l" (.var lNm) fun el =>
       unpackDigestWordsBody dR (ctorNameOf idxR cR.key)
        (dataIsPtr P cert (scanFeatures P) dR) "r" (.var rNm) fun er =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dL, .data dR])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (cL' cR' : CtorInfo) (wsL wsR : Vector UInt32 8),
      cL'.key = cL.key → cR'.key = cR.key →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g
          [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
           firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)] =
          .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel
            ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundCallRel P cert plan world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_blake3_hash_node65_chipSpec fc hbp
      hL hR hOut hlr hrFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨cL', cR', wsL, wsR, hkL, hkR, hvs, hv, _⟩ => by
      subst hvs; subst hv; exact hBody d' cL' cR' wsL wsR hkL hkR)
    hRed

/-- `BigBoundCallRel` for `blake3.hash_proj` (`BytesPrim::blake3_hash_proj`). -/
theorem bytesPrim_blake3_hash_proj_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip tbNm iNm hcNm cNm bNm : String} {budget : Nat → Nat}
    {rTb rI rHc rC : Rep}
    {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hRepTb : rTb = .w8 ∨ ∃ b0, rTb = .nat b0)
    (hRepI : rI = .w8 ∨ ∃ b0, rI = .nat b0)
    (hRepHc : ∃ b0, rHc = .nat b0)
    (hRepC : rC = .w8 ∨ ∃ b0, rC = .nat b0)
    (hNodup : [tbNm, iNm, hcNm, cNm, bNm].Nodup)
    (hFresh : ∀ x ∈ [tbNm, iNm, hcNm, cNm], x ∉ (List.range 8).map fun i => s!"_bp_{"b"}_{i}")
    (hwf : WorldHasFn s.world chip [tbNm, iNm, hcNm, cNm, bNm]
      (unpackDigestWordsBody dIn (ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "b" (.var bNm) fun eb =>
       packDigestWordsBody dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_proj" (some [])
          [.var tbNm, .var iNm, .var hcNm, .var cNm, eb])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rTb, rI, rHc, rC, .data dIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (tb ib cb : UInt8) (hasCidx : Bool) (c' : CtorInfo) (ws : Vector UInt32 8),
      c'.key = cIn.key →
      let bs := if hasCidx
        then tb :: ib :: cb :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
        else tb :: ib :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g
          [.lit (.nat tb.toNat), .lit (.nat ib.toNat),
           .lit (.nat (if hasCidx then 1 else 0)), .lit (.nat cb.toNat),
           firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
          .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_blake3_hash_proj_chipSpec fc (BytesPrimContracts.ofCheck fc hchk)
      hIn hOut hRepTb hRepI hRepHc hRepC hNodup hFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨tb, ib, cb, hasCidx, c', ws, hk, hvs, hv, _⟩ => by
      subst hvs; subst hv; exact hBody d' tb ib cb hasCidx c' ws hk)
    hRed

/-- `BigBoundCallRel` for `ixvm.bytes.pack16_mod` (`BytesPrim::pack_16bytes_mod`, O(1)). -/
theorem bytesPrim_pack_16bytes_mod_bigBoundCallRel {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {chip : String} {budget : Nat → Nat}
    {pNames : List String} {rIns : List Rep}
    {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : QuadU32Layout P cert dOut cOut idx entry b)
    (hPLen : pNames.length = 16) (hPND : pNames.Nodup)
    (hRLen : rIns.length = 16) (hRIns : ∀ r ∈ rIns, r = .w8 ∨ ∃ bIn, r = .nat bIn)
    (hwf : WorldHasFn world chip pNames
      (wrapQuadBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::pack_16bytes_mod" (some []) (pNames.map .var))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = rIns)
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8),
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g
          ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15].map
            (fun b => IxCC.Fir.Val.lit (.nat b.toNat))) =
          .ok (firQuad4 cOut
            (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
            (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))
            (b8.toNat + 256 * (b9.toNat + 256 * (b10.toNat + 256 * b11.toNat)))
            (b12.toNat + 256 * (b13.toNat + 256 * (b14.toNat + 256 * b15.toNat)))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundCallRel P cert plan world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_pack_16bytes_mod_chipSpec fc hbp hlay hPLen hPND hRLen hRIns hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hvs, hv⟩ => by
      subst hvs; subst hv; exact hBody d' b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)
    hRed

/-- `BigBoundCallRel` for `b2m16.compress64` (`BytesPrim::b2m16_compress64`, O(1)). -/
theorem bytesPrim_b2m16_compress64_bigBoundCallRel {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId}
    {chip hlNm hhNm m0Nm m1Nm m2Nm m3Nm tlNm thNm ilNm : String} {budget : Nat → Nat}
    {rTL rTH rIL : Rep}
    {dHL idxHL bHL dHH idxHH bHH dM0 idxM0 bM0 dM1 idxM1 bM1 dM2 idxM2 bM2 dM3 idxM3 bM3 : Nat}
    {cHL cHH cM0 cM1 cM2 cM3 : CtorInfo} {eHL eHH eM0 eM1 eM2 eM3 : IxCC.Lam.CtorInfo}
    {dOut idxOut dLo idxLo bLo dHi idxHi bHi : Nat}
    {cOut cLo cHi : CtorInfo} {eOut eLo eHi : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hbp : BytesPrimContracts world)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hHL : DigestWordsInLayout P cert dHL cHL idxHL eHL bHL)
    (hHH : DigestWordsInLayout P cert dHH cHH idxHH eHH bHH)
    (hM0 : DigestWordsInLayout P cert dM0 cM0 idxM0 eM0 bM0)
    (hM1 : DigestWordsInLayout P cert dM1 cM1 idxM1 eM1 bM1)
    (hM2 : DigestWordsInLayout P cert dM2 cM2 idxM2 eM2 bM2)
    (hM3 : DigestWordsInLayout P cert dM3 cM3 idxM3 eM3 bM3)
    (hOut : Addr64Layout P cert dOut cOut idxOut eOut dLo idxLo bLo dHi idxHi bHi cLo cHi eLo eHi)
    (hRepTL : ∃ b0, rTL = .nat b0) (hRepTH : ∃ b0, rTH = .nat b0) (hRepIL : ∃ b0, rIL = .nat b0)
    (hNodup : [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm].Nodup)
    (hFresh : ∀ x ∈ [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm],
      ∀ pfx ∈ ["hl", "hh", "m0", "m1", "m2", "m3"],
        x ∉ (List.range 8).map fun i => s!"_bp_{pfx}_{i}")
    (hwf : WorldHasFn world chip [hlNm, hhNm, m0Nm, m1Nm, m2Nm, m3Nm, tlNm, thNm, ilNm]
      (unpackDigestWordsBody dHL (ctorNameOf idxHL cHL.key)
        (dataIsPtr P cert (scanFeatures P) dHL) "hl" (.var hlNm) fun ehl =>
       unpackDigestWordsBody dHH (ctorNameOf idxHH cHH.key)
        (dataIsPtr P cert (scanFeatures P) dHH) "hh" (.var hhNm) fun ehh =>
       unpackDigestWordsBody dM0 (ctorNameOf idxM0 cM0.key)
        (dataIsPtr P cert (scanFeatures P) dM0) "m0" (.var m0Nm) fun em0 =>
       unpackDigestWordsBody dM1 (ctorNameOf idxM1 cM1.key)
        (dataIsPtr P cert (scanFeatures P) dM1) "m1" (.var m1Nm) fun em1 =>
       unpackDigestWordsBody dM2 (ctorNameOf idxM2 cM2.key)
        (dataIsPtr P cert (scanFeatures P) dM2) "m2" (.var m2Nm) fun em2 =>
       unpackDigestWordsBody dM3 (ctorNameOf idxM3 cM3.key)
        (dataIsPtr P cert (scanFeatures P) dM3) "m3" (.var m3Nm) fun em3 =>
       packAddr64Body dOut (ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        dLo (ctorNameOf idxLo cLo.key) (dataIsPtr P cert (scanFeatures P) dLo)
        dHi (ctorNameOf idxHi cHi.key) (dataIsPtr P cert (scanFeatures P) dHi)
        (.call "BytesPrim::b2m16_compress64" (some [])
          [ehl, ehh, em0, em1, em2, em3, .var tlNm, .var thNm, .var ilNm])))
    (hParam : ∀ fd, P.fun? g = some fd →
      funParamReps P cert g fd = [.data dHL, .data dHH, .data dM0, .data dM1, .data dM2, .data dM3, rTL, rTH, rIL])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (cHL' cHH' cM0' cM1' cM2' cM3' : CtorInfo)
        (hLo hHi m0 m1 m2 m3 : Vector UInt32 8) (tLoN tHiN isLastN : Nat),
      cHL'.key = cHL.key → cHH'.key = cHH.key →
      cM0'.key = cM0.key → cM1'.key = cM1.key → cM2'.key = cM2.key → cM3'.key = cM3.key →
      tLoN < natLimit → tHiN < natLimit → isLastN < natLimit →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g
          [ firDigestWordsNat cHL' (hLo.toList.map UInt32.toNat)
          , firDigestWordsNat cHH' (hHi.toList.map UInt32.toNat)
          , firDigestWordsNat cM0' (m0.toList.map UInt32.toNat)
          , firDigestWordsNat cM1' (m1.toList.map UInt32.toNat)
          , firDigestWordsNat cM2' (m2.toList.map UInt32.toNat)
          , firDigestWordsNat cM3' (m3.toList.map UInt32.toNat)
          , .lit (.nat tLoN), .lit (.nat tHiN), .lit (.nat isLastN) ] =
          .ok (firAddr64 cOut cLo cHi
            (Cryptix.CertiBlake2b.compress
              (words8ToDigest64 hLo hHi) (words32ToBlock128 m0 m1 m2 m3)
              (UInt64.ofNat tLoN) (UInt64.ofNat tHiN) (decide (isLastN ≠ 0)))))
    (hRed : ∀ d' ws h r h', EvalFnN world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN world d'' chip ws h r h') :
    BigBoundCallRel P cert plan world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (bytesPrim_b2m16_compress64_chipSpec fc hbp
      hHL hHH hM0 hM1 hM2 hM3 hOut hRepTL hRepTH hRepIL hNodup hFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨cHL', cHH', cM0', cM1', cM2', cM3', hLo, hHi, m0, m1, m2, m3, tLoN, tHiN, isLastN,
      hkHL, hkHH, hkM0, hkM1, hkM2, hkM3, htLo, htHi, hisLast, hvs, hv⟩ => by
      subst hvs; subst hv
      exact hBody d' cHL' cHH' cM0' cM1' cM2' cM3' hLo hHi m0 m1 m2 m3 tLoN tHiN isLastN
        hkHL hkHH hkM0 hkM1 hkM2 hkM3 htLo htHi hisLast)
    hRed

/-- `BigBoundCallRel` for `blake3.hash_words` (`Blake3::hash` + `pack_digest`, ready for
`PureVerify.blake3PureWords` once `H1` unifies on `PureVerify`). -/
theorem blake3_hash_words_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip argNm : String} {budget : Nat → Nat}
    {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {firBytes : IxCC.Fir.Val → List UInt8 → Prop}
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    (hwf : WorldHasFn s.world chip [argNm]
      (BoundLink.blake3HashWordsBody (F := F) dOut (ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut) argNm))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hInput : ∀ (v0 : IxCC.Fir.Val) (w0 : SourceValue F) (h : Heap F),
      TVR P cert (scanFeatures P) h rIn v0 w0 →
      ∃ bytes, firBytes v0 bytes ∧ Blake3Spec.Stream h bytes w0 ∧ Blake3.Pure.NativeInput bytes)
    (hBody : ∀ d' v0 bytes, firBytes v0 bytes → Blake3.Pure.NativeInput bytes →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [v0] = .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (BoundLink.blake3_hash_words_chipSpec (Blake3Spec.Blake3Contracts.ofCheck64 fc hchk)
      hlay hwf hParam hRet hInput)
    hslots
    (fun d' _ _ ⟨v0, bytes, hvs, hfb, hnat, hv, _⟩ => by
      subst hvs; subst hv; exact hBody d' v0 bytes hfb hnat)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.read_tag0` (`IxCodec::read_tag0`). -/
theorem codecPrim_read_tag0_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip sNm : String} {budget : Nat → Nat}
    {rIn rOk rRest : Rep} {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag0" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [v0] = .ok
        (match decodeTagN0 bs with
         | some (val, restBs) => L.firVal sOut true 0 val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_read_tag0_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨v0, bs, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody d' v0 bs hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.read_tag2` (`IxCodec::read_tag2`). -/
theorem codecPrim_read_tag2_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip sNm : String} {budget : Nat → Nat}
    {rIn rOk rRest : Rep} {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag2" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [v0] = .ok
        (match decodeTagN2 bs with
         | some (fl, val, restBs) => L.firVal sOut true fl val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_read_tag2_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨v0, bs, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody d' v0 bs hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.read_tag4` (`IxCodec::read_tag4`). -/
theorem codecPrim_read_tag4_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip sNm : String} {budget : Nat → Nat}
    {rIn rOk rRest : Rep} {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag4" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [v0] = .ok
        (match decodeTagN4 bs with
         | some (fl, val, restBs) => L.firVal sOut true fl val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_read_tag4_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨v0, bs, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody d' v0 bs hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.read_u64_le` (`IxCodec::read_u64_le`). -/
theorem codecPrim_read_u64_le_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip nNm sNm : String} {budget : Nat → Nat}
    {bIn : Nat} {rIn rOk rRest : Rep} {dOut idx bNum : Nat}
    {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo} {hasFlag splitTagToU32 : Bool}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_u64_le" (some []) [.var nNm, sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [.lit (.nat n), vS] = .ok
        (match decodeU64LE n bs with
         | some (val, restBs) => L.firVal sOut true 0 val restBs
         | none => L.firVal sOut false 0 0 bs))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_read_u64_le_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hns hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨n, vS, bs, hnLt, hvs, hfb, hv⟩ => by
      subst hvs; subst hv; exact hBody d' n vS bs hnLt hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.read_addr32` (`IxCodec::read_addr32`). -/
theorem codecPrim_read_addr32_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip sNm : String} {budget : Nat → Nat}
    {rIn rOk rRest : Rep} {dOut idx dWords idxW bW : Nat}
    {cOut cWords : CtorInfo} {entry eW : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseAddrWordsLayout P cert dOut cOut idx entry rOk dWords cWords idxW eW bW rRest)
    (hwf : WorldHasFn s.world chip [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
        (.call "IxCodec::read_addr32" (some []) [sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_ws_w") (wrapWords8Body dWords (ctorNameOf idxW cWords.key) "_c_ws") <|
       .letValue (.bind "_c_rest_w") (sOut.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [v0] = .ok
        (match decodeAddr32 bs with
         | some (ws, restBs) =>
           .ctor cOut [L.okL.firBool true, firDigestWordsNat cWords ws, sOut.firOut restBs]
         | none =>
           .ctor cOut [L.okL.firBool false, firDigestWordsNat cWords (List.replicate 8 0), sOut.firOut bs]))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_read_addr32_chipSpec (CodecPrimContracts.ofCheck fc hchk) sIn sOut L hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨v0, bs, hvs, hfb, hv⟩ => by subst hvs; subst hv; exact hBody d' v0 bs hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.read_bytes_slice` (`IxCodec::read_bytes_slice`, closing `H5`
for variable-length slice parsing). -/
theorem codecPrim_read_bytes_slice_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip nNm sNm : String} {budget : Nat → Nat}
    {bIn : Nat} {rIn rOk rSlice rRest : Rep} {dOut idx : Nat}
    {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sSlice : StreamOutBridge P cert s.world rSlice)
    (sRest : StreamOutBridge P cert s.world rRest)
    (L : ParseBytesLayout P cert dOut cOut idx entry rOk rSlice rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_sl_w") (sSlice.wrapExpr (.var "_c_sl")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [.lit (.nat n), vS] = .ok
        (match takeBytesSlice n bs with
         | some (slBs, restBs) =>
           .ctor cOut [L.okL.firBool true, sSlice.firOut slBs, sRest.firOut restBs]
         | none =>
           .ctor cOut [L.okL.firBool false, sSlice.firOut [], sRest.firOut bs]))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_read_bytes_slice_chipSpec (CodecPrimContracts.ofCheck fc hchk)
      sIn sSlice sRest L hns hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨n, vS, bs, hnLt, hvs, hfb, hv⟩ => by
      subst hvs; subst hv; exact hBody d' n vS bs hnLt hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.skip_bytes_n` (`IxCodec::skip_bytes_n`, closing `H5`
for variable-length skip loops). -/
theorem codecPrim_skip_bytes_n_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip nNm sNm : String} {budget : Nat → Nat}
    {bIn : Nat} {rIn rOk rRest : Rep} {dOut idx : Nat}
    {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sRest : StreamOutBridge P cert s.world rRest)
    (L : SkipResLayout P cert dOut cOut idx entry rOk rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world chip [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat) (vS : IxCC.Fir.Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [.lit (.nat n), vS] = .ok
        (match skipBytesN n bs with
         | some restBs => .ctor cOut [L.okL.firBool true, sRest.firOut restBs]
         | none => .ctor cOut [L.okL.firBool false, sRest.firOut bs]))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_skip_bytes_n_chipSpec (CodecPrimContracts.ofCheck fc hchk)
      sIn sRest L hns hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨n, vS, bs, hnLt, hvs, hfb, hv⟩ => by
      subst hvs; subst hv; exact hBody d' n vS bs hnLt hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.write_u32_le` (`IxCodec::write_u32_le`). -/
theorem codecPrim_write_u32_le_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip wNm tNm : String} {budget : Nat → Nat}
    {bW : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hwt : wNm ≠ tNm)
    (hwf : WorldHasFn s.world chip [wNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_u32_le" (some []) [.var wNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bW, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ d' (n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      n < 4294967296 → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [.lit (.nat n), vTail] = .ok (sOut.firOut (encodeU32LE n ++ tailBs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_write_u32_le_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut hwt hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨n, vT, tailBs, hnLt, hvs, hfb, hv⟩ => by
      subst hvs; subst hv; exact hBody d' n vT tailBs hnLt hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.write_tag0` (`IxCodec::write_tag0`). -/
theorem codecPrim_write_tag0_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip vNm tNm : String} {budget : Nat → Nat}
    {bV : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hvt : vNm ≠ tNm)
    (hwf : WorldHasFn s.world chip [vNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_tag0" (some []) [.var vNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bV, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ d' (n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      n < natLimit → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [.lit (.nat n), vTail] = .ok (sOut.firOut (encodeTagN0 n ++ tailBs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_write_tag0_chipSpec fc (CodecPrimContracts.ofCheck fc hchk) sIn sOut hvt hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨n, vT, tailBs, hnLt, hvs, hfb, hv⟩ => by
      subst hvs; subst hv; exact hBody d' n vT tailBs hnLt hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.codec.write_tag4` (`IxCodec::write_tag4`). -/
theorem codecPrim_write_tag4_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip fNm vNm tNm : String} {budget : Nat → Nat}
    {bFl bV : Nat} {rIn rOut : Rep}
    (fc : FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hNodup : [fNm, vNm, tNm].Nodup)
    (hwf : WorldHasFn s.world chip [fNm, vNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_tag4" (some []) [.var fNm, .var vNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bFl, .nat bV, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ d' (fl n : Nat) (vTail : IxCC.Fir.Val) (tailBs : List UInt8),
      fl < 16 → n < natLimit → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [.lit (.nat fl), .lit (.nat n), vTail] =
          .ok (sOut.firOut (encodeTagN4 fl n ++ tailBs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (codecPrim_write_tag4_chipSpec fc (CodecPrimContracts.ofCheck fc hchk)
      sIn sOut hNodup hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨fl, n, vT, tailBs, hflLt, hnLt, hvs, hfb, hv⟩ => by
      subst hvs; subst hv; exact hBody d' fl n vT tailBs hflLt hnLt hfb)
    hRed

/-- `BigBoundCallRel` for `ixvm.map.addr_empty<valTy>` (`ContainerPrim::addr_empty`). -/
theorem containerPrim_addr_empty_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip : String} {budget : Nat → Nat}
    {rMap rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (hwf : WorldHasFn s.world chip [] (.call "ContainerPrim::addr_empty" (some [valTy]) []))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [])
    (hRet : funRetRep P cert g = rMap)
    (hBody : ∀ d', ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [] = .ok (mB.firMapOut .empty))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (containerPrim_addr_empty_chipSpec (ContainerPrimContracts.ofCheck fc hchk) mB hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨hvs, hv⟩ => by subst hvs; subst hv; exact hBody d')
    hRed

/-- `BigBoundCallRel` for `ixvm.map.addr_insert<valTy>` (`ContainerPrim::addr_insert`),
closing `H5` for recursive radix-trie bucket insertion. -/
theorem containerPrim_addr_insert_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip mNm kNm vNm : String} {budget : Nat → Nat}
    {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hNodup : [mNm, kNm, vNm].Nodup)
    (hmFresh : mNm ∉ kB.boundNames kNm) (hvFresh : vNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm, vNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_insert" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var vNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey, rVal])
    (hRet : funRetRep P cert g = rMap)
    (hBody : ∀ d' vMap vKey vVal t t' k,
      mB.firMap vMap t → kB.firAddr vKey k →
      (∀ q, t'.find q = if q = k then some vVal else t.find q) →
      ∃ kFuel, kFuel ≤ budget d' ∧
        IxCC.Fir.evalCall P kFuel g [vMap, vKey, vVal] = .ok (mB.firMapOut t'))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (containerPrim_addr_insert_chipSpec (ContainerPrimContracts.ofCheck fc hchk)
      mB kB hNodup hmFresh hvFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨vM, vK, vV, t, t', k, hvs, hfm, hfa, hv, hFindEq⟩ => by
      subst hvs; subst hv; exact hBody d' vM vK vV t t' k hfm hfa hFindEq)
    hRed

/-- `BigBoundCallRel` for `ixvm.map.addr_find<valTy>` (`ContainerPrim::addr_find`). -/
theorem containerPrim_addr_find_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {chip mNm kNm : String} {budget : Nat → Nat}
    {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    {dOpt idxNone idxSome : Nat} {cNone cSome : CtorInfo} {eNone eSome : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (oL : OptionOutLayout P cert dOpt cNone cSome idxNone idxSome eNone eSome rVal)
    (hmk : mNm ≠ kNm) (hmFresh : mNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm]
      (kB.wrapKey kNm (oL.wrapExpr valTy
        (.call "ContainerPrim::addr_find" (some [valTy]) [.var mNm, kB.keyExpr kNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey])
    (hRet : funRetRep P cert g = .data dOpt)
    (hBody : ∀ d' vMap vKey t k, mB.firMap vMap t → kB.firAddr vKey k →
      ∃ kFuel, kFuel ≤ budget d' ∧
        IxCC.Fir.evalCall P kFuel g [vMap, vKey] = .ok (oL.firOption (t.find k)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (containerPrim_addr_find_chipSpec (ContainerPrimContracts.ofCheck fc hchk)
      mB kB oL hmk hmFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨vM, vK, t, k, hvs, hfm, hfa, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vM vK t k hfm hfa)
    hRed

/-- `BigBoundCallRel` for 3-arg `ixvm.map.addr_find_or_default<valTy>` (`(map, key, default)`). -/
theorem containerPrim_addr_find_or_default_bigBoundCallRel {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip mNm kNm dNm : String}
    {budget : Nat → Nat} {rMap rKey rVal : Rep} {valTy : Generic.Ty}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap valTy rVal)
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hNodup : [mNm, kNm, dNm].Nodup)
    (hmFresh : mNm ∉ kB.boundNames kNm) (hdFresh : dNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm, dNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default" (some [valTy])
        [.var mNm, kB.keyExpr kNm, .var dNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey, rVal])
    (hRet : funRetRep P cert g = rVal)
    (hBody : ∀ d' vMap vKey vDef t k, mB.firMap vMap t → kB.firAddr vKey k →
      ∃ kFuel, kFuel ≤ budget d' ∧
        IxCC.Fir.evalCall P kFuel g [vMap, vKey, vDef] = .ok ((t.find k).getD vDef))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (containerPrim_addr_find_or_default_chipSpec (ContainerPrimContracts.ofCheck fc hchk)
      mB kB hNodup hmFresh hdFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨vM, vK, vD, t, k, hvs, hfm, hfa, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vM vK vD t k hfm hfa)
    hRed

/-- `BigBoundCallRel` for 2-arg zero-default `ixvm.map.addr_find_or_default<Field>` (`addrNatLookup`). -/
theorem containerPrim_addr_find_or_zero_bigBoundCallRel {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {chip mNm kNm : String}
    {budget : Nat → Nat} {rMap rKey : Rep} {bVal : Nat}
    (fc : FieldCompatible F) (hchk : checkContainerPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (mB : RadixMapBridge (F := F) P cert rMap .field (.nat bVal))
    (kB : AddrKeyInBridge P cert s.world rKey)
    (hbVal : 1 ≤ bVal) (hmk : mNm ≠ kNm) (hmFresh : mNm ∉ kB.boundNames kNm)
    (hwf : WorldHasFn s.world chip [mNm, kNm]
      (kB.wrapKey kNm (.call "ContainerPrim::addr_find_or_default" (some [.field])
        [.var mNm, kB.keyExpr kNm, .literal (0 : F)])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rMap, rKey])
    (hRet : funRetRep P cert g = .nat bVal)
    (hBody : ∀ d' vMap vKey t k, mB.firMap vMap t → kB.firAddr vKey k →
      ∃ kFuel, kFuel ≤ budget d' ∧
        IxCC.Fir.evalCall P kFuel g [vMap, vKey] = .ok ((t.find k).getD (.lit (.nat 0))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' chip ws h r h') :
    BigBoundCallRel P cert plan s.world g chip budget :=
  BigBoundCallRel.ofChipSpec
    (containerPrim_addr_find_or_zero_chipSpec (ContainerPrimContracts.ofCheck fc hchk)
      mB kB hbVal hmk hmFresh hwf hParam hRet)
    hslots
    (fun d' _ _ ⟨vM, vK, t, k, hvs, hfm, hfa, hv⟩ => by
      subst hvs; subst hv; exact hBody d' vM vK t k hfm hfa)
    hRed

/-! ## Section 7: All 17 `ixvm.prim.*` `BigBoundCallRel` Soundness Theorems (`C3-6` / `H7`) -/

/-- BigNat representation bridge for `Ix.Kernel.SignedNat` (`RepSignedNat`) under `BTVR`.

Domain / negative-zero note (`C3b-7`): `RepSignedNat h a w` relates `w` to the canonical integer
denotation `a.toInt` (`KernelPrimSpec.RepInt`, enforcing `mag = 0 → sign = 0` on the circuit
representation). Both `⟨false, 0⟩` and `⟨true, 0⟩` map to `toInt = 0` (`repSignedNat_norm_iff`),
and every `Ix.Kernel.primInt*` depends only on `toInt` and outputs a normalized `SignedNat`.
Instantiations over `IxCC.Fir.Val` should pair `firSignedNat` / `firOut` consistently with
`SignedNat.norm` (so `firOut` produces canonical `(false, 0)` for zero). -/
structure SignedNatBigBridge (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (rInt : BigRep) where
  firSignedNat : IxCC.Fir.Val → Ix.Kernel.SignedNat → Prop
  firOut : Ix.Kernel.SignedNat → IxCC.Fir.Val
  toSignedNat : ∀ (h : Heap F) (v : IxCC.Fir.Val) (w : SourceValue F),
    BTVR P cert plan (bigFast P cert) h rInt v w →
    ∃ a : Ix.Kernel.SignedNat, firSignedNat v a ∧ RepSignedNat h a w
  ofSignedNat : ∀ (h : Heap F) (a : Ix.Kernel.SignedNat) (w : SourceValue F),
    RepSignedNat h a w →
    BTVR P cert plan (bigFast P cert) h rInt (firOut a) w

/-- BigNat representation bridge for `Bytes::Stream` (`ByteStreamRel`) under `BTVR`. -/
structure ByteStreamBigBridge (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (rStream : BigRep) where
  firBytes : IxCC.Fir.Val → List UInt8 → Prop
  firOut : List UInt8 → IxCC.Fir.Val
  toStream : ∀ (h : Heap F) (v : IxCC.Fir.Val) (w : SourceValue F),
    BTVR P cert plan (bigFast P cert) h rStream v w →
    ∃ bs : List UInt8, firBytes v bs ∧ ByteStreamRel h bs w
  ofStream : ∀ (h : Heap F) (bs : List UInt8) (w : SourceValue F),
    ByteStreamRel h bs w →
    BTVR P cert plan (bigFast P cert) h rStream (firOut bs) w

/-- BigNat output bridge for `Bool`-as-`Field` (`0`/`1`) results under `BTVR`. -/
structure BoolBigOutBridge (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (rOut : BigRep) where
  firBool : Bool → IxCC.Fir.Val
  ofBool : ∀ (h : Heap F) (b : Bool),
    BTVR P cert plan (bigFast P cert) h rOut (firBool b) (.field (if b then 1 else 0))

/-- Canonical `BoolBigOutBridge` for un-upgraded `.base (.nat bOut)` with `2 ≤ bOut`. -/
def BoolBigOutBridge.ofNat {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {bOut : Nat}
    (hb : 2 ≤ bOut) : BoolBigOutBridge (F := F) P cert plan (.base (.nat bOut)) where
  firBool b := .lit (.nat (if b then 1 else 0))
  ofBool h b := by
    have hlt : (if b then 1 else 0) < min bOut natLimit := by
      have hnl : 2 < natLimit := by decide
      cases b <;> simp <;> omega
    have h := BTVR.nat (F := F) (P := P) (cert := cert) (plan := plan) (fast := bigFast P cert) (h := h) hlt
    cases b <;> simpa using h

/-- BigNat input bridge for valid Unicode scalar `Char` passed as `.field (ch.toNat : F)`. -/
structure CharBigInBridge (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (rCh : BigRep) where
  firChar : IxCC.Fir.Val → Char → Prop
  toChar : ∀ (h : Heap F) (v : IxCC.Fir.Val) (w : SourceValue F),
    BTVR P cert plan (bigFast P cert) h rCh v w →
    ∃ ch : Char, firChar v ch ∧ w = .field (ch.toNat : F)

/-- 1. `ixvm.prim.int_neg` (`Ix.Kernel.primIntNeg` ↔ `KernelPrim::int_neg`). -/
theorem kernelPrim_int_neg_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA a, iB.firSignedNat vA a →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA] = .ok (iB.firOut (Ix.Kernel.primIntNeg a)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_neg" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_neg" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA a, vs = [vA] ∧ iB.firSignedNat vA a ∧ v = iB.firOut (Ix.Kernel.primIntNeg a),
    ?_, fun d' _ _ ⟨vA, a, hvs, ha, hv⟩ => by subst hvs; subst hv; exact hBody d' vA a ha, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨_, hrOut⟩ := kc.primIntNeg a _ h r h' hrA evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntNeg a), ⟨_, a, rfl, ha, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 2. `ixvm.prim.int_nat_abs` (`Ix.Kernel.primIntNatAbs` ↔ `KernelPrim::int_nat_abs`). -/
theorem kernelPrim_int_nat_abs_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (hBody : ∀ d' vA a, iB.firSignedNat vA a →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primIntNatAbs a))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_nat_abs" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_nat_abs" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA a, vs = [vA] ∧ iB.firSignedNat vA a ∧ v = .lit (.nat (Ix.Kernel.primIntNatAbs a)),
    ?_, fun d' _ _ ⟨vA, a, hvs, ha, hv⟩ => by subst hvs; subst hv; exact hBody d' vA a ha, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨_, hrOut⟩ := kc.primIntNatAbs a _ h r h' hrA evN.toEvalFn
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primIntNatAbs a)), ⟨_, a, rfl, ha, rfl⟩, .bigNat hrOut.toRepLimbs⟩

/-- 3. `ixvm.prim.int_add` (`Ix.Kernel.primIntAdd` ↔ `KernelPrim::int_add`). -/
theorem kernelPrim_int_add_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntAdd a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_add" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_add" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA vB a b, vs = [vA, vB] ∧ iB.firSignedNat vA a ∧ iB.firSignedNat vB b ∧
      v = iB.firOut (Ix.Kernel.primIntAdd a b),
    ?_, fun d' _ _ ⟨vA, vB, a, b, hvs, ha, hb, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB a b ha hb, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨b, hb, hrB⟩ := iB.toSignedNat h _ _ h2
  obtain ⟨_, hrOut⟩ := kc.primIntAdd a b _ _ h r h' hrA hrB evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntAdd a b), ⟨_, _, a, b, rfl, ha, hb, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 4. `ixvm.prim.int_sub` (`Ix.Kernel.primIntSub` ↔ `KernelPrim::int_sub`). -/
theorem kernelPrim_int_sub_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntSub a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_sub" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_sub" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA vB a b, vs = [vA, vB] ∧ iB.firSignedNat vA a ∧ iB.firSignedNat vB b ∧
      v = iB.firOut (Ix.Kernel.primIntSub a b),
    ?_, fun d' _ _ ⟨vA, vB, a, b, hvs, ha, hb, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB a b ha hb, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨b, hb, hrB⟩ := iB.toSignedNat h _ _ h2
  obtain ⟨_, hrOut⟩ := kc.primIntSub a b _ _ h r h' hrA hrB evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntSub a b), ⟨_, _, a, b, rfl, ha, hb, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 5. `ixvm.prim.int_mul` (`Ix.Kernel.primIntMul` ↔ `KernelPrim::int_mul`). -/
theorem kernelPrim_int_mul_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntMul a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_mul" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_mul" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA vB a b, vs = [vA, vB] ∧ iB.firSignedNat vA a ∧ iB.firSignedNat vB b ∧
      v = iB.firOut (Ix.Kernel.primIntMul a b),
    ?_, fun d' _ _ ⟨vA, vB, a, b, hvs, ha, hb, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB a b ha hb, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨b, hb, hrB⟩ := iB.toSignedNat h _ _ h2
  obtain ⟨_, hrOut⟩ := kc.primIntMul a b _ _ h r h' hrA hrB evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntMul a b), ⟨_, _, a, b, rfl, ha, hb, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 6. `ixvm.prim.int_ediv` (`Ix.Kernel.primIntEdiv` ↔ `KernelPrim::int_ediv`). -/
theorem kernelPrim_int_ediv_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntEdiv a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_ediv" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_ediv" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA vB a b, vs = [vA, vB] ∧ iB.firSignedNat vA a ∧ iB.firSignedNat vB b ∧
      v = iB.firOut (Ix.Kernel.primIntEdiv a b),
    ?_, fun d' _ _ ⟨vA, vB, a, b, hvs, ha, hb, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB a b ha hb, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨b, hb, hrB⟩ := iB.toSignedNat h _ _ h2
  obtain ⟨_, hrOut⟩ := kc.primIntEdiv a b _ _ h r h' hrA hrB evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntEdiv a b), ⟨_, _, a, b, rfl, ha, hb, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 7. `ixvm.prim.int_emod` (`Ix.Kernel.primIntEmod` ↔ `KernelPrim::int_emod`). -/
theorem kernelPrim_int_emod_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA vB a b, iB.firSignedNat vA a → iB.firSignedNat vB b →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, vB] = .ok (iB.firOut (Ix.Kernel.primIntEmod a b)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_emod" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_emod" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA vB a b, vs = [vA, vB] ∧ iB.firSignedNat vA a ∧ iB.firSignedNat vB b ∧
      v = iB.firOut (Ix.Kernel.primIntEmod a b),
    ?_, fun d' _ _ ⟨vA, vB, a, b, hvs, ha, hb, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB a b ha hb, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨b, hb, hrB⟩ := iB.toSignedNat h _ _ h2
  obtain ⟨_, hrOut⟩ := kc.primIntEmod a b _ _ h r h' hrA hrB evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntEmod a b), ⟨_, _, a, b, rfl, ha, hb, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 8. `ixvm.prim.int_bdiv` (`Ix.Kernel.primIntBdiv` ↔ `KernelPrim::int_bdiv`). -/
theorem kernelPrim_int_bdiv_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA a m, iB.firSignedNat vA a →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, .lit (.nat m)] = .ok (iB.firOut (Ix.Kernel.primIntBdiv a m)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_bdiv" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_bdiv" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA a m, vs = [vA, .lit (.nat m)] ∧ iB.firSignedNat vA a ∧
      v = iB.firOut (Ix.Kernel.primIntBdiv a m),
    ?_, fun d' _ _ ⟨vA, a, m, hvs, ha, hv⟩ => by subst hvs; subst hv; exact hBody d' vA a m ha, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  cases h2 with | bigNat hm =>
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨_, hrOut⟩ := kc.primIntBdiv a _ _ _ h r h' hrA hm evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntBdiv a _), ⟨_, a, _, rfl, ha, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 9. `ixvm.prim.int_bmod` (`Ix.Kernel.primIntBmod` ↔ `KernelPrim::int_bmod`). -/
theorem kernelPrim_int_bmod_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA a m, iB.firSignedNat vA a →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, .lit (.nat m)] = .ok (iB.firOut (Ix.Kernel.primIntBmod a m)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_bmod" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_bmod" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA a m, vs = [vA, .lit (.nat m)] ∧ iB.firSignedNat vA a ∧
      v = iB.firOut (Ix.Kernel.primIntBmod a m),
    ?_, fun d' _ _ ⟨vA, a, m, hvs, ha, hv⟩ => by subst hvs; subst hv; exact hBody d' vA a m ha, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  cases h2 with | bigNat hm =>
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨_, hrOut⟩ := kc.primIntBmod a _ _ _ h r h' hrA hm evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntBmod a _), ⟨_, a, _, rfl, ha, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 10. `ixvm.prim.int_pow` (`Ix.Kernel.primIntPow` ↔ `KernelPrim::int_pow`). -/
theorem kernelPrim_int_pow_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iB : SignedNatBigBridge (F := F) P cert plan rInt)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ d' vA a e, iB.firSignedNat vA a →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, .lit (.nat e)] = .ok (iB.firOut (Ix.Kernel.primIntPow a e)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::int_pow" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::int_pow" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA a e, vs = [vA, .lit (.nat e)] ∧ iB.firSignedNat vA a ∧
      v = iB.firOut (Ix.Kernel.primIntPow a e),
    ?_, fun d' _ _ ⟨vA, a, e, hvs, ha, hv⟩ => by subst hvs; subst hv; exact hBody d' vA a e ha, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  cases h2 with | bigNat he =>
  obtain ⟨a, ha, hrA⟩ := iB.toSignedNat h _ _ h1
  obtain ⟨_, hrOut⟩ := kc.primIntPow a _ _ _ h r h' hrA he evN.toEvalFn
  rw [hRet]
  exact ⟨iB.firOut (Ix.Kernel.primIntPow a _), ⟨_, a, _, rfl, ha, rfl⟩, iB.ofSignedNat h' _ r hrOut⟩

/-- 11. `ixvm.prim.bitvec_to_nat` (`Ix.Kernel.primBitVecToNat` ↔ `KernelPrim::bitvec_to_nat`). -/
theorem kernelPrim_bitvec_to_nat_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [.bigNat, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (hBody : ∀ d' w n,
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [.lit (.nat w), .lit (.nat n)] = .ok (.lit (.nat (Ix.Kernel.primBitVecToNat w n))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bitvec_to_nat" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::bitvec_to_nat" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ w n, vs = [.lit (.nat w), .lit (.nat n)] ∧
      v = .lit (.nat (Ix.Kernel.primBitVecToNat w n)),
    ?_, fun d' _ _ ⟨w, n, hvs, hv⟩ => by subst hvs; subst hv; exact hBody d' w n, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  cases h1 with | bigNat hw =>
  cases h2 with | bigNat hn =>
  obtain ⟨_, hrOut⟩ := kc.primBitVecToNat _ _ _ _ h r h' hw hn evN.toEvalFn
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primBitVecToNat _ _)), ⟨_, _, rfl, rfl⟩, .bigNat hrOut.toRepLimbs⟩

/-- 12. `ixvm.prim.bitvec_ult` (`Ix.Kernel.primBitVecUlt` ↔ `KernelPrim::bitvec_ult`). -/
theorem kernelPrim_bitvec_ult_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rOut : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (bOut : BoolBigOutBridge (F := F) P cert plan rOut)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [.bigNat, .bigNat, .bigNat])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ d' w l r_,
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [.lit (.nat w), .lit (.nat l), .lit (.nat r_)] =
          .ok (bOut.firBool (Ix.Kernel.primBitVecUlt w l r_)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bitvec_ult" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::bitvec_ult" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ w l r_, vs = [.lit (.nat w), .lit (.nat l), .lit (.nat r_)] ∧
      v = bOut.firBool (Ix.Kernel.primBitVecUlt w l r_),
    ?_, fun d' _ _ ⟨w, l, r_, hvs, hv⟩ => by subst hvs; subst hv; exact hBody d' w l r_, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2 with | cons h3 t3 =>
  cases t3
  cases h1 with | bigNat hw =>
  cases h2 with | bigNat hl =>
  cases h3 with | bigNat hr =>
  obtain ⟨_, rfl⟩ := kc.primBitVecUlt _ _ _ _ _ _ h r h' hw hl hr evN.toEvalFn
  rw [hRet]
  exact ⟨bOut.firBool (Ix.Kernel.primBitVecUlt _ _ _), ⟨_, _, _, rfl, rfl⟩, bOut.ofBool h' _⟩

/-- 13. `ixvm.prim.str_eq` (`Ix.Kernel.primBytesEq` ↔ `KernelPrim::bytestream_eq`). -/
theorem kernelPrim_str_eq_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rStream rOut : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (bOut : BoolBigOutBridge (F := F) P cert plan rOut)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ d' vA vB sa sb, sB.firBytes vA sa → sB.firBytes vB sb →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA, vB] = .ok (bOut.firBool (Ix.Kernel.primBytesEq sa sb)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bytestream_eq" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::bytestream_eq" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA vB sa sb, vs = [vA, vB] ∧ sB.firBytes vA sa ∧ sB.firBytes vB sb ∧
      v = bOut.firBool (Ix.Kernel.primBytesEq sa sb),
    ?_, fun d' _ _ ⟨vA, vB, sa, sb, hvs, ha, hb, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB sa sb ha hb, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨sa, ha, hsA⟩ := sB.toStream h _ _ h1
  obtain ⟨sb, hb, hsB⟩ := sB.toStream h _ _ h2
  obtain ⟨rfl, rfl⟩ := kc.primBytesEq sa sb _ _ h r h' hsA hsB evN.toEvalFn
  rw [hRet]
  exact ⟨bOut.firBool (Ix.Kernel.primBytesEq sa sb), ⟨_, _, sa, sb, rfl, ha, hb, rfl⟩, bOut.ofBool h' _⟩

/-- 14. `ixvm.prim.str_append` (`Ix.Kernel.primBytesAppend` ↔ `KernelPrim::bytestream_concat`). -/
theorem kernelPrim_str_append_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rStream : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hBody : ∀ d' vA vB sa sb, sB.firBytes vA sa → sB.firBytes vB sb →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [vA, vB] = .ok (sB.firOut (Ix.Kernel.primBytesAppend sa sb)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bytestream_concat" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::bytestream_concat" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA vB sa sb, vs = [vA, vB] ∧ sB.firBytes vA sa ∧ sB.firBytes vB sb ∧
      v = sB.firOut (Ix.Kernel.primBytesAppend sa sb),
    ?_, fun d' _ _ ⟨vA, vB, sa, sb, hvs, ha, hb, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB sa sb ha hb, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨sa, ha, hsA⟩ := sB.toStream h _ _ h1
  obtain ⟨sb, hb, hsB⟩ := sB.toStream h _ _ h2
  obtain ⟨_, hsOut⟩ := kc.primBytesAppend sa sb _ _ h r h' hsA hsB evN.toEvalFn
  rw [hRet]
  exact ⟨sB.firOut (Ix.Kernel.primBytesAppend sa sb), ⟨_, _, sa, sb, rfl, ha, hb, rfl⟩, sB.ofStream h' _ r hsOut⟩

/-- 15. `ixvm.prim.str_byte_size` (`Ix.Kernel.primBytesLen` ↔ `KernelPrim::bytestream_len`). -/
theorem kernelPrim_str_byte_size_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rStream : BigRep} {bOut : Nat}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (hLenBound : ∀ (h : Heap F) (sa : List UInt8) (pa : SourceValue F),
      ByteStreamRel h sa pa → Ix.Kernel.primBytesLen sa < min bOut natLimit)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut))
    (hBody : ∀ d' vA sa, sB.firBytes vA sa →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primBytesLen sa))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::bytestream_len" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::bytestream_len" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA sa, vs = [vA] ∧ sB.firBytes vA sa ∧
      v = .lit (.nat (Ix.Kernel.primBytesLen sa)),
    ?_, fun d' _ _ ⟨vA, sa, hvs, ha, hv⟩ => by subst hvs; subst hv; exact hBody d' vA sa ha, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  obtain ⟨sa, ha, hsA⟩ := sB.toStream h _ _ h1
  obtain ⟨rfl, rfl⟩ := kc.primBytesLen sa _ h r h' hsA evN.toEvalFn
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primBytesLen sa)), ⟨_, sa, rfl, ha, rfl⟩,
    .nat (hLenBound h' sa _ hsA)⟩

/-- 16. `ixvm.prim.str_last_char` (`Ix.Kernel.primUtf8LastChar` ↔ `KernelPrim::utf8_last_codepoint`).
Unconditionally discharges `< min bOut natLimit` from Unicode scalar range `< 0x110000`
whenever `1114112 ≤ bOut`. -/
theorem kernelPrim_str_last_char_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rStream : BigRep} {bOut : Nat}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (hbOut : 1114112 ≤ bOut)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut))
    (hBody : ∀ d' vA bs, sB.firBytes vA bs → KernelPrimSpec.ValidUtf8Bytes bs →
      ∃ k, k ≤ budget d' ∧ IxCC.Fir.evalCall P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primUtf8LastChar bs))))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::utf8_last_codepoint" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::utf8_last_codepoint" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ vA bs, vs = [vA] ∧ sB.firBytes vA bs ∧ KernelPrimSpec.ValidUtf8Bytes bs ∧
      v = .lit (.nat (Ix.Kernel.primUtf8LastChar bs)),
    ?_, fun d' _ _ ⟨vA, bs, hvs, ha, hutf, hv⟩ => by subst hvs; subst hv; exact hBody d' vA bs ha hutf, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  obtain ⟨bs, ha, hsA⟩ := sB.toStream h _ _ h1
  obtain ⟨rfl, hutf, rfl⟩ := kc.primUtf8LastChar bs _ h r h' hsA evN.toEvalFn
  have hltMax : Ix.Kernel.primUtf8LastChar bs < 1114112 := by
    obtain ⟨cs, hcs⟩ := hutf
    have hs := Ix.Kernel.primUtf8LastChar_eq (String.ofList cs)
    have hba : (String.ofList cs).toByteArray.data.toList = bs := by
      rw [Ix.Kernel.string_toByteArray_data_toList, String.toList_ofList, hcs]
    rw [hba, String.toList_ofList] at hs
    rw [hs]
    exact KernelPrimSpec.char_toNat_lt (cs.getLastD 'A')
  have hlt : Ix.Kernel.primUtf8LastChar bs < min bOut natLimit := by
    have hnl : 1114112 < natLimit := by decide
    omega
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primUtf8LastChar bs)), ⟨_, bs, rfl, ha, hutf, rfl⟩, .nat hlt⟩

/-- 17. `ixvm.prim.str_utf8_encode` (`Ix.Kernel.primUtf8EncodePrepend` ↔ `KernelPrim::utf8_encode_prepend`). -/
theorem kernelPrim_str_utf8_encode_bigBoundCallRel {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {g : FunId} {budget : Nat → Nat} {rCh rStream : BigRep}
    (fc : FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (cB : CharBigInBridge (F := F) P cert plan rCh)
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream)
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rCh, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hBody : ∀ d' vCh vTl (ch : Char) bs, cB.firChar vCh ch → sB.firBytes vTl bs →
      ∃ k, k ≤ budget d' ∧
        IxCC.Fir.evalCall P k g [vCh, vTl] = .ok (sB.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs)))
    (hRed : ∀ d' ws h r h', EvalFnN s.world d' (qualified (funName g)) ws h r h' →
      ∃ d'', d'' ≤ d' ∧ EvalFnN s.world d'' "KernelPrim::utf8_encode_prepend" ws h r h') :
    BigBoundCallRel P cert plan s.world g "KernelPrim::utf8_encode_prepend" budget := by
  have kc := KernelPrimIxCKContracts.ofCheck fc hchk
  refine ⟨fun _ vs v => ∃ (vCh vTl : IxCC.Fir.Val) (ch : Char) (bs : List UInt8),
      vs = [vCh, vTl] ∧ cB.firChar vCh ch ∧ sB.firBytes vTl bs ∧
      v = sB.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs),
    ?_, fun d' _ _ ⟨vCh, vTl, ch, bs, hvs, hc, hb, hv⟩ => by subst hvs; subst hv; exact hBody d' vCh vTl ch bs hc hb, hRed⟩
  intro fd hfun _ vs ws h r h' hbtvrs _ evN
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  obtain ⟨ch, hch, rfl⟩ := cB.toChar h _ _ h1
  obtain ⟨bs, hbs, hsTl⟩ := sB.toStream h _ _ h2
  obtain ⟨_, hsOut⟩ := kc.primUtf8EncodePrepend ch bs _ h r h' hsTl evN.toEvalFn
  rw [hRet]
  exact ⟨sB.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs),
    ⟨_, _, ch, bs, rfl, hch, hbs, rfl⟩, sB.ofStream h' _ r hsOut⟩

end BigNatCallRelativeBridges

/-! ### Axiom Fences for Sections 6–7 (`BigBoundCallRel` & All 17 `ixvm.prim.*` Bindings) -/

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.bigBoundHook_of_callRel_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigBoundHook_of_callRel_list

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.bytesPrim_digest_words_eq_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bytesPrim_digest_words_eq_bigBoundCallRel

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.codecPrim_read_bytes_slice_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrim_read_bytes_slice_bigBoundCallRel

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.blake3_hash_words_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_hash_words_bigBoundCallRel

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.containerPrim_addr_insert_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms containerPrim_addr_insert_bigBoundCallRel

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_int_add_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_int_add_bigBoundCallRel

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_int_pow_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_int_pow_bigBoundCallRel

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_bitvec_ult_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_bitvec_ult_bigBoundCallRel

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_str_last_char_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_str_last_char_bigBoundCallRel

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_str_utf8_encode_bigBoundCallRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_str_utf8_encode_bigBoundCallRel


end IxCC.AiurBackend.CodecBytesBoundSound
