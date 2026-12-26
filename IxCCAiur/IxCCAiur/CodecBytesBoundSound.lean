import IxCCAiur.CodecBytesBoundRel8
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
open IxCC.AiurBackend.BytesPrimSpec (BytesPrimContracts checkBytesPrimWorld digestWordsVal)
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

open private hasDoubleColon_dataName evalExpr_var_eq evalExpr_construct_some_nil_inv evalArgs_index_list from IxCCAiur.CodecBytesBoundCore

/-! ## Section 9: S7-3 Soundness Repairs (`C3d-1`, `C3d-4`, `C3d-5`, `C3d-6`, `C3d-9`)

This section closes every template and bridge soundness gap identified in
`plans/ixvm-compiled/audit-1203/C3-bindings-clocks-fuel.md`:

1. **Depth-Capped Relative Link Rule (`BigBoundSoundRelativeBelow` & `BigBoundHookBelow`):**
   - For bindings whose underlying chip relies on a finite-depth/finite-field bound (specifically
     `blake3.hash` / `blake3.hash_words` needing `bytes.length < 2^64` for `hash_model_spec`, and
     `ixvm.prim.str_byte_size` whose `KernelPrim::bytestream_len` accumulates length in `F` without
     wrap check), `BigBoundSoundRelativeBelow ... maxDepth` restricts `d' < maxDepth`.
   - Under any `maxDepth ≤ 2^56 = natLimit` (satisfied by every finite proof trace, since
     `rows.length ≤ 2^39`), `eval_blake3_hash_N_bound` (`bytes.length ≤ 64 * (d' + 1)`) proves
     `Blake3.Pure.NativeInput bytes` automatically (`C3d-4`), and `eval_bytestream_len_N_bound`
     (`sa.length ≤ d'`) proves `sa.length < natLimit` automatically (`C3d-5`) — eliminating ALL
     false universal `hNative` / `hInput` / `hLenBound` hypotheses!
2. **Constructive Bridge & Adapter Constructors (`C3d-1`):**
   - `BigSlotBridge.ofBaseClean` (mutual `BTVR ↔ TVR` equivalence on big-clean non-`Obj` data IDs),
   - `BoolBigOutAdapter` (`.ofBoolOutLayout`, `.ofNat`, `.ofEnum`),
   - `LimbsBigInAdapter` (`.ofBigNat`, `.ofFieldNat`) & `LimbsBigOutAdapter` (`.ofBigNat`, `.ofFieldNat`),
   - `SignedNatDataLayout` & `SignedNatBigAdapter` (`.ofDataDecl` matching `KernelPrimLink.lean:905-938`,
     using `KernelPrimIxCKContractsRaw` with zero unproved input-normalization preconditions; plus `.ofCanonical`),
   - `ByteStreamBigAdapter` (`.ofWitnessIODataByteList`, `.ofCodecDataByteList`, `.ofCanonical`),
   - `CharBigInBridge.ofBmpNat` & `CharBigInAdapter` (`.ofBridge`, `.ofBigNatValid`).
3. **Certified-Linker BLAKE3 Stream Templates (`C3d-4`):**
   - `blake3_hash_certified_bigBoundSoundRelative` & `blake3_hash_certified_bigBoundSoundRelativeBelow`
     matching `CompressionIntrinsics.lean:791-794` (`Blake3::address_to_fields (Blake3::digest_bytes (Blake3::hash bsStream))`
     + `WitnessIO.fields32ToDataByteListExpr`),
   - `blake3_hash_words_certified_bigBoundSoundRelative` & `blake3_hash_words_certified_bigBoundSoundRelativeBelow`
     matching `CompressionIntrinsics.lean:809-812` (`Blake3::pack_digest (Blake3::hash bsStream)`
     + `WitnessIO.fields8ToDigestWordsExpr` for ANY `StreamInBridge`),
   - Zero false `hNative` / `hInput` hypotheses.
4. **Adapted `KernelPrim` `BigBoundSoundRelative` / `Below` Templates (`C3d-5` + `C3d-6`):**
   - Covers ALL 17 `ixvm.prim.*` bindings matching `KernelPrimLink.lean:1058-1133` with
     `chip := qualified (funName g)` directly (reflexive `hRed`). -/

section S7SoundnessRepairs

open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof
  (bigFast BTVR BTVRDataFields BTVRs bigDataFieldRep bigDataFieldNeedsPtr
   paramBigReps retBigRep BigBoundHook RelClockBound)
open IxCC.AiurBackend.BigNatChainBridge (BigBoundSoundRelative)
open IxCC.AiurBackend.TypedBackward (dummyEnc)
open IxCC.Fir.Shape (ValsOk)
open IxCC.AiurBackend.Lower (funName)
open IxCC.AiurBackend.Backward (EvalExprN)
open IxCC.AiurBackend.KernelPrimSpec
  (RepLimbs RepLimbsC RepSignedNat RepSignedNatRaw bytesCommonPrefixLen
   KernelPrimContracts KernelPrimIxCKContractsRaw checkKernelPrimWorld)

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Section 9.1: Depth-Capped `BigBoundSoundRelativeBelow` & `BigBoundHookBelow` -/

/-- Depth-capped call-relative link rule: identical to `BigBoundSoundRelative`, restricted to
call depths `d' < maxDepth`. For `maxDepth ≤ 2^56 = natLimit` (satisfied by every finite trace
with `rows.length ≤ 2^39`), this discharges `Blake3.Pure.NativeInput` (`C3d-4`) and
`bytestream_len < natLimit` (`C3d-5`) from `EvalFnN` depth without any false universal hypothesis. -/
def BigBoundSoundRelativeBelow (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (world : World F) (g : FunId) (chip : String) (slope slack maxDepth : Nat) : Prop :=
  ∃ (firSpec : Nat → List IxCC.Fir.Val → IxCC.Fir.Val → Prop),
    (∀ (fd : Fun), P.fun? g = some fd →
      ∀ (d' : Nat), d' < maxDepth →
        ∀ (vs : List IxCC.Fir.Val) (ws : List (SourceValue F)) (h : Heap F)
          (r : SourceValue F) (h' : Heap F),
          BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) g fd) vs ws →
          ValsOk cert dummyEnc (cert.fn g).params vs →
          EvalFnN world d' chip ws h r h' →
          ∃ v, firSpec d' vs v ∧
            BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) v r) ∧
    (∀ (d' : Nat) (vs : List IxCC.Fir.Val) (v : IxCC.Fir.Val),
      firSpec d' vs v → ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run P k g vs = .ok v) ∧
    (∀ (d' : Nat), d' < maxDepth →
      ∀ (ws : List (SourceValue F)) (h : Heap F) (r : SourceValue F) (h' : Heap F),
        EvalFnN world d' (qualified (funName g)) ws h r h' → EvalFnN world d' chip ws h r h')

/-- Every unconditional `BigBoundSoundRelative` proof implies `BigBoundSoundRelativeBelow`
for every `maxDepth : Nat`. -/
theorem BigBoundSoundRelative.toBelow {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {slope slack : Nat}
    (maxDepth : Nat) (hb : BigBoundSoundRelative P cert plan world g chip slope slack) :
    BigBoundSoundRelativeBelow P cert plan world g chip slope slack maxDepth := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := hb
  exact ⟨firSpec, fun fd hfun d' _ => hchip fd hfun d', hbody, fun d' _ => hred d'⟩

/-- Antitonicity of `BigBoundSoundRelativeBelow` in `maxDepth`. -/
theorem BigBoundSoundRelativeBelow.mono_depth {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {slope slack m₁ m₂ : Nat}
    (hle : m₁ ≤ m₂) (hb : BigBoundSoundRelativeBelow P cert plan world g chip slope slack m₂) :
    BigBoundSoundRelativeBelow P cert plan world g chip slope slack m₁ := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := hb
  exact ⟨firSpec, fun fd hfun d' hd => hchip fd hfun d' (lt_of_lt_of_le hd hle), hbody,
    fun d' hd => hred d' (lt_of_lt_of_le hd hle)⟩

/-- Monotonicity of `BigBoundSoundRelativeBelow` in `(slope, slack)`. -/
theorem BigBoundSoundRelativeBelow.mono {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String} {s₁ s₂ b₁ b₂ maxDepth : Nat}
    (hs : s₁ ≤ s₂) (hb : b₁ ≤ b₂)
    (h : BigBoundSoundRelativeBelow P cert plan world g chip s₁ b₁ maxDepth) :
    BigBoundSoundRelativeBelow P cert plan world g chip s₂ b₂ maxDepth := by
  obtain ⟨firSpec, hchip, hbody, hred⟩ := h
  refine ⟨firSpec, hchip, fun d' vs v hsp => ?_, hred⟩
  obtain ⟨k, hk, hrun⟩ := hbody d' vs v hsp
  have hm : (s₁ + 1) * (d' + 1) ≤ (s₂ + 1) * (d' + 1) :=
    Nat.mul_le_mul_right (d' + 1) (Nat.add_le_add_right hs 1)
  exact ⟨k, by omega, hrun⟩

/-- Depth-capped `BigBoundHook`: identical to `BigNatWholeProof.BigBoundHook` for all calls
at derivation depth `d' < maxDepth`. -/
def BigBoundHookBelow (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (world : World F)
    (boundFids : List FunId) (oB : Option (Nat × Nat)) (maxDepth : Nat) : Prop :=
  ∀ f ∈ boundFids, ∀ (fd : Fun),
    P.fun? f = some fd → f < P.size →
    ∀ (d' : Nat), d' < maxDepth →
      ∀ (vs : List IxCC.Fir.Val) (ws : List (SourceValue F))
        (h : Heap F) (r : SourceValue F) (h' : Heap F),
        BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws →
        ValsOk cert dummyEnc (cert.fn f).params vs →
        EvalFnN world d' (qualified (funName f)) ws h r h' →
        ∃ k v, RelClockBound oB (d' + 1) k ∧ IxCC.Fir.evalCall P k f vs = .ok v ∧
          BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r

/-- Assemble `BigBoundHookBelow` directly from a per-binding list of `BigBoundSoundRelativeBelow`. -/
theorem bigBoundHookBelow_of_list {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {bindings : List (FunId × String)} {slope slack maxDepth : Nat}
    (hAll : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelativeBelow P cert plan world g chip slope slack maxDepth) :
    BigBoundHookBelow P cert plan world (bindings.map Prod.fst) (some (slope, slack)) maxDepth := by
  intro f hf fd hfun _ d' hdLt vs ws h r h' hbtvrs hvsOk evN
  obtain ⟨⟨g, chip⟩, hmem, rfl⟩ := List.mem_map.mp hf
  obtain ⟨_, hchip, hbody, hred⟩ := hAll g chip hmem
  obtain ⟨v, hspec, hbtvr⟩ := hchip fd hfun d' hdLt vs ws h r h' hbtvrs hvsOk (hred d' hdLt ws h r h' evN)
  obtain ⟨k, hk, hrun⟩ := hbody d' vs v hspec
  exact ⟨k, v, hk, hrun, hbtvr⟩

/-! ### Section 9.2: Constructive `BigSlotBridge` (`C3d-1`) -/

/-- A base `Rep` containing no `.obj` and whose `.data d` references all lie in `dids`.
On `CleanBaseRep`, `BTVR (.base r)` and `TVR r` coincide in both directions. -/
def CleanBaseRep (dids : List Nat) : Rep → Prop
  | .irr | .nat _ | .w8 | .w16 | .w32 | .w64 | .enum _ => True
  | .data d => d ∈ dids
  | .obj => False

/-- Closure invariant guaranteeing that every `d ∈ dids` is un-upgraded under `plan`, agrees on
pointer-boxing between `bigFast P cert` and `scanFeatures P`, and contains no `.obj` fields. -/
def DataIdsSlotClean (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (dids : List Nat) : Prop :=
  ∀ d ∈ dids, ∀ D, cert.data? d = some D →
    (bigFast P cert).isPtrData d = dataIsPtr P cert (scanFeatures P) d ∧
    ∀ ci k fl, D.ctors[ci]? = some (k, fl) →
      ∀ fi sh, fl[fi]? = some sh →
        CleanBaseRep dids (repOf P cert (scanFeatures P) sh) ∧
        bigDataFieldRep plan (bigFast P cert) d ci fi sh =
          .base (repOf P cert (scanFeatures P) sh) ∧
        (bigFast P cert).dataFieldNeedsPtr d (repOf P cert (scanFeatures P) sh) =
          dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh)

omit [DecidableEq F] in
mutual

/-- Forward `TVR → BTVR (.base r)` on a `DataIdsSlotClean` set `dids`. -/
theorem btvr_of_tvr_slotClean {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} {h : Heap F}
    (hclean : DataIdsSlotClean P cert plan dids) :
    ∀ {r : Rep} {v : IxCC.Fir.Val} {w : SourceValue F},
      CleanBaseRep dids r →
      TVR P cert (scanFeatures P) h r v w →
      BTVR P cert plan (bigFast P cert) h (.base r) v w
  | _, _, _, _, .irr => .irr
  | _, _, _, _, .nat hs => .nat hs
  | _, _, _, _, .w8 hs => .w8 hs
  | _, _, _, _, .w16 hs => .w16 hs
  | _, _, _, _, .w32 hw => .w32 hw
  | _, _, _, _, .w64 hw => .w64 hw
  | _, _, _, _, .enumVal he hm hi hk ha => .enumVal he hm hi hk ha
  | .data d, _, _, hdMem, .dataVal hnp hD hct hi hk ha hfl hfs => by
    obtain ⟨ci, hci⟩ := List.mem_iff_getElem?.mp hct
    have hnp' : (bigFast P cert).isPtrData d = false := (hclean d hdMem _ hD).1.trans hnp
    exact .dataVal hnp' hD hci hi hk ha hfl
      (btvrDataFields_of_tvr_slotClean hclean hdMem hD hci (fi := 0) (by simp) hfs)
  | .data d, _, _, hdMem, .dataPtrVal hp hat hD hct hi hk ha hfl hfs => by
    obtain ⟨ci, hci⟩ := List.mem_iff_getElem?.mp hct
    have hp' : (bigFast P cert).isPtrData d = true := (hclean d hdMem _ hD).1.trans hp
    exact .dataPtrVal hp' hat hD hci hi hk ha hfl
      (btvrDataFields_of_tvr_slotClean hclean hdMem hD hci (fi := 0) (by simp) hfs)
  | .obj, _, _, hc, .obj _ => False.elim hc

theorem btvrDataFields_of_tvr_slotClean {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} {h : Heap F}
    (hclean : DataIdsSlotClean P cert plan dids)
    {d ci : Nat} {D : DataDecl CtorKey} {k : CtorKey} {flAll : List Shape}
    (hdMem : d ∈ dids) (hD : cert.data? d = some D) (hci : D.ctors[ci]? = some (k, flAll)) :
    ∀ {fl : List Shape} {fi : Nat}, flAll.drop fi = fl →
      {vs : List IxCC.Fir.Val} → {ws : List (SourceValue F)} →
      TVRDataFields P cert (scanFeatures P) h d fl vs ws →
      BTVRDataFields P cert plan (bigFast P cert) h d ci fi fl vs ws
  | [], _, _, _, _, .nil => .nil
  | sh :: sht, fi, hdrop, _, _, .consInline hnp hd tl => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    obtain ⟨hcr, hrep, hptrEq⟩ := (hclean d hdMem D hD).2 ci k flAll hci fi sh hfi
    have hdrop' : flAll.drop (fi + 1) = sht := by
      have htail := congrArg List.tail hdrop
      simpa [List.tail_drop] using htail
    exact .consInline (by rw [hrep]; exact hptrEq.trans hnp)
      (by rw [hrep]; exact btvr_of_tvr_slotClean hclean hcr hd)
      (btvrDataFields_of_tvr_slotClean hclean hdMem hD hci hdrop' tl)
  | sh :: sht, fi, hdrop, _, _, .consPtr hp hat hd tl => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    obtain ⟨hcr, hrep, hptrEq⟩ := (hclean d hdMem D hD).2 ci k flAll hci fi sh hfi
    have hdrop' : flAll.drop (fi + 1) = sht := by
      have htail := congrArg List.tail hdrop
      simpa [List.tail_drop] using htail
    exact .consPtr (by rw [hrep]; exact hptrEq.trans hp) hat
      (by rw [hrep]; exact btvr_of_tvr_slotClean hclean hcr hd)
      (btvrDataFields_of_tvr_slotClean hclean hdMem hD hci hdrop' tl)

end

omit [DecidableEq F] in
mutual

/-- Backward `BTVR (.base r) → TVR r` on a `DataIdsSlotClean` set `dids`. -/
theorem tvr_of_btvr_slotClean {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} {h : Heap F}
    (hclean : DataIdsSlotClean P cert plan dids) :
    ∀ {r : Rep} {v : IxCC.Fir.Val} {w : SourceValue F},
      CleanBaseRep dids r →
      BTVR P cert plan (bigFast P cert) h (.base r) v w →
      TVR P cert (scanFeatures P) h r v w
  | _, _, _, _, .irr => .irr
  | _, _, _, _, .nat hs => .nat hs
  | _, _, _, _, .w8 hs => .w8 hs
  | _, _, _, _, .w16 hs => .w16 hs
  | _, _, _, _, .w32 hw => .w32 hw
  | _, _, _, _, .w64 hw => .w64 hw
  | _, _, _, _, .enumVal he hm hi hk ha => .enumVal he hm hi hk ha
  | .data d, _, _, hdMem, .dataVal hnp hD hct hi hk ha hfl hfs => by
    have hnp' : dataIsPtr P cert (scanFeatures P) d = false := (hclean d hdMem _ hD).1.symm.trans hnp
    exact .dataVal hnp' hD (List.mem_of_getElem? hct) hi hk ha hfl
      (tvrDataFields_of_btvr_slotClean hclean hdMem hD hct (by simp) hfs)
  | .data d, _, _, hdMem, .dataPtrVal hp hat hD hct hi hk ha hfl hfs => by
    have hp' : dataIsPtr P cert (scanFeatures P) d = true := (hclean d hdMem _ hD).1.symm.trans hp
    exact .dataPtrVal hp' hat hD (List.mem_of_getElem? hct) hi hk ha hfl
      (tvrDataFields_of_btvr_slotClean hclean hdMem hD hct (by simp) hfs)
  | .obj, _, _, hc, .obj _ => False.elim hc

theorem tvrDataFields_of_btvr_slotClean {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} {h : Heap F}
    (hclean : DataIdsSlotClean P cert plan dids)
    {d ci : Nat} {D : DataDecl CtorKey} {k : CtorKey} {flAll : List Shape}
    (hdMem : d ∈ dids) (hD : cert.data? d = some D) (hci : D.ctors[ci]? = some (k, flAll)) :
    ∀ {fl : List Shape} {fi : Nat}, flAll.drop fi = fl →
      {vs : List IxCC.Fir.Val} → {ws : List (SourceValue F)} →
      BTVRDataFields P cert plan (bigFast P cert) h d ci fi fl vs ws →
      TVRDataFields P cert (scanFeatures P) h d fl vs ws
  | [], _, _, _, _, .nil => .nil
  | sh :: sht, fi, hdrop, _, _, .consInline hnp hd tl => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    obtain ⟨hcr, hrep, hptrEq⟩ := (hclean d hdMem D hD).2 ci k flAll hci fi sh hfi
    have hdrop' : flAll.drop (fi + 1) = sht := by
      have htail := congrArg List.tail hdrop
      simpa [List.tail_drop] using htail
    rw [hrep] at hnp hd
    have hnp' : dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh) = false :=
      hptrEq.symm.trans hnp
    exact .consInline hnp' (tvr_of_btvr_slotClean hclean hcr hd)
      (tvrDataFields_of_btvr_slotClean hclean hdMem hD hci hdrop' tl)
  | sh :: sht, fi, hdrop, _, _, .consPtr hp hat hd tl => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    obtain ⟨hcr, hrep, hptrEq⟩ := (hclean d hdMem D hD).2 ci k flAll hci fi sh hfi
    have hdrop' : flAll.drop (fi + 1) = sht := by
      have htail := congrArg List.tail hdrop
      simpa [List.tail_drop] using htail
    rw [hrep] at hp hd
    have hp' : dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh) = true :=
      hptrEq.symm.trans hp
    exact .consPtr hp' hat (tvr_of_btvr_slotClean hclean hcr hd)
      (tvrDataFields_of_btvr_slotClean hclean hdMem hD hci hdrop' tl)

end

omit [DecidableEq F] in
private theorem tvrs_of_btvrs_slotClean {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} {h : Heap F} (hclean : DataIdsSlotClean P cert plan dids) :
    ∀ {rs : List Rep} {vs : List IxCC.Fir.Val} {ws : List (SourceValue F)},
      (∀ r ∈ rs, CleanBaseRep dids r) →
      BTVRs P cert plan (bigFast P cert) h (rs.map BigRep.base) vs ws →
      TVRs P cert (scanFeatures P) h rs vs ws
  | [], _, _, _, .nil => .nil
  | _ :: _, _, _, hcr, .cons hd tl =>
    .cons (tvr_of_btvr_slotClean hclean (hcr _ List.mem_cons_self) hd)
      (tvrs_of_btvrs_slotClean hclean (fun r hr => hcr r (List.mem_cons_of_mem _ hr)) tl)

omit [DecidableEq F] in
/-- **Constructive `BigSlotBridge` (`C3d-1`)**: discharges `BigSlotBridge P cert plan g` for any
function `g` whose parameter and return representations remain un-upgraded `.base r` slots over
a `DataIdsSlotClean` set `dids` (covering every `BytesPrim` and `Blake3` binding). -/
theorem BigSlotBridge.ofBaseClean {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {g : FunId} {dids : List Nat}
    (hclean : DataIdsSlotClean P cert plan dids)
    (hParams : ∀ fd, P.fun? g = some fd →
      paramBigReps cert plan (bigFast P cert) g fd = (funParamReps P cert g fd).map BigRep.base ∧
      ∀ r ∈ funParamReps P cert g fd, CleanBaseRep dids r)
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (funRetRep P cert g) ∧
      CleanBaseRep dids (funRetRep P cert g)) :
    BigSlotBridge (F := F) P cert plan g where
  params_to_tvr := fun fd hfun _ _ _ hbtvrs => by
    obtain ⟨heq, hcr⟩ := hParams fd hfun
    rw [heq] at hbtvrs
    exact tvrs_of_btvrs_slotClean hclean hcr hbtvrs
  ret_to_btvr := fun _ _ _ htvr => by
    rw [hRet.1]
    exact btvr_of_tvr_slotClean hclean hRet.2 htvr

/-! ### Section 9.3: Constructive `KernelPrim` & `WitnessIO` BigNat Adapters (`C3d-1` + `C3d-6`) -/

/-- Depth-preserving inversion of `BoolOutLayout.wrapExpr` producing `BTVR (.base r)`. -/
theorem BoolOutLayout.eval_wrapExprN_btvr {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {r : Rep} {world : World F} {d : Nat} {locals : Environment F Nat}
    (L : BoolOutLayout P cert r) {e : Aiur.Generic.Expr F}
    {h h' : Heap F} {res : SourceValue F}
    (ev : EvalExprN world d [] locals (L.wrapExpr e) h res h') :
    ∃ v1 h1, EvalExprN world d [] locals e h v1 h1 ∧
      ∀ b : Bool, v1 = .field (if b then (1 : F) else 0) →
        h' = h1 ∧ BTVR P cert plan (bigFast P cert) h' (.base r) (L.firBool b) res := by
  cases L with
  | field hb =>
    refine ⟨res, h', ev, fun b hEq => ⟨rfl, ?_⟩⟩
    subst hEq
    cases b with
    | false =>
      simpa [BoolOutLayout.firBool] using
        BTVR.nat (F := F) (P := P) (cert := cert) (plan := plan) (fast := bigFast P cert)
          (h := h') (n := 0) (by unfold natLimit; omega)
    | true =>
      simpa [BoolOutLayout.firBool] using
        BTVR.nat (F := F) (P := P) (cert := cert) (plan := plan) (fast := bigFast P cert)
          (h := h') (n := 1) (by unfold natLimit; omega)
  | ofEnum cFalse cTrue idxFalse idxTrue eFalse eTrue henum hFM hTM atF atT kF kT aF aT =>
    obtain ⟨vScr, h1, evScr, hbr⟩ := KernelPrimSpec.evalExprN_match_lit_wild_inv ev
    refine ⟨vScr, h1, evScr, fun b hEq => ?_⟩
    subst hEq
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbr
      rcases hbr with ⟨_, evArm⟩ | ⟨hne, _⟩
      · obtain ⟨_, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evArm.toEvalExpr
        cases hargs
        exact ⟨rfl, BTVR.enumVal henum hFM atF kF aF⟩
      · exact absurd rfl hne
    | true =>
      simp only [↓reduceIte] at hbr
      rcases hbr with ⟨h10, _⟩ | ⟨_, evArm⟩
      · exact absurd (Value.field.inj h10) one_ne_zero
      · obtain ⟨_, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evArm.toEvalExpr
        cases hargs
        exact ⟨rfl, BTVR.enumVal henum hTM atT kT aT⟩

/-- Adapted Boolean output bridge under `BTVR`, supporting BOTH `.base (.nat b)` (identity)
and `.base (.enum ind)` (`match raw { 0 => False, _ => True }`, matching `KernelPrimLink.lean:880`). -/
structure BoolBigOutAdapter (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (world : World F) (rOut : BigRep) where
  firBool : Bool → IxCC.Fir.Val
  wrapExpr : Aiur.Generic.Expr F → Aiur.Generic.Expr F
  isPlain_wrap : ∀ e, isPlainExpr e = true → isPlainExpr (wrapExpr e) = true
  eval_wrapN : ∀ (d : Nat) (locals : Environment F Nat) (e : Aiur.Generic.Expr F)
      {h h' : Heap F} {r : SourceValue F},
    EvalExprN world d [] locals (wrapExpr e) h r h' →
    ∃ v1 h1, EvalExprN world d [] locals e h v1 h1 ∧
      ∀ b : Bool, v1 = .field (if b then (1 : F) else 0) →
        h' = h1 ∧ BTVR P cert plan (bigFast P cert) h' rOut (firBool b) r

/-- Constructive `BoolBigOutAdapter` for any `BoolOutLayout` (both `.base (.nat b)` and `.base (.enum ind)`). -/
def BoolBigOutAdapter.ofBoolOutLayout {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {r : Rep} (L : BoolOutLayout P cert r) :
    BoolBigOutAdapter (F := F) P cert plan world (.base r) where
  firBool := L.firBool
  wrapExpr := L.wrapExpr
  isPlain_wrap := fun _ he => L.isPlain_wrapExpr he
  eval_wrapN := fun _ _ _ _ _ _ ev => L.eval_wrapExprN_btvr ev

/-- Constructive `BoolBigOutAdapter` for `.base (.nat bOut)` (`2 ≤ bOut`). -/
def BoolBigOutAdapter.ofNat {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {bOut : Nat} (hb : 2 ≤ bOut) :
    BoolBigOutAdapter (F := F) P cert plan world (.base (.nat bOut)) :=
  BoolBigOutAdapter.ofBoolOutLayout (.field hb)

/-- Adapted `Limbs` input bridge under `BTVR`, supporting BOTH canonical `.bigNat` (identity)
and `.base (.nat b)` via `KernelPrim::klimbs_of_field` (matching `KernelPrimLink.lean:861`). -/
structure LimbsBigInAdapter (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (world : World F) (rLimb : BigRep) where
  unwrapExpr : String → Aiur.Generic.Expr F
  isPlain_unwrap : ∀ nm, isPlainExpr (unwrapExpr nm) = true
  eval_unwrap : ∀ (nm : String) (locals : Environment F Nat)
      {v : IxCC.Fir.Val} {w p : SourceValue F} {h h' : Heap F},
    locals.find? (·.1 == nm) = some (nm, w) →
    BTVR P cert plan (bigFast P cert) h rLimb v w →
    EvalExpr world [] locals (unwrapExpr nm) h p h' →
    Heap.Extends h h' ∧ ∃ n : Nat, v = .lit (.nat n) ∧ RepLimbs h' n p

/-- Constructive `LimbsBigInAdapter` for canonical `.bigNat` (identity `.var nm`). -/
def LimbsBigInAdapter.ofBigNat {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} : LimbsBigInAdapter (F := F) P cert plan world .bigNat where
  unwrapExpr := Aiur.Generic.Expr.var
  isPlain_unwrap := fun _ => rfl
  eval_unwrap := fun _ _ _ _ _ _ _ hlk hbtvr ev => by
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk ev
    cases hbtvr with | bigNat hp =>
    exact ⟨Heap.Extends.refl _, _, rfl, hp⟩

/-- Constructive `LimbsBigInAdapter` for `.base (.nat b)` via `KernelPrim::klimbs_of_field`. -/
def LimbsBigInAdapter.ofFieldNat {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {b : Nat} (fc : FieldCompatible F) (c : KernelPrimContracts world) :
    LimbsBigInAdapter (F := F) P cert plan world (.base (.nat b)) where
  unwrapExpr := fun nm => .call "KernelPrim::klimbs_of_field" (some []) [.var nm]
  isPlain_unwrap := fun _ => rfl
  eval_unwrap := fun _ _ _ _ _ _ _ hlk hbtvr ev => by
    cases hbtvr with | @nat _ n hsmall =>
    obtain ⟨va, _, evA, calKof⟩ := evalExpr_call1_inv ev
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evA
    have hlt : n < natLimit := lt_of_lt_of_le hsmall (Nat.min_le_right _ _)
    obtain ⟨ext, hrc⟩ := c.klimbs_of_field_nat fc hlt calKof
    exact ⟨ext, n, rfl, hrc.toRepLimbs⟩

/-- Adapted `Limbs` output bridge under `BTVR`, supporting BOTH canonical `.bigNat` (identity)
and `.base (.nat bOut)` (`natLimit ≤ bOut`) via `KernelPrim::klimbs_to_field`
(matching `KernelPrimLink.lean:873`). -/
structure LimbsBigOutAdapter (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (world : World F) (rOut : BigRep) where
  wrapExpr : Aiur.Generic.Expr F → Aiur.Generic.Expr F
  isPlain_wrap : ∀ e, isPlainExpr e = true → isPlainExpr (wrapExpr e) = true
  eval_wrapN : ∀ (d : Nat) (locals : Environment F Nat) (e : Aiur.Generic.Expr F)
      {h h' : Heap F} {r : SourceValue F},
    EvalExprN world d [] locals (wrapExpr e) h r h' →
    ∃ p h1, EvalExprN world d [] locals e h p h1 ∧
      ∀ n : Nat, RepLimbsC h1 n p →
        Heap.Extends h1 h' ∧ BTVR P cert plan (bigFast P cert) h' rOut (.lit (.nat n)) r

/-- Constructive `LimbsBigOutAdapter` for canonical `.bigNat` (identity). -/
def LimbsBigOutAdapter.ofBigNat {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} : LimbsBigOutAdapter (F := F) P cert plan world .bigNat where
  wrapExpr := id
  isPlain_wrap := fun _ he => he
  eval_wrapN := fun _ _ _ _ _ _ ev =>
    ⟨_, _, ev, fun _ hrc => ⟨Heap.Extends.refl _, .bigNat hrc.toRepLimbs⟩⟩

/-- Constructive `LimbsBigOutAdapter` for `.base (.nat bOut)` (`natLimit ≤ bOut`) via
`KernelPrim::klimbs_to_field` (enforcing `n < natLimit` inside the chip!). -/
def LimbsBigOutAdapter.ofFieldNat {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {bOut : Nat} (c : KernelPrimContracts world) (hb : natLimit ≤ bOut) :
    LimbsBigOutAdapter (F := F) P cert plan world (.base (.nat bOut)) where
  wrapExpr := fun e => .call "KernelPrim::klimbs_to_field" (some []) [e]
  isPlain_wrap := fun _ he => by simp [isPlainExpr, isPlainList, he]
  eval_wrapN := fun _ _ _ _ _ _ ev => by
    obtain ⟨_, p, h1, _, evE, calKtf⟩ := evalExprN_call1_inv ev
    refine ⟨p, h1, evE, fun n hrc => ?_⟩
    obtain ⟨ext, hlt, rfl⟩ := c.klimbs_to_field n p h1 _ _ hrc.toRepLimbs calKtf.toEvalFn
    exact ⟨ext, .nat (by omega)⟩

/-- Lowered 2-field `DataDecl` layout for `Ix.Kernel.SignedNat` (`mk (neg : Enum_Bool, mag : Limbs)`),
unboxed, matching `KernelPrimLink.lean:905-938` (`findProd2Desc` + `findBoolEnumDesc`). -/
structure SignedNatDataLayout (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dInt : Nat) (cMk : CtorInfo) (idxMk : Nat) (eMk : IxCC.Lam.CtorInfo)
    (indBool : IxCC.Src.CId) (cFalse cTrue : CtorInfo) (idxFalse idxTrue : Nat)
    (eFalse eTrue : IxCC.Lam.CtorInfo) where
  D : DataDecl CtorKey
  ksBool : List CtorKey
  shNeg : Shape
  shMag : Shape
  hdata : cert.data? dInt = some D
  hnoPtr : (bigFast P cert).isPtrData dInt = false
  hCtor0 : D.ctors[0]? = some (cMk.key, [shNeg, shMag])
  hOneCtor : ∀ ci k fl, D.ctors[ci]? = some (k, fl) → ci = 0 ∧ k = cMk.key ∧ fl = [shNeg, shMag]
  atMk : P.ctors[idxMk]? = some eMk
  keyMk : eMk.key = cMk.key
  arityMk : eMk.arity = 2
  hNegRep : bigDataFieldRep plan (bigFast P cert) dInt 0 0 shNeg = .base (.enum indBool)
  hNegNoPtr : bigDataFieldNeedsPtr (bigFast P cert) dInt (.base (.enum indBool)) = false
  hMagRep : bigDataFieldRep plan (bigFast P cert) dInt 0 1 shMag = .bigNat
  henum : cert.enum? indBool = some ksBool
  hFalseMem : cFalse.key ∈ ksBool
  hTrueMem : cTrue.key ∈ ksBool
  hBoolCtors : ∀ k ∈ ksBool, k = cFalse.key ∨ k = cTrue.key
  hBoolCtorNameNe : ctorNameOf idxFalse cFalse.key ≠ ctorNameOf idxTrue cTrue.key
  atFalse : P.ctors[idxFalse]? = some eFalse
  atTrue : P.ctors[idxTrue]? = some eTrue
  keyFalse : eFalse.key = cFalse.key
  keyTrue : eTrue.key = cTrue.key
  arityFalse : eFalse.arity = 0
  arityTrue : eTrue.arity = 0
  hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
    P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
    e₁.key = e₂.key → idx₁ = idx₂

/-- Relational correspondence between a `Fir.Val` `SignedNat` (up to `CtorKey`) and `Ix.Kernel.SignedNat`. -/
def FirSignedNatVal (kMk kFalse kTrue : CtorKey) (v : IxCC.Fir.Val) (a : Ix.Kernel.SignedNat) : Prop :=
  ∃ cMk' cB', cMk'.key = kMk ∧ cB'.key = (if a.neg then kTrue else kFalse) ∧
    v = .ctor cMk' [.ctor cB' [], .lit (.nat a.mag)]

/-- Canonical `Fir.Val` for a `SignedNat`. -/
def firSignedNat (cMk cFalse cTrue : CtorInfo) (a : Ix.Kernel.SignedNat) : IxCC.Fir.Val :=
  .ctor cMk [if a.neg then .ctor cTrue [] else .ctor cFalse [], .lit (.nat a.mag)]

/-- Adapted `SignedNat` bridge under `BTVR` matching `KernelPrimLink.lean:905-938`
(`unwrapIntParam` + `wrapIntResult`) and accepting `RepSignedNatRaw` inputs (zero unproved
input-normalization preconditions). -/
structure SignedNatBigAdapter (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (world : World F) (rInt : BigRep) where
  firSignedNat : IxCC.Fir.Val → Ix.Kernel.SignedNat → Prop
  firOut : Ix.Kernel.SignedNat → IxCC.Fir.Val
  boundNames : String → List String
  unwrapWrap : String → Aiur.Generic.Expr F → Aiur.Generic.Expr F
  argExpr : String → Aiur.Generic.Expr F
  wrapResultExpr : Aiur.Generic.Expr F → Aiur.Generic.Expr F
  isPlain_unwrapWrap : ∀ nm body, isPlainExpr body = true → isPlainExpr (unwrapWrap nm body) = true
  isPlain_argExpr : ∀ nm, isPlainExpr (argExpr nm) = true
  isPlain_wrapResult : ∀ e, isPlainExpr e = true → isPlainExpr (wrapResultExpr e) = true
  not_mem_boundNames : ∀ nm, nm ∉ boundNames nm
  eval_unwrapN : ∀ (d : Nat) (nm : String) (locals : Environment F Nat)
      (body : Aiur.Generic.Expr F) {v : IxCC.Fir.Val} {w r : SourceValue F} {h h' : Heap F},
    locals.find? (·.1 == nm) = some (nm, w) →
    BTVR P cert plan (bigFast P cert) h rInt v w →
    EvalExprN world d [] locals (unwrapWrap nm body) h r h' →
    ∃ (prefixEnv : Environment F Nat) (a : Ix.Kernel.SignedNat),
      firSignedNat v a ∧
      (∀ p ∈ prefixEnv, p.1 ∈ boundNames nm) ∧
      EvalExprN world d [] (prefixEnv ++ locals) body h r h' ∧
      ∀ (env : Environment F Nat) {vArg : SourceValue F} {hA hB : Heap F},
        (∀ x ∈ boundNames nm, env.find? (·.1 == x) = (prefixEnv ++ locals).find? (·.1 == x)) →
        env.find? (·.1 == nm) = some (nm, w) →
        EvalExprN world d [] env (argExpr nm) hA vArg hB →
        Heap.Extends h hA →
        hB = hA ∧ RepSignedNatRaw hA a vArg
  eval_wrapResultN : ∀ (d : Nat) (locals : Environment F Nat) (e : Aiur.Generic.Expr F)
      {h h' : Heap F} {r : SourceValue F},
    EvalExprN world d [] locals (wrapResultExpr e) h r h' →
    ∃ vRaw h1, EvalExprN world d [] locals e h vRaw h1 ∧
      ∀ a : Ix.Kernel.SignedNat, RepSignedNat h1 a vRaw →
        h' = h1 ∧ BTVR P cert plan (bigFast P cert) h' rInt (firOut a) r

/-- Lift a canonical `SignedNatBigBridge` directly into `SignedNatBigAdapter` (identity wrap/unwrap). -/
def SignedNatBigAdapter.ofCanonical {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {rInt : BigRep}
    (iB : SignedNatBigBridge (F := F) P cert plan rInt) :
    SignedNatBigAdapter (F := F) P cert plan world rInt where
  firSignedNat := iB.firSignedNat
  firOut := iB.firOut
  boundNames := fun _ => []
  unwrapWrap := fun _ body => body
  argExpr := Aiur.Generic.Expr.var
  wrapResultExpr := id
  isPlain_unwrapWrap := fun _ _ hb => hb
  isPlain_argExpr := fun _ => rfl
  isPlain_wrapResult := fun _ he => he
  not_mem_boundNames := fun _ h => False.elim (List.not_mem_nil h)
  eval_unwrapN := fun _ _ _ _ {_ _ _ _ _} _ hbtvr ev => by
    obtain ⟨a, ha, hrA⟩ := iB.toSignedNat _ _ _ hbtvr
    refine ⟨[], a, ha, fun _ hp => False.elim (List.not_mem_nil hp), ev,
      fun env {_ _ _} _ hlkEnv evArg extHA => ?_⟩
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hlkEnv evArg
    exact ⟨rfl, KernelPrimSpec.repIntRaw_mono extHA (KernelPrimSpec.RepInt.toRaw hrA)⟩
  eval_wrapResultN := fun _ _ _ {_ _ _} ev =>
    ⟨_, _, ev, fun a hr => ⟨rfl, iB.ofSignedNat _ a _ hr⟩⟩

/-- **Constructive `SignedNatBigAdapter` (`C3d-1` + `C3d-6`)** for a lowered 2-field
`SignedNatDataLayout` (`D<dInt>::mk(Enum_Bool, Limbs)`), matching `KernelPrimLink.lean:905-938`. -/
def SignedNatBigAdapter.ofDataDecl {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {dInt idxMk idxFalse idxTrue : Nat} {indBool : IxCC.Src.CId}
    {cMk cFalse cTrue : CtorInfo} {eMk eFalse eTrue : IxCC.Lam.CtorInfo}
    (L : SignedNatDataLayout P cert plan dInt cMk idxMk eMk indBool cFalse cTrue idxFalse idxTrue eFalse eTrue) :
    SignedNatBigAdapter (F := F) P cert plan world (.base (.data dInt)) where
  firSignedNat := FirSignedNatVal cMk.key cFalse.key cTrue.key
  firOut := fun a => CodecBytesBoundSound.firSignedNat cMk cFalse cTrue (Ix.Kernel.SignedNat.norm a.neg a.mag)
  boundNames := fun nm => ["_kp_is_" ++ nm, "_kp_im_" ++ nm]
  unwrapWrap := fun nm body =>
    .letValue (.construct (.named (dataQName dInt) []) (ctorNameOf idxMk cMk.key)
        [.bind ("_kp_is_" ++ nm), .bind ("_kp_im_" ++ nm)])
      (.var nm) body
  argExpr := fun nm =>
    .tuple
      [ .matchValue (.var ("_kp_is_" ++ nm))
          [ (.construct (.named (enumQName indBool) []) (ctorNameOf idxFalse cFalse.key) [], .literal (0 : F))
          , (.construct (.named (enumQName indBool) []) (ctorNameOf idxTrue cTrue.key) [], .literal (1 : F)) ]
      , .var ("_kp_im_" ++ nm) ]
  wrapResultExpr := fun raw =>
    .letValue (.tuple [.bind "_kp_rs", .bind "_kp_rm"]) raw
      (.construct (dataQName dInt) (some []) (ctorNameOf idxMk cMk.key)
        [ .matchValue (.var "_kp_rs")
            [ (.literal (0 : F), .construct (enumQName indBool) (some []) (ctorNameOf idxFalse cFalse.key) [])
            , (.wildcard, .construct (enumQName indBool) (some []) (ctorNameOf idxTrue cTrue.key) []) ]
        , .var "_kp_rm" ])
  isPlain_unwrapWrap := fun _ _ hb => by simp [isPlainExpr, hb]
  isPlain_argExpr := fun _ => by simp [isPlainExpr, isPlainList, isPlainArms]
  isPlain_wrapResult := fun _ he => by simp [isPlainExpr, isPlainList, isPlainArms, he]
  not_mem_boundNames := fun nm h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h1 | h2
    · have hL := congrArg (fun s => s.toList.length) h1; simp [String.toList_append] at hL; omega
    · have hL := congrArg (fun s => s.toList.length) h2; simp [String.toList_append] at hL; omega
  eval_unwrapN := fun d nm locals body {v w r h h'} hlk hbtvr ev => by
    cases hbtvr with
    | dataPtrVal hp => rw [L.hnoPtr] at hp; cases hp
    | @dataVal _ ci D' cMk' fl' idxMk' eMk' fs ws _ hD' hct' atMk' keyMk' _ _ hfs =>
      rw [L.hdata] at hD'; injection hD' with hDEq; subst hDEq
      obtain ⟨rfl, hkMkEq, hflEq⟩ := L.hOneCtor ci cMk'.key fl' hct'
      subst hflEq
      have hidxEq : idxMk' = idxMk :=
        L.hCtorIdxInj idxMk' idxMk eMk' eMk atMk' L.atMk (keyMk'.trans (hkMkEq.trans L.keyMk.symm))
      subst hidxEq
      rcases ws with _ | ⟨wNeg, _ | ⟨pMag, _ | _⟩⟩
      · cases hfs
      · cases hfs with | consInline _ _ ht => cases ht | consPtr _ _ _ ht => cases ht
      · cases hfs with
        | consPtr hp _ _ _ => rw [L.hNegRep, L.hNegNoPtr] at hp; cases hp
        | consInline _ hNegBtvr htl1 =>
          cases htl1 with
          | consPtr hp _ _ _ => rw [L.hMagRep] at hp; cases hp
          | consInline _ hMagBtvr htl2 =>
            cases htl2
            rw [L.hNegRep] at hNegBtvr
            rw [L.hMagRep] at hMagBtvr
            cases hMagBtvr with | @bigNat mag _ hpMag =>
            cases hNegBtvr with
            | @enumVal _ ks' cB' idxB' eB' henum' hmemB' atB' keyB' _ =>
              rw [L.henum] at henum'; injection henum' with hksEq; subst hksEq
              cases ev with
              | letValue evVar hmatch evBody =>
                obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hlk evVar
                have hCtorD : constructorName [] (.named (dataQName dInt) []) = dataQName dInt := by
                  simp [constructorName, Generic.Ty.toCore, Instance.symbol]
                simp [World.matchPattern, matchPatternWith, hCtorD, hkMkEq, matchListWith] at hmatch
                subst hmatch
                let neg : Bool := decide (cB'.key = cTrue.key)
                have hBoolCase : (neg = false ∧ cB'.key = cFalse.key ∧ idxB' = idxFalse) ∨
                    (neg = true ∧ cB'.key = cTrue.key ∧ idxB' = idxTrue) := by
                  rcases L.hBoolCtors cB'.key hmemB' with hF | hT
                  · have hidxF := L.hCtorIdxInj idxB' idxFalse eB' eFalse atB' L.atFalse
                      (keyB'.trans (hF.trans L.keyFalse.symm))
                    by_cases hFT : cFalse.key = cTrue.key
                    · exfalso
                      have hidxFT := L.hCtorIdxInj idxFalse idxTrue eFalse eTrue L.atFalse L.atTrue
                        (L.keyFalse.trans (hFT.trans L.keyTrue.symm))
                      exact L.hBoolCtorNameNe (by rw [hidxFT, hFT])
                    · left; exact ⟨by simp [neg, hF, hFT], hF, hidxF⟩
                  · have hidxT := L.hCtorIdxInj idxB' idxTrue eB' eTrue atB' L.atTrue
                      (keyB'.trans (hT.trans L.keyTrue.symm))
                    right; exact ⟨by simp [neg, hT], hT, hidxT⟩
                have hKeyB : cB'.key = if neg then cTrue.key else cFalse.key := by
                  rcases hBoolCase with ⟨hN, hK, _⟩ | ⟨hN, hK, _⟩ <;> simp [hN, hK]
                let pfx : Environment F Nat :=
                  [("_kp_is_" ++ nm, .construct (enumQName indBool) (ctorNameOf idxB' cB'.key) []),
                   ("_kp_im_" ++ nm, pMag)]
                have hNeIsIm : ("_kp_is_" ++ nm) ≠ ("_kp_im_" ++ nm) := by
                  intro hEq; have hL := congrArg String.toList hEq; simp [String.toList_append] at hL
                refine ⟨pfx, ⟨neg, mag⟩, ⟨cMk', cB', hkMkEq, hKeyB, rfl⟩,
                  fun p hp => by simp [pfx] at hp; rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp,
                  evBody, fun env {vArg hA hB} hEnvLk _ evArg extHA => ?_⟩
                have hLkIs : env.find? (·.1 == "_kp_is_" ++ nm) =
                    some ("_kp_is_" ++ nm, .construct (enumQName indBool) (ctorNameOf idxB' cB'.key) []) := by
                  rw [hEnvLk ("_kp_is_" ++ nm) (by simp)]; simp [pfx]
                have hLkIm : env.find? (·.1 == "_kp_im_" ++ nm) = some ("_kp_im_" ++ nm, pMag) := by
                  rw [hEnvLk ("_kp_im_" ++ nm) (by simp)]; simp [pfx, beq_false_of_ne hNeIsIm]
                cases evArg with
                | tuple hargs =>
                  cases hargs with | cons evS hrest =>
                  cases hrest with | cons evM hnil =>
                  cases hnil
                  obtain ⟨vScrut, hm1, _, _, evScrut, hsel, evArm⟩ := evalExprN_match_inv evS
                  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLkIs evScrut
                  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hLkIm evM
                  have hCtorE : constructorName [] (.named (enumQName indBool) []) = enumQName indBool := by
                    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
                  rcases hBoolCase with ⟨hNeg, hKey, hIdx⟩ | ⟨hNeg, hKey, hIdx⟩
                  · rw [hIdx, hKey] at hsel
                    rcases selectArm_cons_inv hsel with ⟨hm0, rfl⟩ | ⟨hmiss0, _⟩
                    · simp [World.matchPattern, matchPatternWith, hCtorE, matchListWith] at hm0
                      subst hm0
                      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evArm
                      refine ⟨rfl, ?_⟩
                      have hraw := KernelPrimSpec.repSignedNatRaw_of_parts (F := F)
                        (a := ⟨neg, mag⟩) (KernelPrimSpec.repLimbs_mono extHA hpMag)
                      simpa [hNeg] using hraw
                    · simp [World.matchPattern, matchPatternWith, hCtorE, matchListWith] at hmiss0
                  · rw [hIdx, hKey] at hsel
                    rcases selectArm_cons_inv hsel with ⟨hm0, _⟩ | ⟨_, hsel1⟩
                    · exfalso
                      have hneB : (ctorNameOf idxTrue cTrue.key != ctorNameOf idxFalse cFalse.key) = true :=
                        bne_iff_ne.mpr L.hBoolCtorNameNe.symm
                      simp [World.matchPattern, matchPatternWith, hCtorE, hneB] at hm0
                    · rcases selectArm_cons_inv hsel1 with ⟨hm1, rfl⟩ | ⟨hmiss1, _⟩
                      · simp [World.matchPattern, matchPatternWith, hCtorE, matchListWith] at hm1
                        subst hm1
                        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv evArm
                        refine ⟨rfl, ?_⟩
                        have hraw := KernelPrimSpec.repSignedNatRaw_of_parts (F := F)
                          (a := ⟨neg, mag⟩) (KernelPrimSpec.repLimbs_mono extHA hpMag)
                        simpa [hNeg] using hraw
                      · simp [World.matchPattern, matchPatternWith, hCtorE, matchListWith] at hmiss1
      · cases hfs with
        | consInline _ _ ht => cases ht with | consInline _ _ ht2 => cases ht2 | consPtr _ _ _ ht2 => cases ht2
        | consPtr _ _ _ ht => cases ht with | consInline _ _ ht2 => cases ht2 | consPtr _ _ _ ht2 => cases ht2
  eval_wrapResultN := fun d locals e {h h' r} ev => by
    obtain ⟨vRs, vRm, h1, evE, evC⟩ := KernelPrimSpec.evalExprN_let_tuple2_inv ev
    refine ⟨.tuple [vRs, vRm], h1, evE, fun a hr => ?_⟩
    obtain ⟨a', pMag, hnorm', htoInt, hTup, hMagC⟩ := KernelPrimSpec.repSignedNat_to_norm hr
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTup
    obtain ⟨rfl, rfl⟩ := hTup
    have ha'Eq : a' = Ix.Kernel.SignedNat.norm a.neg a.mag :=
      KernelPrimSpec.signedNat_eq_of_toInt_eq hnorm'
        (fun h0 => by unfold Ix.Kernel.SignedNat.norm at h0 ⊢; split at h0 <;> simp_all)
        (htoInt.trans (Ix.Kernel.SignedNat.toInt_norm a.neg a.mag).symm)
    subst ha'Eq
    obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evC.toEvalExpr
    rcases vsC with _ | ⟨wS, _ | ⟨wM, _ | _⟩⟩
    · cases hargs
    · cases hargs with | cons _ hr => cases hr
    · cases hargs with | cons evS hrest =>
      cases hrest with | cons evM hnil =>
      cases hnil
      have hNeRsRm : ("_kp_rs" == "_kp_rm") = false := by decide
      have hLkRm : (("_kp_rs", .field (if (Ix.Kernel.SignedNat.norm a.neg a.mag).neg then (1 : F) else 0)) ::
          ("_kp_rm", vRm) :: locals).find? (·.1 == "_kp_rm") = some ("_kp_rm", vRm) := by
        simp [hNeRsRm]
      have hLkRs : (("_kp_rs", .field (if (Ix.Kernel.SignedNat.norm a.neg a.mag).neg then (1 : F) else 0)) ::
          ("_kp_rm", vRm) :: locals).find? (·.1 == "_kp_rs") =
          some ("_kp_rs", .field (if (Ix.Kernel.SignedNat.norm a.neg a.mag).neg then (1 : F) else 0)) := by
        simp
      obtain ⟨hwM, hhM⟩ := evalExpr_var_eq hLkRm evM
      subst hwM
      rw [hhM] at evS
      obtain ⟨vScr, hm1, evScr, hbr⟩ := evalExpr_match_lit_wild_inv evS
      obtain ⟨hvScr, hhScr⟩ := evalExpr_var_eq hLkRs evScr
      subst hvScr
      rw [← hhScr] at hbr
      have hSOut : h' = h1 ∧
          BTVR P cert plan (bigFast P cert) h1 (bigDataFieldRep plan (bigFast P cert) dInt 0 0 L.shNeg)
            (if (Ix.Kernel.SignedNat.norm a.neg a.mag).neg then .ctor cTrue [] else .ctor cFalse [])
            wS := by
        rw [L.hNegRep]
        cases hNeg : (Ix.Kernel.SignedNat.norm a.neg a.mag).neg
        · simp only [hNeg, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
          rcases hbr with ⟨_, evArm⟩ | ⟨hne, _⟩
          · obtain ⟨_, ha0, rfl⟩ := evalExpr_construct_some_nil_inv evArm
            cases ha0
            exact ⟨rfl, BTVR.enumVal L.henum L.hFalseMem L.atFalse L.keyFalse L.arityFalse⟩
          · exact absurd rfl hne
        · simp only [hNeg, ↓reduceIte] at hbr ⊢
          rcases hbr with ⟨h10, _⟩ | ⟨_, evArm⟩
          · exact absurd (Value.field.inj h10) one_ne_zero
          · obtain ⟨_, ha0, rfl⟩ := evalExpr_construct_some_nil_inv evArm
            cases ha0
            exact ⟨rfl, BTVR.enumVal L.henum L.hTrueMem L.atTrue L.keyTrue L.arityTrue⟩
      obtain ⟨rfl, hNegOut⟩ := hSOut
      refine ⟨rfl, .dataVal L.hnoPtr L.hdata L.hCtor0 L.atMk L.keyMk
        (by simp [L.arityMk]) (by simp [L.arityMk]) ?_⟩
      exact .consInline (by rw [L.hNegRep]; exact L.hNegNoPtr) hNegOut <|
        .consInline (by rw [L.hMagRep]; rfl) (by rw [L.hMagRep]; exact .bigNat hMagC.toRepLimbs) .nil
    · cases hargs with | cons _ h1 => cases h1 with | cons _ h2 => cases h2

omit [DecidableEq F] in
/-- Convert `TVR` on a `.w8`-headed `DataByteListLayout` directly to `WitnessIO.DataByteListRel`
and `FirByteListVal` (used to wire `WitnessIO.dataByteListToStream_sound` directly without
needing `CodecPrimLink`). -/
theorem TVR_to_DataByteListRel_of_w8 {P : Program} {cert : ShapeCert}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hw8 : repOf P cert (scanFeatures P) L.shHead = .w8)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    {h : Heap F} (fv : IxCC.Fir.Val) {w : SourceValue F}
    (htvr : TVR P cert (scanFeatures P) h (.data dByte) fv w) :
    ∃ bs : List UInt8, FirByteListVal cNil.key cCons.key bs fv ∧
      DataByteListRel (dataQName dByte) (ctorNameOf idxNil cNil.key)
        (ctorNameOf idxCons cCons.key) h bs w := by
  match fv with
  | .erased | .lit _ => cases htvr
  | .ctor c fs =>
    cases htvr with
    | dataPtrVal hp => rw [L.hnoPtr] at hp; cases hp
    | @dataVal _ D' _ fl' idx' e' _ ws _ hD' hct' atIdx' keyEq' _ _ hfs =>
      rw [L.hdata] at hD'; injection hD' with hDEq; subst hDEq
      rcases L.hTwoCtors c.key fl' hct' with ⟨hkNil, hflNil⟩ | ⟨hkCons, hflCons⟩
      · subst hflNil
        cases hfs
        have hidx : idx' = idxNil :=
          hCtorIdxInj idx' idxNil e' eNil atIdx' L.atNil (keyEq'.trans (hkNil.trans L.keyNil.symm))
        subst hidx; rw [hkNil]
        exact ⟨[], .nil hkNil, .nil⟩
      · subst hflCons
        have hfsLen : ∃ vHd vTl, fs = [vHd, vTl] := by
          cases hfs with
          | consPtr hp _ _ _ => rw [hw8] at hp; cases hp
          | consInline _ _ htl1 =>
            cases htl1 with
            | consInline hnp _ _ => rw [L.hTailRep, L.hTailPtr] at hnp; cases hnp
            | consPtr _ _ _ htl2 => cases htl2; exact ⟨_, _, rfl⟩
        obtain ⟨vHd, vTl, hfsEq⟩ := hfsLen
        rw [hfsEq] at hfs
        cases hfs with
        | consPtr hp _ _ _ => rw [hw8] at hp; cases hp
        | consInline _ hHd htl1 =>
          cases htl1 with
          | consInline hnp _ _ => rw [L.hTailRep, L.hTailPtr] at hnp; cases hnp
          | consPtr _ hat hTl htl2 =>
            cases htl2
            rw [hw8] at hHd
            rw [L.hTailRep] at hTl
            cases hHd with | @w8 n hn =>
            obtain ⟨bsTl, hFirTl, hRelTl⟩ := TVR_to_DataByteListRel_of_w8 L hw8 hCtorIdxInj vTl hTl
            have hidx : idx' = idxCons :=
              hCtorIdxInj idx' idxCons e' eCons atIdx' L.atCons (keyEq'.trans (hkCons.trans L.keyCons.symm))
            let b : UInt8 := UInt8.ofNat n
            have hbNat : b.toNat = n := by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]
            refine ⟨b :: bsTl, by rw [hfsEq, ← hbNat]; exact .cons hkCons hFirTl, ?_⟩
            rw [hidx, hkCons, ← hbNat]
            cases hRelTl with
            | nil => simpa using DataByteListRel.cons (b := b) hat .nil
            | cons h1 h2 => simpa using DataByteListRel.cons (b := b) hat (.cons h1 h2)
termination_by sizeOf fv
decreasing_by
  rw [hfsEq, IxCC.Fir.Val.ctor.sizeOf_spec, List.cons.sizeOf_spec, List.cons.sizeOf_spec]
  omega

/-- Associated `WitnessIO.DataByteListDesc` for a `DataByteListLayout`. -/
def DataByteListLayout.toWitnessDesc {P : Program} {cert : ShapeCert} {dByte idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (_ : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons) :
    WitnessIO.DataByteListDesc :=
  { enumName := dataName dByte
    nilCtor := ctorNameOf idxNil cNil.key
    consCtor := ctorNameOf idxCons cCons.key }

/-- Constructive `StreamInBridge` using `WitnessIO.dataByteListToStream` (`Prog::_ixvm_<D>_to_stream`,
matching `CompressionIntrinsics.lean:787` and `KernelPrimLink.lean:825`). -/
def StreamInBridge.ofWitnessIOW8 {P : Program} {cert : ShapeCert} {world : World F}
    (fc : FieldCompatible F) (hix : WitnessIO.IxVMIOWorld world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hw8 : repOf P cert (scanFeatures P) L.shHead = .w8)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    (hNoColFn : hasDoubleColon (WitnessIO.dataByteListToStreamName L.toWitnessDesc).toList = false)
    (hfn : WorldHasFn world (qualified (WitnessIO.dataByteListToStreamName L.toWitnessDesc)) ["xs"]
      (qualifyExprF F (WitnessIO.dataByteListToStreamBody L.toWitnessDesc))) :
    StreamInBridge P cert world (.data dByte) where
  firBytes := fun v bs => FirByteListVal cNil.key cCons.key bs v
  unwrapExpr := fun nm => .call (qualified (WitnessIO.dataByteListToStreamName L.toWitnessDesc)) (some []) [.var nm]
  isPlain_unwrap := fun _ => by simp [isPlainExpr, isPlainList]
  eval_unwrap := fun _ _ _ _ _ _ _ hlk htvr ev => by
    obtain ⟨va, _, evA, evCal⟩ := evalExpr_call1_inv ev
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evA
    obtain ⟨bs, hFir, hDataRel⟩ := TVR_to_DataByteListRel_of_w8 L hw8 hCtorIdxInj _ htvr
    have hno : hasDoubleColon L.toWitnessDesc.enumName.toList = false := hasDoubleColon_dataName dByte
    have hInj : ∀ a b : Nat, a < 256 → b < 256 → (a : F) = (b : F) → a = b :=
      fun a b ha hb hEq => fc.natCast_inj56 (lt_trans ha (by decide)) (lt_trans hb (by decide)) hEq
    obtain ⟨ext, hStr⟩ := WitnessIO.dataByteListToStream_sound hix hInj hno hNoColFn hfn
      (by simpa [DataByteListLayout.toWitnessDesc, dataQName] using hDataRel) evCal
    exact ⟨ext, bs, hFir, hStr⟩

/-- Constructive `StreamOutBridge` using `WitnessIO.streamToDataByteList` (`Prog::_ixvm_stream_to_<D>`,
matching `KernelPrimLink.lean:895`). -/
def StreamOutBridge.ofWitnessIO {P : Program} {cert : ShapeCert} {world : World F}
    (hix : WitnessIO.IxVMIOWorld world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hNoColFn : hasDoubleColon (WitnessIO.streamToDataByteListName L.toWitnessDesc).toList = false)
    (hfn : WorldHasFn world (qualified (WitnessIO.streamToDataByteListName L.toWitnessDesc)) ["s"]
      (qualifyExprF F (WitnessIO.streamToDataByteListBody L.toWitnessDesc))) :
    StreamOutBridge P cert world (.data dByte) where
  firOut := firByteList cNil cCons
  wrapExpr := fun e => .call (qualified (WitnessIO.streamToDataByteListName L.toWitnessDesc)) (some []) [e]
  isPlain_wrap := fun _ he => by simp [isPlainExpr, isPlainList, he]
  eval_wrapN := fun _ _ _ _ _ _ ev => by
    obtain ⟨_, sPtr, h1, _, evE, evCal⟩ := evalExprN_call1_inv ev
    refine ⟨sPtr, h1, evE, fun bs hbs => ?_⟩
    have hno : hasDoubleColon L.toWitnessDesc.enumName.toList = false := hasDoubleColon_dataName dByte
    obtain ⟨ext, hdata⟩ := WitnessIO.streamToDataByteList_sound hix hno hNoColFn hfn hbs evCal.toEvalFn
    exact ⟨ext, DataByteListRel_to_TVR L (by simpa [DataByteListLayout.toWitnessDesc, dataQName] using hdata)⟩

/-- Adapted `Bytes::Stream` bridge under `BTVR`, matching `KernelPrimLink.lean:825, 895`
(supports `WitnessIO` `DataByteList`, `CodecPrimLink` `DataByteList`, and canonical `Bytes::Stream`). -/
structure ByteStreamBigAdapter (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (world : World F) (rStream : BigRep) where
  firBytes : IxCC.Fir.Val → List UInt8 → Prop
  firOut : List UInt8 → IxCC.Fir.Val
  unwrapExpr : String → Aiur.Generic.Expr F
  wrapExpr : Aiur.Generic.Expr F → Aiur.Generic.Expr F
  isPlain_unwrap : ∀ nm, isPlainExpr (unwrapExpr nm) = true
  isPlain_wrap : ∀ e, isPlainExpr e = true → isPlainExpr (wrapExpr e) = true
  eval_unwrap : ∀ (nm : String) (locals : Environment F Nat)
      {v : IxCC.Fir.Val} {w sPtr : SourceValue F} {h h' : Heap F},
    locals.find? (·.1 == nm) = some (nm, w) →
    BTVR P cert plan (bigFast P cert) h rStream v w →
    EvalExpr world [] locals (unwrapExpr nm) h sPtr h' →
    Heap.Extends h h' ∧ ∃ bs : List UInt8, firBytes v bs ∧ ByteStreamRel h' bs sPtr
  eval_wrapN : ∀ (d : Nat) (locals : Environment F Nat) (e : Aiur.Generic.Expr F)
      {h h' : Heap F} {r : SourceValue F},
    EvalExprN world d [] locals (wrapExpr e) h r h' →
    ∃ sPtr h1, EvalExprN world d [] locals e h sPtr h1 ∧
      ∀ bs : List UInt8, ByteStreamRel h1 bs sPtr →
        Heap.Extends h1 h' ∧ BTVR P cert plan (bigFast P cert) h' rStream (firOut bs) r

/-- Lift any `StreamInBridge` + `StreamOutBridge` on a `CleanBaseRep` into `ByteStreamBigAdapter`. -/
def ByteStreamBigAdapter.ofStreamBridges {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {r : Rep} {dids : List Nat}
    (hclean : DataIdsSlotClean P cert plan dids) (hcr : CleanBaseRep dids r)
    (sIn : StreamInBridge P cert world r) (sOut : StreamOutBridge P cert world r) :
    ByteStreamBigAdapter (F := F) P cert plan world (.base r) where
  firBytes := sIn.firBytes
  firOut := sOut.firOut
  unwrapExpr := sIn.unwrapExpr
  wrapExpr := sOut.wrapExpr
  isPlain_unwrap := sIn.isPlain_unwrap
  isPlain_wrap := sOut.isPlain_wrap
  eval_unwrap := fun nm locals _ _ _ _ _ hlk hbtvr ev =>
    sIn.eval_unwrap nm locals hlk (tvr_of_btvr_slotClean hclean hcr hbtvr) ev
  eval_wrapN := fun d locals e _ _ _ ev => by
    obtain ⟨sPtr, h1, evE, hcont⟩ := sOut.eval_wrapN d locals e ev
    refine ⟨sPtr, h1, evE, fun bs hbs => ?_⟩
    obtain ⟨ext, htvr⟩ := hcont bs hbs
    exact ⟨ext, btvr_of_tvr_slotClean hclean hcr htvr⟩

/-- **Constructive `ByteStreamBigAdapter` (`C3d-1` + `C3d-6`)** via `WitnessIO` (`_ixvm_<D>_to_stream`
and `_ixvm_stream_to_<D>`), matching `KernelPrimLink.lean:825, 895`. -/
def ByteStreamBigAdapter.ofWitnessIODataByteList {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {dids : List Nat}
    (fc : FieldCompatible F) (hix : WitnessIO.IxVMIOWorld world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hclean : DataIdsSlotClean P cert plan dids) (hdMem : dByte ∈ dids)
    (hw8 : repOf P cert (scanFeatures P) L.shHead = .w8)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    (hNoColTo : hasDoubleColon (WitnessIO.dataByteListToStreamName L.toWitnessDesc).toList = false)
    (hNoColFrom : hasDoubleColon (WitnessIO.streamToDataByteListName L.toWitnessDesc).toList = false)
    (hfnTo : WorldHasFn world (qualified (WitnessIO.dataByteListToStreamName L.toWitnessDesc)) ["xs"]
      (qualifyExprF F (WitnessIO.dataByteListToStreamBody L.toWitnessDesc)))
    (hfnFrom : WorldHasFn world (qualified (WitnessIO.streamToDataByteListName L.toWitnessDesc)) ["s"]
      (qualifyExprF F (WitnessIO.streamToDataByteListBody L.toWitnessDesc))) :
    ByteStreamBigAdapter (F := F) P cert plan world (.base (.data dByte)) :=
  ByteStreamBigAdapter.ofStreamBridges hclean hdMem
    (StreamInBridge.ofWitnessIOW8 fc hix L hw8 hCtorIdxInj hNoColTo hfnTo)
    (StreamOutBridge.ofWitnessIO hix L hNoColFrom hfnFrom)

/-- **Constructive `ByteStreamBigAdapter`** via `CodecPrimLink` (`_codec_<D>_to_stream` /
`_codec_stream_to_<D>`). -/
def ByteStreamBigAdapter.ofCodecDataByteList {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {dids : List Nat}
    (fc : FieldCompatible F) (base : CodecPrimBaseContracts world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hclean : DataIdsSlotClean P cert plan dids) (hdMem : dByte ∈ dids)
    (hfnTo : WorldHasFn world (qualified (codecDataByteListToStreamName L.toDesc)) ["xs"]
      (qualifyExprF F (codecDataByteListToStreamBody L.toDesc .field)))
    (hfnFrom : WorldHasFn world (qualified (codecStreamToDataByteListName L.toDesc)) ["s"]
      (qualifyExprF F (codecStreamToDataByteListBody L.toDesc .field))) :
    ByteStreamBigAdapter (F := F) P cert plan world (.base (.data dByte)) :=
  ByteStreamBigAdapter.ofStreamBridges hclean hdMem
    (StreamInBridge.ofDataByteList fc base L hfnTo)
    (StreamOutBridge.ofDataByteList base L hfnFrom)

/-- Lift a canonical `ByteStreamBigBridge` directly into `ByteStreamBigAdapter` (identity wrap/unwrap). -/
def ByteStreamBigAdapter.ofCanonical {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {rStream : BigRep}
    (sB : ByteStreamBigBridge (F := F) P cert plan rStream) :
    ByteStreamBigAdapter (F := F) P cert plan world rStream where
  firBytes := sB.firBytes
  firOut := sB.firOut
  unwrapExpr := Aiur.Generic.Expr.var
  wrapExpr := id
  isPlain_unwrap := fun _ => rfl
  isPlain_wrap := fun _ he => he
  eval_unwrap := fun _ _ _ _ _ _ _ hlk hbtvr ev => by
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk ev
    exact ⟨Heap.Extends.refl _, sB.toStream _ _ _ hbtvr⟩
  eval_wrapN := fun _ _ _ _ _ _ ev =>
    ⟨_, _, ev, fun bs hbs => ⟨Heap.Extends.refl _, sB.ofStream _ bs _ hbs⟩⟩

/-- **Constructive `CharBigInBridge` (`C3d-1`)** for `.base (.nat bCh)` with `bCh ≤ 55296`
(BMP non-surrogate scalar range where every `n < min bCh natLimit` is a valid Unicode `Char`). -/
def CharBigInBridge.ofBmpNat {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {bCh : Nat}
    (hb : bCh ≤ 55296) : CharBigInBridge (F := F) P cert plan (.base (.nat bCh)) where
  firChar := fun v ch => v = .lit (.nat ch.toNat)
  toChar := fun _ v w hbtvr => by
    cases hbtvr with | @nat _ n hsmall =>
    have hlt55 : n < 55296 := lt_of_lt_of_le hsmall (le_trans (Nat.min_le_left _ _) hb)
    have hltU32 : n < UInt32.size := lt_trans hlt55 (by decide)
    let ch : Char := ⟨UInt32.ofNat n, Or.inl (by simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hltU32]; omega)⟩
    have hchNat : ch.toNat = n := by
      simp [ch, Char.toNat, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hltU32]
    exact ⟨ch, by rw [hchNat], by rw [hchNat]⟩

/-- Adapted `Char` codepoint input bridge under `BTVR` matching `KernelPrimLink.lean:1115-1126`
(supports `.base (.nat b)` directly and `.bigNat` via `KernelPrim::klimbs_to_field`). -/
structure CharBigInAdapter (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (world : World F) (rCh : BigRep) where
  firChar : IxCC.Fir.Val → Char → Prop
  unwrapExpr : String → Aiur.Generic.Expr F
  isPlain_unwrap : ∀ nm, isPlainExpr (unwrapExpr nm) = true
  eval_unwrap : ∀ (nm : String) (locals : Environment F Nat)
      {v : IxCC.Fir.Val} {w vCp : SourceValue F} {h h' : Heap F},
    locals.find? (·.1 == nm) = some (nm, w) →
    BTVR P cert plan (bigFast P cert) h rCh v w →
    EvalExpr world [] locals (unwrapExpr nm) h vCp h' →
    Heap.Extends h h' ∧ ∃ ch : Char, firChar v ch ∧ vCp = .field (ch.toNat : F)

/-- Lift any `CharBigInBridge` (including `CharBigInBridge.ofBmpNat`) into `CharBigInAdapter`. -/
def CharBigInAdapter.ofBridge {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {rCh : BigRep}
    (cB : CharBigInBridge (F := F) P cert plan rCh) :
    CharBigInAdapter (F := F) P cert plan world rCh where
  firChar := cB.firChar
  unwrapExpr := Aiur.Generic.Expr.var
  isPlain_unwrap := fun _ => rfl
  eval_unwrap := fun _ _ _ _ _ _ _ hlk hbtvr ev => by
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk ev
    exact ⟨Heap.Extends.refl _, cB.toChar _ _ _ hbtvr⟩

/-! ### Section 9.4: Certified-Linker BLAKE3 Stream Templates (`C3d-4`, Zero False `hNative`/`hInput`) -/

omit [DecidableEq F] in
private theorem dataByteListRel_mono {enumName nilCtor consCtor : String}
    {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂) :
    ∀ {bs : List UInt8} {w : SourceValue F},
      DataByteListRel enumName nilCtor consCtor h₁ bs w →
      DataByteListRel enumName nilCtor consCtor h₂ bs w
  | _, _, .nil => .nil
  | _, _, .cons hat htl => .cons (ext.getElem?_eq hat) (dataByteListRel_mono ext htl)

omit [DecidableEq F] in
private theorem dataByteListRel_type {enumName nilCtor consCtor : String}
    {h : Heap F} {bs : List UInt8} {w : SourceValue F}
    (hr : DataByteListRel enumName nilCtor consCtor h bs w) :
    w.type = .enum enumName := by
  cases hr <;> simp

private def fields32ToDataByteListAuxLocal (d : WitnessIO.DataByteListDesc) (fsVar : String) :
    Nat → Lower.Expr
  | 0 => .construct d.enumName (some []) d.nilCtor []
  | k + 1 =>
    let idx := 31 - k
    .construct d.enumName (some []) d.consCtor
      [.index (Lower.vE fsVar) idx, .store (fields32ToDataByteListAuxLocal d fsVar k)]

private theorem evalExpr_fields32ToDataByteListAuxLocal_sound {world : World F}
    {d : WitnessIO.DataByteListDesc} (hNoCol : hasDoubleColon d.enumName.toList = false)
    {fsVar : String} {locals : Environment F Nat} {addr : Blake3.Pure.Digest}
    (hlk : locals.find? (·.1 == fsVar) =
      some (fsVar, .tuple ((Aiur.Library.Blake3.addressToFields F addr).toList.map .field))) :
    ∀ (k : Nat), k ≤ 32 → ∀ {h h' : Heap F} {r : SourceValue F},
      EvalExpr world [] locals (qualifyExprF F (fields32ToDataByteListAuxLocal d fsVar k)) h r h' →
      Heap.Extends h h' ∧
      DataByteListRel (Lower.qualified d.enumName) d.nilCtor d.consCtor h'
        (addr.toList.drop (32 - k)) r
  | 0, _, h, h', r, ev => by
    simp only [fields32ToDataByteListAuxLocal, qualifyExprF, Lower.qualifyExpr,
      Aiur.Generic.Expr.map, List.map, Lower.qualifyName, hNoCol, Bool.false_eq_true, ↓reduceIte] at ev
    obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_some_nil_inv ev
    cases hargs
    have hdrop : addr.toList.drop 32 = [] := by simp [List.drop_eq_nil_iff]
    exact ⟨Heap.Extends.refl _, by rw [hdrop]; exact .nil⟩
  | k + 1, hk, h, h', r, ev => by
    simp only [fields32ToDataByteListAuxLocal, qualifyExprF, Lower.qualifyExpr, Lower.vE,
      Aiur.Generic.Expr.map, List.map, Lower.qualifyName, hNoCol, Bool.false_eq_true, ↓reduceIte] at ev
    obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_some_nil_inv ev
    cases hargs with | cons evIdx hrest =>
    cases hrest with | cons evSt hnil =>
    cases hnil
    obtain ⟨_, evV, hproj⟩ := evalExpr_index_inv evIdx
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evV
    have hidxLt : 31 - k < 32 := by omega
    simp only [projectValue, Aiur.Library.Blake3.addressToFields] at hproj
    rw [List.getElem?_eq_getElem (by simp; omega)] at hproj
    simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_map,
      pure, Except.pure, Except.ok.injEq] at hproj
    subst hproj
    obtain ⟨vTail, h1, evSub, rfl, rfl⟩ := evalExpr_store_inv evSt
    obtain ⟨extSub, hRelSub⟩ := evalExpr_fields32ToDataByteListAuxLocal_sound hNoCol hlk k (by omega) evSub
    have hTy : vTail.type = .enum (Lower.qualified d.enumName) := dataByteListRel_type hRelSub
    have hDropEq : addr.toList.drop (32 - (k + 1)) = (addr[31 - k]'hidxLt) :: addr.toList.drop (32 - k) := by
      have h1 : 32 - (k + 1) = 31 - k := by omega
      have h2 : 32 - k = (31 - k) + 1 := by omega
      rw [h1, h2, List.drop_eq_getElem_cons (by simp; omega)]
      simp
    have hat : (h1 ++ [vTail])[h1.length]? = some vTail := by simp
    refine ⟨extSub.trans (Heap.Extends.snoc h1 vTail), ?_⟩
    rw [hDropEq, hTy]
    exact .cons hat (dataByteListRel_mono (Heap.Extends.snoc h1 vTail) hRelSub)

/-- Certified soundness of `WitnessIO.fields32ToDataByteListExpr` (exact output of
`CompressionIntrinsics.lean:791-794`): builds a 32-byte `DataByteListRel` from `[Field; 32]`. -/
theorem evalExpr_fields32ToDataByteListExpr_sound {world : World F}
    {d : WitnessIO.DataByteListDesc} (hNoCol : hasDoubleColon d.enumName.toList = false)
    {fsVar : String} {locals : Environment F Nat} {addr : Blake3.Pure.Digest}
    (hlk : locals.find? (·.1 == fsVar) =
      some (fsVar, .tuple ((Aiur.Library.Blake3.addressToFields F addr).toList.map .field)))
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (WitnessIO.fields32ToDataByteListExpr d fsVar)) h r h') :
    Heap.Extends h h' ∧
    DataByteListRel (Lower.qualified d.enumName) d.nilCtor d.consCtor h' addr.toList r := by
  have heq : WitnessIO.fields32ToDataByteListExpr d fsVar = fields32ToDataByteListAuxLocal d fsVar 32 := rfl
  rw [heq] at ev
  simpa using evalExpr_fields32ToDataByteListAuxLocal_sound hNoCol hlk 32 (Nat.le_refl _) ev

omit [Field F] [DecidableEq F] in
private theorem find?_cons_self {x : String} {v : SourceValue F} {rest : Environment F Nat} :
    ((x, v) :: rest).find? (·.1 == x) = some (x, v) := by
  simp

private theorem blake3_hash_certified_core {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack : Nat} {rIn : Rep} {dOut idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    {outExpr : Aiur.Generic.Expr F}
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (LOut : DataByteListLayout P cert dOut cNil cCons idxNil idxCons eNil eCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_fs")
        (.call "Blake3::address_to_fields" (some [])
          [.call "Blake3::digest_bytes" (some [])
            [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
        outExpr))
    (hplainOut : isPlainExpr outExpr = true)
    (hOutSound : ∀ (locals : Environment F Nat) (addr : Blake3.Pure.Digest)
        (h1 : Heap F) (r : SourceValue F) (h' : Heap F),
      locals.find? (·.1 == "_b3_fs") =
        some ("_b3_fs", .tuple ((Aiur.Library.Blake3.addressToFields F addr).toList.map .field)) →
      EvalExpr s.world [] locals outExpr h1 r h' →
      Heap.Extends h1 h' ∧
        DataByteListRel (dataQName dOut) (ctorNameOf idxNil cNil.key) (ctorNameOf idxCons cCons.key) h'
          addr.toList r)
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      bytes.length ≤ 64 * (d' + 1) →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] =
          .ok (firByteList cNil cCons (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes)).toList)) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) slope slack := by
  have lib := Blake3Spec.blake3LibraryWorld_of_check hchk
  have hb3 := Blake3Spec.Blake3Contracts.ofCheck64 fc hchk
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun d' vs v =>
      ∃ v0 bytes, vs = [v0] ∧ sIn.firBytes v0 bytes ∧ bytes.length ≤ 64 * (d' + 1) ∧
        v = firByteList cNil cCons (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes)).toList)
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨v0, bytes, hvs, hfb, hlen, hv⟩ => by rw [hvs, hv]; exact hBody d' v0 bytes hfb hlen)
    BoundLink.evalFnN_redirect_refl
  have htvrs := hslots.params_to_tvr fd hfun h vs ws hbtvrs
  rw [hParam fd hfun] at htvrs
  cases htvrs with | cons htvr0 t0 =>
  cases t0
  have hplain : isPlainExpr (.letValue (.bind "_b3_fs")
      (.call "Blake3::address_to_fields" (some [])
        [.call "Blake3::digest_bytes" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
      outExpr) = true := by
    simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hplainOut]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vFs, h1, evFs, evOut⟩ := Backward.evalExprN_let_bind_inv evBody
  obtain ⟨_, vDig, _, _, evDig, calA2F⟩ := evalExprN_call1_inv evFs
  obtain ⟨_, vHash, _, _, evHash, calDig⟩ := evalExprN_call1_inv evDig
  obtain ⟨dHash, vStream, _, hltHash, evUnwrap, calHash⟩ := evalExprN_call1_inv evHash
  obtain ⟨_, bytes, hfb, hStream⟩ := sIn.eval_unwrap argNm [(argNm, _)] (by simp) htvr0 evUnwrap.toEvalExpr
  have hLenBound : bytes.length ≤ 64 * (d' + 1) := by
    have hB := eval_blake3_hash_N_bound lib hStream calHash
    omega
  obtain ⟨_, rfl⟩ := hb3.hash hStream calHash.toEvalFn
  obtain ⟨rfl, rfl⟩ := hb3.digest_bytes calDig.toEvalFn
  obtain ⟨rfl, rfl⟩ := hb3.address_to_fields_digestV calA2F.toEvalFn
  obtain ⟨_, hDataRel⟩ := hOutSound _ _ _ _ _ find?_cons_self evOut.toEvalExpr
  have htvrOut : TVR P cert (scanFeatures P) h' (funRetRep P cert g)
      (firByteList cNil cCons (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes)).toList) r := by
    rw [hRet]
    exact DataByteListRel_to_TVR LOut hDataRel
  exact ⟨firByteList cNil cCons (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes)).toList,
    ⟨_, bytes, rfl, hfb, hLenBound, rfl⟩, hslots.ret_to_btvr h' _ r htvrOut⟩

/-- **S7-3 `blake3.hash` Certified-Linker Template (`C3d-4`, Unconditional `hashModel`, ZERO `hNative`):**
matches `CompressionIntrinsics.lean:791-794` (`let _b3_fs = Blake3::address_to_fields (Blake3::digest_bytes (Blake3::hash bsStream)) in fields32ToDataByteListExpr ... "_b3_fs"`)
with `chip := qualified (funName g)` directly (reflexive `hRed`) and zero false `hNative` hypothesis. -/
theorem blake3_hash_certified_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack : Nat} {rIn : Rep} {dOut idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (LOut : DataByteListLayout P cert dOut cNil cCons idxNil idxCons eNil eCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_fs")
        (.call "Blake3::address_to_fields" (some [])
          [.call "Blake3::digest_bytes" (some [])
            [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
        (qualifyExprF F (WitnessIO.fields32ToDataByteListExpr LOut.toWitnessDesc "_b3_fs"))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      bytes.length ≤ 64 * (d' + 1) →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] =
          .ok (firByteList cNil cCons (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes)).toList)) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) slope slack :=
  blake3_hash_certified_core fc hchk hslots sIn LOut hwf
    ((isPlainExpr_qualifyExprF _).trans (WitnessIO.isPlainExpr_fields32ToDataByteListExpr LOut.toWitnessDesc "_b3_fs"))
    (fun _ _ _ _ _ hlk ev =>
      evalExpr_fields32ToDataByteListExpr_sound (hasDoubleColon_dataName dOut) hlk ev)
    hParam hRet hBody

private theorem blake3_hash_certified_below_core {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    {outExpr : Aiur.Generic.Expr F}
    (hMax : maxDepth ≤ 2 ^ 57)
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (LOut : DataByteListLayout P cert dOut cNil cCons idxNil idxCons eNil eCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_fs")
        (.call "Blake3::address_to_fields" (some [])
          [.call "Blake3::digest_bytes" (some [])
            [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
        outExpr))
    (hplainOut : isPlainExpr outExpr = true)
    (hOutSound : ∀ (locals : Environment F Nat) (addr : Blake3.Pure.Digest)
        (h1 : Heap F) (r : SourceValue F) (h' : Heap F),
      locals.find? (·.1 == "_b3_fs") =
        some ("_b3_fs", .tuple ((Aiur.Library.Blake3.addressToFields F addr).toList.map .field)) →
      EvalExpr s.world [] locals outExpr h1 r h' →
      Heap.Extends h1 h' ∧
        DataByteListRel (dataQName dOut) (ctorNameOf idxNil cNil.key) (ctorNameOf idxCons cCons.key) h'
          addr.toList r)
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      bytes.length ≤ 64 * (d' + 1) → d' < maxDepth →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (firByteList cNil cCons (Blake3.Pure.digest bytes).toList)) :
    BigBoundSoundRelativeBelow P cert plan s.world g (qualified (funName g)) slope slack maxDepth := by
  have lib := Blake3Spec.blake3LibraryWorld_of_check hchk
  have hb3 := Blake3Spec.Blake3Contracts.ofCheck64 fc hchk
  refine ⟨fun d' vs v =>
      ∃ v0 bytes, vs = [v0] ∧ sIn.firBytes v0 bytes ∧
        bytes.length ≤ 64 * (d' + 1) ∧ d' < maxDepth ∧
        v = firByteList cNil cCons (Blake3.Pure.digest bytes).toList,
    fun fd hfun d' hdLt vs ws h r h' hbtvrs _ evN => ?_,
    fun d' _ _ ⟨v0, bytes, hvs, hfb, hlen, hdLt, hv⟩ => by rw [hvs, hv]; exact hBody d' v0 bytes hfb hlen hdLt,
    fun _ _ _ _ _ _ ev => ev⟩
  have htvrs := hslots.params_to_tvr fd hfun h vs ws hbtvrs
  rw [hParam fd hfun] at htvrs
  cases htvrs with | cons htvr0 t0 =>
  cases t0
  have hplain : isPlainExpr (.letValue (.bind "_b3_fs")
      (.call "Blake3::address_to_fields" (some [])
        [.call "Blake3::digest_bytes" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
      outExpr) = true := by
    simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hplainOut]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vFs, h1, evFs, evOut⟩ := Backward.evalExprN_let_bind_inv evBody
  obtain ⟨_, vDig, _, _, evDig, calA2F⟩ := evalExprN_call1_inv evFs
  obtain ⟨_, vHash, _, _, evHash, calDig⟩ := evalExprN_call1_inv evDig
  obtain ⟨dHash, vStream, _, hltHash, evUnwrap, calHash⟩ := evalExprN_call1_inv evHash
  obtain ⟨_, bytes, hfb, hStream⟩ := sIn.eval_unwrap argNm [(argNm, _)] (by simp) htvr0 evUnwrap.toEvalExpr
  have hLenBound : bytes.length ≤ 64 * (d' + 1) := by
    have hB := eval_blake3_hash_N_bound lib hStream calHash
    omega
  have hNat : Blake3.Pure.NativeInput bytes := by
    show bytes.length < 2 ^ 64
    omega
  obtain ⟨_, rfl, hdig⟩ := hb3.hash_digest hStream hNat calHash.toEvalFn
  obtain ⟨rfl, rfl⟩ := hb3.digest_bytes calDig.toEvalFn
  rw [hdig] at calA2F
  obtain ⟨rfl, rfl⟩ := hb3.address_to_fields_digestV calA2F.toEvalFn
  obtain ⟨_, hDataRel⟩ := hOutSound _ _ _ _ _ find?_cons_self evOut.toEvalExpr
  have htvrOut : TVR P cert (scanFeatures P) h' (funRetRep P cert g)
      (firByteList cNil cCons (Blake3.Pure.digest bytes).toList) r := by
    rw [hRet]
    exact DataByteListRel_to_TVR LOut hDataRel
  exact ⟨firByteList cNil cCons (Blake3.Pure.digest bytes).toList,
    ⟨_, bytes, rfl, hfb, hLenBound, hdLt, rfl⟩, hslots.ret_to_btvr h' _ r htvrOut⟩

/-- **S7-3 `blake3.hash` Depth-Capped Certified Template (`C3d-4`, Exact `Blake3.Pure.digest`, ZERO `hNative`):**
for any `maxDepth ≤ 2^57` (e.g. `maxDepth = natLimit = 2^56`), derives `Blake3.Pure.NativeInput bytes`
automatically from `bytes.length ≤ 64 * (d' + 1)` and rewrites `cvBytes (hashModel bytes) = Blake3.Pure.digest bytes`. -/
theorem blake3_hash_certified_bigBoundSoundRelativeBelow {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (hMax : maxDepth ≤ 2 ^ 57)
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (LOut : DataByteListLayout P cert dOut cNil cCons idxNil idxCons eNil eCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_fs")
        (.call "Blake3::address_to_fields" (some [])
          [.call "Blake3::digest_bytes" (some [])
            [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
        (qualifyExprF F (WitnessIO.fields32ToDataByteListExpr LOut.toWitnessDesc "_b3_fs"))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      bytes.length ≤ 64 * (d' + 1) → d' < maxDepth →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (firByteList cNil cCons (Blake3.Pure.digest bytes).toList)) :
    BigBoundSoundRelativeBelow P cert plan s.world g (qualified (funName g)) slope slack maxDepth :=
  blake3_hash_certified_below_core hMax fc hchk hslots sIn LOut hwf
    ((isPlainExpr_qualifyExprF _).trans (WitnessIO.isPlainExpr_fields32ToDataByteListExpr LOut.toWitnessDesc "_b3_fs"))
    (fun _ _ _ _ _ hlk ev =>
      evalExpr_fields32ToDataByteListExpr_sound (hasDoubleColon_dataName dOut) hlk ev)
    hParam hRet hBody

/-- **S7-3 `blake3.hash_words` Certified-Linker Template (`C3d-4`, Unconditional `hashModel`, ZERO `hInput` `NativeInput`):**
matches `CompressionIntrinsics.lean:809-812` (`let _b3_ws = Blake3::pack_digest (Blake3::hash (sIn.unwrapExpr argNm)) in fields8ToDigestWordsExpr ... "_b3_ws"`
for ANY `sIn : StreamInBridge` — supporting `DataByteList` adapters as well as zero-copy `Bytes::Stream`!),
with `chip := qualified (funName g)` directly (reflexive `hRed`). -/
theorem blake3_hash_words_certified_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack : Nat} {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    (hUnboxed : dataIsPtr P cert (scanFeatures P) dOut = false)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_ws")
        (.call "Blake3::pack_digest" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
        (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr
          { enumName := dataName dOut, mkCtor := ctorNameOf idx cOut.key } "_b3_ws"))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      bytes.length ≤ 64 * (d' + 1) →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))) :
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) slope slack := by
  have lib := Blake3Spec.blake3LibraryWorld_of_check hchk
  have hb3 := Blake3Spec.Blake3Contracts.ofCheck64 fc hchk
  let dDesc : WitnessIO.DigestWordsDesc := { enumName := dataName dOut, mkCtor := ctorNameOf idx cOut.key }
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun d' vs v =>
      ∃ v0 bytes, vs = [v0] ∧ sIn.firBytes v0 bytes ∧ bytes.length ≤ 64 * (d' + 1) ∧
        v = firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨v0, bytes, hvs, hfb, hlen, hv⟩ => by subst hvs; subst hv; exact hBody d' v0 bytes hfb hlen)
    BoundLink.evalFnN_redirect_refl
  have htvrs := hslots.params_to_tvr fd hfun h vs ws hbtvrs
  rw [hParam fd hfun] at htvrs
  cases htvrs with | cons htvr0 t0 =>
  cases t0
  have hplainOut : isPlainExpr (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dDesc "_b3_ws")) = true := by
    rw [isPlainExpr_qualifyExprF]
    exact WitnessIO.isPlainExpr_fields8ToDigestWordsExpr dDesc "_b3_ws"
  have hplain : isPlainExpr (.letValue (.bind "_b3_ws")
      (.call "Blake3::pack_digest" (some [])
        [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
      (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dDesc "_b3_ws"))) = true := by
    simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hplainOut]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vWs, h1, evCall, evOut⟩ := Backward.evalExprN_let_bind_inv evBody
  obtain ⟨_, vHash, _, _, evHash, calPack⟩ := evalExprN_call1_inv evCall
  obtain ⟨dHash, vStream, _, hltHash, evUnwrap, calHash⟩ := evalExprN_call1_inv evHash
  obtain ⟨_, bytes, hfb, hStream⟩ := sIn.eval_unwrap argNm [(argNm, _)] (by simp) htvr0 evUnwrap.toEvalExpr
  have hLenBound : bytes.length ≤ 64 * (d' + 1) := by
    have hB := eval_blake3_hash_N_bound lib hStream calHash
    omega
  obtain ⟨_, rfl⟩ := hb3.hash hStream calHash.toEvalFn
  obtain ⟨rfl, rfl⟩ := hb3.pack_digest calPack.toEvalFn
  have hno : hasDoubleColon (dataName dOut).toList = false := hasDoubleColon_dataName dOut
  have evOutE := evOut.toEvalExpr
  simp only [WitnessIO.fields8ToDigestWordsExpr, qualifyExprF, Lower.qualifyExpr, Lower.vE,
    Aiur.Generic.Expr.map, List.map_map, Function.comp_def,
    Lower.qualifyName, hno, Bool.false_eq_true, ↓reduceIte] at evOutE
  obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evOutE
  set xs : List (SourceValue F) :=
    (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bytes)).toList.map .field
  have hxsLen : xs.length = 8 := by simp [xs]
  obtain ⟨rfl, rfl⟩ := evalArgs_index_list (nm := "_b3_ws") (xs := xs) (by simp)
    (fun i hi => by simp only [List.mem_range] at hi; omega) hargs
  have hListEq : ((List.range 8).map fun i => xs.getD i (.tuple [])) = xs := by
    apply List.ext_getElem (by simp [hxsLen])
    intro i hi1 hi2
    simp [List.getD_eq_getElem?_getD, hi2]
  rw [hListEq]
  have htvrOut : TVR P cert (scanFeatures P) h' (funRetRep P cert g)
      (firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))
      (.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs) := by
    rw [hRet]
    exact TVR_firDigestWords_unboxed hlay hUnboxed h' (Aiur.Library.Blake3.hashModel bytes)
  exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
    ⟨_, bytes, rfl, hfb, hLenBound, rfl⟩, hslots.ret_to_btvr h' _ _ htvrOut⟩

/-- **S7-3 `blake3.hash_words` Depth-Capped Certified Template (`C3d-4`, ZERO `hInput` `NativeInput`):**
for any `maxDepth ≤ 2^57`, automatically derives `Blake3.Pure.NativeInput bytes` and exposes
`Blake3.Pure.cvBytes (hashModel bytes) = Blake3.Pure.digest bytes` inside `hBody`. -/
theorem blake3_hash_words_certified_bigBoundSoundRelativeBelow {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (hMax : maxDepth ≤ 2 ^ 57)
    (fc : TypedGadgets.FieldCompatible64 F)
    (hchk : Blake3Spec.checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (hlay : DigestWordsLayout P cert dOut cOut idx entry b)
    (hUnboxed : dataIsPtr P cert (scanFeatures P) dOut = false)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_ws")
        (.call "Blake3::pack_digest" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
        (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr
          { enumName := dataName dOut, mkCtor := ctorNameOf idx cOut.key } "_b3_ws"))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      bytes.length ≤ 64 * (d' + 1) → Blake3.Pure.NativeInput bytes →
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))) :
    BigBoundSoundRelativeBelow P cert plan s.world g (qualified (funName g)) slope slack maxDepth := by
  have lib := Blake3Spec.blake3LibraryWorld_of_check hchk
  have hb3 := Blake3Spec.Blake3Contracts.ofCheck64 fc hchk
  let dDesc : WitnessIO.DigestWordsDesc := { enumName := dataName dOut, mkCtor := ctorNameOf idx cOut.key }
  refine ⟨fun d' vs v =>
      ∃ v0 bytes, vs = [v0] ∧ sIn.firBytes v0 bytes ∧ bytes.length ≤ 64 * (d' + 1) ∧
        Blake3.Pure.NativeInput bytes ∧
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes ∧
        v = firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
    fun fd hfun d' hdLt vs ws h r h' hbtvrs _ evN => ?_,
    fun d' _ _ ⟨v0, bytes, hvs, hfb, hlen, hnat, hdig, hv⟩ => by
      subst hvs; subst hv; exact hBody d' v0 bytes hfb hlen hnat hdig,
    fun _ _ _ _ _ _ ev => ev⟩
  have htvrs := hslots.params_to_tvr fd hfun h vs ws hbtvrs
  rw [hParam fd hfun] at htvrs
  cases htvrs with | cons htvr0 t0 =>
  cases t0
  have hplainOut : isPlainExpr (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dDesc "_b3_ws")) = true := by
    rw [isPlainExpr_qualifyExprF]
    exact WitnessIO.isPlainExpr_fields8ToDigestWordsExpr dDesc "_b3_ws"
  have hplain : isPlainExpr (.letValue (.bind "_b3_ws")
      (.call "Blake3::pack_digest" (some [])
        [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
      (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dDesc "_b3_ws"))) = true := by
    simp [isPlainExpr, isPlainList, sIn.isPlain_unwrap, hplainOut]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vWs, h1, evCall, evOut⟩ := Backward.evalExprN_let_bind_inv evBody
  obtain ⟨_, vHash, _, _, evHash, calPack⟩ := evalExprN_call1_inv evCall
  obtain ⟨dHash, vStream, _, hltHash, evUnwrap, calHash⟩ := evalExprN_call1_inv evHash
  obtain ⟨_, bytes, hfb, hStream⟩ := sIn.eval_unwrap argNm [(argNm, _)] (by simp) htvr0 evUnwrap.toEvalExpr
  have hLenBound : bytes.length ≤ 64 * (d' + 1) := by
    have hB := eval_blake3_hash_N_bound lib hStream calHash
    omega
  have hNat : Blake3.Pure.NativeInput bytes := by show bytes.length < 2 ^ 64; omega
  obtain ⟨_, rfl, hdig⟩ := hb3.hash_digest hStream hNat calHash.toEvalFn
  obtain ⟨rfl, rfl⟩ := hb3.pack_digest calPack.toEvalFn
  have hno : hasDoubleColon (dataName dOut).toList = false := hasDoubleColon_dataName dOut
  have evOutE := evOut.toEvalExpr
  simp only [WitnessIO.fields8ToDigestWordsExpr, qualifyExprF, Lower.qualifyExpr, Lower.vE,
    Aiur.Generic.Expr.map, List.map_map, Function.comp_def,
    Lower.qualifyName, hno, Bool.false_eq_true, ↓reduceIte] at evOutE
  obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv evOutE
  set xs : List (SourceValue F) :=
    (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bytes)).toList.map .field
  have hxsLen : xs.length = 8 := by simp [xs]
  obtain ⟨rfl, rfl⟩ := evalArgs_index_list (nm := "_b3_ws") (xs := xs) (by simp)
    (fun i hi => by simp only [List.mem_range] at hi; omega) hargs
  have hListEq : ((List.range 8).map fun i => xs.getD i (.tuple [])) = xs := by
    apply List.ext_getElem (by simp [hxsLen])
    intro i hi1 hi2
    simp [List.getD_eq_getElem?_getD, hi2]
  rw [hListEq]
  have htvrOut : TVR P cert (scanFeatures P) h' (funRetRep P cert g)
      (firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))
      (.construct (dataQName dOut) (ctorNameOf idx cOut.key) xs) := by
    rw [hRet]
    exact TVR_firDigestWords_unboxed hlay hUnboxed h' (Aiur.Library.Blake3.hashModel bytes)
  exact ⟨firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
    ⟨_, bytes, rfl, hfb, hLenBound, hNat, hdig, rfl⟩, hslots.ret_to_btvr h' _ _ htvrOut⟩

/-! ### Section 9.5: Adapted `KernelPrim` `BigBoundSoundRelative` / `Below` Templates (All 17 `ixvm.prim.*`, `C3d-5` + `C3d-6`) -/

omit [Field F] [DecidableEq F] in
private theorem find?_append_of_not_mem {env1 env2 : Environment F Nat} {x : String}
    (hNone : ∀ p ∈ env1, p.1 ≠ x) :
    (env1 ++ env2).find? (·.1 == x) = env2.find? (·.1 == x) := by
  rw [List.find?_append]
  have h1 : env1.find? (·.1 == x) = none := by
    rw [List.find?_eq_none]
    intro p hp
    rw [beq_false_of_ne (hNone p hp)]
    decide
  rw [h1, Option.none_or]

/-- 1. Adapted `ixvm.prim.int_neg` (`KernelPrim::int_neg`, `C3d-6`). -/
theorem kernelPrim_int_neg_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm : String}
    {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_neg" (some []) [iA.argExpr aNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA] = .ok (iA.firOut (Ix.Kernel.primIntNeg a))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun _ vs v =>
      ∃ vA a, vs = [vA] ∧ iA.firSignedNat vA a ∧ v = iA.firOut (Ix.Kernel.primIntNeg a))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun _ _ _ ⟨vA, a, hvs, ha, hv⟩ => by subst hvs; subst hv; obtain ⟨k, hk, hr⟩ := hBody vA a ha; exact ⟨k, by omega, hr⟩)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  rcases ws with _ | ⟨w0, _ | _⟩
  · cases hbtvrs
  · cases hbtvrs with | cons h1 t1 =>
    cases t1
    have hplain : isPlainExpr (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_neg" (some []) [iA.argExpr aNm]))) = true :=
      iA.isPlain_unwrapWrap _ _ (iA.isPlain_wrapResult _ (by simp [isPlainExpr, isPlainList, iA.isPlain_argExpr]))
    obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
    obtain ⟨pfxA, a, hfa, hPfxA, evWrap, hEvalA⟩ := iA.eval_unwrapN d' aNm [(aNm, w0)] _ (by simp) h1 evBody
    obtain ⟨vRaw, h1', evCall, hWrapOut⟩ := iA.eval_wrapResultN d' (pfxA ++ [(aNm, w0)]) _ evWrap
    obtain ⟨_, vArgA, _, _, evArgA, calOp⟩ := evalExprN_call1_inv evCall
    have hLkA : (pfxA ++ [(aNm, w0)]).find? (·.1 == aNm) = some (aNm, w0) := by
      rw [find?_append_of_not_mem (x := aNm) (fun p hp hEq => iA.not_mem_boundNames aNm (hEq ▸ hPfxA p hp))]
      simp
    obtain ⟨rfl, hrA⟩ := hEvalA (pfxA ++ [(aNm, w0)]) (fun _ _ => rfl) hLkA evArgA (Heap.Extends.refl _)
    obtain ⟨_, hrOut⟩ := kc.primIntNeg_raw a vArgA _ vRaw h1' hrA calOp.toEvalFn
    obtain ⟨rfl, hbtvrOut⟩ := hWrapOut _ hrOut
    rw [hRet]
    exact ⟨iA.firOut (Ix.Kernel.primIntNeg a), ⟨_, a, rfl, hfa, rfl⟩, hbtvrOut⟩
  · cases hbtvrs with | cons _ t1 => cases t1

/-- 2. Adapted `ixvm.prim.int_nat_abs` (`KernelPrim::int_nat_abs`, `C3d-6`). -/
theorem kernelPrim_int_nat_abs_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm : String}
    {slope slack : Nat} {rInt rOut : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (lOut : LimbsBigOutAdapter (F := F) P cert plan world rOut)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm]
      (iA.unwrapWrap aNm (lOut.wrapExpr (.call "KernelPrim::int_nat_abs" (some []) [iA.argExpr aNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ vA a, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primIntNatAbs a)))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun _ vs v =>
      ∃ vA a, vs = [vA] ∧ iA.firSignedNat vA a ∧ v = .lit (.nat (Ix.Kernel.primIntNatAbs a)))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun _ _ _ ⟨vA, a, hvs, ha, hv⟩ => by subst hvs; subst hv; obtain ⟨k, hk, hr⟩ := hBody vA a ha; exact ⟨k, by omega, hr⟩)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  rcases ws with _ | ⟨w0, _ | _⟩
  · cases hbtvrs
  · cases hbtvrs with | cons h1 t1 =>
    cases t1
    have hplain : isPlainExpr (iA.unwrapWrap aNm (lOut.wrapExpr (.call "KernelPrim::int_nat_abs" (some []) [iA.argExpr aNm]))) = true :=
      iA.isPlain_unwrapWrap _ _ (lOut.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, iA.isPlain_argExpr]))
    obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
    obtain ⟨pfxA, a, hfa, hPfxA, evWrap, hEvalA⟩ := iA.eval_unwrapN d' aNm [(aNm, w0)] _ (by simp) h1 evBody
    obtain ⟨vRaw, h1', evCall, hWrapOut⟩ := lOut.eval_wrapN d' (pfxA ++ [(aNm, w0)]) _ evWrap
    obtain ⟨_, vArgA, _, _, evArgA, calOp⟩ := evalExprN_call1_inv evCall
    have hLkA : (pfxA ++ [(aNm, w0)]).find? (·.1 == aNm) = some (aNm, w0) := by
      rw [find?_append_of_not_mem (x := aNm) (fun p hp hEq => iA.not_mem_boundNames aNm (hEq ▸ hPfxA p hp))]
      simp
    obtain ⟨rfl, hrA⟩ := hEvalA (pfxA ++ [(aNm, w0)]) (fun _ _ => rfl) hLkA evArgA (Heap.Extends.refl _)
    obtain ⟨_, hrc⟩ := kc.primIntNatAbs_raw a vArgA _ vRaw h1' hrA calOp.toEvalFn
    obtain ⟨_, hbtvrOut⟩ := hWrapOut _ hrc
    rw [hRet]
    exact ⟨.lit (.nat (Ix.Kernel.primIntNatAbs a)), ⟨_, a, rfl, hfa, rfl⟩, hbtvrOut⟩
  · cases hbtvrs with | cons _ t1 => cases t1

/-- Generic binary `SignedNat × SignedNat → SignedNat` adapted certifier (`int_add`, `int_sub`,
`int_mul`, `int_ediv`, `int_emod`, `C3d-6`). -/
theorem kernelPrim_int_binop_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId}
    {chipOp aNm bNm : String} {slope slack : Nat} {rInt : BigRep}
    {opFn : Ix.Kernel.SignedNat → Ix.Kernel.SignedNat → Ix.Kernel.SignedNat}
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hab : aNm ≠ bNm)
    (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hOpContract : ∀ a b va vb h r h', RepSignedNatRaw h a va → RepSignedNatRaw h b vb →
      EvalFn world chipOp [va, vb] h r h' →
      Heap.Extends h h' ∧ RepSignedNat h' (opFn a b) r)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call chipOp (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (opFn a b))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun _ vs v =>
      ∃ vA vB a b, vs = [vA, vB] ∧ iA.firSignedNat vA a ∧ iA.firSignedNat vB b ∧
        v = iA.firOut (opFn a b))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun _ _ _ ⟨vA, vB, a, b, hvs, ha, hb, hv⟩ => by
      subst hvs; subst hv; obtain ⟨k, hk, hr⟩ := hBody vA vB a b ha hb; exact ⟨k, by omega, hr⟩)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩
  · cases hbtvrs
  · cases hbtvrs with | cons _ t1 => cases t1
  · cases hbtvrs with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2
    have hplain : isPlainExpr (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call chipOp (some []) [iA.argExpr aNm, iA.argExpr bNm])))) = true :=
      iA.isPlain_unwrapWrap _ _ (iA.isPlain_unwrapWrap _ _ (iA.isPlain_wrapResult _
        (by simp [isPlainExpr, isPlainList, iA.isPlain_argExpr])))
    obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
    obtain ⟨pfxA, a, hfa, hPfxA, evB, hEvalA⟩ := iA.eval_unwrapN d' aNm [(aNm, w0), (bNm, w1)] _ (by simp) h1 evBody
    have hLkB1 : (pfxA ++ [(aNm, w0), (bNm, w1)]).find? (·.1 == bNm) = some (bNm, w1) := by
      rw [find?_append_of_not_mem (x := bNm) (fun p hp hEq => hFreshB (hEq ▸ hPfxA p hp))]
      simp [beq_false_of_ne hab]
    obtain ⟨pfxB, b, hfb, hPfxB, evWrap, hEvalB⟩ := iA.eval_unwrapN d' bNm (pfxA ++ [(aNm, w0), (bNm, w1)]) _ hLkB1 h2 evB
    let envAB := pfxB ++ (pfxA ++ [(aNm, w0), (bNm, w1)])
    obtain ⟨vRaw, h1', evCall, hWrapOut⟩ := iA.eval_wrapResultN d' envAB _ evWrap
    obtain ⟨_, vArgA, vArgB, _, _, _, evArgA, evArgB, calOp⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
    have hLkA : envAB.find? (·.1 == aNm) = some (aNm, w0) := by
      dsimp only [envAB]
      rw [find?_append_of_not_mem (x := aNm) (fun p hp hEq => hFreshA (hEq ▸ hPfxB p hp)),
          find?_append_of_not_mem (x := aNm) (fun p hp hEq => iA.not_mem_boundNames aNm (hEq ▸ hPfxA p hp))]
      simp
    have hLkB2 : envAB.find? (·.1 == bNm) = some (bNm, w1) := by
      dsimp only [envAB]
      rw [find?_append_of_not_mem (x := bNm) (fun p hp hEq => iA.not_mem_boundNames bNm (hEq ▸ hPfxB p hp))]
      exact hLkB1
    have hAEnv : ∀ x ∈ iA.boundNames aNm, envAB.find? (·.1 == x) = (pfxA ++ [(aNm, w0), (bNm, w1)]).find? (·.1 == x) :=
      fun x hx => find?_append_of_not_mem (x := x) (fun p hp hEq => hDisjAB x hx (hEq ▸ hPfxB p hp))
    obtain ⟨rfl, hrA⟩ := hEvalA envAB hAEnv hLkA evArgA (Heap.Extends.refl _)
    obtain ⟨rfl, hrB⟩ := hEvalB envAB (fun _ _ => rfl) hLkB2 evArgB (Heap.Extends.refl _)
    obtain ⟨_, hrOut⟩ := hOpContract a b vArgA vArgB _ vRaw h1' hrA hrB calOp.toEvalFn
    obtain ⟨rfl, hbtvrOut⟩ := hWrapOut _ hrOut
    rw [hRet]
    exact ⟨iA.firOut (opFn a b), ⟨_, _, a, b, rfl, hfa, hfb, rfl⟩, hbtvrOut⟩
  · cases hbtvrs with | cons _ t1 => cases t1 with | cons _ t2 => cases t2

/-- 3. Adapted `ixvm.prim.int_add` (`C3d-6`). -/
theorem kernelPrim_int_add_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm bNm : String}
    {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_add" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (Ix.Kernel.primIntAdd a b))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack :=
  kernelPrim_int_binop_adapted_bigBoundSoundRelative iA hab hFreshB hDisjAB hFreshA
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntAdd_raw hwf hParam hRet hBody

/-- 4. Adapted `ixvm.prim.int_sub` (`C3d-6`). -/
theorem kernelPrim_int_sub_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm bNm : String}
    {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_sub" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (Ix.Kernel.primIntSub a b))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack :=
  kernelPrim_int_binop_adapted_bigBoundSoundRelative iA hab hFreshB hDisjAB hFreshA
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntSub_raw hwf hParam hRet hBody

/-- 5. Adapted `ixvm.prim.int_mul` (`C3d-6`). -/
theorem kernelPrim_int_mul_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm bNm : String}
    {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_mul" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (Ix.Kernel.primIntMul a b))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack :=
  kernelPrim_int_binop_adapted_bigBoundSoundRelative iA hab hFreshB hDisjAB hFreshA
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntMul_raw hwf hParam hRet hBody

/-- 6. Adapted `ixvm.prim.int_ediv` (`C3d-6`). -/
theorem kernelPrim_int_ediv_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm bNm : String}
    {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_ediv" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (Ix.Kernel.primIntEdiv a b))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack :=
  kernelPrim_int_binop_adapted_bigBoundSoundRelative iA hab hFreshB hDisjAB hFreshA
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntEdiv_raw hwf hParam hRet hBody

/-- 7. Adapted `ixvm.prim.int_emod` (`C3d-6`). -/
theorem kernelPrim_int_emod_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm bNm : String}
    {slope slack : Nat} {rInt : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_emod" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (Ix.Kernel.primIntEmod a b))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack :=
  kernelPrim_int_binop_adapted_bigBoundSoundRelative iA hab hFreshB hDisjAB hFreshA
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntEmod_raw hwf hParam hRet hBody

/-- Generic `SignedNat × Limbs → SignedNat` adapted certifier (`int_bdiv`, `int_bmod`, `int_pow`, `C3d-6`). -/
theorem kernelPrim_int_limbs_binop_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId}
    {chipOp aNm mNm : String} {slope slack : Nat} {rInt rLimb : BigRep}
    {opFn : Ix.Kernel.SignedNat → Nat → Ix.Kernel.SignedNat}
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (lIn : LimbsBigInAdapter (F := F) P cert plan world rLimb)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hOpContract : ∀ a m va pm h r h', RepSignedNatRaw h a va → RepLimbs h m pm →
      EvalFn world chipOp [va, pm] h r h' →
      Heap.Extends h h' ∧ RepSignedNat h' (opFn a m) r)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm
        (iA.wrapResultExpr (.call chipOp (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a m, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat m)] = .ok (iA.firOut (opFn a m))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun _ vs v =>
      ∃ vA a m, vs = [vA, .lit (.nat m)] ∧ iA.firSignedNat vA a ∧ v = iA.firOut (opFn a m))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun _ _ _ ⟨vA, a, m, hvs, ha, hv⟩ => by
      subst hvs; subst hv; obtain ⟨k, hk, hr⟩ := hBody vA a m ha; exact ⟨k, by omega, hr⟩)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩
  · cases hbtvrs
  · cases hbtvrs with | cons _ t1 => cases t1
  · cases hbtvrs with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2
    have hplain : isPlainExpr (iA.unwrapWrap aNm
        (iA.wrapResultExpr (.call chipOp (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))) = true :=
      iA.isPlain_unwrapWrap _ _ (iA.isPlain_wrapResult _
        (by simp [isPlainExpr, isPlainList, iA.isPlain_argExpr, lIn.isPlain_unwrap]))
    obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
    obtain ⟨pfxA, a, hfa, hPfxA, evWrap, hEvalA⟩ := iA.eval_unwrapN d' aNm [(aNm, w0), (mNm, w1)] _ (by simp) h1 evBody
    let envA := pfxA ++ [(aNm, w0), (mNm, w1)]
    obtain ⟨vRaw, h1', evCall, hWrapOut⟩ := iA.eval_wrapResultN d' envA _ evWrap
    obtain ⟨_, vArgA, vArgM, hA, hM, _, evArgA, evArgM, calOp⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
    have hLkA : envA.find? (·.1 == aNm) = some (aNm, w0) := by
      dsimp only [envA]
      rw [find?_append_of_not_mem (x := aNm) (fun p hp hEq => iA.not_mem_boundNames aNm (hEq ▸ hPfxA p hp))]
      simp
    have hLkM : envA.find? (·.1 == mNm) = some (mNm, w1) := by
      dsimp only [envA]
      rw [find?_append_of_not_mem (x := mNm) (fun p hp hEq => hFreshM (hEq ▸ hPfxA p hp))]
      simp [beq_false_of_ne ham]
    obtain ⟨rfl, hrA⟩ := hEvalA envA (fun _ _ => rfl) hLkA evArgA (Heap.Extends.refl _)
    obtain ⟨extM, m, rfl, hmRep⟩ := lIn.eval_unwrap mNm envA hLkM h2 evArgM.toEvalExpr
    obtain ⟨_, hrOut⟩ := hOpContract a m vArgA vArgM hM vRaw h1'
      (KernelPrimSpec.repIntRaw_mono extM hrA) hmRep calOp.toEvalFn
    obtain ⟨rfl, hbtvrOut⟩ := hWrapOut _ hrOut
    rw [hRet]
    exact ⟨iA.firOut (opFn a m), ⟨_, a, m, rfl, hfa, rfl⟩, hbtvrOut⟩
  · cases hbtvrs with | cons _ t1 => cases t1 with | cons _ t2 => cases t2

/-- 8. Adapted `ixvm.prim.int_bdiv` (`C3d-6`). -/
theorem kernelPrim_int_bdiv_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm mNm : String}
    {slope slack : Nat} {rInt rLimb : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (lIn : LimbsBigInAdapter (F := F) P cert plan world rLimb)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_bdiv" (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a m, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat m)] = .ok (iA.firOut (Ix.Kernel.primIntBdiv a m))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack :=
  kernelPrim_int_limbs_binop_adapted_bigBoundSoundRelative iA lIn ham hFreshM
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntBdiv_raw hwf hParam hRet hBody

/-- 9. Adapted `ixvm.prim.int_bmod` (`C3d-6`). -/
theorem kernelPrim_int_bmod_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm mNm : String}
    {slope slack : Nat} {rInt rLimb : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (lIn : LimbsBigInAdapter (F := F) P cert plan world rLimb)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_bmod" (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a m, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat m)] = .ok (iA.firOut (Ix.Kernel.primIntBmod a m))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack :=
  kernelPrim_int_limbs_binop_adapted_bigBoundSoundRelative iA lIn ham hFreshM
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntBmod_raw hwf hParam hRet hBody

/-- 10. Adapted `ixvm.prim.int_pow` (`C3d-6`). -/
theorem kernelPrim_int_pow_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm eNm : String}
    {slope slack : Nat} {rInt rLimb : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (lIn : LimbsBigInAdapter (F := F) P cert plan world rLimb)
    (hae : aNm ≠ eNm) (hFreshE : eNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, eNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_pow" (some []) [iA.argExpr aNm, lIn.unwrapExpr eNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a e, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat e)] = .ok (iA.firOut (Ix.Kernel.primIntPow a e))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack :=
  kernelPrim_int_limbs_binop_adapted_bigBoundSoundRelative iA lIn hae hFreshE
    (KernelPrimIxCKContractsRaw.ofWorld fc hkw).primIntPow_raw hwf hParam hRet hBody

/-- 11. Adapted `ixvm.prim.bitvec_to_nat` (`C3d-6`). -/
theorem kernelPrim_bitvec_to_nat_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {wNm nNm : String}
    {slope slack : Nat} {rW rN rOut : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (lW : LimbsBigInAdapter (F := F) P cert plan world rW)
    (lN : LimbsBigInAdapter (F := F) P cert plan world rN)
    (lOut : LimbsBigOutAdapter (F := F) P cert plan world rOut)
    (hwn : wNm ≠ nNm)
    (hwf : WorldHasFn world (qualified (funName g)) [wNm, nNm]
      (lOut.wrapExpr (.call "KernelPrim::bitvec_to_nat" (some []) [lW.unwrapExpr wNm, lN.unwrapExpr nNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rW, rN])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ w n,
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat w), .lit (.nat n)] = .ok (.lit (.nat (Ix.Kernel.primBitVecToNat w n)))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun _ vs v =>
      ∃ w n, vs = [.lit (.nat w), .lit (.nat n)] ∧ v = .lit (.nat (Ix.Kernel.primBitVecToNat w n)))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun _ _ _ ⟨w, n, hvs, hv⟩ => by subst hvs; subst hv; obtain ⟨k, hk, hr⟩ := hBody w n; exact ⟨k, by omega, hr⟩)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  have hplain : isPlainExpr (lOut.wrapExpr (.call "KernelPrim::bitvec_to_nat" (some []) [lW.unwrapExpr wNm, lN.unwrapExpr nNm])) = true :=
    lOut.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, lW.isPlain_unwrap, lN.isPlain_unwrap])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vRaw, h1', evCall, hWrapOut⟩ := lOut.eval_wrapN d' [(wNm, _), (nNm, _)] _ evBody
  obtain ⟨_, pw, pn, hW, hN, _, evW, evNArg, calOp⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨extW, w, rfl, hwRep⟩ := lW.eval_unwrap wNm [(wNm, _), (nNm, _)] (by simp) h1 evW.toEvalExpr
  obtain ⟨extN, n, rfl, hnRep⟩ := lN.eval_unwrap nNm [(wNm, _), (nNm, _)] (by simp [beq_false_of_ne hwn])
    (h2.extend extW) evNArg.toEvalExpr
  obtain ⟨_, hrc⟩ := kc.primBitVecToNat w n pw pn hN vRaw h1'
    (KernelPrimSpec.repLimbs_mono extN hwRep) hnRep calOp.toEvalFn
  obtain ⟨_, hbtvrOut⟩ := hWrapOut _ hrc
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primBitVecToNat w n)), ⟨w, n, rfl, rfl⟩, hbtvrOut⟩

/-- 12. Adapted `ixvm.prim.bitvec_ult` (`C3d-6`). -/
theorem kernelPrim_bitvec_ult_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {wNm lNm rNm : String}
    {slope slack : Nat} {rW rL rR rOut : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (lW : LimbsBigInAdapter (F := F) P cert plan world rW)
    (lL : LimbsBigInAdapter (F := F) P cert plan world rL)
    (lR : LimbsBigInAdapter (F := F) P cert plan world rR)
    (bOut : BoolBigOutAdapter (F := F) P cert plan world rOut)
    (hwl : wNm ≠ lNm) (hwr : wNm ≠ rNm) (hlr : lNm ≠ rNm)
    (hwf : WorldHasFn world (qualified (funName g)) [wNm, lNm, rNm]
      (bOut.wrapExpr (.call "KernelPrim::bitvec_ult" (some [])
        [lW.unwrapExpr wNm, lL.unwrapExpr lNm, lR.unwrapExpr rNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rW, rL, rR])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ w l r_,
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat w), .lit (.nat l), .lit (.nat r_)] =
          .ok (bOut.firBool (Ix.Kernel.primBitVecUlt w l r_))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun _ vs v =>
      ∃ w l r_, vs = [.lit (.nat w), .lit (.nat l), .lit (.nat r_)] ∧
        v = bOut.firBool (Ix.Kernel.primBitVecUlt w l r_))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun _ _ _ ⟨w, l, r_, hvs, hv⟩ => by subst hvs; subst hv; obtain ⟨k, hk, hr⟩ := hBody w l r_; exact ⟨k, by omega, hr⟩)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2 with | cons h3 t3 =>
  cases t3
  have hplain : isPlainExpr (bOut.wrapExpr (.call "KernelPrim::bitvec_ult" (some [])
      [lW.unwrapExpr wNm, lL.unwrapExpr lNm, lR.unwrapExpr rNm])) = true :=
    bOut.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, lW.isPlain_unwrap, lL.isPlain_unwrap, lR.isPlain_unwrap])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vRaw, h1', evCall, hWrapOut⟩ := bOut.eval_wrapN d' [(wNm, _), (lNm, _), (rNm, _)] _ evBody
  obtain ⟨_, pw, pl, pr, hW, hL, hR, _, evW, evL, evR, calOp⟩ := KernelPrimSpec.evalExprN_call3_inv evCall
  obtain ⟨extW, w, rfl, hwRep⟩ := lW.eval_unwrap wNm [(wNm, _), (lNm, _), (rNm, _)] (by simp) h1 evW.toEvalExpr
  obtain ⟨extL, l, rfl, hlRep⟩ := lL.eval_unwrap lNm [(wNm, _), (lNm, _), (rNm, _)]
    (by simp [beq_false_of_ne hwl]) (h2.extend extW) evL.toEvalExpr
  obtain ⟨extR, r_, rfl, hrRep⟩ := lR.eval_unwrap rNm [(wNm, _), (lNm, _), (rNm, _)]
    (by simp [beq_false_of_ne hwr, beq_false_of_ne hlr]) (h3.extend (extW.trans extL)) evR.toEvalExpr
  obtain ⟨_, rfl⟩ := kc.primBitVecUlt w l r_ pw pl pr hR vRaw h1'
    (KernelPrimSpec.repLimbs_mono (extL.trans extR) hwRep)
    (KernelPrimSpec.repLimbs_mono extR hlRep) hrRep calOp.toEvalFn
  obtain ⟨rfl, hbtvrOut⟩ := hWrapOut _ rfl
  rw [hRet]
  exact ⟨bOut.firBool (Ix.Kernel.primBitVecUlt w l r_), ⟨w, l, r_, rfl, rfl⟩, hbtvrOut⟩

/-- 13. Adapted `ixvm.prim.str_eq` (`KernelPrim::bytestream_eq`, `C3d-6`), exposing
`bytesCommonPrefixLen sa sb ≤ d'` directly inside `hBody`. -/
theorem kernelPrim_str_eq_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm bNm : String}
    {slope slack : Nat} {rStream rOut : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    (bOut : BoolBigOutAdapter (F := F) P cert plan world rOut)
    (hab : aNm ≠ bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (bOut.wrapExpr (.call "KernelPrim::bytestream_eq" (some []) [sA.unwrapExpr aNm, sA.unwrapExpr bNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ d' vA vB sa sb, sA.firBytes vA sa → sA.firBytes vB sb →
      bytesCommonPrefixLen sa sb ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA, vB] = .ok (bOut.firBool (Ix.Kernel.primBytesEq sa sb))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun d' vs v =>
      ∃ vA vB sa sb, vs = [vA, vB] ∧ sA.firBytes vA sa ∧ sA.firBytes vB sb ∧
        bytesCommonPrefixLen sa sb ≤ d' ∧ v = bOut.firBool (Ix.Kernel.primBytesEq sa sb))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vA, vB, sa, sb, hvs, ha, hb, hp, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB sa sb ha hb hp)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  have hplain : isPlainExpr (bOut.wrapExpr (.call "KernelPrim::bytestream_eq" (some []) [sA.unwrapExpr aNm, sA.unwrapExpr bNm])) = true :=
    bOut.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, sA.isPlain_unwrap])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨vRaw, h1', evCall, hWrapOut⟩ := bOut.eval_wrapN d' [(aNm, _), (bNm, _)] _ evBody
  obtain ⟨dOp, pa, pb, hA, hB, hltOp, evA, evB, calOp⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨extA, sa, hfa, hsA⟩ := sA.eval_unwrap aNm [(aNm, _), (bNm, _)] (by simp) h1 evA.toEvalExpr
  obtain ⟨extB, sb, hfb, hsB⟩ := sA.eval_unwrap bNm [(aNm, _), (bNm, _)] (by simp [beq_false_of_ne hab])
    (h2.extend extA) evB.toEvalExpr
  obtain ⟨rfl, rfl, hpref⟩ := kc.primBytesEq_N dOp sa sb pa pb hB vRaw h1'
    (WitnessIO.ByteStreamRel.mono extB hsA) hsB calOp
  obtain ⟨rfl, hbtvrOut⟩ := hWrapOut _ rfl
  rw [hRet]
  exact ⟨bOut.firBool (Ix.Kernel.primBytesEq sa sb),
    ⟨_, _, sa, sb, rfl, hfa, hfb, by omega, rfl⟩, hbtvrOut⟩

/-- 14. Adapted `ixvm.prim.str_append` (`KernelPrim::bytestream_concat`, `C3d-6`), exposing
`sa.length ≤ d'` directly inside `hBody`. -/
theorem kernelPrim_str_append_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm bNm : String}
    {slope slack : Nat} {rStream : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    (hab : aNm ≠ bNm)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm, bNm]
      (sA.wrapExpr (.call "KernelPrim::bytestream_concat" (some []) [sA.unwrapExpr aNm, sA.unwrapExpr bNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hBody : ∀ d' vA vB sa sb, sA.firBytes vA sa → sA.firBytes vB sb →
      sa.length ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA, vB] = .ok (sA.firOut (Ix.Kernel.primBytesAppend sa sb))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun d' vs v =>
      ∃ vA vB sa sb, vs = [vA, vB] ∧ sA.firBytes vA sa ∧ sA.firBytes vB sb ∧
        sa.length ≤ d' ∧ v = sA.firOut (Ix.Kernel.primBytesAppend sa sb))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vA, vB, sa, sb, hvs, ha, hb, hl, hv⟩ => by subst hvs; subst hv; exact hBody d' vA vB sa sb ha hb hl)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  have hplain : isPlainExpr (sA.wrapExpr (.call "KernelPrim::bytestream_concat" (some []) [sA.unwrapExpr aNm, sA.unwrapExpr bNm])) = true :=
    sA.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, sA.isPlain_unwrap])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨sPtr, h1', evCall, hWrapOut⟩ := sA.eval_wrapN d' [(aNm, _), (bNm, _)] _ evBody
  obtain ⟨dOp, pa, pb, hA, hB, hltOp, evA, evB, calOp⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨extA, sa, hfa, hsA⟩ := sA.eval_unwrap aNm [(aNm, _), (bNm, _)] (by simp) h1 evA.toEvalExpr
  obtain ⟨extB, sb, hfb, hsB⟩ := sA.eval_unwrap bNm [(aNm, _), (bNm, _)] (by simp [beq_false_of_ne hab])
    (h2.extend extA) evB.toEvalExpr
  obtain ⟨_, hsOut, hlen⟩ := kc.primBytesAppend_N dOp sa sb pa pb hB sPtr h1'
    (WitnessIO.ByteStreamRel.mono extB hsA) hsB calOp
  obtain ⟨_, hbtvrOut⟩ := hWrapOut _ hsOut
  rw [hRet]
  exact ⟨sA.firOut (Ix.Kernel.primBytesAppend sa sb),
    ⟨_, _, sa, sb, rfl, hfa, hfb, by omega, rfl⟩, hbtvrOut⟩

/-- 15a. **S7-3 Sound `ixvm.prim.str_byte_size` (`.bigNat` via `klimbs_of_field`, `C3d-5` + `C3d-6`, ZERO `hLenBound`):**
matches `KernelPrimLink.lean:1103-1104` (`KernelPrim::klimbs_of_field (KernelPrim::bytestream_len (sA.unwrapExpr aNm))`).
For any `maxDepth ≤ natLimit` (`= 2^56`, satisfied by every finite proof trace with `rows.length ≤ 2^39`),
`sa.length ≤ dOp < d' < maxDepth ≤ natLimit` is derived directly from `EvalFnN` depth — ZERO false `hLenBound`! -/
theorem kernelPrim_str_byte_size_bigNat_adapted_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {world : World F}
    {g : FunId} {aNm : String} {slope slack maxDepth : Nat} {rStream : BigRep}
    (hMax : maxDepth ≤ natLimit)
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm]
      (.call "KernelPrim::klimbs_of_field" (some [])
        [.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]]))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (hBody : ∀ d' vA sa, sA.firBytes vA sa → sa.length ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primBytesLen sa)))) :
    BigBoundSoundRelativeBelow P cert plan world g (qualified (funName g)) slope slack maxDepth := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine ⟨fun d' vs v =>
      ∃ vA sa, vs = [vA] ∧ sA.firBytes vA sa ∧ sa.length ≤ d' ∧
        v = .lit (.nat (Ix.Kernel.primBytesLen sa)),
    fun fd hfun d' hdLt vs ws h r h' hbtvrs _ evN => ?_,
    fun d' _ _ ⟨vA, sa, hvs, ha, hl, hv⟩ => by subst hvs; subst hv; exact hBody d' vA sa ha hl,
    fun _ _ _ _ _ _ ev => ev⟩
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  have hplain : isPlainExpr (.call "KernelPrim::klimbs_of_field" (some [])
      [.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]]) = true := by
    simp [isPlainExpr, isPlainList, sA.isPlain_unwrap]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨_, vLen, h1', _, evLen, calKof⟩ := evalExprN_call1_inv evBody
  obtain ⟨dOp, pa, hA, hltOp, evA, calLen⟩ := evalExprN_call1_inv evLen
  obtain ⟨_, sa, hfa, hsA⟩ := sA.eval_unwrap aNm [(aNm, _)] (by simp) h1 evA.toEvalExpr
  have hdOpLt : dOp < natLimit := by omega
  obtain ⟨_, hrc, hlen⟩ := kc.primBytesLen_klimbs_N dOp sa pa hA vLen h1' r h' hdOpLt hsA calLen calKof.toEvalFn
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primBytesLen sa)), ⟨_, sa, rfl, hfa, by omega, rfl⟩,
    .bigNat hrc.toRepLimbs⟩

/-- 15b. **S7-3 Sound `ixvm.prim.str_byte_size` (`.base (.nat bOut)`, `C3d-5` + `C3d-6`, ZERO `hLenBound`):**
matches `KernelPrimLink.lean:1098` (`KernelPrim::bytestream_len (sA.unwrapExpr aNm)`).
For any `maxDepth ≤ min bOut natLimit`, `sa.length ≤ dOp < d' < maxDepth ≤ min bOut natLimit`
is derived directly from `EvalFnN` depth — ZERO false `hLenBound`! -/
theorem kernelPrim_str_byte_size_field_adapted_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {world : World F}
    {g : FunId} {aNm : String} {slope slack maxDepth bOut : Nat} {rStream : BigRep}
    (hMax : maxDepth ≤ min bOut natLimit)
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm]
      (.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut))
    (hBody : ∀ d' vA sa, sA.firBytes vA sa → sa.length ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primBytesLen sa)))) :
    BigBoundSoundRelativeBelow P cert plan world g (qualified (funName g)) slope slack maxDepth := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine ⟨fun d' vs v =>
      ∃ vA sa, vs = [vA] ∧ sA.firBytes vA sa ∧ sa.length ≤ d' ∧
        v = .lit (.nat (Ix.Kernel.primBytesLen sa)),
    fun fd hfun d' hdLt vs ws h r h' hbtvrs _ evN => ?_,
    fun d' _ _ ⟨vA, sa, hvs, ha, hl, hv⟩ => by subst hvs; subst hv; exact hBody d' vA sa ha hl,
    fun _ _ _ _ _ _ ev => ev⟩
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  have hplain : isPlainExpr (.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]) = true := by
    simp [isPlainExpr, isPlainList, sA.isPlain_unwrap]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨dOp, pa, hA, hltOp, evA, calLen⟩ := evalExprN_call1_inv evBody
  obtain ⟨_, sa, hfa, hsA⟩ := sA.eval_unwrap aNm [(aNm, _)] (by simp) h1 evA.toEvalExpr
  obtain ⟨rfl, rfl, hlen⟩ := kc.primBytesLen_N dOp sa pa hA r h' hsA calLen
  have hlt : Ix.Kernel.primBytesLen sa < min bOut natLimit := by
    rw [Ix.Kernel.primBytesLen_list]; omega
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primBytesLen sa)), ⟨_, sa, rfl, hfa, by omega, rfl⟩, .nat hlt⟩

/-- 16a. Adapted `ixvm.prim.str_last_char` (`.base (.nat bOut)` with `1114112 ≤ bOut`, `C3d-6`),
exposing `∃ cs, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d'`. -/
theorem kernelPrim_str_last_char_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm : String}
    {slope slack bOut : Nat} {rStream : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    (hbOut : 1114112 ≤ bOut)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm]
      (.call "KernelPrim::utf8_last_codepoint" (some []) [sA.unwrapExpr aNm]))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut))
    (hBody : ∀ d' vA bs, sA.firBytes vA bs →
      (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primUtf8LastChar bs)))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun d' vs v =>
      ∃ vA bs, vs = [vA] ∧ sA.firBytes vA bs ∧
        (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') ∧
        v = .lit (.nat (Ix.Kernel.primUtf8LastChar bs)))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vA, bs, hvs, ha, hutf, hv⟩ => by subst hvs; subst hv; exact hBody d' vA bs ha hutf)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  have hplain : isPlainExpr (.call "KernelPrim::utf8_last_codepoint" (some []) [sA.unwrapExpr aNm]) = true := by
    simp [isPlainExpr, isPlainList, sA.isPlain_unwrap]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨dOp, pa, hA, hltOp, evA, calOp⟩ := evalExprN_call1_inv evBody
  obtain ⟨_, bs, hfa, hsA⟩ := sA.eval_unwrap aNm [(aNm, _)] (by simp) h1 evA.toEvalExpr
  obtain ⟨rfl, ⟨cs, hcs, hcsLen, hbsLen⟩, rfl⟩ := kc.primUtf8LastChar_N dOp bs pa hA r h' hsA calOp
  have hltMax : Ix.Kernel.primUtf8LastChar bs < 1114112 := by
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
  exact ⟨.lit (.nat (Ix.Kernel.primUtf8LastChar bs)),
    ⟨_, bs, rfl, hfa, ⟨cs, hcs, by omega, by omega⟩, rfl⟩, .nat hlt⟩

/-- 16b. Adapted `ixvm.prim.str_last_char` (`.bigNat` via `klimbs_of_field`, `C3d-6`,
matching `KernelPrimLink.lean:1103-1104`). Note: because `primUtf8LastChar bs < 1114112 < natLimit`
always holds unconditionally, this template requires NO `maxDepth` cap! -/
theorem kernelPrim_str_last_char_bigNat_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {aNm : String}
    {slope slack : Nat} {rStream : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    (hwf : WorldHasFn world (qualified (funName g)) [aNm]
      (.call "KernelPrim::klimbs_of_field" (some [])
        [.call "KernelPrim::utf8_last_codepoint" (some []) [sA.unwrapExpr aNm]]))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (hBody : ∀ d' vA bs, sA.firBytes vA bs →
      (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primUtf8LastChar bs)))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  have kbase := KernelPrimContracts.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun d' vs v =>
      ∃ vA bs, vs = [vA] ∧ sA.firBytes vA bs ∧
        (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') ∧
        v = .lit (.nat (Ix.Kernel.primUtf8LastChar bs)))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun d' _ _ ⟨vA, bs, hvs, ha, hutf, hv⟩ => by subst hvs; subst hv; exact hBody d' vA bs ha hutf)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1
  have hplain : isPlainExpr (.call "KernelPrim::klimbs_of_field" (some [])
      [.call "KernelPrim::utf8_last_codepoint" (some []) [sA.unwrapExpr aNm]]) = true := by
    simp [isPlainExpr, isPlainList, sA.isPlain_unwrap]
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨_, vCp, h1', _, evCp, calKof⟩ := evalExprN_call1_inv evBody
  obtain ⟨dOp, pa, hA, hltOp, evA, calOp⟩ := evalExprN_call1_inv evCp
  obtain ⟨_, bs, hfa, hsA⟩ := sA.eval_unwrap aNm [(aNm, _)] (by simp) h1 evA.toEvalExpr
  obtain ⟨rfl, ⟨cs, hcs, hcsLen, hbsLen⟩, rfl⟩ := kc.primUtf8LastChar_N dOp bs pa hA vCp h1' hsA calOp
  have hltMax : Ix.Kernel.primUtf8LastChar bs < natLimit := by
    have hs := Ix.Kernel.primUtf8LastChar_eq (String.ofList cs)
    have hba : (String.ofList cs).toByteArray.data.toList = bs := by
      rw [Ix.Kernel.string_toByteArray_data_toList, String.toList_ofList, hcs]
    rw [hba, String.toList_ofList] at hs
    rw [hs]
    exact lt_trans (KernelPrimSpec.char_toNat_lt (cs.getLastD 'A')) (by decide)
  obtain ⟨_, hrc⟩ := kbase.klimbs_of_field_nat fc hltMax calKof.toEvalFn
  rw [hRet]
  exact ⟨.lit (.nat (Ix.Kernel.primUtf8LastChar bs)),
    ⟨_, bs, rfl, hfa, ⟨cs, hcs, by omega, by omega⟩, rfl⟩, .bigNat hrc.toRepLimbs⟩

/-- 17. Adapted `ixvm.prim.str_utf8_encode` (`KernelPrim::utf8_encode_prepend`, `C3d-6`, O(1)). -/
theorem kernelPrim_str_utf8_encode_adapted_bigBoundSoundRelative {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {cpNm tlNm : String}
    {slope slack : Nat} {rCh rStream : BigRep}
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (cA : CharBigInAdapter (F := F) P cert plan world rCh)
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    (hct : cpNm ≠ tlNm)
    (hwf : WorldHasFn world (qualified (funName g)) [cpNm, tlNm]
      (sA.wrapExpr (.call "KernelPrim::utf8_encode_prepend" (some []) [cA.unwrapExpr cpNm, sA.unwrapExpr tlNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rCh, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hBody : ∀ vCh vTl (ch : Char) bs, cA.firChar vCh ch → sA.firBytes vTl bs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [vCh, vTl] = .ok (sA.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs))) :
    BigBoundSoundRelative P cert plan world g (qualified (funName g)) slope slack := by
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  refine BigBoundSoundRelative.ofChipAndBody (firSpec := fun _ vs v =>
      ∃ (vCh vTl : IxCC.Fir.Val) (ch : Char) (bs : List UInt8), vs = [vCh, vTl] ∧ cA.firChar vCh ch ∧ sA.firBytes vTl bs ∧
        v = sA.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs))
    ⟨fun fd hfun d' vs ws h r h' hbtvrs _ evN => ?_⟩
    (fun _ _ _ ⟨vCh, vTl, ch, bs, hvs, hc, hb, hv⟩ => by
      subst hvs; subst hv; obtain ⟨k, hk, hr⟩ := hBody vCh vTl ch bs hc hb; exact ⟨k, by omega, hr⟩)
    BoundLink.evalFnN_redirect_refl
  rw [hParam fd hfun] at hbtvrs
  cases hbtvrs with | cons h1 t1 =>
  cases t1 with | cons h2 t2 =>
  cases t2
  have hplain : isPlainExpr (sA.wrapExpr (.call "KernelPrim::utf8_encode_prepend" (some []) [cA.unwrapExpr cpNm, sA.unwrapExpr tlNm])) = true :=
    sA.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, cA.isPlain_unwrap, sA.isPlain_unwrap])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain evN
  obtain ⟨sPtr, h1', evCall, hWrapOut⟩ := sA.eval_wrapN d' [(cpNm, _), (tlNm, _)] _ evBody
  obtain ⟨_, vCp, ptl, hCp, hTl, _, evCp, evTl, calOp⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨extCp, ch, hfc, rfl⟩ := cA.eval_unwrap cpNm [(cpNm, _), (tlNm, _)] (by simp) h1 evCp.toEvalExpr
  obtain ⟨_, bs, hfb, hsTl⟩ := sA.eval_unwrap tlNm [(cpNm, _), (tlNm, _)] (by simp [beq_false_of_ne hct])
    (h2.extend extCp) evTl.toEvalExpr
  obtain ⟨_, hsOut⟩ := kc.primUtf8EncodePrepend ch bs ptl hTl sPtr h1' hsTl calOp.toEvalFn
  obtain ⟨_, hbtvrOut⟩ := hWrapOut _ hsOut
  rw [hRet]
  exact ⟨sA.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs), ⟨_, _, ch, bs, rfl, hfc, hfb, rfl⟩, hbtvrOut⟩

end S7SoundnessRepairs

/-! ### Section 9.6: Mechanical Axiom Fences for S7-3 Soundness Repairs -/

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.blake3_hash_certified_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_hash_certified_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.blake3_hash_words_certified_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3_hash_words_certified_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_str_byte_size_bigNat_adapted_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_str_byte_size_bigNat_adapted_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.CodecBytesBoundSound.kernelPrim_int_add_adapted_bigBoundSoundRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelPrim_int_add_adapted_bigBoundSoundRelative

end IxCC.AiurBackend.CodecBytesBoundSound
