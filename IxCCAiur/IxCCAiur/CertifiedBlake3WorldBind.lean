import IxCCAiur.StreamElimBridge
import IxCCAiur.CertifiedBlake3World

/-! # Transfer of the Blake3 compression sub-world

`blake3CompressWorld_unfusedWorldExcept`: a source that holds `Blake3Spec.CW.Blake3CompressWorld`
and whose library functions make no `Prog::` calls outside `skip` holds it in the unfused world
of the field-lowering gate. The proofs are those of `StreamElimBridge` for the full library
world, restricted to the sub-world's fields. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamElimBridge.CW

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon isPlainExpr isPlainList isPlainArms
   isPlainExpr_qualifyExprF vE litE letE matchE callE funName ctorNameOf)
open IxCC.AiurBackend.Gadgets (WorldHasFn FieldCompatible)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv
   evalExprN_literal_inv evalExprN_var_inv evalExprN_binary_inv
   evalExprN_call_inv evalExprN_let_bind_inv evalExprN_let_wildcard_inv
   evalExprN_store_inv evalExprN_load_inv evalExprN_construct_inv)
open IxCC.AiurBackend.TypedRep (Rep dataName dataQName scanFeatures dataIsPtr)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedBackward (TVR)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.BigNatLower (BigNatPlan FastRepEnv BigRep)
open IxCC.AiurBackend.BigNatWholeProof
  (BVR BTVR BTVRDataFields firValCtorDepth firValCtorDepthList isUnboundFnName BigLoweredWorld)
open IxCC.AiurBackend.BigNatChainBridge
  (aiurValInlineDepth aiurValListInlineDepth romMaxInlineDepth romValDepthBound
   aiurValInlineDepth_le_romMaxInlineDepth)
open IxCC.AiurBackend.WitnessIO (ByteStreamRel DataByteListRel DataByteListDesc IxVMIOWorld)
open IxCC.AiurBackend.CompressionIntrinsics
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (rewriteCoreTy coreTyNoByteStream rewriteCoreTy_inj StreamValRel ConstantSafeForByteList
   consArmBinds)
open IxCC.AiurBackend.Sq5Forward (HeapValRel EnvRel)
open IxCC.AiurBackend.ParamsEntry
open IxCC.AiurBackend.BoundLink (DigestWordsLayout firDigestWords)
open IxCC.AiurBackend.CodecBytesBoundSound
open IxCC.AiurBackend.StreamElimBridge

variable {F : Type} [Field F] [DecidableEq F]

private theorem unfusedWorldExcept_prepare_nonProg_sub {skip : List String}
    {s : Generic.Source F} {fnsRun : List Fn}
    {nm : String} {args : List (SourceValue F)}
    {res : Types × Environment F Nat × Aiur.Generic.Expr F}
    (hnp : InlineFuseProof.isProgQName nm = false)
    (hprep : (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun).prepare nm args = .ok res) :
    s.world.prepare nm args = .ok res := by
  rw [InlineFuseDriverBridge.unfusedWorldExcept,
      InlineFuseProof.overlayWorld_prepare_nonProg _ fnsRun hnp args] at hprep
  exact (InlineFuseDriverBridge.worldSub_stripProgAndSkipWorld skip s.world).prepare_sub _ _ _ hprep


theorem blake3CompressWorld_transfer {w1 w2 : World F}
    (haux : InlineFuseProof.SameAuxWorld w2 w1)
    (hprep : ∀ nm args res, InlineFuseProof.isProgQName nm = false →
      w2.prepare nm args = .ok res → w1.prepare nm args = .ok res)
    (htr : ∀ nm args h r h', InlineFuseProof.isProgQName nm = false →
      EvalFn w2 nm args h r h' → EvalFn w1 nm args h r h')
    (hlib : Blake3Spec.CW.Blake3CompressWorld w1) :
    Blake3Spec.CW.Blake3CompressWorld w2 := by
  have hfn : ∀ {nm ps body}, InlineFuseProof.isProgQName nm = false →
      WorldHasFn w1 nm ps body → WorldHasFn w2 nm ps body :=
    fun hnp hw args ts locs e hp => hw args ts locs e (hprep _ _ _ hnp hp)
  exact
    { maps :=
        { from_field := fun v h r h' ev => hlib.maps.from_field v h r h' (htr _ _ _ _ _ (by decide) ev)
          range_pair := fun v1 v2 h r h' ev => hlib.maps.range_pair v1 v2 h r h' (htr _ _ _ _ _ (by decide) ev)
          raw_xor := fun v1 v2 h r h' ev => hlib.maps.raw_xor v1 v2 h r h' (htr _ _ _ _ _ (by decide) ev)
          raw_xor_split4 := fun v1 v2 h r h' ev => hlib.maps.raw_xor_split4 v1 v2 h r h' (htr _ _ _ _ _ (by decide) ev)
          raw_xor_split7 := fun v1 v2 h r h' ev => hlib.maps.raw_xor_split7 v1 v2 h r h' (htr _ _ _ _ _ (by decide) ev) }
      constDepth_pos := haux.constDepth_eq ▸ hlib.constDepth_pos
      const_bytes := fun n hn => by rw [haux.constant_eq]; exact hlib.const_bytes n hn
      u8_to_field := hfn (by decide) hlib.u8_to_field
      u8_from_fields := hfn (by decide) hlib.u8_from_fields
      u8_xor := hfn (by decide) hlib.u8_xor
      u8_xor_split4 := hfn (by decide) hlib.u8_xor_split4
      u8_xor_split7 := hfn (by decide) hlib.u8_xor_split7
      u8_xor_check_right := hfn (by decide) hlib.u8_xor_check_right
      u8_xor_split4_check_right := hfn (by decide) hlib.u8_xor_split4_check_right
      u8_xor_split7_check_right := hfn (by decide) hlib.u8_xor_split7_check_right
      u8_join4 := hfn (by decide) hlib.u8_join4
      u8_join7 := hfn (by decide) hlib.u8_join7
      u32_from_bytes := hfn (by decide) hlib.u32_from_bytes
      u32_to_bytes := hfn (by decide) hlib.u32_to_bytes
      u32_compact_field := hfn (by decide) hlib.u32_compact_field
      u32_compact := hfn (by decide) hlib.u32_compact
      u32_from_fields := hfn (by decide) hlib.u32_from_fields
      u32_add := hfn (by decide) hlib.u32_add
      u32_add3 := hfn (by decide) hlib.u32_add3
      u32_xor := hfn (by decide) hlib.u32_xor
      u32_rotr8 := hfn (by decide) hlib.u32_rotr8
      u32_rotr16 := hfn (by decide) hlib.u32_rotr16
      u32_xor_rotr7 := hfn (by decide) hlib.u32_xor_rotr7
      u32_xor_rotr12 := hfn (by decide) hlib.u32_xor_rotr12
      u32_add3_xor_rotr16 := hfn (by decide) hlib.u32_add3_xor_rotr16
      u32_add3_xor_rotr8 := hfn (by decide) hlib.u32_add3_xor_rotr8
      u32_add_xor_rotr12 := hfn (by decide) hlib.u32_add_xor_rotr12
      u32_add_xor_rotr7 := hfn (by decide) hlib.u32_add_xor_rotr7
      u64_is_zero := hfn (by decide) hlib.u64_is_zero
      u64_wrapping_succ := hfn (by decide) hlib.u64_wrapping_succ
      fields_is_zero := hfn (by decide) hlib.fields_is_zero
      blake3_iv := hfn (by decide) hlib.blake3_iv
      blake3_g_function := hfn (by decide) hlib.blake3_g_function
      blake3_compress_inner_j := hfn (by decide) hlib.blake3_compress_inner_j
      blake3_permute_state := hfn (by decide) hlib.blake3_permute_state
      blake3_compress_init := hfn (by decide) hlib.blake3_compress_init
      blake3_compress := hfn (by decide) hlib.blake3_compress
      blake3_digest_bytes := hfn (by decide) hlib.blake3_digest_bytes
      blake3_address_to_fields := hfn (by decide) hlib.blake3_address_to_fields
      blake3_address_from_fields := hfn (by decide) hlib.blake3_address_from_fields
      blake3_pack_word := hfn (by decide) hlib.blake3_pack_word }

theorem blake3CompressWorld_unfusedWorldExcept {skip : List String} {s : Generic.Source F}
    {fnsRun : List Fn}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hb3 : Blake3Spec.CW.Blake3CompressWorld s.world) :
    Blake3Spec.CW.Blake3CompressWorld (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) :=
  blake3CompressWorld_transfer
    (InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun)
    (fun _ _ _ hnp hp => unfusedWorldExcept_prepare_nonProg_sub hnp hp)
    (fun _ _ _ _ _ hnp ev => InlineFuseDriverBridge.evalFn_unfusedWorldExcept_to_source hlib fnsRun hnp ev)
    hb3
end IxCC.AiurBackend.StreamElimBridge.CW
