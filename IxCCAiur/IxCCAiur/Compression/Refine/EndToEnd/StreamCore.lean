import IxCCAiur.Compression.Refine.EndToEnd.StreamIntDivision
import IxCCAiur.Compression.Refine.EndToEnd.StreamIntMore
import IxCCAiur.Compression.Refine.EndToEnd.StreamStringAdapters
import IxCCAiur.Compression.Refine.EndToEnd.StreamUtf8
import IxCCAiur.Compression.Refine.EndToEnd.StreamStrings
import IxCCAiur.Compression.Refine.EndToEnd.StreamIntCalls
import IxCCAiur.Compression.Refine.EndToEnd.StreamHashCalls
import IxCCAiur.Compression.Refine.EndToEnd.StreamBytes
import IxCCAiur.StreamElimStageBBridge
import IxCCAiur.CertifiedBindings23Concrete

/-! # Non-stream bindings in the unfused overlay

Transfer the primitive library contracts and interpret the actual adapter
expressions in the overlay. The two fixed-size hashes use the Stage A function
and the actual writer call sequence.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo Val Code Alt Arg Rhs Env)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower (funName qualified qualifyExprF natLimit)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.TypedRep (Rep dataName dataIsPtr scanFeatures)
open IxCC.AiurBackend.BoundLink (funParamReps funRetRep)
open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof (bigFast paramBigReps retBigRep)
open IxCC.AiurBackend.CodecBytesBoundSound
open IxCC.AiurBackend.KernelPrimSpec (checkKernelPrimWorld bytesCommonPrefixLen)
open IxCC.AiurBackend.BytesPrimSpec (checkBytesPrimWorld)
open IxCC.AiurBackend.Blake3Spec (checkBlake3World)
open IxCC.AiurBackend.CertifiedBindings23
open CertifiedBindings23Concrete
open IxCCAiur.IxVM.Wire
open private CertifiedBindings23.byteListLen_ofUInt8List from IxCCAiur.CertifiedBindings23
open private StreamElimStageBBridge.unfusedWorldExcept_prepare_nonProg_sub_ab
  from IxCCAiur.StreamElimStageBBridge

variable {F : Type} [Field F] [DecidableEq F]

private theorem primitiveNames :
    KernelPrimSpec.expectedKernelPrimFnsNat.all (fun p => !InlineFuseProof.isProgQName p.1) = true := by
  decide

theorem kernelWorld {skip : List String} {s : Generic.Source F} {fns : List Lower.Fn}
    (lib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (src : KernelPrimSpec.KernelPrimWorld s.world) :
    KernelPrimSpec.KernelPrimWorld (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) := by
  have tr : ∀ nm args h r h', InlineFuseProof.isProgQName nm = false →
      EvalFn (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) nm args h r h' →
      EvalFn s.world nm args h r h' :=
    fun _ _ _ _ _ np ev => InlineFuseDriverBridge.evalFn_unfusedWorldExcept_to_source lib fns np ev
  refine ⟨?_, ?_⟩
  · exact {
      u64 := InlineFuseDriverBridge.u64Contracts_transfer tr src.base.u64
      u8_to_field := fun x0 x1 x2 x3 ev =>
        src.base.u8_to_field x0 x1 x2 x3 (tr _ _ _ _ _ (by decide) ev)
      u8_from_field := fun x0 x1 x2 x3 ev =>
        src.base.u8_from_field x0 x1 x2 x3 (tr _ _ _ _ _ (by decide) ev)
      u64_from_fields := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ev =>
        src.base.u64_from_fields x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (tr _ _ _ _ _ (by decide) ev)
      u64_add := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 ev =>
        src.base.u64_add x0 x1 x2 x3 x4 x5 x6 x7 x8 (tr _ _ _ _ _ (by decide) ev)
      u64_eq := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 ev =>
        src.base.u64_eq x0 x1 x2 x3 x4 x5 x6 x7 x8 (tr _ _ _ _ _ (by decide) ev)
      u32_from_bytes := fun x0 x1 x2 x3 ev =>
        src.base.u32_from_bytes x0 x1 x2 x3 (tr _ _ _ _ _ (by decide) ev)
      u32_to_bytes := fun x0 x1 x2 x3 x4 x5 ev =>
        src.base.u32_to_bytes x0 x1 x2 x3 x4 x5 (tr _ _ _ _ _ (by decide) ev)
      u32_from_field := fun x0 x1 x2 x3 ev =>
        src.base.u32_from_field x0 x1 x2 x3 (tr _ _ _ _ _ (by decide) ev)
      u32_less_than_fields := fun x0 x1 x2 x3 x4 ev =>
        src.base.u32_less_than_fields x0 x1 x2 x3 x4 (tr _ _ _ _ _ (by decide) ev)
    }
  · intro entry mem args ts locs body prep
    apply src.hasFn entry mem args ts locs body
    refine StreamElimStageBBridge.unfusedWorldExcept_prepare_nonProg_sub_ab ?_ prep
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    simpa only [Bool.not_eq_true'] using List.all_eq_true.mp primitiveNames p hp

/-- Layout, wrapper and FIR implementation of one linked function. -/
inductive Core (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (hash : StreamHashCalls.Hash P) (w : World F) (g : FunId) : Prop where
  | bitVecToNat {fd : Fun} {wNm nNm : String}
    {rW rN rOut : BigRep} {r0 r1 : IxCC.Fir.Rep}
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeBitVecToNat)
    (lW : LimbsBigInAdapter (F := F) P cert plan w rW)
    (lN : LimbsBigInAdapter (F := F) P cert plan w rN)
    (lOut : LimbsBigOutAdapter (F := F) P cert plan w rOut)
    (hwn : wNm ≠ nNm)
    (hwf : WorldHasFn w (qualified (funName g)) [wNm, nNm]
      (lOut.wrapExpr (.call "KernelPrim::bitvec_to_nat" (some []) [lW.unwrapExpr wNm, lN.unwrapExpr nNm])))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rW, rN])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut) : Core P cert plan hash w g
  | bitVecUlt {fd : Fun} {wNm lNm rNm : String}
    {rW rL rR rOut : BigRep}
    {cFalse cTrue : CtorInfo} {asFieldNat : Bool} {r0 r1 r2 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1), (2, r2)])
    (hbody : fd.body = firCodeBitVecUlt cFalse cTrue asFieldNat)
    (lW : LimbsBigInAdapter (F := F) P cert plan w rW)
    (lL : LimbsBigInAdapter (F := F) P cert plan w rL)
    (lR : LimbsBigInAdapter (F := F) P cert plan w rR)
    (bOut : BoolBigOutAdapter (F := F) P cert plan w rOut)
    (hm : FirBoolOutMatches bOut cFalse cTrue asFieldNat)
    (hwl : wNm ≠ lNm) (hwr : wNm ≠ rNm) (hlr : lNm ≠ rNm)
    (hwf : WorldHasFn w (qualified (funName g)) [wNm, lNm, rNm]
      (bOut.wrapExpr (.call "KernelPrim::bitvec_ult" (some [])
        [lW.unwrapExpr wNm, lL.unwrapExpr lNm, lR.unwrapExpr rNm])))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rW, rL, rR])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut) : Core P cert plan hash w g
  | byteCrumbs4 {fd : Fun} {argNm : String}
    {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo} {r0 : IxCC.Fir.Rep}
    (hAr : cOut.arity = 4)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeByteCrumbs4 cOut ∨ fd.body = StreamBytes.crumbsCode cOut)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : QuadFieldLayout P cert dOut cOut idx entry b)
    (hIn : rIn = .w8 ∨ ∃ bIn, rIn = .nat bIn)
    (hwf : WorldHasFn w (qualified (funName g)) [argNm]
      (wrapQuadBody (F := F) dOut (Lower.ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::byte_crumbs4" (some []) [.var argNm])))
    (hParam : ∀ fd', P.fun? g = some fd' → funParamReps P cert g fd' = [rIn])
    (hRet : funRetRep P cert g = .data dOut) : Core P cert plan hash w g
  | digestWordsEq {fd : Fun} {aNm bNm : String}
    {rBool : Rep} {dIn idx b : Nat} {cIn cFalse cTrue : CtorInfo}
    {entry : IxCC.Lam.CtorInfo} {asFieldNat : Bool} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeDigestWordsEq cIn.key cFalse cTrue asFieldNat ∨
      (asFieldNat = false ∧ fd.body = StreamBytes.compareCode cIn.key cFalse cTrue 8))
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (LBool : BoolOutLayout P cert rBool)
    (hLBool : ∀ b : Bool, LBool.firBool b =
      if asFieldNat then .lit (.nat (if b then 1 else 0)) else firBoolVal cFalse cTrue b)
    (hab : aNm ≠ bNm)
    (hbFresh : bNm ∉ (List.range 8).map fun i => s!"_bp_{"a"}_{i}")
    (hwf : WorldHasFn w (qualified (funName g)) [aNm, bNm]
      (bytesDigestWordsEqBody (F := F) LBool dIn (Lower.ctorNameOf idx cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) aNm bNm))
    (hParam : ∀ fd', P.fun? g = some fd' → funParamReps P cert g fd' = [.data dIn, .data dIn])
    (hRet : funRetRep P cert g = rBool) : Core P cert plan hash w g
  | intNatAbs {fd : Fun} {aNm : String}
    {rInt rOut : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeIntNatAbs cMk.key)
    (iA : SignedNatBigAdapter (F := F) P cert plan w rInt)
    (hiA : StreamIntCalls.Matches iA cMk cFalse cTrue)
    (lOut : LimbsBigOutAdapter (F := F) P cert plan w rOut)
    (hwf : WorldHasFn w (qualified (funName g)) [aNm]
      (iA.unwrapWrap aNm (lOut.wrapExpr (.call "KernelPrim::int_nat_abs" (some []) [iA.argExpr aNm]))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut) : Core P cert plan hash w g
  | intNeg {fd : Fun} {aNm : String}
    {rInt : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = StreamIntCalls.negCode cMk cFalse cTrue)
    (iA : SignedNatBigAdapter (F := F) P cert plan w rInt)
    (hiA : StreamIntCalls.Matches iA cMk cFalse cTrue)
    (hwf : WorldHasFn w (qualified (funName g)) [aNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_neg" (some []) [iA.argExpr aNm]))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) : Core P cert plan hash w g
  | intMul {fd : Fun} {aNm bNm : String}
    {rInt : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = StreamIntCalls.mulCode cMk cFalse cTrue)
    (iA : SignedNatBigAdapter (F := F) P cert plan w rInt)
    (hiA : StreamIntCalls.Matches iA cMk cFalse cTrue)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn w (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_mul" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) : Core P cert plan hash w g
  | intPow {fd : Fun} {aNm eNm : String}
    {rInt rLimb : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = StreamIntCalls.powCode cMk cFalse cTrue)
    (iA : SignedNatBigAdapter (F := F) P cert plan w rInt)
    (hiA : StreamIntCalls.Matches iA cMk cFalse cTrue)
    (lIn : LimbsBigInAdapter (F := F) P cert plan w rLimb)
    (hae : aNm ≠ eNm) (hFreshE : eNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn w (qualified (funName g)) [aNm, eNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_pow" (some []) [iA.argExpr aNm, lIn.unwrapExpr eNm]))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) : Core P cert plan hash w g
  | intAdd {fd : Fun} {aNm bNm : String}
    {rInt : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = StreamIntCalls.addCode cMk cFalse cTrue)
    (iA : SignedNatBigAdapter (F := F) P cert plan w rInt)
    (hiA : StreamIntCalls.Matches iA cMk cFalse cTrue)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn w (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_add" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) : Core P cert plan hash w g
  | intSub {fd : Fun} {aNm bNm : String}
    {rInt : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : StreamIntCalls.SubBody P cMk cFalse cTrue fd.body)
    (iA : SignedNatBigAdapter (F := F) P cert plan w rInt)
    (hiA : StreamIntCalls.Matches iA cMk cFalse cTrue)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn w (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_sub" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) : Core P cert plan hash w g
  | intEdiv {fd : Fun} {aNm bNm : String}
    {rInt : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = StreamIntCalls.edivCode cMk cFalse cTrue)
    (iA : SignedNatBigAdapter (F := F) P cert plan w rInt)
    (hiA : StreamIntCalls.Matches iA cMk cFalse cTrue)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn w (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_ediv" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) : Core P cert plan hash w g
  | intEmod {fd : Fun} {aNm bNm : String}
    {rInt : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = StreamIntCalls.emodCode cMk cFalse cTrue)
    (iA : SignedNatBigAdapter (F := F) P cert plan w rInt)
    (hiA : StreamIntCalls.Matches iA cMk cFalse cTrue)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn w (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_emod" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) : Core P cert plan hash w g
  | intBmod {fd : Fun} {aNm mNm : String}
    {rInt rLimb : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = StreamIntCalls.bmodCode cMk cFalse cTrue)
    (iA : SignedNatBigAdapter (F := F) P cert plan w rInt)
    (hiA : StreamIntCalls.Matches iA cMk cFalse cTrue)
    (lIn : LimbsBigInAdapter (F := F) P cert plan w rLimb)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn w (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_bmod" (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) : Core P cert plan hash w g
  | intBdiv {fd : Fun} {aNm mNm : String}
    {rInt rLimb : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : StreamIntCalls.BdivBody P cMk cFalse cTrue fd.body)
    (iA : SignedNatBigAdapter (F := F) P cert plan w rInt)
    (hiA : StreamIntCalls.Matches iA cMk cFalse cTrue)
    (lIn : LimbsBigInAdapter (F := F) P cert plan w rLimb)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn w (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_bdiv" (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) : Core P cert plan hash w g
  | strUtf8Encode {fd : Fun} {cpNm tlNm : String}
    {rCh rStream : BigRep}
    {cNil cCons cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = StreamStrings.encodeCode cCons cFalse cTrue)
    (cA : CharBigInAdapter (F := F) P cert plan w rCh)
    (hcA : ∀ v ch, cA.firChar v ch → v = .lit (.nat ch.toNat))
    (sA : ByteStreamBigAdapter (F := F) P cert plan w rStream)
    (hsA : StreamStrings.Matches sA cNil cCons)
    (hct : cpNm ≠ tlNm)
    (hwf : WorldHasFn w (qualified (funName g)) [cpNm, tlNm]
      (sA.wrapExpr (.call "KernelPrim::utf8_encode_prepend" (some []) [cA.unwrapExpr cpNm, sA.unwrapExpr tlNm])))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rCh, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream) : Core P cert plan hash w g
  | strByteSizeBigNat {fd : Fun} {aNm : String}
    {rStream : BigRep}
    {cNil cCons : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hne : cNil.key ≠ cCons.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = StreamStrings.sizeCode g cNil cCons)
    (sA : ByteStreamBigAdapter (F := F) P cert plan w rStream)
    (hsA : StreamStrings.Matches sA cNil cCons)
    (hwf : WorldHasFn w (qualified (funName g)) [aNm]
      (.call "KernelPrim::klimbs_of_field" (some [])
        [.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]]))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat) : Core P cert plan hash w g
  | strByteSizeField {fd : Fun} {aNm : String}
    {bOut : Nat} (hOut : natLimit ≤ bOut) {rStream : BigRep}
    {cNil cCons : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hne : cNil.key ≠ cCons.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = StreamStrings.sizeCode g cNil cCons)
    (sA : ByteStreamBigAdapter (F := F) P cert plan w rStream)
    (hsA : StreamStrings.Matches sA cNil cCons)
    (hwf : WorldHasFn w (qualified (funName g)) [aNm]
      (.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut)) : Core P cert plan hash w g
  | strAppend {fd : Fun} {aNm bNm : String}
    {rStream : BigRep}
    {cNil cCons : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hne : cNil.key ≠ cCons.key) (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeStrAppend g cNil cCons)
    (sA : ByteStreamBigAdapter (F := F) P cert plan w rStream)
    (hsA : StreamStrings.Matches sA cNil cCons)
    (hab : aNm ≠ bNm)
    (hwf : WorldHasFn w (qualified (funName g)) [aNm, bNm]
      (sA.wrapExpr (.call "KernelPrim::bytestream_concat" (some []) [sA.unwrapExpr aNm, sA.unwrapExpr bNm])))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream) : Core P cert plan hash w g
  | strEq {fd : Fun} {aNm bNm : String}
    {rStream rOut : BigRep}
    {cNil cCons cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : StreamStrings.EqBody P cNil cCons cFalse cTrue fd.body)
    (sA : ByteStreamBigAdapter (F := F) P cert plan w rStream)
    (hsA : StreamStrings.Matches sA cNil cCons)
    (bOut : BoolBigOutAdapter (F := F) P cert plan w rOut)
    (hbOut : FirBoolOutMatches bOut cFalse cTrue false)
    (hab : aNm ≠ bNm)
    (hwf : WorldHasFn w (qualified (funName g)) [aNm, bNm]
      (bOut.wrapExpr (.call "KernelPrim::bytestream_eq" (some []) [sA.unwrapExpr aNm, sA.unwrapExpr bNm])))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut) : Core P cert plan hash w g
  | strLastChar {fd : Fun} {aNm : String}
    {bOut : Nat} {rStream : BigRep}
    {cNil cCons cFalse cTrue : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : StreamStrings.LastBody P cNil cCons cFalse cTrue fd.body)
    (sA : ByteStreamBigAdapter (F := F) P cert plan w rStream)
    (hsA : StreamStrings.Matches sA cNil cCons)
    (hbOut : 1114112 ≤ bOut)
    (hwf : WorldHasFn w (qualified (funName g)) [aNm]
      (.call "KernelPrim::utf8_last_codepoint" (some []) [sA.unwrapExpr aNm]))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut)) : Core P cert plan hash w g
  | strLastCharBigNat {fd : Fun} {aNm : String}
    {rStream : BigRep}
    {cNil cCons cFalse cTrue : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : StreamStrings.LastBody P cNil cCons cFalse cTrue fd.body)
    (sA : ByteStreamBigAdapter (F := F) P cert plan w rStream)
    (hsA : StreamStrings.Matches sA cNil cCons)
    (hwf : WorldHasFn w (qualified (funName g)) [aNm]
      (.call "KernelPrim::klimbs_of_field" (some [])
        [.call "KernelPrim::utf8_last_codepoint" (some []) [sA.unwrapExpr aNm]]))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat) : Core P cert plan hash w g
  | hashLeaf33 {dNm : String}
    {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : BoundLink.DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hwf : WorldHasFn w (qualified (funName g)) [dNm]
      (unpackDigestWordsBody dIn (Lower.ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
       packDigestWordsBody dOut (Lower.ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hSim : hash.out = cOut ∧ StreamHashCalls.Leaf hash g cIn) : Core P cert plan hash w g
  | hashNode65 {lNm rNm : String}
    {dL idxL bL dR idxR bR dOut idxOut bOut : Nat}
    {cL cR cOut : CtorInfo} {eL eR eOut : IxCC.Lam.CtorInfo}
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hL : DigestWordsInLayout P cert dL cL idxL eL bL)
    (hR : DigestWordsInLayout P cert dR cR idxR eR bR)
    (hOut : BoundLink.DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hlr : lNm ≠ rNm)
    (hrFresh : rNm ∉ (List.range 8).map fun i => s!"_bp_{"l"}_{i}")
    (hwf : WorldHasFn w (qualified (funName g)) [lNm, rNm]
      (unpackDigestWordsBody dL (Lower.ctorNameOf idxL cL.key)
        (dataIsPtr P cert (scanFeatures P) dL) "l" (.var lNm) fun el =>
       unpackDigestWordsBody dR (Lower.ctorNameOf idxR cR.key)
        (dataIsPtr P cert (scanFeatures P) dR) "r" (.var rNm) fun er =>
       packDigestWordsBody dOut (Lower.ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dL, .data dR])
    (hRet : funRetRep P cert g = .data dOut)
    (hSim : hash.out = cOut ∧ StreamHashCalls.Node hash g cL cR) : Core P cert plan hash w g

set_option maxHeartbeats 3000000 in
theorem Core.sound {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {hash : StreamHashCalls.Hash P} {w : World F} {g : FunId} {slope slack maxDepth : Nat}
    (B : Core P cert plan hash w g) (fc : Gadgets.FieldCompatible F)
    (kw : KernelPrimSpec.KernelPrimWorld w) (bp : BytesPrimSpec.BytesPrimContracts w)
    (ht : 139 ≤ slack) (hMax : maxDepth ≤ natLimit) :
    BigBoundSoundRelativeBelow P cert plan w g (qualified (funName g)) slope slack maxDepth := by
  have hSlack : 1 ≤ slack := by omega
  cases B with
  | @bitVecToNat fd wNm nNm rW rN rOut r0 r1 hfun hparams hbody lW lN lOut hwn hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    refine kernelPrim_bitvec_to_nat_adapted_bigBoundSoundRelative
      fc kw lW lN lOut hwn hwf hParam hRet ?_
    exact fun w n => ⟨1, hSlack, firRun_bitVecToNat hfun hparams hbody w n⟩
  | @bitVecUlt fd wNm lNm rNm rW rL rR rOut cFalse cTrue asFieldNat r0 r1 r2 hp hfun hparams hbody lW lL lR bOut hm hwl hwr hlr hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    refine kernelPrim_bitvec_ult_adapted_bigBoundSoundRelative
      fc kw lW lL lR bOut hwl hwr hlr hwf hParam hRet ?_
    exact fun w l r_ => ⟨1, hSlack, firRun_bitVecUlt hp hm hfun hparams hbody w l r_⟩
  | @byteCrumbs4 fd argNm rIn dOut idx b cOut entry r0 hAr hfun hparams hbody hslots hlay hIn hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    refine bytesPrim_byte_crumbs4_bigBoundSoundRelative
      fc bp hslots hlay hIn hwf hParam hRet ?_ (fun d _ _ _ _ ev => ⟨d, le_rfl, ev⟩)
    intro n hn
    rcases hbody with hbody | hbody
    · exact ⟨1, hSlack, firRun_byteCrumbs4 hAr hfun hparams hbody n⟩
    · exact ⟨1, hSlack, StreamBytes.crumbs hAr hfun hparams hbody n hn⟩
  | @digestWordsEq fd aNm bNm rBool dIn idx b cIn cFalse cTrue entry asFieldNat r0 r1 hp hfun hparams hbody hslots hlay LBool hLBool hab hbFresh hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    refine bytesPrim_digest_words_eq_bigBoundSoundRelative
      fc bp hslots hlay LBool hab hbFresh hwf hParam hRet ?_ (fun d _ _ _ _ ev => ⟨d, le_rfl, ev⟩)
    intro _ _ _ _ hA hB hlA hlB _ _
    rcases hbody with hbody | ⟨rfl, hbody⟩
    · exact ⟨1, hSlack, firRun_digestWordsEq hp hLBool hfun hparams hbody hA hB hlA hlB⟩
    · refine ⟨1, hSlack, ?_⟩
      rw [hLBool]
      exact StreamBytes.compareWords hp hfun hparams hbody hA hB hlA hlB
  | @intNatAbs fd aNm rInt rOut cMk cFalse cTrue r0 hfun hparams hbody iA hiA lOut hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    refine kernelPrim_int_nat_abs_adapted_bigBoundSoundRelative
      fc kw iA lOut hwf hParam hRet ?_
    exact fun vA a ha => ⟨1, hSlack, firRun_intNatAbs hfun hparams hbody (hiA.1 vA a ha)⟩
  | @intNeg fd aNm rInt cMk cFalse cTrue r0 hp hMkAr hfun hparams hbody iA hiA hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    exact StreamIntCalls.intNeg hSlack hp hMkAr hfun hparams hbody fc kw iA hiA
      hwf hParam hRet
  | @intMul fd aNm bNm rInt cMk cFalse cTrue r0 r1 hp hMkAr hfun hparams hbody iA hiA hab hFreshB hDisjAB hFreshA hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    exact StreamIntCalls.intMul hSlack hp hMkAr hfun hparams hbody fc kw iA hiA
      hab hFreshB hDisjAB hFreshA hwf hParam hRet
  | @intPow fd aNm eNm rInt rLimb cMk cFalse cTrue r0 r1 hp hMkAr hfun hparams hbody iA hiA lIn hae hFreshE hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    exact StreamIntCalls.intPow hSlack hp hMkAr hfun hparams hbody fc kw iA hiA
      lIn hae hFreshE hwf hParam hRet
  | @intAdd fd aNm bNm rInt cMk cFalse cTrue r0 r1 hp hMkAr hfun hparams hbody iA hiA hab hFreshB hDisjAB hFreshA hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    exact StreamIntCalls.intAdd hSlack hp hMkAr hfun hparams hbody fc kw iA hiA
      hab hFreshB hDisjAB hFreshA hwf hParam hRet
  | @intSub fd aNm bNm rInt cMk cFalse cTrue r0 r1 hp hMkAr hfun hparams hbody iA hiA hab hFreshB hDisjAB hFreshA hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    exact StreamIntCalls.intSub (by omega) hp hMkAr hfun hparams hbody fc kw iA hiA
      hab hFreshB hDisjAB hFreshA hwf hParam hRet
  | @intEdiv fd aNm bNm rInt cMk cFalse cTrue r0 r1 hp hMkAr hfun hparams hbody iA hiA hab hFreshB hDisjAB hFreshA hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    exact StreamIntCalls.intEdiv hSlack hp hMkAr hfun hparams hbody fc kw iA hiA
      hab hFreshB hDisjAB hFreshA hwf hParam hRet
  | @intEmod fd aNm bNm rInt cMk cFalse cTrue r0 r1 hp hMkAr hfun hparams hbody iA hiA hab hFreshB hDisjAB hFreshA hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    exact StreamIntCalls.intEmod hSlack hp hMkAr hfun hparams hbody fc kw iA hiA
      hab hFreshB hDisjAB hFreshA hwf hParam hRet
  | @intBmod fd aNm mNm rInt rLimb cMk cFalse cTrue r0 r1 hp hMkAr hfun hparams hbody iA hiA lIn ham hFreshM hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    exact StreamIntCalls.intBmod hSlack hp hMkAr hfun hparams hbody fc kw iA hiA
      lIn ham hFreshM hwf hParam hRet
  | @intBdiv fd aNm mNm rInt rLimb cMk cFalse cTrue r0 r1 hp hMkAr hfun hparams hbody iA hiA lIn ham hFreshM hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    exact StreamIntCalls.intBdiv (by omega) hp hMkAr hfun hparams hbody fc kw iA hiA
      lIn ham hFreshM hwf hParam hRet
  | @strUtf8Encode fd cpNm tlNm rCh rStream cNil cCons cFalse cTrue r0 r1 hp hConsAr hfun hparams hbody cA hcA sA hsA hct hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    exact StreamStrings.encodeSound fc kw cA hcA sA hsA hct hwf hParam hRet
      hp hConsAr hfun hparams hbody
  | @strByteSizeBigNat fd aNm rStream cNil cCons r0 hne hfun hparams hbody sA hsA hwf hParam hRet =>
    refine kernelPrim_str_byte_size_bigNat_adapted_bigBoundSoundRelativeBelow
      hMax fc kw sA hwf hParam hRet ?_
    exact fun d' vA sa hsa hlen =>
          ⟨sa.length + 1,
           by have h1 : sa.length + 1 ≤ d' + 1 := Nat.add_le_add_right hlen 1
              have h2 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
              omega,
           StreamStrings.byteSize hne hfun hparams hbody (hsA.1 vA sa hsa)⟩
  | @strByteSizeField fd aNm bOut hOut rStream cNil cCons r0 hne hfun hparams hbody sA hsA hwf hParam hRet =>
    refine kernelPrim_str_byte_size_field_adapted_bigBoundSoundRelativeBelow
      (le_min (le_trans hMax hOut) hMax) fc kw sA hwf hParam hRet ?_
    exact fun d' vA sa hsa hlen =>
          ⟨sa.length + 1,
           by have h1 : sa.length + 1 ≤ d' + 1 := Nat.add_le_add_right hlen 1
              have h2 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
              omega,
           StreamStrings.byteSize hne hfun hparams hbody (hsA.1 vA sa hsa)⟩
  | @strAppend fd aNm bNm rStream cNil cCons r0 r1 hne hConsAr hfun hparams hbody sA hsA hab hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    exact StreamStrings.appendSound fc kw sA hsA hab hwf hParam hRet hne hConsAr hfun hparams hbody
  | @strEq fd aNm bNm rStream rOut cNil cCons cFalse cTrue r0 r1 hp hne hfun hparams hbody sA hsA bOut hbOut hab hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    refine kernelPrim_str_eq_adapted_bigBoundSoundRelative
      fc kw sA bOut hab hwf hParam hRet ?_
    exact fun d' vA vB sa sb hsa hsb hpref =>
          ⟨KernelPrimSpec.bytesCommonPrefixLen sa sb + 2,
           by have h1 : KernelPrimSpec.bytesCommonPrefixLen sa sb + 1 ≤ d' + 1 := Nat.add_le_add_right hpref 1
              have h2 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
              omega,
           by rw [hbOut]
              simpa using StreamStrings.eq hp hne hfun hparams hbody (hsA.1 vA sa hsa) (hsA.1 vB sb hsb)⟩
  | @strLastChar fd aNm bOut rStream cNil cCons cFalse cTrue r0 hp hne hfun hparams hbody sA hsA hbOut hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    refine kernelPrim_str_last_char_adapted_bigBoundSoundRelative
      fc kw sA hbOut hwf hParam hRet ?_
    exact fun d' vA bs hbs ⟨cs, hflat, hcsLen, _⟩ =>
          ⟨utf8DecodeSteps bs + 2,
           by have hsteps : utf8DecodeSteps bs = cs.length := hflat ▸ utf8DecodeSteps_flatMap cs
              have h1 : utf8DecodeSteps bs + 1 ≤ d' + 1 := by omega
              have h2 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
              omega,
           StreamStrings.lastChar hp hne hfun hparams hbody (hsA.1 vA bs hbs)⟩
  | @strLastCharBigNat fd aNm rStream cNil cCons cFalse cTrue r0 hp hne hfun hparams hbody sA hsA hwf hParam hRet =>
    apply BigBoundSoundRelative.toBelow
    refine kernelPrim_str_last_char_bigNat_adapted_bigBoundSoundRelative
      fc kw sA hwf hParam hRet ?_
    exact fun d' vA bs hbs ⟨cs, hflat, hcsLen, _⟩ =>
          ⟨utf8DecodeSteps bs + 2,
           by have hsteps : utf8DecodeSteps bs = cs.length := hflat ▸ utf8DecodeSteps_flatMap cs
              have h1 : utf8DecodeSteps bs + 1 ≤ d' + 1 := by omega
              have h2 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
              omega,
           StreamStrings.lastChar hp hne hfun hparams hbody (hsA.1 vA bs hbs)⟩
  | @hashLeaf33 dNm dIn idxIn bIn dOut idxOut bOut cIn cOut eIn eOut hslots hIn hOut hwf hParam hRet hSim =>
    apply BigBoundSoundRelative.toBelow
    refine bytesPrim_blake3_hash_leaf33_bigBoundSoundRelative
      fc bp hslots hIn hOut hwf hParam hRet ?_ (fun d _ _ _ _ ev => ⟨d, le_rfl, ev⟩)
    exact fun c' ws hk => by
          let u8s : List UInt8 := (0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList
          refine ⟨139, ht, ?_⟩
          have hrun := hSim.2.run ws hk
          rw [hSim.1] at hrun
          have hEq := blake3LinearByteListWords_eq_hashModel u8s (by show u8s.length < 2 ^ 64; simp [u8s])
          rw [hEq] at hrun
          change IxCC.Fir.run P _ g _ =
            .ok (BoundLink.firDigestWords cOut
              (IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords
                (IxCCAiur.IxVM.Blake3Linear.digestWordsOfCV (Aiur.Library.Blake3.hashModel u8s)))) at hrun
          rw [IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords_digestWordsOfCV] at hrun
          exact hrun
  | @hashNode65 lNm rNm dL idxL bL dR idxR bR dOut idxOut bOut cL cR cOut eL eR eOut hslots hL hR hOut hlr hrFresh hwf hParam hRet hSim =>
    apply BigBoundSoundRelative.toBelow
    refine bytesPrim_blake3_hash_node65_bigBoundSoundRelative
      fc bp hslots hL hR hOut hlr hrFresh hwf hParam hRet ?_ (fun d _ _ _ _ ev => ⟨d, le_rfl, ev⟩)
    exact fun cL' cR' wsL wsR hkL hkR => by
          let u8s : List UInt8 :=
          (1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)
          refine ⟨139, ht, ?_⟩
          have hrun := hSim.2.run wsL wsR hkL hkR
          rw [hSim.1] at hrun
          have hEq := blake3LinearByteListWords_eq_hashModel u8s (by show u8s.length < 2 ^ 64; simp [u8s])
          rw [hEq] at hrun
          change IxCC.Fir.run P _ g _ =
            .ok (BoundLink.firDigestWords cOut
              (IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords
                (IxCCAiur.IxVM.Blake3Linear.digestWordsOfCV (Aiur.Library.Blake3.hashModel u8s)))) at hrun
          rw [IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords_digestWordsOfCV] at hrun
          exact hrun

end IxCC.AiurBackend.StreamBindings
