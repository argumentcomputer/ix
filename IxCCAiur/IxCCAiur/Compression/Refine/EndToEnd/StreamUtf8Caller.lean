import IxCCAiur.BoundAdapters
import IxCCAiur.Compression.Refine.EndToEnd.StreamUtf8

/-! # UTF-8 encoding at a validated scalar call site

The field argument below is the result of the conversion in
`Ix.Kernel.Utf8Buf.prependChar`. Its caller tests the scalar before conversion.
The wrapper passes the resulting field directly to the chip.
-/
set_option autoImplicit false

namespace IxCC.AiurBackend.StreamStrings

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo Val)
open IxCC.Fir.Shape (ShapeCert)
open CertifiedBindings23Concrete CodecBytesBoundSound
open BigNatLower (BigNatPlan BigRep)
open BigNatWholeProof (BTVR bigFast retBigRep)
open Lower (isPlainExpr isPlainList qualified funName)
open Backward (EvalFnN evalFnN_plain_inv)
open StreamElimStageB (firPrependBytes)
open Gadgets (WorldHasFn FieldCompatible)
open KernelPrimSpec (KernelPrimIxCKContractsRaw)
open private IxCC.AiurBackend.StreamStrings.prependVal
  from IxCCAiur.Compression.Refine.EndToEnd.StreamStrings
open private IxCC.AiurBackend.StreamStrings.encodeAppend
  from IxCCAiur.Compression.Refine.EndToEnd.StreamUtf8

variable {F : Type} [Field F] [DecidableEq F]
variable {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {world : World F}
  {g : FunId} {cpNm tlNm : String} {rStream : BigRep}
  {fd : Fun} {r0 r1 : IxCC.Fir.Rep} {cNil cCons cFalse cTrue : CtorInfo}

/-- One call with the checked scalar and an arbitrary represented tail.
The returned value retains the precise FIR tail supplied by the caller. -/
theorem encodeCaller
    (fc : FieldCompatible F) (hkw : KernelPrimSpec.KernelPrimWorld world)
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    (hmatch : Matches sA cNil cCons) (hct : cpNm ≠ tlNm)
    (hwf : WorldHasFn world (qualified (funName g)) [cpNm, tlNm]
      (sA.wrapExpr (.call "KernelPrim::utf8_encode_prepend" (some []) [.var cpNm, sA.unwrapExpr tlNm])))
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hp : FirBoolPins P cFalse cTrue) (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = encodeCode cCons cFalse cTrue)
    {cp d : Nat} {vTl : Val} {wTl r : SourceValue F} {h h' : Heap F}
    (hcp : Ix.Kernel.isValidCharScalarFO cp = true)
    (ht : BTVR P cert plan (bigFast P cert) h rStream vTl wTl)
    (ev : EvalFnN world d (qualified (funName g))
      [.field ((UInt32.ofNat cp).toNat : F), wTl] h r h') :
    let n := (UInt32.ofNat cp).toNat
    let out := firPrependBytes cCons (Ix.Kernel.primUtf8EncodePrepend n []) vTl
    IxCC.Fir.run P 1 g [.lit (.nat n), vTl] = .ok out ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) g) out r := by
  dsimp only
  refine ⟨encode hp hConsAr hfun hparams hbody _ _, ?_⟩
  rw [Ix.Kernel.uint32_ofNat_toNat_of_valid hcp] at ev ⊢
  have hplain : isPlainExpr (sA.wrapExpr (.call "KernelPrim::utf8_encode_prepend"
      (some []) [.var cpNm, sA.unwrapExpr tlNm])) = true :=
    sA.isPlain_wrap _ (by simp [isPlainExpr, isPlainList, sA.isPlain_unwrap])
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv hwf hplain ev
  obtain ⟨sPtr, h1, evCall, hWrapOut⟩ := sA.eval_wrapN d [(cpNm, _), (tlNm, _)] _ evBody
  obtain ⟨_, vCp, ptl, hCp, hTl, _, evCp, evTl, calOp⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq (v := .field (cp : F)) (by simp) evCp
  obtain ⟨_, bs, hfb, hsTl⟩ := sA.eval_unwrap tlNm _ (by simp [beq_false_of_ne hct]) ht evTl.toEvalExpr
  let ch := Char.ofNatAux cp (Ix.Kernel.isValidCharScalarFO_valid hcp)
  have kc := KernelPrimIxCKContractsRaw.ofWorld fc hkw
  obtain ⟨_, hsOut⟩ := kc.primUtf8EncodePrepend ch bs ptl hTl sPtr h1 hsTl calOp.toEvalFn
  obtain ⟨_, hbtvrOut⟩ := hWrapOut _ hsOut
  rw [hRet]
  have hval := IxCC.AiurBackend.StreamStrings.prependVal (cCons := cCons)
    (Ix.Kernel.primUtf8EncodePrepend cp []) (hmatch.1 _ _ hfb)
  rw [IxCC.AiurBackend.StreamStrings.encodeAppend] at hval
  exact representative (hmatch.2 _) hval hbtvrOut

/-- info: 'IxCC.AiurBackend.StreamStrings.encodeCaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encodeCaller

/-- The plain field wrapper cannot implement the universal character adapter
when the representation permits the first surrogate. In particular, the
caller-specific result above needs a range check before the conversion. -/
theorem not_raw_char {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {F : Type} [Field F] [DecidableEq F] {world : World F}
    {b : Nat} (hb : 55296 < b)
    (a : CharBigInAdapter P cert plan world (.base (.nat b)))
    (matchA : ∀ v ch, a.firChar v ch → v = .lit (.nat ch.toNat))
    (nm : String) (raw : a.unwrapExpr nm = .var nm) : False := by
  let x : SourceValue F := .field ((55296 : Nat) : F)
  let h : Heap F := []
  have ev : EvalExpr world [] [(nm,x)] (a.unwrapExpr nm) h x h := by
    rw [raw]
    exact .var (by simp [x])
  obtain ⟨_, ch, he, _⟩ := a.eval_unwrap nm [(nm,x)] (by simp [x])
    (.nat (n := 55296) (by unfold Lower.natLimit; omega)) ev
  have heq : ch.toNat = 55296 :=
    (IxCC.Lam.Lit.nat.inj (IxCC.Fir.Val.lit.inj (matchA _ _ he))).symm
  have hu := (BoundAdapters.isUnicodeScalar_iff_exists_char _).mpr ⟨_, heq⟩
  exact hu.2 (by decide)

/-- info: 'IxCC.AiurBackend.StreamStrings.not_raw_char' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_raw_char

end IxCC.AiurBackend.StreamStrings
