import IxCCAiur.Compression.Refine.EndToEnd.StreamCodecCheck

/-! Executable checks of the two linked bit-vector wrappers and their FIR bodies. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.BitVecCheck

open IxCC.Fir (Program)
open IxCC.Fir.Shape (ShapeCert)
open Lower (Expr Fn funName)
open BigNatLower (BigNatPlan)
open BigNatWholeProof (bigFast paramBigReps retBigRep)
open CodecCheck (cf ct ctorName checkBool)
open CertifiedBindings23Concrete (firCodeBitVecToNat firCodeBitVecUlt)

def expr774 : Expr :=
  .call "KernelPrim::bitvec_to_nat" (some []) [.var "l94580", .var "l94581"]

def expr775 (P : Program) : Expr :=
  .matchValue (.call "KernelPrim::bitvec_ult" (some []) [.var "l94584", .var "l94585", .var "l94586"])
    [(.literal 0, .construct (TypedRep.enumName 9349) (some []) (ctorName P cf) []),
     (.wildcard, .construct (TypedRep.enumName 9349) (some []) (ctorName P ct) [])]

def check774 (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) : Bool :=
  match P.fun? 774 with
  | none => false
  | some fd =>
    fd.params.map Prod.fst == [0,1] &&
    Driver.firCodeEq fd.body firCodeBitVecToNat &&
    paramBigReps cert plan (bigFast P cert) 774 fd == [.bigNat, .bigNat] &&
    retBigRep cert plan (bigFast P cert) 774 == .bigNat &&
    ScalarEncoder.checkFn fns (funName 774) ["l94580", "l94581"] expr774

def check775 (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) : Bool :=
  match P.fun? 775 with
  | none => false
  | some fd =>
    checkBool P cert && fd.params.map Prod.fst == [0,1,2] &&
    Driver.firCodeEq fd.body (firCodeBitVecUlt cf ct false) &&
    paramBigReps cert plan (bigFast P cert) 775 fd == [.bigNat, .bigNat, .bigNat] &&
    retBigRep cert plan (bigFast P cert) 775 == .base (.enum 9349) &&
    ScalarEncoder.checkFn fns (funName 775) ["l94584", "l94585", "l94586"] (expr775 P)

end IxCC.AiurBackend.StreamBindings.BitVecCheck
