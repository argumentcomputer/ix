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
  .call "KernelPrim::bitvec_to_nat" (some []) [.var "l96873", .var "l96874"]

def expr775 (P : Program) : Expr :=
  .matchValue (.call "KernelPrim::bitvec_ult" (some []) [.var "l96877", .var "l96878", .var "l96879"])
    [(.literal 0, .construct (TypedRep.enumName 9477) (some []) (ctorName P cf) []),
     (.wildcard, .construct (TypedRep.enumName 9477) (some []) (ctorName P ct) [])]

def check774 (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) : Bool :=
  match P.fun? 791 with
  | none => false
  | some fd =>
    fd.params.map Prod.fst == [0,1] &&
    Driver.firCodeEq fd.body firCodeBitVecToNat &&
    paramBigReps cert plan (bigFast P cert) 791 fd == [.bigNat, .bigNat] &&
    retBigRep cert plan (bigFast P cert) 791 == .bigNat &&
    ScalarEncoder.checkFn fns (funName 791) ["l96873", "l96874"] expr774

def check775 (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) : Bool :=
  match P.fun? 792 with
  | none => false
  | some fd =>
    checkBool P cert && fd.params.map Prod.fst == [0,1,2] &&
    Driver.firCodeEq fd.body (firCodeBitVecUlt cf ct false) &&
    paramBigReps cert plan (bigFast P cert) 792 fd == [.bigNat, .bigNat, .bigNat] &&
    retBigRep cert plan (bigFast P cert) 792 == .base (.enum 9477) &&
    ScalarEncoder.checkFn fns (funName 792) ["l96877", "l96878", "l96879"] (expr775 P)

end IxCC.AiurBackend.StreamBindings.BitVecCheck
