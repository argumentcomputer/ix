import IxCCAiur.CertifiedBuild
import IxCCAiur.Compression.Refine.EndToEnd.StreamCodecCheck

/-! Check the four remaining string implementations using the same D254 layout
and stream conversions as the checked scalar encoder. -/
set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.StringCheck

open IxCC.Fir (Program FunId Code)
open IxCC.Fir.Shape (ShapeCert)
open Lower (Fn Expr funName natLimit)
open BigNatLower (BigNatPlan BigRep)
open BigNatWholeProof (bigFast paramBigReps retBigRep)
open WitnessIO (DataByteListDesc dataByteListToStreamName streamToDataByteListName)
open ScalarEncoder (pinned checkFn)
open CodecCheck (ctorName)
open CertifiedBindings23Concrete (firCodeStrAppend)

def checkEntry (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (g : FunId) (ps : List BigRep) (ret : BigRep) (body : Code) : Bool :=
  match P.fun? g with
  | none => false
  | some fd =>
    fd.params.map Prod.fst == List.range ps.length &&
    paramBigReps cert plan (bigFast P cert) g fd == ps &&
    retBigRep cert plan (bigFast P cert) g == ret &&
    Driver.firCodeEq fd.body body

def checkHelper (P : Program) (g : FunId) (body : Code) : Bool :=
  match P.fun? g with
  | none => false
  | some fd => fd.params.map Prod.fst == [0, 1] && Driver.firCodeEq fd.body body

def stream : BigRep := .base (.data 254)

def checkFir (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Bool :=
  checkEntry P cert plan 852 [stream] (.base (.nat natLimit))
    (StreamStrings.sizeCode 852 pinned.cn pinned.cc) &&
  checkEntry P cert plan 853 [stream] (.base (.nat 68174848))
    (.tcall 912 [.lit (.nat 65), .var 0]) &&
  checkHelper P 912 (StreamStrings.lastCode 912 pinned.cn pinned.cc pinned.cf pinned.ct) &&
  checkEntry P cert plan 862 [stream, stream] (.base (.enum 9350))
    (.tcall 418 [.var 0, .var 1]) &&
  checkHelper P 418 (StreamStrings.eqCode 418 pinned.cn pinned.cc pinned.cf pinned.ct) &&
  checkEntry P cert plan 913 [stream, stream] stream
    (firCodeStrAppend 913 pinned.cn pinned.cc)

def unwrap (d : DataByteListDesc) (nm : String) : Expr :=
  .call (dataByteListToStreamName d) (some []) [.var nm]

def eqExpr (P : Program) (d : DataByteListDesc) : Expr :=
  .matchValue (.call "KernelPrim::bytestream_eq" (some [])
    [unwrap d "l100534", unwrap d "l100535"])
    [(.literal 0, .construct (TypedRep.enumName 9350) (some []) (ctorName P pinned.cf) []),
     (.wildcard, .construct (TypedRep.enumName 9350) (some []) (ctorName P pinned.ct) [])]

def checkWrappers (P : Program) (fns : List Fn) : Bool :=
  let d := pinned.desc P
  !Lower.hasDoubleColon (TypedRep.enumName 9350).toList &&
  checkFn fns (funName 852) ["l100162"]
    (.call "KernelPrim::bytestream_len" (some []) [unwrap d "l100162"]) &&
  checkFn fns (funName 853) ["l100168"]
    (.call "KernelPrim::utf8_last_codepoint" (some []) [unwrap d "l100168"]) &&
  checkFn fns (funName 862) ["l100534", "l100535"] (eqExpr P d) &&
  checkFn fns (funName 913) ["l103899", "l103900"]
    (.call (streamToDataByteListName d) (some [])
      [.call "KernelPrim::bytestream_concat" (some [])
        [unwrap d "l103899", unwrap d "l103900"]])

def check (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) : Bool :=
  ScalarEncoder.check P cert plan fns 911 pinned &&
  CodecCheck.checkBool P cert && checkFir P cert plan && checkWrappers P fns

def checkSource {F : Type} [Field F] [DecidableEq F] (s : Aiur.Generic.Source F) (skip : List String) (P : Program)
    (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) : Bool :=
  check P cert plan fns &&
  InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s &&
  skip.all (fun nm => !CertifiedBuild.isIxVMIOQName nm) &&
  Blake3Spec.checkBlake3World s && WitnessIO.checkIxvmIOFunctions s

end IxCC.AiurBackend.StreamBindings.StringCheck
