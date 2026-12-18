import IxCCAiur.CertifiedBuild
import IxCCAiur.Compression.Refine.EndToEnd.StreamCodecCheck

/-! Check the four remaining string implementations using the same D279 layout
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

def stream : BigRep := .base (.data 279)

def checkFir (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Bool :=
  checkEntry P cert plan 873 [stream] (.base (.nat natLimit))
    (StreamStrings.sizeCode 873 pinned.cn pinned.cc) &&
  checkEntry P cert plan 874 [stream] (.base (.nat 68174848))
    (.tcall 938 [.lit (.nat 65), .var 0]) &&
  checkHelper P 938 (StreamStrings.lastCode 938 pinned.cn pinned.cc pinned.cf pinned.ct) &&
  checkEntry P cert plan 883 [stream, stream] (.base (.enum 9477))
    (.tcall 423 [.var 0, .var 1]) &&
  checkHelper P 423 (StreamStrings.eqCode 423 pinned.cn pinned.cc pinned.cf pinned.ct) &&
  checkEntry P cert plan 939 [stream, stream] stream
    (firCodeStrAppend 939 pinned.cn pinned.cc)

def unwrap (d : DataByteListDesc) (nm : String) : Expr :=
  .call (dataByteListToStreamName d) (some []) [.var nm]

def eqExpr (P : Program) (d : DataByteListDesc) : Expr :=
  .matchValue (.call "KernelPrim::bytestream_eq" (some [])
    [unwrap d "l105581", unwrap d "l105582"])
    [(.literal 0, .construct (TypedRep.enumName 9477) (some []) (ctorName P pinned.cf) []),
     (.wildcard, .construct (TypedRep.enumName 9477) (some []) (ctorName P pinned.ct) [])]

def checkWrappers (P : Program) (fns : List Fn) : Bool :=
  let d := pinned.desc P
  !Lower.hasDoubleColon (TypedRep.enumName 9477).toList &&
  checkFn fns (funName 873) ["l105209"]
    (.call "KernelPrim::bytestream_len" (some []) [unwrap d "l105209"]) &&
  checkFn fns (funName 874) ["l105215"]
    (.call "KernelPrim::utf8_last_codepoint" (some []) [unwrap d "l105215"]) &&
  checkFn fns (funName 883) ["l105581", "l105582"] (eqExpr P d) &&
  checkFn fns (funName 939) ["l109042", "l109043"]
    (.call (streamToDataByteListName d) (some [])
      [.call "KernelPrim::bytestream_concat" (some [])
        [unwrap d "l109042", unwrap d "l109043"]])

def check (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) : Bool :=
  ScalarEncoder.check P cert plan fns 937 pinned &&
  CodecCheck.checkBool P cert && checkFir P cert plan && checkWrappers P fns

def checkSource {F : Type} [Field F] [DecidableEq F] (s : Aiur.Generic.Source F) (skip : List String) (P : Program)
    (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) : Bool :=
  check P cert plan fns &&
  InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s &&
  skip.all (fun nm => !CertifiedBuild.isIxVMIOQName nm) &&
  Blake3Spec.checkBlake3World s && WitnessIO.checkIxvmIOFunctions s

end IxCC.AiurBackend.StreamBindings.StringCheck
