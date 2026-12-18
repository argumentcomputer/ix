import IxCCAiur.Compression.Refine.EndToEnd.StreamScalarCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamIntMore
import IxCCAiur.Compression.Refine.EndToEnd.StreamIntDivision

/-! Check the signed integer representation, call wrappers, FIR bodies and their
internal calls in the unfused overlay used for the pinned stream program. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.IntCheck

open Aiur.Generic.SourceSemantics (World)
open IxCC.Fir (Program FunId CtorInfo Code)
open IxCC.Fir.Shape (ShapeCert)
open Lower (Fn Expr funName qualified ctorNameOf qualifyExprF qualifyExpr qualifyName)
open BigNatLower (BigNatPlan BigRep)
open BigNatWholeProof (bigFast paramBigReps retBigRep bigDataFieldRep bigDataFieldNeedsPtr)
open CodecBytesBoundSound
open CertifiedBindings23Concrete
open StreamIntCalls
open InlineFuseDriverBridge (unfusedWorldExcept)
open ScalarEncoder (checkPins checkFn)


def cm : CtorInfo := ⟨.src 5708, 0, 2, 0, [.shared, .shared]⟩
def cf := ScalarEncoder.pinned.cf
def ct := ScalarEncoder.pinned.ct

def checkCall (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn)
    (g : FunId) (params : List (Nat × IxCC.Fir.Rep)) (code : Code)
    (args : List BigRep) (ret : BigRep) (names : List String) (body : Expr) : Bool :=
  match P.fun? g with
  | some fd =>
    fd.params == params && Driver.firCodeEq fd.body code &&
    paramBigReps cert plan (bigFast P cert) g fd == args &&
    retBigRep cert plan (bigFast P cert) g == ret &&
    checkFn fns (funName g) names body
  | none => false

def checkLayout (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Bool :=
  let fast := bigFast P cert
  match cert.data? 193, P.ctors[533]?, P.ctors[6]?, P.ctors[7]? with
  | some D, some m, some f, some t =>
    checkPins P cf ct && Lower.allDistinct (P.ctors.map (·.key)) &&
    !fast.isPtrData 193 && D.ctors == [(cm.key, [.enum 9369, .nat])] &&
    m.key == cm.key && m.arity == 2 &&
    bigDataFieldRep plan fast 193 0 0 (.enum 9369) == .base (.enum 9369) &&
    !bigDataFieldNeedsPtr fast 193 (.base (.enum 9369)) &&
    bigDataFieldRep plan fast 193 0 1 .nat == .bigNat &&
    cert.enum? 9369 == some [cf.key, ct.key] &&
    f.key == cf.key && t.key == ct.key && f.arity == 0 && t.arity == 0
  | _, _, _, _ => false

def arg (a : String) : Expr :=
  .tuple [.matchValue (.var ("_kp_is_" ++ a))
            [(.construct (.named "E9369" []) "C6" [], .literal 0),
             (.construct (.named "E9369" []) "C7" [], .literal 1)],
          .var ("_kp_im_" ++ a)]

def unwrap (a : String) (body : Expr) : Expr :=
  .letValue (.construct (.named "D193" []) "C533"
      [.bind ("_kp_is_" ++ a), .bind ("_kp_im_" ++ a)]) (.var a) body

def wrap (body : Expr) : Expr :=
  .letValue (.tuple [.bind "_kp_rs", .bind "_kp_rm"]) body
    (.construct "D193" (some []) "C533"
      [.matchValue (.var "_kp_rs")
        [(.literal 0, .construct "E9369" (some []) "C6" []),
         (.wildcard, .construct "E9369" (some []) "C7" [])], .var "_kp_rm"])

def signed : BigRep := .base (.data 193)

/-- The call to addition inside bounded division and the negation and addition
inside subtraction refer to the same checked FIR functions below. -/
def check (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) : Bool :=
  let call := checkCall P cert plan fns
  checkLayout P cert plan &&
  call 852 [(0, .tobj)] (negCode cm cf ct)
    [signed] signed ["l102700"]
    (unwrap "l102700" (wrap (.call "KernelPrim::int_neg" (some []) [arg "l102700"]))) &&
  call 853 [(0, .tobj)] (firCodeIntNatAbs cm.key)
    [signed] .bigNat ["l102717"]
    (unwrap "l102717" (.call "KernelPrim::int_nat_abs" (some []) [arg "l102717"])) &&
  call 856 [(0, .tobj), (1, .tobj)] (addCode cm cf ct)
    [signed, signed] signed ["l102727", "l102728"]
    (unwrap "l102727" (unwrap "l102728" (wrap (.call "KernelPrim::int_add" (some []) [arg "l102727", arg "l102728"])))) &&
  call 857 [(0, .tobj), (1, .tobj)] (.bind 2 (.call 852 [.var 1]) (.tcall 856 [.var 0, .var 2]))
    [signed, signed] signed ["l102815", "l102816"]
    (unwrap "l102815" (unwrap "l102816" (wrap (.call "KernelPrim::int_sub" (some []) [arg "l102815", arg "l102816"])))) &&
  call 858 [(0, .tobj), (1, .tobj)] (mulCode cm cf ct)
    [signed, signed] signed ["l102818", "l102819"]
    (unwrap "l102818" (unwrap "l102819" (wrap (.call "KernelPrim::int_mul" (some []) [arg "l102818", arg "l102819"])))) &&
  call 859 [(0, .tobj), (1, .tobj)] (edivCode cm cf ct)
    [signed, signed] signed ["l102855", "l102856"]
    (unwrap "l102855" (unwrap "l102856" (wrap (.call "KernelPrim::int_ediv" (some []) [arg "l102855", arg "l102856"])))) &&
  call 860 [(0, .tobj), (1, .tobj)] (emodCode cm cf ct)
    [signed, signed] signed ["l102926", "l102927"]
    (unwrap "l102926" (unwrap "l102927" (wrap (.call "KernelPrim::int_emod" (some []) [arg "l102926", arg "l102927"])))) &&
  call 861 [(0, .tobj), (1, .tobj)] (powCode cm cf ct)
    [signed, .bigNat] signed ["l102966", "l102967"]
    (unwrap "l102966" (wrap (.call "KernelPrim::int_pow" (some []) [arg "l102966", .var "l102967"]))) &&
  call 862 [(0, .tobj), (1, .tobj)] (bmodCode cm cf ct)
    [signed, .bigNat] signed ["l102989", "l102990"]
    (unwrap "l102989" (wrap (.call "KernelPrim::int_bmod" (some []) [arg "l102989", .var "l102990"]))) &&
  call 863 [(0, .tobj), (1, .tobj)] (bdivCode cm cf ct 856)
    [signed, .bigNat] signed ["l103034", "l103035"]
    (unwrap "l103034" (wrap (.call "KernelPrim::int_bdiv" (some []) [arg "l103034", .var "l103035"])))

end IxCC.AiurBackend.StreamBindings.IntCheck
