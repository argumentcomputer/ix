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


def cm : CtorInfo := ⟨.src 5695, 0, 2, 0, [.shared, .shared]⟩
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
    !fast.isPtrData 193 && D.ctors == [(cm.key, [.enum 9349, .nat])] &&
    m.key == cm.key && m.arity == 2 &&
    bigDataFieldRep plan fast 193 0 0 (.enum 9349) == .base (.enum 9349) &&
    !bigDataFieldNeedsPtr fast 193 (.base (.enum 9349)) &&
    bigDataFieldRep plan fast 193 0 1 .nat == .bigNat &&
    cert.enum? 9349 == some [cf.key, ct.key] &&
    f.key == cf.key && t.key == ct.key && f.arity == 0 && t.arity == 0
  | _, _, _, _ => false

def arg (a : String) : Expr :=
  .tuple [.matchValue (.var ("_kp_is_" ++ a))
            [(.construct (.named "E9349" []) "C6" [], .literal 0),
             (.construct (.named "E9349" []) "C7" [], .literal 1)],
          .var ("_kp_im_" ++ a)]

def unwrap (a : String) (body : Expr) : Expr :=
  .letValue (.construct (.named "D193" []) "C533"
      [.bind ("_kp_is_" ++ a), .bind ("_kp_im_" ++ a)]) (.var a) body

def wrap (body : Expr) : Expr :=
  .letValue (.tuple [.bind "_kp_rs", .bind "_kp_rm"]) body
    (.construct "D193" (some []) "C533"
      [.matchValue (.var "_kp_rs")
        [(.literal 0, .construct "E9349" (some []) "C6" []),
         (.wildcard, .construct "E9349" (some []) "C7" [])], .var "_kp_rm"])

def signed : BigRep := .base (.data 193)

/-- The call to addition inside bounded division and the negation and addition
inside subtraction refer to the same checked FIR functions below. -/
def check (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) : Bool :=
  let call := checkCall P cert plan fns
  checkLayout P cert plan &&
  call 849 [(0, .tobj)] (negCode cm cf ct)
    [signed] signed ["l100909"]
    (unwrap "l100909" (wrap (.call "KernelPrim::int_neg" (some []) [arg "l100909"]))) &&
  call 850 [(0, .tobj)] (firCodeIntNatAbs cm.key)
    [signed] .bigNat ["l100926"]
    (unwrap "l100926" (.call "KernelPrim::int_nat_abs" (some []) [arg "l100926"])) &&
  call 853 [(0, .tobj), (1, .tobj)] (addCode cm cf ct)
    [signed, signed] signed ["l100936", "l100937"]
    (unwrap "l100936" (unwrap "l100937" (wrap (.call "KernelPrim::int_add" (some []) [arg "l100936", arg "l100937"])))) &&
  call 854 [(0, .tobj), (1, .tobj)] (.bind 2 (.call 849 [.var 1]) (.tcall 853 [.var 0, .var 2]))
    [signed, signed] signed ["l101024", "l101025"]
    (unwrap "l101024" (unwrap "l101025" (wrap (.call "KernelPrim::int_sub" (some []) [arg "l101024", arg "l101025"])))) &&
  call 855 [(0, .tobj), (1, .tobj)] (mulCode cm cf ct)
    [signed, signed] signed ["l101027", "l101028"]
    (unwrap "l101027" (unwrap "l101028" (wrap (.call "KernelPrim::int_mul" (some []) [arg "l101027", arg "l101028"])))) &&
  call 856 [(0, .tobj), (1, .tobj)] (edivCode cm cf ct)
    [signed, signed] signed ["l101064", "l101065"]
    (unwrap "l101064" (unwrap "l101065" (wrap (.call "KernelPrim::int_ediv" (some []) [arg "l101064", arg "l101065"])))) &&
  call 857 [(0, .tobj), (1, .tobj)] (emodCode cm cf ct)
    [signed, signed] signed ["l101135", "l101136"]
    (unwrap "l101135" (unwrap "l101136" (wrap (.call "KernelPrim::int_emod" (some []) [arg "l101135", arg "l101136"])))) &&
  call 858 [(0, .tobj), (1, .tobj)] (powCode cm cf ct)
    [signed, .bigNat] signed ["l101175", "l101176"]
    (unwrap "l101175" (wrap (.call "KernelPrim::int_pow" (some []) [arg "l101175", .var "l101176"]))) &&
  call 859 [(0, .tobj), (1, .tobj)] (bmodCode cm cf ct)
    [signed, .bigNat] signed ["l101198", "l101199"]
    (unwrap "l101198" (wrap (.call "KernelPrim::int_bmod" (some []) [arg "l101198", .var "l101199"]))) &&
  call 860 [(0, .tobj), (1, .tobj)] (bdivCode cm cf ct 853)
    [signed, .bigNat] signed ["l101243", "l101244"]
    (unwrap "l101243" (wrap (.call "KernelPrim::int_bdiv" (some []) [arg "l101243", .var "l101244"])))

end IxCC.AiurBackend.StreamBindings.IntCheck
