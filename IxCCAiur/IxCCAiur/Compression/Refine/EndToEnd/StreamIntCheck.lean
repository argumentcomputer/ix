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


def cm : CtorInfo := ⟨.src 6050, 0, 2, 0, [.shared, .shared]⟩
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
  match cert.data? 190, P.ctors[515]?, P.ctors[6]?, P.ctors[7]? with
  | some D, some m, some f, some t =>
    checkPins P cf ct && Lower.allDistinct (P.ctors.map (·.key)) &&
    !fast.isPtrData 190 && D.ctors == [(cm.key, [.enum 9837, .nat])] &&
    m.key == cm.key && m.arity == 2 &&
    bigDataFieldRep plan fast 190 0 0 (.enum 9837) == .base (.enum 9837) &&
    !bigDataFieldNeedsPtr fast 190 (.base (.enum 9837)) &&
    bigDataFieldRep plan fast 190 0 1 .nat == .bigNat &&
    cert.enum? 9837 == some [cf.key, ct.key] &&
    f.key == cf.key && t.key == ct.key && f.arity == 0 && t.arity == 0
  | _, _, _, _ => false

def arg (a : String) : Expr :=
  .tuple [.matchValue (.var ("_kp_is_" ++ a))
            [(.construct (.named "E9837" []) "C6" [], .literal 0),
             (.construct (.named "E9837" []) "C7" [], .literal 1)],
          .var ("_kp_im_" ++ a)]

def unwrap (a : String) (body : Expr) : Expr :=
  .letValue (.construct (.named "D190" []) "C515"
      [.bind ("_kp_is_" ++ a), .bind ("_kp_im_" ++ a)]) (.var a) body

def wrap (body : Expr) : Expr :=
  .letValue (.tuple [.bind "_kp_rs", .bind "_kp_rm"]) body
    (.construct "D190" (some []) "C515"
      [.matchValue (.var "_kp_rs")
        [(.literal 0, .construct "E9837" (some []) "C6" []),
         (.wildcard, .construct "E9837" (some []) "C7" [])], .var "_kp_rm"])

def signed : BigRep := .base (.data 190)

/-- The call to addition inside bounded division and the negation and addition
inside subtraction refer to the same checked FIR functions below. -/
def check (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) : Bool :=
  let call := checkCall P cert plan fns
  checkLayout P cert plan &&
  call 800 [(0, .tobj)] (negCode cm cf ct)
    [signed] signed ["l94002"]
    (unwrap "l94002" (wrap (.call "KernelPrim::int_neg" (some []) [arg "l94002"]))) &&
  call 801 [(0, .tobj)] (firCodeIntNatAbs cm.key)
    [signed] .bigNat ["l94019"]
    (unwrap "l94019" (.call "KernelPrim::int_nat_abs" (some []) [arg "l94019"])) &&
  call 804 [(0, .tobj), (1, .tobj)] (addCode cm cf ct)
    [signed, signed] signed ["l94029", "l94030"]
    (unwrap "l94029" (unwrap "l94030" (wrap (.call "KernelPrim::int_add" (some []) [arg "l94029", arg "l94030"])))) &&
  call 805 [(0, .tobj), (1, .tobj)] (.bind 2 (.call 800 [.var 1]) (.tcall 804 [.var 0, .var 2]))
    [signed, signed] signed ["l94117", "l94118"]
    (unwrap "l94117" (unwrap "l94118" (wrap (.call "KernelPrim::int_sub" (some []) [arg "l94117", arg "l94118"])))) &&
  call 806 [(0, .tobj), (1, .tobj)] (mulCode cm cf ct)
    [signed, signed] signed ["l94120", "l94121"]
    (unwrap "l94120" (unwrap "l94121" (wrap (.call "KernelPrim::int_mul" (some []) [arg "l94120", arg "l94121"])))) &&
  call 807 [(0, .tobj), (1, .tobj)] (edivCode cm cf ct)
    [signed, signed] signed ["l94157", "l94158"]
    (unwrap "l94157" (unwrap "l94158" (wrap (.call "KernelPrim::int_ediv" (some []) [arg "l94157", arg "l94158"])))) &&
  call 808 [(0, .tobj), (1, .tobj)] (emodCode cm cf ct)
    [signed, signed] signed ["l94228", "l94229"]
    (unwrap "l94228" (unwrap "l94229" (wrap (.call "KernelPrim::int_emod" (some []) [arg "l94228", arg "l94229"])))) &&
  call 809 [(0, .tobj), (1, .tobj)] (powCode cm cf ct)
    [signed, .bigNat] signed ["l94268", "l94269"]
    (unwrap "l94268" (wrap (.call "KernelPrim::int_pow" (some []) [arg "l94268", .var "l94269"]))) &&
  call 810 [(0, .tobj), (1, .tobj)] (bmodCode cm cf ct)
    [signed, .bigNat] signed ["l94291", "l94292"]
    (unwrap "l94291" (wrap (.call "KernelPrim::int_bmod" (some []) [arg "l94291", .var "l94292"]))) &&
  call 811 [(0, .tobj), (1, .tobj)] (bdivCode cm cf ct 804)
    [signed, .bigNat] signed ["l94336", "l94337"]
    (unwrap "l94336" (wrap (.call "KernelPrim::int_bdiv" (some []) [arg "l94336", .var "l94337"])))

end IxCC.AiurBackend.StreamBindings.IntCheck
