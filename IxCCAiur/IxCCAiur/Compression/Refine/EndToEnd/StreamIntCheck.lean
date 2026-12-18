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


def cm : CtorInfo := ⟨.src 5775, 0, 2, 0, [.shared, .shared]⟩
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
    !fast.isPtrData 193 && D.ctors == [(cm.key, [.enum 9477, .nat])] &&
    m.key == cm.key && m.arity == 2 &&
    bigDataFieldRep plan fast 193 0 0 (.enum 9477) == .base (.enum 9477) &&
    !bigDataFieldNeedsPtr fast 193 (.base (.enum 9477)) &&
    bigDataFieldRep plan fast 193 0 1 .nat == .bigNat &&
    cert.enum? 9477 == some [cf.key, ct.key] &&
    f.key == cf.key && t.key == ct.key && f.arity == 0 && t.arity == 0
  | _, _, _, _ => false

def arg (a : String) : Expr :=
  .tuple [.matchValue (.var ("_kp_is_" ++ a))
            [(.construct (.named "E9477" []) "C6" [], .literal 0),
             (.construct (.named "E9477" []) "C7" [], .literal 1)],
          .var ("_kp_im_" ++ a)]

def unwrap (a : String) (body : Expr) : Expr :=
  .letValue (.construct (.named "D193" []) "C533"
      [.bind ("_kp_is_" ++ a), .bind ("_kp_im_" ++ a)]) (.var a) body

def wrap (body : Expr) : Expr :=
  .letValue (.tuple [.bind "_kp_rs", .bind "_kp_rm"]) body
    (.construct "D193" (some []) "C533"
      [.matchValue (.var "_kp_rs")
        [(.literal 0, .construct "E9477" (some []) "C6" []),
         (.wildcard, .construct "E9477" (some []) "C7" [])], .var "_kp_rm"])

def signed : BigRep := .base (.data 193)

/-- The call to addition inside bounded division and the negation and addition
inside subtraction refer to the same checked FIR functions below. -/
def check (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) : Bool :=
  let call := checkCall P cert plan fns
  checkLayout P cert plan &&
  call 871 [(0, .tobj)] (negCode cm cf ct)
    [signed] signed ["l105189"]
    (unwrap "l105189" (wrap (.call "KernelPrim::int_neg" (some []) [arg "l105189"]))) &&
  call 872 [(0, .tobj)] (firCodeIntNatAbs cm.key)
    [signed] .bigNat ["l105206"]
    (unwrap "l105206" (.call "KernelPrim::int_nat_abs" (some []) [arg "l105206"])) &&
  call 875 [(0, .tobj), (1, .tobj)] (addCode cm cf ct)
    [signed, signed] signed ["l105216", "l105217"]
    (unwrap "l105216" (unwrap "l105217" (wrap (.call "KernelPrim::int_add" (some []) [arg "l105216", arg "l105217"])))) &&
  call 876 [(0, .tobj), (1, .tobj)] (.bind 2 (.call 871 [.var 1]) (.tcall 875 [.var 0, .var 2]))
    [signed, signed] signed ["l105304", "l105305"]
    (unwrap "l105304" (unwrap "l105305" (wrap (.call "KernelPrim::int_sub" (some []) [arg "l105304", arg "l105305"])))) &&
  call 877 [(0, .tobj), (1, .tobj)] (mulCode cm cf ct)
    [signed, signed] signed ["l105307", "l105308"]
    (unwrap "l105307" (unwrap "l105308" (wrap (.call "KernelPrim::int_mul" (some []) [arg "l105307", arg "l105308"])))) &&
  call 878 [(0, .tobj), (1, .tobj)] (edivCode cm cf ct)
    [signed, signed] signed ["l105344", "l105345"]
    (unwrap "l105344" (unwrap "l105345" (wrap (.call "KernelPrim::int_ediv" (some []) [arg "l105344", arg "l105345"])))) &&
  call 879 [(0, .tobj), (1, .tobj)] (emodCode cm cf ct)
    [signed, signed] signed ["l105415", "l105416"]
    (unwrap "l105415" (unwrap "l105416" (wrap (.call "KernelPrim::int_emod" (some []) [arg "l105415", arg "l105416"])))) &&
  call 880 [(0, .tobj), (1, .tobj)] (powCode cm cf ct)
    [signed, .bigNat] signed ["l105455", "l105456"]
    (unwrap "l105455" (wrap (.call "KernelPrim::int_pow" (some []) [arg "l105455", .var "l105456"]))) &&
  call 881 [(0, .tobj), (1, .tobj)] (bmodCode cm cf ct)
    [signed, .bigNat] signed ["l105478", "l105479"]
    (unwrap "l105478" (wrap (.call "KernelPrim::int_bmod" (some []) [arg "l105478", .var "l105479"]))) &&
  call 882 [(0, .tobj), (1, .tobj)] (bdivCode cm cf ct 875)
    [signed, .bigNat] signed ["l105523", "l105524"]
    (unwrap "l105523" (wrap (.call "KernelPrim::int_bdiv" (some []) [arg "l105523", .var "l105524"])))

end IxCC.AiurBackend.StreamBindings.IntCheck
