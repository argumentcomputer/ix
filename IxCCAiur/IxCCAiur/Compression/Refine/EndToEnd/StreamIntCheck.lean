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
    !fast.isPtrData 193 && D.ctors == [(cm.key, [.enum 9350, .nat])] &&
    m.key == cm.key && m.arity == 2 &&
    bigDataFieldRep plan fast 193 0 0 (.enum 9350) == .base (.enum 9350) &&
    !bigDataFieldNeedsPtr fast 193 (.base (.enum 9350)) &&
    bigDataFieldRep plan fast 193 0 1 .nat == .bigNat &&
    cert.enum? 9350 == some [cf.key, ct.key] &&
    f.key == cf.key && t.key == ct.key && f.arity == 0 && t.arity == 0
  | _, _, _, _ => false

def arg (a : String) : Expr :=
  .tuple [.matchValue (.var ("_kp_is_" ++ a))
            [(.construct (.named "E9350" []) "C6" [], .literal 0),
             (.construct (.named "E9350" []) "C7" [], .literal 1)],
          .var ("_kp_im_" ++ a)]

def unwrap (a : String) (body : Expr) : Expr :=
  .letValue (.construct (.named "D193" []) "C533"
      [.bind ("_kp_is_" ++ a), .bind ("_kp_im_" ++ a)]) (.var a) body

def wrap (body : Expr) : Expr :=
  .letValue (.tuple [.bind "_kp_rs", .bind "_kp_rm"]) body
    (.construct "D193" (some []) "C533"
      [.matchValue (.var "_kp_rs")
        [(.literal 0, .construct "E9350" (some []) "C6" []),
         (.wildcard, .construct "E9350" (some []) "C7" [])], .var "_kp_rm"])

def signed : BigRep := .base (.data 193)

/-- The call to addition inside bounded division and the negation and addition
inside subtraction refer to the same checked FIR functions below. -/
def check (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) : Bool :=
  let call := checkCall P cert plan fns
  checkLayout P cert plan &&
  call 850 [(0, .tobj)] (negCode cm cf ct)
    [signed] signed ["l100142"]
    (unwrap "l100142" (wrap (.call "KernelPrim::int_neg" (some []) [arg "l100142"]))) &&
  call 851 [(0, .tobj)] (firCodeIntNatAbs cm.key)
    [signed] .bigNat ["l100159"]
    (unwrap "l100159" (.call "KernelPrim::int_nat_abs" (some []) [arg "l100159"])) &&
  call 854 [(0, .tobj), (1, .tobj)] (addCode cm cf ct)
    [signed, signed] signed ["l100169", "l100170"]
    (unwrap "l100169" (unwrap "l100170" (wrap (.call "KernelPrim::int_add" (some []) [arg "l100169", arg "l100170"])))) &&
  call 855 [(0, .tobj), (1, .tobj)] (.bind 2 (.call 850 [.var 1]) (.tcall 854 [.var 0, .var 2]))
    [signed, signed] signed ["l100257", "l100258"]
    (unwrap "l100257" (unwrap "l100258" (wrap (.call "KernelPrim::int_sub" (some []) [arg "l100257", arg "l100258"])))) &&
  call 856 [(0, .tobj), (1, .tobj)] (mulCode cm cf ct)
    [signed, signed] signed ["l100260", "l100261"]
    (unwrap "l100260" (unwrap "l100261" (wrap (.call "KernelPrim::int_mul" (some []) [arg "l100260", arg "l100261"])))) &&
  call 857 [(0, .tobj), (1, .tobj)] (edivCode cm cf ct)
    [signed, signed] signed ["l100297", "l100298"]
    (unwrap "l100297" (unwrap "l100298" (wrap (.call "KernelPrim::int_ediv" (some []) [arg "l100297", arg "l100298"])))) &&
  call 858 [(0, .tobj), (1, .tobj)] (emodCode cm cf ct)
    [signed, signed] signed ["l100368", "l100369"]
    (unwrap "l100368" (unwrap "l100369" (wrap (.call "KernelPrim::int_emod" (some []) [arg "l100368", arg "l100369"])))) &&
  call 859 [(0, .tobj), (1, .tobj)] (powCode cm cf ct)
    [signed, .bigNat] signed ["l100408", "l100409"]
    (unwrap "l100408" (wrap (.call "KernelPrim::int_pow" (some []) [arg "l100408", .var "l100409"]))) &&
  call 860 [(0, .tobj), (1, .tobj)] (bmodCode cm cf ct)
    [signed, .bigNat] signed ["l100431", "l100432"]
    (unwrap "l100431" (wrap (.call "KernelPrim::int_bmod" (some []) [arg "l100431", .var "l100432"]))) &&
  call 861 [(0, .tobj), (1, .tobj)] (bdivCode cm cf ct 854)
    [signed, .bigNat] signed ["l100476", "l100477"]
    (unwrap "l100476" (wrap (.call "KernelPrim::int_bdiv" (some []) [arg "l100476", .var "l100477"])))

end IxCC.AiurBackend.StreamBindings.IntCheck
