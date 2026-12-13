import IxCCAiur.Compression.Refine.EndToEnd.StreamByteCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamWriterCheck

/-! The leaf and node operations share the digest layout and writers. Match
the prefix byte, argument order, writer calls and Stage A tail call exactly. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.HashCallerCheck

open IxCC.Fir (Program FunId Code)
open IxCC.Fir.Shape (ShapeCert)
open Lower (Fn Expr funName)
open BigNatLower (BigNatPlan)
open BoundLink (funParamReps funRetRep)
open TypedRep (dataName Rep)
open CodecCheck
open ScalarEncoder (checkFn)
open ByteCheck (arg unpack)

def pack (P : Program) (e : Expr) : Expr :=
  .letValue (.bind "_bp_dw_out") e
    (.construct (dataName 0) (some []) (ctorName P cd)
      ((List.range 8).map fun i => .index (.var "_bp_dw_out") i))

def leafExpr (P : Program) (x : String) : Expr :=
  unpack P "d" x fun ed =>
    pack P (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])

def nodeExpr (P : Program) (x y : String) : Expr :=
  unpack P "l" x fun el =>
    unpack P "r" y fun er =>
    pack P (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])

def leafCode : Code :=
  .bind 1 (.call 283 [.var 0])
    (.bind 2 (.ctor cc [.lit (.nat 0), .var 1]) (.tcall 13 [.var 2]))

def nodeCode : Code :=
  .bind 2 (.call 283 [.var 1])
    (.bind 3 (.call 284 [.var 0, .var 2])
      (.bind 4 (.ctor cc [.lit (.nat 1), .var 3]) (.tcall 13 [.var 4])))

def checkCall (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (g : FunId) (rs : List Rep) (body : Code) : Bool :=
  match P.fun? g with
  | none => false
  | some fd =>
    checkBigSlotBridge P cert plan [0] g &&
    fd.params.map Prod.fst == List.range rs.length &&
    funParamReps P cert g fd == rs && funRetRep P cert g == .data 0 &&
    Driver.firCodeEq fd.body body

def check (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) (g : FunId) : Bool :=
  let d := arg fns 131 0
  let l := arg fns 132 0
  let r := arg fns 132 1
  checkWriters P cert plan &&
    ((g == 131 && checkCall P cert plan 131 [.data 0] leafCode &&
      checkFn fns (funName 131) [d] (leafExpr P d)) ||
    (g == 132 && checkCall P cert plan 132 [.data 0, .data 0] nodeCode &&
      decide (l ≠ r ∧ r ∉ (List.range 8).map fun i => s!"_bp_l_{i}") &&
      checkFn fns (funName 132) [l, r] (nodeExpr P l r)))

end IxCC.AiurBackend.StreamBindings.HashCallerCheck
