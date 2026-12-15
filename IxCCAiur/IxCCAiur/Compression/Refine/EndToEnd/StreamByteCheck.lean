import IxCCAiur.Compression.Refine.EndToEnd.StreamBytes
import IxCCAiur.Compression.Refine.EndToEnd.StreamCodecCheck

/-! # Checking the crumb decomposition and digest equality bindings

Check the actual pre-fusion wrappers and linked FIR together. The same
parameter names are used in the wrapper and in its proof in the overlay.
The representation checks use the shared digest, Boolean and BigNat layouts.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.ByteCheck

open IxCC.Fir (Program FunId CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open Lower (Fn Expr funName qualified hasDoubleColon)
open BigNatLower (BigNatPlan)
open BoundLink (funParamReps funRetRep)
open TypedRep (dataName enumName dataIsPtr scanFeatures repOf)
open CodecCheck
open ScalarEncoder (checkFn)

/-- Obtain a candidate name. The wrapper check validates all names and
the exact arity even if this lookup defaults. -/
def arg (fns : List Fn) (g : FunId) (i : Nat) : String :=
  let f := fns.find? (fun f => qualified f.name == qualified (funName g))
  ((f.bind fun ff => ff.params[i]?).map Prod.fst).getD ""

def quad := ctor 9296 0 4

def checkQuad (P : Program) (cert : ShapeCert) (d : Nat) : Bool :=
  match cert.data? d with
  | none => false
  | some D =>
    D.ctors == [(quad.key, List.replicate 4 (.natLt 256))] && checkCtor P quad &&
    repOf P cert (scanFeatures P) (.natLt 256) == .nat 256

def crumbsExpr (P : Program) (d : Nat) (x : String) : Expr :=
  let node : Expr := .construct (dataName d) (some []) (ctorName P quad)
    [.var "_bp_q0", .var "_bp_q1", .var "_bp_q2", .var "_bp_q3"]
  .letValue (.tuple [.bind "_bp_q0", .bind "_bp_q1", .bind "_bp_q2", .bind "_bp_q3"])
    (.call "BytesPrim::byte_crumbs4" (some []) [.var x]) node

def checkCrumbs (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) : Bool :=
  match P.fun? 217, funRetRep P cert 217 with
  | some fd, .data d =>
    let x := arg fns 217 0
    checkQuad P cert d && !dataIsPtr P cert (scanFeatures P) d &&
    !hasDoubleColon (dataName d).toList &&
    checkFn fns (funName 217) [x] (crumbsExpr P d x) &&
    fd.params.map Prod.fst == [0] &&
    Driver.firCodeEq fd.body (StreamBytes.crumbsCode quad) &&
    checkBigSlotBridge P cert plan [d] 217 &&
    funParamReps P cert 217 fd == [.nat 256]
  | _, _ => false

def unpack (P : Program) (pfx x : String) (k : Expr → Expr) : Expr :=
  let vs := (List.range 8).map fun i => s!"_bp_{pfx}_{i}"
  .matchValue (.var x)
    [(.construct (.named (dataName 0) []) (ctorName P cd) (vs.map .bind),
      k (.array (vs.map .var)))]

def compareExpr (P : Program) (a b : String) : Expr :=
  let e := unpack P "a" a fun ea =>
    unpack P "b" b fun eb =>
    .call "BytesPrim::digest_words_eq" (some []) [ea, eb]
  .matchValue e
    [(.literal 0, .construct (enumName 9350) (some []) (ctorName P cf) []),
     (.wildcard, .construct (enumName 9350) (some []) (ctorName P ct) [])]

def checkCompare (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) : Bool :=
  match P.fun? 12 with
  | none => false
  | some fd =>
    let a := arg fns 12 0
    let b := arg fns 12 1
    checkDigest P cert && checkBool P cert && !dataIsPtr P cert (scanFeatures P) 0 &&
    decide (a ≠ b ∧ b ∉ (List.range 8).map fun i => s!"_bp_a_{i}") &&
    checkFn fns (funName 12) [a, b] (compareExpr P a b) &&
    fd.params.map Prod.fst == [0, 1] &&
    Driver.firCodeEq fd.body (StreamBytes.compareCode cd.key cf ct 8) &&
    checkBigSlotBridge P cert plan [0] 12 &&
    funParamReps P cert 12 fd == [.data 0, .data 0] && funRetRep P cert 12 == .enum 9350

def check (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) (g : FunId) : Bool :=
  (g == 12 && checkCompare P cert plan fns) || (g == 217 && checkCrumbs P cert plan fns)

end IxCC.AiurBackend.StreamBindings.ByteCheck
