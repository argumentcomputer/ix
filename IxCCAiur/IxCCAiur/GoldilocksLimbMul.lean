import IxCCAiur.BigNatLower
import IxCCAiur.FieldLower

/-! # Native arithmetic on canonical single-limb Goldilocks residues -/

namespace IxCC.AiurBackend.GoldilocksLimbMul

open IxCC.Fir
open Lower
open TypedLower (LoweredProgram)
open BigNatLower (limbsTy)

inductive Operation where
  | mul | add
  deriving BEq

private inductive Term where
  | left | right | modulus | combination | residue
  deriving BEq

private def readArg (env : List (Var × Term)) : Arg → Option Term
  | .var v => (env.find? (·.1 == v)).map Prod.snd
  | .lit (.nat n) => if n == FieldLower.goldilocksModulus then some .modulus else none
  | _ => none

private def readRhs (op : Operation) (env : List (Var × Term)) : Rhs → Option Term
  | .arg a => readArg env a
  | .prim .natMod [a,b] =>
    if readArg env a == some .combination && readArg env b == some .modulus then some .residue else none
  | .prim prim [a,b] =>
    let expected := match op with | .mul => IxCC.Lam.Prim.natMul | .add => .natAdd
    if prim == expected && readArg env a == some .left && readArg env b == some .right then
      some .combination
    else none
  | _ => none

private def matchesCode (op : Operation) (env : List (Var × Term)) : Code → Bool
  | .bind x rhs k =>
    match readRhs op env rhs with
    | some v => matchesCode op ((x,v) :: env) k
    | none => false
  | .ret a => readArg env a == some .residue
  | _ => false

/-- Only a straight-line FIR definition of the designated natural operation modulo the exact
Goldilocks order can use the specialization. Any unsupported operation keeps the source body. -/
def matchesOp (op : Operation) (f : Fir.Fun) : Bool :=
  match f.params with
  | [(a,_), (b,_)] => a != b && matchesCode op [(a,.left), (b,.right)] f.body
  | _ => false

abbrev matchesMul := matchesOp .mul
abbrev matchesAdd := matchesOp .add

def decodeName := "_goldilocks_canonical_limb"

/-- Byte map lookups constrain the input word before its full-width field conversion. -/
private def checkPairs (bytes : Expr) (body : Expr) : Expr :=
  [0,2,4,6].foldr (fun i rest =>
    let fieldByte := fun j => callE "UInt8::to_field" [.index bytes j]
    .letValue .wildcard (callE "UInt8::from_fields" [fieldByte i, fieldByte (i + 1)]) rest) body

/-- Return a success flag and native field value. Multi-limb lists and words outside the
canonical interval select the arbitrary-precision body. Nil represents zero. -/
def decodeFn : Fn :=
  let invalid : Expr := .tuple [litE 0, litE 0]
  let word :=
    letE "bytes" (callE "UInt64::to_bytes" [vE "word"]) <|
    checkPairs (vE "bytes") <|
    matchE (callE "Goldilocks::gl_lt_p" [vE "bytes"])
      [(.literal 1, .tuple [litE 1, callE "Goldilocks::gl_from_bytes" [vE "bytes"]]), (.wildcard, invalid)]
  { name := decodeName
    params := [("p", limbsTy)]
    result := .tuple [.field, .field]
    isInline := false
    body := .letValue (.tuple [.bind "headTag", .bind "word", .bind "rest"])
      (callE "KernelPrim::klimbs_step" [vE "p"]) <|
      matchE (vE "headTag")
        [(.literal 0, .tuple [litE 1, litE 0]),
         (.literal 1, .letValue (.tuple [.bind "tailTag", .wildcard, .wildcard])
           (callE "KernelPrim::klimbs_step" [vE "rest"]) <|
           matchE (vE "tailTag") [(.literal 0, word), (.wildcard, invalid)]),
         (.wildcard, invalid)] }

/-- The fallback receives exactly the original input pointers even when the first input fit. -/
def guardedOpBody (op : Operation) (slowName : String) : Expr :=
  let slow := callE slowName [vE "x", vE "y"]
  let bin := match op with | .mul => Aiur.BinOp.mul | .add => .add
  let combined : Expr := .binary bin (vE "a") (vE "b")
  let result := callE "KernelPrim::klimbs_of_u64"
    [callE "UInt64::from_bytes" [callE "Goldilocks::gl_to_bytes" [combined]]]
  .letValue (.tuple [.bind "okA", .bind "a"]) (callE decodeName [vE "x"]) <|
    matchE (vE "okA")
      [(.literal 1, .letValue (.tuple [.bind "okB", .bind "b"]) (callE decodeName [vE "y"]) <|
        matchE (vE "okB") [(.literal 1, result), (.wildcard, slow)]),
       (.wildcard, slow)]

abbrev guardedBody := guardedOpBody .mul
abbrev guardedAddBody := guardedOpBody .add

private def hasLimbSignature (f : Fn) : Bool :=
  f.typeParams.isEmpty && f.params.map Prod.snd == [limbsTy, limbsTy] && f.result == limbsTy

/-- The original post-lowering function is preserved under a fresh name. No binding is
introduced if that name or the shared decoding helper would shadow an existing function. -/
def lowerProgram (P : Fir.Program) (designated : FunId → Fir.Fun → Bool)
    (lp : LoweredProgram) (designatedAdd : FunId → Fir.Fun → Bool := fun _ _ => false) :
    LoweredProgram := Id.run do
  let fns := lp.program.functions
  if fns.any (·.name == decodeName) then return lp
  let eligible := P.funList.filterMap fun (id,f) =>
    if designated id f && matchesMul f then some (funName id, Operation.mul)
    else if designatedAdd id f && matchesAdd f then some (funName id, Operation.add) else none
  if eligible.isEmpty then return lp
  let mut newFns := #[]
  let mut changed := false
  for f in fns do
    match eligible.lookup f.name with
    | none => newFns := newFns.push f
    | some op =>
      let slow := f.name ++ (match op with
        | .mul => "_goldilocks_limb_fallback"
        | .add => "_goldilocks_limb_add_fallback")
      if hasLimbSignature f && !fns.any (·.name == slow) then
        newFns := newFns.push {f with name := slow, isInline := false}
        newFns := newFns.push { f with
          params := [("x", limbsTy), ("y", limbsTy)]
          isInline := false
          body := guardedOpBody op slow }
        changed := true
      else
        newFns := newFns.push f
  if !changed then return lp
  return {lp with program := {lp.program with functions := decodeFn :: newFns.toList}}

end IxCC.AiurBackend.GoldilocksLimbMul
