import IxCC.Fir.Syntax
import Aiur.Modules
import Aiur.Library.U64
import Aiur.HeapMono

/-! # `Fir → Formal Aiur` Lowering

Lowers the compiler's own `IxCC.Fir.Program` (the program `Fir.lower` makes, before
ownership and reference counting; `IxCC.Recheck.runFir`) to a Formal Aiur module
(`Prog`) linking with `Aiur.Library.U64.source`. The driver (`IxCCAiur.Driver`)
runs the result through `Aiur.Modules.prepare`; the world hypothesis
`Backward.LoweredWorld` follows from a check on what that returns
(`IxCCAiur.World`). Covers:
- **Closure constructors (`CtorKey.clo`)** alongside source constructors
  (`CtorKey.src`), indexed injectively into `Obj` (`C<idx>` / `K<idx>`).
- **String / UTF-8 byte literals (`Lit.str`)** via a linked `Bytes` enum
  (`Bytes::Nil`, `Bytes::Cons(Field, &Bytes)`) carried in `Obj::S(Bytes)`.
- **Join points (`.jp` and `.jmp`)**, both non-recursive and recursive, with
  arbitrary nesting and captured lexical variables, lowered via lambda-lifting
  to top-level Aiur functions `j<fid>_<uid>` in `Prog`.
- **12 of 16 `Nat` primitive helpers** (`p_add`, `p_sub`, `p_mul`, `divmod`,
  `p_div`, `p_mod`, `p_pred`, `p_land`, `p_lor`, `p_xor`, `p_beq`, `p_ble`,
  `p_blt`); the remaining 4 `Nat` operations (`natPow`, `natGcd`, `natShl`,
  `natShr`) and every fixed-width word operation (`Lam.Prim.word`) are not yet
  lowered and return `.error` (`primFun` throws `"not supported"`).
- `Fir.Fun`'s modes (`result`, `contracts`, `letContracts`) and the parameters'
  `Rep` are not read: `Fir.eval` does not read them either.
- **Explicit linked/elaborated image (`qualifyExprF`)** and structural plainness
  + freshness invariants consumed by `Gadgets.lean` and `Backward.lean`.

Zero `sorry`, zero `native_decide`, zero `bv_decide`. -/

namespace IxCC.AiurBackend.Lower

open IxCC.Fir
open IxCC.Key
open IxCC.Lam (Lit Prim)

abbrev Ty := Aiur.Generic.Ty
abbrev Expr := Aiur.Generic.Expr Nat
abbrev Pat := Aiur.Generic.Pattern Nat
abbrev Fn := Aiur.Generic.Function Nat

/-- Small `Nat`s are represented as field elements strictly below `2^56`. -/
def natLimit : Nat := 2 ^ 56

/-- Name of the lowered Aiur module. -/
def moduleName : String := "Prog"

/-- Universal Fir value enum name inside `Prog`. -/
def objName : String := "Obj"

/-- Byte-list enum name inside `Prog` for `Lit.str` values. -/
def bytesName : String := "Bytes"

/-- Qualify a local declaration name of module `Prog`. -/
def qualified (name : String) : String := moduleName ++ "::" ++ name

/-- Qualified name of `Prog::Obj`. -/
def objQName : String := qualified objName

/-- Qualified name of `Prog::Bytes`. -/
def bytesQName : String := qualified bytesName

def objTy : Ty := .named objName []
def bytesTy : Ty := .named bytesName []
def ptrObjTy : Ty := .ptr objTy
def ptrBytesTy : Ty := .ptr bytesTy

/-- Decimal digits of `n`, most significant first (provably injective). -/
def natDigits (n : Nat) : List Char :=
  if _h : n < 10 then [Nat.digitChar n]
  else natDigits (n / 10) ++ [Nat.digitChar (n % 10)]
termination_by n
decreasing_by omega

def funName (f : FunId) : String := String.ofList ('f' :: natDigits f)
def entryName (i : Nat) : String := String.ofList ('m' :: 'a' :: 'i' :: 'n' :: natDigits i)
def jpFunName (f : FunId) (uid : Nat) : String :=
  String.ofList ('j' :: natDigits f ++ '_' :: natDigits uid)

def localName (n : Nat) : String := String.ofList ('l' :: natDigits n)
def entryParamName (n : Nat) : String := String.ofList ('x' :: natDigits n)

/-- Constructor name in `Obj` for table entry at index `idx`:
source constructors use `C<idx>`, closure constructors use `K<idx>`,
array constructors use `A<idx>`. -/
def ctorNameOf (idx : Nat) : CtorKey → String
  | .src _ => String.ofList ('C' :: natDigits idx)
  | .clo _ _ => String.ofList ('K' :: natDigits idx)
  | .arr => String.ofList ('A' :: natDigits idx)

/-! ## Constructor Table Lookups and Distinctness -/

def ctorEntryAux : Nat → List Lam.CtorInfo → CtorKey → Option (Nat × Lam.CtorInfo)
  | _, [], _ => none
  | idx, e :: rest, k => if e.key == k then some (idx, e) else ctorEntryAux (idx + 1) rest k

def ctorEntry? (P : Program) (k : CtorKey) : Option (Nat × Lam.CtorInfo) :=
  ctorEntryAux 0 P.ctors k

/-- Constructor names generated for `P.ctors`, in table order. -/
def objCtorNames (P : Program) : List String :=
  P.ctors.zipIdx.map fun (e, i) => ctorNameOf i e.key

/-- Decidable duplicate detector (returns `true` iff every element is distinct). -/
def allDistinct [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

/-! ## Expression Builders (Explicit Empty Type Arguments) -/

def mk (ctor : String) (args : List Expr) : Expr := .construct objName (some []) ctor args
def natE (e : Expr) : Expr := mk "N" [e]
def erasedE : Expr := mk "E" []
def bytesNilE : Expr := .construct bytesName (some []) "Nil" []
def bytesConsE (b : UInt8) (rest : Expr) : Expr :=
  .construct bytesName (some []) "Cons" [.literal b.toNat, .store rest]

def bytesE : List UInt8 → Expr
  | [] => bytesNilE
  | b :: bs => bytesConsE b (bytesE bs)

def strE (s : String) : Expr := mk "S" [bytesE s.toUTF8.toList]

def pN (p : Pat) : Pat := .construct objTy "N" [p]
def pC (ctor : String) (args : List Pat) : Pat := .construct objTy ctor args
def callE (f : String) (args : List Expr) : Expr := .call f (some []) args
def vE (n : String) : Expr := .var n
def litE (n : Nat) : Expr := .literal n
def letE (n : String) (e body : Expr) : Expr := .letValue (.bind n) e body
def seqE (e body : Expr) : Expr := .letValue .wildcard e body
def matchE (e : Expr) (arms : List (Pat × Expr)) : Expr := .matchValue e arms
def addE (a b : Expr) : Expr := .binary .add a b
def subE (a b : Expr) : Expr := .binary .sub a b

def assertion (msg : String) : Aiur.Assertion := { message := some msg }

/-- Unsatisfiable assertion (`0 = 1`): admits no source derivation. -/
def trapE (msg : String) : Expr :=
  seqE (.builtin (.assertEq (assertion msg)) [litE 0, litE 1]) erasedE

/-- Range-checked 64-bit word conversion (`e < 2^56`). -/
def wordE (e : Expr) : Expr := callE "UInt64::from_field" [e]

/-! ## `Nat` Primitive Helpers -/

def binParams : List (String × Ty) := [("a", objTy), ("b", objTy)]

def natPair (body : Expr) : Expr :=
  matchE (.tuple [vE "a", vE "b"]) [(.tuple [pN (.bind "x"), pN (.bind "y")], body)]

def helper (name : String) (params : List (String × Ty)) (body : Expr) : Fn :=
  { name, params, result := objTy, body }

def pAdd : Fn := helper "p_add" binParams <| natPair <|
  letE "s" (addE (vE "x") (vE "y")) (seqE (wordE (vE "s")) (natE (vE "s")))

def pSub : Fn := helper "p_sub" binParams <| natPair <|
  matchE (callE "UInt64::sub_with_borrow" [wordE (vE "x"), wordE (vE "y")])
    [(.tuple [.wildcard, .literal 0], natE (subE (vE "x") (vE "y"))),
     (.wildcard, natE (litE 0))]

def pMul : Fn := helper "p_mul" binParams <| natPair <|
  matchE (callE "UInt64::mul" [wordE (vE "x"), wordE (vE "y")])
    [(.tuple [.bind "lo", .bind "hi"],
      matchE (callE "UInt64::is_zero" [vE "hi"])
        [(.literal 1, natE (callE "UInt64::to_field" [vE "lo"]))])]

def divmod : Fn :=
  { name := "divmod", params := [("x", .field), ("y", .field)], result := .tuple [.field, .field]
    body :=
      .letValue (.tuple [.bind "q", .bind "r"])
        (.hint (.tuple [.field, .field]) (.tuple [vE "x", vE "y"]) "ixcc.divmod") <|
      letE "yw" (wordE (vE "y")) <|
      letE "rw" (wordE (vE "r")) <|
      matchE (callE "UInt64::mul" [wordE (vE "q"), vE "yw"])
        [(.tuple [.bind "lo", .bind "hi"],
          matchE (callE "UInt64::is_zero" [vE "hi"])
            [(.literal 1,
              letE "l" (callE "UInt64::to_field" [vE "lo"]) <|
              seqE (.builtin (.assertEq (assertion "divmod: q*y + r = x"))
                [addE (vE "l") (vE "r"), vE "x"]) <|
              matchE (callE "UInt64::sub_with_borrow" [vE "rw", vE "yw"])
                [(.tuple [.wildcard, .literal 1], .tuple [vE "q", vE "r"])])])] }

def pDiv : Fn := helper "p_div" binParams <| natPair <|
  matchE (vE "y")
    [(.literal 0, natE (litE 0)),
     (.wildcard, matchE (callE "divmod" [vE "x", vE "y"])
       [(.tuple [.bind "q", .wildcard], natE (vE "q"))])]

def pMod : Fn := helper "p_mod" binParams <| natPair <|
  matchE (vE "y")
    [(.literal 0, natE (vE "x")),
     (.wildcard, matchE (callE "divmod" [vE "x", vE "y"])
       [(.tuple [.wildcard, .bind "r"], natE (vE "r"))])]

def pPred : Fn := helper "p_pred" [("a", objTy)] <|
  matchE (vE "a") [(pN (.bind "x"),
    matchE (vE "x") [(.literal 0, natE (litE 0)), (.wildcard, natE (subE (vE "x") (litE 1)))])]

def pBitwise (name op : String) : Fn := helper name binParams <| natPair <|
  natE (callE "UInt64::to_field" [callE op [wordE (vE "x"), wordE (vE "y")]])

def pBeq (tt ff : String) : Fn := helper "p_beq" binParams <| natPair <|
  matchE (subE (vE "x") (vE "y")) [(.literal 0, mk tt []), (.wildcard, mk ff [])]

def pBle (tt ff : String) : Fn := helper "p_ble" binParams <| natPair <|
  matchE (callE "UInt64::sub_with_borrow" [wordE (vE "y"), wordE (vE "x")])
    [(.tuple [.wildcard, .literal 0], mk tt []), (.wildcard, mk ff [])]

def pBlt (tt ff : String) : Fn := helper "p_blt" binParams <| natPair <|
  matchE (callE "UInt64::sub_with_borrow" [wordE (vE "x"), wordE (vE "y")])
    [(.tuple [.wildcard, .literal 0], mk ff []), (.wildcard, mk tt [])]

def boolHelpers (tt ff : String) : List Fn :=
  [pBeq tt ff, pBle tt ff, pBlt tt ff]

/-! ## 64-Bit Word Helpers (`w_add`, `w_divmod`) -/

/-- A checked 64-bit word, as the `UInt64` library has it: eight `UInt8` bytes.
Named `wU64Ty` (rather than `u64Ty`) to avoid colliding with `TypedRep.u64Ty`. -/
def wU64Ty : Ty := .array (.named "UInt8::U8" []) 8

/-- `w_add(x, y) = (x + y) % 2^64`, as `x - (0 - y)` with two borrowing subtractions. -/
def wAdd : Fn :=
  { name := "w_add", params := [("x", wU64Ty), ("y", wU64Ty)], result := wU64Ty
    body :=
      letE "z" (wordE (litE 0)) <|
      matchE (callE "UInt64::sub_with_borrow" [vE "z", vE "y"])
        [(.tuple [.bind "n", .wildcard],
          matchE (callE "UInt64::sub_with_borrow" [vE "x", vE "n"])
            [(.tuple [.bind "s", .wildcard], vE "s")])] }

/-- The word `hi · 2^32 + lo` (modulo `2^64`) from the fields bound to `lo` and `hi`, each
below `2^56` (`UInt64::from_field` checks it): a hinted word, given as its two halves. -/
def joinE (lo hi : String) : Expr :=
  matchE (callE "UInt64::mul" [wordE (vE hi), wordE (litE 4294967296)])
    [(.tuple [.bind "u", .wildcard], callE "w_add" [wordE (vE lo), vE "u"])]

/-- `w_divmod(x, y) = (x / y, x % y)` on 64-bit words, `y ≠ 0`. The host hints the
quotient and the remainder as 32-bit halves (channel `ixcc.divmod64`); the helper
joins them into words `q`, `r` (any words: nothing assumes the halves below `2^32`)
and checks, with the `UInt64` library's proved operations, that `q · y` does not
overflow (`mul`'s high word is zero), that `x - q · y` does not borrow and equals
`r`, and that `r < y`. Then `q · y + r = x` and `r < y`, so `q = x / y` and
`r = x % y` (`Gadgets.wDivmod_sound`). A wrong hint has no derivation. -/
def wDivmod : Fn :=
  { name := "w_divmod", params := [("x", wU64Ty), ("y", wU64Ty)], result := .tuple [wU64Ty, wU64Ty]
    body :=
      .letValue (.tuple [.bind "ql", .bind "qh", .bind "rl", .bind "rh"])
        (.hint (.tuple [.field, .field, .field, .field]) (.tuple [vE "x", vE "y"])
          "ixcc.divmod64") <|
      letE "q" (joinE "ql" "qh") <|
      letE "r" (joinE "rl" "rh") <|
      matchE (callE "UInt64::mul" [vE "q", vE "y"])
        [(.tuple [.bind "lo", .bind "hi"],
          matchE (callE "UInt64::is_zero" [vE "hi"])
            [(.literal 1,
              matchE (callE "UInt64::sub_with_borrow" [vE "x", vE "lo"])
                [(.tuple [.bind "d", .literal 0],
                  matchE (callE "UInt64::sub_with_borrow" [vE "d", vE "r"])
                    [(.tuple [.bind "e", .wildcard],
                      matchE (callE "UInt64::is_zero" [vE "e"])
                        [(.literal 1,
                          matchE (callE "UInt64::sub_with_borrow" [vE "r", vE "y"])
                            [(.tuple [.wildcard, .literal 1],
                              .tuple [vE "q", vE "r"])])])])])])] }

def primFun : Prim → Except String (String × Nat)
  | .natAdd => pure ("p_add", 2) | .natSub => pure ("p_sub", 2) | .natMul => pure ("p_mul", 2)
  | .natDiv => pure ("p_div", 2) | .natMod => pure ("p_mod", 2)
  | .natBeq => pure ("p_beq", 2) | .natBle => pure ("p_ble", 2) | .natBlt => pure ("p_blt", 2)
  | .natLand => pure ("p_land", 2) | .natLor => pure ("p_lor", 2) | .natXor => pure ("p_xor", 2)
  | .natPred => pure ("p_pred", 1)
  | p => throw s!"primitive {p.name}: not supported"

def isBoolPrim : Prim → Bool
  | .natBeq | .natBle | .natBlt => true
  | _ => false

/-! ## Lowering Context, Variable Maps, and Join-Point Lifting -/

structure Cx where
  P : Program

def Cx.ctorEntry? (cx : Cx) (k : CtorKey) : Option (Nat × Lam.CtorInfo) :=
  Lower.ctorEntry? cx.P k

def Cx.arity? (cx : Cx) (k : CtorKey) : Option Nat :=
  (cx.ctorEntry? k).map (·.2.arity)

/-- Both pinned `Bool` constructors, present in `P.ctors` with arity `0`. -/
def Cx.boolNames (cx : Cx) : Option (String × String) := do
  let tt ← cx.P.known.boolTrue
  let ff ← cx.P.known.boolFalse
  let (it, et) ← cx.ctorEntry? tt
  let (if_, ef) ← cx.ctorEntry? ff
  if et.arity == 0 && ef.arity == 0 then
    some (ctorNameOf it et.key, ctorNameOf if_ ef.key)
  else
    none

/-- Static variable map from Fir variables to unique Aiur local names `l<n>`. -/
abbrev VarMap := List (Var × String)

/-- Static descriptor of a lifted join point in lexical scope. -/
structure JEntryL where
  id : JoinId
  fnName : String
  capNames : List String
  paramCount : Nat
  deriving DecidableEq, Repr, Inhabited

/-- All Aiur local variable names currently live (in `vm` or captured by `jenv`). -/
def liveNames (vm : VarMap) (jenv : List JEntryL) : List String :=
  (vm.map Prod.snd ++ jenv.flatMap (·.capNames)).eraseDups

/-- Extend `vm` with parameters pairwise left-to-right (matching `Fir.bindAll`). -/
def bindVm (vm : VarMap) : List Var → List String → VarMap
  | x :: xs, nm :: nms => bindVm ((x, nm) :: vm) xs nms
  | _, _ => vm

/-- Lowering state within a single Fir function. -/
structure LowerState where
  nextLocal : Nat := 0
  nextJp : Nat := 0
  lifted : List Fn := []

abbrev LowerM := StateT LowerState (Except String)

def liftExcept {α : Type} (r : Except String α) : LowerM α := fun st =>
  match r with
  | .ok a => .ok (a, st)
  | .error e => .error e

def freshLocal : LowerM String := fun st =>
  .ok (localName st.nextLocal, { st with nextLocal := st.nextLocal + 1 })

def freshLocals : Nat → LowerM (List String)
  | 0 => pure []
  | n + 1 => do
    let h ← freshLocal
    let t ← freshLocals n
    return h :: t

def freshJp : LowerM Nat := fun st =>
  .ok (st.nextJp, { st with nextJp := st.nextJp + 1 })

def emitLifted (f : Fn) : LowerM Unit := fun st =>
  .ok ((), { st with lifted := st.lifted ++ [f] })

/-! ## Lowering Arguments, Right-Hand Sides, Case, and Code -/

def argE (vm : VarMap) : Arg → Except String Expr
  | .var x =>
    match vm.lookup x with
    | some nx => pure (vE nx)
    | none => throw s!"unbound variable {x}"
  | .lit (.nat n) =>
    if n < natLimit then pure (natE (litE n))
    else throw s!"literal {n} ≥ 2^56"
  | .lit (.str s) => pure (strE s)
  | .erased => pure erasedE

def argsE (vm : VarMap) (as : List Arg) : Except String (List Expr) :=
  as.mapM (argE vm)

def projE (cx : Cx) (nx : String) (c : CtorKey) (i : Nat) : Expr :=
  let tableArm : List (Pat × Expr) := match cx.ctorEntry? c with
    | some (idx, entry) =>
      if i < entry.arity then
        let name := ctorNameOf idx entry.key
        [(pC name ((List.range entry.arity).map fun j => if j = i then .bind "q" else .wildcard),
          .load (vE "q"))]
      else []
    | none => []
  let natArm : List (Pat × Expr) :=
    if cx.P.known.natSucc == some c && i == 0 then
      [(pN (.bind "q"), matchE (vE "q")
        [(.literal 0, trapE "Nat.zero has no field"),
         (.wildcard, natE (subE (vE "q") (litE 1)))])]
    else []
  let arms := tableArm ++ natArm
  if arms.isEmpty then trapE "projection of a missing field"
  else matchE (vE nx) arms

def rhsE (cx : Cx) (vm : VarMap) : Rhs → Except String Expr
  | .arg a => argE vm a
  | .ctor c as => do
    let some (idx, entry) := cx.ctorEntry? c.key
      | throw "constructor is not in the constructor table"
    unless as.length == entry.arity && c.arity == entry.arity do
      throw s!"constructor {ctorNameOf idx entry.key}: arity mismatch"
    return mk (ctorNameOf idx entry.key) ((← argsE vm as).map .store)
  | .proj x c i => do
    let some nx := vm.lookup x | throw s!"unbound variable {x}"
    return projE cx nx c i
  | .prim op as => do
    let (f, n) ← primFun op
    unless as.length == n do throw s!"primitive {op.name}: {as.length} arguments"
    if isBoolPrim op && cx.boolNames.isNone then
      throw s!"primitive {op.name}: Bool pins missing or non-nullary"
    return callE f (← argsE vm as)
  | .call f as => do
    let some fd := cx.P.fun? f | throw s!"unknown function {f}"
    unless f < cx.P.size do throw s!"function {f} outside program size"
    unless as.length == fd.params.length do throw s!"function {f}: arity mismatch"
    return callE (funName f) (← argsE vm as)

/-- Keep only the first alternative of each constructor key (matching `Fir.evalAlts`). -/
def firstPerKey : List (CtorKey × Expr) → List (CtorKey × Expr) → List (CtorKey × Expr)
  | acc, [] => acc.reverse
  | acc, (k, e) :: rest =>
    if acc.any (·.1 == k) then firstPerKey acc rest else firstPerKey ((k, e) :: acc) rest

/-- Constructor arms for alternatives whose key is in `P.ctors`. -/
def ctorArms (cx : Cx) : List (CtorKey × Expr) → List (Pat × Expr)
  | [] => []
  | (k, body) :: rest =>
    let tail := ctorArms cx rest
    match cx.ctorEntry? k with
    | some (idx, entry) =>
      (pC (ctorNameOf idx entry.key) (List.replicate entry.arity .wildcard), body) :: tail
    | none => tail

/-- `case x alts d`: constructor arms (including `.src` and `.clo`), then `Nat`
literal peeling, then `E` and `S` traps, then optional default arm. -/
def caseE (cx : Cx) (nx : String) (alts : List (CtorKey × Expr)) (d : Option Expr) : Expr :=
  let firsts := firstPerKey [] alts
  let fallback := d.getD (trapE "no alternative")
  let pick : Option CtorKey → Expr
    | some k => ((firsts.find? (·.1 == k)).map (·.2)).getD fallback
    | none => trapE "unpinned Nat literal under case"
  let arms := ctorArms cx firsts
  let natArm : Pat × Expr :=
    (pN (.bind "q"), matchE (vE "q")
      [(.literal 0, pick cx.P.known.natZero), (.wildcard, pick cx.P.known.natSucc)])
  let erasedArm : Pat × Expr := (pC "E" [], trapE "case on an erased value")
  let strArm : Pat × Expr := (pC "S" [.wildcard], trapE "case on a string literal")
  let dfltArm : List (Pat × Expr) := match d with
    | some e => [(.wildcard, e)]
    | none => []
  matchE (vE nx) (arms ++ [natArm, erasedArm, strArm] ++ dfltArm)

mutual

def codeE (cx : Cx) (fid : FunId) (vm : VarMap) (jenv : List JEntryL) :
    Code → LowerM Expr
  | .bind x r k => do
    let re ← liftExcept (rhsE cx vm r)
    let nx ← freshLocal
    let ke ← codeE cx fid ((x, nx) :: vm) jenv k
    return letE nx re ke
  | .jp j ps isRec body k => do
    let capNames := liveNames vm jenv
    let uid ← freshJp
    let jpName := jpFunName fid uid
    let paramNames ← freshLocals ps.length
    let ji : JEntryL := ⟨j, jpName, capNames, ps.length⟩
    let bodyVm := bindVm vm ps paramNames
    let bodyJenv := if isRec then ji :: jenv else jenv
    let bodyExpr ← codeE cx fid bodyVm bodyJenv body
    emitLifted {
      name := jpName
      params := (capNames ++ paramNames).map (·, objTy)
      result := objTy
      body := bodyExpr
    }
    codeE cx fid vm (ji :: jenv) k
  | .jmp j as => do
    let some ji := jenv.find? (·.id == j) | liftExcept (throw s!"unbound join point {j}")
    unless as.length == ji.paramCount do
      liftExcept (throw s!"join point {j}: arity mismatch")
    let argExprs ← liftExcept (argsE vm as)
    return callE ji.fnName (ji.capNames.map vE ++ argExprs)
  | .case x alts d => do
    let some nx := vm.lookup x | liftExcept (throw s!"unbound variable {x}")
    let altExprs ← altsE cx fid vm jenv alts
    let dExpr ← optE cx fid vm jenv d
    return caseE cx nx altExprs dExpr
  | .ret a => liftExcept (argE vm a)
  | .tcall f as => do
    let some fd := cx.P.fun? f | liftExcept (throw s!"unknown function {f}")
    unless f < cx.P.size do liftExcept (throw s!"function {f} outside program size")
    unless as.length == fd.params.length do liftExcept (throw s!"function {f}: arity mismatch")
    let argExprs ← liftExcept (argsE vm as)
    return callE (funName f) argExprs
  | .trap => pure (trapE "trap")

def altsE (cx : Cx) (fid : FunId) (vm : VarMap) (jenv : List JEntryL) :
    List Alt → LowerM (List (CtorKey × Expr))
  | [] => pure []
  | .mk k b :: rest => do
    let be ← codeE cx fid vm jenv b
    let re ← altsE cx fid vm jenv rest
    return (k, be) :: re

def optE (cx : Cx) (fid : FunId) (vm : VarMap) (jenv : List JEntryL) :
    Option Code → LowerM (Option Expr)
  | none => pure none
  | some c => do return some (← codeE cx fid vm jenv c)

end

/-! ## Functions, Entries, Enums, and Module Assembly -/

/-- Lower one Fir function `fid`, returning `[f<fid>] ++ liftedJoinPointFns`. -/
def funE (cx : Cx) (fid : FunId) (fd : Fun) : Except String (List Fn) := do
  let ((paramNames, body), st) ← (do
    let paramNames ← freshLocals fd.params.length
    let vm := bindVm [] (fd.params.map Prod.fst) paramNames
    let body ← codeE cx fid vm [] fd.body
    return (paramNames, body)).run {}
  let mainFn : Fn := {
    name := funName fid
    params := paramNames.map (·, objTy)
    result := objTy
    body
  }
  return mainFn :: st.lifted

/-- Entry wrapper `main<i>(x0 … : Field) -> Obj`: range-checks each `Field`
argument via `UInt64::from_field` and invokes `f<f>`. -/
def entryE (P : Program) (i : Nat) (f : FunId) : Except String Fn := do
  let some fd := P.fun? f | throw s!"export {i}: function {f} is missing"
  unless f < P.size do throw s!"export {i}: function {f} outside program size"
  let n := fd.params.length
  return {
    name := entryName i
    params := (List.range n).map fun j => (entryParamName j, (.field : Ty))
    result := objTy
    body := callE (funName f) ((List.range n).map fun j =>
      seqE (wordE (vE (entryParamName j))) (natE (vE (entryParamName j))))
  }

def bytesEnumDecl : Aiur.Generic.EnumDecl := {
  name := bytesName
  constructors := [
    { name := "Nil", fields := [] },
    { name := "Cons", fields := [.field, ptrBytesTy] }
  ]
}

def objEnumDecl (P : Program) : Aiur.Generic.EnumDecl :=
  let cs := P.ctors.zipIdx.map fun (r, idx) =>
    ({ name := ctorNameOf idx r.key, fields := List.replicate r.arity ptrObjTy } :
      Aiur.Generic.ConstructorDecl)
  {
    name := objName
    constructors := [
      { name := "N", fields := [.field] },
      { name := "E", fields := [] },
      { name := "S", fields := [bytesTy] }
    ] ++ cs
  }

def helpers (cx : Cx) : List Fn :=
  [pAdd, pSub, pMul, divmod, pDiv, pMod, pPred,
   pBitwise "p_land" "UInt64::and", pBitwise "p_lor" "UInt64::or", pBitwise "p_xor" "UInt64::xor",
   wAdd, wDivmod] ++
  (match cx.boolNames with
   | some (t, f) => boolHelpers t f
   | none => [])

/-- Lower a complete `Fir.Program` to an Aiur `Generic.Program Nat`. -/
def lowerProgram (P : Program) : Except String (Aiur.Generic.Program Nat) := do
  unless allDistinct (P.ctors.map (·.key)) do
    throw "duplicate constructor key in constructor table"
  unless allDistinct (objCtorNames P) do
    throw "duplicate constructor name in constructor table"
  let cx : Cx := ⟨P⟩
  let fnGroups ← P.funList.mapM fun (f, fd) => funE cx f fd
  let fns := fnGroups.flatten
  let entries ← ((List.range P.exports.length).zip P.exports).mapM fun (i, f) => entryE P i f
  return {
    functions := entries ++ fns ++ helpers cx
    enums := [bytesEnumDecl, objEnumDecl P]
  }

/-- Lower a `Fir.Program` to module `Prog`, ready to link with `Aiur.Library.U64.source`. -/
def lowerModule (P : Program) : Except String (Aiur.Modules.Program Nat) := do
  let program ← lowerProgram P
  return { modules := [{ name := moduleName, body := .definitions { program } }] }

/-- Link a lowered `Fir.Program` with `Aiur.Library.U64.source` over field `F`. -/
def linkedProgram (F : Type) [NatCast F] (m : Aiur.Modules.Program Nat) : Aiur.Modules.Program F :=
  (Aiur.Library.U64.source.append m).toField F

/-! ## Linked / Elaborated AST Qualification (`Prog::`) -/

/-- Check structurally whether a character list contains the substring `"::"`. -/
def hasDoubleColon : List Char → Bool
  | c1 :: c2 :: cs => (c1 == ':' && c2 == ':') || hasDoubleColon (c2 :: cs)
  | _ => false

/-- Qualify a name unless it is already module-qualified (`::`). -/
def qualifyName (name : String) : String :=
  if hasDoubleColon name.toList then name else qualified name

def qualifyTy : Ty → Ty
  | .field => .field
  | .param p => .param p
  | .ptr t => .ptr (qualifyTy t)
  | .array t n => .array (qualifyTy t) n
  | .tuple ts => .tuple (ts.map qualifyTy)
  | .named n ts => .named (qualifyName n) (ts.map qualifyTy)
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega

def qualifyPat : Pat → Pat
  | .literal x => .literal x
  | .wildcard => .wildcard
  | .bind n => .bind n
  | .global n t => .global (qualifyName n) (t.map qualifyTy)
  | .load p => .load (qualifyPat p)
  | .orElse l r b => .orElse (qualifyPat l) (qualifyPat r) b
  | .tuple ps => .tuple (ps.map qualifyPat)
  | .array ps => .array (ps.map qualifyPat)
  | .repeat p n => .repeat (qualifyPat p) n
  | .record h ps => .record { h with type := qualifyTy h.type } (ps.map qualifyPat)
  | .construct t c ps => .construct (qualifyTy t) c (ps.map qualifyPat)
  | .constructAs a t c ps => .constructAs a (qualifyTy t) c (ps.map qualifyPat)
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega

def qualifyExpr : Expr → Expr
  | .literal x => .literal x
  | .var n => .var n
  | .global n t => .global (qualifyName n) (t.map qualifyTy)
  | .tuple xs => .tuple (xs.map qualifyExpr)
  | .array xs => .array (xs.map qualifyExpr)
  | .repeat x n => .repeat (qualifyExpr x) n
  | .index x i => .index (qualifyExpr x) i
  | .slice x s e => .slice (qualifyExpr x) s e
  | .construct n ts c xs =>
    .construct (qualifyName n) (ts.map (List.map qualifyTy)) c (xs.map qualifyExpr)
  | .constructAs a t c xs => .constructAs a (qualifyTy t) c (xs.map qualifyExpr)
  | .record h xs => .record { h with type := qualifyTy h.type } (xs.map qualifyExpr)
  | .member x f => .member (qualifyExpr x) { f with owner := f.owner.map qualifyTy }
  | .update ps xs => .update ps (xs.map qualifyExpr)
  | .builtin op xs => .builtin op (xs.map qualifyExpr)
  | .project x i => .project (qualifyExpr x) i
  | .letValue p x b => .letValue (qualifyPat p) (qualifyExpr x) (qualifyExpr b)
  | .store x => .store (qualifyExpr x)
  | .load x => .load (qualifyExpr x)
  | .hint t k ch => .hint (qualifyTy t) (qualifyExpr k) ch
  | .neg x => .neg (qualifyExpr x)
  | .binary op l r => .binary op (qualifyExpr l) (qualifyExpr r)
  | .call n ts xs => .call (qualifyName n) (ts.map (List.map qualifyTy)) (xs.map qualifyExpr)
  | .matchValue x arms => .matchValue (qualifyExpr x) (arms.map fun arm => (qualifyPat arm.1, qualifyExpr arm.2))
  | .control k b => .control k (qualifyExpr b)
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega
    | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
      cases ‹Pat × Expr›
      simp_all only [Prod.mk.sizeOf_spec]
      omega

def qualifyPatF (F : Type) [NatCast F] (p : Pat) : Aiur.Generic.Pattern F :=
  (qualifyPat p).map Nat.cast

def qualifyExprF (F : Type) [NatCast F] (e : Expr) : Aiur.Generic.Expr F :=
  (qualifyExpr e).map Nat.cast

/-! ## Plainness (No `.control` and No Expression-Level `.global`) -/

mutual

/-- An expression with no `.control` (`block`/`exit`) and no expression-level `.global`
cannot produce an abrupt `EvalExit`. -/
def isPlainExpr {α : Type} : Aiur.Generic.Expr α → Bool
  | .control .. | .global .. => false
  | .literal _ | .var _ => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs =>
    isPlainList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => isPlainExpr x
  | .letValue _ x b | .binary _ x b => isPlainExpr x && isPlainExpr b
  | .matchValue x arms => isPlainExpr x && isPlainArms arms

def isPlainList {α : Type} : List (Aiur.Generic.Expr α) → Bool
  | [] => true
  | x :: xs => isPlainExpr x && isPlainList xs

def isPlainArms {α : Type} : List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α) → Bool
  | [] => true
  | (_, b) :: arms => isPlainExpr b && isPlainArms arms

end

/-! ## Freshness, State Monotonicity, and Plainness Invariants of `LowerM` -/

/-- Every string in `xs` is `localName k` for some `k < n`. -/
def AllLocalLt (n : Nat) (xs : List String) : Prop :=
  ∀ s ∈ xs, ∃ k < n, s = localName k

/-! ## Inversion Lemmas for `codeE`, `altsE`, `optE`, and `funE` -/

/- `codeE` only increases `nextLocal` and only appends to `lifted`. -/

/-! ## Plainness of Lowered Expressions -/

end IxCC.AiurBackend.Lower
