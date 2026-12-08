import IxCCAiur.Peephole
import Std.Data.HashMap
import Std.Data.HashSet

/-! # Pre-Peephole Inlining & Known-Constructor Folding (`IxCCAiur.InlineFuse`)

Runs between `TypedLower` emission and `Peephole.rewriteFn` on lowered `Prog`
functions:

1. **Alpha-safe inlining of small non-recursive `isInline = true` functions**
   (such as `rotr16`/`rotr12`/`rotr8`/`rotr7`, `g`, `permute`, and
   defunctionalized typeclass closures `HAdd`/`HXor` + their `apply`
   dispatcher!).
2. **Copy propagation + known-constructor `matchValue` folding + dead-let
   elimination**: collapses `apply(K4, a, b)` directly to `UInt32::add(a, b)`,
   `apply(K6, a, b)` directly to `UInt32::xor(a, b)`, and struct projections
   on locally constructed tuples/records (`GOut`, `St16`, `Msg16`) directly
   to the underlying variables with zero residual `match` arms.
3. **Peephole fusion (`Peephole.rewriteExpr`)**: with inlined `rotr12`/`rotr7`
   and unfolded `UInt32::add`/`UInt32::xor` now adjacent in the same ANF body,
   `Peephole` fuses `add3`, `rotr16`, `rotr8`, `xor_rotr12`, `xor_rotr7`, and
   constant byte shifts across function boundaries!

Strictly total (zero `partial`), zero `sorry`, zero `native_decide`, preserves
`Lower.isPlainExpr = true` on every expression. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.InlineFuse

open IxCC.AiurBackend.Lower (Expr Pat Fn isPlainExpr isPlainList isPlainArms)
open IxCC.AiurBackend.Peephole (rewriteExpr)

/-! ## Structural Utilities (`exprNodes`, `callsFn`, `patBoundVars`, `freeVars`, `prefixLocals`) -/

mutual

def exprNodes : Expr → Nat
  | .literal _ | .var _ | .global _ _ => 1
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs =>
    1 + exprListNodes xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => 1 + exprNodes x
  | .letValue _ x b | .binary _ x b => 1 + exprNodes x + exprNodes b
  | .matchValue x arms => 1 + exprNodes x + armListNodes arms
  | .control _ _ => 1

def exprListNodes : List Expr → Nat
  | [] => 0
  | x :: xs => exprNodes x + exprListNodes xs

def armListNodes : List (Pat × Expr) → Nat
  | [] => 0
  | (_, b) :: rest => exprNodes b + armListNodes rest

end

mutual

def callsAny (names : List String) : Expr → Bool
  | .call nm _ xs => names.contains nm || callsAnyList names xs
  | .literal _ | .var _ | .global _ _ | .control _ _ => false
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => callsAnyList names xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => callsAny names x
  | .letValue _ x b | .binary _ x b => callsAny names x || callsAny names b
  | .matchValue x arms => callsAny names x || callsAnyArms names arms

def callsAnyList (names : List String) : List Expr → Bool
  | [] => false
  | x :: xs => callsAny names x || callsAnyList names xs

def callsAnyArms (names : List String) : List (Pat × Expr) → Bool
  | [] => false
  | (_, b) :: rest => callsAny names b || callsAnyArms names rest

end

mutual

def patBoundVars : Pat → List String
  | .bind x => [x]
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps | .record _ ps =>
    patListBoundVars ps
  | _ => []

def patListBoundVars : List Pat → List String
  | [] => []
  | p :: ps => patBoundVars p ++ patListBoundVars ps

end

mutual

def hasFreeVar (v : String) : Expr → Bool
  | .var x => x == v
  | .literal _ | .global _ _ | .control _ _ => false
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => hasFreeVarList v xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => hasFreeVar v x
  | .binary _ x y => hasFreeVar v x || hasFreeVar v y
  | .letValue p x b => hasFreeVar v x || (!(patBoundVars p).contains v && hasFreeVar v b)
  | .matchValue x arms => hasFreeVar v x || hasFreeVarArms v arms

def hasFreeVarList (v : String) : List Expr → Bool
  | [] => false
  | x :: xs => hasFreeVar v x || hasFreeVarList v xs

def hasFreeVarArms (v : String) : List (Pat × Expr) → Bool
  | [] => false
  | (p, b) :: rest =>
    (!(patBoundVars p).contains v && hasFreeVar v b) || hasFreeVarArms v rest

end

mutual

/-- Whether local variable `v` is bound by any `let` or `match` pattern inside `e`. -/
def hasBoundVar (v : String) : Expr → Bool
  | .letValue p x b => (patBoundVars p).contains v || hasBoundVar v x || hasBoundVar v b
  | .matchValue x arms => hasBoundVar v x || hasBoundVarArms v arms
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => hasBoundVarList v xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => hasBoundVar v x
  | .binary _ x y => hasBoundVar v x || hasBoundVar v y
  | .literal _ | .var _ | .global _ _ | .control _ _ => false

def hasBoundVarList (v : String) : List Expr → Bool
  | [] => false
  | x :: xs => hasBoundVar v x || hasBoundVarList v xs

def hasBoundVarArms (v : String) : List (Pat × Expr) → Bool
  | [] => false
  | (p, b) :: rest => (patBoundVars p).contains v || hasBoundVar v b || hasBoundVarArms v rest

end

/-! ## Alpha-Safe Variable Prefixing for Inlined Callees -/

mutual

def prefixPat (pfx : String) : Pat → Pat
  | .bind x => .bind (pfx ++ x)
  | .tuple ps => .tuple (prefixPatList pfx ps)
  | .array ps => .array (prefixPatList pfx ps)
  | .construct ty nm ps => .construct ty nm (prefixPatList pfx ps)
  | .constructAs ty targs nm ps => .constructAs ty targs nm (prefixPatList pfx ps)
  | .record ty ps => .record ty (prefixPatList pfx ps)
  | p => p

def prefixPatList (pfx : String) : List Pat → List Pat
  | [] => []
  | p :: ps => prefixPat pfx p :: prefixPatList pfx ps

end

mutual

def prefixExpr (pfx : String) (scope : List String) : Expr → Expr
  | .var x => if scope.contains x then .var (pfx ++ x) else .var x
  | .literal n => .literal n
  | .global nm targs => .global nm targs
  | .control c e => .control c e
  | .tuple xs => .tuple (prefixExprList pfx scope xs)
  | .array xs => .array (prefixExprList pfx scope xs)
  | .construct ty targs nm xs => .construct ty targs nm (prefixExprList pfx scope xs)
  | .constructAs ty targs nm xs => .constructAs ty targs nm (prefixExprList pfx scope xs)
  | .record ty fs => .record ty (prefixExprList pfx scope fs)
  | .update ty fs => .update ty (prefixExprList pfx scope fs)
  | .builtin op xs => .builtin op (prefixExprList pfx scope xs)
  | .call nm targs xs => .call nm targs (prefixExprList pfx scope xs)
  | .repeat x n => .repeat (prefixExpr pfx scope x) n
  | .index x i => .index (prefixExpr pfx scope x) i
  | .slice x a b => .slice (prefixExpr pfx scope x) a b
  | .member x f => .member (prefixExpr pfx scope x) f
  | .project x i => .project (prefixExpr pfx scope x) i
  | .store x => .store (prefixExpr pfx scope x)
  | .load x => .load (prefixExpr pfx scope x)
  | .hint ty x ch => .hint ty (prefixExpr pfx scope x) ch
  | .neg x => .neg (prefixExpr pfx scope x)
  | .binary op x y => .binary op (prefixExpr pfx scope x) (prefixExpr pfx scope y)
  | .letValue p x b =>
    let x' := prefixExpr pfx scope x
    let scope' := patBoundVars p ++ scope
    .letValue (prefixPat pfx p) x' (prefixExpr pfx scope' b)
  | .matchValue x arms =>
    .matchValue (prefixExpr pfx scope x) (prefixArms pfx scope arms)

def prefixExprList (pfx : String) (scope : List String) : List Expr → List Expr
  | [] => []
  | x :: xs => prefixExpr pfx scope x :: prefixExprList pfx scope xs

def prefixArms (pfx : String) (scope : List String) : List (Pat × Expr) → List (Pat × Expr)
  | [] => []
  | (p, b) :: rest =>
    (prefixPat pfx p, prefixExpr pfx (patBoundVars p ++ scope) b) :: prefixArms pfx scope rest

end

/-! ## Step 1: Inline Small Non-Recursive `isInline = true` Functions -/

/-- Wrap `body` in `let (pfx ++ p_i) := arg_i` bindings for all parameters. -/
def bindParams (pfx : String) : List (String × Expr) → Expr → Expr
  | [], body => body
  | (p, arg) :: rest, body => .letValue (.bind (pfx ++ p)) arg (bindParams pfx rest body)

mutual

def inlineCallsM (imap : List (String × Fn)) : Expr → StateM Nat Expr
  | .call nm targs xs => do
    let xs' ← inlineCallsListM imap xs
    match targs, imap.lookup nm with
    | some [], some callee =>
      if callee.params.length == xs'.length then
        let id ← get
        set (id + 1)
        let pfx := s!"_i{id}_"
        let pNames := callee.params.map Prod.fst
        let renamed := prefixExpr pfx pNames callee.body
        return bindParams pfx (pNames.zip xs') renamed
      else
        return .call nm targs xs'
    | _, _ => return .call nm targs xs'
  | .literal n => pure (.literal n)
  | .var x => pure (.var x)
  | .global nm targs => pure (.global nm targs)
  | .control c e => pure (.control c e)
  | .tuple xs => return .tuple (← inlineCallsListM imap xs)
  | .array xs => return .array (← inlineCallsListM imap xs)
  | .construct ty targs nm xs => return .construct ty targs nm (← inlineCallsListM imap xs)
  | .constructAs ty targs nm xs => return .constructAs ty targs nm (← inlineCallsListM imap xs)
  | .record ty fs => return .record ty (← inlineCallsListM imap fs)
  | .update ty fs => return .update ty (← inlineCallsListM imap fs)
  | .builtin op xs => return .builtin op (← inlineCallsListM imap xs)
  | .repeat x n => return .repeat (← inlineCallsM imap x) n
  | .index x i => return .index (← inlineCallsM imap x) i
  | .slice x a b => return .slice (← inlineCallsM imap x) a b
  | .member x f => return .member (← inlineCallsM imap x) f
  | .project x i => return .project (← inlineCallsM imap x) i
  | .store x => return .store (← inlineCallsM imap x)
  | .load x => return .load (← inlineCallsM imap x)
  | .hint ty x ch => return .hint ty (← inlineCallsM imap x) ch
  | .neg x => return .neg (← inlineCallsM imap x)
  | .binary op x y => return .binary op (← inlineCallsM imap x) (← inlineCallsM imap y)
  | .letValue p x b =>
    return .letValue p (← inlineCallsM imap x) (← inlineCallsM imap b)
  | .matchValue x arms =>
    return .matchValue (← inlineCallsM imap x) (← inlineCallsArmsM imap arms)

def inlineCallsListM (imap : List (String × Fn)) : List Expr → StateM Nat (List Expr)
  | [] => pure []
  | x :: xs => return (← inlineCallsM imap x) :: (← inlineCallsListM imap xs)

def inlineCallsArmsM (imap : List (String × Fn)) :
    List (Pat × Expr) → StateM Nat (List (Pat × Expr))
  | [] => pure []
  | (p, b) :: rest => return (p, ← inlineCallsM imap b) :: (← inlineCallsArmsM imap rest)

end

/-! ## Step 2: Copy Propagation & Known-Constructor `matchValue` Folding -/

abbrev AliasMap := List (String × String)
abbrev CtorMap := List (String × (String × String × List String))

def resolveAlias (aliases : AliasMap) (x : String) : String :=
  (aliases.lookup x).getD x

def allVarNames : List Expr → Option (List String)
  | [] => some []
  | .var v :: rest => (allVarNames rest).map (v :: ·)
  | _ => none

def matchCtorPats : List Pat → List String → Option AliasMap
  | [], [] => some []
  | .bind v :: ps, fv :: fvs => (matchCtorPats ps fvs).map ((v, fv) :: ·)
  | .wildcard :: ps, _ :: fvs => matchCtorPats ps fvs
  | _, _ => none

def pickCtorArm (enumTy nm : String) (fvs : List String) :
    List (Pat × Expr) → Option (AliasMap × Expr)
  | [] => none
  | (.construct (.named ty' []) nm' pats, body) :: rest =>
    if ty' == enumTy && nm' == nm && pats.length == fvs.length then
      (matchCtorPats pats fvs).map (·, body)
    else pickCtorArm enumTy nm fvs rest
  | (.wildcard, body) :: _ => some ([], body)
  | (.literal _, _) :: rest | (.tuple _, _) :: rest
  | (.array _, _) :: rest | (.repeat _ _, _) :: rest =>
    pickCtorArm enumTy nm fvs rest
  | _ :: _ => none

def shadowMaps (bs : List String) (aliases : AliasMap) (ctors : CtorMap)
    (compacts : AliasMap) : AliasMap × CtorMap × AliasMap :=
  (aliases.filter fun p => !bs.contains p.1 && !bs.contains p.2,
   ctors.filter fun p => !bs.contains p.1 && p.2.2.2.all fun v => !bs.contains v,
   compacts.filter fun p => !bs.contains p.1 && !bs.contains p.2)

/-- Match `UInt32::compact_field (UInt32::compact inner)` (pure linear byte
recomposition of a checked `UInt32::U32` into `< 2^32`). -/
def matchCompactU32 : Expr → Option Expr
  | .call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [inner]] => some inner
  | _ => none

/-- Whether an expression is pure (has no `assertEq`, `hint`, `call`, or `store`),
so a dead `let` binding of it can be eliminated without changing semantics! -/
def isPureCtorOrVar : Expr → Bool
  | .var _ | .literal _ => true
  | .construct _ _ _ xs => xs.all fun e => match e with | .var _ | .literal _ => true | _ => false
  | e => match matchCompactU32 e with
    | some (.var _) => true
    | _ => false

mutual

/-- Bounded-fuel known-constructor folding + copy propagation + `u32_of_field (compact_field (compact x)) → x`
identity round-trip cancellation.
Fuel decreases only when a `matchValue` unfolds an arm body (at most the number
of `matchValue` nodes in the expression), guaranteeing total termination! -/
def simpExpr (fuel : Nat) (aliases : AliasMap) (ctors : CtorMap)
    (compacts : AliasMap) : Expr → Expr
  | .var x => .var (resolveAlias aliases x)
  | .literal n => .literal n
  | .global nm targs => .global nm targs
  | .control c e => .control c e
  | .tuple xs => .tuple (simpExprList fuel aliases ctors compacts xs)
  | .array xs => .array (simpExprList fuel aliases ctors compacts xs)
  | .construct ty targs nm xs => .construct ty targs nm (simpExprList fuel aliases ctors compacts xs)
  | .constructAs ty targs nm xs => .constructAs ty targs nm (simpExprList fuel aliases ctors compacts xs)
  | .record ty fs => .record ty (simpExprList fuel aliases ctors compacts fs)
  | .update ty fs => .update ty (simpExprList fuel aliases ctors compacts fs)
  | .builtin op xs => .builtin op (simpExprList fuel aliases ctors compacts xs)
  | .call nm targs xs =>
    let xs' := simpExprList fuel aliases ctors compacts xs
    if (nm == "u32_of_field" || nm == "UInt32::from_field") && targs == some [] then
      match xs' with
      | [.var t] =>
        match compacts.lookup t with
        | some u => .var u
        | none => .call nm targs xs'
      | [arg] =>
        match matchCompactU32 arg with
        | some inner => inner
        | none => .call nm targs xs'
      | _ => .call nm targs xs'
    else
      .call nm targs xs'
  | .repeat x n => .repeat (simpExpr fuel aliases ctors compacts x) n
  | .index x i => .index (simpExpr fuel aliases ctors compacts x) i
  | .slice x a b => .slice (simpExpr fuel aliases ctors compacts x) a b
  | .member x f => .member (simpExpr fuel aliases ctors compacts x) f
  | .project x i => .project (simpExpr fuel aliases ctors compacts x) i
  | .store x => .store (simpExpr fuel aliases ctors compacts x)
  | .load x => .load (simpExpr fuel aliases ctors compacts x)
  | .hint ty x ch => .hint ty (simpExpr fuel aliases ctors compacts x) ch
  | .neg x => .neg (simpExpr fuel aliases ctors compacts x)
  | .binary op x y =>
    .binary op (simpExpr fuel aliases ctors compacts x) (simpExpr fuel aliases ctors compacts y)
  | .letValue p x b =>
    let x' := simpExpr fuel aliases ctors compacts x
    let bs := patBoundVars p
    let (aliases0, ctors0, compacts0) := shadowMaps bs aliases ctors compacts
    match p, x' with
    | .bind v, .var y =>
      -- Copy propagation: replace all free occurrences of `v` with `y` and drop the copy
      -- whenever `y` is never rebound inside `b` (preserving alias target stability).
      if !hasBoundVar y b then
        let aliases1 := (v, y) :: aliases.filter (fun q => q.1 != v)
        simpExpr fuel aliases1 ctors compacts b
      else
        let b' := simpExpr fuel aliases0 ctors0 compacts0 b
        match b' with
        | .var w => if w == v then x' else .letValue p x' b'
        | _ =>
          if !hasFreeVar v b' then b'
          else .letValue p x' b'
    | .bind v, .construct ty targs nm args =>
      let ctors1 := match targs, allVarNames args with
        | some [], some fvs => if !fvs.contains v then (v, (ty, nm, fvs)) :: ctors0 else ctors0
        | _, _ => ctors0
      let b' := simpExpr fuel aliases0 ctors1 compacts0 b
      if isPureCtorOrVar x' && !hasFreeVar v b' then b'
      else match b' with
        | .var w => if w == v then x' else .letValue p x' b'
        | _ => .letValue p x' b'
    | .bind v, _ =>
      let compacts1 := match matchCompactU32 x' with
        | some (.var u) => if u != v then (v, u) :: compacts0 else compacts0
        | _ => compacts0
      let b' := simpExpr fuel aliases0 ctors0 compacts1 b
      match b' with
      | .var w => if w == v then x' else .letValue p x' b'
      | _ =>
        if isPureCtorOrVar x' && !hasFreeVar v b' then b'
        else .letValue p x' b'
    | _, _ =>
      .letValue p x' (simpExpr fuel aliases0 ctors0 compacts0 b)
  | .matchValue scrut arms =>
    let scrut' := simpExpr fuel aliases ctors compacts scrut
    let known? : Option (String × String × List String) := match scrut' with
      | .var v => ctors.lookup v
      | .construct ty (some []) nm args => (allVarNames args).map (ty, nm, ·)
      | _ => none
    match fuel with
    | 0 => .matchValue scrut' (simpArms 0 aliases ctors compacts arms)
    | fuel' + 1 =>
      match known? with
      | some (enumTy, nm, fvs) =>
        match pickCtorArm enumTy nm fvs arms with
        | some (binds, armBody) =>
          let bnames := binds.map Prod.fst
          if Lower.allDistinct bnames && binds.all (fun q => !hasBoundVar q.2 armBody) then
            let aliases1 := binds ++ aliases.filter (fun q => !bnames.contains q.1)
            simpExpr fuel' aliases1 ctors compacts armBody
          else
            .matchValue scrut' (simpArms (fuel' + 1) aliases ctors compacts arms)
        | none => .matchValue scrut' (simpArms (fuel' + 1) aliases ctors compacts arms)
      | none => .matchValue scrut' (simpArms (fuel' + 1) aliases ctors compacts arms)
termination_by e => (fuel, sizeOf e)

def simpExprList (fuel : Nat) (aliases : AliasMap) (ctors : CtorMap) (compacts : AliasMap) :
    List Expr → List Expr
  | [] => []
  | x :: xs => simpExpr fuel aliases ctors compacts x :: simpExprList fuel aliases ctors compacts xs
termination_by xs => (fuel, sizeOf xs)

def simpArms (fuel : Nat) (aliases : AliasMap) (ctors : CtorMap) (compacts : AliasMap) :
    List (Pat × Expr) → List (Pat × Expr)
  | [] => []
  | (p, b) :: rest =>
    let (aliases0, ctors0, compacts0) := shadowMaps (patBoundVars p) aliases ctors compacts
    (p, simpExpr fuel aliases0 ctors0 compacts0 b) :: simpArms fuel aliases ctors compacts rest
termination_by arms => (fuel, sizeOf arms)

end

/-! ## Combined Program Pass: Inline Small `isInline` Functions + Fold Ctors + Peephole -/

mutual

def countCallsExpr (acc : Std.HashMap String Nat) : Expr → Std.HashMap String Nat
  | .call nm _ xs =>
    let acc' := acc.insert nm (acc.getD nm 0 + 1)
    countCallsExprList acc' xs
  | .literal _ | .var _ | .global _ _ | .control _ _ => acc
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => countCallsExprList acc xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => countCallsExpr acc x
  | .letValue _ x b | .binary _ x b => countCallsExpr (countCallsExpr acc x) b
  | .matchValue x arms => countCallsArms (countCallsExpr acc x) arms

def countCallsExprList (acc : Std.HashMap String Nat) : List Expr → Std.HashMap String Nat
  | [] => acc
  | x :: xs => countCallsExprList (countCallsExpr acc x) xs

def countCallsArms (acc : Std.HashMap String Nat) :
    List (Pat × Expr) → Std.HashMap String Nat
  | [] => acc
  | (_, b) :: rest => countCallsArms (countCallsExpr acc b) rest

end

def countCallsInFns (fns : List Fn) : Std.HashMap String Nat :=
  fns.foldl (init := {}) fun acc f => countCallsExpr acc f.body

def inlineNodeLimit (maxInlineNodes maxSingleCallJpNodes maxSingleCallFunNodes : Nat)
    (callCounts : Std.HashMap String Nat) (f : Fn) : Nat :=
  if callCounts.getD f.name 0 == 1 then
    if f.name.startsWith "j" then max maxInlineNodes maxSingleCallJpNodes
    else if f.name.startsWith "f" then max maxInlineNodes maxSingleCallFunNodes
    else maxInlineNodes
  else maxInlineNodes

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive single-call join point `j*` outside wide (`≥ 4`-arm) switches. -/
def maxUnmarkedSingleJpNodes : Nat := 320

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive two-call join point `j*` outside wide (`≥ 4`-arm) switches. -/
def maxUnmarkedTwoCallJpNodes : Nat := 160

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive 3–4-call join point `j*` outside wide (`≥ 4`-arm) switches. -/
def maxUnmarkedFewCallJpNodes : Nat := 96

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive 5–8-call tiny error/return join point `j*` outside wide (`≥ 4`-arm) switches. -/
def maxUnmarkedTinyMultiJpNodes : Nat := 56

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive 9–16-call micro return/constant join point `j*` outside wide (`≥ 4`-arm) switches. -/
def maxUnmarkedMicroMultiJpNodes : Nat := 28

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive single-call `f*` helper (excluding root `"f0"`) outside wide (`≥ 4`-arm) switches. -/
def maxUnmarkedSingleFunNodes : Nat := 128

/-- Upper bound on cumulative projected caller AST size (`exprNodes caller.body + sum` of all
inlinable callee sites in that caller) when fusing an unmarked single-call `j*` or `f*`. -/
def maxUnmarkedJpFusedNodes : Nat := 1024

/-- Upper bound on cumulative projected caller AST size when fusing an unmarked multi-call
`j*` join point (`2 ≤ cnt ≤ 16`), preventing both fan-out accumulation and `stark-key` v6 `u16`
wire overflow. -/
def maxUnmarkedMultiJpFusedNodes : Nat := 1024

mutual

/-- Collect function names called inside any arm of a wide (`≥ 4`-arm) `matchValue`
so post-lowering join-point fusion never undoes `SplitFastpath` outlining of cold switch arms. -/
def collectWideMatchCalls (inWideArm : Bool) (acc : Std.HashSet String) :
    Expr → Std.HashSet String
  | .call nm _ xs =>
    let acc' := if inWideArm then acc.insert nm else acc
    collectWideMatchCallsList inWideArm acc' xs
  | .literal _ | .var _ | .global _ _ | .control _ _ => acc
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs =>
    collectWideMatchCallsList inWideArm acc xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x =>
    collectWideMatchCalls inWideArm acc x
  | .letValue _ x b | .binary _ x b =>
    collectWideMatchCalls inWideArm (collectWideMatchCalls inWideArm acc x) b
  | .matchValue x arms =>
    let acc1 := collectWideMatchCalls inWideArm acc x
    collectWideMatchCallsArms (inWideArm || arms.length ≥ 4) acc1 arms

def collectWideMatchCallsList (inWideArm : Bool) (acc : Std.HashSet String) :
    List Expr → Std.HashSet String
  | [] => acc
  | x :: xs => collectWideMatchCallsList inWideArm (collectWideMatchCalls inWideArm acc x) xs

def collectWideMatchCallsArms (inWideArm : Bool) (acc : Std.HashSet String) :
    List (Pat × Expr) → Std.HashSet String
  | [] => acc
  | (_, b) :: rest =>
    collectWideMatchCallsArms inWideArm (collectWideMatchCalls inWideArm acc b) rest

end

def collectWideMatchCallsInFns (fns : List Fn) : Std.HashSet String :=
  fns.foldl (init := {}) fun acc f => collectWideMatchCalls false acc f.body

mutual

def collectCallerMaxNodes (callerSize : Nat) (acc : Std.HashMap String Nat) :
    Expr → Std.HashMap String Nat
  | .call nm _ xs =>
    let acc' := acc.insert nm (max (acc.getD nm 0) callerSize)
    collectCallerMaxNodesList callerSize acc' xs
  | .literal _ | .var _ | .global _ _ | .control _ _ => acc
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs =>
    collectCallerMaxNodesList callerSize acc xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x =>
    collectCallerMaxNodes callerSize acc x
  | .letValue _ x b | .binary _ x b =>
    collectCallerMaxNodes callerSize (collectCallerMaxNodes callerSize acc x) b
  | .matchValue x arms =>
    collectCallerMaxNodesArms callerSize (collectCallerMaxNodes callerSize acc x) arms

def collectCallerMaxNodesList (callerSize : Nat) (acc : Std.HashMap String Nat) :
    List Expr → Std.HashMap String Nat
  | [] => acc
  | x :: xs =>
    collectCallerMaxNodesList callerSize (collectCallerMaxNodes callerSize acc x) xs

def collectCallerMaxNodesArms (callerSize : Nat) (acc : Std.HashMap String Nat) :
    List (Pat × Expr) → Std.HashMap String Nat
  | [] => acc
  | (_, b) :: rest =>
    collectCallerMaxNodesArms callerSize (collectCallerMaxNodes callerSize acc b) rest

end

mutual

/-- Sum projected AST node additions from all call sites targeting `smallJps` inside an expression. -/
private def sumSmallJpCalleeNodes (smallJps : Std.HashMap String Nat) : Expr → Nat
  | .call nm _ xs => smallJps.getD nm 0 + sumSmallJpCalleeNodesList smallJps xs
  | .literal _ | .var _ | .global _ _ | .control _ _ => 0
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => sumSmallJpCalleeNodesList smallJps xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => sumSmallJpCalleeNodes smallJps x
  | .letValue _ x b | .binary _ x b =>
    sumSmallJpCalleeNodes smallJps x + sumSmallJpCalleeNodes smallJps b
  | .matchValue x arms =>
    sumSmallJpCalleeNodes smallJps x + sumSmallJpCalleeNodesArms smallJps arms

private def sumSmallJpCalleeNodesList (smallJps : Std.HashMap String Nat) : List Expr → Nat
  | [] => 0
  | x :: xs => sumSmallJpCalleeNodes smallJps x + sumSmallJpCalleeNodesList smallJps xs

private def sumSmallJpCalleeNodesArms (smallJps : Std.HashMap String Nat) :
    List (Pat × Expr) → Nat
  | [] => 0
  | (_, b) :: rest => sumSmallJpCalleeNodes smallJps b + sumSmallJpCalleeNodesArms smallJps rest

end

mutual

/-- Count call sites targeting `smallJps` inside an expression, used to block multi-call diamond
cascades (`2^k` expansion across `inlineAndFoldOnce` rounds). -/
private def countSmallJpCalls (smallJps : Std.HashMap String Nat) : Expr → Nat
  | .call nm _ xs => (if smallJps.contains nm then 1 else 0) + countSmallJpCallsList smallJps xs
  | .literal _ | .var _ | .global _ _ | .control _ _ => 0
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => countSmallJpCallsList smallJps xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => countSmallJpCalls smallJps x
  | .letValue _ x b | .binary _ x b =>
    countSmallJpCalls smallJps x + countSmallJpCalls smallJps b
  | .matchValue x arms =>
    countSmallJpCalls smallJps x + countSmallJpCallsArms smallJps arms

private def countSmallJpCallsList (smallJps : Std.HashMap String Nat) : List Expr → Nat
  | [] => 0
  | x :: xs => countSmallJpCalls smallJps x + countSmallJpCallsList smallJps xs

private def countSmallJpCallsArms (smallJps : Std.HashMap String Nat) :
    List (Pat × Expr) → Nat
  | [] => 0
  | (_, b) :: rest => countSmallJpCalls smallJps b + countSmallJpCallsArms smallJps rest

end

/-- Compute each callee's maximum cumulative projected post-round caller AST size
(`exprNodes caller.body + sum` of ALL potentially inlined callee sites in `caller`, including both
`isInline = true` functions and unmarked `j*`/`f*` candidates), and mark any unmarked multi-call
`j*` (`cnt ≥ 2`) that itself calls any potentially inlined function (`nested ≥ 1`) above
`maxUnmarkedMultiJpFusedNodes` so multi-call diamond DAGs cannot compound exponentially across
`inlineAndFoldOnce` rounds. -/
def collectCallerMaxNodesInFns (fns : List Fn) : Std.HashMap String Nat :=
  let callCounts := countCallsInFns fns
  let wideMatchCalls := collectWideMatchCallsInFns fns
  let inlinableSz : Std.HashMap String Nat :=
    fns.foldl (init := {}) fun m f =>
      if f.typeParams.isEmpty && (f.name.startsWith "f" || f.name.startsWith "j") &&
          !Lower.hasDoubleColon f.name.toList && Lower.allDistinct (f.params.map Prod.fst) &&
          !callsAny [f.name] f.body then
        let sz := exprNodes f.body
        let cnt := callCounts.getD f.name 0
        if f.isInline && sz ≤ inlineNodeLimit 256 1536 768 callCounts f then
          m.insert f.name sz
        else if !f.isInline && !wideMatchCalls.contains f.name then
          if f.name.startsWith "j" &&
             ((cnt == 1 && sz ≤ maxUnmarkedSingleJpNodes) ||
              (cnt == 2 && sz ≤ maxUnmarkedTwoCallJpNodes) ||
              (3 ≤ cnt && cnt ≤ 4 && sz ≤ maxUnmarkedFewCallJpNodes) ||
              (5 ≤ cnt && cnt ≤ 8 && sz ≤ maxUnmarkedTinyMultiJpNodes) ||
              (9 ≤ cnt && cnt ≤ 16 && sz ≤ maxUnmarkedMicroMultiJpNodes)) then
            m.insert f.name sz
          else if f.name.startsWith "f" && f.name != "f0" &&
                  cnt == 1 && sz ≤ maxUnmarkedSingleFunNodes then
            m.insert f.name sz
          else m
        else m
      else m
  let base := fns.foldl (init := {}) fun acc f =>
    let projSz := exprNodes f.body + sumSmallJpCalleeNodes inlinableSz f.body
    collectCallerMaxNodes projSz acc f.body
  fns.foldl (init := base) fun acc f =>
    if !f.isInline && f.name.startsWith "j" && inlinableSz.contains f.name then
      let cnt := callCounts.getD f.name 0
      if cnt ≥ 2 && countSmallJpCalls inlinableSz f.body ≥ 1 then
        acc.insert f.name (maxUnmarkedMultiJpFusedNodes + 1)
      else acc
    else acc

/-- Whether an unmarked (`isInline = false`) non-recursive join point `j*` or single-call helper
`f*` (excluding root `"f0"`) is eligible for post-lowering fusion: outside wide (`≥ 4`-arm)
switches, bounded by cumulative projected caller AST size (`maxCallerNodes` from
`collectCallerMaxNodesInFns`, which enforces strict leaf-only multi-call `j*` fusion so diamond
cascades cannot compound), and sized according to call count. -/
def jpFuseEligible (callCounts maxCallerNodes : Std.HashMap String Nat)
    (wideMatchCalls : Std.HashSet String) (f : Fn) : Bool :=
  (f.name.startsWith "j" || (f.name.startsWith "f" && f.name != "f0")) &&
    !wideMatchCalls.contains f.name &&
    let sz := exprNodes f.body
    let cnt := callCounts.getD f.name 0
    let callerSz := maxCallerNodes.getD f.name 0
    if f.name.startsWith "j" then
      ((cnt == 1 && sz ≤ maxUnmarkedSingleJpNodes && callerSz ≤ maxUnmarkedJpFusedNodes) ||
       (callerSz ≤ maxUnmarkedMultiJpFusedNodes &&
         ((cnt == 2 && sz ≤ maxUnmarkedTwoCallJpNodes) ||
          (3 ≤ cnt && cnt ≤ 4 && sz ≤ maxUnmarkedFewCallJpNodes) ||
          (5 ≤ cnt && cnt ≤ 8 && sz ≤ maxUnmarkedTinyMultiJpNodes) ||
          (9 ≤ cnt && cnt ≤ 16 && sz ≤ maxUnmarkedMicroMultiJpNodes))))
    else
      cnt == 1 && sz ≤ maxUnmarkedSingleFunNodes && callerSz ≤ maxUnmarkedJpFusedNodes

/-- Build the table of small non-recursive functions eligible for pre-peephole inlining
(excluding self-recursive functions and functions larger than their size limit). Single-call
non-recursive `j*` join points and `f*` helpers that are already marked `isInline = true` get
a higher AST node cap (`maxSingleCallJpNodes` / `maxSingleCallFunNodes`) with zero code
duplication, and small unmarked (`isInline = false`) non-recursive `j*` continuations outside
wide (`≥ 4`-arm) switches also fuse (`jpFuseEligible`) so `simpExpr`, `flattenLets`, and
`Peephole.rewriteExpr` fold across the boundary before `Aiur.Inlining`. -/
def buildInlineMap (fns : List Fn) (maxInlineNodes : Nat := 256)
    (maxSingleCallJpNodes : Nat := 1536) (maxSingleCallFunNodes : Nat := 768) :
    List (String × Fn) :=
  let callCounts := countCallsInFns fns
  let maxCallerNodes := collectCallerMaxNodesInFns fns
  let wideMatchCalls := collectWideMatchCallsInFns fns
  fns.filterMap fun f =>
    -- Only inline lowered user functions (`f*`, `j*`), never arithmetic helpers like
    -- `u32_of_field` (whose constant calls are matched directly by `Peephole.rewriteExpr`).
    if (f.isInline || jpFuseEligible callCounts maxCallerNodes wideMatchCalls f) && f.typeParams.isEmpty &&
        (f.name.startsWith "f" || f.name.startsWith "j") &&
        !Lower.hasDoubleColon f.name.toList &&
        Lower.allDistinct (f.params.map Prod.fst) &&
        !callsAny [f.name] f.body &&
        exprNodes f.body ≤ inlineNodeLimit maxInlineNodes maxSingleCallJpNodes maxSingleCallFunNodes callCounts f then
      some (f.name, f)
    else none

#guard
  let jSeq : Fn :=
    { name := "j7_34", params := [("x", .field)], result := .field, isInline := false
      body := .binary .add (.var "x") (.literal 1) }
  let jCold : Fn :=
    { name := "j9_0", params := [("x", .field)], result := .field, isInline := false
      body := .binary .add (.var "x") (.literal 2) }
  let jRec : Fn :=
    { name := "j10_0", params := [("x", .field)], result := .field, isInline := false
      body := .call "j10_0" (some []) [.var "x"] }
  let caller : Fn :=
    { name := "f7", params := [("x", .field)], result := .field, isInline := false
      body := .matchValue (.var "x")
        [ (.literal 0, .call "j7_34" (some []) [.var "x"])
        , (.wildcard, .matchValue (.var "x")
            [ (.literal 1, .call "j9_0" (some []) [.var "x"])
            , (.literal 2, .call "j10_0" (some []) [.var "x"])
            , (.literal 3, .literal 3)
            , (.wildcard, .literal 0) ]) ] }
  let imap := buildInlineMap [caller, jSeq, jCold, jRec]
  let names := imap.map Prod.fst
  names.contains "j7_34" && !names.contains "j9_0" && !names.contains "j10_0" && !names.contains "f7"

-- Regression guard: a 6-stage 2-call diamond DAG (`j0 → 2× j1 → ... → 2× j6`) must NOT
-- compound exponentially (`2^6`) under `optimizeFns`.
#guard
  let mkStage (nm next : String) : Fn :=
    { name := nm, params := [("x", .field)], result := .field, isInline := false
      body := .matchValue (.var "x")
        [ (.literal 0, .call next (some []) [.binary .add (.var "x") (.literal 1)])
        , (.wildcard, .call next (some []) [.binary .add (.var "x") (.literal 2)]) ] }
  let jLeaf : Fn :=
    { name := "j692_6", params := [("x", .field)], result := .field, isInline := false
      body := .binary .add (.var "x") (.literal 7) }
  let diamond : List Fn :=
    [ mkStage "j692_0" "j692_1", mkStage "j692_1" "j692_2", mkStage "j692_2" "j692_3"
    , mkStage "j692_3" "j692_4", mkStage "j692_4" "j692_5", mkStage "j692_5" "j692_6", jLeaf ]
  let imap := buildInlineMap diamond
  let names := imap.map Prod.fst
  -- Only the bottom leaf (`j692_6`) is eligible in round 1; branching diamond stages stay outlined.
  names == ["j692_6"]

/-- One round of inlining + known-constructor folding across `fns`. -/
def inlineAndFoldOnce (fns : List Fn) (counter : Nat) : List Fn × Nat :=
  let imap := buildInlineMap fns
  if imap.isEmpty then
    (fns.map fun f => { f with body := simpExpr 16 [] [] [] f.body }, counter)
  else
    let (fns', counter') := fns.foldl (init := ([], counter)) fun (acc, c) f =>
      -- Avoid mutually recursive expansion by excluding `f.name` from its own inline map.
      let imapHere := imap.filter fun p => p.1 != f.name
      let (inlined, c') := (inlineCallsM imapHere f.body).run c
      let folded := simpExpr 32 [] [] [] inlined
      (acc ++ [{ f with body := folded }], c')
    (fns', counter')

mutual

/-- Flatten nested `let p := (let p1 := rhs1; body1); body` into flat ANF
`let p1 := rhs1; let p := body1; body` (when `p1` is alpha-fresh wrt `body`),
exposing cross-callee ANF chains like `let x := UInt32::xor b c; let s1 := u32_shr x 12; ...`
to `Peephole.rewriteExpr`! -/
def flattenLets (fuel : Nat) : Expr → Expr
  | .letValue p (.letValue p1 rhs1 body1) body =>
    match fuel with
    | 0 => .letValue p (flattenLets 0 (.letValue p1 rhs1 body1)) (flattenLets 0 body)
    | fuel' + 1 =>
      let bs1 := patBoundVars p1
      if bs1.all fun v => !hasFreeVar v body then
        flattenLets fuel' (.letValue p1 rhs1 (.letValue p body1 body))
      else
        .letValue p (flattenLets (fuel' + 1) (.letValue p1 rhs1 body1)) (flattenLets (fuel' + 1) body)
  | .letValue p x b => .letValue p (flattenLets fuel x) (flattenLets fuel b)
  | .matchValue x arms => .matchValue (flattenLets fuel x) (flattenLetsArms fuel arms)
  | .tuple xs => .tuple (flattenLetsList fuel xs)
  | .array xs => .array (flattenLetsList fuel xs)
  | .construct ty targs nm xs => .construct ty targs nm (flattenLetsList fuel xs)
  | .constructAs ty targs nm xs => .constructAs ty targs nm (flattenLetsList fuel xs)
  | .record ty fs => .record ty (flattenLetsList fuel fs)
  | .update ty fs => .update ty (flattenLetsList fuel fs)
  | .builtin op xs => .builtin op (flattenLetsList fuel xs)
  | .call nm targs xs => .call nm targs (flattenLetsList fuel xs)
  | .repeat x n => .repeat (flattenLets fuel x) n
  | .index x i => .index (flattenLets fuel x) i
  | .slice x a b => .slice (flattenLets fuel x) a b
  | .member x f => .member (flattenLets fuel x) f
  | .project x i => .project (flattenLets fuel x) i
  | .store x => .store (flattenLets fuel x)
  | .load x => .load (flattenLets fuel x)
  | .hint ty x ch => .hint ty (flattenLets fuel x) ch
  | .neg x => .neg (flattenLets fuel x)
  | .binary op x y => .binary op (flattenLets fuel x) (flattenLets fuel y)
  | e => e
termination_by e => (fuel, sizeOf e)

def flattenLetsList (fuel : Nat) : List Expr → List Expr
  | [] => []
  | x :: xs => flattenLets fuel x :: flattenLetsList fuel xs
termination_by xs => (fuel, sizeOf xs)

def flattenLetsArms (fuel : Nat) : List (Pat × Expr) → List (Pat × Expr)
  | [] => []
  | (p, b) :: rest => (p, flattenLets fuel b) :: flattenLetsArms fuel rest
termination_by arms => (fuel, sizeOf arms)

end

mutual

/-- Post-peephole constant folding: replaces `u32_of_field(lit n)` (`n < 2^56`) with direct
`UInt32::from_fields [m%256, (m/256)%256, (m/65536)%256, (m/16777216)%256]` (where `m = n % 2^32`),
eliminating `bytes_le` hints, top-byte assertions, and recomposition constraints on constant `UInt32`s
(e.g. BLAKE3 IV words and zero-padded block words). -/
def foldConstU32OfField : Expr → Expr
  | .call nm targs xs =>
    match nm, targs, xs with
    | "u32_of_field", some [], [.literal n] =>
      if n < Lower.natLimit then
        let m := n % 4294967296
        .call "UInt32::from_fields" (some [])
          [.array [.literal (m % 256), .literal ((m / 256) % 256),
                   .literal ((m / 65536) % 256), .literal ((m / 16777216) % 256)]]
      else
        .call nm targs (foldConstU32OfFieldList xs)
    | _, _, _ => .call nm targs (foldConstU32OfFieldList xs)
  | .tuple xs => .tuple (foldConstU32OfFieldList xs)
  | .array xs => .array (foldConstU32OfFieldList xs)
  | .construct ty targs nm xs => .construct ty targs nm (foldConstU32OfFieldList xs)
  | .constructAs ty targs nm xs => .constructAs ty targs nm (foldConstU32OfFieldList xs)
  | .record ty fs => .record ty (foldConstU32OfFieldList fs)
  | .update ty fs => .update ty (foldConstU32OfFieldList fs)
  | .builtin op xs => .builtin op (foldConstU32OfFieldList xs)
  | .repeat x n => .repeat (foldConstU32OfField x) n
  | .index x i => .index (foldConstU32OfField x) i
  | .slice x a b => .slice (foldConstU32OfField x) a b
  | .member x f => .member (foldConstU32OfField x) f
  | .project x i => .project (foldConstU32OfField x) i
  | .store x => .store (foldConstU32OfField x)
  | .load x => .load (foldConstU32OfField x)
  | .hint ty x ch => .hint ty (foldConstU32OfField x) ch
  | .neg x => .neg (foldConstU32OfField x)
  | .binary op x y => .binary op (foldConstU32OfField x) (foldConstU32OfField y)
  | .letValue p x b => .letValue p (foldConstU32OfField x) (foldConstU32OfField b)
  | .matchValue x arms => .matchValue (foldConstU32OfField x) (foldConstU32OfFieldArms arms)
  | e => e

def foldConstU32OfFieldList : List Expr → List Expr
  | [] => []
  | x :: xs => foldConstU32OfField x :: foldConstU32OfFieldList xs

def foldConstU32OfFieldArms : List (Pat × Expr) → List (Pat × Expr)
  | [] => []
  | (p, b) :: rest => (p, foldConstU32OfField b) :: foldConstU32OfFieldArms rest

end

/-- Full pre-peephole inline + known-constructor fold + ANF let-flatten + `Peephole.rewriteExpr`
+ post-peephole constant `u32_of_field` fold pass. -/
def optimizeFns (fns : List Fn) : List Fn :=
  let (r1, c1) := inlineAndFoldOnce fns 0
  let (r2, c2) := inlineAndFoldOnce r1 c1
  let (r3, _) := inlineAndFoldOnce r2 c2
  r3.map fun f =>
    let flat := flattenLets 4096 (simpExpr 32 [] [] [] f.body)
    { f with body := foldConstU32OfField (rewriteExpr (simpExpr 32 [] [] [] flat)) }

mutual

private def collectCalledNames (acc : Std.HashSet String) : Expr → Std.HashSet String
  | .call nm _ xs => collectCalledNamesList (acc.insert nm) xs
  | .literal _ | .var _ | .global _ _ | .control _ _ => acc
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => collectCalledNamesList acc xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => collectCalledNames acc x
  | .letValue _ x b | .binary _ x b => collectCalledNames (collectCalledNames acc x) b
  | .matchValue x arms => collectCalledNamesArms (collectCalledNames acc x) arms

private def collectCalledNamesList (acc : Std.HashSet String) : List Expr → Std.HashSet String
  | [] => acc
  | x :: xs => collectCalledNamesList (collectCalledNames acc x) xs

private def collectCalledNamesArms (acc : Std.HashSet String) : List (Pat × Expr) → Std.HashSet String
  | [] => acc
  | (_, b) :: rest => collectCalledNamesArms (collectCalledNames acc b) rest

end

/-- Keep only functions transitively reachable from `roots` (plus `roots` themselves).
Linear-time `O(F + |AST|)` BFS via `HashMap`/`HashSet`; eliminates dead inlined helpers
(`f2`..`f8`, `u32_shr`, `u32_shl`, `divmod_56`, etc.) after `InlineFuse` + `Peephole`. -/
def pruneUnreachable (roots : List String) (fns : List Fn) : List Fn :=
  let fnMap : Std.HashMap String Fn :=
    fns.foldl (init := {}) fun m f => if m.contains f.name then m else m.insert f.name f
  let rec go (fuel : Nat) (visited : Std.HashSet String) (work : List String) : Std.HashSet String :=
    match fuel, work with
    | 0, _ | _, [] => visited
    | fuel' + 1, nm :: rest =>
      match fnMap[nm]? with
      | none => go fuel' visited rest
      | some f =>
        let calls := collectCalledNames {} f.body
        let (visited', rest') := calls.fold (init := (visited, rest)) fun (vis, w) g =>
          if vis.contains g || !fnMap.contains g then (vis, w) else (vis.insert g, g :: w)
        go fuel' visited' rest'
  let initVisited : Std.HashSet String := roots.foldl (init := {}) fun s r => s.insert r
  let reachable := go (fns.length * 2 + roots.length + 4) initVisited roots
  fns.filter fun f => reachable.contains f.name

/-! ## Plainness Preservation Proofs (Zero `sorry`) -/

private theorem isPlainExpr_bindParams (pfx : String) (args : List (String × Expr)) (body : Expr)
    (hargs : ∀ p ∈ args, isPlainExpr p.2 = true) (hbody : isPlainExpr body = true) :
    isPlainExpr (bindParams pfx args body) = true := by
  induction args with
  | nil => exact hbody
  | cons hd tl ih =>
    simp only [bindParams, isPlainExpr, Bool.and_eq_true]
    exact ⟨hargs hd List.mem_cons_self, ih fun p hp => hargs p (List.mem_cons_of_mem _ hp)⟩

mutual

theorem isPlainExpr_prefixExpr (pfx : String) (scope : List String) :
    ∀ e, isPlainExpr (prefixExpr pfx scope e) = isPlainExpr e
  | .var x => by simp [prefixExpr]; split <;> rfl
  | .literal _ | .global _ _ | .control _ _ => rfl
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs =>
    isPlainList_prefixExprList pfx scope xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x =>
    isPlainExpr_prefixExpr pfx scope x
  | .binary _ x y => by
    simp only [prefixExpr, isPlainExpr,
      isPlainExpr_prefixExpr pfx scope x, isPlainExpr_prefixExpr pfx scope y]
  | .letValue p x b => by
    simp only [prefixExpr, isPlainExpr,
      isPlainExpr_prefixExpr pfx scope x, isPlainExpr_prefixExpr pfx (patBoundVars p ++ scope) b]
  | .matchValue x arms => by
    simp only [prefixExpr, isPlainExpr,
      isPlainExpr_prefixExpr pfx scope x, isPlainArms_prefixArms pfx scope arms]

theorem isPlainList_prefixExprList (pfx : String) (scope : List String) :
    ∀ xs, isPlainList (prefixExprList pfx scope xs) = isPlainList xs
  | [] => rfl
  | x :: xs => by
    simp only [prefixExprList, isPlainList,
      isPlainExpr_prefixExpr pfx scope x, isPlainList_prefixExprList pfx scope xs]

theorem isPlainArms_prefixArms (pfx : String) (scope : List String) :
    ∀ arms, isPlainArms (prefixArms pfx scope arms) = isPlainArms arms
  | [] => rfl
  | (p, b) :: rest => by
    simp only [prefixArms, isPlainArms,
      isPlainExpr_prefixExpr pfx (patBoundVars p ++ scope) b,
      isPlainArms_prefixArms pfx scope rest]

end

mutual

theorem isPlainExpr_foldConstU32OfField :
    ∀ e, isPlainExpr (foldConstU32OfField e) = isPlainExpr e
  | .call nm targs xs => by
    simp only [foldConstU32OfField]
    split
    · split
      · rfl
      · exact isPlainList_foldConstU32OfFieldList _
    · exact isPlainList_foldConstU32OfFieldList xs
  | .literal _ | .var _ | .global _ _ | .control _ _ => rfl
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs =>
    isPlainList_foldConstU32OfFieldList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x =>
    isPlainExpr_foldConstU32OfField x
  | .binary _ x y => by
    simp only [foldConstU32OfField, isPlainExpr,
      isPlainExpr_foldConstU32OfField x, isPlainExpr_foldConstU32OfField y]
  | .letValue p x b => by
    simp only [foldConstU32OfField, isPlainExpr,
      isPlainExpr_foldConstU32OfField x, isPlainExpr_foldConstU32OfField b]
  | .matchValue x arms => by
    simp only [foldConstU32OfField, isPlainExpr,
      isPlainExpr_foldConstU32OfField x, isPlainArms_foldConstU32OfFieldArms arms]

theorem isPlainList_foldConstU32OfFieldList :
    ∀ xs, isPlainList (foldConstU32OfFieldList xs) = isPlainList xs
  | [] => rfl
  | x :: xs => by
    simp only [foldConstU32OfFieldList, isPlainList,
      isPlainExpr_foldConstU32OfField x, isPlainList_foldConstU32OfFieldList xs]

theorem isPlainArms_foldConstU32OfFieldArms :
    ∀ arms, isPlainArms (foldConstU32OfFieldArms arms) = isPlainArms arms
  | [] => rfl
  | (_, b) :: rest => by
    simp only [foldConstU32OfFieldArms, isPlainArms,
      isPlainExpr_foldConstU32OfField b, isPlainArms_foldConstU32OfFieldArms rest]

end

end IxCC.AiurBackend.InlineFuse
