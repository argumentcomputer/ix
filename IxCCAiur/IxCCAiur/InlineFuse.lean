import IxCCAiur.PeepholeDefs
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

/-- Maximum AST node size for post-lowering fusion of a profiled hot lockstep
single-call join point `j<fid>_<n>` (`≥ 40%` of parent `Prog::f<fid>` rows, `≥ 20k` rows). -/
def maxHotSingleJpNodes : Nat := 1280

/-- Maximum AST node size for post-lowering fusion of a profiled hot lockstep
two-call join point `j<fid>_<n>`. -/
def maxHotTwoCallJpNodes : Nat := 512

/-- Upper bound on cumulative projected caller AST size when fusing a profiled hot lockstep
join point `j<fid>_<n>` (`maxHotJpFusedNodes = 2600`, well below Protocol v6's `u16` wire limit). -/
def maxHotJpFusedNodes : Nat := 2600

/-- Extract the parent function ID string `<fid>` from a lifted join-point name `"j<fid>_<n>"`. -/
def jpParentFid? (nm : String) : Option String :=
  if !nm.startsWith "j" then none
  else
    match ((nm.drop 1).toString).splitOn "_" with
    | fid :: _ :: _ => if fid.isEmpty then none else some fid
    | _ => none

/-- True iff `fnName` is a profiled hot/warm lockstep join point `j<fid>_<n>`:
- hot parent tier: `≥ 20,000` rows and taken on `≥ 40%` of parent `Prog::f<fid>` rows,
- warm parent tier: `≥ 8,000` rows and taken on `≥ 75%` of parent `Prog::f<fid>` rows, or
- caller-relative lockstep tier: unique caller `cNm` (when `singleCallers` is supplied),
  `≥ 40,000` rows and taken on `≥ 80%` of `Prog::<cNm>` rows. -/
def isHotLockstepJp (profileRows : Std.HashMap String Nat) (fnName : String)
    (singleCallers : Std.HashMap String String := {}) : Bool :=
  if profileRows.isEmpty then false
  else
    let parentHit :=
      match jpParentFid? fnName with
      | none => false
      | some parentFid =>
        let jRows := profileRows.getD ("Prog::" ++ fnName) 0
        let pRows := profileRows.getD ("Prog::f" ++ parentFid) 0
        decide (pRows > 0) &&
          ((decide (jRows ≥ 20000) && decide (jRows * 10 ≥ pRows * 4)) ||
           (decide (jRows ≥ 8000) && decide (jRows * 4 ≥ pRows * 3)))
    if parentHit then true
    else
      match singleCallers[fnName]? with
      | none => false
      | some cNm =>
        let jRows := profileRows.getD ("Prog::" ++ fnName) 0
        let cRows := profileRows.getD ("Prog::" ++ cNm) 0
        decide (cRows > 0) && decide (jRows ≥ 40000) && decide (jRows * 10 ≥ cRows * 8)

/-- Maximum AST node size for post-lowering fusion of a profiled single-call cold join point
`j<fid>_<n>` whose parent `Prog::f<fid>` and unique live caller are both cold (`< 65,536`
total profiled rows). -/
def maxColdSingleJpNodes : Nat := 256

/-- Upper bound on cumulative projected caller AST size when fusing a profiled cold single-call
join point into a cold caller. -/
def maxColdJpFusedNodes : Nat := 1400

/-- True iff `fnName` is a profiled single-call cold join point `j<fid>_<n>` whose parent
`Prog::f<fid>` and unique live caller `Prog::<cNm>` are both cold (`< 65,536` total profiled
rows, i.e. `< 4,096` rows/shard on a 16-shard profile). Fusing such cold join points into
their cold callers eliminates per-chip selectors, call/receive lookups, and private enable
columns with zero hot-path bloat. -/
def isColdParentJp (profileRows : Std.HashMap String Nat) (fnName : String)
    (singleCallers : Std.HashMap String String := {}) : Bool :=
  if profileRows.isEmpty then false
  else
    match jpParentFid? fnName, singleCallers[fnName]? with
    | some parentFid, some cNm =>
      let parentKey := "Prog::f" ++ parentFid
      if !(profileRows.contains parentKey || profileRows.size ≥ 32) then false
      else
        let pRows := profileRows.getD parentKey 0
        let cRows := profileRows.getD ("Prog::" ++ cNm) 0
        let jRows := profileRows.getD ("Prog::" ++ fnName) 0
        decide (pRows < 65536) && decide (cRows < 65536) && decide (jRows < 65536)
    | _, _ => false

/-- Maximum AST node size for an unmarked branch-free library-intrinsic wrapper `f*`
(e.g. `pack16BytesMod`, `compress64Words32`, `digestWordsEq`) inlined directly into callers. -/
def maxLibWrapperNodes : Nat := 320

/-- Upper bound on caller AST size when inlining a branch-free library-intrinsic wrapper. -/
def maxLibWrapperFusedNodes : Nat := 8192

/-- True iff `fnName` is a profiled cold join point `j<fid>_<n>` explicitly present in
`profileRows` and taken on `< 5%` of hot parent `Prog::f<fid>` rows (`pRows ≥ 400,000` with
`sz > 64 || hasMatch`, or `pRows ≥ 1,000,000` with `sz > 32 || (hasMatch && sz > 16)`),
whose body should stay outlined instead of bloating the hot parent chip. Absent entries
(already fused in Pass 1) return `false`. -/
def isColdOutlinedJp (profileRows : Std.HashMap String Nat) (fnName : String) (sz : Nat)
    (hasMatch : Bool := false) : Bool :=
  if profileRows.isEmpty || sz ≤ 16 || (!hasMatch && sz ≤ 32) then false
  else
    match jpParentFid? fnName with
    | none => false
    | some parentFid =>
      match profileRows.get? ("Prog::" ++ fnName), profileRows.get? ("Prog::f" ++ parentFid) with
      | some jRows, some pRows =>
        decide (jRows * 20 < pRows) &&
          (decide (pRows ≥ 1000000) ||
           (decide (pRows ≥ 400000) && (decide (sz > 64) || hasMatch)))
      | _, _ => false

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive single-call join point `j*` outside wide (`≥ 4`-arm) switch arm tail-calls. -/
def maxUnmarkedSingleJpNodes : Nat := 320

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive two-call join point `j*` outside wide (`≥ 4`-arm) switch arm tail-calls. -/
def maxUnmarkedTwoCallJpNodes : Nat := 192

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive 3–4-call join point `j*` outside wide (`≥ 4`-arm) switch arm tail-calls. -/
def maxUnmarkedFewCallJpNodes : Nat := 144

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive 5–8-call join point `j*` outside wide (`≥ 4`-arm) switch arm tail-calls. -/
def maxUnmarkedTinyMultiJpNodes : Nat := 96

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive 9–16-call join point `j*` outside wide (`≥ 4`-arm) switch arm tail-calls. -/
def maxUnmarkedMicroMultiJpNodes : Nat := 64

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive `≥ 17`-call constant/error leaf join point `j*` outside wide (`≥ 4`-arm) switch arm tail-calls. -/
def maxUnmarkedManyMultiJpNodes : Nat := 48

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive single-call `f*` helper (excluding root `"f0"`, `*_slow`, and `*_fallback`)
outside wide (`≥ 4`-arm) switch arm tail-calls. -/
def maxUnmarkedSingleFunNodes : Nat := 128

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive two-call `f*` helper (excluding root `"f0"`, `*_slow`, and `*_fallback`)
outside wide (`≥ 4`-arm) switch arm tail-calls. -/
def maxUnmarkedTwoCallFunNodes : Nat := 144

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive 3–4-call `f*` helper (excluding root `"f0"`, `*_slow`, and `*_fallback`)
outside wide (`≥ 4`-arm) switch arm tail-calls. -/
def maxUnmarkedFewCallFunNodes : Nat := 96

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive 5–8-call `f*` helper (excluding root `"f0"`, `*_slow`, and `*_fallback`)
outside wide (`≥ 4`-arm) switch arm tail-calls. -/
def maxUnmarkedTinyMultiFunNodes : Nat := 64

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive 9–16-call `f*` helper (excluding root `"f0"`, `*_slow`, and `*_fallback`)
outside wide (`≥ 4`-arm) switch arm tail-calls. -/
def maxUnmarkedMicroMultiFunNodes : Nat := 48

/-- Maximum AST node size for post-lowering fusion of an unmarked (`isInline = false`)
non-recursive `≥ 17`-call tiny `f*` helper (excluding root `"f0"`, `*_slow`, and `*_fallback`)
outside wide (`≥ 4`-arm) switch arm tail-calls. -/
def maxUnmarkedManyMultiFunNodes : Nat := 32

/-- Upper bound on cumulative projected caller AST size (`exprNodes caller.body + sum` of all
inlinable callee sites in that caller) when fusing an unmarked single-call `j*` or `f*`. -/
def maxUnmarkedJpFusedNodes : Nat := 1024

/-- Upper bound on cumulative projected caller AST size when fusing an unmarked multi-call
`j*` or `f*` (`cnt ≥ 2`), preventing both fan-out accumulation and `stark-key` v6 `u16`
wire overflow. -/
def maxUnmarkedMultiJpFusedNodes : Nat := 896

/-- Whether an unmarked `f*` function name is eligible for post-lowering fusion:
excludes root `"f0"` and outlined slow/fallback paths (`*_slow`, `*_fallback`) so
`@[circuit_ptr_eq]` and arithmetic slow-path isolation stay intact. -/
def unmarkedFunCandidateName (nm : String) : Bool :=
  nm.startsWith "f" && nm != "f0" &&
    !nm.endsWith "_slow" && !nm.endsWith "_fallback"

mutual

/-- Collect function names called directly as an arm tail-call of a wide (`≥ 4`-arm)
`matchValue` so post-lowering join-point fusion preserves `SplitFastpath` outlining of cold
switch arms without banning nested sequential `let` / 2-arm `Option`/`Bool` join points that
happen to sit deeper inside a wide match body. -/
def collectWideMatchCalls (inWideArm : Bool) (acc : Std.HashSet String) :
    Expr → Std.HashSet String
  | .call nm _ xs =>
    let acc' := if inWideArm then acc.insert nm else acc
    collectWideMatchCallsList false acc' xs
  | .literal _ | .var _ | .global _ _ | .control _ _ => acc
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs =>
    collectWideMatchCallsList false acc xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x =>
    collectWideMatchCalls false acc x
  | .letValue _ x b | .binary _ x b =>
    collectWideMatchCalls false (collectWideMatchCalls false acc x) b
  | .matchValue x arms =>
    let acc1 := collectWideMatchCalls false acc x
    collectWideMatchCallsArms (arms.length ≥ 4) acc1 arms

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

/-- Check whether an expression contains any `matchValue` (branch/case dispatch). -/
def exprHasMatch : Expr → Bool
  | .matchValue _ _ => true
  | .literal _ | .var _ | .global _ _ | .control _ _ => false
  | .call _ _ xs | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => exprHasMatchList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => exprHasMatch x
  | .letValue _ x b | .binary _ x b => exprHasMatch x || exprHasMatch b

def exprHasMatchList : List Expr → Bool
  | [] => false
  | x :: xs => exprHasMatch x || exprHasMatchList xs
end

mutual

/-- Check whether an expression contains a wide (`≥ minArms`-arm) `matchValue` (such as
22-arm `derivedTag`/`derivedArg` or 108-arm `Role.toIdx`), so unmarked `circuit_noinline`
enum dispatchers are never fused back into hot callers. -/
def exprHasWideMatch (minArms : Nat) : Expr → Bool
  | .matchValue x arms =>
    arms.length ≥ minArms || exprHasWideMatch minArms x || exprHasWideMatchArms minArms arms
  | .literal _ | .var _ | .global _ _ | .control _ _ => false
  | .call _ _ xs | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => exprHasWideMatchList minArms xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => exprHasWideMatch minArms x
  | .letValue _ x b | .binary _ x b => exprHasWideMatch minArms x || exprHasWideMatch minArms b

def exprHasWideMatchList (minArms : Nat) : List Expr → Bool
  | [] => false
  | x :: xs => exprHasWideMatch minArms x || exprHasWideMatchList minArms xs

def exprHasWideMatchArms (minArms : Nat) : List (Pat × Expr) → Bool
  | [] => false
  | (_, b) :: rest => exprHasWideMatch minArms b || exprHasWideMatchArms minArms rest
end

/-- Extract the callee name if `e` is a function/join-point tail call (`j*` or `f*`),
peeling any leading `letValue` field-extraction bindings emitted by `TypedLower`. -/
def tailSwitchCall? : Expr → Option String
  | .call nm _ _ => if nm.startsWith "j" || nm.startsWith "f" then some nm else none
  | .letValue _ _ b => tailSwitchCall? b
  | _ => none

/-- Effective AST size of a switch arm body: if the arm tail-calls a lifted `j*`/`f*`,
use that callee's AST size from `szMap`, otherwise `exprNodes b`. -/
private def armEffectiveNodes (szMap : Std.HashMap String Nat) (b : Expr) : Nat :=
  match tailSwitchCall? b with
  | some nm => szMap.getD nm (exprNodes b)
  | none => exprNodes b

mutual

/-- Collect heavy or branching outlined switch-arm callees (`j*` or `f*`, size `> 24` AST
nodes or containing a `matchValue`) called in tail position (through any leading `letValue`
field bindings) of `≥ minArms`-arm `matchValue` dispatchers (`minArms = 3` inside `j*`
cold dispatchers, `minArms = 4` inside `f*` dispatchers), plus cold 2-arm fast/slow split
`j*` arms (e.g. `inferAppSpineFinal`'s `none => whnfFinal`, `whnfCoreFinal`'s `some h =>
iotaRecFinal` and `if Nat.blt k depth`), preserving `SplitFastpath` outlining while still
allowing PGO hot lockstep `j*` continuations (`isHotLockstepJp`) to fuse back into hot parents. -/
def collectMediumSwitchJpCalls (minArms : Nat) (szMap : Std.HashMap String Nat)
    (hasMatchMap : Std.HashMap String Bool) (profileRows : Std.HashMap String Nat)
    (singleCallers : Std.HashMap String String)
    (acc : Std.HashSet String) : Expr → Std.HashSet String
  | .call _ _ xs | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs =>
    collectMediumSwitchJpCallsList minArms szMap hasMatchMap profileRows singleCallers acc xs
  | .literal _ | .var _ | .global _ _ | .control _ _ => acc
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x =>
    collectMediumSwitchJpCalls minArms szMap hasMatchMap profileRows singleCallers acc x
  | .letValue _ x b | .binary _ x b =>
    collectMediumSwitchJpCalls minArms szMap hasMatchMap profileRows singleCallers
      (collectMediumSwitchJpCalls minArms szMap hasMatchMap profileRows singleCallers acc x) b
  | .matchValue x arms =>
    let acc1 := collectMediumSwitchJpCalls minArms szMap hasMatchMap profileRows singleCallers acc x
    let acc2 :=
      if arms.length ≥ minArms then
        arms.foldl (init := acc1) fun s (_, b) =>
          match tailSwitchCall? b with
          | some nm =>
            if !isHotLockstepJp profileRows nm singleCallers &&
                !isColdParentJp profileRows nm singleCallers &&
                (szMap.getD nm 0 > 24 || hasMatchMap.getD nm false) then s.insert nm else s
          | none => s
      else
        match arms with
        | [(_, b0), (_, b1)] =>
          let protectArm (s : Std.HashSet String) (arm other : Expr) : Std.HashSet String :=
            match tailSwitchCall? arm with
            | some nm =>
              if nm.startsWith "j" && !isHotLockstepJp profileRows nm singleCallers &&
                  !isColdParentJp profileRows nm singleCallers then
                let sz := szMap.getD nm 0
                let hm := hasMatchMap.getD nm false
                let otherSz := armEffectiveNodes szMap other
                if profileRows.isEmpty then
                  if otherSz ≥ 40 && sz ≥ 80 && hm then s.insert nm else s
                else
                  let pRows := match jpParentFid? nm with
                    | some fid => profileRows.getD ("Prog::f" ++ fid) 0
                    | none => 0
                  let heavyTwoArm := (otherSz ≥ 12 && hm) || (otherSz ≥ 24 && sz > 48) || (sz > 120 && hm)
                  if pRows ≥ 500000 && heavyTwoArm then s.insert nm else s
              else s
            | none => s
          protectArm (protectArm acc1 b0 b1) b1 b0
        | _ => acc1
    collectMediumSwitchJpCallsArms minArms szMap hasMatchMap profileRows singleCallers acc2 arms

def collectMediumSwitchJpCallsList (minArms : Nat) (szMap : Std.HashMap String Nat)
    (hasMatchMap : Std.HashMap String Bool) (profileRows : Std.HashMap String Nat)
    (singleCallers : Std.HashMap String String)
    (acc : Std.HashSet String) : List Expr → Std.HashSet String
  | [] => acc
  | x :: xs =>
    collectMediumSwitchJpCallsList minArms szMap hasMatchMap profileRows singleCallers
      (collectMediumSwitchJpCalls minArms szMap hasMatchMap profileRows singleCallers acc x) xs

def collectMediumSwitchJpCallsArms (minArms : Nat) (szMap : Std.HashMap String Nat)
    (hasMatchMap : Std.HashMap String Bool) (profileRows : Std.HashMap String Nat)
    (singleCallers : Std.HashMap String String)
    (acc : Std.HashSet String) : List (Pat × Expr) → Std.HashSet String
  | [] => acc
  | (_, b) :: rest =>
    collectMediumSwitchJpCallsArms minArms szMap hasMatchMap profileRows singleCallers
      (collectMediumSwitchJpCalls minArms szMap hasMatchMap profileRows singleCallers acc b) rest

end

def collectMediumSwitchJpCallsInFns (szMap : Std.HashMap String Nat)
    (hasMatchMap : Std.HashMap String Bool) (fns : List Fn)
    (profileRows : Std.HashMap String Nat := {})
    (singleCallers : Std.HashMap String String := {}) :
    Std.HashSet String :=
  fns.foldl (init := {}) fun acc f =>
    let minArms := if f.name.startsWith "j" then 3 else 4
    collectMediumSwitchJpCalls minArms szMap hasMatchMap profileRows singleCallers acc f.body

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

/-- Filter out already-dead functions before measuring call counts and caller sizes in rounds 2–3
of `optimizeFns` (since `inlineAndFoldOnce` retains function entries until `pruneUnreachable`).
When the program entry `"f0"` is present, compute the exact live set reachable from `"f0"` (and
any non-`f*`/`j*` entry helpers); for small synthetic unit tests without `"f0"`, keep `fns` as-is. -/
private def liveCallersInFns (fns : List Fn) : List Fn :=
  if fns.any fun f => f.name == "f0" then
    let roots := fns.filterMap fun f =>
      if f.name == "f0" || !(f.name.startsWith "j" || f.name.startsWith "f") then some f.name else none
    pruneUnreachable roots fns
  else
    fns

/-- Whether `target` can reach itself in `≥ 1` call hops in the live call graph `adj`
(detecting mutually recursive `circuit_noinline` helpers such as `parseWExprWarmFuel` or
`annotateWExprSlot{App,Binder}Fuel` so post-lowering fusion never collapses mutual cycles). -/
private def reachesSelf (adj : Std.HashMap String (List String)) (fuel : Nat) (target : String) : Bool :=
  let rec go (n : Nat) (visited : Std.HashSet String) (work : List String) : Bool :=
    match n, work with
    | 0, _ | _, [] => false
    | n' + 1, nm :: rest =>
      if nm == target then true
      else if visited.contains nm then go n' visited rest
      else
        let next := adj.getD nm []
        go n' (visited.insert nm) (next ++ rest)
  go fuel {} (adj.getD target [])

/-- True iff `f` is an unmarked user wrapper `f*` (at most 2-arm `Option`/`Bool` matches) whose
only calls are qualified library primitives (`BytesPrim::*`, `IxCodec::*`, `Blake3::*`,
`KernelPrim::*`), such as `pack16BytesMod` or `compress64Words32`, so inlining it removes pure
adapter rows and lets peephole simplification cancel intermediate struct packing/unpacking. -/
def isPureLibWrapper (f : Fn) : Bool :=
  unmarkedFunCandidateName f.name &&
  !exprHasWideMatch 3 f.body &&
  exprNodes f.body ≤ maxLibWrapperNodes &&
  let callees := (collectCalledNames {} f.body).toList
  !callees.isEmpty && callees.all (fun nm => Lower.hasDoubleColon nm.toList)

def inlineNodeLimit (maxInlineNodes maxSingleCallJpNodes maxSingleCallFunNodes : Nat)
    (callCounts : Std.HashMap String Nat) (f : Fn)
    (profileRows : Std.HashMap String Nat := {}) : Nat :=
  let cnt := callCounts.getD f.name 0
  if cnt == 1 then
    if f.name.startsWith "j" then max maxInlineNodes maxSingleCallJpNodes
    else if f.name.startsWith "f" then max maxInlineNodes maxSingleCallFunNodes
    else maxInlineNodes
  else if cnt == 2 && isHotLockstepJp profileRows f.name then
    max maxInlineNodes maxHotTwoCallJpNodes
  else if isPureLibWrapper f then
    max maxInlineNodes maxLibWrapperNodes
  else maxInlineNodes

/-- Map each single-call (`cnt == 1`) function/join point to its unique live caller name. -/
def collectSingleCallers (live : List Fn) (callCounts : Std.HashMap String Nat) :
    Std.HashMap String String :=
  live.foldl (init := {}) fun acc caller =>
    (collectCalledNames {} caller.body).fold (init := acc) fun m nm =>
      if callCounts.getD nm 0 == 1 then m.insert nm caller.name else m

/-- Compute per-callee effective caller AST size for `jpFuseEligible` via a 4-pass budgeted filter:
1. Prune dead ghost functions from earlier rounds (`liveCallersInFns`) and measure each callee's
   exact worst-case single-callee post-inline caller size (`rawCallerPlus`) without circular
   inflation from rejected candidates.
2. Select unmarked candidates (`unmarkedRawCands`) whose live callers already fit `cap`
   (`maxUnmarkedJpFusedNodes` for single-call, `maxUnmarkedMultiJpFusedNodes` for multi-call), so
   callees of huge functions never poison unrelated callers or diamond checks.
3. Diamond guard (`activeUnmarked`): drop any multi-call (`cnt ≥ 2`) unmarked candidate that makes
   `≥ 2` calls to active candidates (`isInlineSz ∪ unmarkedRawCands`), preventing `2^k` branching
   diamond cascades across the 3 `optimizeFns` rounds while allowing linear chains to fold.
4. Per-caller greedy AST budget (`budgetRejected`): for each live caller, sort its `activeUnmarked`
   callees by total added AST nodes ascending and keep the prefix fitting `cap`, rejecting only
   the overflow tail instead of starving all callees in that caller.

Returns `rawCm + sz ≤ cap` for kept unmarked candidates and `rejectSentinel` for
rejected unmarked candidates so every post-round caller AST size stays strictly bounded below
Protocol v6's `u16` verifying-key wire limit. -/
def collectCallerMaxNodesInFns (fns : List Fn)
    (profileRows : Std.HashMap String Nat := {}) : Std.HashMap String Nat :=
  let live := liveCallersInFns fns
  let callCounts := countCallsInFns live
  let singleCallers := collectSingleCallers live callCounts
  let wideMatchCalls := collectWideMatchCallsInFns live
  let szMap : Std.HashMap String Nat :=
    fns.foldl (init := {}) fun m f => m.insert f.name (exprNodes f.body)
  let hasMatchMap : Std.HashMap String Bool :=
    fns.foldl (init := {}) fun m f => m.insert f.name (exprHasMatch f.body)
  let pureLibSet : Std.HashSet String :=
    fns.foldl (init := {}) fun s f => if isPureLibWrapper f then s.insert f.name else s
  let adjMap : Std.HashMap String (List String) :=
    live.foldl (init := {}) fun m f => m.insert f.name (collectCalledNames {} f.body).toList
  let cycleFuel : Nat := live.length * 2 + 4
  let selfRecNames : List String :=
    fns.filterMap fun g =>
      if callsAny [g.name] g.body then some g.name else none
  let mediumSwitchJpCalls :=
    collectMediumSwitchJpCallsInFns szMap hasMatchMap live profileRows singleCallers
  let (rawCallerPlus, maxLocalSites) : Std.HashMap String Nat × Std.HashMap String Nat :=
    live.foldl (init := ({}, {})) fun (acc, maxS) caller =>
      let cSz := exprNodes caller.body
      let localCalls := countCallsExpr {} caller.body
      localCalls.fold (init := (acc, maxS)) fun (m, ms) nm sites =>
        let added := sites * szMap.getD nm 0
        (m.insert nm (max (m.getD nm 0) (cSz + added)),
         ms.insert nm (max (ms.getD nm 0) sites))
  let isInlineSz : Std.HashMap String Nat :=
    fns.foldl (init := {}) fun m f =>
      if f.isInline && f.typeParams.isEmpty && (f.name.startsWith "f" || f.name.startsWith "j") &&
          !Lower.hasDoubleColon f.name.toList && Lower.allDistinct (f.params.map Prod.fst) &&
          !callsAny [f.name] f.body &&
          exprNodes f.body ≤ inlineNodeLimit 256 1536 768 callCounts f profileRows then
        m.insert f.name (exprNodes f.body)
      else m
  let unmarkedRawCands : Std.HashMap String Nat :=
    fns.foldl (init := {}) fun m f =>
      let hotJp := isHotLockstepJp profileRows f.name singleCallers
      let coldJp := isColdParentJp profileRows f.name singleCallers
      let pureLib := pureLibSet.contains f.name
      if !f.isInline && (hotJp || coldJp || pureLib || !wideMatchCalls.contains f.name) &&
          !mediumSwitchJpCalls.contains f.name &&
          f.typeParams.isEmpty && !Lower.hasDoubleColon f.name.toList &&
          Lower.allDistinct (f.params.map Prod.fst) && !callsAny [f.name] f.body then
        let sz := exprNodes f.body
        let cnt := callCounts.getD f.name 0
        let worstPlus := rawCallerPlus.getD f.name 0
        let cap :=
          if pureLib then maxLibWrapperFusedNodes
          else if hotJp then maxHotJpFusedNodes
          else if coldJp && cnt == 1 then maxColdJpFusedNodes
          else if cnt == 1 then maxUnmarkedJpFusedNodes
          else maxUnmarkedMultiJpFusedNodes
        if worstPlus ≤ cap then
          let singleJpCap :=
            if hotJp then maxHotSingleJpNodes
            else if coldJp then maxColdSingleJpNodes
            else maxUnmarkedSingleJpNodes
          let twoCallJpCap := if hotJp then maxHotTwoCallJpNodes else maxUnmarkedTwoCallJpNodes
          if f.name.startsWith "j" &&
             (hotJp || coldJp || !isColdOutlinedJp profileRows f.name sz (hasMatchMap.getD f.name false)) &&
             ((cnt == 1 && sz ≤ singleJpCap) ||
              (cnt == 2 && sz ≤ twoCallJpCap) ||
              (3 ≤ cnt && cnt ≤ 4 && sz ≤ maxUnmarkedFewCallJpNodes) ||
              (5 ≤ cnt && cnt ≤ 8 && sz ≤ maxUnmarkedTinyMultiJpNodes) ||
              (9 ≤ cnt && cnt ≤ 16 && sz ≤ maxUnmarkedMicroMultiJpNodes) ||
              (cnt ≥ 17 && sz ≤ maxUnmarkedManyMultiJpNodes)) then
            m.insert f.name sz
          else if pureLib && 1 ≤ cnt && cnt ≤ 24 then
            m.insert f.name sz
          else if unmarkedFunCandidateName f.name &&
                  !(cnt ≥ 2 && (collectCalledNames {} f.body).toList.any (·.startsWith "j")) &&
                  !exprHasWideMatch 8 f.body &&
                  !(maxLocalSites.getD f.name 0 ≥ 4 && exprHasMatch f.body) &&
                  !(cnt ≥ 2 && f.params.length ≤ 2 && exprHasMatch f.body &&
                    (selfRecNames.filter fun r => callsAny [r] f.body).length == 1) then
            let effSz := sz + sumSmallJpCalleeNodes isInlineSz f.body
            if ((cnt == 1 && effSz ≤ maxUnmarkedSingleFunNodes) ||
                (cnt == 2 && effSz ≤ maxUnmarkedTwoCallFunNodes) ||
                (3 ≤ cnt && cnt ≤ 4 && effSz ≤ maxUnmarkedFewCallFunNodes) ||
                (5 ≤ cnt && cnt ≤ 8 && effSz ≤ maxUnmarkedTinyMultiFunNodes) ||
                (9 ≤ cnt && cnt ≤ 16 && effSz ≤ maxUnmarkedMicroMultiFunNodes) ||
                (cnt ≥ 17 && effSz ≤ maxUnmarkedManyMultiFunNodes)) &&
               !reachesSelf adjMap cycleFuel f.name then
              m.insert f.name sz
            else m
          else m
        else m
      else m
  let allRawCands := unmarkedRawCands.fold (init := isInlineSz) fun m k v => m.insert k v
  -- Pass 1: prioritize profiled hot lockstep `j*` candidates so outer hot lockstep dispatchers
  -- (e.g. `j205_421` in `whnfCoreFinal`) fuse into their parent before colder inner `j*` arms
  -- can bloat them or trigger mutual blocking, while blocking their callees in the same round.
  let (hotActive, hotBlocked) : Std.HashMap String Nat × Std.HashSet String :=
    fns.foldl (init := ({}, {})) fun (m, blocked) f =>
      if unmarkedRawCands.contains f.name && isHotLockstepJp profileRows f.name singleCallers then
        let cnt := callCounts.getD f.name 0
        if blocked.contains f.name then (m, blocked)
        else if cnt ≥ 2 then
          let acceptedSoFar := m.fold (init := isInlineSz) fun acc k v => acc.insert k v
          if countSmallJpCalls acceptedSoFar f.body ≥ 2 then (m, blocked)
          else
            let callees := collectCalledNames {} f.body
            let blocked' := callees.fold (init := blocked) fun s nm => s.insert nm
            (m.insert f.name (unmarkedRawCands.getD f.name 0), blocked')
        else
          let callees := collectCalledNames {} f.body
          let blocked' := callees.fold (init := blocked) fun s nm =>
            if nm.startsWith "j" && !isHotLockstepJp profileRows nm singleCallers then s.insert nm else s
          (m.insert f.name (unmarkedRawCands.getD f.name 0), blocked')
      else (m, blocked)
  -- Pass 2: admit non-hot unmarked candidates not blocked by Pass 1, keeping the strict
  -- diamond-cascade guard on multi-call candidates.
  let activeUnmarked : Std.HashMap String Nat :=
    fns.foldl (init := hotActive) fun m f =>
      if unmarkedRawCands.contains f.name && !isHotLockstepJp profileRows f.name singleCallers &&
          !hotBlocked.contains f.name then
        let cnt := callCounts.getD f.name 0
        if cnt ≥ 2 && countSmallJpCalls allRawCands f.body ≥ 2 then m
        else m.insert f.name (unmarkedRawCands.getD f.name 0)
      else m
  let budgetRejected : Std.HashSet String :=
    live.foldl (init := {}) fun rej caller =>
      let baseSz := exprNodes caller.body + sumSmallJpCalleeNodes isInlineSz caller.body
      let localCalls := countCallsExpr {} caller.body
      let items : Array (String × Nat × Nat) :=
        localCalls.fold (init := #[]) fun arr nm sites =>
          match activeUnmarked.get? nm with
          | some sz =>
            let cap :=
              if pureLibSet.contains nm then maxLibWrapperFusedNodes
              else if isHotLockstepJp profileRows nm singleCallers then maxHotJpFusedNodes
              else if isColdParentJp profileRows nm singleCallers && callCounts.getD nm 0 == 1 then
                maxColdJpFusedNodes
              else if callCounts.getD nm 0 == 1 then maxUnmarkedJpFusedNodes
              else maxUnmarkedMultiJpFusedNodes
            arr.push (nm, sites * sz, cap)
          | none => arr
      let sorted := items.qsort fun a b =>
        if a.2.1 != b.2.1 then a.2.1 < b.2.1 else a.1 < b.1
      let (_, rej') := sorted.foldl (init := (baseSz, rej)) fun (running, r) (nm, added, cap) =>
        if running + added ≤ cap then (running + added, r)
        else (running, r.insert nm)
      rej'
  let rejectSentinel :=
    max (max maxUnmarkedJpFusedNodes maxHotJpFusedNodes) maxLibWrapperFusedNodes + 1
  fns.foldl (init := {}) fun acc f =>
    if !f.isInline then
      if activeUnmarked.contains f.name && !budgetRejected.contains f.name then
        acc.insert f.name (rawCallerPlus.getD f.name 0)
      else acc.insert f.name rejectSentinel
    else acc

/-- Whether an unmarked (`isInline = false`) non-recursive join point `j*` or small helper
`f*` (excluding root `"f0"`, `*_slow`, and `*_fallback`) is eligible for post-lowering fusion:
outside wide (`≥ 4`-arm) switches (unless a profiled hot lockstep join point `isHotLockstepJp`
or branch-free library wrapper `isPureLibWrapper`), bounded by cumulative projected caller AST
size (`maxCallerNodes` from `collectCallerMaxNodesInFns`, which blocks multi-call unmarked
diamond cascades so `2^k` expansion cannot compound), and sized according to call count. -/
def jpFuseEligible (callCounts maxCallerNodes : Std.HashMap String Nat)
    (wideMatchCalls : Std.HashSet String) (f : Fn)
    (profileRows : Std.HashMap String Nat := {})
    (singleCallers : Std.HashMap String String := {}) : Bool :=
  (f.name.startsWith "j" || unmarkedFunCandidateName f.name) &&
    let hotJp := isHotLockstepJp profileRows f.name singleCallers
    let coldJp := isColdParentJp profileRows f.name singleCallers
    let pureLib := isPureLibWrapper f
    (hotJp || coldJp || pureLib || !wideMatchCalls.contains f.name) &&
    let sz := exprNodes f.body
    let cnt := callCounts.getD f.name 0
    let callerSz := maxCallerNodes.getD f.name 0
    if f.name.startsWith "j" then
      let singleJpCap :=
        if hotJp then maxHotSingleJpNodes
        else if coldJp then maxColdSingleJpNodes
        else maxUnmarkedSingleJpNodes
      let twoCallJpCap := if hotJp then maxHotTwoCallJpNodes else maxUnmarkedTwoCallJpNodes
      let singleFusedCap :=
        if hotJp then maxHotJpFusedNodes
        else if coldJp then maxColdJpFusedNodes
        else maxUnmarkedJpFusedNodes
      let multiFusedCap := if hotJp then maxHotJpFusedNodes else maxUnmarkedMultiJpFusedNodes
      (hotJp || coldJp || !isColdOutlinedJp profileRows f.name sz (exprHasMatch f.body)) &&
      ((cnt == 1 && sz ≤ singleJpCap && callerSz ≤ singleFusedCap) ||
       (callerSz ≤ multiFusedCap &&
         ((cnt == 2 && sz ≤ twoCallJpCap) ||
          (3 ≤ cnt && cnt ≤ 4 && sz ≤ maxUnmarkedFewCallJpNodes) ||
          (5 ≤ cnt && cnt ≤ 8 && sz ≤ maxUnmarkedTinyMultiJpNodes) ||
          (9 ≤ cnt && cnt ≤ 16 && sz ≤ maxUnmarkedMicroMultiJpNodes) ||
          (cnt ≥ 17 && sz ≤ maxUnmarkedManyMultiJpNodes))))
    else
      (pureLib && 1 ≤ cnt && cnt ≤ 24 && callerSz ≤ maxLibWrapperFusedNodes) ||
      ((cnt == 1 && sz ≤ maxUnmarkedSingleFunNodes && callerSz ≤ maxUnmarkedJpFusedNodes) ||
       (callerSz ≤ maxUnmarkedMultiJpFusedNodes &&
         ((cnt == 2 && sz ≤ maxUnmarkedTwoCallFunNodes) ||
          (3 ≤ cnt && cnt ≤ 4 && sz ≤ maxUnmarkedFewCallFunNodes) ||
          (5 ≤ cnt && cnt ≤ 8 && sz ≤ maxUnmarkedTinyMultiFunNodes) ||
          (9 ≤ cnt && cnt ≤ 16 && sz ≤ maxUnmarkedMicroMultiFunNodes) ||
          (cnt ≥ 17 && sz ≤ maxUnmarkedManyMultiFunNodes))))

/-- Build the table of small non-recursive functions eligible for pre-peephole inlining
(excluding self-recursive functions and functions larger than their size limit). Single-call
non-recursive `j*` join points and `f*` helpers that are already marked `isInline = true` get
a higher AST node cap (`maxSingleCallJpNodes` / `maxSingleCallFunNodes`) with zero code
duplication, and small unmarked (`isInline = false`) non-recursive `j*` continuations outside
wide (`≥ 4`-arm) switches (plus PGO hot lockstep `j*` continuations when `profileRows` is
provided) also fuse (`jpFuseEligible`) so `simpExpr`, `flattenLets`, and `Peephole.rewriteExpr`
fold across the boundary before `Aiur.Inlining`. -/
def buildInlineMap (fns : List Fn) (maxInlineNodes : Nat := 256)
    (maxSingleCallJpNodes : Nat := 1536) (maxSingleCallFunNodes : Nat := 768)
    (profileRows : Std.HashMap String Nat := {}) :
    List (String × Fn) :=
  let live := liveCallersInFns fns
  let callCounts := countCallsInFns live
  let singleCallers := collectSingleCallers live callCounts
  let maxCallerNodes := collectCallerMaxNodesInFns fns profileRows
  let wideMatchCalls := collectWideMatchCallsInFns live
  fns.filterMap fun f =>
    -- Only inline lowered user functions (`f*`, `j*`), never arithmetic helpers like
    -- `u32_of_field` (whose constant calls are matched directly by `Peephole.rewriteExpr`).
    if (f.isInline || jpFuseEligible callCounts maxCallerNodes wideMatchCalls f profileRows singleCallers) && f.typeParams.isEmpty &&
        (f.name.startsWith "f" || f.name.startsWith "j") &&
        !Lower.hasDoubleColon f.name.toList &&
        Lower.allDistinct (f.params.map Prod.fst) &&
        !callsAny [f.name] f.body &&
        exprNodes f.body ≤ inlineNodeLimit maxInlineNodes maxSingleCallJpNodes maxSingleCallFunNodes callCounts f profileRows then
      some (f.name, f)
    else none


-- Regression guard: a 6-stage 2-call diamond DAG (`j0 → 2× j1 → ... → 2× j6`) must NOT
-- compound exponentially (`2^6`) under `optimizeFns`.

-- Regression guard (`#417`): `@[circuit_ptr_eq]` / arithmetic slow-path helpers (`*_slow`,
-- `*_fallback`) must NEVER be fused back into their fast-path wrapper even when called once.

-- Regression guard: heavy or branching outlined arms of a 3-arm `SplitFastpath` cold
-- dispatcher stay outlined (even through leading `letValue` bindings), while tiny leaf
-- arms still fuse; branching helpers called `≥ 4` times inside one caller stay outlined;
-- wide (`≥ 8`-arm) enum dispatchers and mutually-recursive `f*` helpers stay outlined.

-- Regression guard: PGO hot lockstep `j<fid>_<n>` (`≥ 40%` of parent `Prog::f<fid>` rows and
-- `≥ 20k` rows) fuses even across wide/medium switches and raised single/two-call caps while
-- cold arms stay outlined and empty `profileRows` preserves baseline behavior.

/-- One round of inlining + known-constructor folding across `fns`. -/
def inlineAndFoldOnce (fns : List Fn) (counter : Nat)
    (profileRows : Std.HashMap String Nat := {}) : List Fn × Nat :=
  let imap := buildInlineMap fns (profileRows := profileRows)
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

/-- Decompose `let p1 := x1; ...; let pk := xk; call nm (some []) args` (for lifted `j*`
join points) into `(lets, nm, args)`. -/
def peelLetTailJp : Expr → Option (List (Pat × Expr) × String × List Expr)
  | .call nm (some []) args =>
    if nm.startsWith "j" && !args.isEmpty then some ([], nm, args) else none
  | .letValue p x b =>
    match peelLetTailJp b with
    | some (lets, nm, args) => some ((p, x) :: lets, nm, args)
    | none => none
  | _ => none

/-- Re-wrap `body` inside leading `letValue` bindings. -/
def wrapLets : List (Pat × Expr) → Expr → Expr
  | [], body => body
  | (p, x) :: rest, body => .letValue p x (wrapLets rest body)

/-- Structural equality on pure atomic expressions (`.var` or `.literal`), which evaluate
with zero heap mutation. -/
def pureAtomEq : Expr → Expr → Bool
  | .var x, .var y => x == y
  | .literal m, .literal n => m == n
  | _, _ => false

/-- Variables bound by a match arm's pattern and its peeled leading `letValue`s. -/
def armPeeledBoundVars (p : Pat) (lets : List (Pat × Expr)) : List String :=
  patBoundVars p ++ lets.flatMap (fun lx => patBoundVars lx.1)

/-- True iff `a0` is a pure `.var`/`.literal` equal to `args[idx]?` in every arm and (when
`.var x`) not shadowed by any arm's pattern or peeled leading `letValue`s. -/
def isInvariantHoistArg (a0 : Expr) (idx : Nat)
    (decomps : List (Pat × List (Pat × Expr) × List Expr)) : Bool :=
  decomps.all fun (p, lets, args) =>
    match args[idx]? with
    | some ai =>
      pureAtomEq a0 ai &&
      match a0 with
      | .var x => !(armPeeledBoundVars p lets).contains x
      | _ => true
    | none => false

/-- Decompose every arm of a list as a peeled tail call to the same `j*` join point `nm`
with uniform argument length `k`. -/
def peelAllArmsGo (nm : String) (k : Nat) :
    List (Pat × Expr) → Option (List (Pat × List (Pat × Expr) × List Expr))
  | [] => some []
  | (p, b) :: tl =>
    match peelLetTailJp b with
    | some (lets, nm', args) =>
      if nm' == nm && args.length == k then
        (peelAllArmsGo nm k tl).map ((p, lets, args) :: ·)
      else none
    | none => none

/-- Decompose every arm of a `≥ 2`-arm `matchValue` as a peeled tail call to the same `j*`
join point with uniform arity. -/
def peelAllArms :
    List (Pat × Expr) → Option (String × List Expr × List (Pat × List (Pat × Expr) × List Expr))
  | (p0, b0) :: (p1, b1) :: rest =>
    match peelLetTailJp b0 with
    | some (lets0, nm, args0) =>
      (peelAllArmsGo nm args0.length ((p1, b1) :: rest)).map fun tl =>
        (nm, args0, (p0, lets0, args0) :: tl)
    | none => none
  | _ => none

/-- Classify varying argument indices of `args0` across `decomps`: returns `some none` when
all arguments are invariant (`0` varying args), `some (some idx)` when exactly one argument
`idx < args0.length` varies, and `none` when `≥ 2` arguments vary. -/
def classifyHoistVarying (args0 : List Expr)
    (decomps : List (Pat × List (Pat × Expr) × List Expr)) : Option (Option Nat) :=
  let varIdxs := (List.range args0.length).filter fun idx =>
    match args0[idx]? with
    | some a0 => !isInvariantHoistArg a0 idx decomps
    | none => true
  match varIdxs with
  | [] => some none
  | [idx] => some (some idx)
  | _ => none

mutual

/-- Bottom-up un-CPS hoisting of converging join-point tail calls out of `matchValue`:
rewrites `match s { p_i => lets_i; j(env, a_i) }` (where every arm jumps to the same `j*`
with identical unshadowed `.var`/`.literal` arguments in all positions except at most one
varying argument `idx`) into `let _i{c}_hc := match s { p_i => lets_i; a_i }; j(env, _i{c}_hc)`.
Collapses nested `let x := if/match ...; j(env, x)` diamonds into linear `cnt = 1` chains
with zero code duplication so `InlineFuse` can fuse them in `O(N)` AST size. -/
def hoistMatchTailCallM : Expr → StateM Nat Expr
  | .matchValue scrut arms => do
    let scrut' ← hoistMatchTailCallM scrut
    let arms' ← hoistMatchTailCallArmsM arms
    match peelAllArms arms' with
    | some (nm, args0, decomps) =>
      match classifyHoistVarying args0 decomps with
      | some (some idx) =>
        let id ← get
        set (id + 1)
        let v := s!"_i{id}_" ++ "hc"
        let newArms := decomps.map fun (p, lets, args) =>
          (p, wrapLets lets (args.getD idx (.literal 0)))
        return .letValue (.bind v) (.matchValue scrut' newArms)
          (.call nm (some []) (args0.set idx (.var v)))
      | some none =>
        let newArms := decomps.map fun (p, lets, _) =>
          (p, wrapLets lets (.literal 0))
        return .letValue .wildcard (.matchValue scrut' newArms)
          (.call nm (some []) args0)
      | none => return .matchValue scrut' arms'
    | none => return .matchValue scrut' arms'
  | .letValue p x b =>
    return .letValue p (← hoistMatchTailCallM x) (← hoistMatchTailCallM b)
  | .binary op x y =>
    return .binary op (← hoistMatchTailCallM x) (← hoistMatchTailCallM y)
  | .tuple xs => return .tuple (← hoistMatchTailCallListM xs)
  | .array xs => return .array (← hoistMatchTailCallListM xs)
  | .construct ty targs nm xs => return .construct ty targs nm (← hoistMatchTailCallListM xs)
  | .constructAs ty targs nm xs => return .constructAs ty targs nm (← hoistMatchTailCallListM xs)
  | .record ty fs => return .record ty (← hoistMatchTailCallListM fs)
  | .update ty fs => return .update ty (← hoistMatchTailCallListM fs)
  | .builtin op xs => return .builtin op (← hoistMatchTailCallListM xs)
  | .call nm targs xs => return .call nm targs (← hoistMatchTailCallListM xs)
  | .repeat x n => return .repeat (← hoistMatchTailCallM x) n
  | .index x i => return .index (← hoistMatchTailCallM x) i
  | .slice x a b => return .slice (← hoistMatchTailCallM x) a b
  | .member x f => return .member (← hoistMatchTailCallM x) f
  | .project x i => return .project (← hoistMatchTailCallM x) i
  | .store x => return .store (← hoistMatchTailCallM x)
  | .load x => return .load (← hoistMatchTailCallM x)
  | .hint ty x ch => return .hint ty (← hoistMatchTailCallM x) ch
  | .neg x => return .neg (← hoistMatchTailCallM x)
  | .literal n => pure (.literal n)
  | .var x => pure (.var x)
  | .global nm targs => pure (.global nm targs)
  | .control c e => pure (.control c e)

def hoistMatchTailCallListM : List Expr → StateM Nat (List Expr)
  | [] => pure []
  | x :: xs => return (← hoistMatchTailCallM x) :: (← hoistMatchTailCallListM xs)

def hoistMatchTailCallArmsM : List (Pat × Expr) → StateM Nat (List (Pat × Expr))
  | [] => pure []
  | (p, b) :: rest => return (p, ← hoistMatchTailCallM b) :: (← hoistMatchTailCallArmsM rest)

end

/-- Apply `hoistMatchTailCallM` across all functions in `fns` threading the fresh-variable counter. -/
def hoistMatchTailCallsFns (fns : List Fn) (counter : Nat) : List Fn × Nat :=
  fns.foldl (init := ([], counter)) fun (acc, c) f =>
    let (body', c') := (hoistMatchTailCallM f.body).run c
    (acc ++ [{ f with body := body' }], c')

/-- Full pre-peephole iterated un-CPS tail-call hoisting + inline + known-constructor fold + ANF
let-flatten + `Peephole.rewriteExpr` + post-peephole constant `u32_of_field` fold pass. -/
def optimizeFns (fns : List Fn) (profileRows : Std.HashMap String Nat := {}) : List Fn :=
  let (r0, c0) := hoistMatchTailCallsFns fns 0
  let (r1, c1) := inlineAndFoldOnce r0 c0 profileRows
  let (r1h, c1h) := hoistMatchTailCallsFns r1 c1
  let (r2, c2) := inlineAndFoldOnce r1h c1h profileRows
  let (r2h, c2h) := hoistMatchTailCallsFns r2 c2
  let (r3, _) := inlineAndFoldOnce r2h c2h profileRows
  r3.map fun f =>
    let flat := flattenLets 4096 (simpExpr 32 [] [] [] f.body)
    { f with body := foldConstU32OfField (rewriteExpr (simpExpr 32 [] [] [] flat)) }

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
