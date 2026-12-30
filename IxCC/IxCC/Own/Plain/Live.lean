import IxCC.Own.Plain.Owned
import IxCC.Own.Plain.PreLoopAlias
import IxCC.Fir.ShapeInfer

/-! # Liveness-based plain-RC ownership producer (untrusted)

Places `inc`/`dec` by backwards liveness over `Fir.Code`:
* A variable is dropped right after its last use on each path (at function/join entry if unused,
  at the start of a `case` branch that does not use it, after a `proj` or `prim` that was its last
  use, and on entry to a join continuation if a dead join forced a capture to stay alive until
  declaration).
* A variable is moved (not incremented) into its last consuming use (`ctor`, `call`, `arg`, `jmp`,
  `ret`, `tcall`), and incremented only for occurrences beyond the one it moves.
* A `proj` result is incremented immediately when live in its continuation (and skipped when dead);
  immediates (`prim` results and `primImmArgs`, literals, erased values, 0-arity constructors, and
  projections/copies of immediates) incur zero RC actions and are excluded from join captures.
* A join captures exactly the non-immediate variables its body uses besides its parameters.
* `trap` drops nothing (it terminates execution immediately).
* In the big-`Nat` mode (`liveMap F true`) a primitive's operands and `Nat` result are not
  immediates: the operands are read under `cellsSig` and released after their last use, and the
  result is owned like a call's (moved into its last consuming use, released when dead).

This producer is **untrusted** and validated by the formally proved ownership checker
(`IxCC.Own.Plain.checkOwned`) plus the captured-work and certificate text/depth gates. Every
function here is total (zero `partial`, zero `sorry`), uses structural trie operations over
`Src.NatSet` (avoiding quadratic list scans), and emits actions and capture lists in deterministic
ascending `Var` order. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.Live

open IxCC.Own.Plain
open IxCC.Fir (Var JoinId FunId Arg Rhs)

/-- Persistent variable set backed by `Src.NatSet` with structural pruning operations. -/
abbrev VSet := Src.NatSet

namespace VSet

def empty : VSet := .leaf

def singleton (x : Var) : VSet := Src.NatSet.insert .leaf x

/-- Smart node constructor that collapses empty subtries back to `.leaf`. -/
def mkNode (v : Option Unit) (z o : VSet) : VSet :=
  match v, z, o with
  | none, .leaf, .leaf => .leaf
  | _, _, _ => .node v z o

def isEmpty : VSet → Bool
  | .leaf => true
  | .node v z o => v.isNone && isEmpty z && isEmpty o

/-- Structural erasure that prunes empty subtries back to `.leaf`. -/
def eraseP : VSet → Var → VSet
  | .leaf, _ => .leaf
  | .node v z o, k =>
    if k == 0 then mkNode none z o
    else if k % 2 == 0 then mkNode v (eraseP z (k / 2)) o
    else mkNode v z (eraseP o (k / 2))

def addVars (s : VSet) (xs : List Var) : VSet :=
  xs.foldl (fun s x => Src.NatSet.insert s x) s

def ofVars (xs : List Var) : VSet := addVars .leaf xs

/-- Structural trie union (`O(|a| + |b|)`) without list conversion. -/
def union : VSet → VSet → VSet
  | .leaf, b => b
  | a, .leaf => a
  | .node va za oa, .node vb zb ob =>
    mkNode (va <|> vb) (union za zb) (union oa ob)

/-- Structural trie difference `a \ b` (`O(|a| + |b|)`) with empty-subtrie pruning. -/
def diff : VSet → VSet → VSet
  | .leaf, _ => .leaf
  | a, .leaf => a
  | .node va za oa, .node vb zb ob =>
    mkNode (if vb.isSome then none else va) (diff za zb) (diff oa ob)

/-- Structural trie intersection `a ∩ b` (`O(|a| + |b|)`) with empty-subtrie pruning. -/
def inter : VSet → VSet → VSet
  | .leaf, _ => .leaf
  | _, .leaf => .leaf
  | .node va za oa, .node vb zb ob =>
    mkNode (if va.isSome && vb.isSome then some () else none) (inter za zb) (inter oa ob)

/-- Structural subset check `a ⊆ b` (`O(|a|)`) with zero allocations. -/
def subset : VSet → VSet → Bool
  | .leaf, _ => true
  | a, .leaf => isEmpty a
  | .node va za oa, .node vb zb ob =>
    (va.isNone || vb.isSome) && subset za zb && subset oa ob

/-- Collect keys in trie order without allocating `(k, ())` pairs. -/
def varsAux : VSet → Nat → Nat → List Var → List Var
  | .leaf, _, _, acc => acc
  | .node v z o, k, w, acc =>
    let acc := varsAux o (k + w) (2 * w) acc
    let acc := varsAux z k (2 * w) acc
    match v with
    | some () => k :: acc
    | none => acc

/-- Structural fuel-bounded `O(|xs| + |ys|)` merge (no `WellFounded.fix`). -/
def mergeByF {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, ys => xs ++ ys
  | fuel + 1, x :: xs, y :: ys =>
    if le x y then x :: mergeByF le fuel xs (y :: ys)
    else y :: mergeByF le fuel (x :: xs) ys

def mergeBy {α : Type} (le : α → α → Bool) (xs ys : List α) : List α :=
  mergeByF le (xs.length + ys.length) xs ys

def mergePairs {α : Type} (le : α → α → Bool) : List (List α) → List (List α)
  | a :: b :: rest => mergeBy le a b :: mergePairs le rest
  | xs => xs

def mergeAll {α : Type} (le : α → α → Bool) : Nat → List (List α) → List α
  | _, [] => []
  | _, [xs] => xs
  | 0, xss => xss.foldl (mergeBy le) []
  | fuel + 1, xss => mergeAll le fuel (mergePairs le xss)

/-- Total, kernel-reducible `O(n log n)` bottom-up merge sort (zero `WellFounded.fix`). -/
def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | [x] => [x]
  | xs => mergeAll le xs.length (xs.map ([·]))

/-- All variables in `s`, sorted in deterministic ascending `Var` order. -/
def toSortedVars (s : VSet) : List Var :=
  sortBy (· ≤ ·) (varsAux s 0 1 [])

end VSet

def rhsVars : Rhs → List Var
  | .arg a => argVars [a]
  | .ctor c args => if c.arity == 0 then [] else argVars args
  | .call _ args | .prim _ args => argVars args
  | .proj y _ _ => [y]

/-! ## Pass 1: Backwards liveness annotation -/

mutual
inductive ACode where
  | bind (x : Var) (r : Rhs) (k : ACode) (liveK : VSet)
  | jp (j : JoinId) (ps : List Var) (rec : Bool) (body k : ACode)
      (captured : List Var) (liveBody liveK : VSet)
  | jmp (j : JoinId) (args : List Arg)
  | case (x : Var) (alts : List AAlt) (dflt : Option (ACode × VSet))
  | ret (a : Arg)
  | tcall (f : FunId) (args : List Arg)
  | trap

inductive AAlt where
  | mk (key : Key.CtorKey) (body : ACode) (live : VSet)
end

mutual
/-- Pure live-in computation over `Fir.Code` without building `ACode`.
Because every node's live-in map is additive in `Δ[j]` (`liveOf (Δ[j ↦ c]) e ⊆ liveOf (Δ[j ↦ ∅]) e ∪ c`),
a recursive join's exact least capture set is already `liveOf (Δ[j ↦ ∅]) body \ ps`, keeping
nested joins strictly linear instead of exponential. Including `captured` in `.jp`'s live-in ensures
even a dead (uncalled) join's captured variables remain available for `needCaptured` at declaration. -/
def liveOf (Δ : Src.NatMap VSet) : Fir.Code → VSet
  | .bind x r k =>
    VSet.addVars (VSet.eraseP (liveOf Δ k) x) (rhsVars r)
  | .jp j ps rec body k =>
    let psSet := VSet.ofVars ps
    let liveBody := liveOf (if rec then Δ.insert j .leaf else Δ) body
    let captured := VSet.diff liveBody psSet
    VSet.union (liveOf (Δ.insert j captured) k) captured
  | .jmp j args =>
    VSet.addVars (Δ.getD j .leaf) (argVars args)
  | .case x alts d =>
    VSet.union (VSet.singleton x) (VSet.union (liveOfAlts Δ alts) (liveOfOpt Δ d))
  | .ret a => VSet.ofVars (argVars [a])
  | .tcall _ args => VSet.ofVars (argVars args)
  | .trap => .leaf

def liveOfAlts (Δ : Src.NatMap VSet) : List Fir.Alt → VSet
  | [] => .leaf
  | .mk _ body :: rest => VSet.union (liveOf Δ body) (liveOfAlts Δ rest)

def liveOfOpt (Δ : Src.NatMap VSet) : Option Fir.Code → VSet
  | none => .leaf
  | some dc => liveOf Δ dc
end

/-- Fuel-bounded fixpoint loop for a recursive join's captured set. Seeded with the single-pass
`liveOf` set, this converges on the first check; explicit fuel keeps termination structural. -/
def fixCaptured (Δ : Src.NatMap VSet) (j : JoinId) (ps : VSet) (body : Fir.Code) :
    Nat → VSet → VSet
  | 0, c => c
  | fuel + 1, c =>
    let c' := VSet.diff (liveOf (Δ.insert j c) body) ps
    if VSet.subset c' c then c' else fixCaptured Δ j ps body fuel c'

/-- Default fixpoint fuel for `fixCaptured`. -/
def fixFuel : Nat := 1024

mutual
def annotate (Δ : Src.NatMap VSet) : Fir.Code → ACode × VSet
  | .bind x r k =>
    let (ak, lk) := annotate Δ k
    (.bind x r ak lk, VSet.addVars (VSet.eraseP lk x) (rhsVars r))
  | .jp j ps rec body k =>
    let psSet := VSet.ofVars ps
    let (ab, lb, capturedSet) :=
      if rec then
        let c0 := VSet.diff (liveOf (Δ.insert j .leaf) body) psSet
        let cap := if VSet.isEmpty c0 then .leaf else fixCaptured Δ j psSet body fixFuel c0
        let (ab, lb) := annotate (Δ.insert j cap) body
        (ab, lb, cap)
      else
        let (ab, lb) := annotate Δ body
        (ab, lb, VSet.diff lb psSet)
    let (ak, lk) := annotate (Δ.insert j capturedSet) k
    let captured := VSet.toSortedVars capturedSet
    (.jp j ps rec ab ak captured lb lk, VSet.union lk capturedSet)
  | .jmp j args =>
    (.jmp j args, VSet.addVars (Δ.getD j .leaf) (argVars args))
  | .case x alts d =>
    let (as, la) := annotateAlts Δ alts
    let (ad, ld) := annotateOpt Δ d
    (.case x as ad, VSet.union (VSet.singleton x) (VSet.union la ld))
  | .ret a => (.ret a, VSet.ofVars (argVars [a]))
  | .tcall f args => (.tcall f args, VSet.ofVars (argVars args))
  | .trap => (.trap, .leaf)

def annotateAlts (Δ : Src.NatMap VSet) : List Fir.Alt → List AAlt × VSet
  | [] => ([], .leaf)
  | .mk key body :: rest =>
    let (ab, lb) := annotate Δ body
    let (as, lr) := annotateAlts Δ rest
    (.mk key ab lb :: as, VSet.union lb lr)

def annotateOpt (Δ : Src.NatMap VSet) : Option Fir.Code → Option (ACode × VSet) × VSet
  | none => (none, .leaf)
  | some c =>
    let (ac, lc) := annotate Δ c
    (some (ac, lc), lc)
end

/-! ## Pass 2: Forward ownership action placement -/

/-- Count non-immediate variable occurrences in `args` in `O(|args| log V)`. -/
def countNonImmArgs (imm : VSet) (args : List Arg) : Src.NatMap Nat :=
  args.foldl (fun counts a =>
    match a with
    | .var v =>
      if imm.contains v then counts
      else counts.insert v (counts.getD v 0 + 1)
    | _ => counts) .leaf

def pushIncs (v : Var) : Nat → List Action → List Action
  | 0, acc => acc
  | n + 1, acc => pushIncs v n (.inc v 1 :: acc)

/-- Tokens for a consuming use: move one owned token of each variable not live afterwards,
increment for every other occurrence. Returns `(incs, ownedAfterMoves)` with increments ordered
by deterministic ascending `Var`. -/
def consume (owned imm liveAfter : VSet) (args : List Arg) : List Action × VSet :=
  let counts := countNonImmArgs imm args
  let pairs := VSet.sortBy (fun a b => a.1 ≤ b.1) counts.toList
  pairs.foldr (fun (v, n) (incs, owned) =>
    if owned.contains v && !liveAfter.contains v then
      (pushIncs v (n - 1) incs, VSet.eraseP owned v)
    else
      (pushIncs v n incs, owned)) ([], owned)

def decs (xs : List Var) : List Action := xs.map .dec

/-- Apply `Own.Plain.primImmArgs` to `(owned, imm)`: every argument position marked immediate
moves from `owned` into `imm`, matching `Ctx.immArgs`. -/
def applyPrimImm : List Bool → List Arg → VSet × VSet → VSet × VSet
  | true :: ms, .var v :: as, (owned, imm) =>
    applyPrimImm ms as (VSet.eraseP owned v, Src.NatSet.insert imm v)
  | _ :: ms, _ :: as, st => applyPrimImm ms as st
  | _, _, st => st

/-- Select arguments whose `arrSig` usage equals `target`. -/
def selectArrUse (target : ArgUse) : List ArgUse → List Arg → List Arg
  | [], _ | _, [] => []
  | u :: us, a :: as =>
    if u == target then a :: selectArrUse target us as
    else selectArrUse target us as

/-- A primitive's ownership signature in the big-`Nat` mode, as placement reads it: `arrSig` for
an array primitive, `lamSig … true` for a scalar one (operands read, a `Nat` result owned).
`Own.Plain.primSig … true` differs only in the static-uniqueness claim of an array result, which
placement does not read. -/
def cellsSig (op : Lam.Prim) (arity : Nat) : PrimSig :=
  match op with
  | .arr a => arrSig a
  | _ => lamSig op arity true

/-- The actions around `x := prim args` under signature `sig`, as
`(before, after, owned', imm')`: before the binding, an increment for each consumed occurrence
whose variable stays live or is also read; after it, a release of `x` when its owned result is
dead (an increment when a borrowed result stays live), then a release of every owned variable
dead after the binding, read arguments included. -/
def sigActions (owned imm liveK : VSet) (sig : PrimSig) (x : Var) (args : List Arg) :
    List Action × List Action × VSet × VSet :=
  let consumeArgs := selectArrUse .consume sig.args args
  let readArgs := selectArrUse .read sig.args args
  let keepAfterConsume := VSet.union liveK (VSet.ofVars (argVars readArgs))
  let (incs, ownedAfter) := consume owned imm keepAfterConsume consumeArgs
  let dead := VSet.toSortedVars (VSet.diff ownedAfter liveK)
  let ownedKeep := VSet.inter ownedAfter liveK
  match sig.result with
  | .imm => (incs, decs dead, ownedKeep, Src.NatSet.insert imm x)
  | .fresh _ =>
    if liveK.contains x then (incs, decs dead, Src.NatSet.insert ownedKeep x, imm)
    else (incs, Action.dec x :: decs dead, ownedKeep, imm)
  | .borrowed _ =>
    if liveK.contains x then
      (incs, Action.inc x 1 :: decs dead, Src.NatSet.insert ownedKeep x, imm)
    else (incs, decs dead, ownedKeep, imm)

mutual
/-- Liveness placement over `ACode`. With `natCells`, a primitive is placed under `cellsSig`
(`sigActions`), and so is the field of a `Nat.succ` (the key `succ`) under `succSig`, as the
checker reads it (`bindStepN`): the scrutinee read, an owned result; otherwise a primitive's operands and
result become immediates (`primImmArgs`). -/
def place (natCells : Bool) (succ : Option Key.CtorKey) (Δ : Src.NatMap VSet)
    (owned imm : VSet) : ACode → Code
  | .bind x r k liveK =>
    match r with
    | .proj y c i =>
      if natCells && succ == some c && i == 0 then
        let (pre, post, owned', imm') :=
          sigActions owned imm liveK succSig x [.var y]
        actionPrefix pre (.bind x r (actionPrefix post (place natCells succ Δ owned' imm' k)))
      else if imm.contains y then
        .bind x r (place natCells succ Δ owned (Src.NatSet.insert imm x) k)
      else
        let (owned, incs) :=
          if liveK.contains x then (Src.NatSet.insert owned x, [Action.inc x 1])
          else (owned, [])
        let dead := VSet.toSortedVars (VSet.diff owned liveK)
        let owned' := VSet.inter owned liveK
        .bind x r (actionPrefix (incs ++ decs dead) (place natCells succ Δ owned' imm k))
    | .prim op args =>
      if natCells then
        let (pre, post, owned', imm') :=
          sigActions owned imm liveK (cellsSig op args.length) x args
        actionPrefix pre (.bind x r (actionPrefix post (place natCells succ Δ owned' imm' k)))
      else
        let (owned, imm) := applyPrimImm (primImmArgs op args.length) args (owned, imm)
        let imm := Src.NatSet.insert imm x
        let dead := VSet.toSortedVars (VSet.diff owned liveK)
        let owned' := VSet.inter owned liveK
        .bind x r (actionPrefix (decs dead) (place natCells succ Δ owned' imm k))
    | .arg (.var y) =>
      if imm.contains y then
        .bind x r (place natCells succ Δ owned (Src.NatSet.insert imm x) k)
      else
        let (incs, owned) := consume owned imm liveK [.var y]
        let (owned, post) :=
          if liveK.contains x then (Src.NatSet.insert owned x, [])
          else (owned, [Action.dec x])
        actionPrefix incs (.bind x r (actionPrefix post (place natCells succ Δ owned imm k)))
    | .arg _ =>
      .bind x r (place natCells succ Δ owned (Src.NatSet.insert imm x) k)
    | .ctor c args =>
      if c.arity == 0 then
        .bind x r (place natCells succ Δ owned (Src.NatSet.insert imm x) k)
      else
        let (incs, owned) := consume owned imm liveK args
        let dead := VSet.toSortedVars (VSet.diff owned liveK)
        let owned := VSet.inter owned liveK
        let (owned, post) :=
          if liveK.contains x then (Src.NatSet.insert owned x, [])
          else (owned, [Action.dec x])
        actionPrefix (decs dead ++ incs)
          (.bind x r (actionPrefix post (place natCells succ Δ owned imm k)))
    | .call _ args =>
      let (incs, owned) := consume owned imm liveK args
      let dead := VSet.toSortedVars (VSet.diff owned liveK)
      let owned := VSet.inter owned liveK
      let (owned, post) :=
        if liveK.contains x then (Src.NatSet.insert owned x, [])
        else (owned, [Action.dec x])
      actionPrefix (decs dead ++ incs)
        (.bind x r (actionPrefix post (place natCells succ Δ owned imm k)))
  | .jp j ps rec body k captured liveBody liveK =>
    let captured := captured.filter (!imm.contains ·)
    let capturedSet := VSet.ofVars captured
    let ownedBody := VSet.addVars capturedSet ps
    let deadBody := VSet.toSortedVars (VSet.diff ownedBody liveBody)
    let ownedBody' := VSet.inter ownedBody liveBody
    let Δbody := if rec then Δ.insert j capturedSet else Δ
    let bodyCode := actionPrefix (decs deadBody) (place natCells succ Δbody ownedBody' imm body)
    let deadK := VSet.toSortedVars (VSet.diff owned liveK)
    let ownedK := VSet.inter owned liveK
    let kCode :=
      actionPrefix (decs deadK) (place natCells succ (Δ.insert j capturedSet) ownedK imm k)
    .jp j ps captured rec bodyCode kCode
  | .jmp j args =>
    let keep := Δ.getD j .leaf
    let (incs, owned) := consume owned imm keep args
    let dead := VSet.toSortedVars (VSet.diff owned keep)
    actionPrefix (incs ++ decs dead) (.jmp j args)
  | .case x alts d =>
    .case x (placeAlts natCells succ Δ owned imm alts) (placeOpt natCells succ Δ owned imm d)
  | .ret a =>
    let (incs, owned) := consume owned imm .leaf [a]
    actionPrefix (incs ++ decs (VSet.toSortedVars owned)) (.ret a)
  | .tcall f args =>
    let (incs, owned) := consume owned imm .leaf args
    actionPrefix (incs ++ decs (VSet.toSortedVars owned)) (.tcall f args)
  | .trap => .trap

def placeAlts (natCells : Bool) (succ : Option Key.CtorKey) (Δ : Src.NatMap VSet)
    (owned imm : VSet) :
    List AAlt → List Alt
  | [] => []
  | .mk key ab lb :: rest =>
    let dead := VSet.toSortedVars (VSet.diff owned lb)
    let owned' := VSet.inter owned lb
    .mk key (actionPrefix (decs dead) (place natCells succ Δ owned' imm ab)) ::
      placeAlts natCells succ Δ owned imm rest

def placeOpt (natCells : Bool) (succ : Option Key.CtorKey) (Δ : Src.NatMap VSet)
    (owned imm : VSet) :
    Option (ACode × VSet) → Option Code
  | none => none
  | some (ad, ld) =>
    let dead := VSet.toSortedVars (VSet.diff owned ld)
    let owned' := VSet.inter owned ld
    some (actionPrefix (decs dead) (place natCells succ Δ owned' imm ad))
end

/-- Select arguments at non-borrowed (`false`) positions according to `bs`. -/
def selectOwnedArgs : List Bool → List Arg → List Arg
  | _, [] => []
  | true :: bs, _ :: as => selectOwnedArgs bs as
  | false :: bs, a :: as => a :: selectOwnedArgs bs as
  | [], as => as

/-- Select arguments at borrowed (`true`) positions according to `bs`. -/
def selectBorrowedArgs : List Bool → List Arg → List Arg
  | _, [] => []
  | true :: bs, a :: as => a :: selectBorrowedArgs bs as
  | false :: bs, _ :: as => selectBorrowedArgs bs as
  | [], _ => []

mutual
/-- Size classes of reusable heap constructors allocated in a `Fir.Code` body. -/
def allocClassesCode : Fir.Code → VSet
  | .bind _ (.ctor c _) k =>
    let rest := allocClassesCode k
    match Ctx.validReuseCtor c with
    | some cls => Src.NatSet.insert rest cls
    | none => rest
  | .bind _ _ k => allocClassesCode k
  | .jp _ _ _ b k => VSet.union (allocClassesCode b) (allocClassesCode k)
  | .case _ alts d => VSet.union (allocClassesAlts alts) (allocClassesOpt d)
  | .jmp .. | .ret .. | .tcall .. | .trap => .leaf
def allocClassesAlts : List Fir.Alt → VSet
  | [] => .leaf
  | .mk _ b :: rest => VSet.union (allocClassesCode b) (allocClassesAlts rest)
def allocClassesOpt : Option Fir.Code → VSet
  | none => .leaf
  | some c => allocClassesCode c
end

mutual
/-- Whether variable `x` occurs free in a `Fir.Code` expression. -/
def firFreeIn (x : Var) : Fir.Code → Bool
  | .bind y r k => (rhsVars r).contains x || (y != x && firFreeIn x k)
  | .jp _ ps _ b k => (!ps.contains x && firFreeIn x b) || firFreeIn x k
  | .jmp _ args | .tcall _ args => (argVars args).contains x
  | .case s alts d => (s == x) || firFreeInAlts x alts || firFreeInOpt x d
  | .ret a => (argVars [a]).contains x
  | .trap => false

def firFreeInAlts (x : Var) : List Fir.Alt → Bool
  | [] => false
  | .mk _ b :: rest => firFreeIn x b || firFreeInAlts x rest

def firFreeInOpt (x : Var) : Option Fir.Code → Bool
  | none => false
  | some c => firFreeIn x c
end

/-- Peel leading `.proj x key j` bindings from a `Fir.Code` arm body. -/
def peelFirProjs (x : Var) (key : Key.CtorKey) (arity : Nat) : Fir.Code → Fir.Code
  | .bind _ (.proj y key' j) k =>
    if y == x && key' == key && j < arity then peelFirProjs x key arity k
    else .bind 0 (.proj y key' j) k
  | c => c

/-- Whether any arm of `alts` scrutinizing `x` can actually be FBIP-reset by `placeAltsFbip`:
non-Nat reusable heap constructor whose leading projections leave `x` dead and whose own arm
body allocates a constructor of that same size class. -/
def caseCanReset (ctors : List Lam.CtorInfo) (known : Lam.Known) (x : Var)
    (alts : List Fir.Alt) : Bool :=
  alts.any fun alt =>
    !(known.natZero == some alt.key || known.natSucc == some alt.key) &&
    match Fir.CtorInfo.ofKey ctors alt.key with
    | some c =>
      match Ctx.validReuseCtor c with
      | some cls =>
        let rest := peelFirProjs x alt.key c.arity alt.body
        !firFreeIn x rest && (allocClassesCode rest).contains cls
      | none => false
    | none => false

/-- Whether a `.proj x key idx` followed by `k` can be FBIP-reset by `placeFbip`/`placeFbipDeep`:
tag-0 (single-constructor `structure`) non-Nat reusable heap constructor whose leading projections
leave `x` dead and whose continuation allocates a constructor of that same size class.
Restricting to `tag == 0` avoids speculative `.proj`-resets on multi-constructor `tag > 0`
inductives (e.g., `List.cons` inside nested `match p :: ps, t :: ts`), which otherwise defeat
borrow inference and spill live tails on shared ASTs. -/
def projCanReset (ctors : List Lam.CtorInfo) (known : Lam.Known) (x : Var) (key : Key.CtorKey)
    (idx : Nat) (k : Fir.Code) : Bool :=
  !(known.natZero == some key || known.natSucc == some key) &&
  match Fir.CtorInfo.ofKey ctors key with
  | some c =>
    if c.tag == 0 && idx < c.arity then
      match Ctx.validReuseCtor c with
      | some cls =>
        let rest := peelFirProjs x key c.arity k
        !firFreeIn x rest && (allocClassesCode rest).contains cls
      | none => false
    else false
  | none => false

/-- Mark `(g, k)` as `true` in `moved`, returning `(moved', changed)`. -/
def setMoved (moved : BorrowSigs) (g idx : Nat) : BorrowSigs × Bool :=
  match moved.get? g with
  | none => (moved, false)
  | some ms =>
    if idx < ms.length && !ms.getD idx false then
      (moved.insert g (ms.set idx true), true)
    else (moved, false)

/-- Count occurrences of `.var v` in `args`. -/
def countVarArg (v : Var) : List Arg → Nat
  | [] => 0
  | .var w :: rest => (if w == v then 1 else 0) + countVarArg v rest
  | _ :: rest => countVarArg v rest

mutual
/-- Collect direct moved (last-use) and kept (live-after-call) non-self call arguments from
annotated `ACode`. -/
def collectDirectMovedKept (f : FunId) (st : BorrowSigs × BorrowSigs) : ACode → BorrowSigs × BorrowSigs
  | .bind _ (.call g args) k liveK =>
    let st :=
      if g != f then
        (args.zipIdx).foldl (fun (m, kp) (a, idx) =>
          match a with
          | .var v =>
            if !liveK.contains v && countVarArg v args == 1 then ((setMoved m g idx).1, kp)
            else (m, (setMoved kp g idx).1)
          | _ => (m, kp)) st
      else st
    collectDirectMovedKept f st k
  | .bind _ _ k _ => collectDirectMovedKept f st k
  | .jp _ _ _ b k _ _ _ => collectDirectMovedKept f (collectDirectMovedKept f st b) k
  | .case _ alts d => collectDirectMovedKeptOpt f (collectDirectMovedKeptAlts f st alts) d
  | .jmp .. | .ret _ | .tcall .. | .trap => st

def collectDirectMovedKeptAlts (f : FunId) (st : BorrowSigs × BorrowSigs) :
    List AAlt → BorrowSigs × BorrowSigs
  | [] => st
  | .mk _ b _ :: rest => collectDirectMovedKeptAlts f (collectDirectMovedKept f st b) rest

def collectDirectMovedKeptOpt (f : FunId) (st : BorrowSigs × BorrowSigs) :
    Option (ACode × VSet) → BorrowSigs × BorrowSigs
  | none => st
  | some (c, _) => collectDirectMovedKept f st c
end

mutual
/-- Propagate moved-argument and kept-argument flags across non-self tail calls. -/
def propTailMoved (f : FunId) (fMoved fKept : List Bool) (paramSrc : Src.NatMap Nat)
    (st : BorrowSigs × BorrowSigs × Bool) : Fir.Code → BorrowSigs × BorrowSigs × Bool
  | .bind x r k =>
    let paramSrc' := match r with
      | .arg (.var y) | .proj y _ _ =>
        match paramSrc.get? y with
        | some i => paramSrc.insert x i
        | none => paramSrc.erase x
      | _ => paramSrc.erase x
    propTailMoved f fMoved fKept paramSrc' st k
  | .jp _ ps _ b k =>
    let paramSrcB := ps.foldl (fun m p => m.erase p) paramSrc
    let st := propTailMoved f fMoved fKept paramSrcB st b
    propTailMoved f fMoved fKept paramSrc st k
  | .case _ alts d =>
    let st := propTailMovedAlts f fMoved fKept paramSrc st alts
    propTailMovedOpt f fMoved fKept paramSrc st d
  | .tcall g args =>
    if g != f then
      (args.zipIdx).foldl (fun (m, kp, ch) (a, idx) =>
        match a with
        | .var v =>
          let (isMovedArg, isKeptArg) := match paramSrc.get? v with
            | some i => (fMoved.getD i false, fKept.getD i false)
            | none => (true, false)
          let (m', ch1) :=
            if isMovedArg && countVarArg v args == 1 then setMoved m g idx else (m, false)
          let (kp', ch2) :=
            if isKeptArg || countVarArg v args > 1 then setMoved kp g idx else (kp, false)
          (m', kp', ch || ch1 || ch2)
        | _ => (m, kp, ch)) st
    else st
  | .jmp .. | .ret _ | .trap => st

def propTailMovedAlts (f : FunId) (fMoved fKept : List Bool) (paramSrc : Src.NatMap Nat)
    (st : BorrowSigs × BorrowSigs × Bool) : List Fir.Alt → BorrowSigs × BorrowSigs × Bool
  | [] => st
  | .mk _ b :: rest =>
    propTailMovedAlts f fMoved fKept paramSrc (propTailMoved f fMoved fKept paramSrc st b) rest

def propTailMovedOpt (f : FunId) (fMoved fKept : List Bool) (paramSrc : Src.NatMap Nat)
    (st : BorrowSigs × BorrowSigs × Bool) : Option Fir.Code → BorrowSigs × BorrowSigs × Bool
  | none => st
  | some c => propTailMoved f fMoved fKept paramSrc st c
end

def propTailMovedLoop (F : Fir.Program) : Nat → BorrowSigs → BorrowSigs → BorrowSigs × BorrowSigs
  | 0, moved, kept => (moved, kept)
  | fuel + 1, moved, kept =>
    let (moved', kept', changed) := (List.range F.size).foldl (fun st f =>
      match F.fun? f with
      | none => st
      | some fd =>
        let fMoved := st.1.getD f []
        let fKept := st.2.1.getD f []
        let paramSrc := (fd.params.zipIdx).foldl (fun m ((p, _), i) => m.insert p i) .leaf
        propTailMoved f fMoved fKept paramSrc st fd.body) (moved, kept, false)
    if changed then propTailMovedLoop F fuel moved' kept' else (moved', kept')

/-- Compute per-parameter moved-call-site flags: `moved[f][i] = true` iff `f` is exported or
non-self callers move parameter `i` without keeping it live after the call. Parameters that callers
keep live (`kept[f][i] = true`, e.g. read-only rule/lemma tables) stay `@borrowed` instead of
forcing pointless call-site `inc`s and failed FBIP `reset` checks. -/
def inferMovedParams (F : Fir.Program) : BorrowSigs :=
  let expSet := VSet.ofVars F.exports
  let initMoved : BorrowSigs := (List.range F.size).foldl (fun m f =>
    match F.fun? f with
    | none => m
    | some fd =>
      let b := expSet.contains f
      m.insert f (List.replicate fd.params.length b)) .leaf
  let initKept : BorrowSigs := (List.range F.size).foldl (fun m f =>
    match F.fun? f with
    | none => m
    | some fd => m.insert f (List.replicate fd.params.length false)) .leaf
  let (directMoved, directKept) := (List.range F.size).foldl (fun st f =>
    match F.fun? f with
    | none => st
    | some fd => collectDirectMovedKept f st (annotate .leaf fd.body).1) (initMoved, initKept)
  let (moved', kept') := propTailMovedLoop F 16 directMoved directKept
  (List.range F.size).foldl (fun m f =>
    match F.fun? f with
    | none => m
    | some fd =>
      if expSet.contains f then m.insert f (List.replicate fd.params.length true)
      else
        let fm := moved'.getD f []
        let fk := kept'.getD f []
        let res := (List.range fd.params.length).map fun i =>
          let c := fd.contracts.getD i .many
          if c.isBorrowed then false
          else fm.getD i false && !fk.getD i false
        m.insert f res) .leaf

/-- Clear `(f, idx)` to `false` in `borrows`, returning `(borrows', changed)`. -/
def clearBorrow (borrows : BorrowSigs) (f idx : Nat) : BorrowSigs × Bool :=
  match borrows.get? f with
  | none => (borrows, false)
  | some bs =>
    if bs.getD idx false then
      (borrows.insert f (bs.set idx false), true)
    else (borrows, false)

/-- Clear `(f, i)` for every variable `v` in `args` whose `pbrwSrc` records `(f, i)`
(optionally restricted to `direct` aliases and/or `fMoved` parameters). -/
def clearArgsBorrows (f : FunId) (pbrwSrc : Src.NatMap Nat) (directOnly : Bool) (direct : VSet)
    (onlyMoved : Bool) (fMoved : List Bool)
    (args : List Arg) (st : BorrowSigs × Bool) : BorrowSigs × Bool :=
  args.foldl (fun acc a =>
    match a with
    | .var v =>
      match pbrwSrc.get? v with
      | some i =>
        if (!directOnly || direct.contains v) && (!onlyMoved || fMoved.getD i false) then
          clearBorrow acc.1 f i |>.map id (acc.2 || ·)
        else acc
      | none => acc
    | _ => acc) st

/-- Clear `(f, i)` for a single variable if present in `pbrwSrc`. -/
def clearVarBorrow (f : FunId) (pbrwSrc : Src.NatMap Nat) (directOnly : Bool) (direct : VSet)
    (onlyMoved : Bool) (fMoved : List Bool)
    (v : Var) (st : BorrowSigs × Bool) : BorrowSigs × Bool :=
  match pbrwSrc.get? v with
  | some i =>
    if (!directOnly || direct.contains v) && (!onlyMoved || fMoved.getD i false) then
      let (b', ch) := clearBorrow st.1 f i
      (b', st.2 || ch)
    else st
  | none => st

/-- Check arguments of a `.call` or `.tcall` to callee `g` against `borrows`:
* owned callee positions force any moved borrowed param of `f` to become owned;
* for tail calls (`isTail = true`), borrowed callee positions whose argument is neither immediate
  nor derived from a borrowed param of `f` force the *callee's* parameter to become owned. -/
def checkCallArgsBorrow (f g : FunId) (isTail : Bool) (fMoved : List Bool) (imm direct : VSet)
    (pbrwSrc : Src.NatMap Nat) (args : List Arg) (st : BorrowSigs × Bool)
    (skipImm : Bool := false) : BorrowSigs × Bool :=
  let gbs := st.1.getD g []
  (args.zipIdx).foldl (fun acc (a, k) =>
    let isCalleeBrw := gbs.getD k false
    if isCalleeBrw then
      if isTail then
        match a with
        | .var v =>
          if !imm.contains v && !pbrwSrc.contains v then
            let (b', ch) := clearBorrow acc.1 g k
            (b', acc.2 || ch)
          else acc
        | _ => acc
      else acc
    else
      match a with
      | .var v =>
        if skipImm && imm.contains v then acc
        else clearVarBorrow f pbrwSrc false direct true fMoved v acc
      | _ => acc) st

/-- Apply `primImmArgs` to `imm` only (matching `Ctx.immArgs`). -/
def addPrimImm : List Bool → List Arg → VSet → VSet
  | true :: ms, .var v :: as, imm => addPrimImm ms as (Src.NatSet.insert imm v)
  | _ :: ms, _ :: as, imm => addPrimImm ms as imm
  | _, _, imm => imm

mutual
/-- One pass over `fd.body` clearing any borrow flags invalidated by consuming uses,
FBIP-resettable scrutiny (kept owned for reuse), or non-caller-backed tail calls. -/
def refineBorrowCode (ctors : List Lam.CtorInfo) (known : Lam.Known) (f : FunId)
    (allowReuse : Bool) (fMoved : List Bool) (imm direct : VSet) (pbrwSrc : Src.NatMap Nat)
    (st : BorrowSigs × Bool) (skipImm : Bool := false) (natCells : Bool := false) :
    Fir.Code → BorrowSigs × Bool
  | .bind x r k =>
    match r with
    | .arg (.var y) =>
      if imm.contains y then
        refineBorrowCode ctors known f allowReuse fMoved (Src.NatSet.insert imm x) direct pbrwSrc st skipImm natCells k
      else
        let pbrwSrc' := match pbrwSrc.get? y with
          | some i => pbrwSrc.insert x i
          | none => pbrwSrc
        let direct' := if direct.contains y then Src.NatSet.insert direct x else direct
        refineBorrowCode ctors known f allowReuse fMoved imm direct' pbrwSrc' st skipImm natCells k
    | .arg _ =>
      refineBorrowCode ctors known f allowReuse fMoved (Src.NatSet.insert imm x) direct pbrwSrc st skipImm natCells k
    | .ctor c args =>
      if c.arity == 0 then
        refineBorrowCode ctors known f allowReuse fMoved (Src.NatSet.insert imm x) direct pbrwSrc st skipImm natCells k
      else
        let st := clearArgsBorrows f pbrwSrc false direct true fMoved args st
        refineBorrowCode ctors known f allowReuse fMoved imm direct pbrwSrc st skipImm natCells k
    | .call g args =>
      let st := checkCallArgsBorrow f g false fMoved imm direct pbrwSrc args st skipImm
      refineBorrowCode ctors known f allowReuse fMoved imm direct pbrwSrc st skipImm natCells k
    | .proj y key idx =>
      if natCells && known.natSucc == some key && idx == 0 then
        refineBorrowCode ctors known f allowReuse fMoved imm direct pbrwSrc st skipImm natCells k
      else if imm.contains y then
        refineBorrowCode ctors known f allowReuse fMoved (Src.NatSet.insert imm x) direct pbrwSrc st skipImm natCells k
      else
        let st := if allowReuse && projCanReset ctors known y key idx k then
          clearVarBorrow f pbrwSrc true direct true fMoved y st else st
        let pbrwSrc' := match pbrwSrc.get? y with
          | some i => pbrwSrc.insert x i
          | none => pbrwSrc
        refineBorrowCode ctors known f allowReuse fMoved imm direct pbrwSrc' st skipImm natCells k
    | .prim (.arr op) args =>
      let sig := arrSig op
      let consumeArgs := selectArrUse .consume sig.args args
      let st := clearArgsBorrows f pbrwSrc false direct false fMoved consumeArgs st
      let imm' := match sig.result with
        | .imm => Src.NatSet.insert imm x
        | _ => imm
      refineBorrowCode ctors known f allowReuse fMoved imm' direct pbrwSrc st skipImm natCells k
    | .prim op args =>
      let imm' :=
        if natCells then
          if (cellsSig op args.length).result == .imm then Src.NatSet.insert imm x else imm
        else
          Src.NatSet.insert (addPrimImm (primImmArgs op args.length) args imm) x
      refineBorrowCode ctors known f allowReuse fMoved imm' direct pbrwSrc st skipImm natCells k
  | .jp _ _ _ body k =>
    let st := refineBorrowCode ctors known f allowReuse fMoved imm direct pbrwSrc st skipImm natCells body
    refineBorrowCode ctors known f allowReuse fMoved imm direct pbrwSrc st skipImm natCells k
  | .jmp _ args =>
    clearArgsBorrows f pbrwSrc false direct true fMoved args st
  | .case x alts d =>
    let st := if allowReuse && caseCanReset ctors known x alts then
      clearVarBorrow f pbrwSrc true direct true fMoved x st else st
    let st := refineBorrowAlts ctors known f allowReuse fMoved imm direct pbrwSrc st skipImm natCells alts
    refineBorrowOpt ctors known f allowReuse fMoved imm direct pbrwSrc st skipImm natCells d
  | .ret a =>
    clearArgsBorrows f pbrwSrc false direct true fMoved [a] st
  | .tcall g args =>
    checkCallArgsBorrow f g true fMoved imm direct pbrwSrc args st skipImm
  | .trap => st

def refineBorrowAlts (ctors : List Lam.CtorInfo) (known : Lam.Known) (f : FunId)
    (allowReuse : Bool) (fMoved : List Bool) (imm direct : VSet) (pbrwSrc : Src.NatMap Nat)
    (st : BorrowSigs × Bool) (skipImm : Bool := false) (natCells : Bool := false) :
    List Fir.Alt → BorrowSigs × Bool
  | [] => st
  | .mk _ body :: rest =>
    let st := refineBorrowCode ctors known f allowReuse fMoved imm direct pbrwSrc st skipImm natCells body
    refineBorrowAlts ctors known f allowReuse fMoved imm direct pbrwSrc st skipImm natCells rest

def refineBorrowOpt (ctors : List Lam.CtorInfo) (known : Lam.Known) (f : FunId)
    (allowReuse : Bool) (fMoved : List Bool) (imm direct : VSet) (pbrwSrc : Src.NatMap Nat)
    (st : BorrowSigs × Bool) (skipImm : Bool := false) (natCells : Bool := false) :
    Option Fir.Code → BorrowSigs × Bool
  | none => st
  | some c => refineBorrowCode ctors known f allowReuse fMoved imm direct pbrwSrc st skipImm natCells c
end

/-- One full program sweep of interprocedural borrow refinement. -/
def refineBorrowPass (F : Fir.Program) (allowReuse : Bool) (moved : BorrowSigs) (borrows : BorrowSigs)
    (skipImm : Bool := false) (natCells : Bool := false) : BorrowSigs × Bool :=
  (List.range F.size).foldl (fun st f =>
    match F.fun? f with
    | none => st
    | some fd =>
      let bs := st.1.getD f []
      let fMoved := moved.getD f []
      let (pbrwSrc, direct) := (fd.params.zipIdx).foldl (fun (pm, dm) ((p, _), i) =>
        if bs.getD i false then (pm.insert p i, Src.NatSet.insert dm p) else (pm, dm)) (.leaf, .leaf)
      refineBorrowCode F.ctors F.known f allowReuse fMoved .leaf direct pbrwSrc st skipImm natCells fd.body) (borrows, false)

def borrowFixLoop (F : Fir.Program) (allowReuse : Bool) (moved : BorrowSigs)
    (skipImm : Bool := false) (natCells : Bool := false) : Nat → BorrowSigs → BorrowSigs
  | 0, borrows => borrows
  | fuel + 1, borrows =>
    let (borrows', changed) := refineBorrowPass F allowReuse moved borrows skipImm natCells
    if changed then borrowFixLoop F allowReuse moved skipImm natCells fuel borrows' else borrows'

/-- Total fuel-bounded interprocedural borrow inference. Starts optimistic (`true`) on every
parameter of every non-exported function and monotonically clears parameters to `false` (owned)
until fixpoint. Exported functions always own all parameters. When `allowReuse = false`
(array-using programs without `reset`/`reuse`), `case` scrutiny never forces a borrow to owned. -/
def inferBorrowsWith (F : Fir.Program) (allowReuse : Bool) (natCells : Bool := false) : BorrowSigs :=
  let expSet := VSet.ofVars F.exports
  let init : BorrowSigs := (List.range F.size).foldl (fun m f =>
    match F.fun? f with
    | none => m
    | some fd =>
      let isExp := expSet.contains f
      let bs := (List.range fd.params.length).map fun i =>
        let c := fd.contracts.getD i .many
        !isExp && !(c.isUnique && !c.isBorrowed)
      m.insert f bs) .leaf
  let moved := inferMovedParams F
  let fuel := 64
  borrowFixLoop F allowReuse moved false natCells fuel init

/-- Default interprocedural borrow inference (preserving FBIP-resettable scrutiny as owned). -/
def inferBorrows (F : Fir.Program) : BorrowSigs :=
  inferBorrowsWith F true

mutual
/-- Whether epoch-borrowed variables `brw` can remain un-incremented through `ac` with zero
`inc`/`dec`: no intervening release (`Action.dec`, releasing primitive, `.call`, or `.reset`/
`.dropSlot`) occurs while any member of `brw` stays live, and no member of `brw` is consumed.
Handles `case` arms (when no owned drop or slot drop occurs before the arm's last use) and
non-releasing reads (`arrSize`, `arrGet`, `proj`, scalar primitives). -/
def canBorrowProjWith (borrows : BorrowSigs) (natCells : Bool) (succ : Option Key.CtorKey)
    (hasSlots : Bool) (owned pbrw brw : VSet) : ACode → Bool
  | .case _ alts d =>
    canBorrowProjAlts borrows natCells succ hasSlots owned pbrw brw alts &&
    canBorrowProjOpt borrows natCells succ hasSlots owned pbrw brw d
  | .bind y (.prim (.arr op) args) k liveK =>
    let sig := arrSig op
    let consumeArgs := selectArrUse .consume sig.args args
    let readArgs := selectArrUse .read sig.args args
    let keepAlive := VSet.union liveK (VSet.ofVars (argVars readArgs))
    if (argVars consumeArgs).any brw.contains || !VSet.subset owned keepAlive then
      false
    else
      let brwAfter := VSet.inter brw liveK
      if VSet.isEmpty brwAfter then
        true
      else
        !sig.release && !brw.contains y && VSet.subset owned liveK &&
        match sig.result with
        | .imm => canBorrowProjWith borrows natCells succ hasSlots owned pbrw brwAfter k
        | .borrowed _ =>
          let ownedNext := if liveK.contains y then Src.NatSet.insert owned y else owned
          canBorrowProjWith borrows natCells succ hasSlots ownedNext pbrw brwAfter k
        | .fresh _ =>
          liveK.contains y &&
          canBorrowProjWith borrows natCells succ hasSlots (Src.NatSet.insert owned y) pbrw brwAfter k
  | .bind y (.prim op args) k liveK =>
    if natCells then
      let sig := cellsSig op args.length
      let brwAfter := VSet.inter brw liveK
      if VSet.isEmpty brwAfter then
        true
      else
        !brw.contains y && VSet.subset owned liveK &&
        match sig.result with
        | .imm => canBorrowProjWith borrows natCells succ hasSlots owned pbrw brwAfter k
        | .fresh _ =>
          liveK.contains y &&
          canBorrowProjWith borrows natCells succ hasSlots (Src.NatSet.insert owned y) pbrw brwAfter k
        | .borrowed _ => false
    else
      let immHit := ((primImmArgs op args.length).zip args).foldl (init := (.leaf : VSet)) fun acc (m, a) =>
        match m, a with
        | true, .var v => Src.NatSet.insert acc v
        | _, _ => acc
      let brwAfter := VSet.diff (VSet.inter brw liveK) immHit
      if VSet.isEmpty brwAfter then
        true
      else
        !brw.contains y && VSet.subset owned liveK &&
        canBorrowProjWith borrows natCells succ hasSlots owned pbrw brwAfter k
  | .bind y (.proj z key idx) k liveK =>
    if natCells && succ == some key && idx == 0 then
      let brwAfter := VSet.inter brw liveK
      if VSet.isEmpty brwAfter then
        true
      else
        !brw.contains y && VSet.subset owned liveK && liveK.contains y &&
        canBorrowProjWith borrows natCells succ hasSlots (Src.NatSet.insert owned y) pbrw brwAfter k
    else
      let brwAfter := VSet.inter brw liveK
      if VSet.isEmpty brwAfter then
        true
      else
        !brw.contains y && VSet.subset owned liveK &&
        let pbrwNext := if pbrw.contains z then Src.NatSet.insert pbrw y else pbrw
        let ownedNext :=
          if !pbrw.contains z && liveK.contains y then Src.NatSet.insert owned y else owned
        canBorrowProjWith borrows natCells succ hasSlots ownedNext pbrwNext brwAfter k
  | .bind y (.arg (.lit _)) k liveK =>
    let brwAfter := VSet.inter brw liveK
    VSet.isEmpty brwAfter ||
      (!brw.contains y && canBorrowProjWith borrows natCells succ hasSlots owned pbrw brwAfter k)
  | .bind y (.arg .erased) k liveK =>
    let brwAfter := VSet.inter brw liveK
    VSet.isEmpty brwAfter ||
      (!brw.contains y && canBorrowProjWith borrows natCells succ hasSlots owned pbrw brwAfter k)
  | .bind y (.ctor c _) k liveK =>
    c.arity == 0 &&
    let brwAfter := VSet.inter brw liveK
    VSet.isEmpty brwAfter ||
      (!brw.contains y && canBorrowProjWith borrows natCells succ hasSlots owned pbrw brwAfter k)
  | .trap => true
  | _ => false

def canBorrowProjAlts (borrows : BorrowSigs) (natCells : Bool) (succ : Option Key.CtorKey)
    (hasSlots : Bool) (owned pbrw brw : VSet) : List AAlt → Bool
  | [] => true
  | .mk _ ab lb :: rest =>
    let brwArm := VSet.inter brw lb
    (VSet.isEmpty brwArm ||
      (!hasSlots && VSet.subset owned lb &&
        canBorrowProjWith borrows natCells succ hasSlots owned pbrw brwArm ab)) &&
    canBorrowProjAlts borrows natCells succ hasSlots owned pbrw brw rest

def canBorrowProjOpt (borrows : BorrowSigs) (natCells : Bool) (succ : Option Key.CtorKey)
    (hasSlots : Bool) (owned pbrw brw : VSet) : Option (ACode × VSet) → Bool
  | none => true
  | some (ad, ld) =>
    let brwArm := VSet.inter brw ld
    VSet.isEmpty brwArm ||
      (!hasSlots && VSet.subset owned ld &&
        canBorrowProjWith borrows natCells succ hasSlots owned pbrw brwArm ad)
end

/-- Whether freshly projected or `arrGet`-borrowed variable `x` can stay epoch-borrowed with
zero `inc`/`dec`. -/
def canBorrowProj (owned : VSet) (x : Var) (ac : ACode) (borrows : BorrowSigs := .leaf)
    (natCells : Bool := false) (succ : Option Key.CtorKey := none)
    (pbrw : VSet := .leaf) (hasSlots : Bool := false) : Bool :=
  canBorrowProjWith borrows natCells succ hasSlots owned pbrw (Src.NatSet.insert .leaf x) ac

mutual
def placeWith (borrows : BorrowSigs) (Δ : Src.NatMap VSet) (owned imm pbrw : VSet)
    (ensureVars : VSet := .leaf) (natCells : Bool := false)
    (succ : Option Key.CtorKey := none) : ACode → Code
  | .bind x r k liveK =>
    match r with
    | .proj y key idx =>
      if natCells && succ == some key && idx == 0 then
        let (pre, post, owned', imm') := sigActions owned imm liveK succSig x [.var y]
        actionPrefix pre (.bind x r (actionPrefix post (placeWith borrows Δ owned' imm' pbrw ensureVars natCells succ k)))
      else if imm.contains y then
        .bind x r (placeWith borrows Δ owned (Src.NatSet.insert imm x) pbrw ensureVars natCells succ k)
      else if pbrw.contains y then
        let dead := VSet.toSortedVars (VSet.diff owned liveK)
        let owned' := VSet.inter owned liveK
        .bind x r (actionPrefix (decs dead) (placeWith borrows Δ owned' imm (Src.NatSet.insert pbrw x) ensureVars natCells succ k))
      else
        if liveK.contains x && canBorrowProj owned x k borrows natCells succ pbrw false then
          .bind x r (placeWith borrows Δ owned imm pbrw ensureVars natCells succ k)
        else
          let dead := VSet.toSortedVars (VSet.diff owned liveK)
          let (owned, incs) :=
            if liveK.contains x then
              (Src.NatSet.insert owned x, [Action.inc x 1])
            else (owned, [])
          let owned' := VSet.inter owned liveK
          .bind x r (actionPrefix (incs ++ decs dead) (placeWith borrows Δ owned' imm pbrw ensureVars natCells succ k))
    | .prim (.arr op) args =>
      let sig := arrSig op
      let consumeArgs := selectArrUse .consume sig.args args
      let readArgs := selectArrUse .read sig.args args
      let keepAlive := VSet.union liveK (VSet.ofVars (argVars readArgs))
      let (incs, ownedAfterTake) := consume owned imm keepAlive consumeArgs
      let deadBefore := VSet.toSortedVars (VSet.diff ownedAfterTake keepAlive)
      let ownedAcross := VSet.inter ownedAfterTake keepAlive
      let deadAfter := VSet.toSortedVars (VSet.diff ownedAcross liveK)
      let ownedKeep := VSet.inter ownedAcross liveK
      match sig.result with
      | .imm =>
        actionPrefix (decs deadBefore ++ incs)
          (.bind x r (actionPrefix (decs deadAfter)
            (placeWith borrows Δ ownedKeep (Src.NatSet.insert imm x) pbrw ensureVars natCells succ k)))
      | .fresh _ =>
        let (ownedNext, post) :=
          if liveK.contains x then (Src.NatSet.insert ownedKeep x, decs deadAfter)
          else (ownedKeep, Action.dec x :: decs deadAfter)
        actionPrefix (decs deadBefore ++ incs)
          (.bind x r (actionPrefix post (placeWith borrows Δ ownedNext imm pbrw ensureVars natCells succ k)))
      | .borrowed _ =>
        let (ownedNext, post) :=
          if liveK.contains x && !(deadAfter.isEmpty && canBorrowProj ownedKeep x k borrows natCells succ pbrw false) then
            (Src.NatSet.insert ownedKeep x, Action.inc x 1 :: decs deadAfter)
          else (ownedKeep, decs deadAfter)
        actionPrefix (decs deadBefore ++ incs)
          (.bind x r (actionPrefix post (placeWith borrows Δ ownedNext imm pbrw ensureVars natCells succ k)))
    | .prim op args =>
      if natCells then
        let (pre, post, owned', imm') :=
          sigActions owned imm liveK (cellsSig op args.length) x args
        actionPrefix pre (.bind x r (actionPrefix post (placeWith borrows Δ owned' imm' pbrw ensureVars natCells succ k)))
      else
        let (owned, imm) := applyPrimImm (primImmArgs op args.length) args (owned, imm)
        let imm := Src.NatSet.insert imm x
        let dead := VSet.toSortedVars (VSet.diff owned liveK)
        let owned' := VSet.inter owned liveK
        .bind x r (actionPrefix (decs dead) (placeWith borrows Δ owned' imm pbrw ensureVars natCells succ k))
    | .arg (.var y) =>
      if imm.contains y then
        .bind x r (placeWith borrows Δ owned (Src.NatSet.insert imm x) pbrw ensureVars natCells succ k)
      else if ensureVars.contains x && liveK.contains x then
        let (incs, owned1) := consume owned imm liveK [.var y]
        let dead := VSet.toSortedVars (VSet.diff owned1 liveK)
        let owned2 := Src.NatSet.insert (VSet.inter owned1 liveK) x
        actionPrefix (decs dead ++ incs)
          (.ensureUnique x y (placeWith borrows Δ owned2 imm pbrw ensureVars natCells succ k))
      else if !owned.contains y && pbrw.contains y then
        let dead := VSet.toSortedVars (VSet.diff owned liveK)
        let owned' := VSet.inter owned liveK
        .bind x r (actionPrefix (decs dead) (placeWith borrows Δ owned' imm (Src.NatSet.insert pbrw x) ensureVars natCells succ k))
      else
        let (incs, owned) := consume owned imm liveK [.var y]
        let (owned, post) :=
          if liveK.contains x then (Src.NatSet.insert owned x, [])
          else (owned, [Action.dec x])
        actionPrefix incs (.bind x r (actionPrefix post (placeWith borrows Δ owned imm pbrw ensureVars natCells succ k)))
    | .arg _ =>
      .bind x r (placeWith borrows Δ owned (Src.NatSet.insert imm x) pbrw ensureVars natCells succ k)
    | .ctor c args =>
      if c.arity == 0 then
        .bind x r (placeWith borrows Δ owned (Src.NatSet.insert imm x) pbrw ensureVars natCells succ k)
      else
        let (incs, owned) := consume owned imm liveK args
        let dead := VSet.toSortedVars (VSet.diff owned liveK)
        let owned := VSet.inter owned liveK
        let (owned, post) :=
          if liveK.contains x then (Src.NatSet.insert owned x, [])
          else (owned, [Action.dec x])
        actionPrefix (decs dead ++ incs) (.bind x r (actionPrefix post (placeWith borrows Δ owned imm pbrw ensureVars natCells succ k)))
    | .call f args =>
      let bs := borrows.getD f []
      let ownedArgs := selectOwnedArgs bs args
      let borrowedArgs := selectBorrowedArgs bs args
      let keepAlive := VSet.union liveK (VSet.ofVars (argVars borrowedArgs))
      let (incs, ownedAfterTake) := consume owned imm keepAlive ownedArgs
      let deadBefore := VSet.toSortedVars (VSet.diff ownedAfterTake keepAlive)
      let ownedAcross := VSet.inter ownedAfterTake keepAlive
      let deadAfter := VSet.toSortedVars (VSet.diff ownedAcross liveK)
      let ownedAfterCall := VSet.inter ownedAcross liveK
      let (ownedFinal, post) :=
        if liveK.contains x then (Src.NatSet.insert ownedAfterCall x, decs deadAfter)
        else (ownedAfterCall, Action.dec x :: decs deadAfter)
      actionPrefix (decs deadBefore ++ incs) (.bind x r (actionPrefix post (placeWith borrows Δ ownedFinal imm pbrw ensureVars natCells succ k)))
  | .jp j ps rec body k captured liveBody liveK =>
    let captured := captured.filter (fun c => !imm.contains c && !pbrw.contains c)
    let capturedSet := VSet.ofVars captured
    let ownedBody := VSet.addVars capturedSet ps
    let deadBody := VSet.toSortedVars (VSet.diff ownedBody liveBody)
    let ownedBody' := VSet.inter ownedBody liveBody
    let Δbody := if rec then Δ.insert j capturedSet else Δ
    let bodyCode := actionPrefix (decs deadBody) (placeWith borrows Δbody ownedBody' imm pbrw ensureVars natCells succ body)
    let deadK := VSet.toSortedVars (VSet.diff owned liveK)
    let ownedK := VSet.inter owned liveK
    let kCode := actionPrefix (decs deadK) (placeWith borrows (Δ.insert j capturedSet) ownedK imm pbrw ensureVars natCells succ k)
    .jp j ps captured rec bodyCode kCode
  | .jmp j args =>
    let keep := Δ.getD j .leaf
    let (incs, owned) := consume owned imm keep args
    let dead := VSet.toSortedVars (VSet.diff owned keep)
    actionPrefix (incs ++ decs dead) (.jmp j args)
  | .case x alts d =>
    .case x (placeAltsWith borrows Δ owned imm pbrw ensureVars natCells succ alts)
      (placeOptWith borrows Δ owned imm pbrw ensureVars natCells succ d)
  | .ret a =>
    let (incs, owned) := consume owned imm .leaf [a]
    actionPrefix (incs ++ decs (VSet.toSortedVars owned)) (.ret a)
  | .tcall f args =>
    let bs := borrows.getD f []
    let ownedArgs := selectOwnedArgs bs args
    let (incs, owned) := consume owned imm .leaf ownedArgs
    actionPrefix (incs ++ decs (VSet.toSortedVars owned)) (.tcall f args)
  | .trap => .trap

def placeAltsWith (borrows : BorrowSigs) (Δ : Src.NatMap VSet) (owned imm pbrw : VSet)
    (ensureVars : VSet := .leaf) (natCells : Bool := false)
    (succ : Option Key.CtorKey := none) : List AAlt → List Alt
  | [] => []
  | .mk key ab lb :: rest =>
    let dead := VSet.toSortedVars (VSet.diff owned lb)
    let owned' := VSet.inter owned lb
    .mk key (actionPrefix (decs dead) (placeWith borrows Δ owned' imm pbrw ensureVars natCells succ ab)) ::
      placeAltsWith borrows Δ owned imm pbrw ensureVars natCells succ rest

def placeOptWith (borrows : BorrowSigs) (Δ : Src.NatMap VSet) (owned imm pbrw : VSet)
    (ensureVars : VSet := .leaf) (natCells : Bool := false)
    (succ : Option Key.CtorKey := none) : Option (ACode × VSet) → Option Code
  | none => none
  | some (ad, ld) =>
    let dead := VSet.toSortedVars (VSet.diff owned ld)
    let owned' := VSet.inter owned ld
    some (actionPrefix (decs dead) (placeWith borrows Δ owned' imm pbrw ensureVars natCells succ ad))
end

/-- Place `inc`/`dec` on one pre-annotated FIR function body using liveness and interprocedural borrow masks. -/
def liveBodyWithAnnotated (borrows : BorrowSigs) (selfBorrows : List Bool) (params : List Var)
    (ab : ACode) (lb : VSet) (ensureVars : VSet := .leaf)
    (natCells : Bool := false) (succ : Option Key.CtorKey := none) : Code :=
  let owned := VSet.ofVars (Ctx.entryOwned params selfBorrows)
  let pbrw := VSet.ofVars (Ctx.entryBorrowed params selfBorrows)
  let dead := VSet.toSortedVars (VSet.diff owned lb)
  let owned' := VSet.inter owned lb
  actionPrefix (decs dead) (placeWith borrows .leaf owned' .leaf pbrw ensureVars natCells succ ab)

/-- Place `inc`/`dec` on one FIR function body using liveness and interprocedural borrow masks. -/
def liveBodyWith (borrows : BorrowSigs) (selfBorrows : List Bool) (params : List Var)
    (body : Fir.Code) (natCells : Bool := false) (succ : Option Key.CtorKey := none) : Code :=
  let (ab, lb) := annotate .leaf body
  liveBodyWithAnnotated borrows selfBorrows params ab lb .leaf natCells succ

/-- Map a `Src.NatMap` preserving its exact trie shape while passing each entry's key. -/
def mapWithKeyAux {α β : Type} (f : Nat → α → β) : Nat → Nat → Src.NatMap α → Src.NatMap β
  | _, _, .leaf => .leaf
  | k, w, .node v z o =>
    .node (v.map (f k)) (mapWithKeyAux f k (2 * w) z) (mapWithKeyAux f (k + w) (2 * w) o)

/-! ## Track A4: Interprocedural `@[unique]` inference and FBIP `reset`/`reuse` placement -/

/-- Clear param `idx`'s `@[unique]` flag for function `f` in `uniqs`. -/
def clearParamUniq (uniqs : UniqSigs) (f idx : Nat) : UniqSigs × Bool :=
  match uniqs.get? f with
  | none => (uniqs, false)
  | some (us, retU) =>
    if us.getD idx false then
      (uniqs.insert f (us.set idx false, retU), true)
    else (uniqs, false)

/-- Clear `retUnique` for function `f` in `uniqs`. -/
def clearRetUniq (uniqs : UniqSigs) (f : Nat) : UniqSigs × Bool :=
  match uniqs.get? f with
  | none => (uniqs, false)
  | some (us, retU) =>
    if retU then (uniqs.insert f (us, false), true) else (uniqs, false)

/-- Check call/tcall arguments against callee `g`'s `@[unique]` parameter mask, clearing any
position that is not guaranteed uniquely moved (or immediate). Returns `(uniqs', changed, uniqVarsAfter)`. -/
def checkCallArgsUniq (borrows : BorrowSigs) (g : FunId) (imm uniq : VSet)
    (keepAlive : VSet) (args : List Arg) (st : UniqSigs × Bool) : UniqSigs × Bool × VSet :=
  let bs := borrows.getD g []
  let ownedArgs := selectOwnedArgs bs args
  let counts := countNonImmArgs imm ownedArgs
  let (st', uniq') := (args.zipIdx).foldl (fun (acc, u) (a, idx) =>
    let isBrw := bs.getD idx false
    let isCalleeUniq := (acc.1.getD g ([], false)).1.getD idx false
    match a with
    | .var v =>
      if isBrw then
        (acc, VSet.eraseP u v)
      else
        let ok := imm.contains v || (u.contains v && !keepAlive.contains v && counts.getD v 0 == 1)
        let acc' :=
          if isCalleeUniq && !ok then
            let (m', ch) := clearParamUniq acc.1 g idx
            (m', acc.2 || ch)
          else acc
        (acc', VSet.eraseP u v)
    | _ => (acc, u)) (st, uniq)
  (st'.1, st'.2, uniq')

mutual
/-- Seed every `.jp j ps` in `ACode` with optimistic all-`true` `@[unique]` parameter masks. -/
def seedACodeJUniq (acc : JUniq) : ACode → JUniq
  | .bind _ _ k _ => seedACodeJUniq acc k
  | .jp j ps _ body k _ _ _ =>
    let acc1 := acc.insert j (List.replicate ps.length true)
    seedACodeJUniq (seedACodeJUniq acc1 body) k
  | .case _ alts d => seedACodeJUniqOpt (seedACodeJUniqAlts acc alts) d
  | .jmp .. | .ret .. | .tcall .. | .trap => acc

def seedACodeJUniqAlts (acc : JUniq) : List AAlt → JUniq
  | [] => acc
  | .mk _ ab _ :: rest => seedACodeJUniqAlts (seedACodeJUniq acc ab) rest

def seedACodeJUniqOpt (acc : JUniq) : Option (ACode × VSet) → JUniq
  | none => acc
  | some (ac, _) => seedACodeJUniq acc ac
end

/-- Clear join-parameter `@[unique]` bit `idx` of join `j` in `ju` if currently `true`. -/
def clearJoinParamUniq (ju : JUniq) (j : JoinId) (idx : Nat) : JUniq × Bool :=
  let us := ju.getD j []
  if us.getD idx false then
    (ju.insert j (us.set idx false), true)
  else (ju, false)

/-- Check `.jmp j args` against join `j`'s `@[unique]` mask in `ju`, clearing any position jumped
to with a non-unique, duplicated, or captured variable. -/
def checkJmpArgsUniq (imm uniq : VSet) (captured : List Var) (j : JoinId) (args : List Arg)
    (ju : JUniq) : JUniq × Bool :=
  let us := ju.getD j []
  if us.isEmpty then (ju, false)
  else
    let capSet := VSet.ofVars captured
    let counts := countNonImmArgs imm args
    args.zipIdx.foldl (fun (acc : JUniq × Bool) (a, idx) =>
      match a with
      | .var v =>
        if imm.contains v then acc
        else
          let ok := uniq.contains v && counts.getD v 0 == 1 && !capSet.contains v
          if !ok then
            let (ju', ch) := clearJoinParamUniq acc.1 j idx
            (ju', acc.2 || ch)
          else acc
      | _ => acc) (ju, false)

mutual
/-- One pass over annotated `ACode` refining `uniqs` (`@[unique]` params, `retUnique`, and
per-function join-point `@[unique]` masks `ju`). -/
def refineUniqCodeJ (borrows : BorrowSigs) (arrUniqueOk : Bool) (f : FunId)
    (jCaps : Src.NatMap (List Var)) (ensureVars : VSet) (imm uniq : VSet)
    (st : UniqSigs × JUniq × Bool) (natCells : Bool := false)
    (succ : Option Key.CtorKey := none) : ACode → UniqSigs × JUniq × Bool
  | .bind x r k liveK =>
    match r with
    | .proj y key idx =>
      if natCells && succ == some key && idx == 0 then
        refineUniqCodeJ borrows arrUniqueOk f jCaps ensureVars imm uniq st natCells succ k
      else if imm.contains y then
        refineUniqCodeJ borrows arrUniqueOk f jCaps ensureVars (Src.NatSet.insert imm x) (Src.NatSet.insert uniq x) st natCells succ k
      else
        refineUniqCodeJ borrows arrUniqueOk f jCaps ensureVars imm uniq st natCells succ k
    | .prim (.arr op) args =>
      let sig := arrSig op
      let consumeArgs := selectArrUse .consume sig.args args
      let uniq1 := (argVars consumeArgs).foldl (fun u v => VSet.eraseP u v) uniq
      let (imm', uniq') := match sig.result with
        | .imm => (Src.NatSet.insert imm x, Src.NatSet.insert uniq1 x)
        | .fresh true =>
          if arrUniqueOk then (imm, Src.NatSet.insert uniq1 x) else (imm, uniq1)
        | .fresh false | .borrowed _ => (imm, uniq1)
      refineUniqCodeJ borrows arrUniqueOk f jCaps ensureVars imm' uniq' st natCells succ k
    | .prim op args =>
      let (imm', uniq') :=
        if natCells then
          match (cellsSig op args.length).result with
          | .imm => (Src.NatSet.insert imm x, Src.NatSet.insert uniq x)
          | .fresh true => (imm, Src.NatSet.insert uniq x)
          | _ => (imm, uniq)
        else
          (Src.NatSet.insert (addPrimImm (primImmArgs op args.length) args imm) x,
           Src.NatSet.insert (addPrimImm (primImmArgs op args.length) args uniq) x)
      refineUniqCodeJ borrows arrUniqueOk f jCaps ensureVars imm' uniq' st natCells succ k
    | .arg (.var y) =>
      if imm.contains y then
        refineUniqCodeJ borrows arrUniqueOk f jCaps ensureVars (Src.NatSet.insert imm x) (Src.NatSet.insert uniq x) st natCells succ k
      else if ensureVars.contains x && liveK.contains x then
        let uniq' := Src.NatSet.insert (VSet.eraseP uniq y) x
        refineUniqCodeJ borrows arrUniqueOk f jCaps ensureVars imm uniq' st natCells succ k
      else if uniq.contains y && !liveK.contains y then
        let uniq' := Src.NatSet.insert (VSet.eraseP uniq y) x
        refineUniqCodeJ borrows arrUniqueOk f jCaps ensureVars imm uniq' st natCells succ k
      else
        refineUniqCodeJ borrows arrUniqueOk f jCaps ensureVars imm (VSet.eraseP uniq y) st natCells succ k
    | .arg _ =>
      refineUniqCodeJ borrows arrUniqueOk f jCaps ensureVars (Src.NatSet.insert imm x) (Src.NatSet.insert uniq x) st natCells succ k
    | .ctor c args =>
      if c.arity == 0 then
        refineUniqCodeJ borrows arrUniqueOk f jCaps ensureVars (Src.NatSet.insert imm x) (Src.NatSet.insert uniq x) st natCells succ k
      else
        let uniq' := (argVars args).foldl (fun u v => VSet.eraseP u v) uniq
        refineUniqCodeJ borrows arrUniqueOk f jCaps ensureVars imm (Src.NatSet.insert uniq' x) st natCells succ k
    | .call g args =>
      let bs := borrows.getD g []
      let borrowedArgs := selectBorrowedArgs bs args
      let keepAlive := VSet.union liveK (VSet.ofVars (argVars borrowedArgs))
      let (m', ch', uniq') := checkCallArgsUniq borrows g imm uniq keepAlive args (st.1, st.2.2)
      let calleeRetU := (m'.getD g ([], false)).2
      let uniq'' := if calleeRetU then Src.NatSet.insert uniq' x else uniq'
      refineUniqCodeJ borrows arrUniqueOk f jCaps ensureVars imm uniq'' (m', st.2.1, ch') natCells succ k
  | .jp j ps _ body k captured _ _ =>
    let jCaps' := jCaps.insert j captured
    let jpUniq := VSet.ofVars (Ctx.entryUniqueParams ps (st.2.1.getD j []))
    let bodyUniq := VSet.union imm jpUniq
    let st1 := refineUniqCodeJ borrows arrUniqueOk f jCaps' ensureVars imm bodyUniq st natCells succ body
    refineUniqCodeJ borrows arrUniqueOk f jCaps' ensureVars imm uniq st1 natCells succ k
  | .jmp j args =>
    let (ju', ch) := checkJmpArgsUniq imm uniq (jCaps.getD j []) j args st.2.1
    (st.1, ju', st.2.2 || ch)
  | .case _ alts d =>
    let st1 := refineUniqAltsJ borrows arrUniqueOk f jCaps ensureVars imm uniq st natCells succ alts
    refineUniqOptJ borrows arrUniqueOk f jCaps ensureVars imm uniq st1 natCells succ d
  | .ret a =>
    let retU := (st.1.getD f ([], false)).2
    if retU then
      match a with
      | .var y =>
        if imm.contains y || uniq.contains y then st
        else
          let (m', ch) := clearRetUniq st.1 f
          (m', st.2.1, st.2.2 || ch)
      | _ => st
    else st
  | .tcall g args =>
    let (m', ch', _) := checkCallArgsUniq borrows g imm uniq .leaf args (st.1, st.2.2)
    let selfRetU := (m'.getD f ([], false)).2
    let calleeRetU := (m'.getD g ([], false)).2
    if selfRetU && !calleeRetU then
      let (m'', ch2) := clearRetUniq m' f
      (m'', st.2.1, ch' || ch2)
    else (m', st.2.1, ch')
  | .trap => st

def refineUniqAltsJ (borrows : BorrowSigs) (arrUniqueOk : Bool) (f : FunId)
    (jCaps : Src.NatMap (List Var)) (ensureVars : VSet) (imm uniq : VSet)
    (st : UniqSigs × JUniq × Bool) (natCells : Bool := false)
    (succ : Option Key.CtorKey := none) : List AAlt → UniqSigs × JUniq × Bool
  | [] => st
  | .mk _ ab _ :: rest =>
    let st1 := refineUniqCodeJ borrows arrUniqueOk f jCaps ensureVars imm uniq st natCells succ ab
    refineUniqAltsJ borrows arrUniqueOk f jCaps ensureVars imm uniq st1 natCells succ rest

def refineUniqOptJ (borrows : BorrowSigs) (arrUniqueOk : Bool) (f : FunId)
    (jCaps : Src.NatMap (List Var)) (ensureVars : VSet) (imm uniq : VSet)
    (st : UniqSigs × JUniq × Bool) (natCells : Bool := false)
    (succ : Option Key.CtorKey := none) : Option (ACode × VSet) → UniqSigs × JUniq × Bool
  | none => st
  | some (ac, _) => refineUniqCodeJ borrows arrUniqueOk f jCaps ensureVars imm uniq st natCells succ ac
end

def refineUniqPassJ (F : Fir.Program) (borrows : BorrowSigs) (annotated : Src.NatMap ACode)
    (ensureMap : Src.NatMap VSet) (uniqs : UniqSigs) (jMaps : Src.NatMap JUniq)
    (natCells : Bool := false) :
    UniqSigs × Src.NatMap JUniq × Bool :=
  let arrUniqueOk := ctor0Valid F.ctors (Fir.arrInfo 0)
  (List.range F.size).foldl (fun (uAcc, jmAcc, chAcc) f =>
    match F.fun? f, annotated.get? f with
    | some fd, some ab =>
      let bs := borrows.getD f []
      let us := (uAcc.getD f ([], false)).1
      let initUniq := VSet.ofVars (Ctx.entryUnique (fd.params.map (·.1)) bs us)
      let ju0 := jmAcc.getD f .leaf
      let ev := ensureMap.getD f .leaf
      let (u', ju', ch') := refineUniqCodeJ borrows arrUniqueOk f .leaf ev .leaf initUniq (uAcc, ju0, chAcc) natCells F.known.natSucc ab
      (u', jmAcc.insert f ju', ch')
    | _, _ => (uAcc, jmAcc, chAcc)) (uniqs, jMaps, false)

def uniqFixLoopJFull (F : Fir.Program) (borrows : BorrowSigs) (annotated : Src.NatMap ACode)
    (ensureMap : Src.NatMap VSet) (natCells : Bool := false) :
    Nat → UniqSigs → Src.NatMap JUniq → UniqSigs × Src.NatMap JUniq
  | 0, uniqs, jMaps => (uniqs, jMaps)
  | fuel + 1, uniqs, jMaps =>
    let (uniqs', jMaps', changed) := refineUniqPassJ F borrows annotated ensureMap uniqs jMaps natCells
    if changed then uniqFixLoopJFull F borrows annotated ensureMap natCells fuel uniqs' jMaps' else (uniqs', jMaps')

def uniqFixLoopJ (F : Fir.Program) (borrows : BorrowSigs) (annotated : Src.NatMap ACode)
    (ensureMap : Src.NatMap VSet) (fuel : Nat) (uniqs : UniqSigs) (jMaps : Src.NatMap JUniq)
    (natCells : Bool := false) : UniqSigs :=
  (uniqFixLoopJFull F borrows annotated ensureMap natCells fuel uniqs jMaps).1

/-- Total fuel-bounded interprocedural `@[unique]` parameter, return, and per-function join-point
uniqueness inference. -/
def inferUniqsWithJ (F : Fir.Program) (borrows : BorrowSigs) (annotated : Src.NatMap ACode)
    (useJoinUniq : Bool := true) (ensureMap : Src.NatMap VSet := .leaf)
    (natCells : Bool := false) :
    UniqSigs × Src.NatMap JUniq :=
  let expSet := VSet.ofVars F.exports
  let init : UniqSigs := (List.range F.size).foldl (fun m f =>
    match F.fun? f with
    | none => m
    | some fd =>
      let isExp := expSet.contains f
      let bs := borrows.getD f []
      let us := (List.range fd.params.length).map fun i =>
        if isExp then false else !(bs.getD i false)
      m.insert f (us, true)) .leaf
  let initJ : Src.NatMap JUniq :=
    if useJoinUniq then annotated.map fun ab => seedACodeJUniq .leaf ab
    else .leaf
  uniqFixLoopJFull F borrows annotated ensureMap natCells 64 init initJ

/-- Total fuel-bounded interprocedural `@unique` parameter and return uniqueness inference.
When `useJoinUniq = true`, also propagates `@unique` through `jp`/`jmp` join parameters
(including recursive `for`-loops). Exported functions never assume `@unique` parameters;
`@borrowed` parameters are never `@unique`. -/
def inferUniqs (F : Fir.Program) (borrows : BorrowSigs) (annotated : Src.NatMap ACode)
    (useJoinUniq : Bool := true) (ensureMap : Src.NatMap VSet := .leaf)
    (natCells : Bool := false) : UniqSigs :=
  (inferUniqsWithJ F borrows annotated useJoinUniq ensureMap natCells).1

mutual
/-- Whether `ab` contains a heap `.ctor` of size class `cls` (without entering a `.jp` body). -/
def hasMatchingCtor (cls : Nat) : ACode → Bool
  | .bind _ (.ctor c _) k _ => (Ctx.validReuseCtor c == some cls) || hasMatchingCtor cls k
  | .bind _ _ k _ => hasMatchingCtor cls k
  | .jp _ _ _ _ k _ _ _ => hasMatchingCtor cls k
  | .case _ alts d => hasMatchingCtorAlts cls alts || hasMatchingCtorOpt cls d
  | .jmp .. | .ret .. | .tcall .. | .trap => false

def hasMatchingCtorAlts (cls : Nat) : List AAlt → Bool
  | [] => false
  | .mk _ ab _ :: rest => hasMatchingCtor cls ab || hasMatchingCtorAlts cls rest

def hasMatchingCtorOpt (cls : Nat) : Option (ACode × VSet) → Bool
  | none => false
  | some (ac, _) => hasMatchingCtor cls ac
end

/-- Peel leading `.proj x key j` bindings from `ab` (returning `(projected, rest, liveAfter)`). -/
def peelProjs (x : Var) (key : Key.CtorKey) (arity : Nat) :
    ACode → VSet → List (Var × Nat) × ACode × VSet
  | .bind v (.proj y key' j) k liveK, _ =>
    if y == x && key' == key && j < arity then
      let (more, rest, liveAfter) := peelProjs x key arity k liveK
      ((v, j) :: more, rest, liveAfter)
    else ([], .bind v (.proj y key' j) k liveK, VSet.addVars (VSet.eraseP liveK v) [y])
  | ac, lb => ([], ac, lb)

mutual
def ACode.sz : ACode → Nat
  | .bind _ _ k _ => k.sz + 1
  | .jp _ _ _ b k _ _ _ => b.sz + k.sz + 1
  | .case _ alts d => ACode.altsSz alts + ACode.optSz d + 2
  | _ => 1
def ACode.altsSz : List AAlt → Nat
  | [] => 0
  | .mk _ b _ :: rest => b.sz + ACode.altsSz rest + 1
def ACode.optSz : Option (ACode × VSet) → Nat
  | none => 0
  | some (c, _) => c.sz + 1
end

theorem peelProjs_sz_le (x : Var) (key : Key.CtorKey) (arity : Nat) :
    ∀ (ab : ACode) (lb : VSet), (peelProjs x key arity ab lb).2.1.sz ≤ ab.sz
  | .bind v (.proj y key' j) k liveK, lb => by
    simp only [peelProjs]
    split
    · have ih := peelProjs_sz_le x key arity k liveK
      simpa only [ACode.sz] using Nat.le_trans ih (Nat.le_succ _)
    · exact Nat.le_refl _
  | .bind _ (.arg _) _ _, _ | .bind _ (.ctor _ _) _ _, _ | .bind _ (.call _ _) _ _, _
  | .bind _ (.prim _ _) _ _, _ | .jp .., _ | .jmp .., _ | .case .., _ | .ret _, _
  | .tcall .., _ | .trap, _ => Nat.le_refl _

/-- Build the `Option Var` field list of length `arity` for `reset` from peeled projections,
returning `none` if the same field index has two distinct live projections. -/
def buildResetFields (arity : Nat) (liveAfter : VSet) (projs : List (Var × Nat)) :
    Option (List (Option Var)) :=
  let init : List (Option Var) := List.replicate arity none
  projs.foldlM (fun acc (v, j) =>
    if liveAfter.contains v then
      match acc[j]? with
      | some none => some (acc.set j (some v))
      | _ => none
    else some acc) init

/-- Active reset slots tracked during placement: `(slotId, sizeClass, isGuaranteedUnique)`. -/
abbrev ActiveSlots := List (Nat × Nat × Bool)

def dropSlotsPrefix (slots : ActiveSlots) (k : Code) : Code :=
  slots.foldr (fun (s, _, _) acc => .dropSlot s acc) k

/-- Pick and remove a matching active slot for size class `cls`, preferring statically unique slots. -/
def pickSlot (cls : Nat) (slots : ActiveSlots) : Option ((Nat × Bool) × ActiveSlots) :=
  match slots.find? (fun p => p.2.1 == cls && p.2.2) with
  | some (s, _, u) => some ((s, u), slots.filter (fun p => p.1 != s))
  | none =>
    match slots.find? (fun p => p.2.1 == cls) with
    | some (s, _, u) => some ((s, u), slots.filter (fun p => p.1 != s))
    | none => none

/-- Partition active slots into those still matching a constructor in `ab` vs those to drop now. -/
def splitSlotsFor (ab : ACode) (slots : ActiveSlots) : ActiveSlots × ActiveSlots :=
  slots.partition (fun (_, cls, _) => hasMatchingCtor cls ab)

/-- Wrap peeled `.proj x key j` bindings around `k`. -/
def wrapProjs (x : Var) (key : Key.CtorKey) : List (Var × Nat) → Code → Code
  | [], k => k
  | (v, j) :: rest, k => .bind v (.proj x key j) (wrapProjs x key rest k)

private def argsAllDun (imm dun liveAfter : VSet) (args : List Arg) : Bool :=
  let counts := countNonImmArgs imm args
  args.all fun
    | .var v => imm.contains v || (dun.contains v && !liveAfter.contains v && counts.getD v 0 == 1)
    | _ => true

mutual
/-- Unified FBIP ownership placement engine: when `deep = false`, runs standard shallow-unique
`reset`/`reuse` placement (`placeFbip`); when `deep = true`, tracks deep uniqueness `dun ⊆ uniq`
and promotes reset fields (`placeFbipDeep`). -/
def placeFbipCore (deep : Bool) (ctors : List Lam.CtorInfo) (known : Lam.Known) (noReset : VSet)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs) (jUniqs : JUniq) (jDuns : JDun)
    (Δ : Src.NatMap VSet) (owned imm pbrw uniq dun : VSet) (slots : ActiveSlots) (nextSlot : Nat)
    (ac : ACode) (brw : VSet := .leaf) (natCells : Bool := false) : Code × Nat :=
  match ac with
  | .bind x r k liveK =>
    match r with
    | .proj y key j =>
      if natCells && known.natSucc == some key && j == 0 then
        let (pre, post, owned', imm') := sigActions owned imm liveK succSig x [.var y]
        let uniq' := VSet.inter uniq owned'
        let dun' := if deep then VSet.inter dun owned' else .leaf
        let brw' := if pre.isEmpty && post.isEmpty then VSet.inter brw liveK else .leaf
        let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned' imm' pbrw
          uniq' dun' slots nextSlot k brw' natCells
        (actionPrefix pre (.bind x r (actionPrefix post k')), ns)
      else if imm.contains y then
        let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned
          (Src.NatSet.insert imm x) pbrw (Src.NatSet.insert uniq x)
          (if deep then Src.NatSet.insert dun x else .leaf)
          slots nextSlot k (VSet.inter brw liveK) natCells
        (.bind x r k', ns)
      else if pbrw.contains y then
        let dead := VSet.toSortedVars (VSet.diff owned liveK)
        let owned' := VSet.inter owned liveK
        let brw' := if dead.isEmpty then VSet.inter brw liveK else .leaf
        let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned' imm
          (Src.NatSet.insert pbrw x) (VSet.inter uniq owned')
          (if deep then VSet.inter dun owned' else .leaf) slots nextSlot k brw' natCells
        (.bind x r (actionPrefix (decs dead) k'), ns)
      else
        let tryProjReset : Option (Code × Nat) :=
          if !VSet.isEmpty brw || !owned.contains y || noReset.contains y ||
              known.natZero == some key || known.natSucc == some key then none
          else match Fir.CtorInfo.ofKey ctors key with
          | none => none
          | some ctor =>
            if ctor.tag != 0 || !(j < ctor.arity) then none
            else match Ctx.validReuseCtor ctor with
            | none => none
            | some cls =>
              match _hpeel : peelProjs y key ctor.arity k liveK with
              | (moreProjs, bodyAfter, liveAfter) =>
                let projs := (x, j) :: moreProjs
                let hasCtor := hasMatchingCtor cls bodyAfter
                if liveAfter.contains y || (!hasCtor && !(deep && dun.contains y)) then none
                else match buildResetFields ctor.arity liveAfter projs with
                | none => none
                | some fields =>
                  let liveVars := fields.filterMap id
                  if !hasCtor && liveVars.isEmpty then none
                  else
                    let ownedOther := VSet.eraseP owned y
                    let deadOther := VSet.toSortedVars (VSet.diff ownedOther liveAfter)
                    let ownedMid := VSet.inter ownedOther liveAfter
                    let ownedAfter := VSet.addVars ownedMid liveVars
                    let yIsDun := deep && dun.contains y
                    let isU := uniq.contains y
                    let uniqBase := VSet.inter (VSet.eraseP uniq y) ownedAfter
                    let dunBase := if deep then VSet.inter (VSet.eraseP dun y) ownedAfter else .leaf
                    let freshLive := liveVars.filter (fun v => !imm.contains v && !ownedOther.contains v && !pbrw.contains v)
                    let uniqAfter := if yIsDun then VSet.addVars uniqBase freshLive else uniqBase
                    let dunAfter := if yIsDun then VSet.addVars dunBase freshLive else dunBase
                    let slots' := if hasCtor then (nextSlot, cls, isU) :: slots else slots
                    let (bodyCode, ns1) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ
                      ownedAfter imm pbrw uniqAfter dunAfter slots' (nextSlot + 1) bodyAfter .leaf natCells
                    let cont := actionPrefix (decs deadOther) bodyCode
                    let resetBody :=
                      if hasCtor then .reset nextSlot y ctor fields isU cont
                      else .reset nextSlot y ctor fields isU (.dropSlot nextSlot cont)
                    some (wrapProjs y key projs resetBody, ns1)
        match tryProjReset with
        | some res => res
        | none =>
          if liveK.contains x && canBorrowProj owned x k borrows natCells known.natSucc pbrw (!slots.isEmpty) then
            let brw' := Src.NatSet.insert (VSet.inter brw liveK) x
            let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned imm pbrw
              uniq dun slots nextSlot k brw' natCells
            (.bind x r k', ns)
          else
            let dead := VSet.toSortedVars (VSet.diff owned liveK)
            let (owned, incs) :=
              if liveK.contains x then (Src.NatSet.insert owned x, [Action.inc x 1])
              else (owned, [])
            let owned' := VSet.inter owned liveK
            let dunSrc := if deep then (if !incs.isEmpty then VSet.inter imm dun else dun) else .leaf
            let brw' := if dead.isEmpty then VSet.inter brw liveK else .leaf
            let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned' imm pbrw
              (VSet.inter uniq owned') (if deep then VSet.inter dunSrc owned' else .leaf) slots nextSlot k brw' natCells
            (.bind x r (actionPrefix (incs ++ decs dead) k'), ns)
    | .prim (.arr op) args =>
      let sig := arrSig op
      let consumeArgs := selectArrUse .consume sig.args args
      let readArgs := selectArrUse .read sig.args args
      let keepAlive := VSet.union liveK (VSet.ofVars (argVars readArgs))
      let allCD := if deep then argsAllDun imm dun keepAlive consumeArgs else false
      let (incs, ownedAfterTake) := consume owned imm keepAlive consumeArgs
      let deadBefore := VSet.toSortedVars (VSet.diff ownedAfterTake keepAlive)
      let ownedAcross := VSet.inter ownedAfterTake keepAlive
      let deadAfter := VSet.toSortedVars (VSet.diff ownedAcross liveK)
      let ownedKeep := VSet.inter ownedAcross liveK
      let uniqBase := VSet.inter ((argVars consumeArgs).foldl (fun u v => VSet.eraseP u v) uniq) ownedKeep
      let dunBase :=
        if deep then
          let dunCleared := if !incs.isEmpty || DeepCtx.arrOpMayShareRead op then VSet.inter imm dun else dun
          VSet.inter ((argVars consumeArgs).foldl (fun d v => VSet.eraseP d v) dunCleared) ownedKeep
        else .leaf
      match sig.result with
      | .imm =>
        let brw' := if !sig.release && deadBefore.isEmpty && deadAfter.isEmpty then VSet.inter brw liveK else .leaf
        let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ ownedKeep
          (Src.NatSet.insert imm x) pbrw (Src.NatSet.insert uniqBase x)
          (if deep then Src.NatSet.insert dunBase x else .leaf)
          slots nextSlot k brw' natCells
        (actionPrefix (decs deadBefore ++ incs) (.bind x r (actionPrefix (decs deadAfter) k')), ns)
      | .fresh uFlag =>
        let uniqOk := uFlag && ctor0Valid ctors (Fir.arrInfo 0)
        let dunOk := deep && uniqOk && match op with
          | .empty => true
          | .set | .push | .pop => allCD
          | .replicate => match args with | [_, .var v] => imm.contains v | [_, _] => true | _ => false
          | _ => false
        let (ownedNext, uniqNext, dunNext, post) :=
          if liveK.contains x then
            (Src.NatSet.insert ownedKeep x,
             if uniqOk then Src.NatSet.insert uniqBase x else uniqBase,
             if dunOk then Src.NatSet.insert dunBase x else dunBase,
             decs deadAfter)
          else (ownedKeep, uniqBase, dunBase, Action.dec x :: decs deadAfter)
        let brw' := if !sig.release && deadBefore.isEmpty && post.isEmpty then VSet.inter brw liveK else .leaf
        let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ ownedNext imm pbrw
          uniqNext dunNext slots nextSlot k brw' natCells
        (actionPrefix (decs deadBefore ++ incs) (.bind x r (actionPrefix post k')), ns)
      | .borrowed _ =>
        let emitsInc := liveK.contains x &&
          !(deadAfter.isEmpty && canBorrowProj ownedKeep x k borrows natCells known.natSucc pbrw (!slots.isEmpty))
        let (ownedNext, post) :=
          if emitsInc then
            (Src.NatSet.insert ownedKeep x, Action.inc x 1 :: decs deadAfter)
          else (ownedKeep, decs deadAfter)
        let dunNext := if deep && emitsInc then VSet.inter imm dunBase else dunBase
        let brwBase := if !sig.release && deadBefore.isEmpty && deadAfter.isEmpty then VSet.inter brw liveK else .leaf
        let brw' := if liveK.contains x && !emitsInc then Src.NatSet.insert brwBase x else brwBase
        let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ ownedNext imm pbrw
          uniqBase dunNext slots nextSlot k brw' natCells
        (actionPrefix (decs deadBefore ++ incs) (.bind x r (actionPrefix post k')), ns)
    | .prim op args =>
      if natCells then
        let sig := cellsSig op args.length
        let (pre, post, owned', imm') := sigActions owned imm liveK sig x args
        let uniq1 := VSet.inter uniq owned'
        let uniq' := match sig.result with
          | .imm => Src.NatSet.insert uniq1 x
          | .fresh true => if liveK.contains x then Src.NatSet.insert uniq1 x else uniq1
          | _ => uniq1
        let dun' := if deep then
          let d1 := VSet.inter dun owned'
          if sig.result == .imm then Src.NatSet.insert d1 x else d1
        else .leaf
        let brw' := if pre.isEmpty && post.isEmpty then VSet.inter brw liveK else .leaf
        let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned' imm' pbrw
          uniq' dun' slots nextSlot k brw' natCells
        (actionPrefix pre (.bind x r (actionPrefix post k')), ns)
      else
        let (owned, imm) := applyPrimImm (primImmArgs op args.length) args (owned, imm)
        let imm := Src.NatSet.insert imm x
        let dead := VSet.toSortedVars (VSet.diff owned liveK)
        let owned' := VSet.inter owned liveK
        let brw' := if dead.isEmpty then VSet.inter (VSet.diff brw imm) liveK else .leaf
        let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned' imm pbrw
          (VSet.inter uniq owned') (if deep then VSet.inter dun owned' else .leaf) slots nextSlot k brw' natCells
        (.bind x r (actionPrefix (decs dead) k'), ns)
    | .arg (.var y) =>
      if imm.contains y then
        let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned
          (Src.NatSet.insert imm x) pbrw uniq dun slots nextSlot k (VSet.inter brw liveK) natCells
        (.bind x r k', ns)
      else if !owned.contains y && pbrw.contains y then
        let dead := VSet.toSortedVars (VSet.diff owned liveK)
        let owned' := VSet.inter owned liveK
        let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned' imm
          (Src.NatSet.insert pbrw x) (VSet.inter uniq owned')
          (if deep then VSet.inter dun owned' else .leaf) slots nextSlot k .leaf natCells
        (.bind x r (actionPrefix (decs dead) k'), ns)
      else
        let movedU := uniq.contains y && !liveK.contains y
        let movedD := deep && dun.contains y && !liveK.contains y
        let (incs, owned) := consume owned imm liveK [.var y]
        let dunSrc := if deep then (if !incs.isEmpty then VSet.inter imm dun else dun) else .leaf
        let u1 := VSet.eraseP uniq y
        let d1 := if deep then VSet.eraseP dunSrc y else .leaf
        let (owned, u2, d2, post) :=
          if liveK.contains x then
            (Src.NatSet.insert owned x,
             if movedU then Src.NatSet.insert u1 x else u1,
             if movedD && incs.isEmpty then Src.NatSet.insert d1 x else d1, [])
          else (owned, u1, d1, [Action.dec x])
        let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned imm pbrw
          (VSet.inter u2 owned) (if deep then VSet.inter d2 owned else .leaf) slots nextSlot k .leaf natCells
        (actionPrefix incs (.bind x r (actionPrefix post k')), ns)
    | .arg _ =>
      let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned
        (Src.NatSet.insert imm x) pbrw uniq dun slots nextSlot k (VSet.inter brw liveK) natCells
      (.bind x r k', ns)
    | .ctor c args =>
      if c.arity == 0 then
        let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned
          (Src.NatSet.insert imm x) pbrw uniq dun slots nextSlot k (VSet.inter brw liveK) natCells
        (.bind x r k', ns)
      else
        let allD := if deep then argsAllDun imm dun liveK args else false
        let (incs, owned) := consume owned imm liveK args
        let dead := VSet.toSortedVars (VSet.diff owned liveK)
        let owned := VSet.inter owned liveK
        let dunSrc := if deep then (if !incs.isEmpty then VSet.inter imm dun else dun) else .leaf
        let u1 := VSet.inter ((argVars args).foldl (fun u v => VSet.eraseP u v) uniq) owned
        let d1 := if deep then VSet.inter ((argVars args).foldl (fun d v => VSet.eraseP d v) dunSrc) owned else .leaf
        let isNat := known.natZero == some c.key || known.natSucc == some c.key
        match (if isNat || noReset.contains x then none else Ctx.validReuseCtor c >>= fun cls => pickSlot cls slots) with
        | some ((s, sUniq), slots') =>
          let (owned', u', d', post) :=
            if liveK.contains x then
              (Src.NatSet.insert owned x, Src.NatSet.insert u1 x,
               if deep && sUniq && allD && incs.isEmpty then Src.NatSet.insert d1 x else d1, [])
            else (owned, u1, d1, [Action.dec x])
          let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned' imm pbrw
            u' d' slots' nextSlot k .leaf natCells
          (actionPrefix (decs dead ++ incs) (.reuse x s c args sUniq (actionPrefix post k')), ns)
        | none =>
          let (owned', u', d', post) :=
            if liveK.contains x then
              (Src.NatSet.insert owned x, Src.NatSet.insert u1 x,
               if deep && allD && incs.isEmpty then Src.NatSet.insert d1 x else d1, [])
            else (owned, u1, d1, [Action.dec x])
          let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned' imm pbrw
            u' d' slots nextSlot k .leaf natCells
          (actionPrefix (decs dead ++ incs) (.bind x r (actionPrefix post k')), ns)
    | .call g args =>
      let bs := borrows.getD g []
      let calleeRetU := (uniqs.getD g ([], false)).2
      let calleeRetD := deep && (duns.getD g ([], false)).2
      let ownedArgs := selectOwnedArgs bs args
      let borrowedArgs := selectBorrowedArgs bs args
      let hasNonImmBrw := deep && (argVars borrowedArgs).any (!imm.contains ·)
      let keepAlive := VSet.union liveK (VSet.ofVars (argVars borrowedArgs))
      let (incs, ownedAfterTake) := consume owned imm keepAlive ownedArgs
      let deadBefore := VSet.toSortedVars (VSet.diff ownedAfterTake keepAlive)
      let ownedAcross := VSet.inter ownedAfterTake keepAlive
      let deadAfter := VSet.toSortedVars (VSet.diff ownedAcross liveK)
      let ownedAfterCall := VSet.inter ownedAcross liveK
      let dunSrc := if deep then (if !incs.isEmpty || hasNonImmBrw then VSet.inter imm dun else dun) else .leaf
      let u1 := VSet.inter ((argVars args).foldl (fun u v => VSet.eraseP u v) uniq) ownedAfterCall
      let d1 := if deep then VSet.inter ((argVars args).foldl (fun d v => VSet.eraseP d v) dunSrc) ownedAfterCall else .leaf
      let (ownedFinal, uFinal, dFinal, post) :=
        if liveK.contains x then
          (Src.NatSet.insert ownedAfterCall x,
           if calleeRetU then Src.NatSet.insert u1 x else u1,
           if calleeRetU && calleeRetD then Src.NatSet.insert d1 x else d1,
           decs deadAfter)
        else (ownedAfterCall, u1, d1, Action.dec x :: decs deadAfter)
      let (k', ns) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ ownedFinal imm pbrw
        uFinal dFinal slots nextSlot k .leaf natCells
      (actionPrefix (decs deadBefore ++ incs) (.bind x r (actionPrefix post k')), ns)
  | .jp j ps rec body k captured liveBody liveK =>
    let captured := captured.filter (fun c => !imm.contains c && !pbrw.contains c)
    let capturedSet := VSet.ofVars captured
    let ownedBody := VSet.addVars capturedSet ps
    let deadBody := VSet.toSortedVars (VSet.diff ownedBody liveBody)
    let ownedBody' := VSet.inter ownedBody liveBody
    let jpU := if deep then VSet.inter (VSet.ofVars (Ctx.entryUniqueParams ps (jUniqs.getD j []))) ownedBody' else .leaf
    let jpD := if deep then VSet.inter (VSet.ofVars (Ctx.entryUniqueParams ps (zipAnd (jUniqs.getD j []) (jDuns.getD j [])))) ownedBody' else .leaf
    let Δbody := if rec then Δ.insert j capturedSet else Δ
    let (bodyInner, ns1) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δbody
      ownedBody' imm pbrw jpU jpD [] nextSlot body .leaf natCells
    let bodyCode := actionPrefix (decs deadBody) bodyInner
    let deadK := VSet.toSortedVars (VSet.diff owned liveK)
    let ownedK := VSet.inter owned liveK
    let (keepSlots, dropSlots) := splitSlotsFor k slots
    let (kInner, ns2) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns
      (Δ.insert j capturedSet) ownedK imm pbrw (VSet.inter uniq ownedK)
      (if deep then VSet.inter dun ownedK else .leaf) keepSlots ns1 k .leaf natCells
    let kCode := dropSlotsPrefix dropSlots (actionPrefix (decs deadK) kInner)
    (.jp j ps captured rec bodyCode kCode, ns2)
  | .jmp j args =>
    let keep := Δ.getD j .leaf
    let (incs, owned) := consume owned imm keep args
    let dead := VSet.toSortedVars (VSet.diff owned keep)
    (dropSlotsPrefix slots (actionPrefix (incs ++ decs dead) (.jmp j args)), nextSlot)
  | .case x alts d =>
    let (alts', ns1) := placeAltsFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ
      owned imm pbrw uniq dun slots nextSlot x alts brw natCells
    let (d', ns2) := placeOptFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ
      owned imm pbrw uniq dun slots ns1 d brw natCells
    (.case x alts' d', ns2)
  | .ret a =>
    let (incs, owned) := consume owned imm .leaf [a]
    (dropSlotsPrefix slots (actionPrefix (incs ++ decs (VSet.toSortedVars owned)) (.ret a)), nextSlot)
  | .tcall g args =>
    let bs := borrows.getD g []
    let ownedArgs := selectOwnedArgs bs args
    let (incs, owned) := consume owned imm .leaf ownedArgs
    (dropSlotsPrefix slots (actionPrefix (incs ++ decs (VSet.toSortedVars owned)) (.tcall g args)), nextSlot)
  | .trap => (.trap, nextSlot)
termination_by ac.sz
decreasing_by
  all_goals simp_wf
  all_goals simp only [ACode.sz]
  all_goals first
    | omega
    | (have hle := peelProjs_sz_le y key ctor.arity k liveK
       rw [_hpeel] at hle
       dsimp only at hle
       omega)

def placeAltsFbipCore (deep : Bool) (ctors : List Lam.CtorInfo) (known : Lam.Known) (noReset : VSet)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs) (jUniqs : JUniq) (jDuns : JDun)
    (Δ : Src.NatMap VSet) (owned imm pbrw uniq dun : VSet) (slots : ActiveSlots) (nextSlot : Nat)
    (x : Var) (alts : List AAlt) (brw : VSet := .leaf) (natCells : Bool := false) : List Alt × Nat :=
  match alts with
  | [] => ([], nextSlot)
  | .mk key ab lb :: rest =>
    let (keepSlots, dropSlots) := splitSlotsFor ab slots
    let brwInArm := VSet.inter brw lb
    let tryReset : Option (Code × Nat) :=
      if !VSet.isEmpty brwInArm || !owned.contains x || imm.contains x || pbrw.contains x ||
          noReset.contains x || known.natZero == some key || known.natSucc == some key then none
      else match Fir.CtorInfo.ofKey ctors key with
      | none => none
      | some ctor =>
        match Ctx.validReuseCtor ctor with
        | none => none
        | some cls =>
          match _hpeel : peelProjs x key ctor.arity ab lb with
          | (projs, bodyAfter, liveAfter) =>
            let hasCtor := hasMatchingCtor cls bodyAfter
            if liveAfter.contains x || (!hasCtor && !(deep && dun.contains x && !projs.isEmpty)) then none
            else match buildResetFields ctor.arity liveAfter projs with
            | none => none
            | some fields =>
              let deadOther := VSet.toSortedVars (VSet.diff (VSet.eraseP owned x) lb)
              let ownedMid := VSet.inter (VSet.eraseP owned x) lb
              let liveVars := fields.filterMap id
              let ownedAfter := VSet.inter (VSet.addVars ownedMid liveVars) liveAfter
              let deadAfter := VSet.toSortedVars (VSet.diff (VSet.addVars ownedMid liveVars) liveAfter)
              let xIsDun := deep && dun.contains x
              let isU := uniq.contains x
              let uniqBase := VSet.inter (VSet.eraseP uniq x) ownedAfter
              let dunBase := if deep then VSet.inter (VSet.eraseP dun x) ownedAfter else .leaf
              let freshLive := liveVars.filter (fun v => !imm.contains v && !ownedMid.contains v && !pbrw.contains v)
              let uniqAfter := if xIsDun then VSet.addVars uniqBase freshLive else uniqBase
              let dunAfter := if xIsDun then VSet.addVars dunBase freshLive else dunBase
              let slots' := if hasCtor then (nextSlot, cls, isU) :: keepSlots else keepSlots
              let (bodyCode, ns1) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ
                ownedAfter imm pbrw uniqAfter dunAfter slots' (nextSlot + 1) bodyAfter .leaf natCells
              let cont := actionPrefix (decs deadAfter) bodyCode
              let resetBody :=
                if hasCtor then .reset nextSlot x ctor fields isU cont
                else .reset nextSlot x ctor fields isU (.dropSlot nextSlot cont)
              some (dropSlotsPrefix dropSlots (actionPrefix (decs deadOther)
                (wrapProjs x key projs resetBody)), ns1)
    let (armCode, ns1) :=
      match tryReset with
      | some r => r
      | none =>
        let dead := VSet.toSortedVars (VSet.diff owned lb)
        let owned' := VSet.inter owned lb
        let brwArm := if dropSlots.isEmpty && dead.isEmpty then brwInArm else .leaf
        let (inner, ns1) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ
          owned' imm pbrw (VSet.inter uniq owned')
          (if deep then VSet.inter dun owned' else .leaf) keepSlots nextSlot ab brwArm natCells
        (dropSlotsPrefix dropSlots (actionPrefix (decs dead) inner), ns1)
    let (rest', ns2) := placeAltsFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ
      owned imm pbrw uniq dun slots ns1 x rest brw natCells
    (.mk key armCode :: rest', ns2)
termination_by ACode.altsSz alts
decreasing_by
  all_goals simp_wf
  all_goals simp only [ACode.altsSz]
  all_goals first
    | omega
    | (have hle := peelProjs_sz_le x key ctor.arity ab lb
       rw [_hpeel] at hle
       dsimp only at hle
       omega)

def placeOptFbipCore (deep : Bool) (ctors : List Lam.CtorInfo) (known : Lam.Known) (noReset : VSet)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs) (jUniqs : JUniq) (jDuns : JDun)
    (Δ : Src.NatMap VSet) (owned imm pbrw uniq dun : VSet) (slots : ActiveSlots) (nextSlot : Nat)
    (opt : Option (ACode × VSet)) (brw : VSet := .leaf) (natCells : Bool := false) : Option Code × Nat :=
  match opt with
  | none => (none, nextSlot)
  | some (ad, ld) =>
    let (keepSlots, dropSlots) := splitSlotsFor ad slots
    let dead := VSet.toSortedVars (VSet.diff owned ld)
    let owned' := VSet.inter owned ld
    let brwArm := if dropSlots.isEmpty && dead.isEmpty then VSet.inter brw ld else .leaf
    let (inner, ns1) := placeFbipCore deep ctors known noReset borrows uniqs duns jUniqs jDuns Δ
      owned' imm pbrw (VSet.inter uniq owned')
      (if deep then VSet.inter dun owned' else .leaf) keepSlots nextSlot ad brwArm natCells
    (some (dropSlotsPrefix dropSlots (actionPrefix (decs dead) inner)), ns1)
termination_by ACode.optSz opt
decreasing_by
  simp_wf
  simp only [ACode.optSz]
  omega
end

def placeFbip (ctors : List Lam.CtorInfo) (known : Lam.Known) (borrows : BorrowSigs) (uniqs : UniqSigs)
    (Δ : Src.NatMap VSet) (owned imm pbrw uniq : VSet) (slots : ActiveSlots) (nextSlot : Nat)
    (ac : ACode) (brw : VSet := .leaf) (natCells : Bool := false) (noReset : VSet := .leaf) : Code × Nat :=
  placeFbipCore false ctors known noReset borrows uniqs .leaf .leaf .leaf Δ owned imm pbrw uniq .leaf slots nextSlot ac brw natCells

def placeAltsFbip (ctors : List Lam.CtorInfo) (known : Lam.Known) (borrows : BorrowSigs) (uniqs : UniqSigs)
    (Δ : Src.NatMap VSet) (owned imm pbrw uniq : VSet) (slots : ActiveSlots) (nextSlot : Nat)
    (x : Var) (alts : List AAlt) (brw : VSet := .leaf) (natCells : Bool := false)
    (noReset : VSet := .leaf) : List Alt × Nat :=
  placeAltsFbipCore false ctors known noReset borrows uniqs .leaf .leaf .leaf Δ owned imm pbrw uniq .leaf slots nextSlot x alts brw natCells

def placeOptFbip (ctors : List Lam.CtorInfo) (known : Lam.Known) (borrows : BorrowSigs) (uniqs : UniqSigs)
    (Δ : Src.NatMap VSet) (owned imm pbrw uniq : VSet) (slots : ActiveSlots) (nextSlot : Nat)
    (opt : Option (ACode × VSet)) (brw : VSet := .leaf) (natCells : Bool := false)
    (noReset : VSet := .leaf) : Option Code × Nat :=
  placeOptFbipCore false ctors known noReset borrows uniqs .leaf .leaf .leaf Δ owned imm pbrw uniq .leaf slots nextSlot opt brw natCells

mutual
/-- Whether sinking `.reset s` through pure non-releasing bindings and `.case` can land
directly adjacent to a `.reuse _ s` (enabling `fusedResetReuse`/`fusedResetUReuseU`). -/
def canFuseReset (s : Nat) (natCells : Bool := false) : Code → Bool
  | .reuse _ s' _ _ _ _ => s == s'
  | .bind _ (.ctor _ []) k => canFuseReset s natCells k
  | .bind _ (.arg (.lit _)) k => canFuseReset s natCells k
  | .bind _ (.arg .erased) k => canFuseReset s natCells k
  | .bind _ (.prim (.arr .size) _) k => canFuseReset s natCells k
  | .bind _ (.prim (.arr .get) _) k => canFuseReset s natCells k
  | .bind _ (.prim (.arr _) _) _ => false
  | .bind _ (.prim op _) k => (!natCells || scalarImmResult op) && canFuseReset s natCells k
  | .case _ alts dflt => canFuseResetAlts s natCells alts || canFuseResetOpt s natCells dflt
  | _ => false

def canFuseResetAlts (s : Nat) (natCells : Bool := false) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => canFuseReset s natCells b || canFuseResetAlts s natCells rest

def canFuseResetOpt (s : Nat) (natCells : Bool := false) : Option Code → Bool
  | none => false
  | some b => canFuseReset s natCells b
end

/-- Maximum number of nested `.case` splits `sinkOneReset` will push a single `.reset` across,
preventing exponential `O(2^k)` reset duplication on deeply nested `case` ladders. -/
def maxResetSplitDepth : Nat := 4

/-- Maximum branch count of a single `.case` node `sinkOneReset` will split across. -/
def maxResetSplitArms : Nat := 4

mutual
/-- Whether any variable in `vs` is referenced anywhere inside `code`. Used by `sinkOneReset`
to guarantee that sinking `.reset` (which advances the borrow epoch) past a read-only
`.prim (.arr .get)` never leaves that borrowed element live across the sunk `.reset`. -/
def anyVarUsedInCode (vs : VSet) : Code → Bool
  | .act (.inc x _) k | .act (.dec x) k => vs.contains x || anyVarUsedInCode vs k
  | .bind _ r k => (rhsVars r).any vs.contains || anyVarUsedInCode vs k
  | .reset _ x _ fs _ k =>
    vs.contains x || (fs.filterMap id).any vs.contains || anyVarUsedInCode vs k
  | .reuse _ _ _ args _ k => (argVars args).any vs.contains || anyVarUsedInCode vs k
  | .dropSlot _ k => anyVarUsedInCode vs k
  | .ensureUnique _ src k => vs.contains src || anyVarUsedInCode vs k
  | .jp _ _ cap _ b k =>
    cap.any vs.contains || anyVarUsedInCode vs b || anyVarUsedInCode vs k
  | .jmp _ args => (argVars args).any vs.contains
  | .case x alts dflt =>
    vs.contains x || anyVarUsedInAlts vs alts || anyVarUsedInOpt vs dflt
  | .ret a => (argVars [a]).any vs.contains
  | .tcall _ args => (argVars args).any vs.contains
  | .trap => false

def anyVarUsedInAlts (vs : VSet) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => anyVarUsedInCode vs b || anyVarUsedInAlts vs rest

def anyVarUsedInOpt (vs : VSet) : Option Code → Bool
  | none => false
  | some b => anyVarUsedInCode vs b
end

mutual
/-- Rename reset slot `oldS` to `newS` throughout `Code` so duplicated branch resets keep
distinct SSA slot registers during CFG lowering (`Cfg.Rc.Lower.skeleton`). -/
def renameSlot (oldS newS : Nat) : Code → Code
  | .act a k => .act a (renameSlot oldS newS k)
  | .bind x r k => .bind x r (renameSlot oldS newS k)
  | .reset s x c fs u k =>
    .reset (if s == oldS then newS else s) x c fs u (renameSlot oldS newS k)
  | .reuse x s c args u k =>
    .reuse x (if s == oldS then newS else s) c args u (renameSlot oldS newS k)
  | .dropSlot s k =>
    .dropSlot (if s == oldS then newS else s) (renameSlot oldS newS k)
  | .ensureUnique dst src k =>
    .ensureUnique dst src (renameSlot oldS newS k)
  | .jp j ps cap rec b k =>
    .jp j ps cap rec (renameSlot oldS newS b) (renameSlot oldS newS k)
  | .case x alts dflt =>
    .case x (renameSlotAlts oldS newS alts) (renameSlotOpt oldS newS dflt)
  | c => c

def renameSlotAlts (oldS newS : Nat) : List Alt → List Alt
  | [] => []
  | .mk key b :: rest => .mk key (renameSlot oldS newS b) :: renameSlotAlts oldS newS rest

def renameSlotOpt (oldS newS : Nat) : Option Code → Option Code
  | none => none
  | some b => some (renameSlot oldS newS b)
end

mutual
/-- Speculative helper for `sinkOneReset` tracking `sunkBorrows` (borrowed results of
`.prim (.arr .get)` bindings already sunk past). Returns `none` if any stop point where
`.reset` would land still references a variable in `sunkBorrows`, forcing the caller to fall
back before that `.arr .get`. -/
def sinkOneResetAux (s : Nat) (x : Var) (c : Fir.CtorInfo) (fs : List (Option Var))
    (fVars : VSet) (u : Bool) (splitBudget : Nat) (sunkBorrows : VSet) (code : Code) (ns : Nat)
    (natCells : Bool := false) : Option (Code × Nat) :=
  let stopAt (k : Code) (n : Nat) : Option (Code × Nat) :=
    if VSet.isEmpty sunkBorrows || !anyVarUsedInCode sunkBorrows k then
      some (.reset s x c fs u k, n)
    else none
  match code with
  | .bind y (.ctor c0 []) k =>
    if y != x && !fVars.contains y && canFuseReset s natCells k then
      match sinkOneResetAux s x c fs fVars u splitBudget sunkBorrows k ns natCells with
      | some (k', ns') => some (.bind y (.ctor c0 []) k', ns')
      | none => stopAt code ns
    else stopAt code ns
  | .bind y (.arg (.lit l)) k =>
    if y != x && !fVars.contains y && canFuseReset s natCells k then
      match sinkOneResetAux s x c fs fVars u splitBudget sunkBorrows k ns natCells with
      | some (k', ns') => some (.bind y (.arg (.lit l)) k', ns')
      | none => stopAt code ns
    else stopAt code ns
  | .bind y (.arg .erased) k =>
    if y != x && !fVars.contains y && canFuseReset s natCells k then
      match sinkOneResetAux s x c fs fVars u splitBudget sunkBorrows k ns natCells with
      | some (k', ns') => some (.bind y (.arg .erased) k', ns')
      | none => stopAt code ns
    else stopAt code ns
  | .bind y (.prim (.arr .size) args) k =>
    if y != x && !fVars.contains y && !(argVars args).contains x && canFuseReset s natCells k then
      match sinkOneResetAux s x c fs fVars u splitBudget sunkBorrows k ns natCells with
      | some (k', ns') => some (.bind y (.prim (.arr .size) args) k', ns')
      | none => stopAt code ns
    else stopAt code ns
  | .bind y (.prim (.arr .get) args) k =>
    if y != x && !fVars.contains y && !(argVars args).contains x && canFuseReset s natCells k then
      match sinkOneResetAux s x c fs fVars u splitBudget (Src.NatSet.insert sunkBorrows y) k ns natCells with
      | some (k', ns') => some (.bind y (.prim (.arr .get) args) k', ns')
      | none => stopAt code ns
    else stopAt code ns
  | .bind _ (.prim (.arr _) _) _ =>
    stopAt code ns
  | .bind y (.prim op args) k =>
    if (!natCells || scalarImmResult op) && y != x && !fVars.contains y && !(argVars args).contains x && canFuseReset s natCells k then
      match sinkOneResetAux s x c fs fVars u splitBudget sunkBorrows k ns natCells with
      | some (k', ns') => some (.bind y (.prim op args) k', ns')
      | none => stopAt code ns
    else stopAt code ns
  | .case z alts dflt =>
    let arms := alts.length + if dflt.isSome then 1 else 0
    if 0 < splitBudget && 0 < arms && arms ≤ maxResetSplitArms && z != x &&
        (canFuseResetAlts s natCells alts || canFuseResetOpt s natCells dflt) then
      match sinkOneResetAltsAux s x c fs fVars u (splitBudget - 1) sunkBorrows alts ns natCells with
      | none => stopAt code ns
      | some (alts', ns1) =>
        match sinkOneResetOptAux s x c fs fVars u (splitBudget - 1) sunkBorrows dflt ns1 natCells with
        | none => stopAt code ns
        | some (dflt', ns2) => some (.case z alts' dflt', ns2)
    else stopAt code ns
  | k => stopAt k ns

def sinkOneResetAltsAux (s : Nat) (x : Var) (c : Fir.CtorInfo) (fs : List (Option Var))
    (fVars : VSet) (u : Bool) (splitBudget : Nat) (sunkBorrows : VSet) :
    List Alt → Nat → (natCells : Bool := false) → Option (List Alt × Nat)
  | [], ns, _ => some ([], ns)
  | .mk key b :: rest, ns, natCells =>
    let s' := ns
    match sinkOneResetAux s x c fs fVars u splitBudget sunkBorrows b (ns + 1) natCells with
    | none => none
    | some (b', ns1) =>
      match sinkOneResetAltsAux s x c fs fVars u splitBudget sunkBorrows rest ns1 natCells with
      | none => none
      | some (rest', ns2) => some (.mk key (renameSlot s s' b') :: rest', ns2)

def sinkOneResetOptAux (s : Nat) (x : Var) (c : Fir.CtorInfo) (fs : List (Option Var))
    (fVars : VSet) (u : Bool) (splitBudget : Nat) (sunkBorrows : VSet) :
    Option Code → Nat → (natCells : Bool := false) → Option (Option Code × Nat)
  | none, ns, _ => some (none, ns)
  | some b, ns, natCells =>
    let s' := ns
    match sinkOneResetAux s x c fs fVars u splitBudget sunkBorrows b (ns + 1) natCells with
    | none => none
    | some (b', ns1) => some (some (renameSlot s s' b'), ns1)
end

/-- Push a single `.reset s x c fs u` past pure non-releasing bindings (`ctor` arity 0,
non-var `arg`, read-only `.prim (.arr .size)` / `.prim (.arr .get)` when safe across epoch
advance, scalar `prim` not referencing `x`) and `.case z` (`z ≠ x`, bounded by
`splitBudget` and `maxResetSplitArms`) when doing so lands it directly adjacent to `.reuse _ s`,
assigning fresh SSA slot IDs on `.case` splits so every branch keeps a distinct CFG slot register. -/
def sinkOneReset (s : Nat) (x : Var) (c : Fir.CtorInfo) (fs : List (Option Var))
    (fVars : VSet) (u : Bool) (splitBudget : Nat) (code : Code) (ns : Nat)
    (natCells : Bool := false) : Code × Nat :=
  (sinkOneResetAux s x c fs fVars u splitBudget .leaf code ns natCells).getD
    (.reset s x c fs u code, ns)

mutual
def sinkResetsAux : Code → Nat → (natCells : Bool := false) → Code × Nat
  | .act a k, ns, natCells =>
    let (k', ns') := sinkResetsAux k ns natCells
    (.act a k', ns')
  | .bind x r k, ns, natCells =>
    let (k', ns') := sinkResetsAux k ns natCells
    (.bind x r k', ns')
  | .reset s x c fs u k, ns, natCells =>
    let (k', ns1) := sinkResetsAux k ns natCells
    sinkOneReset s x c fs (VSet.ofVars (fs.filterMap id)) u maxResetSplitDepth k' ns1 natCells
  | .reuse x s c args u k, ns, natCells =>
    let (k', ns') := sinkResetsAux k ns natCells
    (.reuse x s c args u k', ns')
  | .dropSlot s k, ns, natCells =>
    let (k', ns') := sinkResetsAux k ns natCells
    (.dropSlot s k', ns')
  | .ensureUnique dst src k, ns, natCells =>
    let (k', ns') := sinkResetsAux k ns natCells
    (.ensureUnique dst src k', ns')
  | .jp j ps cap rec b k, ns, natCells =>
    let (b', ns1) := sinkResetsAux b ns natCells
    let (k', ns2) := sinkResetsAux k ns1 natCells
    (.jp j ps cap rec b' k', ns2)
  | .case x alts dflt, ns, natCells =>
    let (alts', ns1) := sinkResetsAlts alts ns natCells
    let (dflt', ns2) := sinkResetsOpt dflt ns1 natCells
    (.case x alts' dflt', ns2)
  | c, ns, _ => (c, ns)

def sinkResetsAlts : List Alt → Nat → (natCells : Bool := false) → List Alt × Nat
  | [], ns, _ => ([], ns)
  | .mk key b :: rest, ns, natCells =>
    let (b', ns1) := sinkResetsAux b ns natCells
    let (rest', ns2) := sinkResetsAlts rest ns1 natCells
    (.mk key b' :: rest', ns2)

def sinkResetsOpt : Option Code → Nat → (natCells : Bool := false) → Option Code × Nat
  | none, ns, _ => (none, ns)
  | some b, ns, natCells =>
    let (b', ns1) := sinkResetsAux b ns natCells
    (some b', ns1)
end

def sinkResets (c : Code) (natCells : Bool := false) : Code :=
  (sinkResetsAux c (slotBound c) natCells).1

/-- Place `inc`/`dec`, `@[borrowed]`, `reset`/`reuse`/`dropSlot`, and static `@[unique]` on one body. -/
def liveBodyFull (ctors : List Lam.CtorInfo) (known : Lam.Known) (borrows : BorrowSigs) (uniqs : UniqSigs)
    (selfBorrows selfUniqs : List Bool) (params : List Var) (ab : ACode) (lb : VSet)
    (natCells : Bool := false) (noReset : VSet := .leaf) : Code :=
  let owned := VSet.ofVars (Ctx.entryOwned params selfBorrows)
  let pbrw := VSet.ofVars (Ctx.entryBorrowed params selfBorrows)
  let uniq := VSet.ofVars (Ctx.entryUnique params selfBorrows selfUniqs)
  let dead := VSet.toSortedVars (VSet.diff owned lb)
  let owned' := VSet.inter owned lb
  let uniq' := VSet.inter uniq owned'
  sinkResets
    (actionPrefix (decs dead)
      (placeFbip ctors known borrows uniqs .leaf owned' .leaf pbrw uniq' [] 0 ab .leaf natCells noReset).1)
    natCells

/-- Full Track A3+A4 ownership producer: liveness + interprocedural `@[borrowed]` + interprocedural
`@[unique]` + FBIP `reset`/`reuse` placement. `noResetMap` optionally lists per-function variables
that hold raw unboxed scalar registers and must not be targeted by `reset`/`reuse`. -/
def liveMapFull (F : Fir.Program) (noResetMap : Src.NatMap VSet := .leaf) :
    Src.NatMap Code × BorrowSigs × UniqSigs :=
  let borrows := inferBorrows F
  let annotatedPairs : Src.NatMap (ACode × VSet) := F.funs.map fun fd => annotate .leaf fd.body
  let annotatedBodies : Src.NatMap ACode := annotatedPairs.map (·.1)
  let uniqs := inferUniqs F borrows annotatedBodies
  let bodies := mapWithKeyAux (fun f fd =>
    let (ab, lb) := (annotatedPairs.get? f).getD (annotate .leaf fd.body)
    let bs := borrows.getD f []
    let us := (uniqs.getD f ([], false)).1
    liveBodyFull F.ctors F.known borrows uniqs bs us (fd.params.map (·.1)) ab lb
      (noReset := noResetMap.getD f .leaf)) 0 1 F.funs
  (bodies, borrows, uniqs)

/-- Check whether `dst` and `src` have statically certified `.arr _ _` shapes with matching
`ElemKind` under `fs` (exact match with `Cfg.Rc.ArrayNative`'s fail-closed `ensureUnique` gate). -/
private def sameArrShape (fs : Fir.Shape.FunShapes) (dst src : Var) : Bool :=
  match fs.var src, fs.var dst with
  | .arr es _, .arr ed _ => es.elemKind == ed.elemKind
  | _, _ => false

private def addMaskedVars (mask : List Bool) (args : List Arg) (acc : VSet) : VSet :=
  match mask, args with
  | true :: ms, .var v :: as => addMaskedVars ms as (Src.NatSet.insert acc v)
  | _ :: ms, _ :: as => addMaskedVars ms as acc
  | _, _ => acc

private def addMaskedVarsIf (mask : List Bool) (args : List Arg) (keep : VSet) (acc : VSet) : VSet :=
  match mask, args with
  | true :: ms, .var v :: as =>
    addMaskedVarsIf ms as keep (if keep.contains v then Src.NatSet.insert acc v else acc)
  | _ :: ms, _ :: as => addMaskedVarsIf ms as keep acc
  | _, _ => acc

mutual
/-- Collect variables passed at `arrSet`-mutated argument positions of non-recursive entries to
recursive `jp` loops, non-self calls to mutating functions, and self calls passing a `.proj`-derived
alias (inserted by `PreLoopAlias`). -/
private def collectMutEntryArgs (selfFn : FunId) (selfMut : Src.NatMap (List Bool))
    (jMut : Src.NatMap (List Bool)) (activeRec projVars projAlias : VSet) (acc : VSet) : Fir.Code → VSet
  | .bind x (.call g args) k =>
    let acc1 :=
      if g == selfFn then addMaskedVarsIf (selfMut.getD g []) args projAlias acc
      else addMaskedVars (selfMut.getD g []) args acc
    collectMutEntryArgs selfFn selfMut jMut activeRec
      (VSet.eraseP projVars x) (VSet.eraseP projAlias x) acc1 k
  | .bind x (.proj _ _ _) k =>
    collectMutEntryArgs selfFn selfMut jMut activeRec
      (Src.NatSet.insert projVars x) (VSet.eraseP projAlias x) acc k
  | .bind x (.arg (.var y)) k =>
    let pv' := if projVars.contains y then Src.NatSet.insert projVars x else VSet.eraseP projVars x
    let pa' := if projVars.contains y then Src.NatSet.insert projAlias x else VSet.eraseP projAlias x
    collectMutEntryArgs selfFn selfMut jMut activeRec pv' pa' acc k
  | .bind x _ k =>
    collectMutEntryArgs selfFn selfMut jMut activeRec
      (VSet.eraseP projVars x) (VSet.eraseP projAlias x) acc k
  | .jp j ps rec body k =>
    let jMut1 :=
      if rec then
        let mb := PreLoopAlias.mutVarsCode selfMut .leaf body
        jMut.insert j (ps.map fun p => mb.contains p)
      else jMut
    let active1 := if rec then Src.NatSet.insert activeRec j else activeRec
    let pvB := ps.foldl (fun s p => VSet.eraseP s p) projVars
    let paB := ps.foldl (fun s p => VSet.eraseP s p) projAlias
    let acc1 := collectMutEntryArgs selfFn selfMut jMut1 active1 pvB paB acc body
    collectMutEntryArgs selfFn selfMut jMut1 activeRec projVars projAlias acc1 k
  | .jmp j args =>
    if activeRec.contains j then acc
    else addMaskedVars (jMut.getD j []) args acc
  | .case _ alts d =>
    let acc1 := collectMutEntryArgsAlts selfFn selfMut jMut activeRec projVars projAlias acc alts
    collectMutEntryArgsOpt selfFn selfMut jMut activeRec projVars projAlias acc1 d
  | .tcall g args =>
    if g == selfFn then addMaskedVarsIf (selfMut.getD g []) args projAlias acc
    else addMaskedVars (selfMut.getD g []) args acc
  | .ret _ | .trap => acc

private def collectMutEntryArgsAlts (selfFn : FunId) (selfMut : Src.NatMap (List Bool))
    (jMut : Src.NatMap (List Bool)) (activeRec projVars projAlias : VSet) (acc : VSet) :
    List Fir.Alt → VSet
  | [] => acc
  | .mk _ b :: rest =>
    collectMutEntryArgsAlts selfFn selfMut jMut activeRec projVars projAlias
      (collectMutEntryArgs selfFn selfMut jMut activeRec projVars projAlias acc b) rest

private def collectMutEntryArgsOpt (selfFn : FunId) (selfMut : Src.NatMap (List Bool))
    (jMut : Src.NatMap (List Bool)) (activeRec projVars projAlias : VSet) (acc : VSet) :
    Option Fir.Code → VSet
  | none => acc
  | some c => collectMutEntryArgs selfFn selfMut jMut activeRec projVars projAlias acc c
end

mutual
/-- Filter `mutArgs` to SSA alias bindings `.bind x (.arg (.var y)) k` whose `x` and `y` both
have statically certified matching `.arr _ _` shapes under `fs`. -/
private def collectAliasEnsure (fs : Fir.Shape.FunShapes) (mutArgs : VSet) (acc : VSet) :
    Fir.Code → VSet
  | .bind x (.arg (.var y)) k =>
    let acc1 := if mutArgs.contains x && sameArrShape fs x y then Src.NatSet.insert acc x else acc
    collectAliasEnsure fs mutArgs acc1 k
  | .bind _ _ k => collectAliasEnsure fs mutArgs acc k
  | .jp _ _ _ body k => collectAliasEnsure fs mutArgs (collectAliasEnsure fs mutArgs acc body) k
  | .case _ alts d =>
    collectAliasEnsureOpt fs mutArgs (collectAliasEnsureAlts fs mutArgs acc alts) d
  | .jmp .. | .ret .. | .tcall .. | .trap => acc

private def collectAliasEnsureAlts (fs : Fir.Shape.FunShapes) (mutArgs : VSet) (acc : VSet) :
    List Fir.Alt → VSet
  | [] => acc
  | .mk _ b :: rest => collectAliasEnsureAlts fs mutArgs (collectAliasEnsure fs mutArgs acc b) rest

private def collectAliasEnsureOpt (fs : Fir.Shape.FunShapes) (mutArgs : VSet) (acc : VSet) :
    Option Fir.Code → VSet
  | none => acc
  | some c => collectAliasEnsure fs mutArgs acc c
end

/-- Identify pre-loop / pre-mutating-call SSA alias bindings (`PreLoopAlias`) eligible for
`.ensureUnique dst src` emission across `F` using a precomputed shape certificate `cert`:
requires `ctor0Valid` on empty arrays and static `.arr` shape agreement under `cert`. -/
def collectEnsureVarsWithCert (F : Fir.Program) (cert : Fir.Shape.ShapeCert) : Src.NatMap VSet :=
  if !ctor0Valid F.ctors (Fir.arrInfo 0) then .leaf
  else
    let selfMut := PreLoopAlias.programMutMasks F
    mapWithKeyAux (fun f fd =>
      let mutArgs := collectMutEntryArgs f selfMut .leaf .leaf .leaf .leaf .leaf fd.body
      collectAliasEnsure (cert.fn f) mutArgs .leaf fd.body) 0 1 F.funs

/-- Identify pre-loop / pre-mutating-call SSA alias bindings (`PreLoopAlias`) eligible for
`.ensureUnique dst src` emission across `F`: requires `ctor0Valid` on empty arrays and static
`.arr` shape agreement. -/
def collectEnsureVars (F : Fir.Program) (natCells : Bool := false) : Src.NatMap VSet :=
  if !ctor0Valid F.ctors (Fir.arrInfo 0) then .leaf
  else
    let (cert, _) := if natCells then Fir.ShapeInfer.runCells F else Fir.ShapeInfer.run F
    collectEnsureVarsWithCert F cert

mutual
/-- Prune candidate `.ensureUnique x y` bindings whose source `y` is already statically `@unique`
and dead after `x := y` (so a zero-cost plain move `.bind x (.arg (.var y))` preserves `@unique`). -/
private def pruneEnsureCode (arrUniqueOk : Bool) (uniqs : UniqSigs) (ju : JUniq)
    (ensureVars : VSet) (imm uniq kept : VSet)
    (natCells : Bool := false) (succ : Option Key.CtorKey := none) : ACode → VSet
  | .bind x r k liveK =>
    match r with
    | .proj y key idx =>
      if natCells && succ == some key && idx == 0 then
        pruneEnsureCode arrUniqueOk uniqs ju ensureVars imm uniq kept natCells succ k
      else if imm.contains y then
        pruneEnsureCode arrUniqueOk uniqs ju ensureVars
          (Src.NatSet.insert imm x) (Src.NatSet.insert uniq x) kept natCells succ k
      else
        pruneEnsureCode arrUniqueOk uniqs ju ensureVars imm uniq kept natCells succ k
    | .prim (.arr op) args =>
      let sig := arrSig op
      let consumeArgs := selectArrUse .consume sig.args args
      let uniq1 := (argVars consumeArgs).foldl (fun u v => VSet.eraseP u v) uniq
      let (imm', uniq') := match sig.result with
        | .imm => (Src.NatSet.insert imm x, Src.NatSet.insert uniq1 x)
        | .fresh true =>
          if arrUniqueOk then (imm, Src.NatSet.insert uniq1 x) else (imm, uniq1)
        | .fresh false | .borrowed _ => (imm, uniq1)
      pruneEnsureCode arrUniqueOk uniqs ju ensureVars imm' uniq' kept natCells succ k
    | .prim op args =>
      let (imm', uniq') :=
        if natCells then
          match (cellsSig op args.length).result with
          | .imm => (Src.NatSet.insert imm x, Src.NatSet.insert uniq x)
          | .fresh true => (imm, Src.NatSet.insert uniq x)
          | _ => (imm, uniq)
        else
          (Src.NatSet.insert (addPrimImm (primImmArgs op args.length) args imm) x,
           Src.NatSet.insert (addPrimImm (primImmArgs op args.length) args uniq) x)
      pruneEnsureCode arrUniqueOk uniqs ju ensureVars imm' uniq' kept natCells succ k
    | .arg (.var y) =>
      if imm.contains y then
        pruneEnsureCode arrUniqueOk uniqs ju ensureVars
          (Src.NatSet.insert imm x) (Src.NatSet.insert uniq x) kept natCells succ k
      else if ensureVars.contains x && liveK.contains x then
        let kept' := if uniq.contains y && !liveK.contains y then kept else Src.NatSet.insert kept x
        let uniq' := Src.NatSet.insert (VSet.eraseP uniq y) x
        pruneEnsureCode arrUniqueOk uniqs ju ensureVars imm uniq' kept' natCells succ k
      else if uniq.contains y && !liveK.contains y then
        let uniq' := Src.NatSet.insert (VSet.eraseP uniq y) x
        pruneEnsureCode arrUniqueOk uniqs ju ensureVars imm uniq' kept natCells succ k
      else
        pruneEnsureCode arrUniqueOk uniqs ju ensureVars imm (VSet.eraseP uniq y) kept natCells succ k
    | .arg _ =>
      pruneEnsureCode arrUniqueOk uniqs ju ensureVars
        (Src.NatSet.insert imm x) (Src.NatSet.insert uniq x) kept natCells succ k
    | .ctor c args =>
      if c.arity == 0 then
        pruneEnsureCode arrUniqueOk uniqs ju ensureVars
          (Src.NatSet.insert imm x) (Src.NatSet.insert uniq x) kept natCells succ k
      else
        let uniq' := (argVars args).foldl (fun u v => VSet.eraseP u v) uniq
        pruneEnsureCode arrUniqueOk uniqs ju ensureVars imm (Src.NatSet.insert uniq' x) kept natCells succ k
    | .call g args =>
      let uniq1 := (argVars args).foldl (fun u v => VSet.eraseP u v) uniq
      let calleeRetU := (uniqs.getD g ([], false)).2
      let uniq2 := if calleeRetU then Src.NatSet.insert uniq1 x else uniq1
      pruneEnsureCode arrUniqueOk uniqs ju ensureVars imm uniq2 kept natCells succ k
  | .jp j ps _ body k _ _ _ =>
    let jpUniq := VSet.ofVars (Ctx.entryUniqueParams ps (ju.getD j []))
    let bodyUniq := VSet.union imm jpUniq
    let kept1 := pruneEnsureCode arrUniqueOk uniqs ju ensureVars imm bodyUniq kept natCells succ body
    pruneEnsureCode arrUniqueOk uniqs ju ensureVars imm uniq kept1 natCells succ k
  | .case _ alts d =>
    let kept1 := pruneEnsureAlts arrUniqueOk uniqs ju ensureVars imm uniq kept natCells succ alts
    pruneEnsureOpt arrUniqueOk uniqs ju ensureVars imm uniq kept1 natCells succ d
  | .jmp .. | .ret .. | .tcall .. | .trap => kept

private def pruneEnsureAlts (arrUniqueOk : Bool) (uniqs : UniqSigs) (ju : JUniq)
    (ensureVars : VSet) (imm uniq kept : VSet)
    (natCells : Bool := false) (succ : Option Key.CtorKey := none) : List AAlt → VSet
  | [] => kept
  | .mk _ ab _ :: rest =>
    let kept1 := pruneEnsureCode arrUniqueOk uniqs ju ensureVars imm uniq kept natCells succ ab
    pruneEnsureAlts arrUniqueOk uniqs ju ensureVars imm uniq kept1 natCells succ rest

private def pruneEnsureOpt (arrUniqueOk : Bool) (uniqs : UniqSigs) (ju : JUniq)
    (ensureVars : VSet) (imm uniq kept : VSet)
    (natCells : Bool := false) (succ : Option Key.CtorKey := none) : Option (ACode × VSet) → VSet
  | none => kept
  | some (ac, _) => pruneEnsureCode arrUniqueOk uniqs ju ensureVars imm uniq kept natCells succ ac
end

/-- Prune redundant `.ensureUnique` candidates across `F` whenever their source is already
statically `@unique` and moved (zero runtime cost). -/
def pruneEnsureMap (F : Fir.Program) (borrows : BorrowSigs) (annotated : Src.NatMap ACode)
    (uniqs : UniqSigs) (jMaps : Src.NatMap JUniq) (ensureMap : Src.NatMap VSet)
    (natCells : Bool := false) : Src.NatMap VSet :=
  let arrUniqueOk := ctor0Valid F.ctors (Fir.arrInfo 0)
  mapWithKeyAux (fun f fd =>
    let ev := ensureMap.getD f .leaf
    if VSet.isEmpty ev then .leaf
    else match annotated.get? f with
    | none => .leaf
    | some ab =>
      let bs := borrows.getD f []
      let us := (uniqs.getD f ([], false)).1
      let initUniq := VSet.ofVars (Ctx.entryUnique (fd.params.map (·.1)) bs us)
      let ju := jMaps.getD f .leaf
      pruneEnsureCode arrUniqueOk uniqs ju ev .leaf initUniq .leaf natCells F.known.natSucc ab) 0 1 F.funs

/-- Full counted-cells (`natCells := true`) ownership producer: interprocedural `@borrowed`,
interprocedural & join-point `@unique`, epoch-borrowed `proj`/`arrGet`, and FBIP `reset`/`reuse`.
`noResetMap` optionally lists per-function variables that hold raw unboxed scalar registers and
must not be targeted by `reset`/`reuse`. -/
def liveMapCellsFull (F : Fir.Program) (noResetMap : Src.NatMap VSet := .leaf) :
    Src.NatMap Code × BorrowSigs × UniqSigs :=
  let borrows := inferBorrowsWith F true (natCells := true)
  let annotatedPairs : Src.NatMap (ACode × VSet) := F.funs.map fun fd => annotate .leaf fd.body
  let annotatedBodies : Src.NatMap ACode := annotatedPairs.map (·.1)
  let uniqs := inferUniqs F borrows annotatedBodies (useJoinUniq := true) (ensureMap := .leaf) (natCells := true)
  let bodies := mapWithKeyAux (fun f fd =>
    let (ab, lb) := (annotatedPairs.get? f).getD (annotate .leaf fd.body)
    let bs := borrows.getD f []
    let us := (uniqs.getD f ([], false)).1
    liveBodyFull F.ctors F.known borrows uniqs bs us (fd.params.map (·.1)) ab lb
      (natCells := true) (noReset := noResetMap.getD f .leaf)) 0 1 F.funs
  (bodies, borrows, uniqs)

/-- Array-aware counted-cells (`natCells := true`) ownership producer without `reset`/`reuse`
using a precomputed shape certificate `cert` (interprocedural `@borrowed` + `@unique` + pruned
`ensureUnique` + epoch-borrowed `proj`/`arrGet`). -/
def liveMapArrCellsWithCert (F : Fir.Program) (cert : Fir.Shape.ShapeCert) :
    Src.NatMap Code × BorrowSigs × UniqSigs :=
  let borrows := inferBorrowsWith F false (natCells := true)
  let annotatedPairs : Src.NatMap (ACode × VSet) := F.funs.map fun fd => annotate .leaf fd.body
  let annotatedBodies : Src.NatMap ACode := annotatedPairs.map (·.1)
  let ensureMap0 := collectEnsureVarsWithCert F cert
  let (uniqs0, jMaps0) := inferUniqsWithJ F borrows annotatedBodies true ensureMap0 (natCells := true)
  let ensureMap := pruneEnsureMap F borrows annotatedBodies uniqs0 jMaps0 ensureMap0 (natCells := true)
  let uniqs := inferUniqs F borrows annotatedBodies true ensureMap (natCells := true)
  let bodies := mapWithKeyAux (fun f fd =>
    let (ab, lb) := (annotatedPairs.get? f).getD (annotate .leaf fd.body)
    let bs := borrows.getD f []
    liveBodyWithAnnotated borrows bs (fd.params.map (·.1)) ab lb (ensureMap.getD f .leaf)
      (natCells := true) (succ := F.known.natSucc)) 0 1 F.funs
  (bodies, borrows, uniqs)

/-- Array-aware counted-cells (`natCells := true`) ownership producer without `reset`/`reuse`
(interprocedural `@borrowed` + `@unique` + pruned `ensureUnique` + epoch-borrowed `proj`/`arrGet`). -/
def liveMapArrCells (F : Fir.Program) : Src.NatMap Code × BorrowSigs × UniqSigs :=
  let cert := if ctor0Valid F.ctors (Fir.arrInfo 0) then (Fir.ShapeInfer.runCells F).1 else {}
  liveMapArrCellsWithCert F cert

/-- Counted-cells (`natCells := true`) ownership producer with interprocedural `@borrowed` only
(fallback when `@unique` masks or `reset`/`reuse` are refused or exceed limits). -/
def liveMapWithArrCells (F : Fir.Program) : Src.NatMap Code × BorrowSigs :=
  let borrows := inferBorrowsWith F false (natCells := true)
  let bodies := mapWithKeyAux (fun f fd =>
    liveBodyWith borrows (borrows.getD f []) (fd.params.map (·.1)) fd.body
      (natCells := true) (succ := F.known.natSucc)) 0 1 F.funs
  (bodies, borrows)

/-- Array-aware ownership producer: backwards liveness + interprocedural `@borrowed` +
interprocedural & join-point `@unique` + pruned pre-loop `ensureUnique` + epoch-borrowed `arrGet`,
without `reset`/`reuse` markers (admitted directly by `Cfg.Rc.ArrayNative` / `Cfg.Rc.ArrayInline`). -/
def liveMapArr (F : Fir.Program) : Src.NatMap Code × BorrowSigs × UniqSigs :=
  let borrows := inferBorrowsWith F false
  let annotatedPairs : Src.NatMap (ACode × VSet) := F.funs.map fun fd => annotate .leaf fd.body
  let annotatedBodies : Src.NatMap ACode := annotatedPairs.map (·.1)
  let ensureMap0 := collectEnsureVars F
  let (uniqs0, jMaps0) := inferUniqsWithJ F borrows annotatedBodies (useJoinUniq := true) (ensureMap := ensureMap0)
  let ensureMap := pruneEnsureMap F borrows annotatedBodies uniqs0 jMaps0 ensureMap0
  let uniqs := inferUniqs F borrows annotatedBodies (useJoinUniq := true) (ensureMap := ensureMap)
  let bodies := mapWithKeyAux (fun f fd =>
    let (ab, lb) := (annotatedPairs.get? f).getD (annotate .leaf fd.body)
    let bs := borrows.getD f []
    liveBodyWithAnnotated borrows bs (fd.params.map (·.1)) ab lb (ensureMap.getD f .leaf)) 0 1 F.funs
  (bodies, borrows, uniqs)

/-- Alias for `liveMapArr` (join-point `@unique` + pre-loop `ensureUnique` are enabled by default). -/
def liveMapArrJ (F : Fir.Program) : Src.NatMap Code × BorrowSigs × UniqSigs :=
  liveMapArr F

/-- Array-aware ownership producer with interprocedural `@borrowed` only (fallback when
`@unique` masks are refused or exceed limits). -/
def liveMapWithArr (F : Fir.Program) : Src.NatMap Code × BorrowSigs :=
  let borrows := inferBorrowsWith F false
  let bodies := mapWithKeyAux (fun f fd =>
    liveBodyWith borrows (borrows.getD f []) (fd.params.map (·.1)) fd.body) 0 1 F.funs
  (bodies, borrows)

/-- Place `inc`/`dec` on every function in a FIR program by liveness + interprocedural borrows. -/
def liveMapWith (F : Fir.Program) : Src.NatMap Code × BorrowSigs :=
  let borrows := inferBorrows F
  let bodies := mapWithKeyAux (fun f fd =>
    liveBodyWith borrows (borrows.getD f []) (fd.params.map (·.1)) fd.body) 0 1 F.funs
  (bodies, borrows)

/-- Place `inc`/`dec` on one FIR function body by liveness (without borrowed parameters). With
`natCells` every primitive is placed under its big-`Nat` signature (`cellsSig`): an operand is
read and released after its last use, a `Nat` result is owned. -/
def liveBody (params : List Var) (body : Fir.Code) (natCells : Bool := false)
    (succ : Option Key.CtorKey := none) : Code :=
  let (ab, lb) := annotate .leaf body
  let owned := VSet.ofVars params
  let dead := VSet.toSortedVars (VSet.diff owned lb)
  let owned' := VSet.inter owned lb
  actionPrefix (decs dead) (place natCells succ .leaf owned' .leaf ab)

/-- Place `inc`/`dec` on every function in a FIR program by liveness, in the mode `natCells`. -/
def liveMap (F : Fir.Program) (natCells : Bool := false) : Src.NatMap Code :=
  F.funs.map fun fd => liveBody (fd.params.map (·.1)) fd.body natCells F.known.natSucc

/-! ## Deep-uniqueness FBIP producer (`liveMapDeep`, O2)

Extends `inferUniqs` and `placeFbip` with deep uniqueness (`dun ⊆ uniq`), propagating `dun`
through `reset` field promotion, constructor allocation, and unique `reuse`. Every result is
untrusted and validated fail-closed by `Own.Plain.checkDeepOwned` / `checkSemanticNoRc`. -/

private def checkCallArgsDeep (borrows : BorrowSigs) (g : FunId) (imm uniq dun : VSet)
    (keepAlive : VSet) (args : List Arg) (st : UniqSigs × DunSigs × Bool) :
    UniqSigs × DunSigs × Bool × VSet × VSet :=
  let bs := borrows.getD g []
  let ownedArgs := selectOwnedArgs bs args
  let counts := countNonImmArgs imm ownedArgs
  let (st', uniq', dun') := (args.zipIdx).foldl (fun (acc, u, d) (a, idx) =>
    let isBrw := bs.getD idx false
    let isCalleeU := (acc.1.getD g ([], false)).1.getD idx false
    let isCalleeD := (acc.2.1.getD g ([], false)).1.getD idx false
    match a with
    | .var v =>
      if isBrw then
        (acc, VSet.eraseP u v, VSet.eraseP d v)
      else
        let okU := imm.contains v || (u.contains v && !keepAlive.contains v && counts.getD v 0 == 1)
        let okD := imm.contains v || (d.contains v && !keepAlive.contains v && counts.getD v 0 == 1)
        let (uMap, ch1) :=
          if isCalleeU && !okU then clearParamUniq acc.1 g idx else (acc.1, false)
        let (dMap, ch2) :=
          if isCalleeD && !(okU && okD) then clearParamUniq acc.2.1 g idx else (acc.2.1, false)
        ((uMap, dMap, acc.2.2 || ch1 || ch2), VSet.eraseP u v, VSet.eraseP d v)
    | _ => (acc, u, d)) (st, uniq, dun)
  (st'.1, st'.2.1, st'.2.2, uniq', dun')

private def checkJmpArgsDeep (imm uniq dun : VSet) (captured : List Var) (j : JoinId)
    (args : List Arg) (ju : JUniq) (jd : JDun) : JUniq × JDun × Bool :=
  let capSet := VSet.ofVars captured
  let counts := countNonImmArgs imm args
  args.zipIdx.foldl (fun (acc : JUniq × JDun × Bool) (a, idx) =>
    match a with
    | .var v =>
      if imm.contains v then acc
      else
        let okU := uniq.contains v && counts.getD v 0 == 1 && !capSet.contains v
        let okD := dun.contains v && counts.getD v 0 == 1 && !capSet.contains v
        let (ju', ch1) := if !okU then clearJoinParamUniq acc.1 j idx else (acc.1, false)
        let (jd', ch2) := if !(okU && okD) then clearJoinParamUniq acc.2.1 j idx else (acc.2.1, false)
        (ju', jd', acc.2.2 || ch1 || ch2)
    | _ => acc) (ju, jd, false)

mutual
private def refineDeepCode (ctors : List Lam.CtorInfo) (known : Lam.Known) (borrows : BorrowSigs)
    (arrUniqueOk : Bool) (f : FunId) (jCaps : Src.NatMap (List Var))
    (owned imm pbrw uniq dun : VSet) (slots : ActiveSlots)
    (st : UniqSigs × DunSigs × JUniq × JDun × Bool) (ac : ACode) (brw : VSet := .leaf) :
    UniqSigs × DunSigs × JUniq × JDun × Bool :=
  match ac with
  | .bind x r k liveK =>
    match r with
    | .proj y key j =>
      if imm.contains y then
        refineDeepCode ctors known borrows arrUniqueOk f jCaps owned
          (Src.NatSet.insert imm x) pbrw (Src.NatSet.insert uniq x) (Src.NatSet.insert dun x) slots st k (VSet.inter brw liveK)
      else if pbrw.contains y then
        let dead := VSet.toSortedVars (VSet.diff owned liveK)
        let owned' := VSet.inter owned liveK
        let brw' := if dead.isEmpty then VSet.inter brw liveK else .leaf
        refineDeepCode ctors known borrows arrUniqueOk f jCaps owned' imm
          (Src.NatSet.insert pbrw x) (VSet.inter uniq owned') (VSet.inter dun owned') slots st k brw'
      else
        let tryProjReset : Option (UniqSigs × DunSigs × JUniq × JDun × Bool) :=
          if !VSet.isEmpty brw || !owned.contains y ||
              known.natZero == some key || known.natSucc == some key then none
          else match Fir.CtorInfo.ofKey ctors key with
          | none => none
          | some ctor =>
            if ctor.tag != 0 || !(j < ctor.arity) then none
            else match Ctx.validReuseCtor ctor with
            | none => none
            | some cls =>
              match _hpeel : peelProjs y key ctor.arity k liveK with
              | (moreProjs, bodyAfter, liveAfter) =>
                let projs := (x, j) :: moreProjs
                let hasCtor := hasMatchingCtor cls bodyAfter
                if liveAfter.contains y || (!hasCtor && !dun.contains y) then none
                else match buildResetFields ctor.arity liveAfter projs with
                | none => none
                | some fields =>
                  let liveVars := fields.filterMap id
                  if !hasCtor && liveVars.isEmpty then none
                  else
                    let ownedOther := VSet.eraseP owned y
                    let ownedMid := VSet.inter ownedOther liveAfter
                    let ownedAfter := VSet.addVars ownedMid liveVars
                    let yIsDun := dun.contains y
                    let yIsU := uniq.contains y
                    let uniqBase := VSet.inter (VSet.eraseP uniq y) ownedAfter
                    let dunBase := VSet.inter (VSet.eraseP dun y) ownedAfter
                    let freshLive := liveVars.filter (fun v => !imm.contains v && !ownedOther.contains v && !pbrw.contains v)
                    let uniqAfter := if yIsDun then VSet.addVars uniqBase freshLive else uniqBase
                    let dunAfter := if yIsDun then VSet.addVars dunBase freshLive else dunBase
                    let slots' := if hasCtor then (0, cls, yIsU) :: slots else slots
                    some (refineDeepCode ctors known borrows arrUniqueOk f jCaps ownedAfter imm pbrw
                      uniqAfter dunAfter slots' st bodyAfter .leaf)
        match tryProjReset with
        | some res => res
        | none =>
          if liveK.contains x && canBorrowProj owned x k then
            let brw' := Src.NatSet.insert (VSet.inter brw liveK) x
            refineDeepCode ctors known borrows arrUniqueOk f jCaps owned imm pbrw
              uniq dun slots st k brw'
          else
            let dead := VSet.toSortedVars (VSet.diff owned liveK)
            let emitsInc := liveK.contains x
            let owned1 := if emitsInc then Src.NatSet.insert owned x else owned
            let owned' := VSet.inter owned1 liveK
            let dunSrc := if emitsInc then VSet.inter imm dun else dun
            let brw' := if dead.isEmpty then VSet.inter brw liveK else .leaf
            refineDeepCode ctors known borrows arrUniqueOk f jCaps owned' imm pbrw
              (VSet.inter uniq owned') (VSet.inter dunSrc owned') slots st k brw'
    | .prim (.arr op) args =>
      let sig := arrSig op
      let consumeArgs := selectArrUse .consume sig.args args
      let readArgs := selectArrUse .read sig.args args
      let keepAlive := VSet.union liveK (VSet.ofVars (argVars readArgs))
      let (incs, ownedAfterTake) := consume owned imm keepAlive consumeArgs
      let ownedKeep := VSet.inter ownedAfterTake liveK
      let allCD := argsAllDun imm dun keepAlive consumeArgs && incs.isEmpty
      let uniqBase := VSet.inter ((argVars consumeArgs).foldl (fun u v => VSet.eraseP u v) uniq) ownedKeep
      let dunCleared := if !incs.isEmpty || DeepCtx.arrOpMayShareRead op then VSet.inter imm dun else dun
      let dunBase := VSet.inter ((argVars consumeArgs).foldl (fun d v => VSet.eraseP d v) dunCleared) ownedKeep
      match sig.result with
      | .imm =>
        refineDeepCode ctors known borrows arrUniqueOk f jCaps ownedKeep
          (Src.NatSet.insert imm x) pbrw (Src.NatSet.insert uniqBase x) (Src.NatSet.insert dunBase x) slots st k
      | .fresh uFlag =>
        let uniqOk := uFlag && arrUniqueOk
        let dunOk := uniqOk && match op with
          | .empty => true
          | .set | .push | .pop => allCD
          | .replicate => match args with | [_, .var v] => imm.contains v | [_, _] => true | _ => false
          | _ => false
        let ownedNext := if liveK.contains x then Src.NatSet.insert ownedKeep x else ownedKeep
        let uniqNext := if liveK.contains x && uniqOk then Src.NatSet.insert uniqBase x else uniqBase
        let dunNext := if liveK.contains x && dunOk then Src.NatSet.insert dunBase x else dunBase
        refineDeepCode ctors known borrows arrUniqueOk f jCaps ownedNext imm pbrw uniqNext dunNext slots st k
      | .borrowed _ =>
        let ownedAcross := VSet.inter ownedAfterTake keepAlive
        let deadAfter := VSet.toSortedVars (VSet.diff ownedAcross liveK)
        let emitsInc := liveK.contains x && !(deadAfter.isEmpty && canBorrowProj ownedKeep x k)
        let ownedNext := if emitsInc then Src.NatSet.insert ownedKeep x else ownedKeep
        let dunNext := if emitsInc then VSet.inter imm dunBase else dunBase
        refineDeepCode ctors known borrows arrUniqueOk f jCaps ownedNext imm pbrw uniqBase dunNext slots st k
    | .prim op args =>
      let (owned1, imm1) := applyPrimImm (primImmArgs op args.length) args (owned, imm)
      let imm' := Src.NatSet.insert imm1 x
      let dead := VSet.toSortedVars (VSet.diff owned1 liveK)
      let owned' := VSet.inter owned1 liveK
      let uniq' := VSet.union (VSet.inter uniq owned') (VSet.inter imm' (Src.NatSet.insert (addPrimImm (primImmArgs op args.length) args uniq) x))
      let dun' := VSet.union (VSet.inter dun owned') (VSet.inter imm' (Src.NatSet.insert (addPrimImm (primImmArgs op args.length) args dun) x))
      let brw' := if dead.isEmpty then VSet.inter (VSet.diff brw imm') liveK else .leaf
      refineDeepCode ctors known borrows arrUniqueOk f jCaps owned' imm' pbrw uniq' dun' slots st k brw'
    | .arg (.var y) =>
      if imm.contains y then
        let u' := if uniq.contains y then Src.NatSet.insert uniq x else uniq
        let d' := if dun.contains y then Src.NatSet.insert dun x else dun
        refineDeepCode ctors known borrows arrUniqueOk f jCaps owned (Src.NatSet.insert imm x) pbrw u' d' slots st k (VSet.inter brw liveK)
      else if !owned.contains y && pbrw.contains y then
        let owned' := VSet.inter owned liveK
        refineDeepCode ctors known borrows arrUniqueOk f jCaps owned' imm (Src.NatSet.insert pbrw x)
          (VSet.inter uniq owned') (VSet.inter dun owned') slots st k
      else
        let movedU := uniq.contains y && !liveK.contains y
        let movedD := dun.contains y && !liveK.contains y
        let (incs, owned1) := consume owned imm liveK [.var y]
        let owned2 := if liveK.contains x then Src.NatSet.insert owned1 x else owned1
        let dunSrc := if !incs.isEmpty then VSet.inter imm dun else dun
        let u1 := VSet.inter (VSet.eraseP uniq y) owned2
        let d1 := VSet.inter (VSet.eraseP dunSrc y) owned2
        let u2 := if liveK.contains x && movedU then Src.NatSet.insert u1 x else u1
        let d2 := if liveK.contains x && movedD && incs.isEmpty then Src.NatSet.insert d1 x else d1
        refineDeepCode ctors known borrows arrUniqueOk f jCaps owned2 imm pbrw u2 d2 slots st k
    | .arg _ =>
      refineDeepCode ctors known borrows arrUniqueOk f jCaps owned (Src.NatSet.insert imm x) pbrw
        (Src.NatSet.insert uniq x) (Src.NatSet.insert dun x) slots st k (VSet.inter brw liveK)
    | .ctor c args =>
      if c.arity == 0 then
        let valid0 := ctor0Valid ctors c
        let u' := if valid0 then Src.NatSet.insert uniq x else uniq
        let d' := if valid0 then Src.NatSet.insert dun x else dun
        refineDeepCode ctors known borrows arrUniqueOk f jCaps owned (Src.NatSet.insert imm x) pbrw u' d' slots st k (VSet.inter brw liveK)
      else
        let allD := argsAllDun imm dun liveK args
        let (incs, owned1) := consume owned imm liveK args
        let owned2 := VSet.inter owned1 liveK
        let dunSrc := if !incs.isEmpty then VSet.inter imm dun else dun
        let u1 := VSet.inter ((argVars args).foldl (fun u v => VSet.eraseP u v) uniq) owned2
        let d1 := VSet.inter ((argVars args).foldl (fun d v => VSet.eraseP d v) dunSrc) owned2
        let isNat := known.natZero == some c.key || known.natSucc == some c.key
        let (slotUniq, slots') :=
          match (if isNat then none else Ctx.validReuseCtor c >>= fun cls => pickSlot cls slots) with
          | some ((_, su), sl') => (su, sl')
          | none => (true, slots)
        let owned3 := if liveK.contains x then Src.NatSet.insert owned2 x else owned2
        let u2 := if liveK.contains x then Src.NatSet.insert u1 x else u1
        let d2 := if liveK.contains x && slotUniq && allD && incs.isEmpty then Src.NatSet.insert d1 x else d1
        refineDeepCode ctors known borrows arrUniqueOk f jCaps owned3 imm pbrw u2 d2 slots' st k
    | .call g args =>
      let bs := borrows.getD g []
      let ownedArgs := selectOwnedArgs bs args
      let borrowedArgs := selectBorrowedArgs bs args
      let keepAlive := VSet.union liveK (VSet.ofVars (argVars borrowedArgs))
      let hasNonImmBrw := (argVars borrowedArgs).any (!imm.contains ·)
      let (incs, ownedAfterTake) := consume owned imm keepAlive ownedArgs
      let dunPre := if !incs.isEmpty then VSet.inter imm dun else dun
      let (uMap, dMap, ch, u1, d1) :=
        checkCallArgsDeep borrows g imm uniq dunPre keepAlive args (st.1, st.2.1, st.2.2.2.2)
      let ownedAfterCall := VSet.inter ownedAfterTake liveK
      let u2 := VSet.inter u1 ownedAfterCall
      let d2 := VSet.inter (if hasNonImmBrw then VSet.inter imm d1 else d1) ownedAfterCall
      let calleeRetU := (uMap.getD g ([], false)).2
      let calleeRetD := (dMap.getD g ([], false)).2
      let ownedFinal := if liveK.contains x then Src.NatSet.insert ownedAfterCall x else ownedAfterCall
      let uFinal := if liveK.contains x && calleeRetU then Src.NatSet.insert u2 x else u2
      let dFinal := if liveK.contains x && calleeRetU && calleeRetD then Src.NatSet.insert d2 x else d2
      refineDeepCode ctors known borrows arrUniqueOk f jCaps ownedFinal imm pbrw uFinal dFinal slots
        (uMap, dMap, st.2.2.1, st.2.2.2.1, ch) k
  | .jp j ps _ body k captured liveBody liveK =>
    let captured' := captured.filter (fun c => !imm.contains c && !pbrw.contains c)
    let jCaps' := jCaps.insert j captured'
    let capturedSet := VSet.ofVars captured'
    let ownedBody := VSet.inter (VSet.addVars capturedSet ps) liveBody
    let jpU := VSet.ofVars (Ctx.entryUniqueParams ps (st.2.2.1.getD j []))
    let jpD := VSet.ofVars (Ctx.entryUniqueParams ps (zipAnd (st.2.2.1.getD j []) (st.2.2.2.1.getD j [])))
    let st1 := refineDeepCode ctors known borrows arrUniqueOk f jCaps' ownedBody imm pbrw
      (VSet.union (VSet.inter imm uniq) (VSet.inter jpU ownedBody))
      (VSet.union (VSet.inter imm dun) (VSet.inter jpD ownedBody)) [] st body
    let ownedK := VSet.inter owned liveK
    let (keepSlots, _) := splitSlotsFor k slots
    refineDeepCode ctors known borrows arrUniqueOk f jCaps' ownedK imm pbrw
      (VSet.inter uniq ownedK) (VSet.inter dun ownedK) keepSlots st1 k
  | .jmp j args =>
    let (ju', jd', ch) := checkJmpArgsDeep imm uniq dun (jCaps.getD j []) j args st.2.2.1 st.2.2.2.1
    (st.1, st.2.1, ju', jd', st.2.2.2.2 || ch)
  | .case x alts d =>
    let st1 := refineDeepAlts ctors known borrows arrUniqueOk f jCaps owned imm pbrw uniq dun slots st x alts
    refineDeepOpt ctors known borrows arrUniqueOk f jCaps owned imm pbrw uniq dun slots st1 d
  | .ret a =>
    let retU := (st.1.getD f ([], false)).2
    let retD := (st.2.1.getD f ([], false)).2
    match a with
    | .var y =>
      let (uMap, ch1) :=
        if retU && !(imm.contains y || uniq.contains y) then clearRetUniq st.1 f else (st.1, false)
      let (dMap, ch2) :=
        if retD && !(imm.contains y || dun.contains y) then clearRetUniq st.2.1 f else (st.2.1, false)
      (uMap, dMap, st.2.2.1, st.2.2.2.1, st.2.2.2.2 || ch1 || ch2)
    | _ => st
  | .tcall g args =>
    let (uMap, dMap, ch1, _, _) :=
      checkCallArgsDeep borrows g imm uniq dun .leaf args (st.1, st.2.1, st.2.2.2.2)
    let selfRetU := (uMap.getD f ([], false)).2
    let calleeRetU := (uMap.getD g ([], false)).2
    let (uMap', ch2) := if selfRetU && !calleeRetU then clearRetUniq uMap f else (uMap, false)
    let selfRetD := (dMap.getD f ([], false)).2
    let calleeRetD := (dMap.getD g ([], false)).2
    let (dMap', ch3) := if selfRetD && !(calleeRetU && calleeRetD) then clearRetUniq dMap f else (dMap, false)
    (uMap', dMap', st.2.2.1, st.2.2.2.1, ch1 || ch2 || ch3)
  | .trap => st
termination_by ac.sz
decreasing_by
  all_goals simp_wf
  all_goals simp only [ACode.sz]
  all_goals first
    | omega
    | (have hle := peelProjs_sz_le y key ctor.arity k liveK
       rw [_hpeel] at hle
       dsimp only at hle
       omega)

private def refineDeepAlts (ctors : List Lam.CtorInfo) (known : Lam.Known) (borrows : BorrowSigs)
    (arrUniqueOk : Bool) (f : FunId) (jCaps : Src.NatMap (List Var))
    (owned imm pbrw uniq dun : VSet) (slots : ActiveSlots)
    (st : UniqSigs × DunSigs × JUniq × JDun × Bool) (x : Var) (alts : List AAlt) :
    UniqSigs × DunSigs × JUniq × JDun × Bool :=
  match alts with
  | [] => st
  | .mk key ab lb :: rest =>
    let (keepSlots, _) := splitSlotsFor ab slots
    let st1 :=
      let tryReset : Option (UniqSigs × DunSigs × JUniq × JDun × Bool) :=
        if !owned.contains x || imm.contains x || pbrw.contains x ||
            known.natZero == some key || known.natSucc == some key then none
        else match Fir.CtorInfo.ofKey ctors key with
        | none => none
        | some ctor =>
          match Ctx.validReuseCtor ctor with
          | none => none
          | some cls =>
            match _hpeel : peelProjs x key ctor.arity ab lb with
            | (projs, bodyAfter, liveAfter) =>
              let hasCtor := hasMatchingCtor cls bodyAfter
              if liveAfter.contains x || (!hasCtor && !(dun.contains x && !projs.isEmpty)) then none
              else match buildResetFields ctor.arity liveAfter projs with
              | none => none
              | some fields =>
                let ownedMid := VSet.inter (VSet.eraseP owned x) lb
                let liveVars := fields.filterMap id
                let ownedAfter := VSet.inter (VSet.addVars ownedMid liveVars) liveAfter
                let xIsDun := dun.contains x
                let xIsU := uniq.contains x
                let uniqBase := VSet.inter (VSet.eraseP uniq x) ownedAfter
                let dunBase := VSet.inter (VSet.eraseP dun x) ownedAfter
                let freshLive := liveVars.filter (fun v => !imm.contains v && !ownedMid.contains v && !pbrw.contains v)
                let uniqAfter := if xIsDun then VSet.addVars uniqBase freshLive else uniqBase
                let dunAfter := if xIsDun then VSet.addVars dunBase freshLive else dunBase
                let slots' := if hasCtor then (0, cls, xIsU) :: keepSlots else keepSlots
                some (refineDeepCode ctors known borrows arrUniqueOk f jCaps ownedAfter imm pbrw
                  uniqAfter dunAfter slots' st bodyAfter)
      match tryReset with
      | some r => r
      | none =>
        let owned' := VSet.inter owned lb
        refineDeepCode ctors known borrows arrUniqueOk f jCaps owned' imm pbrw
          (VSet.inter uniq owned') (VSet.inter dun owned') keepSlots st ab
    refineDeepAlts ctors known borrows arrUniqueOk f jCaps owned imm pbrw uniq dun slots st1 x rest
termination_by ACode.altsSz alts
decreasing_by
  all_goals simp_wf
  all_goals simp only [ACode.altsSz]
  all_goals first
    | omega
    | (have hle := peelProjs_sz_le x key ctor.arity ab lb
       rw [_hpeel] at hle
       dsimp only at hle
       omega)

private def refineDeepOpt (ctors : List Lam.CtorInfo) (known : Lam.Known) (borrows : BorrowSigs)
    (arrUniqueOk : Bool) (f : FunId) (jCaps : Src.NatMap (List Var))
    (owned imm pbrw uniq dun : VSet) (slots : ActiveSlots)
    (st : UniqSigs × DunSigs × JUniq × JDun × Bool) (opt : Option (ACode × VSet)) :
    UniqSigs × DunSigs × JUniq × JDun × Bool :=
  match opt with
  | none => st
  | some (ad, ld) =>
    let (keepSlots, _) := splitSlotsFor ad slots
    let owned' := VSet.inter owned ld
    refineDeepCode ctors known borrows arrUniqueOk f jCaps owned' imm pbrw
      (VSet.inter uniq owned') (VSet.inter dun owned') keepSlots st ad
termination_by ACode.optSz opt
decreasing_by
  simp_wf
  simp only [ACode.optSz]
  omega
end

/-- Optimistic interprocedural inference of `(uniqs, duns, jUniqsMap, jDunsMap)` accounting for
deep-uniqueness field promotion on `reset` (O2). -/
def inferDeepUniqs (F : Fir.Program) (borrows : BorrowSigs)
    (annotated : Src.NatMap (ACode × VSet)) :
    UniqSigs × DunSigs × Src.NatMap JUniq × Src.NatMap JDun :=
  let expSet := VSet.ofVars F.exports
  let arrUniqueOk := ctor0Valid F.ctors (Fir.arrInfo 0)
  let initU : UniqSigs := (List.range F.size).foldl (init := .leaf) fun m f =>
    match F.fun? f with
    | none => m
    | some fd =>
      let isExp := expSet.contains f
      let bs := borrows.getD f []
      let us := (List.range fd.params.length).map fun i =>
        !isExp && !(bs.getD i false)
      m.insert f (us, true)
  let initJ : Src.NatMap JUniq := annotated.map fun (ab, _) => seedACodeJUniq .leaf ab
  let rec go : Nat → UniqSigs → DunSigs → Src.NatMap JUniq → Src.NatMap JDun →
      UniqSigs × DunSigs × Src.NatMap JUniq × Src.NatMap JDun
    | 0, u, d, ju, jd => (u, d, ju, jd)
    | fuel + 1, u, d, ju, jd =>
      let (u', d', ju', jd', ch) := (List.range F.size).foldl (init := (u, d, ju, jd, false))
        fun (uA, dA, juA, jdA, chA) f =>
          match F.fun? f, annotated.get? f with
          | some fd, some (ab, lb) =>
            let bs := borrows.getD f []
            let us := (uA.getD f ([], false)).1
            let ds := (dA.getD f ([], false)).1
            let params := fd.params.map (·.1)
            let owned0 := VSet.inter (VSet.ofVars (Ctx.entryOwned params bs)) lb
            let pbrw0 := VSet.ofVars (Ctx.entryBorrowed params bs)
            let uniq0 := VSet.inter (VSet.ofVars (Ctx.entryUnique params bs us)) owned0
            let dun0 := VSet.inter (VSet.ofVars (Ctx.entryUnique params bs (zipAnd us ds))) owned0
            let (u1, d1, ju1, jd1, ch1) :=
              refineDeepCode F.ctors F.known borrows arrUniqueOk f .leaf owned0 .leaf pbrw0 uniq0 dun0 []
                (uA, dA, juA.getD f .leaf, jdA.getD f .leaf, chA) ab
            (u1, d1, juA.insert f ju1, jdA.insert f jd1, ch1)
          | _, _ => (uA, dA, juA, jdA, chA)
      if ch then go fuel u' d' ju' jd' else (u', d', ju', jd')
  let (uF, dF, juF, jdF) := go 64 initU initU initJ initJ
  (uF, dF, juF.map pruneJUniq, jdF.map pruneJUniq)

/-- Deep-uniqueness-aware FBIP placement: promotes live projected fields of a `dun` `reset`
scrutinee into both `uniq` and `dun`, unlocking static-unique `resetU`/`reuseU` across recursive
data structures and static deep drops. -/
def placeFbipDeep (ctors : List Lam.CtorInfo) (known : Lam.Known) (borrows : BorrowSigs)
    (uniqs : UniqSigs) (duns : DunSigs) (jUniqs : JUniq) (jDuns : JDun)
    (Δ : Src.NatMap VSet) (owned imm pbrw uniq dun : VSet) (slots : ActiveSlots) (nextSlot : Nat)
    (ac : ACode) (brw : VSet := .leaf) (noReset : VSet := .leaf) : Code × Nat :=
  placeFbipCore true ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned imm pbrw uniq dun slots nextSlot ac brw

def placeAltsFbipDeep (ctors : List Lam.CtorInfo) (known : Lam.Known) (borrows : BorrowSigs)
    (uniqs : UniqSigs) (duns : DunSigs) (jUniqs : JUniq) (jDuns : JDun)
    (Δ : Src.NatMap VSet) (owned imm pbrw uniq dun : VSet) (slots : ActiveSlots) (nextSlot : Nat)
    (x : Var) (alts : List AAlt) (noReset : VSet := .leaf) : List Alt × Nat :=
  placeAltsFbipCore true ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned imm pbrw uniq dun slots nextSlot x alts

def placeOptFbipDeep (ctors : List Lam.CtorInfo) (known : Lam.Known) (borrows : BorrowSigs)
    (uniqs : UniqSigs) (duns : DunSigs) (jUniqs : JUniq) (jDuns : JDun)
    (Δ : Src.NatMap VSet) (owned imm pbrw uniq dun : VSet) (slots : ActiveSlots) (nextSlot : Nat)
    (opt : Option (ACode × VSet)) (noReset : VSet := .leaf) : Option Code × Nat :=
  placeOptFbipCore true ctors known noReset borrows uniqs duns jUniqs jDuns Δ owned imm pbrw uniq dun slots nextSlot opt

def liveBodyDeep (ctors : List Lam.CtorInfo) (known : Lam.Known) (borrows : BorrowSigs)
    (uniqs : UniqSigs) (duns : DunSigs) (jUniqs : JUniq) (jDuns : JDun)
    (selfBorrows selfUniqs selfDuns : List Bool) (params : List Var) (ab : ACode) (lb : VSet) : Code :=
  let owned := VSet.ofVars (Ctx.entryOwned params selfBorrows)
  let pbrw := VSet.ofVars (Ctx.entryBorrowed params selfBorrows)
  let uniq := VSet.ofVars (Ctx.entryUnique params selfBorrows selfUniqs)
  let dun := VSet.ofVars (Ctx.entryUnique params selfBorrows (zipAnd selfUniqs selfDuns))
  let dead := VSet.toSortedVars (VSet.diff owned lb)
  let owned' := VSet.inter owned lb
  sinkResets (actionPrefix (decs dead)
    (placeFbipDeep ctors known borrows uniqs duns jUniqs jDuns .leaf owned' .leaf pbrw
      (VSet.inter uniq owned') (VSet.inter dun owned') [] 0 ab).1)

/-! ### Immediate-aware borrow inference for deep uniqueness (`inferBorrowsDeep`) -/

mutual
private def collectImmMovedKept (imm : VSet) (st : BorrowSigs × BorrowSigs) :
    ACode → BorrowSigs × BorrowSigs
  | .bind x r k liveK =>
    let (imm', st1) := match r with
      | .call g args =>
        let st' := (args.zipIdx).foldl (fun acc (a, idx) =>
          match a with
          | .var v =>
            if imm.contains v then acc
            else if liveK.contains v then (acc.1, (setMoved acc.2 g idx).1)
            else ((setMoved acc.1 g idx).1, acc.2)
          | _ => acc) st
        (imm, st')
      | .prim (.arr op) _ =>
        let imm1 := match (arrSig op).result with | .imm => Src.NatSet.insert imm x | _ => imm
        (imm1, st)
      | .prim op args =>
        (Src.NatSet.insert (addPrimImm (primImmArgs op args.length) args imm) x, st)
      | .arg (.var y) =>
        (if imm.contains y then Src.NatSet.insert imm x else imm, st)
      | .arg _ => (Src.NatSet.insert imm x, st)
      | .ctor c _ =>
        (if c.arity == 0 then Src.NatSet.insert imm x else imm, st)
      | .proj y _ _ =>
        (if imm.contains y then Src.NatSet.insert imm x else imm, st)
    collectImmMovedKept imm' st1 k
  | .jp _ _ _ body k _ _ _ =>
    let st1 := collectImmMovedKept imm st body
    collectImmMovedKept imm st1 k
  | .case _ alts d =>
    let st1 := collectImmMovedKeptAlts imm st alts
    collectImmMovedKeptOpt imm st1 d
  | .jmp .. | .ret .. | .tcall .. | .trap => st

private def collectImmMovedKeptAlts (imm : VSet) (st : BorrowSigs × BorrowSigs) :
    List AAlt → BorrowSigs × BorrowSigs
  | [] => st
  | .mk _ ab _ :: rest =>
    collectImmMovedKeptAlts imm (collectImmMovedKept imm st ab) rest

private def collectImmMovedKeptOpt (imm : VSet) (st : BorrowSigs × BorrowSigs) :
    Option (ACode × VSet) → BorrowSigs × BorrowSigs
  | none => st
  | some (ad, _) => collectImmMovedKept imm st ad
end

/-- Immediate-aware borrow inference for `liveMapDeep`: avoids pinning scalar/immediate arguments
as `@borrowed` when the callee consumes them in constructors/tail-calls (preventing spurious `inc`s
that would invalidate deep uniqueness across recursive data structures), while strictly honouring
every written `@borrowed` and `@unique` contract. -/
def inferBorrowsDeep (F : Fir.Program) : BorrowSigs :=
  let expSet := VSet.ofVars F.exports
  let initFlag : BorrowSigs := (List.range F.size).foldl (fun m f =>
    match F.fun? f with
    | none => m
    | some fd => m.insert f (List.replicate fd.params.length false)) .leaf
  let (dm, dk) := (List.range F.size).foldl (fun st f =>
    match F.fun? f with
    | none => st
    | some fd => collectImmMovedKept .leaf st (annotate .leaf fd.body).1) (initFlag, initFlag)
  let (moved', kept') := propTailMovedLoop F 16 dm dk
  let moved : BorrowSigs := (List.range F.size).foldl (fun m f =>
    match F.fun? f with
    | none => m
    | some fd =>
      if expSet.contains f then m.insert f (List.replicate fd.params.length true)
      else
        let fm := moved'.getD f []
        let fk := kept'.getD f []
        let res := (List.range fd.params.length).map fun i =>
          let c := fd.contracts.getD i .many
          if c.isBorrowed then false
          else fm.getD i false || !fk.getD i false
        m.insert f res) .leaf
  let init : BorrowSigs := (List.range F.size).foldl (fun m f =>
    match F.fun? f with
    | none => m
    | some fd =>
      let isExp := expSet.contains f
      let bs := (List.range fd.params.length).map fun i =>
        let c := fd.contracts.getD i .many
        !isExp && !(c.isUnique && !c.isBorrowed)
      m.insert f bs) .leaf
  borrowFixLoop F true moved true false 64 init

/-- Full deep-uniqueness ownership producer (O2): liveness + immediate-aware contract-honouring
`@borrowed` + interprocedural/join-point deep uniqueness `dun ⊆ uniq` + static-unique
`reset`/`reuse`. -/
def liveMapDeep (F : Fir.Program) :
    Src.NatMap Code × BorrowSigs × UniqSigs × DunSigs × Src.NatMap JUniq × Src.NatMap JDun :=
  let borrows := inferBorrowsDeep F
  let annotatedPairs : Src.NatMap (ACode × VSet) := F.funs.map fun fd => annotate .leaf fd.body
  let (uniqs, duns, jUniqsMap, jDunsMap) := inferDeepUniqs F borrows annotatedPairs
  let bodies := mapWithKeyAux (fun f fd =>
    let (ab, lb) := (annotatedPairs.get? f).getD (annotate .leaf fd.body)
    let bs := borrows.getD f []
    let us := (uniqs.getD f ([], false)).1
    let ds := (duns.getD f ([], false)).1
    liveBodyDeep F.ctors F.known borrows uniqs duns (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)
      bs us ds (fd.params.map (·.1)) ab lb) 0 1 F.funs
  (bodies, borrows, uniqs, duns, jUniqsMap, jDunsMap)

end IxCC.Own.Plain.Live
