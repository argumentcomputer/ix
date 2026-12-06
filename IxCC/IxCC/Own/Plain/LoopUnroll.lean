import IxCC.Fir.Syntax

/-! # Certified Guard-Hoisted Constant-Bound Counted-Loop Specialization (`Fir → Fir`)

A general, total, formally proved `Fir → Fir` optimization pass (`IxCC.Own.Plain.LoopUnroll`)
that specializes small constant-bound self-tail-recursive counted loops (`2 ≤ N ≤ 16`)
whose loop index starts at `0`, increments by `1`, and accesses arrays guarded by length checks
(`i < arrSize a`, `off + i < arrSize a`, or `UInt8.toNat x < arrSize tbl`):

1. At function entry, checks `i == 0` followed by hoisted array-length guards
   (`B ≤ arrSize a`, or `B ≤ arrSize a ∧ off ≤ arrSize a - B` for variable offsets).
2. On the fast path (all guards hold), emits an unrolled straight-line `N`-step body with
   constant indices `0 .. N - 1`, folded constant additions, collapsed in-bounds checks, and
   inlined single-use non-recursive join points, ending in the loop's exit `ret`.
3. On the slow path (any guard fails), executes the exact unchanged original loop body.

Every function here is total (zero `partial`, zero `sorry`) and formally proved sound in
`IxCC.Own.Plain.Proof.LoopUnroll` with linear clock map `clockMap k = (maxUnroll + 1) * k + maxUnroll`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.LoopUnroll

open IxCC.Fir

/-- Maximum constant trip count eligible for straight-line counted-loop specialization. -/
def maxUnroll : Nat := 16

/-- Maximum FIR node count of a loop step body eligible for specialization. -/
def maxStepSize : Nat := 80

/-- Structural fuel bound for specializing one straight-line loop iteration. -/
def maxSpecFuel : Nat := 128

/-- Maximum number of hoisted array-length guards per specialized loop. -/
def maxGuards : Nat := 3

/-- Maximum FIR node count of a straight-line function eligible for constant-index guard hoisting. -/
def maxStraightSize : Nat := 1200

/-- Structural fuel bound for specializing a straight-line constant-index array function. -/
def maxStraightFuel : Nat := 1024

/-- Minimum number of constant-index bounds checks on an array parameter to trigger hoisting. -/
def minStraightChecks : Nat := 3

/-- Clock multiplier for `LoopUnroll.run`: one target call on the fast path performs at most
`maxUnroll` source loop iterations plus the final exit call. -/
def clockMap (k : Nat) : Nat := (maxUnroll + 1) * k + maxUnroll

def allDistinct : List Var → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

def findAlt (key : Key.CtorKey) : List Alt → Option Code → Option Code
  | [], d => d
  | .mk ak ab :: rest, d => if ak = key then some ab else findAlt key rest d

def varBoundArg : Arg → Nat | .var x => x + 1 | _ => 0
def varBoundArgs : List Arg → Nat | [] => 0 | a :: r => max (varBoundArg a) (varBoundArgs r)
def varBoundRhs : Rhs → Nat
  | .arg a => varBoundArg a
  | .proj x _ _ => x + 1
  | .ctor _ as | .call _ as | .prim _ as => varBoundArgs as
def varBoundList : List Var → Nat | [] => 0 | x :: xs => max (x + 1) (varBoundList xs)

mutual
def varBoundCode : Code → Nat
  | .bind x r k => max (x + 1) (max (varBoundRhs r) (varBoundCode k))
  | .jp _ ps _ b k => max (varBoundList ps) (max (varBoundCode b) (varBoundCode k))
  | .jmp _ as | .tcall _ as => varBoundArgs as
  | .case x alts d => max (x + 1) (max (varBoundAlts alts) (varBoundOpt d))
  | .ret a => varBoundArg a
  | .trap => 0
def varBoundAlts : List Alt → Nat | [] => 0 | .mk _ b :: r => max (varBoundCode b) (varBoundAlts r)
def varBoundOpt : Option Code → Nat | none => 0 | some c => varBoundCode c
end

def varBoundFun (fd : Fun) : Nat :=
  max (varBoundList (fd.params.map (·.1))) (varBoundCode fd.body)

mutual
def joinBoundCode : Code → Nat
  | .bind _ _ k => joinBoundCode k
  | .jp j _ _ b k => max (j + 1) (max (joinBoundCode b) (joinBoundCode k))
  | .jmp j _ => j + 1
  | .case _ alts d => max (joinBoundAlts alts) (joinBoundOpt d)
  | .ret _ | .tcall .. | .trap => 0
def joinBoundAlts : List Alt → Nat | [] => 0 | .mk _ b :: r => max (joinBoundCode b) (joinBoundAlts r)
def joinBoundOpt : Option Code → Nat | none => 0 | some c => joinBoundCode c
end

mutual
def codeSize : Code → Nat
  | .bind _ _ k => 1 + codeSize k
  | .jp _ _ _ b k => 1 + codeSize b + codeSize k
  | .case _ alts d => 1 + altsSize alts + optSize d
  | .jmp .. | .ret _ | .tcall .. | .trap => 1
def altsSize : List Alt → Nat | [] => 0 | .mk _ b :: r => codeSize b + altsSize r
def optSize : Option Code → Nat | none => 0 | some c => codeSize c
end

/-- Hoisted array-length guard checked once at function entry (when loop index `== 0`). -/
inductive ArrGuard where
  | constBound (arrPIdx : Nat) (bound : Nat)
  | offBound (arrPIdx : Nat) (offPIdx : Nat) (bound : Nat)
deriving BEq, DecidableEq

/-- Symbolic fact tracked for source variables during one straight-line iteration. -/
inductive Fact where
  | litNat (n : Nat)
  | addOff (offPIdx : Nat) (n : Nat)
  | ltBound (bound : Nat)
  | arrWith (gIdx : Nat)
  | arrLen (gIdx : Nat)
  | boolTrue
  | ofParam (pIdx : Nat)
deriving DecidableEq

def boolKeys? (P : Program) : Option (Key.CtorKey × Key.CtorKey) :=
  match P.known.boolTrue, P.known.boolFalse with
  | some kT, some kF =>
    if kT != kF then
      match P.ctorInfo? kT, P.ctorInfo? kF with
      | some ciT, some ciF =>
        if ciT.arity == 0 && ciF.arity == 0 &&
            P.known.natZero != some kT && P.known.natSucc != some kT &&
            P.known.natZero != some kF && P.known.natSucc != some kF then
          some (kT, kF)
        else none
      | _, _ => none
    else none
  | _, _ => none

def indexOfVar (x : Var) : List Var → Nat → Option Nat
  | [], _ => none
  | y :: ys, i => if y == x then some i else indexOfVar x ys (i + 1)

/-! ## Untrusted guard-proposal oracle -/

private inductive ScanFact where
  | param (pIdx : Nat)
  | loopIdx
  | litNat (n : Nat)
  | addConst (c : Nat)
  | addParam (offPIdx : Nat)
  | u8Nat
  | arrSizeOf (arrPIdx : Nat)
deriving BEq

private def scanArgFact (env : Src.NatMap ScanFact) : Arg → Option ScanFact
  | .var x => env.get? x
  | .lit (.nat n) => some (.litNat n)
  | _ => none

private def pushUniqueGuard (g : ArrGuard) (gs : List ArrGuard) : List ArrGuard :=
  if gs.any (· == g) || gs.length ≥ maxGuards then gs else gs ++ [g]

private def scanAddGuard (N : Nat) (idxF lenF : Option ScanFact) (gs : List ArrGuard) : List ArrGuard :=
  match lenF, idxF with
  | some (.arrSizeOf aIdx), some .loopIdx => pushUniqueGuard (.constBound aIdx N) gs
  | some (.arrSizeOf aIdx), some (.addConst c) => pushUniqueGuard (.constBound aIdx (c + N)) gs
  | some (.arrSizeOf aIdx), some (.addParam oIdx) => pushUniqueGuard (.offBound aIdx oIdx N) gs
  | some (.arrSizeOf aIdx), some .u8Nat => pushUniqueGuard (.constBound aIdx 256) gs
  | _, _ => gs

mutual
private def collectGuards (N : Nat) (env : Src.NatMap ScanFact) (gs : List ArrGuard) :
    Code → List ArrGuard
  | .bind x r k =>
    let (f?, gs') :=
      match r with
      | .arg a => (scanArgFact env a, gs)
      | .prim (.arr .size) [a] =>
        match scanArgFact env a with
        | some (.param aIdx) => (some (.arrSizeOf aIdx), gs)
        | _ => (none, gs)
      | .prim .natAdd [a1, a2] =>
        match scanArgFact env a1, scanArgFact env a2 with
        | some (.litNat c), some .loopIdx | some .loopIdx, some (.litNat c) => (some (.addConst c), gs)
        | some (.param oIdx), some .loopIdx | some .loopIdx, some (.param oIdx) => (some (.addParam oIdx), gs)
        | _, _ => (none, gs)
      | .prim (.word .w8 .toNat) [_] => (some .u8Nat, gs)
      | .prim .natBlt [a1, a2] => (none, scanAddGuard N (scanArgFact env a1) (scanArgFact env a2) gs)
      | .prim (.arr .set) [a, _, _] | .prim (.arr .push) [a, _] =>
        match scanArgFact env a with
        | some (.param aIdx) => (some (.param aIdx), gs)
        | _ => (none, gs)
      | _ => (none, gs)
    let env' := match f? with | some f => env.insert x f | none => env.erase x
    collectGuards N env' gs' k
  | .jp _ ps rec b k =>
    let envB := ps.foldl (fun m p => m.erase p) env
    let gs1 := if rec then gs else collectGuards N envB gs b
    collectGuards N env gs1 k
  | .case _ alts d =>
    let gs1 := collectGuardsAlts N env gs alts
    collectGuardsOpt N env gs1 d
  | .jmp .. | .ret _ | .tcall .. | .trap => gs

private def collectGuardsAlts (N : Nat) (env : Src.NatMap ScanFact) (gs : List ArrGuard) :
    List Alt → List ArrGuard
  | [] => gs
  | .mk _ b :: r => collectGuardsAlts N env (collectGuards N env gs b) r

private def collectGuardsOpt (N : Nat) (env : Src.NatMap ScanFact) (gs : List ArrGuard) :
    Option Code → List ArrGuard
  | none => gs
  | some c => collectGuards N env gs c
end

def proposeGuards (pVars : List Var) (iIdx N : Nat) (stepBody : Code) : List ArrGuard :=
  let initEnv := (pVars.zipIdx).foldl (fun (m : Src.NatMap ScanFact) (v, idx) =>
    if idx == iIdx then m.insert v .loopIdx else m.insert v (.param idx)) .leaf
  let raw := collectGuards N initEnv [] stepBody
  -- Keep at most one guard per array parameter, and reject self-alias between arrPIdx and offPIdx/iIdx.
  raw.foldl (fun acc g =>
    match g with
    | .constBound aIdx b =>
      if aIdx == iIdx || b == 0 || acc.any (fun
          | .constBound a' _ => a' == aIdx
          | .offBound a' _ _ => a' == aIdx) then acc
      else acc ++ [g]
    | .offBound aIdx oIdx b =>
      if aIdx == iIdx || oIdx == iIdx || aIdx == oIdx || b == 0 || acc.any (fun
          | .constBound a' _ => a' == aIdx
          | .offBound a' _ _ => a' == aIdx) then acc
      else acc ++ [g]) []

/-- Executable structural check on proposed guards (makes `proposeGuards` completely untrusted). -/
def guardArrIdx : ArrGuard → Nat
  | .constBound a _ => a
  | .offBound a _ _ => a

def guardsOkAux (nParams iIdx : Nat) : List ArrGuard → List Nat → Bool
  | [], _ => true
  | g :: rest, seenA =>
    let okG := match g with
      | .constBound a B => a < nParams && a != iIdx && B ≥ 1 && !seenA.contains a
      | .offBound a o B => a < nParams && o < nParams && a != iIdx && o != iIdx && a != o && B ≥ 1 && !seenA.contains a
    okG && guardsOkAux nParams iIdx rest (guardArrIdx g :: seenA)

def guardsOk (nParams iIdx : Nat) (guards : List ArrGuard) : Bool :=
  guardsOkAux nParams iIdx guards []

def isOffParam (guards : List ArrGuard) (idx : Nat) : Bool :=
  guards.any fun
    | .offBound _ o _ => o == idx
    | .constBound _ _ => false

/-! ## Straight-line single-iteration specializer -/

def factOfArg (fenv : Src.NatMap Fact) : Arg → Option Fact
  | .var x => fenv.get? x
  | .lit (.nat n) => some (.litNat n)
  | _ => none

def substArg? (vmap : Src.NatMap Arg) : Arg → Option Arg
  | .var x => vmap.get? x
  | .lit l => some (.lit l)
  | .erased => some .erased

def substArgs? (vmap : Src.NatMap Arg) : List Arg → Option (List Arg)
  | [] => some []
  | a :: rest =>
    match substArg? vmap a, substArgs? vmap rest with
    | some a', some rest' => some (a' :: rest')
    | _, _ => none

def substRhs? (vmap : Src.NatMap Arg) : Rhs → Option Rhs
  | .arg a => (substArg? vmap a).map .arg
  | .ctor ci as => (substArgs? vmap as).map (.ctor ci)
  | .proj y ck i =>
    match vmap.get? y with
    | some (.var y') => some (.proj y' ck i)
    | _ => none
  | .prim op as => (substArgs? vmap as).map (.prim op)
  | .call .. => none

/-- Check whether symbolic index fact `idxF` is statically strictly below the bound guaranteed
by guard `guards[gIdx]?`. -/
def idxLtGuard (guards : List ArrGuard) (gIdx : Nat) (idxF : Option Fact) : Bool :=
  match guards[gIdx]?, idxF with
  | some (.constBound _ B), some (.litNat n) => n < B
  | some (.constBound _ B), some (.ltBound M) => M ≤ B
  | some (.offBound _ oIdx B), some (.addOff oIdx' n) => oIdx == oIdx' && n < B
  | _, _ => false

/-- Check whether `rhs` is safe to execute before guard `seen` has been demanded on iteration 0
(cannot trap or diverge; any `arrGet`/`arrSet` must be provably in-bounds on a guard `< seen`). -/
def rhsSafeBeforeGuard (guards : List ArrGuard) (fenv : Src.NatMap Fact) (seen : Nat) : Rhs → Bool
  | .arg _ | .ctor _ _ | .proj _ _ _ => true
  | .call _ _ => false
  | .prim op as =>
    match op with
    | .arr aop =>
      match aop with
      | .size => true
      | .get =>
        match as with
        | [aArr, aIdx] =>
          match factOfArg fenv aArr with
          | some (.arrWith gIdx) => gIdx < seen && idxLtGuard guards gIdx (factOfArg fenv aIdx)
          | _ => false
        | _ => false
      | _ => false
    | _ => true

/-- Local non-recursive join entry saved during straight-line specialization. -/
structure SpecJ where
  id : JoinId
  params : List Var
  body : Code
  vmap : Src.NatMap Arg
  fenv : Src.NatMap Fact

def lookupSpecJ (j : JoinId) : List SpecJ → Option (SpecJ × List SpecJ)
  | [] => none
  | e :: rest => if e.id == j then some (e, rest) else lookupSpecJ j rest

def bindSpecParams : List Var → List Arg → List (Option Fact) →
    Src.NatMap Arg → Src.NatMap Fact → Src.NatMap Arg × Src.NatMap Fact
  | p :: ps, a :: as, f? :: fs, vmap, fenv =>
    let vmap' := vmap.insert p a
    let fenv' := match f? with | some f => fenv.insert p f | none => fenv.erase p
    bindSpecParams ps as fs vmap' fenv'
  | _, _, _, vmap, fenv => (vmap, fenv)

/-- Whether all guards are preserved by the recursive `tcall` arguments `nextArgs`. -/
def checkNextGuards (guards : List ArrGuard) (fenv : Src.NatMap Fact) (nextArgs : List Arg) :
    Nat → Bool
  | 0 => true
  | idx + 1 =>
    let okThis :=
      match guards[idx]? with
      | some (.constBound aIdx _) =>
        match nextArgs[aIdx]? with
        | some a => factOfArg fenv a == some (.arrWith idx)
        | none => false
      | some (.offBound aIdx oIdx _) =>
        match nextArgs[aIdx]?, nextArgs[oIdx]? with
        | some a, some o =>
          factOfArg fenv a == some (.arrWith idx) && factOfArg fenv o == some (.ofParam oIdx)
        | _, _ => false
      | none => true
    okThis && checkNextGuards guards fenv nextArgs idx

/-- Result of classifying a single `.bind x r k` during straight-line specialization:
either `skip` (pure/constant/elided binding with updated `vmap'`/`fenv'`/`seen'`) or `emit`
(emitted straight-line binding `(nextV, r')` with updated `fenv'`/`offDem'`). -/
inductive StepBindRes where
  | skip (vmap' : Src.NatMap Arg) (fenv' : Src.NatMap Fact) (seen' : Nat)
  | emit (r' : Rhs) (fenv' : Src.NatMap Fact) (offDem' : Src.NatSet)

/-- Classify one `.bind x r k` step for `specStep`. -/
def classifyBind (iter : Nat) (guards : List ArrGuard) (vmap : Src.NatMap Arg)
    (fenv : Src.NatMap Fact) (seen : Nat) (offDem : Src.NatSet) (x : Var) (r : Rhs) :
    Option StepBindRes :=
  let emitWith (fenv' : Src.NatMap Fact) (od' : Src.NatSet) : Option StepBindRes :=
    (substRhs? vmap r).map fun r' => .emit r' fenv' od'
  let emitPlain : Option StepBindRes := emitWith (fenv.erase x) offDem
  match r with
  | .arg a =>
    match substArg? vmap a with
    | none => none
    | some a' =>
      let fenv' := match factOfArg fenv a with
        | some fa => fenv.insert x fa
        | none => fenv.erase x
      some (.skip (vmap.insert x a') fenv' seen)
  | .prim op as =>
    match op with
    | .arr aop =>
      match aop with
      | .size =>
        match as with
        | [a] =>
          match factOfArg fenv a with
          | some (.arrWith gIdx) =>
            if iter == 0 && gIdx > seen then none
            else
              let seen' :=
                if seen == gIdx then
                  match guards[gIdx]? with
                  | some (.constBound _ _) => seen + 1
                  | some (.offBound _ oIdx _) => if offDem.contains oIdx then seen + 1 else seen
                  | none => seen
                else seen
              some (.skip (vmap.erase x) (fenv.insert x (.arrLen gIdx)) seen')
          | _ => emitPlain
        | _ => emitPlain
      | .set =>
        match as with
        | [aArr, _, _] =>
          let fenv' := match factOfArg fenv aArr with
            | some (.arrWith gIdx) => fenv.insert x (.arrWith gIdx)
            | _ => fenv.erase x
          emitWith fenv' offDem
        | _ => emitPlain
      | .push =>
        match as with
        | [aArr, _] =>
          let fenv' := match factOfArg fenv aArr with
            | some (.arrWith gIdx) => fenv.insert x (.arrWith gIdx)
            | _ => fenv.erase x
          emitWith fenv' offDem
        | _ => emitPlain
      | _ => emitPlain
    | .natBlt =>
      match as with
      | [a1, a2] =>
        match factOfArg fenv a2 with
        | some (.arrLen gIdx) =>
          if gIdx < seen && idxLtGuard guards gIdx (factOfArg fenv a1) then
            some (.skip (vmap.erase x) (fenv.insert x .boolTrue) seen)
          else emitPlain
        | _ => emitPlain
      | _ => emitPlain
    | .natAdd =>
      match as with
      | [a1, a2] =>
        match factOfArg fenv a1, factOfArg fenv a2 with
        | some (.litNat m), some (.litNat n) =>
          some (.skip (vmap.insert x (.lit (.nat (m + n)))) (fenv.insert x (.litNat (m + n))) seen)
        | some (.ofParam oIdx), some (.litNat n) | some (.litNat n), some (.ofParam oIdx) =>
          emitWith (fenv.insert x (.addOff oIdx n)) (offDem.insert oIdx)
        | _, _ => emitPlain
      | _ => emitPlain
    | .word w wop =>
      if w == .w8 && wop == .toNat && as.length == 1 then
        emitWith (fenv.insert x (.ltBound 256)) offDem
      else emitPlain
    | _ => emitPlain
  | _ => emitPlain

/-- Specialize one iteration `iter` of `stepBody` into straight-line `(Var × Rhs)` bindings
ending in `tcall f nextArgs`. Tracks `seen` (number of prefix guards proven demanded on `iter = 0`)
and `offDem` (parameter indices already demanded as `Nat` via pure `natAdd` on `iter = 0`). -/
def specStep (f : FunId) (nParams iIdx iter : Nat) (kTrue : Key.CtorKey) (guards : List ArrGuard) :
    Nat → Code → Src.NatMap Arg → Src.NatMap Fact → List SpecJ →
    Nat → Src.NatSet → Nat → List (Var × Rhs) →
    Option (List (Var × Rhs) × List Arg × Nat × Nat)
  | 0, _, _, _, _, _, _, _, _ => none
  | fuel + 1, c, vmap, fenv, jEnv, seen, offDem, nextV, acc =>
    match c with
    | .bind x r k =>
      let safeOk := iter != 0 || seen == guards.length || rhsSafeBeforeGuard guards fenv seen r
      if !safeOk then none
      else
        match classifyBind iter guards vmap fenv seen offDem x r with
        | none => none
        | some (.skip vmap' fenv' seen') =>
          specStep f nParams iIdx iter kTrue guards fuel k vmap' fenv' jEnv seen' offDem nextV acc
        | some (.emit r' fenv' offDem') =>
          specStep f nParams iIdx iter kTrue guards fuel k
            (vmap.insert x (.var nextV)) fenv' jEnv seen offDem' (nextV + 1) ((nextV, r') :: acc)
    | .jp j psJ rec b k =>
      if rec then none
      else specStep f nParams iIdx iter kTrue guards fuel k vmap fenv ({ id := j, params := psJ, body := b, vmap, fenv } :: jEnv) seen offDem nextV acc
    | .jmp j args =>
      match lookupSpecJ j jEnv with
      | none => none
      | some (e, restJ) =>
        if args.length != e.params.length then none
        else
          match substArgs? vmap args with
          | none => none
          | some args' =>
            let facts := args.map (factOfArg fenv)
            let (vmap', fenv') := bindSpecParams e.params args' facts e.vmap e.fenv
            specStep f nParams iIdx iter kTrue guards fuel e.body vmap' fenv' restJ seen offDem nextV acc
    | .case s alts d =>
      if fenv.get? s == some .boolTrue then
        match findAlt kTrue alts d with
        | none => none
        | some bTrue =>
          specStep f nParams iIdx iter kTrue guards fuel bTrue vmap fenv jEnv seen offDem nextV acc
      else none
    | .tcall g nextArgs =>
      if g == f && nextArgs.length == nParams &&
          (match nextArgs[iIdx]? with | some a => factOfArg fenv a == some (.litNat (iter + 1)) | none => false) &&
          checkNextGuards guards fenv nextArgs guards.length then
        match substArgs? vmap nextArgs with
        | none => none
        | some nextArgs' => some (acc.reverse, nextArgs', seen, nextV)
      else none
    | .ret _ | .trap => none

/-- Build initial `(vmap, fenv)` for iteration `iter` from parameter names `pVars`, current
target arguments `curArgs`, loop index parameter `iIdx`, and `guards`. -/
def initIterEnv (pVars : List Var) (curArgs : List Arg) (iIdx iter : Nat) (guards : List ArrGuard) :
    Src.NatMap Arg × Src.NatMap Fact :=
  let base := (pVars.zip curArgs).foldl (fun (vm : Src.NatMap Arg) (p, a) => vm.insert p a) .leaf
  let f0 := (pVars.zipIdx).foldl (fun (fm : Src.NatMap Fact) (p, idx) =>
    if idx == iIdx then fm.insert p (.litNat iter)
    else if isOffParam guards idx then fm.insert p (.ofParam idx)
    else fm) .leaf
  let f1 := (guards.zipIdx).foldl (fun (fm : Src.NatMap Fact) (g, gIdx) =>
    match pVars[guardArrIdx g]? with
    | some p => fm.insert p (.arrWith gIdx)
    | none => fm) f0
  (base, f1)

def wrapBinds : List (Var × Rhs) → Code → Code
  | [], tail => tail
  | (x, r) :: rest, tail => .bind x r (wrapBinds rest tail)

/-- Specialize iterations `iter .. iter + rem - 1` into straight-line bindings followed by
the exit return `retArg`. -/
def unrollIters (f : FunId) (pVars : List Var) (iIdx : Nat) (kTrue : Key.CtorKey)
    (guards : List ArrGuard) (specFuel : Nat) (stepBody : Code) (retArg : Arg) :
    Nat → Nat → List Arg → Nat → Option (Code × Nat)
  | 0, _, curArgs, nextV =>
    let (vmap, _) := initIterEnv pVars curArgs iIdx 0 guards
    match substArg? vmap retArg with
    | some a' => some (.ret a', nextV)
    | none => none
  | rem + 1, iter, curArgs, nextV =>
    let (vmap, fenv) := initIterEnv pVars curArgs iIdx iter guards
    let initSeen := if iter == 0 then 0 else guards.length
    match specStep f pVars.length iIdx iter kTrue guards specFuel stepBody vmap fenv [] initSeen .leaf nextV [] with
    | none => none
    | some (binds, nextArgs, seen, nextV1) =>
      if iter == 0 && seen != guards.length then none
      else
        match unrollIters f pVars iIdx kTrue guards specFuel stepBody retArg rem (iter + 1) nextArgs nextV1 with
        | none => none
        | some (tail, nextV2) => some (wrapBinds binds tail, nextV2)

/-- Wrap `fastCode` in entry checks for `guards`, falling back to `slowCode` on any failure. -/
def wrapGuards (pVars : List Var) (kTrue kFalse : Key.CtorKey) (slowCode : Code) :
    List ArrGuard → Code → Nat → Code × Nat
  | [], fastCode, nextV => (fastCode, nextV)
  | g :: rest, fastCode, nextV =>
    let (inner, nextV1) := wrapGuards pVars kTrue kFalse slowCode rest fastCode nextV
    match g with
    | .constBound aIdx B =>
      match pVars[aIdx]? with
      | some aVar =>
        let vS := nextV1
        let vOk := nextV1 + 1
        let code :=
          .bind vS (.prim (.arr .size) [.var aVar])
            (.bind vOk (.prim .natBle [.lit (.nat B), .var vS])
              (.case vOk [ .mk kTrue inner, .mk kFalse slowCode ] none))
        (code, nextV1 + 2)
      | none => (slowCode, nextV1)
    | .offBound aIdx oIdx B =>
      match pVars[aIdx]?, pVars[oIdx]? with
      | some aVar, some oVar =>
        let vS := nextV1
        let vOk1 := nextV1 + 1
        let vLim := nextV1 + 2
        let vOk2 := nextV1 + 3
        let code :=
          .bind vS (.prim (.arr .size) [.var aVar])
            (.bind vOk1 (.prim .natBle [.lit (.nat B), .var vS])
              (.case vOk1
                [ .mk kTrue
                    (.bind vLim (.prim .natSub [.var vS, .lit (.nat B)])
                      (.bind vOk2 (.prim .natBle [.var oVar, .var vLim])
                        (.case vOk2 [ .mk kTrue inner, .mk kFalse slowCode ] none)))
                , .mk kFalse slowCode ] none))
        (code, nextV1 + 4)
      | _, _ => (slowCode, nextV1)

/-! ## Empty-accumulator push-chain to `arrReplicate` + `arrSet` specialization -/

def argMentions (s : Src.NatSet) : Arg → Bool
  | .var x => s.contains x
  | _ => false

def argsMention (s : Src.NatSet) : List Arg → Bool
  | [] => false
  | a :: rest => argMentions s a || argsMention s rest

def rhsMentions (s : Src.NatSet) : Rhs → Bool
  | .arg a => argMentions s a
  | .ctor _ as | .prim _ as | .call _ as => argsMention s as
  | .proj x _ _ => s.contains x

def isCallRhs : Rhs → Bool
  | .call _ _ => true
  | _ => false

def argBoundIn (vars : List Var) : Arg → Bool
  | .var x => vars.contains x
  | _ => true

/-- Split a straight-line `wrapBinds binds (.ret retArg)` code into `(binds, retArg)`. -/
def splitBinds : Code → Option (List (Var × Rhs) × Arg)
  | .ret a => some ([], a)
  | .bind x r k => (splitBinds k).map fun (bs, a) => ((x, r) :: bs, a)
  | _ => none

/-- Match `.prim (.arr .push) [.var a, e]` without nested primitive case splits in proofs. -/
def matchPush? : Rhs → Option (Var × Arg)
  | .prim (.arr .push) [.var a, e] => some (a, e)
  | _ => none

/-- Split `binds` at the first `arrPush (.var accVar) e0` binding where `accVar ∈ pVars`. -/
def findFirstPush (pVars : List Var) :
    List (Var × Rhs) → Option (List (Var × Rhs) × Var × Var × Arg × List (Var × Rhs))
  | [] => none
  | (y, r) :: rest =>
    match matchPush? r with
    | some (a, e) =>
      if pVars.contains a then some ([], y, a, e, rest)
      else (findFirstPush pVars rest).map fun (pre, y0, a0, e0, tail) =>
        ((y, r) :: pre, y0, a0, e0, tail)
    | none =>
      (findFirstPush pVars rest).map fun (pre, y0, a0, e0, tail) =>
        ((y, r) :: pre, y0, a0, e0, tail)

/-- Rewrite a linear `arrPush` chain starting at `cur` (step `idx ≥ 1`) into `arrSet cur idx e`.
Every non-chain binding and pushed element must avoid reading `dead ∪ {cur}` and must not shadow
them; `retArg` is checked afterward to avoid `deadF` (allowing the final chain head `finalCur`). -/
def rewritePushTail (dead : Src.NatSet) (cur : Var) (idx : Nat) :
    List (Var × Rhs) → Option (List (Var × Rhs) × Nat × Var × Src.NatSet)
  | [] => some ([], idx, cur, dead)
  | (y, r) :: rest =>
    if dead.contains y || y == cur || isCallRhs r then none
    else
      match matchPush? r with
      | some (a, e) =>
        if a == cur then
          if argMentions (dead.insert cur) e then none
          else
            (rewritePushTail (dead.insert cur) y (idx + 1) rest).map fun (rest', tot, fin, deadF) =>
              ((y, .prim (.arr .set) [.var cur, .lit (.nat idx), e]) :: rest', tot, fin, deadF)
        else
          if rhsMentions (dead.insert cur) r then none
          else
            (rewritePushTail dead cur idx rest).map fun (rest', tot, fin, deadF) =>
              ((y, r) :: rest', tot, fin, deadF)
      | none =>
        if rhsMentions (dead.insert cur) r then none
        else
          (rewritePushTail dead cur idx rest).map fun (rest', tot, fin, deadF) =>
            ((y, r) :: rest', tot, fin, deadF)

/-- If unrolled straight-line `fastCode` builds an array by pushing `K ≥ 2` elements linearly onto
a parameter `accVar`, guard `arrSize accVar == 0` right before the first push (falling back to
`jSlow` when non-empty) and replace the `K` pushes with `arrReplicate K e0` + `K - 1` `arrSet`s. -/
def optEmptyPushCode (pVars : List Var) (kT kF : Key.CtorKey) (jSlow : JoinId)
    (fastCode : Code) (nextV : Nat) : Code × Nat :=
  if varBoundCode fastCode > nextV then (fastCode, nextV)
  else
    match splitBinds fastCode with
    | none => (fastCode, nextV)
    | some (binds, retArg) =>
      match findFirstPush pVars binds with
      | none => (fastCode, nextV)
      | some (preBinds, y0, accVar, e0, tailBinds) =>
        let dead0 : Src.NatSet := Src.NatSet.insert .leaf accVar
        if dead0.contains y0 || preBinds.any (fun b => isCallRhs b.2) ||
            !argBoundIn (pVars ++ preBinds.map Prod.fst) e0 then
          (fastCode, nextV)
        else
          match rewritePushTail dead0 y0 1 tailBinds with
          | none => (fastCode, nextV)
          | some (tailBinds', totalCount, _, deadF) =>
            if totalCount < 2 || argMentions deadF retArg then
              (fastCode, nextV)
            else
              let vSz := nextV
              let vEq := nextV + 1
              let fastTail :=
                .bind y0 (.prim (.arr .replicate) [.lit (.nat totalCount), e0])
                  (wrapBinds tailBinds' (.ret retArg))
              let guardedTail :=
                .bind vSz (.prim (.arr .size) [.var accVar])
                  (.bind vEq (.prim .natBeq [.var vSz, .lit (.nat 0)])
                    (.case vEq [.mk kT fastTail, .mk kF (.jmp jSlow [])] none))
              (wrapBinds preBinds guardedTail, nextV + 2)

/-! ## Guard-hoisted straight-line constant-index array specialization -/

private def bumpStraightStat (aIdx bound : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => [(aIdx, bound, 1)]
  | (a, b, cnt) :: rest =>
    if a == aIdx then (a, max b bound, cnt + 1) :: rest
    else (a, b, cnt) :: bumpStraightStat aIdx bound rest

private def bindStraightJpParams (env : Src.NatMap ScanFact) :
    List Var → List (Option ScanFact) → Src.NatMap ScanFact
  | p :: ps, some f :: fs => bindStraightJpParams (env.insert p f) ps fs
  | p :: ps, none :: fs => bindStraightJpParams (env.erase p) ps fs
  | p :: ps, [] => bindStraightJpParams (env.erase p) ps []
  | [], _ => env

mutual
private def collectStraightGuards (env : Src.NatMap ScanFact)
    (jpEnv : Src.NatMap (List (Option ScanFact))) (stats : List (Nat × Nat × Nat)) :
    Code → Src.NatMap (List (Option ScanFact)) × List (Nat × Nat × Nat)
  | .bind x r k =>
    let (f?, stats') :=
      match r with
      | .arg a => (scanArgFact env a, stats)
      | .prim (.arr .size) [a] =>
        match scanArgFact env a with
        | some (.param aIdx) => (some (.arrSizeOf aIdx), stats)
        | _ => (none, stats)
      | .prim (.arr .set) [a, _, _] | .prim (.arr .push) [a, _] =>
        match scanArgFact env a with
        | some (.param aIdx) => (some (.param aIdx), stats)
        | _ => (none, stats)
      | .prim (.word .w8 .toNat) [_] => (some .u8Nat, stats)
      | .prim .natAdd [a1, a2] =>
        match scanArgFact env a1, scanArgFact env a2 with
        | some (.litNat m), some (.litNat n) => (some (.litNat (m + n)), stats)
        | _, _ => (none, stats)
      | .prim .natBlt [a1, a2] =>
        match scanArgFact env a2, scanArgFact env a1 with
        | some (.arrSizeOf aIdx), some (.litNat idx) => (none, bumpStraightStat aIdx (idx + 1) stats)
        | some (.arrSizeOf aIdx), some .u8Nat => (none, bumpStraightStat aIdx 256 stats)
        | _, _ => (none, stats)
      | _ => (none, stats)
    let env' := match f? with | some f => env.insert x f | none => env.erase x
    collectStraightGuards env' jpEnv stats' k
  | .jp j ps rec b k =>
    let (jpEnv1, stats1) := collectStraightGuards env jpEnv stats k
    if rec then (jpEnv1, stats1)
    else
      let envB := bindStraightJpParams env ps (jpEnv1.getD j [])
      collectStraightGuards envB jpEnv1 stats1 b
  | .jmp j args =>
    let jpEnv' := match jpEnv.get? j with
      | some _ => jpEnv
      | none => jpEnv.insert j (args.map (scanArgFact env))
    (jpEnv', stats)
  | .case _ alts d =>
    let (jpEnv1, stats1) := collectStraightGuardsAlts env jpEnv stats alts
    collectStraightGuardsOpt env jpEnv1 stats1 d
  | .ret _ | .tcall .. | .trap => (jpEnv, stats)

private def collectStraightGuardsAlts (env : Src.NatMap ScanFact)
    (jpEnv : Src.NatMap (List (Option ScanFact))) (stats : List (Nat × Nat × Nat)) :
    List Alt → Src.NatMap (List (Option ScanFact)) × List (Nat × Nat × Nat)
  | [] => (jpEnv, stats)
  | .mk _ b :: rest =>
    let (jpEnv1, stats1) := collectStraightGuards env jpEnv stats b
    collectStraightGuardsAlts env jpEnv1 stats1 rest

private def collectStraightGuardsOpt (env : Src.NatMap ScanFact)
    (jpEnv : Src.NatMap (List (Option ScanFact))) (stats : List (Nat × Nat × Nat)) :
    Option Code → Src.NatMap (List (Option ScanFact)) × List (Nat × Nat × Nat)
  | none => (jpEnv, stats)
  | some c => collectStraightGuards env jpEnv stats c
end

/-- Untrusted oracle proposing constant-bound array guards for straight-line functions with at
least `minStraightChecks` constant-index bounds checks on an array parameter. -/
def proposeStraightGuards (pVars : List Var) (body : Code) : List ArrGuard :=
  let initEnv := (pVars.zipIdx).foldl (fun (m : Src.NatMap ScanFact) (v, idx) =>
    m.insert v (.param idx)) .leaf
  let (_, stats) := collectStraightGuards initEnv .leaf [] body
  (stats.filterMap fun (aIdx, bound, cnt) =>
    if cnt ≥ minStraightChecks && bound ≥ 1 then some (ArrGuard.constBound aIdx bound) else none
  ).take maxGuards

/-- Specialize a straight-line function body (no calls, no loops, ending in `.ret`) under
hoisted `guards`, eliding proven in-bounds `natBlt` checks and single-use non-recursive joins. -/
def specStraight (kTrue : Key.CtorKey) (guards : List ArrGuard) :
    Nat → Code → Src.NatMap Arg → Src.NatMap Fact → List SpecJ →
    Nat → Src.NatSet → Nat → List (Var × Rhs) →
    Option (List (Var × Rhs) × Arg × Nat × Nat)
  | 0, _, _, _, _, _, _, _, _ => none
  | fuel + 1, c, vmap, fenv, jEnv, seen, offDem, nextV, acc =>
    match c with
    | .bind x r k =>
      let safeOk := seen == guards.length || rhsSafeBeforeGuard guards fenv seen r
      if !safeOk then none
      else
        match classifyBind 0 guards vmap fenv seen offDem x r with
        | none => none
        | some (.skip vmap' fenv' seen') =>
          specStraight kTrue guards fuel k vmap' fenv' jEnv seen' offDem nextV acc
        | some (.emit r' fenv' offDem') =>
          specStraight kTrue guards fuel k
            (vmap.insert x (.var nextV)) fenv' jEnv seen offDem' (nextV + 1) ((nextV, r') :: acc)
    | .jp j psJ rec b k =>
      if rec then none
      else specStraight kTrue guards fuel k vmap fenv
        ({ id := j, params := psJ, body := b, vmap, fenv } :: jEnv) seen offDem nextV acc
    | .jmp j args =>
      match lookupSpecJ j jEnv with
      | none => none
      | some (e, restJ) =>
        if args.length != e.params.length then none
        else
          match substArgs? vmap args with
          | none => none
          | some args' =>
            let facts := args.map (factOfArg fenv)
            let (vmap', fenv') := bindSpecParams e.params args' facts e.vmap e.fenv
            specStraight kTrue guards fuel e.body vmap' fenv' restJ seen offDem nextV acc
    | .case s alts d =>
      if fenv.get? s == some .boolTrue then
        match findAlt kTrue alts d with
        | none => none
        | some bTrue =>
          specStraight kTrue guards fuel bTrue vmap fenv jEnv seen offDem nextV acc
      else none
    | .ret a =>
      match substArg? vmap a with
      | none => none
      | some a' => some (acc.reverse, a', seen, nextV)
    | .tcall _ _ | .trap => none

/-- Attempt to hoist constant-index array-length guards for a straight-line non-loop function,
sharing the original unchanged body via a single non-recursive slow-path join point `jSlow`. -/
def hoistStraightFun (P : Program) (fd : Fun) : Fun :=
  match boolKeys? P with
  | none => fd
  | some (kTrue, kFalse) =>
    let pVars := fd.params.map (·.1)
    if !allDistinct pVars || codeSize fd.body > maxStraightSize then fd
    else
      let guards := proposeStraightGuards pVars fd.body
      if guards.isEmpty || !guardsOk pVars.length pVars.length guards then fd
      else
        let initArgs := pVars.map Arg.var
        let (vmap0, fenv0) := initIterEnv pVars initArgs pVars.length 0 guards
        let vBase := max fd.vars (varBoundFun fd)
        match specStraight kTrue guards maxStraightFuel fd.body vmap0 fenv0 [] 0 .leaf vBase [] with
        | none => fd
        | some (binds, retArg', seen, v1) =>
          if seen != guards.length then fd
          else
            let jSlow := max fd.joins (joinBoundCode fd.body)
            let fastCode := wrapBinds binds (.ret retArg')
            let (guarded, v2) := wrapGuards pVars kTrue kFalse (.jmp jSlow []) guards fastCode v1
            let newBody := .jp jSlow [] false fd.body guarded
            { fd with body := newBody, vars := v2, joins := jSlow + 1 }

/-- Extract loop header `(vc, pi, N, alts)` from a counted-loop body
`.bind vc (.prim .natBlt [.var pi, .lit (.nat N)]) (.case vc alts none)` without nested match blowup. -/
def matchLoopHeader : Code → Option (Var × Var × Nat × List Alt)
  | .bind vc (.prim .natBlt [.var pi, .lit (.nat N)]) (.case vc' alts none) =>
    if vc == vc' then some (vc, pi, N, alts) else none
  | _ => none

/-- Attempt to specialize one function `fd` (at ID `f`) if it is a small constant-bound
counted loop (`natBlt pi N`, `2 ≤ N ≤ maxUnroll`), or a straight-line constant-index array
function (`hoistStraightFun`). -/
def unrollFun (P : Program) (f : FunId) (fd : Fun) : Fun :=
  match boolKeys? P with
  | none => fd
  | some (kTrue, kFalse) =>
    let pVars := fd.params.map (·.1)
    if !allDistinct pVars then fd
    else
      match matchLoopHeader fd.body with
      | none => hoistStraightFun P fd
      | some (vc, pi, N, alts) =>
        if pVars.contains vc || N < 2 || N > maxUnroll then fd
        else
          match indexOfVar pi pVars 0, findAlt kFalse alts none, findAlt kTrue alts none with
          | some iIdx, some (.ret retArg), some stepBody =>
            if codeSize stepBody > maxStepSize then fd
            else
              let guards := proposeGuards pVars iIdx N stepBody
              if !guardsOk pVars.length iIdx guards then fd
              else
                let initArgs := (pVars.zipIdx).map fun (v, idx) =>
                  if idx == iIdx then Arg.lit (.nat 0) else Arg.var v
                let vBase := max fd.vars (varBoundFun fd)
                match unrollIters f pVars iIdx kTrue guards maxSpecFuel stepBody retArg N 0 initArgs vBase with
                | none => fd
                | some (fastCode, v1) =>
                  let jSlow := max fd.joins (joinBoundCode fd.body)
                  let (fastCode1, v1') := optEmptyPushCode pVars kTrue kFalse jSlow fastCode v1
                  let (guarded, v2) := wrapGuards pVars kTrue kFalse (.jmp jSlow []) guards fastCode1 v1'
                  let vZ := v2
                  let newBody :=
                    .jp jSlow [] false fd.body
                      (.bind vZ (.prim .natBeq [.var pi, .lit (.nat 0)])
                        (.case vZ [ .mk kTrue guarded, .mk kFalse (.jmp jSlow []) ] none))
                  { fd with body := newBody, vars := v2 + 1, joins := jSlow + 1 }
          | _, _, _ => fd

def mapFunsIdx (f : FunId → Fun → Fun) : Nat → Nat → Src.NatMap Fun → Src.NatMap Fun
  | _, _, .leaf => .leaf
  | base, w, .node v z o =>
    .node (v.map (f base)) (mapFunsIdx f base (2 * w) z) (mapFunsIdx f (base + w) (2 * w) o)

/-- Run guard-hoisted constant-bound counted-loop specialization across all functions of `P`. -/
def run (P : Program) : Program :=
  { P with funs := mapFunsIdx (unrollFun P) 0 1 P.funs }

end IxCC.Own.Plain.LoopUnroll
