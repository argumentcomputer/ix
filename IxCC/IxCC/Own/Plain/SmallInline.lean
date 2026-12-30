import IxCC.Own.Plain.CopyGate

/-! # Certified FIR Small-Helper & Single-Use Inliner (`IxCC.Own.Plain.SmallInline`)

General, total, non-recursive `Fir.Program → Fir.Program` inliner in `Own.Plain.FirOpt`
(CompCert `Inliningproof` decoupling: untrusted `buildInlineEnv` oracle + parametric one-round
shift-offset splicer `inlineRoundWith`, run for 2 bottom-up rounds). Proved sound in
`IxCC.Own.Plain.Proof.SmallInline`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.SmallInline

open IxCC.Fir

def maxSmallSize : Nat := 80
def maxSingleUseSize : Nat := 200
def maxSelfRecSize : Nat := 140
def maxCallerSize : Nat := 1200
def maxTinySize : Nat := 6
def minProgGrowth : Nat := 4096

def allDistinct : List Var → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

/-! ## Strict variable and join-ID upper bounds -/

def varBoundArg : Arg → Nat | .var x => x + 1 | _ => 0
def varBoundArgs : List Arg → Nat | [] => 0 | a :: r => max (varBoundArg a) (varBoundArgs r)
def varBoundRhs : Rhs → Nat
  | .arg a => varBoundArg a | .proj x _ _ => x + 1 | .ctor _ as | .call _ as | .prim _ as => varBoundArgs as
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

/-! ## Untrusted call-graph oracle -/

def isStraightLine : Code → Bool
  | .bind _ _ k => isStraightLine k
  | .ret _ | .tcall .. => true
  | _ => false

mutual
def hasRecJp : Code → Bool
  | .bind _ _ k => hasRecJp k
  | .jp _ _ rec b k => rec || hasRecJp b || hasRecJp k
  | .case _ alts d => hasRecJpAlts alts || hasRecJpOpt d
  | .jmp .. | .ret _ | .tcall .. | .trap => false
def hasRecJpAlts : List Alt → Bool | [] => false | .mk _ b :: r => hasRecJp b || hasRecJpAlts r
def hasRecJpOpt : Option Code → Bool | none => false | some c => hasRecJp c
end

mutual
/-- Whether `c` allocates a closure constructor (avoids bloating closure builders with non-tail `jp`s). -/
def hasCloCtor : Code → Bool
  | .bind _ (.ctor ci _) k => (match ci.key with | .clo .. => true | _ => false) || hasCloCtor k
  | .bind _ _ k => hasCloCtor k
  | .jp _ _ _ b k => hasCloCtor b || hasCloCtor k
  | .case _ alts d => hasCloCtorAlts alts || hasCloCtorOpt d
  | .jmp .. | .ret _ | .tcall .. | .trap => false
def hasCloCtorAlts : List Alt → Bool | [] => false | .mk _ b :: r => hasCloCtor b || hasCloCtorAlts r
def hasCloCtorOpt : Option Code → Bool | none => false | some c => hasCloCtor c
end

mutual
/-- Cost metric: FIR node count plus call-argument arity (prevents merging high-arity fan wrappers). -/
def codeCost : Code → Nat
  | .bind _ (.call _ as) k => 1 + as.length + codeCost k
  | .bind _ _ k => 1 + codeCost k
  | .jp _ _ _ b k => 1 + codeCost b + codeCost k
  | .case _ alts d => 1 + altsCost alts + optCost d
  | .tcall _ as => 1 + as.length
  | .jmp .. | .ret _ | .trap => 1
def altsCost : List Alt → Nat | [] => 0 | .mk _ b :: r => codeCost b + altsCost r
def optCost : Option Code → Nat | none => 0 | some c => codeCost c
end

mutual
def collectCallsCode (self : FunId) (es : List FunId) (cnt : Src.NatMap Nat) : Code → List FunId × Src.NatMap Nat
  | .bind _ (.call g _) k =>
    let cnt' := if g == self then cnt else cnt.insert g (cnt.getD g 0 + 1)
    collectCallsCode self (g :: es) cnt' k
  | .bind _ _ k => collectCallsCode self es cnt k
  | .jp _ _ _ b k => let (es1, cnt1) := collectCallsCode self es cnt b; collectCallsCode self es1 cnt1 k
  | .case _ alts d => let (es1, cnt1) := collectCallsAlts self es cnt alts; collectCallsOpt self es1 cnt1 d
  | .tcall g _ =>
    let cnt' := if g == self then cnt else cnt.insert g (cnt.getD g 0 + 1)
    (g :: es, cnt')
  | .jmp .. | .ret _ | .trap => (es, cnt)
def collectCallsAlts (self : FunId) (es : List FunId) (cnt : Src.NatMap Nat) : List Alt → List FunId × Src.NatMap Nat
  | [] => (es, cnt)
  | .mk _ b :: r => let (es1, cnt1) := collectCallsCode self es cnt b; collectCallsAlts self es1 cnt1 r
def collectCallsOpt (self : FunId) (es : List FunId) (cnt : Src.NatMap Nat) : Option Code → List FunId × Src.NatMap Nat
  | none => (es, cnt)
  | some c => collectCallsCode self es cnt c
end

def buildCallGraph (P : Program) :
    Src.NatMap (List FunId) × Src.NatMap (List FunId) × Src.NatMap Nat × Nat :=
  P.funList.foldl (fun (edges, rev, cnt, total) (f, fd) =>
    let (es, cnt') := collectCallsCode f [] cnt fd.body
    let (uniqEs, _) := es.foldl (fun (acc, (seen : Src.NatSet)) g =>
      if seen.contains g then (acc, seen) else (g :: acc, seen.insert g)) ([], (.leaf : Src.NatSet))
    let rev' := uniqEs.foldl (fun (m : Src.NatMap (List FunId)) g => m.insert g (f :: m.getD g [])) rev
    (edges.insert f uniqEs, rev', cnt', total + uniqEs.length)) (.leaf, .leaf, .leaf, 0)

/-- Kosaraju pass 1: iterative DFS finish order (`true` = finish marker, `false` = enter). -/
def dfsOrder (edges : Src.NatMap (List FunId)) :
    Nat → Src.NatSet → List (Bool × FunId) → List FunId → Src.NatSet × List FunId
  | 0, vis, _, ord => (vis, ord)
  | _, vis, [], ord => (vis, ord)
  | fuel + 1, vis, (true, u) :: rest, ord =>
    dfsOrder edges fuel vis rest (u :: ord)
  | fuel + 1, vis, (false, u) :: rest, ord =>
    if vis.contains u then dfsOrder edges fuel vis rest ord
    else
      let next := (edges.getD u []).foldl (fun acc v => (false, v) :: acc) ((true, u) :: rest)
      dfsOrder edges fuel (vis.insert u) next ord

/-- Kosaraju pass 2: collect one strongly connected component on the transposed call graph. -/
def collectComp (revEdges : Src.NatMap (List FunId)) :
    Nat → Src.NatSet → List FunId → List FunId → Src.NatSet × List FunId
  | 0, vis, _, comp => (vis, comp)
  | _, vis, [], comp => (vis, comp)
  | fuel + 1, vis, u :: rest, comp =>
    if vis.contains u then collectComp revEdges fuel vis rest comp
    else
      let next := (revEdges.getD u []).foldl (fun acc v => v :: acc) rest
      collectComp revEdges fuel (vis.insert u) next (u :: comp)

mutual
/-- Whether every call to `g` inside `c` is a tail call `.tcall g bs` of arity `nParams`
(no non-tail self `.call g`). -/
def isSelfTailOnly (g : FunId) (nParams : Nat) : Code → Bool
  | .bind _ (.call h _) k => (h != g) && isSelfTailOnly g nParams k
  | .bind _ _ k => isSelfTailOnly g nParams k
  | .jp _ _ _ b k => isSelfTailOnly g nParams b && isSelfTailOnly g nParams k
  | .case _ alts d => isSelfTailOnlyAlts g nParams alts && isSelfTailOnlyOpt g nParams d
  | .tcall h as => (h != g) || as.length == nParams
  | .jmp .. | .ret _ | .trap => true
def isSelfTailOnlyAlts (g : FunId) (nParams : Nat) : List Alt → Bool
  | [] => true
  | .mk _ b :: r => isSelfTailOnly g nParams b && isSelfTailOnlyAlts g nParams r
def isSelfTailOnlyOpt (g : FunId) (nParams : Nat) : Option Code → Bool
  | none => true
  | some c => isSelfTailOnly g nParams c
end

mutual
def hasSelfTcall (g : FunId) : Code → Bool
  | .bind _ _ k => hasSelfTcall g k
  | .jp _ _ _ b k => hasSelfTcall g b || hasSelfTcall g k
  | .case _ alts d => hasSelfTcallAlts g alts || hasSelfTcallOpt g d
  | .tcall h _ => h == g
  | .jmp .. | .ret _ | .trap => false
def hasSelfTcallAlts (g : FunId) : List Alt → Bool
  | [] => false
  | .mk _ b :: r => hasSelfTcall g b || hasSelfTcallAlts g r
def hasSelfTcallOpt (g : FunId) : Option Code → Bool
  | none => false
  | some c => hasSelfTcall g c
end

mutual
def hasRet : Code → Bool
  | .bind _ _ k => hasRet k
  | .jp _ _ _ b k => hasRet b || hasRet k
  | .case _ alts d => hasRetAlts alts || hasRetOpt d
  | .ret _ => true
  | .tcall .. | .jmp .. | .trap => false
def hasRetAlts : List Alt → Bool
  | [] => false
  | .mk _ b :: r => hasRet b || hasRetAlts r
def hasRetOpt : Option Code → Bool
  | none => false
  | some c => hasRet c
end

def eraseAllSet (s : Src.NatSet) : List Var → Src.NatSet
  | [] => s
  | x :: xs => eraseAllSet (s.erase x) xs

mutual
/-- Untrusted heuristic: whether every `.ret` in `c` returns a locally constructed
small non-`Nat`, non-array constructor (`1 ≤ arity ≤ 4`). -/
def returnsLocalCtor (known : Lam.Known) (cenv : Src.NatSet) : Code → Bool
  | .bind x (.ctor ci _) k =>
    let ok := ci.arity ≥ 1 && ci.arity ≤ 16 && ci.key != .arr &&
      known.natZero != some ci.key && known.natSucc != some ci.key
    returnsLocalCtor known (if ok then cenv.insert x else cenv.erase x) k
  | .bind x _ k => returnsLocalCtor known (cenv.erase x) k
  | .jp _ ps _ b k =>
    returnsLocalCtor known (eraseAllSet cenv ps) b && returnsLocalCtor known cenv k
  | .case _ alts d => returnsLocalCtorAlts known cenv alts && returnsLocalCtorOpt known cenv d
  | .ret (.var x) => cenv.contains x
  | .ret _ => false
  | .tcall .. | .jmp .. | .trap => true
def returnsLocalCtorAlts (known : Lam.Known) (cenv : Src.NatSet) : List Alt → Bool
  | [] => true
  | .mk _ b :: r => returnsLocalCtor known cenv b && returnsLocalCtorAlts known cenv r
def returnsLocalCtorOpt (known : Lam.Known) (cenv : Src.NatSet) : Option Code → Bool
  | none => true
  | some c => returnsLocalCtor known cenv c
end

/-- Single linear-time SCC pass identifying all cyclic functions and singleton self-recursive functions. -/
def cyclicAndSelfFuns (funIds : List FunId) (edges revEdges : Src.NatMap (List FunId))
    (totalEdges : Nat) : Src.NatSet × Src.NatSet :=
  let fuel1 := 2 * (funIds.length + totalEdges) + 1
  let (_, ord) := dfsOrder edges fuel1 .leaf (funIds.map (false, ·)) []
  let fuel2 := funIds.length + totalEdges + 1
  let res := ord.foldl (fun ((vis : Src.NatSet), (cyc : Src.NatSet), (selfOnly : Src.NatSet)) u =>
    if vis.contains u then (vis, cyc, selfOnly)
    else
      let (vis', comp) := collectComp revEdges fuel2 vis [u] []
      let (cyc', selfOnly') := match comp with
        | [] => (cyc, selfOnly)
        | [x] => if (edges.getD x []).contains x then (cyc.insert x, selfOnly.insert x) else (cyc, selfOnly)
        | _ => (comp.foldl (fun (s : Src.NatSet) x => s.insert x) cyc, selfOnly)
      (vis', cyc', selfOnly')) ((.leaf : Src.NatSet), (.leaf : Src.NatSet), (.leaf : Src.NatSet))
  (res.2.1, res.2.2)

structure InlineCallee where
  fd : Fun
  vars : Nat
  joins : Nat
  straight : Bool
  cost : Nat
  selfRec : Bool := false
  /-- Callers this callee may not be inlined into (`CopyGate.denied`). -/
  deny : Src.NatSet := .leaf

abbrev InlineEnv := Src.NatMap InlineCallee

/-- Whether `fd` carries a written `@borrowed` or `@unique` parameter/result contract;
such helpers are kept out of FIR small-inlining so their contracts remain intact for
verifier enforcement (`Own.Plain.writtenHonouredE` and `DefAsserts.checkPreAnfAsserts`). -/
def hasWrittenContract (fd : Fun) : Bool :=
  fd.result.isUnique || fd.contracts.any (fun c => c.isBorrowed || c.isUnique)

mutual
/-- Whether `c` contains no `.call` or `.tcall` (a pure leaf helper). -/
def isLeafCode : Code → Bool
  | .bind _ (.call _ _) _ => false
  | .bind _ _ k => isLeafCode k
  | .jp _ _ _ b k => isLeafCode b && isLeafCode k
  | .case _ alts d => isLeafAlts alts && isLeafOpt d
  | .tcall _ _ => false
  | .jmp .. | .ret _ | .trap => true
def isLeafAlts : List Alt → Bool | [] => true | .mk _ b :: r => isLeafCode b && isLeafAlts r
def isLeafOpt : Option Code → Bool | none => true | some c => isLeafCode c
end

def buildInlineEnvWith (A : CopyGate.Gate) (P : Program) (cyclic selfOnly : Src.NatSet)
    (counts : Src.NatMap Nat) : InlineEnv :=
  let exportsSet := Src.NatSet.ofList P.exports
  P.funList.foldl (fun env (g, fd) =>
    if allDistinct (fd.params.map (·.1)) && !hasRecJp fd.body && !hasWrittenContract fd then
      let c := codeCost fd.body
      if !cyclic.contains g then
        let straight := isStraightLine fd.body
        let smallOk := (straight && c ≤ maxSmallSize) || c ≤ 32
        let singleOk := counts.getD g 0 == 1 && !exportsSet.contains g && c ≤ maxSingleUseSize
        let leafOk := counts.getD g 0 ≤ 2 && !exportsSet.contains g && c ≤ 280 && isLeafCode fd.body
        if (smallOk || singleOk || leafOk) && (straight || !hasCloCtor fd.body) then
          env.insert g ⟨fd, varBoundFun fd, joinBoundCode fd.body, straight, c, false,
            CopyGate.denied A P fd.key⟩
        else env
      else if selfOnly.contains g && !exportsSet.contains g && !hasCloCtor fd.body &&
          isSelfTailOnly g fd.params.length fd.body && hasSelfTcall g fd.body && hasRet fd.body &&
          returnsLocalCtor P.known .leaf fd.body && c ≤ maxSelfRecSize && counts.getD g 0 ≤ 2 then
        env.insert g ⟨fd, varBoundFun fd, joinBoundCode fd.body, false, c, true,
          CopyGate.denied A P fd.key⟩
      else env
    else env) .leaf

def buildInlineEnv (A : CopyGate.Gate) (P : Program) : InlineEnv :=
  let (edges, revEdges, counts, totalEdges) := buildCallGraph P
  let (cyclic, selfOnly) := cyclicAndSelfFuns (P.funList.map (·.1)) edges revEdges totalEdges
  buildInlineEnvWith A P cyclic selfOnly counts

/-! ## Shift-offset renaming and continuation splicing -/

def shiftArg (vOff : Nat) : Arg → Arg | .var x => .var (vOff + x) | a => a
def shiftArgs (vOff : Nat) : List Arg → List Arg | [] => [] | a :: r => shiftArg vOff a :: shiftArgs vOff r
def shiftRhs (vOff : Nat) : Rhs → Rhs
  | .arg a => .arg (shiftArg vOff a)
  | .ctor ci as => .ctor ci (shiftArgs vOff as)
  | .proj x ck i => .proj (vOff + x) ck i
  | .prim op as => .prim op (shiftArgs vOff as)
  | .call f as => .call f (shiftArgs vOff as)

def bindParams (vOff : Nat) : List Var → List Arg → Code → Code
  | p :: ps, a :: as, body => .bind (vOff + p) (.arg a) (bindParams vOff ps as body)
  | _, _, body => body

def spliceStraight (vOff : Nat) (x : Var) (k : Code) : Code → Code
  | .bind y r c => .bind (vOff + y) (shiftRhs vOff r) (spliceStraight vOff x k c)
  | .ret a => .bind x (.arg (shiftArg vOff a)) k
  | .tcall h bs => .bind x (.call h (shiftArgs vOff bs)) k
  | c => c

mutual
def spliceCallee (vOff jOff : Nat) (retJoin : Option (JoinId × Var)) : Code → Code
  | .bind y r c => .bind (vOff + y) (shiftRhs vOff r) (spliceCallee vOff jOff retJoin c)
  | .jp j ps rec b c =>
    .jp (jOff + j) (ps.map (vOff + ·)) rec
      (spliceCallee vOff jOff retJoin b) (spliceCallee vOff jOff retJoin c)
  | .jmp j as => .jmp (jOff + j) (shiftArgs vOff as)
  | .case y alts d =>
    .case (vOff + y) (spliceCalleeAlts vOff jOff retJoin alts) (spliceCalleeOpt vOff jOff retJoin d)
  | .ret a =>
    match retJoin with | none => .ret (shiftArg vOff a) | some (jRet, _) => .jmp jRet [shiftArg vOff a]
  | .tcall h bs =>
    match retJoin with
    | none => .tcall h (shiftArgs vOff bs)
    | some (jRet, vTmp) => .bind vTmp (.call h (shiftArgs vOff bs)) (.jmp jRet [.var vTmp])
  | .trap => .trap
def spliceCalleeAlts (vOff jOff : Nat) (retJoin : Option (JoinId × Var)) : List Alt → List Alt
  | [] => []
  | .mk ck b :: r => .mk ck (spliceCallee vOff jOff retJoin b) :: spliceCalleeAlts vOff jOff retJoin r
def spliceCalleeOpt (vOff jOff : Nat) (retJoin : Option (JoinId × Var)) : Option Code → Option Code
  | none => none
  | some c => some (spliceCallee vOff jOff retJoin c)
end

mutual
/-- Splice a self-tail-recursive callee `g` into a recursive join `jLoop`, rewriting
`.tcall g bs` into `.jmp jLoop (shiftArgs vOff bs)` and `.ret a` into `.jmp jRet [a]`. -/
def spliceSelfRec (g : FunId) (vOff jOff jLoop : Nat) (retJoin : Option (JoinId × Var)) : Code → Code
  | .bind y r c => .bind (vOff + y) (shiftRhs vOff r) (spliceSelfRec g vOff jOff jLoop retJoin c)
  | .jp j ps rec b c =>
    .jp (jOff + j) (ps.map (vOff + ·)) rec
      (spliceSelfRec g vOff jOff jLoop retJoin b) (spliceSelfRec g vOff jOff jLoop retJoin c)
  | .jmp j as => .jmp (jOff + j) (shiftArgs vOff as)
  | .case y alts d =>
    .case (vOff + y) (spliceSelfRecAlts g vOff jOff jLoop retJoin alts)
      (spliceSelfRecOpt g vOff jOff jLoop retJoin d)
  | .ret a =>
    match retJoin with | none => .ret (shiftArg vOff a) | some (jRet, _) => .jmp jRet [shiftArg vOff a]
  | .tcall h bs =>
    if h == g then .jmp jLoop (shiftArgs vOff bs)
    else
      match retJoin with
      | none => .tcall h (shiftArgs vOff bs)
      | some (jRet, vTmp) => .bind vTmp (.call h (shiftArgs vOff bs)) (.jmp jRet [.var vTmp])
  | .trap => .trap
def spliceSelfRecAlts (g : FunId) (vOff jOff jLoop : Nat) (retJoin : Option (JoinId × Var)) :
    List Alt → List Alt
  | [] => []
  | .mk ck b :: r =>
    .mk ck (spliceSelfRec g vOff jOff jLoop retJoin b) :: spliceSelfRecAlts g vOff jOff jLoop retJoin r
def spliceSelfRecOpt (g : FunId) (vOff jOff jLoop : Nat) (retJoin : Option (JoinId × Var)) :
    Option Code → Option Code
  | none => none
  | some c => some (spliceSelfRec g vOff jOff jLoop retJoin c)
end

/-! ## Parametric one-round expansion -/

structure ExpSt where
  vOff : Nat
  jOff : Nat
  callerSz : Nat
  progRem : Nat

/-- Whether a straight-line body contains only primitive, projection, copy, or nullary-constructor
bindings (no calls or allocating constructors), so inlining it replaces a call frame with a few
straight-line ops and never expands call trees. -/
def isTinyLeaf : Code → Bool
  | .bind _ (.call ..) _ => false
  | .bind _ (.ctor ci _) k => ci.arity == 0 && isTinyLeaf k
  | .bind _ _ k => isTinyLeaf k
  | .ret _ => true
  | _ => false

def pickCallee (fenv : InlineEnv) (self : FunId) (st : ExpSt) (g : FunId)
    (nArgs extra : Nat) (allowSelfRec : Bool := true) : Option (InlineCallee × Nat) :=
  match fenv.get? g with
  | none => none
  | some ic =>
    let tiny := ic.straight && !ic.selfRec && ic.cost ≤ maxTinySize && isTinyLeaf ic.fd.body
    let cost := cond tiny 0 (ic.cost + ic.fd.params.length + extra)
    if g != self && !ic.deny.contains self && nArgs == ic.fd.params.length &&
        (allowSelfRec || !ic.selfRec) &&
        (tiny || st.callerSz + cost ≤ maxCallerSize) && cost ≤ st.progRem then
      some (ic, cost)
    else none

mutual
def expandCode (fenv : InlineEnv) (self : FunId) (st : ExpSt) : Code → Code × ExpSt
  | .bind x (.call g as) k =>
    let extra := match fenv.get? g with
      | some ic => if ic.straight then 0 else if ic.selfRec then 4 else 2
      | none => 0
    match pickCallee fenv self st g as.length extra true with
    | some (ic, cost) =>
      if ic.selfRec then
        let st1 : ExpSt := ⟨st.vOff + ic.vars + 1, st.jOff + 2 + ic.joins, st.callerSz + cost, st.progRem - cost⟩
        let (k', st2) := expandCode fenv self st1 k
        let body' := spliceSelfRec g st.vOff (st.jOff + 2) (st.jOff + 1) (some (st.jOff, st.vOff + ic.vars)) ic.fd.body
        let ps' := (ic.fd.params.map (·.1)).map (st.vOff + ·)
        (.jp st.jOff [x] false k' (.jp (st.jOff + 1) ps' true body' (.jmp (st.jOff + 1) as)), st2)
      else if ic.straight then
        let st1 : ExpSt := ⟨st.vOff + ic.vars, st.jOff, st.callerSz + cost, st.progRem - cost⟩
        let (k', st2) := expandCode fenv self st1 k
        (bindParams st.vOff (ic.fd.params.map (·.1)) as (spliceStraight st.vOff x k' ic.fd.body), st2)
      else
        let st1 : ExpSt := ⟨st.vOff + ic.vars + 1, st.jOff + 1 + ic.joins, st.callerSz + cost, st.progRem - cost⟩
        let (k', st2) := expandCode fenv self st1 k
        let body' := spliceCallee st.vOff (st.jOff + 1) (some (st.jOff, st.vOff + ic.vars)) ic.fd.body
        (.jp st.jOff [x] false k' (bindParams st.vOff (ic.fd.params.map (·.1)) as body'), st2)
    | none =>
      let (k', st1) := expandCode fenv self st k
      (.bind x (.call g as) k', st1)
  | .bind x r k =>
    let (k', st1) := expandCode fenv self st k
    (.bind x r k', st1)
  | .jp j ps rec b k =>
    let (b', st1) := expandCode fenv self st b
    let (k', st2) := expandCode fenv self st1 k
    (.jp j ps rec b' k', st2)
  | .jmp j as => (.jmp j as, st)
  | .case x alts d =>
    let (alts', st1) := expandAlts fenv self st alts
    let (d', st2) := expandOpt fenv self st1 d
    (.case x alts' d', st2)
  | .ret a => (.ret a, st)
  | .tcall g as =>
    match pickCallee fenv self st g as.length 0 false with
    | some (ic, cost) =>
      let body' := spliceCallee st.vOff st.jOff none ic.fd.body
      (bindParams st.vOff (ic.fd.params.map (·.1)) as body',
        ⟨st.vOff + ic.vars, st.jOff + ic.joins, st.callerSz + cost, st.progRem - cost⟩)
    | none => (.tcall g as, st)
  | .trap => (.trap, st)

def expandAlts (fenv : InlineEnv) (self : FunId) (st : ExpSt) : List Alt → List Alt × ExpSt
  | [] => ([], st)
  | .mk ck b :: r =>
    let (b', st1) := expandCode fenv self st b
    let (r', st2) := expandAlts fenv self st1 r
    (.mk ck b' :: r', st2)

def expandOpt (fenv : InlineEnv) (self : FunId) (st : ExpSt) : Option Code → Option Code × ExpSt
  | none => (none, st)
  | some c => let (c', st1) := expandCode fenv self st c; (some c', st1)
end

def inlineFun (fenv : InlineEnv) (self : FunId) (fd : Fun) (progRem : Nat) : Fun × Nat :=
  let effBud := match fd.key with | .dispatch _ => 0 | _ => progRem
  let st0 : ExpSt := ⟨max fd.vars (varBoundFun fd), max fd.joins (joinBoundCode fd.body), codeCost fd.body, effBud⟩
  let (body', st1) := expandCode fenv self st0 fd.body
  ({ fd with body := body', vars := st1.vOff, joins := st1.jOff },
    match fd.key with | .dispatch _ => progRem | _ => st1.progRem)

def mapFunsWhere (pred : FunId → Bool) (step : FunId → Fun → Nat → Fun × Nat) :
    Nat → Nat → Nat → Src.NatMap Fun → Src.NatMap Fun × Nat
  | _, _, bud, .leaf => (.leaf, bud)
  | k, w, bud, .node v z o =>
    let (v', bud1) := match v with
      | none => (none, bud)
      | some fd =>
        if pred k then let (fd', b') := step k fd bud; (some fd', b') else (some fd, bud)
    let (z', bud2) := mapFunsWhere pred step k (2 * w) bud1 z
    let (o', bud3) := mapFunsWhere pred step (k + w) (2 * w) bud2 o
    (.node v' z' o', bud3)

/-- Prioritize recursive/loop-bearing callers (`hot`) for the program growth budget first,
then expand remaining callers with whatever budget remains. -/
def inlineRoundWith (hot : Src.NatSet) (fenv : InlineEnv) (P : Program) : Program :=
  let bud0 := max minProgGrowth (P.nodes / 2)
  let (funs1, bud1) := mapFunsWhere hot.contains (inlineFun fenv) 0 1 bud0 P.funs
  let (funs2, _) := mapFunsWhere (fun k => !hot.contains k) (inlineFun fenv) 0 1 bud1 funs1
  { P with funs := funs2 }

def inlineRound (A : CopyGate.Gate) (P : Program) : Program :=
  let funs := P.funList
  let (edges, revEdges, counts, totalEdges) := buildCallGraph P
  let (cyclic, selfOnly) := cyclicAndSelfFuns (funs.map (·.1)) edges revEdges totalEdges
  let hot := funs.foldl (fun s (f, fd) =>
    if cyclic.contains f || hasRecJp fd.body then s.insert f else s) .leaf
  inlineRoundWith hot (buildInlineEnvWith A P cyclic selfOnly counts) P

/-! ## Dead unreachable-callee stubbing (preserves dense `P.size` & `programDomain`) -/

def reachDfs (edges : Src.NatMap (List FunId)) :
    Nat → Src.NatSet → List FunId → Src.NatSet
  | 0, vis, _ => vis
  | _, vis, [] => vis
  | fuel + 1, vis, u :: rest =>
    if vis.contains u then reachDfs edges fuel vis rest
    else
      let next := (edges.getD u []).foldl (fun acc v => v :: acc) rest
      reachDfs edges fuel (vis.insert u) next

mutual
def callsIn (keep : Src.NatSet) : Code → Bool
  | .bind _ (.call g _) k => keep.contains g && callsIn keep k
  | .bind _ _ k => callsIn keep k
  | .jp _ _ _ b k => callsIn keep b && callsIn keep k
  | .case _ alts d => callsInAlts keep alts && callsInOpt keep d
  | .tcall g _ => keep.contains g
  | .jmp .. | .ret _ | .trap => true
def callsInAlts (keep : Src.NatSet) : List Alt → Bool
  | [] => true
  | .mk _ b :: r => callsIn keep b && callsInAlts keep r
def callsInOpt (keep : Src.NatSet) : Option Code → Bool
  | none => true
  | some c => callsIn keep c
end

def isClosedMap (keep : Src.NatSet) : Nat → Nat → Src.NatMap Fun → Bool
  | _, _, .leaf => true
  | k, w, .node v z o =>
    (match v with | none => true | some fd => !keep.contains k || callsIn keep fd.body) &&
    isClosedMap keep k (2 * w) z &&
    isClosedMap keep (k + w) (2 * w) o

def isClosed (P : Program) (keep : Src.NatSet) : Bool :=
  P.exports.all keep.contains && isClosedMap keep 0 1 P.funs

def stubFun (fd : Fun) : Fun := { fd with body := .trap, joins := 0 }

def pruneMap (keep : Src.NatSet) : Nat → Nat → Src.NatMap Fun → Src.NatMap Fun
  | _, _, .leaf => .leaf
  | k, w, .node v z o =>
    let v' := v.map fun fd => if keep.contains k then fd else stubFun fd
    .node v' (pruneMap keep k (2 * w) z) (pruneMap keep (k + w) (2 * w) o)

def pruneWith (keep : Src.NatSet) (P : Program) : Program :=
  if isClosed P keep then { P with funs := pruneMap keep 0 1 P.funs } else P

def pruneUnreachable (P : Program) : Program :=
  let (edges, _, _, totalEdges) := buildCallGraph P
  let fuel := P.funList.length + totalEdges + P.exports.length + 1
  pruneWith (reachDfs edges fuel .leaf P.exports) P

/-- The functions reachable from `P`'s exports through direct calls: the ones `pruneUnreachable`
keeps. -/
def reachable (P : Program) : Src.NatSet :=
  let (edges, _, _, totalEdges) := buildCallGraph P
  reachDfs edges (P.funList.length + totalEdges + P.exports.length + 1) .leaf P.exports

/-- Two inlining rounds under copy gate `A`: no callee is inlined into a caller whose
assertions do not subsume its own. -/
def run (A : CopyGate.Gate) (P : Program) : Program :=
  pruneUnreachable (inlineRound A (pruneUnreachable (inlineRound A (pruneUnreachable P))))

end IxCC.Own.Plain.SmallInline
