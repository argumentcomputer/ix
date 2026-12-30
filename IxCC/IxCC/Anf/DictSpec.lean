import IxCC.Anf.Pipeline
import Std.Data.HashMap
import Std.Data.HashSet

/-! # Untrusted Dictionary- & Recursor-Specializing ANF Certificate Producer

Ported from `IxCCAiur/IxCCAiur/Driver.lean` (`produceAnfDictSpec`) as a purely
untrusted certificate producer emitting standard `Anf.Pipeline.Trace` /
`Anf.Pipeline.Cert` steps verified by unmodified `Anf.Pipeline.run` and
`Recheck.run`. Zero TCB, replay, proof, or `IxCCAiur` manifest changes.

Key capabilities beyond the default ANF pipeline schedule:
1. One-level `.recStar` inlining (`produceRecStarInlineRound`): expands raw
   self-recursive recursors (`Expr.rec`, `Level.rec`, etc.) once into their
   non-`recStar` callers (`*.casesOn` / `_sparseCasesOn` wrappers) so the
   immediately following `Shrink` β-reduces every minor-premise lambda and
   eliminates unused recursive `ih` thunks, collapsing recursive-inductive
   `match`es to flat `case`s with zero closure residue.
2. Wrapper/CAF inlining (`produceWrapperAndCafInlineRound`) before general
   inlining, exposing dictionary constructors (`Monad`, `BEq`, etc.) early.
3. Dictionary & higher-order specialization (`produceDictSpecCert`): emits
   `Anf.Specialize.Cert` decisions for non-self-recursive dictionary/closure
   callees (which `Anf.Specialize.run` already checks via `fixedOk`), plus
   live-only prioritized shrinking (`produceLiveShrink`) so unreachable
   pre-specialization globals never starve live globals of `Anf.maxStepWork`.
-/

set_option autoImplicit false

namespace IxCC.Anf.DictSpec

open IxCC

private def largeNatLimit : Nat := 2 ^ 56

/-- Parallel `map` over an array via `Task.spawn` when `xs.size ≥ 4`, preserving order. -/
private def parMap {α β : Type} (xs : Array α) (f : α → β) : Array β :=
  if xs.size < 4 then xs.map f
  else
    let tasks := xs.map fun x => Task.spawn fun _ => f x
    tasks.map Task.get

private def preShrinkParams : Anf.Shrink.Params := { caseOfCase := 8, smallJoin := 2 }

private def isRawRecStarKey : Key.GKey → Bool
  | .recStar .. => true
  | _ => false

private def isRecStarKey : Key.GKey → Bool
  | .recStar .. => true
  | .spec g _ | .worker g _ | .entry g _ => isRecStarKey g
  | _ => false

private def gkeyTag (k : Key.GKey) : String :=
  toString (Anf.Defun.gkeyCode k)

private def liveGlobals (P : Anf.Program) : Src.NatMap Unit :=
  let total := P.globalList.foldl (fun n (_, gd) => n + gd.body.refs.length) 0
  Anf.Prune.reach P (P.size + total + P.roots.length + 1) P.roots .leaf

private def liveFirstOrder (P : Anf.Program) (live : Src.NatMap Unit) : Bool :=
  P.globalList.all fun (g, gd) =>
    !live.contains g || !Anf.Inline.hasFnOrApp gd.body

private def defHasClosure (defs : Src.NatMap Anf.Specialize.Def) :
    Nat → Anf.Specialize.Def → Bool
  | 0, _ => false
  | _, .glob _ => true
  | _, .fn .. => true
  | _, .pap .. => true
  | fuel + 1, .con _ fs =>
    fs.any fun o => match o with
      | .lvl l => defHasClosure defs fuel ((defs.get? l).getD .blank)
      | _ => false
  | _, _ => false

private def defHasLocalFn (defs : Src.NatMap Anf.Specialize.Def) :
    Nat → Anf.Specialize.Def → Bool
  | 0, _ => false
  | _, .fn .. => true
  | fuel + 1, .pap fl _ _ _ as =>
    defHasLocalFn defs fuel ((defs.get? fl).getD .blank) ||
    as.any fun o => match o with
      | .lvl l => defHasLocalFn defs fuel ((defs.get? l).getD .blank)
      | _ => false
  | fuel + 1, .con _ fs =>
    fs.any fun o => match o with
      | .lvl l => defHasLocalFn defs fuel ((defs.get? l).getD .blank)
      | _ => false
  | _, _ => false

private def defIsSharedOrDict (defs : Src.NatMap Anf.Specialize.Def) :
    Nat → Anf.Specialize.Def → Bool
  | 0, _ => false
  | _, .glob _ => true
  | _, .con _ _ => true
  | fuel + 1, .pap fl _ _ _ _ => defIsSharedOrDict defs fuel ((defs.get? fl).getD .blank)
  | _, _ => false

private def atomHasClosure (defs : Src.NatMap Anf.Specialize.Def) (d : Nat) : Anf.Atom → Bool
  | .var i => defHasClosure defs 12 ((defs.get? (d - 1 - i)).getD .blank)
  | _ => false

private def atomHasLocalFn (defs : Src.NatMap Anf.Specialize.Def) (d : Nat) : Anf.Atom → Bool
  | .var i => defHasLocalFn defs 12 ((defs.get? (d - 1 - i)).getD .blank)
  | _ => false

private def atomIsSharedOrDict (defs : Src.NatMap Anf.Specialize.Def) (d : Nat) : Anf.Atom → Bool
  | .var i => defIsSharedOrDict defs 12 ((defs.get? (d - 1 - i)).getD .blank)
  | _ => false

private def atomIsKnownCon (defs : Src.NatMap Anf.Specialize.Def) (d : Nat) : Anf.Atom → Bool
  | .var i => match defs.get? (d - 1 - i) with
    | some (.con _ _) => true
    | _ => false
  | _ => false

private def blankDefs (defs : Src.NatMap Anf.Specialize.Def) (base n : Nat) :
    Src.NatMap Anf.Specialize.Def :=
  (List.range n).foldl (fun m i => m.insert (base + i) .blank) defs

mutual

private def scrutExp (n d : Nat) (acc : Src.NatSet) : Anf.Exp → Src.NatSet
  | .bind _ _ e => scrutExp n (d + 1) acc e
  | .join k _ jb e => scrutExp n d (scrutExp n (d + k) acc jb) e
  | .case x alts dflt =>
    let acc1 := match x with
      | .var i =>
        let lvl := d - 1 - i
        if i < d && lvl < n then Src.NatSet.insert acc lvl else acc
      | _ => acc
    let acc2 := scrutAlts n d acc1 alts
    match dflt with
    | some e => scrutExp n d acc2 e
    | none => acc2
  | .tick e => scrutExp n d acc e
  | .jump .. | .ret _ | .trap => acc

private def scrutAlts (n d : Nat) (acc : Src.NatSet) : List Anf.Alt → Src.NatSet
  | [] => acc
  | .mk _ k b :: rest => scrutAlts n d (scrutExp n (d + k) acc b) rest

end

private def paramScrutinizedMask (gd : Anf.GDef) : List Bool :=
  let n := gd.ps.length
  let hits := scrutExp n n .leaf gd.body
  (List.range n).map hits.contains

mutual

private def collectDictSpecExp (P : Anf.Program) (caller : Anf.GlobalId)
    (defs : Src.NatMap Anf.Specialize.Def) (d : Nat) :
    Anf.Exp → List (Anf.GlobalId × List Bool × List Bool × List Bool × List Bool)
  | .bind c b body =>
    let here := collectDictSpecBind P caller defs d b
    let df := match b with
      | .glob g => if ((P.arity? g).getD 0) > 0 then Anf.Specialize.Def.glob g else .blank
      | .app f as => Anf.Specialize.appDef P (.dispatch 0) 0 d defs f as
      | _ => Anf.Specialize.defOf d defs c b 0
    here ++ collectDictSpecExp P caller (defs.insert d df) (d + 1) body
  | .join n _ jb body =>
    collectDictSpecExp P caller (blankDefs defs d n) (d + n) jb ++
    collectDictSpecExp P caller defs d body
  | .case _ alts dflt =>
    let dCalls := match dflt with
      | some e => collectDictSpecExp P caller defs d e
      | none => []
    collectDictSpecAlts P caller defs d alts ++ dCalls
  | .tick e => collectDictSpecExp P caller defs d e
  | .jump .. | .ret _ | .trap => []

private def collectDictSpecBind (P : Anf.Program) (caller : Anf.GlobalId)
    (defs : Src.NatMap Anf.Specialize.Def) (d : Nat) :
    Anf.Bind → List (Anf.GlobalId × List Bool × List Bool × List Bool × List Bool)
  | .fn ps fb => collectDictSpecExp P caller (blankDefs defs d ps.length) (d + ps.length) fb
  | .call g as =>
    if g == caller then []
    else
      let rawMask := as.map (atomHasClosure defs d)
      if rawMask.any id then
        let strictSharedMask := as.map fun a => atomHasClosure defs d a && !atomHasLocalFn defs d a
        let dictMask := as.map fun a => atomHasClosure defs d a && atomIsSharedOrDict defs d a
        let conMask := as.map (atomIsKnownCon defs d)
        [(g, rawMask, strictSharedMask, dictMask, conMask)]
      else []
  | _ => []

private def collectDictSpecAlts (P : Anf.Program) (caller : Anf.GlobalId)
    (defs : Src.NatMap Anf.Specialize.Def) (d : Nat) :
    List Anf.Alt → List (Anf.GlobalId × List Bool × List Bool × List Bool × List Bool)
  | [] => []
  | .mk _ n b :: rest =>
    collectDictSpecExp P caller (blankDefs defs d n) (d + n) b ++
    collectDictSpecAlts P caller defs d rest

end

private def binarySearchPrefix {α β : Type} (xs : List α) (tryPrefix : List α → Option β) :
    Option (List α × β) := Id.run do
  if xs.isEmpty then return none
  let mut lo := 0
  let mut hi := xs.length
  let mut best : Option (List α × β) := none
  for _ in [0:20] do
    if lo >= hi then break
    let mid := (lo + hi + 1) / 2
    let pref := xs.take mid
    match tryPrefix pref with
    | some r =>
      lo := mid
      best := some (pref, r)
    | none =>
      hi := mid - 1
  return best

private def callsRecStar (P : Anf.Program) (gd : Anf.GDef) : Bool :=
  gd.body.sites.any fun h =>
    match P.global? h with
    | some gdh => isRecStarKey gdh.key
    | none => false

private def gkeyCId? : Key.GKey → Option Src.CId
  | .const c _ | .byName c _ => some c
  | .spec g _ | .worker g _ | .entry g _ => gkeyCId? g
  | _ => none

private def expReturnsCon (cons : Src.NatSet) (d : Nat) : Anf.Exp → Bool
  | .bind _ (.con _ _) body => expReturnsCon (Src.NatSet.insert cons d) (d + 1) body
  | .bind _ (.atom (.var i)) body =>
    let cons' := if decide (i < d) && cons.contains (d - 1 - i) then Src.NatSet.insert cons d else cons
    expReturnsCon cons' (d + 1) body
  | .bind _ _ body => expReturnsCon cons (d + 1) body
  | .tick e => expReturnsCon cons d e
  | .ret (.var i) => decide (i < d) && cons.contains (d - 1 - i)
  | _ => false

private def isDictBuilder (gd : Anf.GDef) : Bool :=
  (gd.body.nodesLe 16 || (Anf.Inline.hasFnOrApp gd.body && gd.body.nodesLe 512)) &&
  expReturnsCon .leaf gd.ps.length gd.body

private def atomHasLargeNat : Anf.Atom → Bool
  | .lit (.nat n) => decide (n ≥ largeNatLimit)
  | _ => false

mutual
private def expHasLargeNat : Anf.Exp → Bool
  | .bind _ b body => bindHasLargeNat b || expHasLargeNat body
  | .join _ _ jb body => expHasLargeNat jb || expHasLargeNat body
  | .case x alts dflt =>
    atomHasLargeNat x || altsHasLargeNat alts ||
      match dflt with | some e => expHasLargeNat e | none => false
  | .jump _ as => as.any atomHasLargeNat
  | .ret x => atomHasLargeNat x
  | .tick e => expHasLargeNat e
  | .trap => false

private def bindHasLargeNat : Anf.Bind → Bool
  | .atom a => atomHasLargeNat a
  | .prim _ as | .con _ as | .call _ as => as.any atomHasLargeNat
  | .app f as => atomHasLargeNat f || as.any atomHasLargeNat
  | .fn _ body => expHasLargeNat body
  | .proj _ _ a => atomHasLargeNat a
  | .glob _ => false

private def altsHasLargeNat : List Anf.Alt → Bool
  | [] => false
  | .mk _ _ b :: rest => expHasLargeNat b || altsHasLargeNat rest
end

private structure PhaseCtx where
  live : Src.NatMap Unit
  hasAnyHO : Bool
  recs : Std.HashSet Anf.GlobalId
  paps : Src.NatMap (Src.NatMap Nat)
  counts : Src.NatMap Nat
  extCallers : Src.NatMap Nat
  calls : Array (Anf.GlobalId × List (Anf.GlobalId × List Bool × List Bool × List Bool × List Bool))
  hoMap : Src.NatMap Bool
  fnCntMap : Src.NatMap Nat
  callsRecMap : Src.NatMap Bool
  dictBuilderMap : Src.NatMap Bool
  largeNatMap : Src.NatMap Bool
  sizeMap : Src.NatMap Nat
  sitesMap : Src.NatMap (List Anf.GlobalId)

private def PhaseCtx.buildFromLive (P : Anf.Program) (live : Src.NatMap Unit) : PhaseCtx :=
  let recStarSet : Src.NatSet :=
    P.globalList.foldl (init := .leaf) fun s (g, gd) =>
      if isRecStarKey gd.key then Src.NatSet.insert s g else s
  let recs := Anf.Inline.recursive P
  let liveArr := (P.globalList.filter fun (f, _) => live.contains f).toArray
  let scanned := parMap liveArr fun (f, gd) =>
    let sites := gd.body.sites
    let hasHO := Anf.Inline.hasFnOrApp gd.body
    let fnCnt := Anf.Pipeline.countFnOnly gd.body
    let callsRec := sites.any recStarSet.contains
    let sz := gd.body.nodesUpTo 4096
    let dictB := (sz ≤ 16 || (hasHO && sz ≤ 512)) && expReturnsCon .leaf gd.ps.length gd.body
    let largeNat := expHasLargeNat gd.body
    let initDefs := blankDefs .leaf 0 gd.ps.length
    let fpaps := Anf.Inline.papSites gd
    let fcalls := collectDictSpecExp P f initDefs gd.ps.length gd.body
    let (_, uniqExt) := sites.foldl (init := ((.leaf : Src.NatSet), ([] : List Anf.GlobalId)))
      fun ((seen : Src.NatSet), acc) g =>
        if g == f || seen.contains g then (seen, acc) else (Src.NatSet.insert seen g, g :: acc)
    (f, hasHO, fnCnt, callsRec, dictB, largeNat, sz, sites, uniqExt, fpaps, fcalls)
  let init :=
    (false,
     (.leaf : Src.NatMap (Src.NatMap Nat)),
     (.leaf : Src.NatMap Nat),
     (.leaf : Src.NatMap Nat),
     (#[] : Array (Anf.GlobalId × List (Anf.GlobalId × List Bool × List Bool × List Bool × List Bool))),
     (.leaf : Src.NatMap Bool),
     (.leaf : Src.NatMap Nat),
     (.leaf : Src.NatMap Bool),
     (.leaf : Src.NatMap Bool),
     (.leaf : Src.NatMap Bool),
     (.leaf : Src.NatMap Nat),
     (.leaf : Src.NatMap (List Anf.GlobalId)))
  let (hasAnyHO, paps, counts, extCallers, calls, hoMap, fnCntMap, callsRecMap,
      dictBuilderMap, largeNatMap, sizeMap, sitesMap) :=
    scanned.foldl (init := init)
      fun (anyHO, pm, cm, em, cs, hm, fm, crm, dm, lm, szm, sm)
          (f, hasHO, fnCnt, callsRec, dictB, largeNat, sz, sites, uniqExt, fpaps, fcalls) =>
        let cm1 : Src.NatMap Nat := fpaps.toList.foldl (fun (m : Src.NatMap Nat) (g, n) => m.insert g (m.getD g 0 + n)) cm
        let cm2 : Src.NatMap Nat := sites.foldl (fun (m : Src.NatMap Nat) g => m.insert g (m.getD g 0 + 1)) cm1
        let em' : Src.NatMap Nat := uniqExt.foldl (fun (m : Src.NatMap Nat) g => m.insert g (m.getD g 0 + 1)) em
        (anyHO || hasHO,
         pm.insert f fpaps, cm2, em', cs.push (f, fcalls),
         hm.insert f hasHO, fm.insert f fnCnt, crm.insert f callsRec,
         dm.insert f dictB, lm.insert f largeNat, szm.insert f sz, sm.insert f sites)
  { live, hasAnyHO, recs, paps, counts, extCallers, calls,
    hoMap, fnCntMap, callsRecMap, dictBuilderMap, largeNatMap, sizeMap, sitesMap }

private def produceLargeLitInlineRound (B : Anf.Inline.Budgets) (P : Anf.Program) :
    Anf.Inline.Round :=
  let live := liveGlobals P
  let recs := Anf.Inline.directRecursive P
  let largeInl : Src.NatMap Bool :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) =>
      let ok :=
        !Anf.Inline.isNoInlineKey B.noInline gd.key &&
        !Anf.Walk.isDispatchKey gd.key &&
        !Anf.Inline.hasDirectWrittenContract gd &&
        !recs.contains g &&
        !callsRecStar P gd &&
        !P.roots.contains g &&
        gd.body.nodesLe 128 &&
        expHasLargeNat gd.body
      (g, ok))
  P.globalList.filterMap fun (f, gd) =>
    if !live.contains f || Anf.Walk.isDispatchKey gd.key then none
    else
      let sites : Std.HashSet Anf.GlobalId := gd.body.sites.foldl (·.insert ·) {}
      let refs := (gd.body.refs.foldl (init := (({} : Std.HashSet Anf.GlobalId), ([] : List Anf.GlobalId)))
        fun (seen, acc) g => if seen.contains g then (seen, acc) else (seen.insert g, g :: acc)).2.reverse
      let cs := refs.filter fun g =>
        g != f && largeInl.getD g false && (match P.global? g with
          | some gd' =>
            Anf.Inline.inlineAllowedFor B gd.key gd'.key &&
            (gd'.ps.isEmpty || sites.contains g)
          | none => false)
      if cs.isEmpty then none else some (f, cs.take Anf.Inline.maxCertCallees)

private def produceSafeInlineRound (B : Anf.Inline.Budgets) (P : Anf.Program) (ctx : PhaseCtx)
    (hoCap : Nat) (forceInlineCIds : Src.NatSet := .leaf) (singleUseCap : Nat := 2048)
    (smallCap : Nat := 16) (tightBW : Bool := false) :
    Anf.Inline.Round :=
  let live := ctx.live
  let recs := ctx.recs
  let counts := ctx.counts
  let isWrapKey (k : Key.GKey) : Bool :=
    match k with | .byName .. | .wrapper .. => true | _ => false
  let effSmallCap := if tightBW then 0 else min B.size smallCap
  let (hoInl, singleUseInl, smallInl) :=
    P.globalList.foldl
      (init := ((.leaf : Src.NatMap Bool), (.leaf : Src.NatMap Bool), (.leaf : Src.NatMap Bool)))
      fun (hm, sum, sm) (g, gd) =>
        if !live.contains g then (hm, sum, sm)
        else
          let baseOk :=
            !Anf.Inline.isNoInlineKey B.noInline gd.key &&
            !Anf.Inline.hasDirectWrittenContract gd &&
            !recs.contains g &&
            !ctx.callsRecMap.getD g false
          if !baseOk then (hm, sum, sm)
          else
            let cnt := counts.getD g 0
            let fnCnt := ctx.fnCntMap.getD g 0
            let sz := ctx.sizeMap.getD g 0
            let hasHO := ctx.hoMap.getD g false
            let isWrapK := isWrapKey gd.key
            let isWrap := isWrapK || ctx.dictBuilderMap.getD g false
            let isRoot := P.roots.contains g
            let hoOk :=
              !(cnt > 1 && fnCnt ≥ 4 && !isWrap && !gd.ps.isEmpty) &&
              !(tightBW && fnCnt ≥ 4 && !isWrap && !gd.ps.isEmpty && sz > 128) &&
              (gd.ps.isEmpty ||
                isWrap ||
                (ctx.largeNatMap.getD g false && sz ≤ 64 && !isRoot) ||
                ((gkeyCId? gd.key).any forceInlineCIds.contains && sz ≤ 4096 && !isRoot) ||
                (hasHO && (if hoCap ≤ 4096 then sz ≤ hoCap else gd.body.nodesLe hoCap) &&
                  (cnt ≤ 1 || fnCnt == 0 || sz ≤ 32)))
            let suOk :=
              cnt == 1 && hasHO &&
              !(tightBW && fnCnt ≥ 4 && sz > 128) &&
              (if singleUseCap ≤ 4096 then sz ≤ singleUseCap else gd.body.nodesLe singleUseCap) &&
              !isRoot
            let smOk :=
              effSmallCap > 0 &&
              !(cnt > 1 && fnCnt ≥ 4 && !isWrapK && !gd.ps.isEmpty) &&
              (if effSmallCap ≤ 4096 then sz ≤ effSmallCap else gd.body.nodesLe effSmallCap)
            (if hoOk then hm.insert g true else hm,
             if suOk then sum.insert g true else sum,
             if smOk then sm.insert g true else sm)
  let liveCallers := (P.globalList.filter fun (f, _) => live.contains f).toArray
  let res := parMap liveCallers fun (f, gd) =>
    let fSz := ctx.sizeMap.getD f 0
    let fHO := ctx.hoMap.getD f false
    if tightBW && !fHO && fSz > 1024 then none
    else
    let allowSmall := effSmallCap > 0 && fSz ≤ 3072
    let allowSingle := if tightBW then fSz ≤ 1536 else fSz ≤ 4096
    let sites : Std.HashSet Anf.GlobalId := (ctx.sitesMap.getD f []).foldl (·.insert ·) {}
    let paps := (ctx.paps.get? f).getD .leaf
    let refs := (gd.body.refs.foldl (init := (({} : Std.HashSet Anf.GlobalId), ([] : List Anf.GlobalId)))
      fun (seen, acc) g => if seen.contains g then (seen, acc) else (seen.insert g, g :: acc)).2.reverse
    let cs := refs.filter fun g =>
      g != f && (match P.global? g with
        | some gd' =>
          let gSz := ctx.sizeMap.getD g 0
          let gFn := ctx.fnCntMap.getD g 0
          let gIsDictOrCaf := gd'.ps.isEmpty || ctx.dictBuilderMap.getD g false ||
            ctx.largeNatMap.getD g false || isWrapKey gd'.key
          Anf.Inline.inlineAllowedFor B gd.key gd'.key &&
          (!tightBW || fHO || gIsDictOrCaf) &&
          !(tightBW && gFn > 0 && fSz + gSz > 2560) &&
          !(tightBW && gFn == 0 && !gIsDictOrCaf && fSz + gSz > 3072) &&
          (hoInl.getD g false ||
            (singleUseInl.getD g false && (allowSingle || gSz ≤ 256)) ||
            ((allowSmall || paps.contains g) && smallInl.getD g false)) &&
          (gd'.ps.isEmpty || sites.contains g || paps.contains g)
        | none => false)
    if cs.isEmpty then none else some (f, cs.take Anf.Inline.maxCertCallees)
  res.toList.filterMap id

private def produceWrapperAndCafInlineRound (B : Anf.Inline.Budgets) (P : Anf.Program)
    (ctx : PhaseCtx) (tightBW : Bool := false) :
    Anf.Inline.Round :=
  let live := ctx.live
  let recs := ctx.recs
  let counts := ctx.counts
  let wrapInl : Src.NatMap Bool :=
    P.globalList.foldl (init := .leaf) fun m (g, gd) =>
      if !live.contains g then m
      else
        let fnCnt := ctx.fnCntMap.getD g 0
        let sz := ctx.sizeMap.getD g 0
        let ok :=
          !Anf.Inline.isNoInlineKey B.noInline gd.key &&
          !Anf.Inline.hasDirectWrittenContract gd &&
          !recs.contains g &&
          !ctx.callsRecMap.getD g false &&
          ((gd.ps.isEmpty && fnCnt < 4) ||
            (ctx.dictBuilderMap.getD g false && fnCnt < 4) ||
            (!gd.ps.isEmpty && fnCnt < 4 && !P.roots.contains g &&
              ((!tightBW && sz ≤ 16) || (ctx.hoMap.getD g false && sz ≤ 64))) ||
            (ctx.largeNatMap.getD g false && sz ≤ 64 && !P.roots.contains g) ||
            (!tightBW && counts.getD g 0 == 1 && sz ≤ 32 && !P.roots.contains g) ||
            match gd.key with
            | .byName .. | .wrapper .. => true
            | _ => false)
        if ok then m.insert g true else m
  let liveCallers := (P.globalList.filter fun (f, _) => live.contains f).toArray
  let res := parMap liveCallers fun (f, gd) =>
    let fSz := ctx.sizeMap.getD f 0
    let fHO := ctx.hoMap.getD f false
    if tightBW && !fHO && fSz > 1024 then none
    else
    let sites : Std.HashSet Anf.GlobalId := (ctx.sitesMap.getD f []).foldl (·.insert ·) {}
    let paps := (ctx.paps.get? f).getD .leaf
    let refs := (gd.body.refs.foldl (init := (({} : Std.HashSet Anf.GlobalId), ([] : List Anf.GlobalId)))
      fun (seen, acc) g => if seen.contains g then (seen, acc) else (seen.insert g, g :: acc)).2.reverse
    let cs := refs.filter fun g =>
      g != f && wrapInl.getD g false && (match P.global? g with
        | some gd' =>
          Anf.Inline.inlineAllowedFor B gd.key gd'.key &&
          (!tightBW || fHO || gd'.ps.isEmpty || ctx.dictBuilderMap.getD g false ||
            match gd'.key with | .byName .. | .wrapper .. => true | _ => false) &&
          (gd'.ps.isEmpty || sites.contains g || paps.contains g)
        | none => false)
    if cs.isEmpty then none else some (f, cs.take Anf.Inline.maxCertCallees)
  res.toList.filterMap id

private def produceRecStarInlineRound (B : Anf.Inline.Budgets) (P : Anf.Program)
    (live : Src.NatMap Unit) (tried : Std.HashSet (String × String)) (maxNodes : Nat) :
    Anf.Inline.Round :=
  P.globalList.filterMap fun (f, gd) =>
    if !live.contains f || isRecStarKey gd.key then none
    else
      let fTag := gkeyTag gd.key
      let siteCounts : Src.NatMap Nat :=
        gd.body.sites.foldl (fun m g => m.insert g (m.getD g 0 + 1)) .leaf
      let sites := (gd.body.sites.foldl (init := ((.leaf : Src.NatSet), ([] : List Anf.GlobalId)))
        fun (seen, acc) g =>
          if seen.contains g then (seen, acc) else (Src.NatSet.insert seen g, g :: acc)).2.reverse
      let cs := sites.filter fun g =>
        g != f && (match P.global? g with
          | some gd' =>
            let sz := gd'.body.nodesUpTo (maxNodes + 1)
            let cnt := siteCounts.getD g 1
            isRawRecStarKey gd'.key &&
            Anf.Inline.inlineAllowedFor B gd.key gd'.key &&
            !Anf.Inline.hasDirectWrittenContract gd' &&
            sz ≤ maxNodes &&
            (cnt == 1 || cnt * sz ≤ 16384) &&
            !tried.contains (fTag, gkeyTag gd'.key)
          | none => false)
      let csWithSz := cs.map fun a => (a, ((P.global? a).map (·.body.nodesUpTo maxNodes)).getD 0)
      let sorted := (csWithSz.toArray.qsort fun a b => a.2 < b.2).toList.map Prod.fst
      if sorted.isEmpty then none else some (f, sorted.take Anf.Inline.maxCertCallees)

private def recordTriedRecStars (P : Anf.Program) (r : Anf.Inline.Round)
    (tried : Std.HashSet (String × String)) : Std.HashSet (String × String) :=
  r.foldl (init := tried) fun acc (f, cs) =>
    match P.global? f with
    | none => acc
    | some gdf =>
      let fTag := gkeyTag gdf.key
      cs.foldl (init := acc) fun acc2 g =>
        match P.global? g with
        | some gdg =>
          if isRawRecStarKey gdg.key then acc2.insert (fTag, gkeyTag gdg.key) else acc2
        | none => acc2

private def mergeRounds (r1 r2 : Anf.Inline.Round) : Anf.Inline.Round := Id.run do
  let mut byCaller : Std.HashMap Anf.GlobalId (List Anf.GlobalId) := {}
  let mut order : Array Anf.GlobalId := #[]
  for (f, cs) in r1 ++ r2 do
    match byCaller[f]? with
    | none =>
      order := order.push f
      byCaller := byCaller.insert f (cs.take Anf.Inline.maxCertCallees)
    | some prev =>
      let merged := cs.foldl (init := prev) fun acc g =>
        if acc.contains g || acc.length ≥ Anf.Inline.maxCertCallees then acc else acc ++ [g]
      byCaller := byCaller.insert f merged
  return order.toList.filterMap fun f =>
    (byCaller[f]?).bind fun cs => if cs.isEmpty then none else some (f, cs)

private def produceClosureConsumerRound (B : Anf.Inline.Budgets) (P : Anf.Program)
    (ctx : PhaseCtx) (maxNodes : Nat) (tightBW : Bool := false) : Anf.Inline.Round :=
  let recs := ctx.recs
  let counts := ctx.counts
  let results := parMap ctx.calls fun (f, calls) =>
    match P.global? f with
    | none => none
    | some gd =>
      let fSz := ctx.sizeMap.getD f 0
      let cs := (calls.foldl (init := ((.leaf : Src.NatSet), ([] : List Anf.GlobalId)))
        fun (seen, acc) (g, _, _, _, _) =>
          if seen.contains g then (seen, acc) else (Src.NatSet.insert seen g, g :: acc)).2.reverse
      let cs := cs.filter fun g =>
        g != f && !recs.contains g && !P.roots.contains g &&
        (match P.global? g with
          | some gd' =>
            let cnt := counts.getD g 0
            let gSz := ctx.sizeMap.getD g 0
            let gFn := ctx.fnCntMap.getD g 0
            let isWrap := match gd'.key with | .byName .. | .wrapper .. => true | _ => false
            Anf.Inline.inlineAllowedFor B gd.key gd'.key &&
            !Anf.Inline.hasDirectWrittenContract gd' &&
            !ctx.callsRecMap.getD g false &&
            !(cnt > 1 && gFn ≥ 4 && !isWrap && !gd'.ps.isEmpty) &&
            !(tightBW && gFn ≥ 4 && !isWrap && gSz > 128) &&
            !(tightBW && gFn > 0 && fSz + gSz > 2560) &&
            ((if maxNodes ≤ 4096 then gSz ≤ maxNodes else gd'.body.nodesLe maxNodes) ||
              (cnt == 1 && fSz ≤ (if tightBW then 1536 else 3072) &&
                (if tightBW then gSz ≤ 1024 else gSz ≤ 4096 || gd'.body.nodesLe 12288)) ||
              (gFn == 0 && ctx.hoMap.getD g false && gSz ≤ 4096))
          | none => false)
      if cs.isEmpty then none else some (f, cs.take Anf.Inline.maxCertCallees)
  results.toList.filterMap id

private def produceKnownConRecUnrollRound (B : Anf.Inline.Budgets) (P : Anf.Program)
    (ctx : PhaseCtx) (maxNodes : Nat) : Anf.Inline.Round :=
  let recs := ctx.recs
  let scrutMasks : Src.NatMap (List Bool) :=
    Src.NatMap.ofList (P.globalList.filterMap fun (g, gd) =>
      if ctx.live.contains g && (recs.contains g || ctx.callsRecMap.getD g false) &&
          !Anf.Inline.isNoInlineKey B.noInline gd.key &&
          !Anf.Inline.hasDirectWrittenContract gd &&
          !P.roots.contains g &&
          (if maxNodes ≤ 4096 then ctx.sizeMap.getD g 0 ≤ maxNodes else gd.body.nodesLe maxNodes) then
        let sm := paramScrutinizedMask gd
        if sm.any id then some (g, sm) else none
      else none)
  let results := parMap ctx.calls fun (f, calls) =>
    match P.global? f with
    | none => none
    | some gd =>
      let cs := (calls.foldl (init := ((.leaf : Src.NatSet), ([] : List Anf.GlobalId)))
        fun (seen, acc) (g, _, _, _, conMask) =>
          if g == f || seen.contains g then (seen, acc)
          else
            match scrutMasks.get? g, P.global? g with
            | some sm, some gdg =>
              let hitsScrutCon :=
                Anf.Inline.inlineAllowedFor B gd.key gdg.key &&
                sm.length == conMask.length &&
                (sm.zip conMask).any fun (s, c) => s && c
              if hitsScrutCon then (Src.NatSet.insert seen g, g :: acc)
              else (seen, acc)
            | _, _ => (seen, acc)).2.reverse
      if cs.isEmpty then none else some (f, cs.take Anf.Inline.maxCertCallees)
  results.toList.filterMap id

private def isTinyCallee (P : Anf.Program) (g : Anf.GlobalId) : Bool :=
  match P.global? g with
  | some gd => gd.body.nodesLe 8
  | none => false

private def hoCapOk (hoGrowthCap : Nat) (gdOld gdNew : Anf.GDef) : Bool :=
  if hoGrowthCap == 0 then true
  else if !Anf.Inline.hasFnOrApp gdNew.body || gdNew.body.nodesLe hoGrowthCap then true
  else
    let fnOld := Anf.Pipeline.countFnOnly gdOld.body
    let fnNew := Anf.Pipeline.countFnOnly gdNew.body
    decide (fnNew < fnOld) ||
    decide (gdNew.body.nodesUpTo (Anf.maxGlobalNodes + 1) ≤ gdOld.body.nodesUpTo (Anf.maxGlobalNodes + 1))

/-- Fast trial-shrink check for a post-inline caller `gd'`.
- When `gd'` is already `≤ 1536` nodes and already satisfies `hoCapOk`, accept in 0
  shrink rounds (the immediately following `applyShrink` shrinks it to fixpoint under
  `shrinkBounded`).
- Otherwise run up to `maxRounds` (default 6) shrink rounds, stopping immediately once
  fixpoint (`f.total == 0`) or `≤ 2048` nodes with `hoCapOk` is reached, and rejecting
  immediately on `> 14336` nodes or `> maxDepth`.
Returns `(ok, hoRejected)`, where `hoRejected` is `true` only when `hoCapOk` caused
the rejection (so fallback knows whether retrying without `hoGrowthCap` can succeed). -/
private def checkCallerAfterInline (P : Anf.Program) (p : Anf.Shrink.Params)
    (effCap : Nat) (gdOld gd' : Anf.GDef) (maxRounds : Nat := 6) : Bool × Bool := Id.run do
  if gd'.body.nodesLe 1536 && hoCapOk effCap gdOld gd' then
    return (true, false)
  let mut cur := gd'
  let mut prevNodes := gd'.body.nodesUpTo 14337
  for _ in [0:maxRounds] do
    match Anf.Shrink.round P p cur with
    | .error _ => return (false, false)
    | .ok (next, f) =>
      let nextNodes := next.body.nodesUpTo 14337
      if !(nextNodes ≤ 14336 &&
          decide (next.body.depthUpTo Anf.maxDepth Anf.maxGlobalNodes ≤ Anf.maxDepth)) then
        return (false, false)
      if f.total == 0 then
        let ok := hoCapOk effCap gdOld next
        return (ok, !ok)
      if nextNodes ≤ 2048 && hoCapOk effCap gdOld next then
        return (true, false)
      prevNodes := nextNodes
      cur := next
  if prevNodes ≤ 8192 ||
      (prevNodes ≤ 14336 && Anf.Pipeline.countFnOnly cur.body < Anf.Pipeline.countFnOnly gdOld.body) then
    let ok := hoCapOk effCap gdOld cur
    return (ok, !ok)
  return (false, false)

private def callerShrinksFast (P : Anf.Program) (p : Anf.Shrink.Params) (gd : Anf.GDef) : Bool :=
  if gd.body.nodesLe 1536 &&
      decide (gd.body.depthUpTo Anf.maxDepth Anf.maxGlobalNodes ≤ Anf.maxDepth) then
    true
  else
    (checkCallerAfterInline P p 0 gd gd 6).1

private def filterCallerFittingCore (P : Anf.Program) (p : Anf.Shrink.Params)
    (f : Anf.GlobalId) (cs : List Anf.GlobalId) (hoGrowthCap : Nat := 0)
    (skipFullCheck : Bool := false) :
    Option (Anf.GlobalId × List Anf.GlobalId) × Bool :=
  match P.global? f with
  | none => (none, false)
  | some gd =>
    let fits (sub : List Anf.GlobalId) : Bool × Bool :=
      match (Anf.Walk.global { prog := P, «inline» := sub } gd).run {} with
      | .error _ => (false, false)
      | .ok (gd', _) =>
        if gd'.body.nodesLe Anf.maxGlobalNodes &&
            decide (gd'.body.depthUpTo Anf.maxDepth Anf.maxGlobalNodes ≤ Anf.maxDepth) then
          let effCap := if sub.all (isTinyCallee P) then 0 else hoGrowthCap
          checkCallerAfterInline P p effCap gd gd'
        else (false, false)
    let (fullOk, fullHoRej) := if skipFullCheck then (false, false) else fits cs
    if fullOk then (some (f, cs), false)
    else if cs.length ≤ 1 then (none, fullHoRej)
    else
      let calleeRank (g : Anf.GlobalId) : Nat :=
        match P.global? g with
        | some gdg =>
          (if Anf.Inline.hasFnOrApp gdg.body then 0 else 100000) + gdg.body.nodesUpTo 8192
        | none => 200000
      let ranked := cs.map fun g => (g, calleeRank g)
      let ordered := (ranked.toArray.qsort fun a b => a.2 < b.2).toList.map Prod.fst
      let (okCsRev, anyHoRej1) := ordered.foldl (init := ([], fullHoRej)) fun (acc, hr) c =>
        let (ok, hrc) := fits [c]
        if ok then (c :: acc, hr) else (acc, hr || hrc)
      let okCs := okCsRev.reverse
      if okCs.isEmpty then (none, anyHoRej1)
      else
        let (allOk, allHr) := fits okCs
        if allOk then (some (f, okCs), false)
        else
          let (best, anyHoRej2) := okCs.foldl (init := (([] : List Anf.GlobalId), anyHoRej1 || allHr))
            fun (acc, hr) c =>
              let cand := acc ++ [c]
              let (ok, hrc) := fits cand
              if ok then (cand, hr) else (acc, hr || hrc)
          if best.isEmpty then (none, anyHoRej2) else (some (f, best), anyHoRej2)

private def takeRoundSmartInfo (B : Anf.Pipeline.Budgets) (P : Anf.Program) (r : Anf.Inline.Round)
    (backCap : Nat := Anf.maxBackWork) (hoGrowthCap : Nat := 0) :
    Option (Anf.Inline.Round × Anf.Program) × Bool :=
  if r.isEmpty || !Anf.Inline.checkCert r then (none, false)
  else
    let p := B.shrink.params
    let tryOne (sub : Anf.Inline.Round) : Option Anf.Program :=
      if sub.isEmpty || !Anf.Inline.checkCert sub then none
      else (Anf.Pipeline.Step.run p (.inline sub) P backCap).toOption
    let tryRaw (sub : Anf.Inline.Round) : Option (Anf.Program × Anf.Program) :=
      if sub.isEmpty || !Anf.Inline.checkCert sub || sub.length > P.size then none
      else match Anf.Inline.round P sub with
        | .ok (Q3, _) =>
          match Anf.Pipeline.checkReachable Q3 backCap with
          | .ok P3 => some (Q3, P3)
          | .error _ => none
        | .error _ => none
    let finishFit (rFit : Anf.Inline.Round) : Option (Anf.Inline.Round × Anf.Program) :=
      if rFit.isEmpty then none
      else match tryOne rFit with
      | some P3 => some (rFit, P3)
      | none =>
        let ctors1 := P.ctors.length + 1
        let bwOf (gd : Anf.GDef) : Nat :=
          let n := gd.body.nodesUpTo Anf.maxGlobalNodes
          n * n + (n + Anf.Exp.caseWorkGo (n + 1) [gd.body] 0) * ctors1
        let baseBW := Anf.backWork P
        let scored := parMap rFit.toArray fun e@(f, cs) =>
          match P.global? f with
          | none => (e, (0 : Int), false, 0)
          | some gd =>
            let isHO := Anf.Inline.hasFnOrApp gd.body
            let oldBW := bwOf gd
            match (Anf.Walk.global { prog := P, «inline» := cs } gd).run {} with
            | .ok (gd', _) =>
              let newBW := bwOf gd'
              let delta : Int := (newBW : Int) - (oldBW : Int)
              (e, delta, isHO, gd.body.nodesUpTo 4096)
            | .error _ => (e, (backCap : Int) + 1, isHO, 4097)
        -- Pack net-negative/zero-delta callers first, then HO callers by smallest Δbw,
        -- then non-HO callers by smallest Δbw.
        let ordered := scored.qsort fun a b =>
          let aFree := a.2.1 ≤ 0
          let bFree := b.2.1 ≤ 0
          if aFree != bFree then aFree
          else if a.2.2.1 != b.2.2.1 then a.2.2.1
          else if a.2.1 != b.2.1 then a.2.1 < b.2.1
          else a.2.2.2 < b.2.2.2
        let (_, packedRev) := ordered.foldl (init := ((baseBW : Int), ([] : Anf.Inline.Round)))
          fun (curBW, acc) (e, delta, isHO, _) =>
            let cap1 : Int := if isHO then (backCap : Int) else (backCap : Int) - (backCap / 16 : Int)
            if delta ≤ 0 || (curBW + delta ≤ cap1 && (isHO || delta ≤ (backCap / 16 : Int))) then
              (curBW + delta, e :: acc)
            else (curBW, acc)
        let packed := packedRev.reverse
        let tryPacked := if packed.isEmpty then none else (tryOne packed).map (packed, ·)
        tryPacked.orElse fun _ =>
          let sorted := ordered.toList.map Prod.fst
          binarySearchPrefix sorted tryOne
    match tryRaw r with
    | some (Q3, P3) =>
      let checks := parMap r.toArray fun (f, cs) =>
        match P.global? f, Q3.global? f with
        | some gdOld, some gd' =>
          let effCap := if cs.all (isTinyCallee P) then 0 else hoGrowthCap
          let (ok, hoRej) := checkCallerAfterInline Q3 p effCap gdOld gd'
          if ok then (none, false) else (some f, hoRej)
        | _, some gd' =>
          if callerShrinksFast Q3 p gd' then (none, false) else (some f, false)
        | _, none => (none, false)
      let (bad, anyHoRej0) :=
        checks.foldl (init := (({} : Std.HashSet Anf.GlobalId), false)) fun (acc, hr) (mb, h) =>
          match mb with
          | some f => (acc.insert f, hr || h)
          | none => (acc, hr || h)
      if bad.isEmpty then (some (r, P3), false)
      else
        let fitRes := parMap r.toArray fun (f, cs) =>
          if bad.contains f then
            if cs.length ≤ 1 then (none, false)
            else filterCallerFittingCore P p f cs hoGrowthCap (skipFullCheck := true)
          else (some (f, cs), false)
        let (rFitRev, anyHoRej) :=
          fitRes.foldl (init := ([], anyHoRej0)) fun (acc, hr) (mo, h) =>
            match mo with
            | some pair => (pair :: acc, hr || h)
            | none => (acc, hr || h)
        (finishFit rFitRev.reverse, anyHoRej)
    | none =>
      let fitRes := parMap r.toArray fun (f, cs) =>
        filterCallerFittingCore P p f cs hoGrowthCap (skipFullCheck := false)
      let (rFitRev, anyHoRej) :=
        fitRes.foldl (init := ([], false)) fun (acc, hr) (mo, h) =>
          match mo with
          | some pair => (pair :: acc, hr || h)
          | none => (acc, hr || h)
      (finishFit rFitRev.reverse, anyHoRej)

private def takeRoundSmart (B : Anf.Pipeline.Budgets) (P : Anf.Program) (r : Anf.Inline.Round)
    (backCap : Nat := Anf.maxBackWork) (hoGrowthCap : Nat := 0) :
    Option (Anf.Inline.Round × Anf.Program) :=
  (takeRoundSmartInfo B P r backCap hoGrowthCap).1

private def produceDictSpecCert (B : Anf.Specialize.Budgets) (noInline : List Key.GKey)
    (inv : Nat) (P : Anf.Program) (ctx : PhaseCtx) :
    Anf.Specialize.Cert := Id.run do
  let recs := ctx.recs
  let extCallers := ctx.extCallers
  let recLiveArr := (P.globalList.filter fun (g, _) =>
    ctx.live.contains g && recs.contains g && (ctx.sitesMap.getD g []).contains g).toArray
  let selfMasks : Src.NatMap (List Bool) :=
    Src.NatMap.ofList (parMap recLiveArr fun (g, gd) => (g, Anf.Specialize.fixedMask g gd)).toList
  let hoMap := ctx.hoMap
  let fnCntMap := ctx.fnCntMap
  let sizeMap := ctx.sizeMap
  let mut byPair : Std.HashMap (Anf.GlobalId × Anf.GlobalId) (Nat × List Bool) := {}
  for (f, calls) in ctx.calls do
    for (g, closureMask, strictSharedMask, dictMask, _) in calls do
      if let some gdg := P.global? g then
        if closureMask.length == gdg.ps.length && closureMask.length ≤ Anf.Specialize.maxCertMask then
          let applySelf (m : List Bool) : List Bool :=
            match selfMasks.get? g with
            | some fm@(_ :: _) =>
              if fm.length == m.length then
                (m.zip fm).map fun (a, b) => a && b
              else []
            | _ => m
          let sz := sizeMap.getD g 0
          let strictSharedFixed := applySelf strictSharedMask
          let dictFixed := applySelf dictMask
          let mask :=
            if recs.contains g then
              if extCallers.getD g 0 ≤ 1 || sz ≤ 128 then applySelf closureMask
              else if strictSharedFixed.any id then strictSharedFixed
              else if sz ≤ 512 then applySelf closureMask
              else []
            else if (sz > 64 || Anf.Inline.isNoInlineKey noInline gdg.key ||
                Anf.Inline.hasDirectWrittenContract gdg) && dictFixed.any id then dictFixed
            else []
          if mask.any id && Anf.Specialize.fixedOk gdg g mask then
            let dictCount := dictFixed.countP id
            let fnCnt := fnCntMap.getD g 0
            let fnBonus := (200 - min fnCnt 200) * 1000
            let recPenalty :=
              if recs.contains g && dictCount ≥ 2 then 0
              else if !recs.contains g && (fnCnt ≥ 4 || dictCount ≥ 2) then 10000 + fnBonus
              else if recs.contains g then 300000 + fnBonus
              else if !P.roots.contains g && sz ≤ 1024 then 700000
              else 600000
            let cost :=
              (if hoMap.getD g false then 0 else 10000000) +
              recPenalty +
              (if mask.all id then 250000 else 0) +
              sz
            match byPair[(f, g)]? with
            | some (oldCost, oldMask) =>
              let merged := (oldMask.zip mask).map fun (a, b) => a || b
              if Anf.Specialize.fixedOk gdg g merged then
                byPair := byPair.insert (f, g) (min oldCost cost, merged)
            | none =>
              byPair := byPair.insert (f, g) (cost, mask)
  let ranked := byPair.toList.toArray.qsort fun a b =>
    a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.1.2 < b.1.2)
  let cap := min (max B.maxSpecs Anf.Specialize.maxCertDecisions) Anf.Specialize.maxCertDecisions
  let decisions : List Anf.Specialize.Decision :=
    (ranked.toList.take cap).map fun ((caller, callee), (_, mask)) => { caller, callee, mask }
  return { inv, decisions }

/-- Exact per-global node count and `backWork` contribution of `gd` in a program with
`ctors1 = P.ctors.length + 1`. -/
private def globalWorkOf (ctors1 : Nat) (gd : Anf.GDef) : Nat × Nat :=
  let n := gd.body.nodesUpTo Anf.maxGlobalNodes
  let bw := n * n + (n + Anf.Exp.caseWorkGo (n + 1) [gd.body] 0) * ctors1
  (n, bw)

/-- Precomputed per-program totals and per-global `(nodes, backWork)` contributions for
`O(|f'|)` single-caller inline and single-decision specialize budget checks against
`checkGlobalNodes · cap`. -/
private structure SingleCallerCtx where
  ctors1 : Nat
  baseNodes : Nat
  baseBW : Nat
  perGlobal : Src.NatMap (Nat × Nat)

private def SingleCallerCtx.ofProgram (P : Anf.Program) : SingleCallerCtx :=
  let ctors1 := P.ctors.length + 1
  let works := parMap P.globalList.toArray fun (g, gd) => (g, globalWorkOf ctors1 gd)
  let (baseNodes, baseBW, perGlobal) :=
    works.foldl (init := (0, 0, (.leaf : Src.NatMap (Nat × Nat)))) fun (tn, tb, m) (g, (n, bw)) =>
      (tn + n, tb + bw, m.insert g (n, bw))
  { ctors1, baseNodes, baseBW, perGlobal }

/-- Exact equivalent of `(Anf.Pipeline.PostStep.run p (.inline [(f, cs)]) P cap).isOk` when `P`
itself already satisfies `checkGlobalNodes P cap`: walks only `f`, computing exact node, depth,
step-work, and `backWork` deltas in `O(|f'|)` instead of re-walking the whole program per caller. -/
private def SingleCallerCtx.postInlineOk (ctx : SingleCallerCtx) (P : Anf.Program) (cap : Nat)
    (e : Anf.GlobalId × List Anf.GlobalId) : Bool :=
  if 1 > P.size then false
  else match e with
  | (_, []) => true
  | (f, cs) =>
    match P.global? f with
    | none => true
    | some gd =>
      match (Anf.Walk.global { prog := P, «inline» := cs } gd).run {} with
      | .error _ => false
      | .ok (gd', fires) =>
        if fires.work > Anf.maxStepWork then false
        else
          let (oldN, oldBW) := ctx.perGlobal.getD f (0, 0)
          let (newN, newBW) := globalWorkOf ctx.ctors1 gd'
          newN ≤ Anf.maxGlobalNodes &&
          ctx.baseNodes - oldN + newN ≤ Anf.maxProgramNodes &&
          gd'.body.depthUpTo Anf.maxDepth Anf.maxGlobalNodes ≤ Anf.maxDepth &&
          ctx.baseBW - oldBW + newBW ≤ cap

/-- Fast sufficient check for `Anf.Pipeline.checkReachable S cap` after a single-decision
specialization of `caller` in `P` producing `S` (which only modifies `caller` and appends
new globals `[P.size .. S.size - 1]`). If the unpruned delta already fits within `maxProgramNodes`
and `cap`, pruning can only decrease totals so `checkReachable` is guaranteed to succeed;
only when totals exceed the cap do we fall back to exact `checkReachable`. -/
private def SingleCallerCtx.specReachableOk (ctx : SingleCallerCtx) (P S : Anf.Program)
    (caller : Anf.GlobalId) (cap : Nat) : Bool :=
  let (oldN, oldBW) := ctx.perGlobal.getD caller (0, 0)
  let (callerN, callerBW, callerOk) := match S.global? caller with
    | some gd' =>
      let (n, bw) := globalWorkOf ctx.ctors1 gd'
      (n, bw, n ≤ Anf.maxGlobalNodes && gd'.body.depthUpTo Anf.maxDepth Anf.maxGlobalNodes ≤ Anf.maxDepth)
    | none => (0, 0, true)
  if !callerOk then false
  else
    let (addN, addBW, newOk) := (List.range (S.size - P.size)).foldl (init := (0, 0, true))
      fun (tn, tb, ok) k =>
        if !ok then (tn, tb, false)
        else match S.global? (P.size + k) with
          | some gd' =>
            let (n, bw) := globalWorkOf ctx.ctors1 gd'
            (tn + n, tb + bw,
              n ≤ Anf.maxGlobalNodes && gd'.body.depthUpTo Anf.maxDepth Anf.maxGlobalNodes ≤ Anf.maxDepth)
          | none => (tn, tb, ok)
    if !newOk then false
    else if ctx.baseNodes - oldN + callerN + addN ≤ Anf.maxProgramNodes &&
        ctx.baseBW - oldBW + callerBW + addBW ≤ cap then
      true
    else
      (Anf.Pipeline.checkReachable S cap).isOk

private def takeSpecStep (p : Anf.Shrink.Params) (P : Anf.Program) (sc : Anf.Specialize.Cert)
    (backCap : Nat := Anf.maxBackWork) :
    Option (Anf.Specialize.Cert × Anf.Program) :=
  if sc.decisions.isEmpty then none
  else
    let mkBaseKeyTrie (_ : Unit) : Anf.Defun.KeyTrie :=
      P.globalList.foldl (init := .empty) fun t (g, gd) =>
        t.add (Anf.Defun.gkeyCode gd.key) (gd.key, g)
    let touchedShrinkOk (baseKeyTrie : Anf.Defun.KeyTrie) (ds : List Anf.Specialize.Decision)
        (S : Anf.Program) : Bool :=
      let newPairs : List (Key.GKey × Anf.GlobalId) :=
        (List.range (S.size - P.size)).filterMap fun k =>
          (S.global? (P.size + k)).map fun gd' => (gd'.key, P.size + k)
      if (Anf.Defun.firstEqualKeysT newPairs baseKeyTrie).isSome then false
      else
        let newGds := ((List.range (S.size - P.size)).filterMap fun k => S.global? (P.size + k)).toArray
        let newOk := (parMap newGds fun gd' => callerShrinksFast S p gd').all id
        if !newOk then false
        else
          let callers := (ds.foldl (init := ((.leaf : Src.NatSet), ([] : List Anf.GlobalId)))
            fun (seen, acc) d =>
              if seen.contains d.caller then (seen, acc) else (Src.NatSet.insert seen d.caller, d.caller :: acc)).2
          (parMap callers.toArray fun f =>
            match P.global? f, S.global? f with
            | some gdOld, some gdNew =>
              callerShrinksFast S p gdNew || !callerShrinksFast P p gdOld
            | _, some gdNew => callerShrinksFast S p gdNew
            | _, none => true).all id
    let fullCert : Anf.Specialize.Cert := { sc with decisions := sc.decisions }
    let fullRun := Anf.Specialize.run fullCert P
    -- If even running all decisions creates 0 new globals, no subset can specialize anything.
    match fullRun with
    | .ok S =>
      if S.size == P.size then none
      else
        let baseKeyTrie := mkBaseKeyTrie ()
        let batchOk : Option (Anf.Specialize.Cert × Anf.Program) :=
          if touchedShrinkOk baseKeyTrie sc.decisions S then
            match Anf.Pipeline.checkReachable S backCap with
            | .ok P4 => some (fullCert, P4)
            | .error _ => none
          else none
        match batchOk with
        | some r => some r
        | none =>
          let runOne (ds : List Anf.Specialize.Decision) : Option (Anf.Specialize.Cert × Anf.Program) :=
            if ds.isEmpty then none
            else
              let c : Anf.Specialize.Cert := { sc with decisions := ds }
              match Anf.Specialize.run c P with
              | .ok S' =>
                if S'.size == P.size || !touchedShrinkOk baseKeyTrie ds S' then none
                else match Anf.Pipeline.checkReachable S' backCap with
                  | .ok P4 => some (c, P4)
                  | .error _ => none
              | .error _ => none
          let sctx := SingleCallerCtx.ofProgram P
          let good := (parMap sc.decisions.toArray fun d =>
            match Anf.Specialize.run { sc with decisions := [d] } P with
            | .ok S' =>
              if S'.size > P.size && touchedShrinkOk baseKeyTrie [d] S' &&
                  sctx.specReachableOk P S' d.caller backCap then
                some d
              else none
            | .error _ => none).toList.filterMap id
          if good.isEmpty then none
          else
            let tryGood := if good.length < sc.decisions.length then runOne good else none
            match tryGood with
            | some r => some r
            | none => (binarySearchPrefix good runOne).map Prod.snd
    | .error _ =>
      let baseKeyTrie := mkBaseKeyTrie ()
      let runOne (ds : List Anf.Specialize.Decision) : Option (Anf.Specialize.Cert × Anf.Program) :=
        if ds.isEmpty then none
        else
          let c : Anf.Specialize.Cert := { sc with decisions := ds }
          match Anf.Specialize.run c P with
          | .ok S' =>
            if S'.size == P.size || !touchedShrinkOk baseKeyTrie ds S' then none
            else match Anf.Pipeline.checkReachable S' backCap with
              | .ok P4 => some (c, P4)
              | .error _ => none
          | .error _ => none
      let sctx := SingleCallerCtx.ofProgram P
      let good := (parMap sc.decisions.toArray fun d =>
        match Anf.Specialize.run { sc with decisions := [d] } P with
        | .ok S' =>
          if S'.size > P.size && touchedShrinkOk baseKeyTrie [d] S' &&
              sctx.specReachableOk P S' d.caller backCap then
            some d
          else none
        | .error _ => none).toList.filterMap id
      if good.isEmpty then none
      else
        let tryGood := if good.length < sc.decisions.length then runOne good else none
        match tryGood with
        | some r => some r
        | none => (binarySearchPrefix good runOne).map Prod.snd

private def shrinkBounded (P : Anf.Program) (p : Anf.Shrink.Params)
    (hoGrowthCap : Nat) (gd : Anf.GDef) :
    Nat → Nat → Nat → Anf.Walk.Fires → Anf.GDef × Nat × Nat × Anf.Walk.Fires × Bool
  | 0, n, work, acc => (gd, n, work, acc, false)
  | budget + 1, n, work, acc =>
    match Anf.Shrink.round P p gd with
    | .error _ => (gd, n, work, acc, true)
    | .ok (gd', f) =>
      if f.total == 0 then (gd, n, work, acc, true)
      else
        let capBlocked : Bool :=
          decide (hoGrowthCap > 0) &&
          Anf.Inline.hasFnOrApp gd'.body &&
          !gd'.body.nodesLe hoGrowthCap &&
          decide (gd'.body.nodesUpTo (Anf.maxGlobalNodes + 1) > gd.body.nodesUpTo (Anf.maxGlobalNodes + 1)) &&
          !decide (Anf.Pipeline.countFnOnly gd'.body < Anf.Pipeline.countFnOnly gd.body)
        if !capBlocked &&
            gd'.body.nodesLe Anf.maxGlobalNodes &&
            decide (gd'.body.depthUpTo Anf.maxDepth Anf.maxGlobalNodes ≤ Anf.maxDepth) then
          if decide (work + f.work ≤ Anf.maxStepWork) then
            shrinkBounded P p hoGrowthCap gd' budget (n + 1) (work + f.work) (acc.add f)
          else (gd, n, work, acc, false)
        else (gd, n, work, acc, true)

private def runShrinkParallelTracked (P : Anf.Program) (B : Anf.Shrink.Budgets) (hoGrowthCap : Nat)
    (items : Array (Anf.GlobalId × Anf.GDef)) :
    Src.NatMap Anf.GDef × Src.NatMap Nat × Anf.Walk.Fires × List (List Nat) :=
  let results := parMap items fun (_, gd) =>
    shrinkBounded P B.params hoGrowthCap gd B.rounds 0 0 {}
  let (shrunkMap, roundMap, totalFires, _, fixedKeys) :=
    (List.range items.size).foldl
      (init := ((.leaf : Src.NatMap Anf.GDef), (.leaf : Src.NatMap Nat),
        ({} : Anf.Walk.Fires), 0, ([] : List (List Nat))))
      fun (gm, rm, fires, work, fks) i =>
        match items[i]?, results[i]? with
        | some (g, gd), some (gd', n, dw, f, atFix) =>
          if work + dw ≤ Anf.maxStepWork then
            let fks' := if atFix then Anf.Defun.gkeyCode gd'.key :: fks else fks
            (gm.insert g gd', rm.insert g n, fires.add f, work + dw, fks')
          else if work ≥ Anf.maxStepWork && dw > 0 then
            (gm.insert g gd, rm.insert g 0, fires, work, fks)
          else
            let (gd2, n2, work2, f2, atFix2) := shrinkBounded P B.params hoGrowthCap gd B.rounds 0 work {}
            let fks' := if atFix2 then Anf.Defun.gkeyCode gd2.key :: fks else fks
            (gm.insert g gd2, rm.insert g n2, fires.add f2, work2, fks')
        | _, _ => (gm, rm, fires, work, fks)
  (shrunkMap, roundMap, totalFires, fixedKeys)

private def runShrinkParallel (P : Anf.Program) (B : Anf.Shrink.Budgets) (hoGrowthCap : Nat)
    (items : Array (Anf.GlobalId × Anf.GDef)) :
    Src.NatMap Anf.GDef × Src.NatMap Nat × Anf.Walk.Fires :=
  let (gm, rm, f, _) := runShrinkParallelTracked P B hoGrowthCap items
  (gm, rm, f)

private def produceLiveShrink (B : Anf.Shrink.Budgets) (P : Anf.Program)
    (hoGrowthCap : Nat := 0) (cleanKeys : Std.HashSet (List Nat) := {}) :
    Anf.Shrink.Cert × Anf.Program × Anf.Walk.Fires × Std.HashSet (List Nat) :=
  let live := liveGlobals P
  let dirtyLive :=
    (P.globalList.filter fun (g, gd) =>
      live.contains g && !cleanKeys.contains (Anf.Defun.gkeyCode gd.key)).toArray
  if dirtyLive.isEmpty then
    (List.replicate P.size 0, P, {}, cleanKeys)
  else
    let keyed := parMap dirtyLive fun (g, gd) =>
      (g, gd, Anf.Inline.hasFnOrApp gd.body, gd.body.nodesUpTo 16385)
    let rankedLive :=
      (keyed.qsort fun (g1, _, ho1, sz1) (g2, _, ho2, sz2) =>
        if ho1 != ho2 then ho1
        else if sz1 != sz2 then sz1 < sz2
        else g1 < g2).map fun (g, gd, _, _) => (g, gd)
    let (shrunkMap, roundMap, totalFires, fixedKeys) :=
      runShrinkParallelTracked P B hoGrowthCap rankedLive
    let cleanKeys' := fixedKeys.foldl (·.insert ·) cleanKeys
    let globals' := Src.NatMap.ofList (P.globalList.map fun (g, gd) => (g, shrunkMap.getD g gd))
    let P' := { P with globals := globals' }
    let cert := (List.range P.size).map fun g => roundMap.getD g 0
    (cert, P', totalFires, cleanKeys')

private def produceShrinkAllTracked (B : Anf.Shrink.Budgets) (P : Anf.Program)
    (cleanKeys : Std.HashSet (List Nat)) :
    Anf.Shrink.Cert × Anf.Program × Std.HashSet (List Nat) :=
  let dirty := (P.globalList.filter fun (_, gd) =>
    !cleanKeys.contains (Anf.Defun.gkeyCode gd.key)).toArray
  if dirty.isEmpty then (List.replicate P.size 0, P, cleanKeys)
  else
    let (shrunkMap, roundMap, _, fixedKeys) := runShrinkParallelTracked P B 0 dirty
    let cleanKeys' := fixedKeys.foldl (·.insert ·) cleanKeys
    let globals' := Src.NatMap.ofList (P.globalList.map fun (g, gd) => (g, shrunkMap.getD g gd))
    let P' := { P with globals := globals' }
    let cert := (List.range P.size).map fun g => roundMap.getD g 0
    (cert, P', cleanKeys')

private def produceShrinkAll (B : Anf.Shrink.Budgets) (P : Anf.Program) :
    Except String (Anf.Shrink.Cert × Anf.Program) :=
  let (cert, P', _) := produceShrinkAllTracked B P {}
  .ok (cert, P')

private def liveShrinkFixpoint (B : Anf.Pipeline.Budgets) (reserve : Nat) :
    Nat → Anf.Program → Array Anf.Pipeline.Step → Array (String × Anf.Program) →
      Anf.Walk.Fires → Std.HashSet (List Nat) →
      (cap : Nat := Anf.maxBackWork) → (hoGrowthCap : Nat := 0) →
      Anf.Program × Array Anf.Pipeline.Step × Array (String × Anf.Program) × Anf.Walk.Fires ×
        Std.HashSet (List Nat)
  | 0, P, steps, stages, fires, cleanKeys, _, _ => (P, steps, stages, fires, cleanKeys)
  | fuel + 1, P, steps, stages, fires, cleanKeys, cap, hoGrowthCap =>
    if steps.size + reserve > Anf.Pipeline.maxSteps then (P, steps, stages, fires, cleanKeys)
    else
      let (c, P2, f, cleanKeys') := produceLiveShrink B.shrink P hoGrowthCap cleanKeys
      if c.all (· == 0) then (P, steps, stages, fires, cleanKeys')
      else
        match Anf.Pipeline.checkGlobalNodes P2 cap with
        | .error _ => (P, steps, stages, fires, cleanKeys)
        | .ok P2 =>
          liveShrinkFixpoint B reserve fuel P2 (steps.push (.shrink c)) (stages.push ("P2", P2))
            (fires.add f) cleanKeys' cap hoGrowthCap

private def takeLargeLitRound (p : Anf.Shrink.Params) (P : Anf.Program) (r : Anf.Inline.Round)
    (backCap : Nat := Anf.maxBackWork) : Option (Anf.Inline.Round × Anf.Program) :=
  if r.isEmpty || !Anf.Inline.checkCert r then none
  else
    let tryOne (sub : Anf.Inline.Round) : Option Anf.Program :=
      if sub.isEmpty || !Anf.Inline.checkCert sub then none
      else (Anf.Pipeline.Step.run p (.inline sub) P backCap).toOption
    match tryOne r with
    | some P3 => some (r, P3)
    | none =>
      let good := (parMap r.toArray fun pair =>
        if (tryOne [pair]).isSome then some pair else none).toList.filterMap id
      match tryOne good with
      | some P3 => some (good, P3)
      | none => binarySearchPrefix good tryOne

private def invalidateInlineCallers (P : Anf.Program) (r : Anf.Inline.Round)
    (cleanKeys : Std.HashSet (List Nat)) : Std.HashSet (List Nat) :=
  r.foldl (init := cleanKeys) fun s (f, _) =>
    match P.global? f with
    | some gd => s.erase (Anf.Defun.gkeyCode gd.key)
    | none => s

private def invalidateSpecCallers (P : Anf.Program) (sc : Anf.Specialize.Cert)
    (cleanKeys : Std.HashSet (List Nat)) : Std.HashSet (List Nat) :=
  sc.decisions.foldl (init := cleanKeys) fun s d =>
    match P.global? d.caller with
    | some gd => s.erase (Anf.Defun.gkeyCode gd.key)
    | none => s

private def hasPostDispatchers (P : Anf.Program) : Bool :=
  P.globalList.any fun (_, gd) => Anf.Walk.isDispatchKey gd.key

private def hasPostDeadParams (P : Anf.Program) : Bool :=
  !(Anf.DeadParam.buildPlan P P.size P.globalList).isEmpty &&
  P.globalList.all (fun (_, gd) => Anf.DeadParam.globBelow P.size gd.body)

private def doPostShrinkFast (Bshrink : Anf.Shrink.Budgets)
    (cap : Nat) : Nat → Anf.Program → List Anf.Pipeline.PostStep → Std.HashSet (List Nat) →
      Anf.Program × List Anf.Pipeline.PostStep × Std.HashSet (List Nat)
  | 0, P, steps, ck => (P, steps, ck)
  | rem + 1, P, steps, ck =>
    if steps.length + 1 > Anf.Pipeline.maxPostSteps then (P, steps, ck)
    else
      let (c, P', ck') := produceShrinkAllTracked Bshrink P ck
      if c.any (· > 0) && c.length ≤ P.size && Anf.Shrink.checkCert c then
        match Anf.Pipeline.checkGlobalNodes P' cap with
        | .ok P'' => doPostShrinkFast Bshrink cap rem P'' (.shrink c :: steps) ck'
        | .error _ => (P, steps, ck)
      else (P, steps, ck')

private def doPostPruneFast (P : Anf.Program) (steps : List Anf.Pipeline.PostStep) :
    Anf.Program × List Anf.Pipeline.PostStep :=
  if steps.length + 1 > Anf.Pipeline.maxPostSteps then (P, steps)
  else
    let P' := Anf.Prune.run P
    if P'.size < P.size then (P', .prune :: steps) else (P, steps)

private def doPostInlineRoundsFast (Bshrink : Anf.Shrink.Budgets)
    (noInline : List Key.GKey) (cap : Nat) :
    Nat → Anf.Program → List Anf.Pipeline.PostStep → Std.HashSet (List Nat) →
      Anf.Program × List Anf.Pipeline.PostStep × Std.HashSet (List Nat)
  | 0, P, steps, ck => (P, steps, ck)
  | rem + 1, P, steps, ck =>
    if steps.length + 3 > Anf.Pipeline.maxPostSteps then (P, steps, ck)
    else
      let r := Anf.Inline.producePostP8 128 P noInline
      if r.isEmpty || !Anf.Inline.checkCert r then (P, steps, ck)
      else
        let res :=
          match Anf.Pipeline.PostStep.run Bshrink.params (.inline r) P cap with
          | .ok P3 => some (r, P3)
          | .error _ =>
            let ctx := SingleCallerCtx.ofProgram P
            let r' := (parMap r.toArray fun e =>
              if ctx.postInlineOk P cap e then some e else none).toList.filterMap id
            if r'.isEmpty then none
            else (Anf.Pipeline.PostStep.run Bshrink.params (.inline r') P cap).toOption.map (r', ·)
        match res with
        | none => (P, steps, ck)
        | some (r', P3) =>
          let ck1 := invalidateInlineCallers P r' ck
          let (P2, steps2, ck2) := doPostShrinkFast Bshrink cap 4 P3 (.inline r' :: steps) ck1
          doPostInlineRoundsFast Bshrink noInline cap rem P2 steps2 ck2

private def doPostDeadParamRoundsFast (Bshrink : Anf.Shrink.Budgets)
    (cap : Nat) :
    Nat → Anf.Program → List Anf.Pipeline.PostStep → Std.HashSet (List Nat) →
      Anf.Program × List Anf.Pipeline.PostStep × Std.HashSet (List Nat)
  | 0, P, steps, ck => (P, steps, ck)
  | rem + 1, P, steps, ck =>
    if steps.length + 4 > Anf.Pipeline.maxPostSteps || !hasPostDeadParams P then (P, steps, ck)
    else
      match Anf.Pipeline.PostStep.run Bshrink.params .deadParam P cap with
      | .error _ => (P, steps, ck)
      | .ok Pd =>
        let (P1, steps1) := doPostPruneFast Pd (.deadParam :: steps)
        let (P2, steps2, ck2) := doPostShrinkFast Bshrink cap 4 P1 steps1 {}
        let (P3, steps3) := doPostPruneFast P2 steps2
        doPostDeadParamRoundsFast Bshrink cap rem P3 steps3 ck2

/-- Fast producer equivalent of `Anf.Pipeline.producePostBy`, replacing the per-caller
whole-program `PostStep.run` scan in inline fallback filtering with `SingleCallerCtx.postInlineOk`
(`O(|f'|)` per caller) and parallelized `produceShrinkAllTracked`. Produces standard `PostCert`
steps replayed by unmodified `Anf.Pipeline.runPost`. -/
private def producePostFast (Bshrink : Anf.Shrink.Budgets)
    (baseSize : Nat) (Q8 : Anf.Program) (noInline : List Key.GKey := [])
    (cap : Nat := Anf.maxBackWork) : Anf.Pipeline.PostCert × Anf.Program :=
  let p := Bshrink.params
  -- Prune unreachable P8 dispatchers (unused arities in 1..maxApp) first so dead
  -- dispatchers do not inflate `backWork` before shrink/narrow/inline run.
  let (P0a, s0a) := doPostPruneFast Q8 []
  -- If `backWork` still exceeds `cap` after pruning dead dispatchers, run an early
  -- P9 flow-directed narrowing pass to cut surviving dispatchers' quadratic switch work.
  let (P0, s0) :=
    if Anf.backWork P0a > cap && hasPostDispatchers P0a &&
        s0a.length + 2 ≤ Anf.Pipeline.maxPostSteps then
      match Anf.Defun.Flow.analyse P0a 8 with
      | some cert =>
        if Anf.Defun.Narrow.checkCert cert then
          match Anf.Pipeline.PostStep.run p (.narrow cert) P0a cap with
          | .ok Pn => (Pn, .narrow cert :: s0a)
          | .error _ => (P0a, s0a)
        else (P0a, s0a)
      | none => (P0a, s0a)
    else (P0a, s0a)
  let (P1, s1, ck1) := doPostShrinkFast Bshrink cap 4 P0 s0 {}
  let (P2, s2, ck2) := doPostInlineRoundsFast Bshrink noInline cap 6 P1 s1 ck1
  let (P3, s3) := doPostPruneFast P2 s2
  let narrowsUsed := (s3.filter Anf.Pipeline.PostStep.isNarrow).length
  let (P4, s4, ck4) :=
    if hasPostDispatchers P3 && narrowsUsed < Anf.Pipeline.maxPostNarrow &&
        s3.length + 2 ≤ Anf.Pipeline.maxPostSteps then
      match Anf.Defun.Flow.analyse P3 4 with
      | some cert =>
        if Anf.Defun.Narrow.checkCert cert then
          match Anf.Pipeline.PostStep.run p (.narrow cert) P3 cap with
          | .ok Pn =>
            let (Pn1, sn1, ckn1) := doPostShrinkFast Bshrink cap 4 Pn (.narrow cert :: s3) {}
            let (Pn2, sn2, ckn2) := doPostInlineRoundsFast Bshrink noInline cap 4 Pn1 sn1 ckn1
            let (Pn3, sn3) := doPostPruneFast Pn2 sn2
            (Pn3, sn3, ckn2)
          | .error _ => (P3, s3, ck2)
        else (P3, s3, ck2)
      | none => (P3, s3, ck2)
    else (P3, s3, ck2)
  let (P5, s5, _) := doPostDeadParamRoundsFast Bshrink cap 3 P4 s4 ck4
  let pc : Anf.Pipeline.PostCert := { baseSize, shrink := p, steps := s5.reverse }
  if Anf.Pipeline.checkPostCert pc then (pc, P5) else ({ baseSize, shrink := p, steps := [] }, Q8)

private def takePostLargeLitRound (p : Anf.Shrink.Params) (P : Anf.Program) (r : Anf.Inline.Round)
    (backCap : Nat := Anf.maxBackWork) : Option (Anf.Inline.Round × Anf.Program) :=
  if r.isEmpty || !Anf.Inline.checkCert r then none
  else
    let tryOne (sub : Anf.Inline.Round) : Option Anf.Program :=
      if sub.isEmpty || !Anf.Inline.checkCert sub then none
      else (Anf.Pipeline.PostStep.run p (.inline sub) P backCap).toOption
    match tryOne r with
    | some P3 => some (r, P3)
    | none =>
      let ctx := SingleCallerCtx.ofProgram P
      let good := (parMap r.toArray fun e =>
        if ctx.postInlineOk P backCap e then some e else none).toList.filterMap id
      match tryOne good with
      | some P3 => some (good, P3)
      | none => binarySearchPrefix good tryOne

private def lamArity : Lam.Term → Nat
  | .lam _ _ b => 1 + lamArity b
  | .tick b => lamArity b
  | _ => 0

/-- Heuristic for skipping the default ANF pipeline schedule on large
programs with multi-constructor `.recStar` recursors (such as `Expr.rec` in
`CoreFinal` / `checkDeclsTrieFinal`), where default scheduling spends minutes
grinding through 49 rounds before failing `defun.budget`. -/
def shouldPreferDictSpec (L : Lam.Program) : Bool :=
  L.globals.size ≥ 256 &&
  L.globalList.any fun (_, gl) =>
    isRawRecStarKey gl.key && lamArity gl.body ≥ 6

private def reachFrom (P : Anf.Program) (roots : List Anf.GlobalId) : Src.NatMap Unit :=
  let total := P.globalList.foldl (fun n (_, gd) => n + gd.body.refs.length) 0
  Anf.Prune.reach P (P.size + total + roots.length + 1) roots .leaf

/-- Whether any global of `P` is reachable from both `P.roots.take nUser` and
`P.roots.drop nUser`. -/
def hasSharedRootGlobals (P : Anf.Program) (nUser : Nat) : Bool :=
  if nUser == 0 || nUser ≥ P.roots.length then false
  else
    let userReach := reachFrom P (P.roots.take nUser)
    let libReach := reachFrom P (P.roots.drop nUser)
    P.globalList.any fun (g, _) => userReach.contains g && libReach.contains g

private def produceSubsetShrink (B : Anf.Shrink.Budgets) (P : Anf.Program)
    (subset : Anf.GlobalId → Bool) :
    Anf.Shrink.Cert × Anf.Program × Anf.Walk.Fires :=
  let keyed := (P.globalList.filter (fun (g, _) => subset g)).toArray.map fun (g, gd) =>
    (g, gd, gd.body.nodesUpTo 16385)
  let ranked :=
    (keyed.qsort fun (g1, _, s1) (g2, _, s2) =>
      if s1 != s2 then s1 < s2 else g1 < g2).map fun (g, gd, _) => (g, gd)
  let (shrunkMap, roundMap, totalFires) := runShrinkParallel P B 0 ranked
  let globals' := Src.NatMap.ofList (P.globalList.map fun (g, gd) => (g, shrunkMap.getD g gd))
  let P' := { P with globals := globals' }
  let cert := (List.range P.size).map fun g => roundMap.getD g 0
  (cert, P', totalFires)

private def subsetShrinkFixpoint (B : Anf.Pipeline.Budgets) (reserve : Nat)
    (subset : Anf.GlobalId → Bool) :
    Nat → Anf.Program → Array Anf.Pipeline.Step → Array (String × Anf.Program) →
      Anf.Walk.Fires → (cap : Nat := Anf.maxBackWork) →
      Anf.Program × Array Anf.Pipeline.Step × Array (String × Anf.Program) × Anf.Walk.Fires
  | 0, P, steps, stages, fires, _ => (P, steps, stages, fires)
  | fuel + 1, P, steps, stages, fires, cap =>
    if steps.size + reserve > Anf.Pipeline.maxSteps then (P, steps, stages, fires)
    else
      let (c, P2, f) := produceSubsetShrink B.shrink P subset
      if c.all (· == 0) then (P, steps, stages, fires)
      else
        match Anf.Pipeline.checkGlobalNodes P2 cap with
        | .error _ => (P, steps, stages, fires)
        | .ok P2 =>
          subsetShrinkFixpoint B reserve subset fuel P2 (steps.push (.shrink c))
            (stages.push ("P2", P2)) (fires.add f) cap

/-- Separate self-recursive helpers shared between `P.roots.take nUser` (program roots) and
`P.roots.drop nUser` (library roots, e.g. `List.replicate` shared between user `Array.replicate`
and `IxMP.Mpn.NttMul`) before P8 (`Anf.defun`) via standard `Step.specialize` (P4).

Inlining cannot separate a recursive callee, yet keeping a polymorphic recursive helper shared
both violates `Cfg.Rc.NatCells.librarySharing` and lets user callers with non-limb element
types poison `NatLib`'s packed 64-bit limb array shapes. Specializing the shared recursive
helper on its fixed parameters (`fixedMask`) for callers on one side only (preferring
library-only callers) gives that side a dedicated self-recursive specialization while leaving
the other side on the original global. -/
private def separateSharedRecPreP8 (B : Anf.Pipeline.Budgets) (nUser : Nat)
    (backCap : Nat) (P0 : Anf.Program) (steps0 : Array Anf.Pipeline.Step)
    (stages0 : Array (String × Anf.Program)) (fires0 : Anf.Walk.Fires) :
    Anf.Program × Array Anf.Pipeline.Step × Array (String × Anf.Program) × Anf.Walk.Fires := Id.run do
  if nUser == 0 || nUser ≥ P0.roots.length then
    return (P0, steps0, stages0, fires0)
  let mut P := P0
  let mut steps := steps0
  let mut stages := stages0
  let mut fires := fires0
  for round in [0:4] do
    if steps.size + 1 > Anf.Pipeline.maxSteps then break
    let userReach := reachFrom P (P.roots.take nUser)
    let libReach := reachFrom P (P.roots.drop nUser)
    let directRecs := Anf.Inline.directRecursive P
    let sharedRecs : List (Anf.GlobalId × Anf.GDef) :=
      P.globalList.filter fun (g, gd) =>
        userReach.contains g && libReach.contains g &&
          directRecs.contains g && !P.roots.contains g &&
          gd.ps.length ≤ Anf.Specialize.maxCertMask
    if sharedRecs.isEmpty then break
    let sharedRecSet : Src.NatSet :=
      sharedRecs.foldl (init := .leaf) fun s (g, _) => s.insert g
    -- If a small non-recursive shared wrapper (e.g. `Array.replicate`) sits between library-only
    -- callers and a shared recursive callee, inline it into library-only callers first so the
    -- direct constant arguments are visible to `Step.specialize`.
    let mut inlinedBridge := false
    if steps.size + 2 ≤ Anf.Pipeline.maxSteps then
      let bridges : Src.NatSet :=
        P.globalList.foldl (init := .leaf) fun s (h, hgd) =>
          if userReach.contains h && libReach.contains h &&
              !directRecs.contains h && !P.roots.contains h &&
              !Anf.Inline.isNoInlineKey B.inline.noInline hgd.key &&
              !Anf.Inline.hasDirectWrittenContract hgd &&
              hgd.body.nodesLe 256 && hgd.body.sites.any sharedRecSet.contains then
            s.insert h
          else s
      if bridges.size > 0 then
        let rBridge : Anf.Inline.Round :=
          P.globalList.filterMap fun (f, fgd) =>
            if !libReach.contains f || userReach.contains f then none
            else
              let cs := (fgd.body.sites.foldl
                (init := ((.leaf : Src.NatSet), ([] : List Anf.GlobalId)))
                fun (seen, acc) h =>
                  if h != f && bridges.contains h && !seen.contains h then
                    match P.global? h with
                    | some hgd =>
                      if Anf.Inline.inlineAllowedFor B.inline fgd.key hgd.key then
                        (Src.NatSet.insert seen h, h :: acc)
                      else (seen, acc)
                    | none => (seen, acc)
                  else (seen, acc)).2.reverse.take Anf.Inline.maxCertCallees
              if cs.isEmpty then none else some (f, cs)
        if !rBridge.isEmpty then
          if let some (r', P3) := takeRoundSmart B P rBridge backCap then
            let touchedKeys : Std.HashSet String :=
              r'.foldl (init := {}) fun s (f, _) =>
                match P.global? f with
                | some gd => s.insert (gkeyTag gd.key)
                | none => s
            P := P3
            steps := steps.push (.inline r'); stages := stages.push ("P3", P)
            let isTouched (g : Anf.GlobalId) : Bool :=
              match P.global? g with
              | some gd => touchedKeys.contains (gkeyTag gd.key)
              | none => false
            (P, steps, stages, fires) :=
              subsetShrinkFixpoint B 2 isTouched 2 P steps stages fires backCap
            inlinedBridge := true
    if inlinedBridge then continue
    let countSharedRec (Q : Anf.Program) : Nat :=
      let uR := reachFrom Q (Q.roots.take nUser)
      let lR := reachFrom Q (Q.roots.drop nUser)
      let dr := Anf.Inline.directRecursive Q
      Q.globalList.countP fun (g', _) =>
        uR.contains g' && lR.contains g' && dr.contains g' && !Q.roots.contains g'
    let beforeCnt := sharedRecs.length
    let mut separated : Option (Anf.Specialize.Cert × Anf.Program) := none
    for (g, gd) in sharedRecs do
      if separated.isSome then break
      let fm := Anf.Specialize.fixedMask g gd
      if !fm.any id then continue
      let singleBitMasks : List (List Bool) :=
        if fm.countP id ≤ 1 then []
        else (List.range fm.length).filterMap fun i =>
          if fm.getD i false then some ((List.range fm.length).map (· == i)) else none
      let maskCands : List (List Bool) := fm :: singleBitMasks
      let libCallers : List Anf.GlobalId :=
        P.globalList.filterMap fun (f, fgd) =>
          if libReach.contains f && !userReach.contains f && f != g && fgd.body.sites.contains g then
            some f
          else none
      let userCallers : List Anf.GlobalId :=
        P.globalList.filterMap fun (f, fgd) =>
          if userReach.contains f && !libReach.contains f && f != g && fgd.body.sites.contains g then
            some f
          else none
      let sideCands : List (List Anf.GlobalId) :=
        [libCallers, userCallers].filter fun cs =>
          !cs.isEmpty && cs.length ≤ Anf.Specialize.maxCertDecisions
      for callers in sideCands do
        if separated.isSome then break
        for mask in maskCands do
          if separated.isSome then break
          let sc : Anf.Specialize.Cert :=
            { inv := 100 + steps.size + round
              decisions := callers.map fun f => { caller := f, callee := g, mask } }
          match takeSpecStep B.shrink.params P sc backCap with
          | some (sc', P4) =>
            if sc'.decisions.length ≤ Anf.Specialize.maxCertDecisions &&
                countSharedRec P4 < beforeCnt then
              separated := some (sc', P4)
          | none => pure ()
    match separated with
    | some (sc', P4) =>
      P := P4
      steps := steps.push (.specialize sc'); stages := stages.push ("P4", P)
    | none => break
  return (P, steps, stages, fires)

/-- Dictionary- and recursor-specializing ANF certificate producer. Emits a
standard `Anf.Pipeline.Trace` whose `cert` is replayed by unmodified
`Anf.Pipeline.run`. -/
def produce (B0 : Anf.Pipeline.Budgets) (L : Lam.Program)
    (backCap : Nat := Anf.maxBackWork)
    (forceInlineCIds : Src.NatSet := .leaf)
    (splitUserRoots? : Option Nat := none)
    (postCap : Nat := backCap) :
    Except String Anf.Pipeline.Trace := do
  let B : Anf.Pipeline.Budgets :=
    { B0 with shrink := { B0.shrink with params := preShrinkParams } }
  let postShrinkParams : Anf.Shrink.Params := preShrinkParams
  let Bpost : Anf.Pipeline.Budgets :=
    { B0 with shrink := { B0.shrink with params := postShrinkParams } }
  let p0 ← Anf.Pipeline.checkLamNodes L >>= Anf.convert
  let p1 ← Anf.Pipeline.checkGlobalNodes p0 backCap
  let mut P := p1
  let mut steps : Array Anf.Pipeline.Step := #[]
  let mut stages : Array (String × Anf.Program) := #[("P1", p1)]
  let mut fires : Anf.Walk.Fires := {}
  let mut cleanKeys : Std.HashSet (List Nat) := {}
  let (c, P2, f, ck0) := produceLiveShrink B.shrink P 5000 cleanKeys
  P ← Anf.Pipeline.checkGlobalNodes P2 backCap
  fires := fires.add f
  cleanKeys := ck0
  steps := steps.push (.shrink c); stages := stages.push ("P2", P)
  P := Anf.Prune.run P
  steps := steps.push .prune; stages := stages.push ("prune", P)
  let applyShrink (reserve maxRounds : Nat) (P0 : Anf.Program) (steps0 : Array Anf.Pipeline.Step)
      (stages0 : Array (String × Anf.Program)) (fires0 : Anf.Walk.Fires)
      (ck : Std.HashSet (List Nat)) :
      Anf.Program × Array Anf.Pipeline.Step × Array (String × Anf.Program) × Anf.Walk.Fires ×
        Std.HashSet (List Nat) :=
    liveShrinkFixpoint B reserve maxRounds P0 steps0 stages0 fires0 ck backCap 5000
  let isTight (Q : Anf.Program) : Bool := Anf.backWork Q * 2 > backCap
  let mut triedRecStars : Std.HashSet (String × String) := {}
  let live0 := liveGlobals P
  if !liveFirstOrder P live0 && steps.size + 5 ≤ Anf.Pipeline.maxSteps then
    let rr := produceRecStarInlineRound B.inline P live0 triedRecStars 8192
    if let some (r', P3) := takeRoundSmart B P rr backCap then
      triedRecStars := recordTriedRecStars P r' triedRecStars
      cleanKeys := invalidateInlineCallers P r' cleanKeys
      steps := steps.push (.inline r'); stages := stages.push ("P3", P3)
      (P, steps, stages, fires, cleanKeys) := applyShrink 4 1 P3 steps stages fires cleanKeys
  for _ in [0:2] do
    if steps.size + 5 > Anf.Pipeline.maxSteps then break
    let live := liveGlobals P
    if liveFirstOrder P live then break
    let ctx := PhaseCtx.buildFromLive P live
    let rw := produceWrapperAndCafInlineRound B.inline P ctx (tightBW := isTight P)
    let some (r', P3) := takeRoundSmart B P rw backCap | break
    cleanKeys := invalidateInlineCallers P r' cleanKeys
    steps := steps.push (.inline r'); stages := stages.push ("P3", P3)
    (P, steps, stages, fires, cleanKeys) := applyShrink 4 1 P3 steps stages fires cleanKeys
  for phase in [0:20] do
    if steps.size + 7 > Anf.Pipeline.maxSteps then break
    let live := liveGlobals P
    if liveFirstOrder P live then break
    let mut ctx := PhaseCtx.buildFromLive P live
    let mut madeProgress := false
    let sc := produceDictSpecCert B.spec B.inline.noInline phase P ctx
    if let some (sc', P4) := takeSpecStep B.shrink.params P sc backCap then
      cleanKeys := invalidateSpecCallers P sc' cleanKeys
      P := P4
      steps := steps.push (.specialize sc'); stages := stages.push ("P4", P)
      madeProgress := true
      if steps.size + 5 ≤ Anf.Pipeline.maxSteps then
        let live' := liveGlobals P
        if liveFirstOrder P live' then
          ctx := { ctx with live := live', hasAnyHO := false }
        else
          ctx := PhaseCtx.buildFromLive P live'
    let mut rAll : Anf.Inline.Round := []
    let mut rAllHoRej : Bool := false
    if ctx.hasAnyHO && steps.size + 5 ≤ Anf.Pipeline.maxSteps then
      let tight := isTight P
      let hoCap := if tight then 2500 else 5000
      let rr := produceRecStarInlineRound B.inline P ctx.live triedRecStars 8192
      let ru := produceKnownConRecUnrollRound B.inline P ctx 512
      let rc := produceClosureConsumerRound B.inline P ctx (if tight then 512 else 1024) (tightBW := tight)
      let rs := produceSafeInlineRound B.inline P ctx 512 forceInlineCIds (if tight then 512 else 2048) (tightBW := tight)
      rAll := mergeRounds rr (mergeRounds ru (mergeRounds rc rs))
      let (rRes, rHoRej) := takeRoundSmartInfo B P rAll backCap hoCap
      if let some (r', P3) := rRes then
        triedRecStars := recordTriedRecStars P r' triedRecStars
        cleanKeys := invalidateInlineCallers P r' cleanKeys
        P := P3
        steps := steps.push (.inline r'); stages := stages.push ("P3", P)
        madeProgress := true
      else
        rAllHoRej := rHoRej
    if madeProgress then
      (P, steps, stages, fires, cleanKeys) := applyShrink 4 1 P steps stages fires cleanKeys
    else
      if ctx.hasAnyHO && steps.size + 6 ≤ Anf.Pipeline.maxSteps then
        let rw := produceSafeInlineRound B.inline P ctx 1024 forceInlineCIds (tightBW := isTight P)
        let (res1, rej1) :=
          if rw.isEmpty then (none, false)
          else if rw == rAll then (none, rAllHoRej)
          else takeRoundSmartInfo B P rw backCap 5000
        let fallback : Option (Anf.Inline.Round × Anf.Program) :=
          match res1 with
          | some r => some r
          | none =>
            let rClosureRaw := (Anf.Inline.produceClosureRound B.inline P).filter fun (f, _) =>
              ctx.live.contains f
            let rClosure := rClosureRaw.filterMap fun (f, cs) =>
              let cs' := cs.filter fun g =>
                ctx.hoMap.getD g false || ctx.dictBuilderMap.getD g false
              if cs'.isEmpty then none else some (f, cs')
            let (res2, rej2) :=
              if rClosure.isEmpty then (none, false)
              else if rClosure == rAll then (none, rAllHoRej)
              else if rClosure == rw then (none, false)
              else takeRoundSmartInfo B P rClosure backCap 5000
            match res2 with
            | some r => some r
            | none =>
              let tryRw0 :=
                if rej1 && !rw.isEmpty then (takeRoundSmartInfo B P rw backCap 0).1 else none
              tryRw0.orElse fun _ =>
              let tryRc0 :=
                if rej2 && !rClosure.isEmpty then (takeRoundSmartInfo B P rClosure backCap 0).1 else none
              tryRc0.orElse fun _ =>
              if rClosureRaw.isEmpty || rClosureRaw == rClosure || rClosureRaw == rw then none
              else if rClosureRaw == rAll then
                if rAllHoRej then (takeRoundSmartInfo B P rClosureRaw backCap 0).1 else none
              else
                let (res3, rej3) := takeRoundSmartInfo B P rClosureRaw backCap 5000
                match res3 with
                | some r => some r
                | none =>
                  if rej3 then (takeRoundSmartInfo B P rClosureRaw backCap 0).1 else none
        if let some (r', P3) := fallback then
          cleanKeys := invalidateInlineCallers P r' cleanKeys
          steps := steps.push (.inline r'); stages := stages.push ("P3", P3)
          (P, steps, stages, fires, cleanKeys) := applyShrink 5 1 P3 steps stages fires cleanKeys
        else
          break
      else
        break
  let extraStep : Nat := if splitUserRoots?.isSome then 1 else 0
  if steps.size + 4 + extraStep ≤ Anf.Pipeline.maxSteps then
    (P, steps, stages, fires, cleanKeys) :=
      liveShrinkFixpoint B (4 + extraStep) 2 P steps stages fires cleanKeys backCap
  if steps.size + 3 + extraStep ≤ Anf.Pipeline.maxSteps then
    let rl := produceLargeLitInlineRound B.inline P
    if !rl.isEmpty then
      if let some (r', P3) := takeLargeLitRound B.shrink.params P rl backCap then
        cleanKeys := invalidateInlineCallers P r' cleanKeys
        P := P3
        steps := steps.push (.inline r'); stages := stages.push ("P3", P)
  if steps.size + 2 + extraStep ≤ Anf.Pipeline.maxSteps then
    (P, steps, stages, fires, cleanKeys) :=
      liveShrinkFixpoint B (2 + extraStep) 4 P steps stages fires cleanKeys backCap
  let mut didFinalPrune := false
  if steps.size + 1 + extraStep ≤ Anf.Pipeline.maxSteps then
    P := Anf.Prune.run P
    steps := steps.push .prune; stages := stages.push ("prune", P)
    didFinalPrune := true
  if let some nUser := splitUserRoots? then
    let stepsBefore := steps.size
    (P, steps, stages, fires) := separateSharedRecPreP8 B nUser backCap P steps stages fires
    if !didFinalPrune && steps.size == stepsBefore && steps.size + 1 ≤ Anf.Pipeline.maxSteps then
      P := Anf.Prune.run P
      steps := steps.push .prune; stages := stages.push ("prune", P)
  let (post, postOut) : Option Anf.Pipeline.PostCert × Option Anf.Program :=
    if Anf.firstOrder P then (none, none)
    else match Anf.defun P postCap with
      | .ok Q8 =>
        let (pc0, Qout0) :=
          producePostFast Bpost.shrink
          P.size Q8 (Anf.Inline.expandNoInline B.inline Q8) postCap
        let (pc, Qout) :=
          if pc0.steps.length + 3 ≤ Anf.Pipeline.maxPostSteps then
            let rl := produceLargeLitInlineRound B.inline Qout0
            match takePostLargeLitRound Bpost.shrink.params Qout0 rl postCap with
            | none => (pc0, Qout0)
            | some (r', Q1) =>
              let (steps1, Q2) : List Anf.Pipeline.PostStep × Anf.Program :=
                match produceShrinkAll Bpost.shrink Q1 with
                | .ok (c, _) =>
                  if c.any (· > 0) && c.length ≤ Q1.size && Anf.Shrink.checkCert c then
                    match Anf.Pipeline.PostStep.run Bpost.shrink.params (.shrink c) Q1 postCap with
                    | .ok Qs' => ([.inline r', .shrink c], Qs')
                    | .error _ => ([.inline r'], Q1)
                  else ([.inline r'], Q1)
                | .error _ => ([.inline r'], Q1)
              let Q3 := Anf.Prune.run Q2
              let extra : List Anf.Pipeline.PostStep :=
                if Q3.size < Q2.size then steps1 ++ [.prune] else steps1
              let pc1 : Anf.Pipeline.PostCert := { pc0 with steps := pc0.steps ++ extra }
              if Anf.Pipeline.checkPostCert pc1 then
                (pc1, if Q3.size < Q2.size then Q3 else Q2)
              else (pc0, Qout0)
          else (pc0, Qout0)
        (some pc, some Qout)
      | .error _ => (none, none)
  return { cert := { shrink := B.shrink.params, steps := steps.toList, post }
           stages := stages.toList, fires, postOut }

/-- Separate functions shared between `P.roots.take nUser` (program roots) and
`P.roots.drop nUser` (library roots, e.g. `--nat-cells` `BigNat` entries) by appending
standard `Step.inline` + `Step.shrink` + `Step.prune` steps to an already first-order
`Anf.Pipeline.Trace`, and shrinking library globals to fixpoint so `Anf.Walk.succBle` and
constant folding finish cleanly inside the library. If `cert.post.isSome` or `nUser` is out
of range, returns `tr` unchanged. -/
def separateRootGroups (B0 : Anf.Pipeline.Budgets) (tr : Anf.Pipeline.Trace) (nUser : Nat)
    (backCap : Nat := Anf.maxBackWork) : Anf.Pipeline.Trace := Id.run do
  if tr.cert.post.isSome then return tr
  let some (_, P0) := tr.stages.getLast? | return tr
  if nUser == 0 || nUser ≥ P0.roots.length then return tr
  let B : Anf.Pipeline.Budgets :=
    { B0 with shrink := { B0.shrink with params := tr.cert.shrink } }
  let mut P := P0
  let mut steps := tr.cert.steps.toArray
  let mut stages := tr.stages.toArray
  let mut fires := tr.fires
  let mut anyChange := false
  let mkRound (P : Anf.Program) (pickCaller : Anf.GlobalId → Bool)
      (pickCallee : Anf.GlobalId → Bool) : Anf.Inline.Round :=
    P.globalList.filterMap fun (f, gd) =>
      if !pickCaller f then none
      else
        let sites : Std.HashSet Anf.GlobalId := gd.body.sites.foldl (·.insert ·) {}
        let refs := (gd.body.refs.foldl
          (init := (({} : Std.HashSet Anf.GlobalId), ([] : List Anf.GlobalId)))
          fun (seen, acc) g => if seen.contains g then (seen, acc) else (seen.insert g, g :: acc)).2.reverse
        let cs := refs.filter fun g =>
          g != f && pickCallee g && (match P.global? g with
            | some gd' =>
              Anf.Inline.inlineAllowedFor B.inline gd.key gd'.key &&
              (gd'.ps.isEmpty || sites.contains g)
            | none => false)
        if cs.isEmpty then none else some (f, cs.take Anf.Inline.maxCertCallees)
  -- Phase 1 & 2: separate shared non-recursive helpers between program and library roots,
  -- one smallest shared callee at a time so each inline + shrink cycle completes (e.g.
  -- folding `succBle` after inlining `Nat.decLe`) without spiking `backWork` across multiple
  -- high-frequency helpers simultaneously.
  for _ in [0:12] do
    if steps.size + 3 > Anf.Pipeline.maxSteps then break
    let userReach := reachFrom P (P.roots.take nUser)
    let libReach := reachFrom P (P.roots.drop nUser)
    let recs := Anf.Inline.recursive P
    let sharedCands : List (Anf.GlobalId × Nat) :=
      P.globalList.filterMap fun (g, gd) =>
        if userReach.contains g && libReach.contains g &&
            !recs.contains g &&
            !P.roots.contains g &&
            !Anf.Inline.isNoInlineKey B.inline.noInline gd.key &&
            !Anf.Inline.hasDirectWrittenContract gd &&
            gd.body.nodesLe 1024 then
          some (g, gd.body.nodesUpTo 1025)
        else none
    if sharedCands.isEmpty then break
    let ordered := (sharedCands.toArray.qsort fun a b =>
      if a.2 != b.2 then a.2 < b.2 else a.1 < b.1).toList
    let sideCount (g : Anf.GlobalId) (sideReach otherReach : Src.NatMap Unit) : Nat :=
      P.globalList.foldl (init := 0) fun acc (f, gd) =>
        if sideReach.contains f && !otherReach.contains f then
          acc + gd.body.sites.count g
        else acc
    let mut picked : Option (Anf.Inline.Round × Anf.Program) := none
    for (g, gNodes) in ordered do
      let lc := sideCount g libReach userReach
      let uc := sideCount g userReach libReach
      let preferLib :=
        if lc == 0 then false
        else if gNodes ≤ 64 || uc == 0 then true
        else lc ≤ uc
      let rLib := mkRound P (fun f => libReach.contains f && !userReach.contains f) (· == g)
      let rUser := mkRound P (fun f => userReach.contains f && !libReach.contains f) (· == g)
      let (r1, r2) := if preferLib then (rLib, rUser) else (rUser, rLib)
      picked :=
        (takeRoundSmart B P r1 backCap).orElse fun _ =>
          takeRoundSmart B P r2 backCap
      if picked.isSome then break
    let some (r', P3) := picked | break
    let touchedKeys : Std.HashSet String :=
      r'.foldl (init := {}) fun s (f, _) =>
        match P.global? f with
        | some gd => s.insert (gkeyTag gd.key)
        | none => s
    anyChange := true
    P := P3
    steps := steps.push (.inline r'); stages := stages.push ("P3", P)
    let isTouched (g : Anf.GlobalId) : Bool :=
      match P.global? g with
      | some gd => touchedKeys.contains (gkeyTag gd.key)
      | none => false
    (P, steps, stages, fires) := subsetShrinkFixpoint B 2 isTouched 4 P steps stages fires backCap
  -- Phase 2a: separate any remaining shared self-recursive helpers (e.g. `List.replicate`)
  -- via one-sided `Step.specialize` before library wrapper cleanup.
  let stepsBeforeRec := steps.size
  (P, steps, stages, fires) := separateSharedRecPreP8 B nUser backCap P steps stages fires
  if steps.size > stepsBeforeRec then anyChange := true
  -- Phase 2b: inline tiny library-side primitive wrappers (e.g. specialized `HPow.hPow`
  -- wrappers around `natPow`) before `FirOpt`, so `Anf.Walk` constant-folds or eliminates
  -- dead `natPow 2 64` bindings inside library functions.
  for _ in [0:3] do
    if steps.size + 3 > Anf.Pipeline.maxSteps then break
    let libReach := reachFrom P (P.roots.drop nUser)
    let recs := Anf.Inline.recursive P
    let tinyLibWraps : Src.NatSet :=
      P.globalList.foldl (init := .leaf) fun s (g, gd) =>
        if libReach.contains g &&
            !recs.contains g &&
            !P.roots.contains g &&
            !Anf.Inline.isNoInlineKey B.inline.noInline gd.key &&
            !Anf.Inline.hasDirectWrittenContract gd &&
            gd.body.nodesLe 24 then
          Src.NatSet.insert s g
        else s
    let rLibWrap := mkRound P libReach.contains tinyLibWraps.contains
    if rLibWrap.isEmpty then break
    let some (r', P3) := takeRoundSmart B P rLibWrap backCap | break
    let touchedKeys : Std.HashSet String :=
      r'.foldl (init := {}) fun s (f, _) =>
        match P.global? f with
        | some gd => s.insert (gkeyTag gd.key)
        | none => s
    anyChange := true
    P := P3
    steps := steps.push (.inline r'); stages := stages.push ("P3", P)
    let isTouched (g : Anf.GlobalId) : Bool :=
      match P.global? g with
      | some gd => touchedKeys.contains (gkeyTag gd.key)
      | none => false
    (P, steps, stages, fires) := subsetShrinkFixpoint B 2 isTouched 4 P steps stages fires backCap
  -- Phase 3: shrink any remaining un-shrunk library globals to fixpoint (completing constant
  -- folding such as `natPow 2 64` and `succBle` dead-code cleanup inside the library).
  let libReachFinal := reachFrom P (P.roots.drop nUser)
  let stepsBefore3 := steps.size
  (P, steps, stages, fires) := subsetShrinkFixpoint B 2 (fun g => libReachFinal.contains g) 4 P steps stages fires backCap
  if steps.size > stepsBefore3 then anyChange := true
  if !anyChange then return tr
  if steps.size + 1 ≤ Anf.Pipeline.maxSteps then
    let Pp := Anf.Prune.run P
    if Pp.size < P.size then
      P := Pp
      steps := steps.push .prune; stages := stages.push ("prune", P)
  return { tr with cert := { tr.cert with steps := steps.toList }, stages := stages.toList, fires }

/-- `separateRootGroups` for a trace whose middle end ends in closure conversion
(`cert.post = some pc` with the producer's post-P8 program `postOut = some Q`), where
`separateRootGroups` itself does nothing: helpers shared between the program roots
(`Q.roots.take nUser`) and the library roots (`Q.roots.drop nUser`) are separated on the
post-P8 program, where defunctionalization has turned dictionary and closure arguments into
direct calls. Each round inlines the smallest shared non-recursive helper into the callers of
one side (the side with fewer callers first), shrinks, and prunes, appending standard
`PostStep.inline` / `PostStep.shrink` / `PostStep.prune` steps to `pc` (replayed by
`Anf.Pipeline.runPost`). Untrusted: `tr` comes back unchanged unless the extended certificate
passes `checkPostCert` and its program is first-order and within `checkGlobalNodes`. -/
def separateRootGroupsPost (B0 : Anf.Pipeline.Budgets) (tr : Anf.Pipeline.Trace) (nUser : Nat)
    (backCap : Nat := Anf.maxBackWork) : Anf.Pipeline.Trace := Id.run do
  let some pc := tr.cert.post | return tr
  let some Q0 := tr.postOut | return tr
  if nUser == 0 || nUser ≥ Q0.roots.length then return tr
  let p := pc.shrink
  let shrinkB : Anf.Shrink.Budgets := { B0.shrink with params := p }
  let noInline := Anf.Inline.expandNoInline B0.inline Q0
  let inlineB : Anf.Inline.Budgets := { B0.inline with noInline }
  let mut Q := Q0
  let mut steps := pc.steps.toArray
  let mut anyChange := false
  let shrinkSubsetPost (Q : Anf.Program) (steps : Array Anf.Pipeline.PostStep)
      (subset : Anf.GlobalId → Bool) (maxRounds : Nat) (reserve : Nat) :
      Anf.Program × Array Anf.Pipeline.PostStep × Bool := Id.run do
    let mut cur := Q
    let mut st := steps
    let mut changed := false
    for _ in [0:maxRounds] do
      if st.size + reserve > Anf.Pipeline.maxPostSteps then break
      let (c, _, _) := produceSubsetShrink shrinkB cur subset
      if c.all (· == 0) || c.length > cur.size || !Anf.Shrink.checkCert c then break
      match Anf.Pipeline.PostStep.run p (.shrink c) cur backCap with
      | .ok Q' =>
        cur := Q'
        st := st.push (.shrink c)
        changed := true
      | .error _ => break
    return (cur, st, changed)
  let mkLibBatchRound (cur : Anf.Program) (pickCaller : Anf.GlobalId → Bool)
      (cands : Src.NatSet) : Anf.Inline.Round :=
    cur.globalList.filterMap fun (f, gd) =>
      if !pickCaller f || Anf.Walk.isDispatchKey gd.key then none
      else
        let sites : Std.HashSet Anf.GlobalId := gd.body.sites.foldl (·.insert ·) {}
        let refs := (gd.body.refs.foldl
          (init := (({} : Std.HashSet Anf.GlobalId), ([] : List Anf.GlobalId)))
          fun (seen, acc) g => if seen.contains g then (seen, acc) else (seen.insert g, g :: acc)).2.reverse
        let cs := refs.filter fun g =>
          g != f && cands.contains g && (match cur.global? g with
            | some gd' =>
              Anf.Inline.inlineAllowedFor inlineB gd.key gd'.key &&
              (gd'.ps.isEmpty || sites.contains g)
            | none => false)
        if cs.isEmpty then none else some (f, cs.take Anf.Inline.maxCertCallees)
  -- Phase 0a (post-P8): collapse small non-directly-recursive library-reachable dispatcher bridges
  -- (both shared and library-only wrappers like `instPowNat` / `instHPow` that call `.dispatch _`)
  -- into library-only callers in batched rounds before separating shared helpers. Severing these
  -- bridges first drops all user-side functions pulled in by mega-dispatchers out of `libReach`
  -- without burning post-P8 step budget or bloating user code.
  let collapseDispBridges (Q : Anf.Program) (steps : Array Anf.Pipeline.PostStep) (anyChange : Bool) :
      Anf.Program × Array Anf.Pipeline.PostStep × Bool := Id.run do
    let mut cur := Q
    let mut st := steps
    let mut changed := anyChange
    for _ in [0:6] do
      if st.size + 4 > Anf.Pipeline.maxPostSteps then break
      let userReach := reachFrom cur (cur.roots.take nUser)
      let libReach := reachFrom cur (cur.roots.drop nUser)
      let recs := Anf.Inline.directRecursive cur
      let mut dispSet : Src.NatSet :=
        cur.globalList.foldl (init := .leaf) fun s (g, gd) =>
          if libReach.contains g && Anf.Walk.isDispatchKey gd.key then s.insert g else s
      if dispSet.size == 0 then break
      for _ in [0:4] do
        let prev := dispSet.size
        dispSet := cur.globalList.foldl (init := dispSet) fun s (g, gd) =>
          if libReach.contains g && !s.contains g && !recs.contains g && !cur.roots.contains g &&
              !Anf.Inline.isNoInlineKey noInline gd.key && !Anf.Inline.hasDirectWrittenContract gd &&
              gd.body.nodesLe 128 && gd.body.refs.any s.contains then
            s.insert g
          else s
        if dispSet.size == prev then break
      let bridges : Src.NatSet :=
        cur.globalList.foldl (init := .leaf) fun s (g, gd) =>
          if dispSet.contains g && !Anf.Walk.isDispatchKey gd.key then s.insert g else s
      if bridges.size == 0 then break
      let rBatch := mkLibBatchRound cur (fun f => libReach.contains f && !userReach.contains f) bridges
      let some (rApplied, Q3) := takePostLargeLitRound p cur rBatch backCap | break
      let touched : Src.NatSet := rApplied.foldl (init := .leaf) fun s (f, _) => s.insert f
      changed := true
      st := st.push (.inline rApplied)
      cur := Q3
      let (Q', st', _) := shrinkSubsetPost cur st touched.contains 2 4
      cur := Q'
      st := st'
    return (cur, st, changed)
  -- Phase 0b (post-P8): batch-inline small (`≤ 64` nodes) non-directly-recursive shared helpers
  -- (e.g. `Nat.decLe`, `Bool.decEq`, `Nat.decEq`, `BitVec.decEq`, primitive wrappers) into
  -- library-only callers so separating common helpers takes ~2 steps instead of 2 steps per helper.
  let separateSmallSharedBatch (Q : Anf.Program) (steps : Array Anf.Pipeline.PostStep) (anyChange : Bool) :
      Anf.Program × Array Anf.Pipeline.PostStep × Bool := Id.run do
    let mut cur := Q
    let mut st := steps
    let mut changed := anyChange
    for _ in [0:4] do
      if st.size + 4 > Anf.Pipeline.maxPostSteps then break
      let userReach := reachFrom cur (cur.roots.take nUser)
      let libReach := reachFrom cur (cur.roots.drop nUser)
      let recs := Anf.Inline.directRecursive cur
      let smallShared : Src.NatSet :=
        cur.globalList.foldl (init := .leaf) fun s (g, gd) =>
          if userReach.contains g && libReach.contains g && !recs.contains g &&
              !cur.roots.contains g && !Anf.Walk.isDispatchKey gd.key &&
              !Anf.Inline.isNoInlineKey noInline gd.key &&
              !Anf.Inline.hasDirectWrittenContract gd && gd.body.nodesLe 64 then
            s.insert g
          else s
      if smallShared.size == 0 then break
      let rBatch := mkLibBatchRound cur (fun f => libReach.contains f && !userReach.contains f) smallShared
      let some (rApplied, Q3) := takePostLargeLitRound p cur rBatch backCap | break
      let touched : Src.NatSet := rApplied.foldl (init := .leaf) fun s (f, _) => s.insert f
      changed := true
      st := st.push (.inline rApplied)
      cur := Q3
      let (Q', st', _) := shrinkSubsetPost cur st touched.contains 2 4
      cur := Q'
      st := st'
    return (cur, st, changed)
  let separateShared (Q : Anf.Program) (steps : Array Anf.Pipeline.PostStep) (anyChange : Bool) :
      Anf.Program × Array Anf.Pipeline.PostStep × Bool := Id.run do
    let mut cur := Q
    let mut st := steps
    let mut changed := anyChange
    for _ in [0:24] do
      if st.size + 4 > Anf.Pipeline.maxPostSteps then break
      let userReach := reachFrom cur (cur.roots.take nUser)
      let libReach := reachFrom cur (cur.roots.drop nUser)
      let recs := Anf.Inline.directRecursive cur
      let callsDisp (g : Anf.GlobalId) : Bool :=
        (cur.global? g).any fun gd =>
          gd.body.refs.any fun h =>
            (cur.global? h).any fun hgd => Anf.Walk.isDispatchKey hgd.key
      let sharedCands : List (Anf.GlobalId × Bool × Nat) :=
        cur.globalList.filterMap fun (g, gd) =>
          if userReach.contains g && libReach.contains g && !recs.contains g &&
              !cur.roots.contains g && !Anf.Walk.isDispatchKey gd.key &&
              !Anf.Inline.isNoInlineKey noInline gd.key &&
              !Anf.Inline.hasDirectWrittenContract gd && gd.body.nodesLe 1024 then
            some (g, callsDisp g, gd.body.nodesUpTo 1025)
          else none
      if sharedCands.isEmpty then break
      let ordered := (sharedCands.toArray.qsort fun a b =>
        if a.2.1 != b.2.1 then a.2.1
        else if a.2.2 != b.2.2 then a.2.2 < b.2.2
        else a.1 < b.1).toList
      let mkRound (pickCaller : Anf.GlobalId → Bool) (g : Anf.GlobalId) : Anf.Inline.Round :=
        match cur.global? g with
        | none => []
        | some gdG =>
          cur.globalList.filterMap fun (f, gd) =>
            if pickCaller f && f != g && !Anf.Walk.isDispatchKey gd.key &&
                ((gdG.ps.isEmpty && gd.body.refs.contains g) || gd.body.sites.contains g) &&
                Anf.Inline.inlineAllowedFor inlineB gd.key gdG.key then
              some (f, [g])
            else none
      let tryRound (r : Anf.Inline.Round) : Option Anf.Program :=
        if r.isEmpty || !Anf.Inline.checkCert r then none
        else (Anf.Pipeline.PostStep.run p (.inline r) cur backCap).toOption
      let mut picked : Option (Anf.Inline.Round × Anf.Program) := none
      for (g, gDisp, gNodes) in ordered do
        let rLib := mkRound (fun f => libReach.contains f && !userReach.contains f) g
        let rUser := mkRound (fun f => userReach.contains f && !libReach.contains f) g
        let preferLib :=
          !rLib.isEmpty && (rUser.isEmpty || gDisp || gNodes ≤ 64 || rLib.length ≤ rUser.length)
        let (r1, r2) := if preferLib then (rLib, rUser) else (rUser, rLib)
        match tryRound r1 with
        | some Q3 => picked := some (r1, Q3)
        | none =>
          match tryRound r2 with
          | some Q3 => picked := some (r2, Q3)
          | none => pure ()
        if picked.isSome then break
      let some (r, Q3) := picked | break
      let touched : Src.NatSet := r.foldl (init := .leaf) fun s (f, _) => s.insert f
      changed := true
      st := st.push (.inline r)
      cur := Q3
      let (Q', st', _) := shrinkSubsetPost cur st touched.contains 2 4
      cur := Q'
      st := st'
    return (cur, st, changed)
  (Q, steps, anyChange) := collapseDispBridges Q steps anyChange
  (Q, steps, anyChange) := separateSmallSharedBatch Q steps anyChange
  (Q, steps, anyChange) := separateShared Q steps anyChange
  -- Phase 1b (post-P8): if the library still reaches a shared `.dispatch _` global (e.g. a
  -- direct dispatch call through a local variable or join point that syntactic shrink could not
  -- resolve), narrow dispatchers with 0-CFA flow analysis (`PostStep.narrow`) and re-run separation.
  let libHasDisp (Q : Anf.Program) : Bool :=
    let lR := reachFrom Q (Q.roots.drop nUser)
    Q.globalList.any fun (g, gd) => lR.contains g && Anf.Walk.isDispatchKey gd.key
  if libHasDisp Q &&
      (steps.toList.filter Anf.Pipeline.PostStep.isNarrow).length < Anf.Pipeline.maxPostNarrow &&
      steps.size + 4 ≤ Anf.Pipeline.maxPostSteps then
    match Anf.Defun.Flow.analyse Q 4 with
    | some cert =>
      if Anf.Defun.Narrow.checkCert cert then
        match Anf.Pipeline.PostStep.run p (.narrow cert) Q backCap with
        | .ok Qn =>
          anyChange := true
          Q := Qn
          steps := steps.push (.narrow cert)
          let lR := reachFrom Q (Q.roots.drop nUser)
          let (Q', steps', _) := shrinkSubsetPost Q steps lR.contains 2 4
          Q := Q'
          steps := steps'
          if steps.size + 4 ≤ Anf.Pipeline.maxPostSteps then
            let Qp := Anf.Prune.run Q
            if Qp.size < Q.size then
              Q := Qp
              steps := steps.push .prune
          (Q, steps, anyChange) := collapseDispBridges Q steps anyChange
          (Q, steps, anyChange) := separateSmallSharedBatch Q steps anyChange
          (Q, steps, anyChange) := separateShared Q steps anyChange
        | .error _ => pure ()
    | none => pure ()
  if anyChange && steps.size + 4 ≤ Anf.Pipeline.maxPostSteps then
    let Qp := Anf.Prune.run Q
    if Qp.size < Q.size then
      Q := Qp
      steps := steps.push .prune
  -- Phase 2b (post-P8): inline tiny non-recursive library wrappers (e.g. `UInt64.decLt`,
  -- `Nat.decLt`, `HPow.hPow` wrappers) inside the library so `Anf.Walk.succBle` and constant
  -- folding eliminate `natAdd _ 1` and `natPow 2 64` before `libraryWordRefusal`.
  for _ in [0:5] do
    if steps.size + 4 > Anf.Pipeline.maxPostSteps then break
    let libReach := reachFrom Q (Q.roots.drop nUser)
    let recs := Anf.Inline.directRecursive Q
    let tinyLibWraps : Src.NatSet :=
      Q.globalList.foldl (init := .leaf) fun s (g, gd) =>
        if libReach.contains g &&
            !recs.contains g &&
            !Q.roots.contains g &&
            !Anf.Walk.isDispatchKey gd.key &&
            !Anf.Inline.isNoInlineKey noInline gd.key &&
            !Anf.Inline.hasDirectWrittenContract gd &&
            gd.body.nodesLe 64 then
          Src.NatSet.insert s g
        else s
    let rLibWrap : Anf.Inline.Round :=
      Q.globalList.filterMap fun (f, gd) =>
        if !libReach.contains f || Anf.Walk.isDispatchKey gd.key then none
        else
          let sites : Std.HashSet Anf.GlobalId := gd.body.sites.foldl (·.insert ·) {}
          let refs := (gd.body.refs.foldl
            (init := (({} : Std.HashSet Anf.GlobalId), ([] : List Anf.GlobalId)))
            fun (seen, acc) g => if seen.contains g then (seen, acc) else (seen.insert g, g :: acc)).2.reverse
          let cs := refs.filter fun g =>
            g != f && tinyLibWraps.contains g && (match Q.global? g with
              | some gd' =>
                Anf.Inline.inlineAllowedFor inlineB gd.key gd'.key &&
                (gd'.ps.isEmpty || sites.contains g)
              | none => false)
          if cs.isEmpty then none else some (f, cs.take Anf.Inline.maxCertCallees)
    let some (rApplied, Q3) := takePostLargeLitRound p Q rLibWrap backCap | break
    let touched : Src.NatSet := rApplied.foldl (init := .leaf) fun s (f, _) => s.insert f
    anyChange := true
    steps := steps.push (.inline rApplied)
    Q := Q3
    let (Q', steps', _) := shrinkSubsetPost Q steps touched.contains 1 3
    Q := Q'
    steps := steps'
  -- Phase 3 (post-P8): shrink library globals to fixpoint so `succBle` and dead-code cleanup
  -- finish inside the library without bloating user globals.
  let libReachFinal := reachFrom Q (Q.roots.drop nUser)
  let (Q', steps', shrunkLib) := shrinkSubsetPost Q steps libReachFinal.contains 3 2
  if shrunkLib then
    anyChange := true
    Q := Q'
    steps := steps'
  if anyChange && steps.size + 1 ≤ Anf.Pipeline.maxPostSteps then
    let Qp := Anf.Prune.run Q
    if Qp.size < Q.size then
      Q := Qp
      steps := steps.push .prune
  let pc' : Anf.Pipeline.PostCert := { pc with steps := steps.toList }
  if !anyChange then return tr
  if !Anf.Pipeline.checkPostCert pc' || !Anf.firstOrder Q then return tr
  match Anf.Pipeline.checkGlobalNodes Q backCap with
  | .ok Q' => return { tr with cert := { tr.cert with post := some pc' }, postOut := some Q' }
  | .error _ => return tr

end IxCC.Anf.DictSpec
