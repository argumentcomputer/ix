import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.AnfCodec
import IxCC.Bootstrap.SelfHost.AnfWalkClean
import IxCC.Anf.Shrink
import IxCC.Anf.Inline
import IxCC.Anf.Specialize
import IxCC.Anf.Defun
import IxCC.Anf.Prune
import IxCC.Anf.WellFormed

/-!
# Self-Hosted Compiler Stage: First-Order ANF Shrink & Inline (`modeByte ++ AnfOut` → `statusByte ++ AnfOut`)

100% first-order, `StateT`-free, `Id.run`-free, `HashMap`/`HashSet`-free, `Task.spawn`-free
port of `IxCC.Anf.DictSpec`'s shrinking, inlining, and post-P8 root-group separation passes:
- `mode = 0` (`init`): bounded live shrink (`hoGrowthCap = 5000`), prune, one-level `.recStar`
  unfolding (`≤ 8192` nodes), and 2 rounds of wrapper/CAF/dictBuilder/small/PAP inlining.
- `mode = 1` (`ho`): combined round merging progress-checked `.recStar` unfolding,
  known-constructor recursive unrolling (`≤ 512`), closure-consumer inlining (`≤ 1024`),
  and safe HO/single-use/small/PAP inlining (`hoCap = 512`), validated per caller via
  `checkCallerAfterInline` + `filterCallerFittingCore` + binary-search prefix; falls back to
  bounded shrink and `hoCap = 1024` / `produceClosureRound` cascade when stalled.
- `mode = 2` (`final`): unbounded shrink (`hoGrowthCap = 0`), large-literal helper inlining,
  final shrink to fixpoint, and prune.
- `mode = 3` (`post`): post-P8 shrink, `producePostP8` inlining, large-literal inlining,
  and counted-cells `NatLib` root-group separation.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageAnfShrink

open IxCC
open IxCC.Anf
open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.AnfCodec
open IxCC.Bootstrap.SelfHost.AnfWalkClean

private def largeNatLimit : Nat := 1 <<< 56

private def isRawRecStar : IxCC.Key.GKey → Bool
  | .recStar .. => true
  | _ => false

private def isRecStarKey : IxCC.Key.GKey → Bool
  | .recStar .. => true
  | .spec g _ | .worker g _ | .entry g _ => isRecStarKey g
  | _ => false

private def isWrapOrByNameKey : IxCC.Key.GKey → Bool
  | .byName .. | .wrapper .. => true
  | _ => false

private def dedupIds (xs : List GlobalId) : List GlobalId :=
  (xs.foldl (init := ((.leaf : Src.NatSet), ([] : List GlobalId)))
    fun (seen, acc) g => if seen.contains g then (seen, acc) else (Src.NatSet.insert seen g, g :: acc)).2.reverse

/-! ## Pure Structural Expression Predicates -/

mutual
private def countFnOnlyExp (acc : Nat) : Exp → Nat
  | .bind _ b e => countFnOnlyExp (countFnOnlyBind acc b) e
  | .join _ _ b e => countFnOnlyExp (countFnOnlyExp acc b) e
  | .case _ alts d => countFnOnlyOpt (countFnOnlyAlts acc alts) d
  | .tick e => countFnOnlyExp acc e
  | .jump .. | .ret _ | .trap => acc

private def countFnOnlyBind (acc : Nat) : Bind → Nat
  | .fn _ b => countFnOnlyExp (acc + 1) b
  | _ => acc

private def countFnOnlyAlts (acc : Nat) : List Alt → Nat
  | [] => acc
  | .mk _ _ b :: rest => countFnOnlyAlts (countFnOnlyExp acc b) rest

private def countFnOnlyOpt (acc : Nat) : Option Exp → Nat
  | none => acc
  | some e => countFnOnlyExp acc e
end

private def expReturnsCon (cons : Src.NatSet) (d : Nat) : Exp → UInt8
  | .bind _ (.con _ _) body => expReturnsCon (cons.insert d) (d + 1) body
  | .bind _ (.atom (.var i)) body =>
    let cons' := if decide (i < d) && cons.contains (d - 1 - i) then cons.insert d else cons
    expReturnsCon cons' (d + 1) body
  | .bind _ _ body => expReturnsCon cons (d + 1) body
  | .tick e => expReturnsCon cons d e
  | .ret (.var i) => if decide (i < d) && cons.contains (d - 1 - i) then 1 else 0
  | _ => 0

private def atomHasLargeNat : Atom → Bool
  | .lit (.nat n) => decide (n ≥ largeNatLimit)
  | _ => false

mutual
private def expHasLargeNat : Exp → Bool
  | .bind _ b body => bindHasLargeNat b || expHasLargeNat body
  | .join _ _ jb body => expHasLargeNat jb || expHasLargeNat body
  | .case x alts dflt =>
    atomHasLargeNat x || altsHasLargeNat alts || optHasLargeNat dflt
  | .jump _ as => as.any atomHasLargeNat
  | .ret x => atomHasLargeNat x
  | .tick e => expHasLargeNat e
  | .trap => false

private def bindHasLargeNat : Bind → Bool
  | .atom a => atomHasLargeNat a
  | .prim _ as | .con _ as | .call _ as => as.any atomHasLargeNat
  | .app f as => atomHasLargeNat f || as.any atomHasLargeNat
  | .fn _ body => expHasLargeNat body
  | .proj _ _ a => atomHasLargeNat a
  | .glob _ => false

private def altsHasLargeNat : List Alt → Bool
  | [] => false
  | .mk _ _ b :: rest => expHasLargeNat b || altsHasLargeNat rest

private def optHasLargeNat : Option Exp → Bool
  | none => false
  | some e => expHasLargeNat e
end

mutual
private def scrutExp (n d : Nat) (acc : Src.NatSet) : Exp → Src.NatSet
  | .bind _ _ e => scrutExp n (d + 1) acc e
  | .join k _ jb e => scrutExp n d (scrutExp n (d + k) acc jb) e
  | .case x alts dflt =>
    let acc1 := match x with
      | .var i =>
        let lvl := d - 1 - i
        if i < d && lvl < n then acc.insert lvl else acc
      | _ => acc
    scrutOpt n d (scrutAlts n d acc1 alts) dflt
  | .tick e => scrutExp n d acc e
  | .jump .. | .ret _ | .trap => acc

private def scrutAlts (n d : Nat) (acc : Src.NatSet) : List Alt → Src.NatSet
  | [] => acc
  | .mk _ k b :: rest => scrutAlts n d (scrutExp n (d + k) acc b) rest

private def scrutOpt (n d : Nat) (acc : Src.NatSet) : Option Exp → Src.NatSet
  | none => acc
  | some e => scrutExp n d acc e
end

private def paramScrutinizedMask (gd : GDef) : List Bool :=
  let n := gd.ps.length
  let hits := scrutExp n n .leaf gd.body
  (List.range n).map hits.contains

private def defHasClosure (defs : Src.NatMap Specialize.Def) : Nat → Specialize.Def → UInt8
  | 0, _ => 0
  | _, .glob _ => 1
  | _, .fn .. => 1
  | _, .pap .. => 1
  | fuel + 1, .con _ fs =>
    if fs.any fun o => match o with
      | .lvl l => defHasClosure defs fuel ((defs.get? l).getD .blank) != 0
      | _ => false
    then 1 else 0
  | _, _ => 0

private def atomHasClosure (defs : Src.NatMap Specialize.Def) (d : Nat) : Atom → UInt8
  | .var i => defHasClosure defs 12 ((defs.get? (d - 1 - i)).getD .blank)
  | _ => 0

private def atomIsKnownCon (defs : Src.NatMap Specialize.Def) (d : Nat) : Atom → Bool
  | .var i => match defs.get? (d - 1 - i) with
    | some (.con _ _) => true
    | _ => false
  | _ => false

private def blankDefs (defs : Src.NatMap Specialize.Def) (base n : Nat) :
    Src.NatMap Specialize.Def :=
  (List.range n).foldl (fun m i => m.insert (base + i) .blank) defs

mutual
private def collectCallsExp (P : Program) (caller : GlobalId)
    (defs : Src.NatMap Specialize.Def) (d : Nat) : Exp → List (GlobalId × List Bool)
  | .bind c b body =>
    let here := collectCallsBind P caller defs d b
    let df := match b with
      | .glob g => if ((P.arity? g).getD 0) > 0 then Specialize.Def.glob g else .blank
      | .app f as => Specialize.appDef P (.dispatch 0) 0 d defs f as
      | _ => Specialize.defOf d defs c b 0
    here ++ collectCallsExp P caller (defs.insert d df) (d + 1) body
  | .join n _ jb body =>
    collectCallsExp P caller (blankDefs defs d n) (d + n) jb ++
    collectCallsExp P caller defs d body
  | .case _ alts dflt =>
    collectCallsAlts P caller defs d alts ++ collectCallsOpt P caller defs d dflt
  | .tick e => collectCallsExp P caller defs d e
  | .jump .. | .ret _ | .trap => []

private def collectCallsBind (P : Program) (caller : GlobalId)
    (defs : Src.NatMap Specialize.Def) (d : Nat) : Bind → List (GlobalId × List Bool)
  | .fn ps fb => collectCallsExp P caller (blankDefs defs d ps.length) (d + ps.length) fb
  | .call g as =>
    if g == caller then []
    else if as.any fun a => atomHasClosure defs d a != 0 then
      [(g, as.map (atomIsKnownCon defs d))]
    else []
  | _ => []

private def collectCallsAlts (P : Program) (caller : GlobalId)
    (defs : Src.NatMap Specialize.Def) (d : Nat) : List Alt → List (GlobalId × List Bool)
  | [] => []
  | .mk _ n b :: rest =>
    collectCallsExp P caller (blankDefs defs d n) (d + n) b ++
    collectCallsAlts P caller defs d rest

private def collectCallsOpt (P : Program) (caller : GlobalId)
    (defs : Src.NatMap Specialize.Def) (d : Nat) : Option Exp → List (GlobalId × List Bool)
  | none => []
  | some e => collectCallsExp P caller defs d e
end

/-! ## Strict-Safe Fast `SingleCallerCtx` & Bounded Shrinking -/

private def caseWorkStep (e : Exp) (todo : List Exp) : List Exp × Nat :=
  match e with
  | .bind _ b body =>
    match b with
    | .fn _ fb => (fb :: body :: todo, 0)
    | _ => (body :: todo, 0)
  | .join _ _ b body => (b :: body :: todo, 0)
  | .case _ alts d => (alts.map Alt.body ++ d.toList ++ todo, alts.length * alts.length)
  | .tick body => (body :: todo, 0)
  | .jump .. | .ret _ | .trap => (todo, 0)

private def caseWorkLoop : Nat → List Exp → Nat → Nat
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, e :: todo, acc =>
    let (todo', delta) := caseWorkStep e todo
    caseWorkLoop fuel todo' (acc + delta)

private def globalWorkOfClean (ctors1 : Nat) (gd : GDef) : Nat × Nat :=
  let n := expNodesUpToClean maxGlobalNodes gd.body
  let bw := n * n + (n + caseWorkLoop (n + 1) [gd.body] 0) * ctors1
  (n, bw)

private structure SingleCallerCtx where
  ctors1 : Nat
  baseNodes : Nat
  baseBW : Nat
  perGlobal : Src.NatMap (Nat × Nat)

private def SingleCallerCtx.ofProgram (P : Program) : SingleCallerCtx :=
  let ctors1 := P.ctors.length + 1
  let (baseNodes, baseBW, perGlobal) :=
    P.globalList.foldl (init := (0, 0, (.leaf : Src.NatMap (Nat × Nat)))) fun (tn, tb, m) (g, gd) =>
      let (n, bw) := globalWorkOfClean ctors1 gd
      (tn + n, tb + bw, m.insert g (n, bw))
  { ctors1, baseNodes, baseBW, perGlobal }

private def postInlineCallerOk (ctx : SingleCallerCtx) (P : Program) (cap : Nat)
    (e : GlobalId × List GlobalId) : Bool :=
  match e with
  | (_, []) => true
  | (f, cs) =>
    match P.global? f with
    | none => true
    | some gd =>
      match globalClean { prog := P, inline := cs } gd with
      | .error _ => false
      | .ok (gd', fires) =>
        if fires.work > maxStepWork then false
        else
          let (oldN, oldBW) := ctx.perGlobal.getD f (0, 0)
          let (newN, newBW) := globalWorkOfClean ctx.ctors1 gd'
          newN ≤ maxGlobalNodes &&
          ctx.baseNodes - oldN + newN ≤ maxProgramNodes &&
          expDepthUpToClean maxDepth maxGlobalNodes gd'.body ≤ maxDepth &&
          ctx.baseBW - oldBW + newBW ≤ cap

private def shrinkOneBounded (P : Program) (p : Shrink.Params) (hoGrowthCap : Nat)
    (gd : GDef) : Nat → Bool → GDef × Bool
  | 0, changed => (gd, changed)
  | budget + 1, changed =>
    match shrinkRoundClean P p.caseOfCase p.smallJoin gd with
    | .error _ => (gd, changed)
    | .ok (gd', f) =>
      if f.total == 0 then (gd, changed)
      else
        let capBlocked : Bool :=
          decide (hoGrowthCap > 0) &&
          Inline.hasFnOrApp gd'.body &&
          !expNodesLeClean gd'.body hoGrowthCap &&
          decide (expNodesUpToClean (maxGlobalNodes + 1) gd'.body >
                  expNodesUpToClean (maxGlobalNodes + 1) gd.body) &&
          !decide (countFnOnlyExp 0 gd'.body < countFnOnlyExp 0 gd.body)
        if !capBlocked &&
            expNodesLeClean gd'.body maxGlobalNodes &&
            expDepthUpToClean maxDepth maxGlobalNodes gd'.body ≤ maxDepth then
          shrinkOneBounded P p hoGrowthCap gd' budget true
        else (gd, changed)

private def shrinkAcceptGreedy (P : Program) (cap : Nat)
    (candidates : List (GlobalId × GDef × Bool)) : Program × Bool :=
  let ctx := SingleCallerCtx.ofProgram P
  let (gsRev, _, _, any) := candidates.foldl
    (init := (([] : List (GlobalId × GDef)), ctx.baseNodes, ctx.baseBW, false))
    fun (acc, totN, totBW, any) (g, gdNew, ch) =>
      if !ch then ((g, gdNew) :: acc, totN, totBW, any)
      else
        let (oldN, oldBW) := ctx.perGlobal.getD g (0, 0)
        let (newN, newBW) := globalWorkOfClean ctx.ctors1 gdNew
        if totN - oldN + newN ≤ maxProgramNodes && totBW - oldBW + newBW ≤ cap then
          ((g, gdNew) :: acc, totN - oldN + newN, totBW - oldBW + newBW, true)
        else
          let gdOld := (P.global? g).getD gdNew
          ((g, gdOld) :: acc, totN, totBW, any)
  ({ P with globals := Src.NatMap.ofList gsRev.reverse }, any)

private def shrinkFixpointBounded (p : Shrink.Params) (hoGrowthCap cap : Nat) :
    Nat → Program → Bool → Program × Bool
  | 0, P, anyAll => (P, anyAll)
  | fuel + 1, P, anyAll =>
    let (candsRev, any) := P.globalList.foldl (init := ([], false)) fun (acc, any) (g, gd) =>
      let (gd', ch) := shrinkOneBounded P p hoGrowthCap gd 48 false
      ((g, gd', ch) :: acc, any || ch)
    if !any then (P, anyAll)
    else
      let cands := candsRev.reverse
      let P' := { P with globals := Src.NatMap.ofList (cands.map fun (g, gd, _) => (g, gd)) }
      match checkGlobalNodesClean P' cap with
      | .ok Q => shrinkFixpointBounded p hoGrowthCap cap fuel Q true
      | .error _ =>
        let (Q, anyG) := shrinkAcceptGreedy P cap cands
        if !anyG then (P, anyAll)
        else shrinkFixpointBounded p hoGrowthCap cap fuel Q true

private def shrinkSubsetBounded (p : Shrink.Params) (touched : Src.NatSet)
    (hoGrowthCap cap : Nat) : Nat → Program → Program
  | 0, P => P
  | fuel + 1, P =>
    let (candsRev, any) := P.globalList.foldl (init := ([], false)) fun (acc, any) (g, gd) =>
      if !touched.contains g then ((g, gd, false) :: acc, any)
      else
        let (gd', ch) := shrinkOneBounded P p hoGrowthCap gd 48 false
        ((g, gd', ch) :: acc, any || ch)
    if !any then P
    else
      let cands := candsRev.reverse
      let P' := { P with globals := Src.NatMap.ofList (cands.map fun (g, gd, _) => (g, gd)) }
      match checkGlobalNodesClean P' cap with
      | .ok Q => shrinkSubsetBounded p touched hoGrowthCap cap fuel Q
      | .error _ =>
        let (Q, anyG) := shrinkAcceptGreedy P cap cands
        if !anyG then P
        else shrinkSubsetBounded p touched hoGrowthCap cap fuel Q

private def shrinkMapFixpoint (p : Shrink.Params) (touched : Src.NatMap Unit)
    (cap : Nat) : Nat → Program → Program
  | 0, P => P
  | fuel + 1, P =>
    let (candsRev, any) := P.globalList.foldl (init := ([], false)) fun (acc, any) (g, gd) =>
      if !touched.contains g then ((g, gd, false) :: acc, any)
      else
        let (gd', ch) := shrinkOneBounded P p 0 gd 32 false
        ((g, gd', ch) :: acc, any || ch)
    if !any then P
    else
      let cands := candsRev.reverse
      let P' := { P with globals := Src.NatMap.ofList (cands.map fun (g, gd, _) => (g, gd)) }
      match checkGlobalNodesClean P' cap with
      | .ok Q => shrinkMapFixpoint p touched cap fuel Q
      | .error _ =>
        let (Q, anyG) := shrinkAcceptGreedy P cap cands
        if !anyG then P
        else shrinkMapFixpoint p touched cap fuel Q

/-! ## Phase Context & `DictSpec`-Equivalent Inline Round Producers -/

private structure PhaseCtx where
  recs : Src.NatSet
  paps : Src.NatMap (Src.NatMap Nat)
  counts : Src.NatMap Nat
  hoMap : Src.NatMap Bool
  fnCntMap : Src.NatMap Nat
  callsRecMap : Src.NatMap Bool
  dictBuilderMap : Src.NatMap Bool
  largeNatMap : Src.NatMap Bool
  sizeMap : Src.NatMap Nat
  sitesMap : Src.NatMap (List GlobalId)
  calls : List (GlobalId × List (GlobalId × List Bool))

private def buildPhaseCtx (P : Program) (needCalls : Bool) : PhaseCtx :=
  let recStarSet : Src.NatSet :=
    P.globalList.foldl (init := .leaf) fun s (g, gd) =>
      if isRecStarKey gd.key then s.insert g else s
  let recs := Inline.directRecursive P
  let init :=
    ((.leaf : Src.NatMap (Src.NatMap Nat)),
     (.leaf : Src.NatMap Nat),
     (.leaf : Src.NatMap Bool),
     (.leaf : Src.NatMap Nat),
     (.leaf : Src.NatMap Bool),
     (.leaf : Src.NatMap Bool),
     (.leaf : Src.NatMap Bool),
     (.leaf : Src.NatMap Nat),
     (.leaf : Src.NatMap (List GlobalId)),
     ([] : List (GlobalId × List (GlobalId × List Bool))))
  let (paps, counts, hoMap, fnCntMap, callsRecMap, dictBuilderMap, largeNatMap, sizeMap, sitesMap, callsRev) :=
    P.globalList.foldl (init := init) fun (pm, cm, hm, fm, crm, dm, lm, szm, sm, cs) (f, gd) =>
      let sites := gd.body.sites
      let hasHO := Inline.hasFnOrApp gd.body
      let fnCnt := countFnOnlyExp 0 gd.body
      let callsRec := sites.any recStarSet.contains
      let sz := expNodesUpToClean 4096 gd.body
      let dictB := (sz ≤ 16 || (hasHO && sz ≤ 512)) && expReturnsCon .leaf gd.ps.length gd.body != 0
      let largeNat := expHasLargeNat gd.body
      let fpaps := Inline.papSites gd
      let cm1 : Src.NatMap Nat :=
        fpaps.toList.foldl (fun (m : Src.NatMap Nat) (g, n) => m.insert g (m.getD g 0 + n)) cm
      let cm2 : Src.NatMap Nat :=
        sites.foldl (fun (m : Src.NatMap Nat) g => m.insert g (m.getD g 0 + 1)) cm1
      let cs' :=
        if needCalls then
          let initDefs := blankDefs .leaf 0 gd.ps.length
          let fcalls := collectCallsExp P f initDefs gd.ps.length gd.body
          if fcalls.isEmpty then cs else (f, fcalls) :: cs
        else cs
      (pm.insert f fpaps, cm2,
       hm.insert f hasHO, fm.insert f fnCnt, crm.insert f callsRec,
       dm.insert f dictB, lm.insert f largeNat, szm.insert f sz, sm.insert f sites, cs')
  { recs, paps, counts, hoMap, fnCntMap, callsRecMap, dictBuilderMap, largeNatMap, sizeMap, sitesMap,
    calls := callsRev.reverse }

private def produceRecStarInitClean (B : Inline.Budgets) (P : Program) (maxNodes : Nat) :
    Inline.Round :=
  P.globalList.filterMap fun (f, gd) =>
    if isRecStarKey gd.key then none
    else
      let siteCounts : Src.NatMap Nat :=
        gd.body.sites.foldl (fun m g => m.insert g (m.getD g 0 + 1)) .leaf
      let sites := dedupIds gd.body.sites
      let cs := sites.filter fun g =>
        g != f && match P.global? g with
          | some gd' =>
            let sz := expNodesUpToClean (maxNodes + 1) gd'.body
            let cnt := siteCounts.getD g 1
            isRawRecStar gd'.key &&
            Inline.inlineAllowedFor B gd.key gd'.key &&
            !Inline.hasDirectWrittenContract gd' &&
            sz ≤ maxNodes &&
            (cnt == 1 || cnt * sz ≤ 16384)
          | none => false
      let csWithSz := cs.map fun a => (a, ((P.global? a).map (fun x => expNodesUpToClean maxNodes x.body)).getD 0)
      let sorted := (csWithSz.toArray.qsort fun a b => a.2 < b.2).toList.map Prod.fst
      if sorted.isEmpty then none else some (f, sorted.take Inline.maxCertCallees)

private def recStarUnfoldImproves (P : Program) (p : Shrink.Params) (gd : GDef) (g : GlobalId) : Bool :=
  match globalClean { prog := P, inline := [g] } gd with
  | .error _ => false
  | .ok (gd1, _) =>
    if !expNodesLeClean gd1.body maxGlobalNodes ||
        expDepthUpToClean maxDepth maxGlobalNodes gd1.body > maxDepth then false
    else
      let beforeSites := (gd.body.sites.filter (· == g)).length
      let beforeFns := countFnOnlyExp 0 gd.body
      let (gd2, _) := shrinkOneBounded P p 5000 gd1 8 false
      let afterSites := (gd2.body.sites.filter (· == g)).length
      let afterFns := countFnOnlyExp 0 gd2.body
      afterSites < beforeSites || afterFns < beforeFns || !Inline.hasFnOrApp gd2.body

private def produceRecStarHoClean (B : Inline.Budgets) (p : Shrink.Params) (P : Program)
    (maxNodes : Nat) : Inline.Round :=
  P.globalList.filterMap fun (f, gd) =>
    if isRecStarKey gd.key then none
    else
      let siteCounts : Src.NatMap Nat :=
        gd.body.sites.foldl (fun m g => m.insert g (m.getD g 0 + 1)) .leaf
      let sites := dedupIds gd.body.sites
      let cs := sites.filter fun g =>
        g != f && match P.global? g with
          | some gd' =>
            let sz := expNodesUpToClean (maxNodes + 1) gd'.body
            let cnt := siteCounts.getD g 1
            isRawRecStar gd'.key &&
            Inline.inlineAllowedFor B gd.key gd'.key &&
            !Inline.hasDirectWrittenContract gd' &&
            sz ≤ maxNodes &&
            (cnt == 1 || cnt * sz ≤ 16384) &&
            recStarUnfoldImproves P p gd g
          | none => false
      let csWithSz := cs.map fun a => (a, ((P.global? a).map (fun x => expNodesUpToClean maxNodes x.body)).getD 0)
      let sorted := (csWithSz.toArray.qsort fun a b => a.2 < b.2).toList.map Prod.fst
      if sorted.isEmpty then none else some (f, sorted.take Inline.maxCertCallees)

private def produceWrapperAndCafClean (B : Inline.Budgets) (P : Program) (ctx : PhaseCtx) :
    Inline.Round :=
  let recs := ctx.recs
  let counts := ctx.counts
  let wrapInl : Src.NatSet :=
    P.globalList.foldl (init := .leaf) fun s (g, gd) =>
      let fnCnt := ctx.fnCntMap.getD g 0
      let sz := ctx.sizeMap.getD g 0
      let ok :=
        !Inline.isNoInlineKey B.noInline gd.key &&
        !Inline.hasDirectWrittenContract gd &&
        !recs.contains g &&
        !ctx.callsRecMap.getD g false &&
        ((gd.ps.isEmpty && fnCnt < 4) ||
          (ctx.dictBuilderMap.getD g false && fnCnt < 4) ||
          (!gd.ps.isEmpty && fnCnt < 4 && !P.roots.contains g &&
            (sz ≤ 16 || (ctx.hoMap.getD g false && sz ≤ 64))) ||
          (ctx.largeNatMap.getD g false && sz ≤ 64 && !P.roots.contains g) ||
          (counts.getD g 0 == 1 && sz ≤ 32 && !P.roots.contains g) ||
          isWrapOrByNameKey gd.key)
      if ok then s.insert g else s
  if wrapInl.size == 0 then []
  else
    P.globalList.filterMap fun (f, gd) =>
      let sites : Src.NatSet := (ctx.sitesMap.getD f []).foldl (fun s g => s.insert g) .leaf
      let paps := (ctx.paps.get? f).getD .leaf
      let refs := dedupIds gd.body.refs
      let cs := refs.filter fun g =>
        g != f && wrapInl.contains g && match P.global? g with
          | some gd' =>
            Inline.inlineAllowedFor B gd.key gd'.key &&
            (gd'.ps.isEmpty || sites.contains g || paps.contains g)
          | none => false
      if cs.isEmpty then none else some (f, cs.take Inline.maxCertCallees)

private def produceSafeInlineClean (B : Inline.Budgets) (P : Program) (ctx : PhaseCtx)
    (hoCap : Nat) (singleUseCap : Nat := 2048) (smallCap : Nat := 16) : Inline.Round :=
  let recs := ctx.recs
  let counts := ctx.counts
  let effSmallCap := min B.size smallCap
  let (hoInl, singleUseInl, smallInl) :=
    P.globalList.foldl
      (init := ((.leaf : Src.NatSet), (.leaf : Src.NatSet), (.leaf : Src.NatSet)))
      fun (hm, sum, sm) (g, gd) =>
        let baseOk :=
          !Inline.isNoInlineKey B.noInline gd.key &&
          !Inline.hasDirectWrittenContract gd &&
          !recs.contains g &&
          !ctx.callsRecMap.getD g false
        if !baseOk then (hm, sum, sm)
        else
          let cnt := counts.getD g 0
          let fnCnt := ctx.fnCntMap.getD g 0
          let sz := ctx.sizeMap.getD g 0
          let hasHO := ctx.hoMap.getD g false
          let isWrapK := isWrapOrByNameKey gd.key
          let isWrap := isWrapK || ctx.dictBuilderMap.getD g false
          let isRoot := P.roots.contains g
          let hoOk :=
            !(cnt > 1 && fnCnt ≥ 4 && !isWrap && !gd.ps.isEmpty) &&
            (gd.ps.isEmpty ||
              isWrap ||
              (ctx.largeNatMap.getD g false && sz ≤ 64 && !isRoot) ||
              (hasHO && (if hoCap ≤ 4096 then sz ≤ hoCap else expNodesLeClean gd.body hoCap) &&
                (cnt ≤ 1 || fnCnt == 0 || sz ≤ 32)))
          let suOk :=
            cnt == 1 && hasHO &&
            (if singleUseCap ≤ 4096 then sz ≤ singleUseCap else expNodesLeClean gd.body singleUseCap) &&
            !isRoot
          let smOk :=
            effSmallCap > 0 &&
            !(cnt > 1 && fnCnt ≥ 4 && !isWrapK && !gd.ps.isEmpty) &&
            (if effSmallCap ≤ 4096 then sz ≤ effSmallCap else expNodesLeClean gd.body effSmallCap)
          (if hoOk then Src.NatSet.insert hm g else hm,
           if suOk then Src.NatSet.insert sum g else sum,
           if smOk then Src.NatSet.insert sm g else sm)
  P.globalList.filterMap fun (f, gd) =>
    let fSz := ctx.sizeMap.getD f 0
    let allowSmall := effSmallCap > 0 && fSz ≤ 3072
    let allowSingle := fSz ≤ 4096
    let sites : Src.NatSet := (ctx.sitesMap.getD f []).foldl (fun s g => s.insert g) .leaf
    let paps := (ctx.paps.get? f).getD .leaf
    let refs := dedupIds gd.body.refs
    let cs := refs.filter fun g =>
      g != f && match P.global? g with
        | some gd' =>
          Inline.inlineAllowedFor B gd.key gd'.key &&
          (hoInl.contains g ||
            (singleUseInl.contains g && (allowSingle || ctx.sizeMap.getD g 0 ≤ 256)) ||
            ((allowSmall || paps.contains g) && smallInl.contains g)) &&
          (gd'.ps.isEmpty || sites.contains g || paps.contains g)
        | none => false
    if cs.isEmpty then none else some (f, cs.take Inline.maxCertCallees)

private def produceClosureConsumerClean (B : Inline.Budgets) (P : Program) (ctx : PhaseCtx)
    (maxNodes : Nat) : Inline.Round :=
  let recs := ctx.recs
  let counts := ctx.counts
  ctx.calls.filterMap fun (f, calls) =>
    match P.global? f with
    | none => none
    | some gd =>
      let fSz := ctx.sizeMap.getD f 0
      let cs0 := (calls.foldl (init := ((.leaf : Src.NatSet), ([] : List GlobalId)))
        fun (seen, acc) (g, _) =>
          if seen.contains g then (seen, acc) else (Src.NatSet.insert seen g, g :: acc)).2.reverse
      let cs := cs0.filter fun g =>
        g != f && !recs.contains g && !P.roots.contains g &&
        match P.global? g with
        | some gd' =>
          let cnt := counts.getD g 0
          let gSz := ctx.sizeMap.getD g 0
          let isWrap := isWrapOrByNameKey gd'.key
          Inline.inlineAllowedFor B gd.key gd'.key &&
          !Inline.hasDirectWrittenContract gd' &&
          !ctx.callsRecMap.getD g false &&
          !(cnt > 1 && ctx.fnCntMap.getD g 0 ≥ 4 && !isWrap && !gd'.ps.isEmpty) &&
          ((if maxNodes ≤ 4096 then gSz ≤ maxNodes else expNodesLeClean gd'.body maxNodes) ||
            (cnt == 1 && fSz ≤ 3072 && (gSz ≤ 4096 || expNodesLeClean gd'.body 12288)))
        | none => false
      if cs.isEmpty then none else some (f, cs.take Inline.maxCertCallees)

private def produceKnownConRecUnrollClean (B : Inline.Budgets) (P : Program) (ctx : PhaseCtx)
    (maxNodes : Nat) : Inline.Round :=
  let recs := ctx.recs
  let scrutMasks : Src.NatMap (List Bool) :=
    Src.NatMap.ofList (P.globalList.filterMap fun (g, gd) =>
      if (recs.contains g || ctx.callsRecMap.getD g false) &&
          !Inline.isNoInlineKey B.noInline gd.key &&
          !Inline.hasDirectWrittenContract gd &&
          !P.roots.contains g &&
          (if maxNodes ≤ 4096 then ctx.sizeMap.getD g 0 ≤ maxNodes else expNodesLeClean gd.body maxNodes) then
        let sm := paramScrutinizedMask gd
        if sm.any id then some (g, sm) else none
      else none)
  ctx.calls.filterMap fun (f, calls) =>
    match P.global? f with
    | none => none
    | some gd =>
      let cs := (calls.foldl (init := ((.leaf : Src.NatSet), ([] : List GlobalId)))
        fun (seen, acc) (g, conMask) =>
          if g == f || seen.contains g then (seen, acc)
          else match scrutMasks.get? g, P.global? g with
            | some sm, some gdg =>
              let hitsScrutCon :=
                Inline.inlineAllowedFor B gd.key gdg.key &&
                sm.length == conMask.length &&
                (sm.zip conMask).any fun (s, c) => s && c
              if hitsScrutCon then (Src.NatSet.insert seen g, g :: acc) else (seen, acc)
            | _, _ => (seen, acc)).2.reverse
      if cs.isEmpty then none else some (f, cs.take Inline.maxCertCallees)

private def mergeRoundsClean (r1 r2 : Inline.Round) : Inline.Round :=
  let (byCaller, orderRev) := (r1 ++ r2).foldl
    (init := ((.leaf : Src.NatMap (List GlobalId)), ([] : List GlobalId)))
    fun (m, ord) (f, cs) =>
      match m.get? f with
      | none => (m.insert f (cs.take Inline.maxCertCallees), f :: ord)
      | some prev =>
        let merged := cs.foldl (init := prev) fun acc g =>
          if acc.contains g || acc.length ≥ Inline.maxCertCallees then acc else acc ++ [g]
        (m.insert f merged, ord)
  orderRev.reverse.filterMap fun f =>
    (byCaller.get? f).bind fun cs => if cs.isEmpty then none else some (f, cs)

private def produceLargeLitClean (B : Inline.Budgets) (P : Program) : Inline.Round :=
  let recs := Inline.directRecursive P
  let recStarSet : Src.NatSet :=
    P.globalList.foldl (init := .leaf) fun s (g, gd) =>
      if isRecStarKey gd.key then s.insert g else s
  let largeInl : Src.NatSet :=
    P.globalList.foldl (init := .leaf) fun s (g, gd) =>
      if !Inline.isNoInlineKey B.noInline gd.key &&
          !Walk.isDispatchKey gd.key &&
          !Inline.hasDirectWrittenContract gd &&
          !recs.contains g &&
          !(gd.body.sites.any recStarSet.contains) &&
          !P.roots.contains g &&
          expNodesLeClean gd.body 128 &&
          expHasLargeNat gd.body then
        s.insert g
      else s
  if largeInl.size == 0 then []
  else
    P.globalList.filterMap fun (f, gd) =>
      if Walk.isDispatchKey gd.key then none
      else
        let sites : Src.NatSet := gd.body.sites.foldl (fun s g => s.insert g) .leaf
        let refs := dedupIds gd.body.refs
        let cs := refs.filter fun g =>
          g != f && largeInl.contains g && match P.global? g with
            | some gd' =>
              Inline.inlineAllowedFor B gd.key gd'.key &&
              (gd'.ps.isEmpty || sites.contains g)
            | none => false
        if cs.isEmpty then none else some (f, cs.take Inline.maxCertCallees)

/-! ## Fast Per-Caller Validation & Smart Round Admission (`takeRoundSmartInfo`) -/

private def isTinyCallee (P : Program) (g : GlobalId) : Bool :=
  match P.global? g with
  | some gd => expNodesLeClean gd.body 8
  | none => false

private def hoCapOk (hoGrowthCap : Nat) (gdOld gdNew : GDef) : Bool :=
  if hoGrowthCap == 0 then true
  else if !Inline.hasFnOrApp gdNew.body || expNodesLeClean gdNew.body hoGrowthCap then true
  else
    let fnOld := countFnOnlyExp 0 gdOld.body
    let fnNew := countFnOnlyExp 0 gdNew.body
    decide (fnNew < fnOld) ||
    decide (expNodesUpToClean (maxGlobalNodes + 1) gdNew.body ≤
            expNodesUpToClean (maxGlobalNodes + 1) gdOld.body)

private def checkCallerAfterLoop (P : Program) (p : Shrink.Params) (effCap : Nat)
    (gdOld : GDef) : Nat → GDef → Nat → Bool × Bool
  | 0, cur, prevNodes =>
    if prevNodes ≤ 8192 then
      let ok := hoCapOk effCap gdOld cur
      (ok, !ok)
    else (false, false)
  | rem + 1, cur, _ =>
    match shrinkRoundClean P p.caseOfCase p.smallJoin cur with
    | .error _ => (false, false)
    | .ok (next, f) =>
      let nextNodes := expNodesUpToClean 14337 next.body
      if !(nextNodes ≤ 14336 &&
          expDepthUpToClean maxDepth maxGlobalNodes next.body ≤ maxDepth) then
        (false, false)
      else if f.total == 0 then
        let ok := hoCapOk effCap gdOld next
        (ok, !ok)
      else if nextNodes ≤ 2048 && hoCapOk effCap gdOld next then
        (true, false)
      else
        checkCallerAfterLoop P p effCap gdOld rem next nextNodes

private def checkCallerAfterInline (P : Program) (p : Shrink.Params) (effCap : Nat)
    (gdOld gd' : GDef) : Bool × Bool :=
  if expNodesLeClean gd'.body 1536 && hoCapOk effCap gdOld gd' then (true, false)
  else checkCallerAfterLoop P p effCap gdOld 6 gd' (expNodesUpToClean 14337 gd'.body)

private def callerFitsSub (P : Program) (p : Shrink.Params) (hoGrowthCap : Nat)
    (gd : GDef) (sub : List GlobalId) : Bool × Bool :=
  match globalClean { prog := P, inline := sub } gd with
  | .error _ => (false, false)
  | .ok (gd', _) =>
    if expNodesLeClean gd'.body maxGlobalNodes &&
        expDepthUpToClean maxDepth maxGlobalNodes gd'.body ≤ maxDepth then
      let effCap := if sub.all (isTinyCallee P) then 0 else hoGrowthCap
      checkCallerAfterInline P p effCap gd gd'
    else (false, false)

private def filterCallerFittingCore (P : Program) (p : Shrink.Params) (f : GlobalId)
    (cs : List GlobalId) (hoGrowthCap : Nat) (skipFullCheck : Bool) :
    Option (GlobalId × List GlobalId) × Bool :=
  match P.global? f with
  | none => (none, false)
  | some gd =>
    let (fullOk, fullHoRej) := if skipFullCheck then (false, false) else callerFitsSub P p hoGrowthCap gd cs
    if fullOk then (some (f, cs), false)
    else if cs.length ≤ 1 then (none, fullHoRej)
    else
      let calleeRank (g : GlobalId) : Nat :=
        match P.global? g with
        | some gdg =>
          (if Inline.hasFnOrApp gdg.body then 0 else 100000) + expNodesUpToClean 8192 gdg.body
        | none => 200000
      let ranked := cs.map fun g => (g, calleeRank g)
      let ordered := (ranked.toArray.qsort fun a b => a.2 < b.2).toList.map Prod.fst
      let (okCsRev, anyHoRej1) := ordered.foldl (init := ([], fullHoRej)) fun (acc, hr) c =>
        let (ok, hrc) := callerFitsSub P p hoGrowthCap gd [c]
        if ok then (c :: acc, hr) else (acc, hr || hrc)
      let okCs := okCsRev.reverse
      if okCs.isEmpty then (none, anyHoRej1)
      else
        let (allOk, allHr) := callerFitsSub P p hoGrowthCap gd okCs
        if allOk then (some (f, okCs), false)
        else
          let (best, anyHoRej2) := okCs.foldl (init := (([] : List GlobalId), anyHoRej1 || allHr))
            fun (acc, hr) c =>
              let cand := acc ++ [c]
              let (ok, hrc) := callerFitsSub P p hoGrowthCap gd cand
              if ok then (cand, hr) else (acc, hr || hrc)
          if best.isEmpty then (none, anyHoRej2) else (some (f, best), anyHoRej2)

private def tryInlineRound (P : Program) (r : Inline.Round) (cap : Nat) : Option Program :=
  if r.isEmpty || !Inline.checkCert r then none
  else match inlineRoundClean P r with
    | .ok (P1, _) => (checkReachableClean P1 cap).toOption
    | .error _ => none

private def tryInlineRaw (P : Program) (r : Inline.Round) (cap : Nat) : Option (Program × Program) :=
  if r.isEmpty || !Inline.checkCert r || r.length > P.size then none
  else match inlineRoundClean P r with
    | .ok (Q3, _) =>
      match checkReachableClean Q3 cap with
      | .ok P3 => some (Q3, P3)
      | .error _ => none
    | .error _ => none

private def binSearchRound (P : Program) (cap : Nat) (sorted : Inline.Round) :
    Nat → Nat → Nat → Option (Inline.Round × Program) → Option (Inline.Round × Program)
  | 0, _, _, best => best
  | fuel + 1, lo, hi, best =>
    if lo ≥ hi then best
    else
      let mid := (lo + hi + 1) / 2
      let pref := sorted.take mid
      match tryInlineRound P pref cap with
      | some P3 => binSearchRound P cap sorted fuel mid hi (some (pref, P3))
      | none => binSearchRound P cap sorted fuel lo (mid - 1) best

private def finishFitRound (P : Program) (cap : Nat) (rFit : Inline.Round) :
    Option (Inline.Round × Program) :=
  if rFit.isEmpty then none
  else match tryInlineRound P rFit cap with
    | some P3 => some (rFit, P3)
    | none =>
      let withSz := rFit.map fun e =>
        (e, ((P.global? e.1).map (fun gd => expNodesUpToClean 4096 gd.body)).getD 0)
      let sorted := (withSz.toArray.qsort fun a b => a.2 < b.2).toList.map Prod.fst
      binSearchRound P cap sorted 20 0 sorted.length none

private def takeRoundSmartInfo (p : Shrink.Params) (P : Program) (r : Inline.Round)
    (cap : Nat) (hoGrowthCap : Nat := 0) : Option (Inline.Round × Program) × Bool :=
  if r.isEmpty || !Inline.checkCert r then (none, false)
  else
    match tryInlineRaw P r cap with
    | some (Q3, P3) =>
      let (bad, anyHoRej0) := r.foldl (init := ((.leaf : Src.NatSet), false)) fun (acc, hr) (f, cs) =>
        match P.global? f, Q3.global? f with
        | some gdOld, some gd' =>
          let effCap := if cs.all (isTinyCallee P) then 0 else hoGrowthCap
          let (ok, hoRej) := checkCallerAfterInline Q3 p effCap gdOld gd'
          if ok then (acc, hr) else (Src.NatSet.insert acc f, hr || hoRej)
        | _, some gd' =>
          let (ok, _) := checkCallerAfterInline Q3 p 0 gd' gd'
          if ok then (acc, hr) else (Src.NatSet.insert acc f, hr)
        | _, none => (acc, hr)
      if bad.size == 0 then (some (r, P3), false)
      else
        let (rFitRev, anyHoRej) := r.foldl (init := ([], anyHoRej0)) fun (acc, hr) (f, cs) =>
          if bad.contains f then
            if cs.length ≤ 1 then (acc, hr)
            else
              let (mo, h) := filterCallerFittingCore P p f cs hoGrowthCap true
              match mo with
              | some pair => (pair :: acc, hr || h)
              | none => (acc, hr || h)
          else ((f, cs) :: acc, hr)
        (finishFitRound P cap rFitRev.reverse, anyHoRej)
    | none =>
      let (rFitRev, anyHoRej) := r.foldl (init := ([], false)) fun (acc, hr) (f, cs) =>
        let (mo, h) := filterCallerFittingCore P p f cs hoGrowthCap false
        match mo with
        | some pair => (pair :: acc, hr || h)
        | none => (acc, hr || h)
      (finishFitRound P cap rFitRev.reverse, anyHoRej)

private def takeFastBatchRound (P : Program) (r : Inline.Round) (cap : Nat) :
    Option (Inline.Round × Program) :=
  if r.isEmpty || !Inline.checkCert r then none
  else match tryInlineRound P r cap with
    | some P3 => some (r, P3)
    | none =>
      let sctx := SingleCallerCtx.ofProgram P
      let good := r.filter (postInlineCallerOk sctx P cap)
      if good.isEmpty then none
      else finishFitRound P cap good

private def wrapperInitLoop (B : Inline.Budgets) (sp : Shrink.Params) (cap : Nat) :
    Nat → Program → Program
  | 0, P => P
  | fuel + 1, P =>
    if IxCC.Anf.firstOrder P then P
    else
      let ctx := buildPhaseCtx P false
      let rw := produceWrapperAndCafClean B P ctx
      match (takeRoundSmartInfo sp P rw cap 0).1 with
      | some (_, P3) =>
        let (P4, _) := shrinkFixpointBounded sp 5000 cap 2 P3 false
        wrapperInitLoop B sp cap fuel (Prune.run P4)
      | none => P

/-! ## Post-P8 Optimization & `NatLib` Root-Group Separation -/

private def touchedSet (r : Inline.Round) : Src.NatSet :=
  r.foldl (init := .leaf) fun s (f, _) => s.insert f

private def inlinablePostP8Clean (maxSize : Nat) (recs : Src.NatSet) (gd : GDef) (g : GlobalId)
    (noInline : List IxCC.Key.GKey) : Bool :=
  !Inline.isNoInlineKey noInline gd.key &&
  !Walk.isDispatchKey gd.key &&
  !recs.contains g &&
  ((gd.ps.isEmpty && (Inline.hasFnOrApp gd.body ||
      (!Inline.hasArrAlloc gd.body && expNonTickNodesLeClean gd.body 16))) ||
    (!gd.ps.isEmpty && expNonTickNodesLeClean gd.body maxSize) ||
    (match gd.key with
     | .byName .. | .wrapper .. => true
     | _ => false))

private def producePostP8Clean (maxSize : Nat) (P : Program) (noInline : List IxCC.Key.GKey) :
    Inline.Round :=
  let recs := Inline.directRecursive P
  let inl : Src.NatMap Bool :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) => (g, inlinablePostP8Clean maxSize recs gd g noInline))
  P.globalList.filterMap fun (f, gd) =>
    if Walk.isDispatchKey gd.key then none
    else
      let sites : Src.NatSet := gd.body.sites.foldl (fun s g => s.insert g) .leaf
      let refs := dedupIds gd.body.refs
      let cs := refs.filter fun g =>
        g != f && (match P.global? g with
          | some gd' => inl.getD g false && (gd'.ps.isEmpty || sites.contains g)
          | none => false)
      if cs.isEmpty then none else some (f, cs.take Inline.maxCertCallees)

private def postP8InlineLoop (sp : Shrink.Params) (noInline : List IxCC.Key.GKey) (cap : Nat) :
    Nat → Program → Program
  | 0, P => P
  | fuel + 1, P =>
    let r := producePostP8Clean 128 P noInline
    if r.isEmpty || !Inline.checkCert r then P
    else match takeFastBatchRound P r cap with
      | none => P
      | some (_, P3) =>
        let (P4, _) := shrinkFixpointBounded sp 0 cap 2 P3 false
        postP8InlineLoop sp noInline cap fuel (Prune.run P4)

private def reachAnfLoop (P : Program) (stopAtDisp : Bool) :
    Nat → List GlobalId → Src.NatMap Unit → Src.NatMap Unit
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, g :: todo, seen =>
    if seen.contains g then reachAnfLoop P stopAtDisp fuel todo seen
    else
      let seen' := seen.insert g ()
      let more := match P.global? g with
        | some gd =>
          if stopAtDisp && Walk.isDispatchKey gd.key then []
          else (dedupIds gd.body.refs).filter fun r => !seen'.contains r
        | none => []
      reachAnfLoop P stopAtDisp fuel (more ++ todo) seen'

private def reachAnfFrom (P : Program) (seeds : List GlobalId)
    (stopAtDisp : Bool := false) : Src.NatMap Unit :=
  let total := P.globalList.foldl (fun n (_, gd) => n + gd.body.refs.length) 0
  reachAnfLoop P stopAtDisp (P.size + total + seeds.length + 16) seeds .leaf

private def isShared (userReach libReach : Src.NatMap Unit) (g : GlobalId) : Bool :=
  userReach.contains g && libReach.contains g

private def mkRoundSet (B : Inline.Budgets) (P : Program) (intoUsers : Bool)
    (userReach libReach : Src.NatMap Unit) (cands : Src.NatSet) : Inline.Round :=
  if cands.size == 0 then []
  else
    P.globalList.filterMap fun (f, gd) =>
      let callerOk :=
        if intoUsers then userReach.contains f && !libReach.contains f
        else libReach.contains f && !userReach.contains f
      if !callerOk || Walk.isDispatchKey gd.key then none
      else
        let sites : Src.NatSet := gd.body.sites.foldl (fun s g => s.insert g) .leaf
        let csRaw := (dedupIds gd.body.refs).filterMap fun g =>
          if g != f && cands.contains g then
            match P.global? g with
            | some gd' =>
              if Inline.inlineAllowedFor B gd.key gd'.key &&
                  (gd'.ps.isEmpty || sites.contains g) then
                some (expNodesUpToClean 512 gd'.body, g)
              else none
            | none => none
          else none
        let cs := ((csRaw.toArray.qsort fun a b =>
          if a.1 != b.1 then a.1 < b.1 else a.2 < b.2).toList.map Prod.snd).take
          Inline.maxCertCallees
        if cs.isEmpty then none else some (f, cs)

private def expandDispClosure (B : Inline.Budgets) (cur : Program)
    (libReach : Src.NatMap Unit) (recs : Src.NatSet) :
    Nat → Src.NatSet → Src.NatSet
  | 0, dispSet => dispSet
  | fuel + 1, dispSet =>
    let next := cur.globalList.foldl (init := dispSet) fun s (g, gd) =>
      if libReach.contains g && !s.contains g && !recs.contains g && !cur.roots.contains g &&
          !Inline.isNoInlineKey B.noInline gd.key &&
          !Inline.hasDirectWrittenContract gd &&
          expNodesLeClean gd.body 256 && gd.body.refs.any s.contains then
        s.insert g
      else s
    if next.size == dispSet.size then next
    else expandDispClosure B cur libReach recs fuel next

private def collapseDispBridges (B : Inline.Budgets) (p : Shrink.Params)
    (nUser cap : Nat) : Nat → Program → Program
  | 0, cur => cur
  | fuel + 1, cur =>
    let userReach := reachAnfFrom cur (cur.roots.take nUser) false
    let libReach := reachAnfFrom cur (cur.roots.drop nUser) true
    let recs := Inline.directRecursive cur
    let disp0 : Src.NatSet :=
      cur.globalList.foldl (init := .leaf) fun s (g, gd) =>
        if libReach.contains g && Walk.isDispatchKey gd.key then s.insert g else s
    if disp0.size == 0 then cur
    else
      let dispSet := expandDispClosure B cur libReach recs 5 disp0
      let bridges : Src.NatSet :=
        cur.globalList.foldl (init := .leaf) fun s (g, gd) =>
          if dispSet.contains g && !Walk.isDispatchKey gd.key then s.insert g else s
      if bridges.size == 0 then cur
      else
        let r := mkRoundSet B cur false userReach libReach bridges
        match takeFastBatchRound cur r cap with
        | none => cur
        | some (rA, Q3) =>
          collapseDispBridges B p nUser cap fuel (shrinkSubsetBounded p (touchedSet rA) 0 cap 2 Q3)

private def separateSmallBatch (B : Inline.Budgets) (p : Shrink.Params)
    (nUser cap : Nat) : Nat → Program → Program
  | 0, cur => cur
  | fuel + 1, cur =>
    let userReach := reachAnfFrom cur (cur.roots.take nUser) false
    let libReach := reachAnfFrom cur (cur.roots.drop nUser) true
    let recs := Inline.directRecursive cur
    let small : Src.NatSet :=
      cur.globalList.foldl (init := .leaf) fun s (g, gd) =>
        if isShared userReach libReach g && !recs.contains g && !cur.roots.contains g &&
            !Walk.isDispatchKey gd.key &&
            !Inline.isNoInlineKey B.noInline gd.key &&
            !Inline.hasDirectWrittenContract gd &&
            expNodesLeClean gd.body 256 then
          s.insert g
        else s
    if small.size == 0 then cur
    else
      let rLib := mkRoundSet B cur false userReach libReach small
      let rUsr := mkRoundSet B cur true userReach libReach small
      let picked :=
        match takeFastBatchRound cur rLib cap with
        | some res => some res
        | none => takeFastBatchRound cur rUsr cap
      match picked with
      | none => cur
      | some (rA, Q3) =>
        separateSmallBatch B p nUser cap fuel (shrinkSubsetBounded p (touchedSet rA) 0 cap 2 Q3)

private def tryFirstCand (B : Inline.Budgets) (cur : Program)
    (userReach libReach : Src.NatMap Unit) (cap : Nat) :
    List GlobalId → Option (Inline.Round × Program)
  | [] => none
  | g :: rest =>
    let one := Src.NatSet.insert .leaf g
    let rLib := mkRoundSet B cur false userReach libReach one
    let rUsr := mkRoundSet B cur true userReach libReach one
    match takeFastBatchRound cur rLib cap with
    | some res => some res
    | none =>
      match takeFastBatchRound cur rUsr cap with
      | some res => some res
      | none => tryFirstCand B cur userReach libReach cap rest

private def separateOneByOne (B : Inline.Budgets) (p : Shrink.Params)
    (nUser cap : Nat) : Nat → Program → Program
  | 0, cur => cur
  | fuel + 1, cur =>
    let userReach := reachAnfFrom cur (cur.roots.take nUser) false
    let libReach := reachAnfFrom cur (cur.roots.drop nUser) true
    let recs := Inline.directRecursive cur
    let cands : List (Nat × GlobalId) :=
      cur.globalList.filterMap fun (g, gd) =>
        if isShared userReach libReach g && !recs.contains g && !cur.roots.contains g &&
            !Walk.isDispatchKey gd.key &&
            !Inline.isNoInlineKey B.noInline gd.key &&
            !Inline.hasDirectWrittenContract gd then
          some (expNodesUpToClean maxGlobalNodes gd.body, g)
        else none
    if cands.isEmpty then cur
    else
      let ordered := (cands.toArray.qsort (fun a b => a.1 < b.1)).toList.map Prod.snd
      match tryFirstCand B cur userReach libReach cap ordered with
      | none => cur
      | some (rA, Q3) =>
        separateOneByOne B p nUser cap fuel (shrinkSubsetBounded p (touchedSet rA) 0 cap 2 Q3)

private def inlineTinyLibLoop (B : Inline.Budgets) (p : Shrink.Params)
    (nUser cap maxNodes : Nat) : Nat → Program → Program
  | 0, cur => cur
  | fuel + 1, cur =>
    let userReach := reachAnfFrom cur (cur.roots.take nUser) false
    let libReach := reachAnfFrom cur (cur.roots.drop nUser) true
    let recs := Inline.directRecursive cur
    let tiny : Src.NatSet :=
      cur.globalList.foldl (init := .leaf) fun s (g, gd) =>
        if libReach.contains g && !recs.contains g && !cur.roots.contains g &&
            !Walk.isDispatchKey gd.key &&
            !Inline.isNoInlineKey B.noInline gd.key &&
            !Inline.hasDirectWrittenContract gd &&
            expNodesLeClean gd.body maxNodes then
          s.insert g
        else s
    if tiny.size == 0 then cur
    else
      let rWrap := mkRoundSet B cur false userReach libReach tiny
      match takeFastBatchRound cur rWrap cap with
      | none => cur
      | some (rA, Q3) =>
        inlineTinyLibLoop B p nUser cap maxNodes fuel (shrinkSubsetBounded p (touchedSet rA) 0 cap 2 Q3)

mutual
private def remapGlobalsExp (m : Src.NatMap GlobalId) : Exp → Exp
  | .bind c b e => .bind c (remapGlobalsBind m b) (remapGlobalsExp m e)
  | .join n r b e => .join n r (remapGlobalsExp m b) (remapGlobalsExp m e)
  | .jump j as => .jump j as
  | .case x alts d => .case x (remapGlobalsAlts m alts) (remapGlobalsOpt m d)
  | .ret a => .ret a
  | .tick e => .tick (remapGlobalsExp m e)
  | .trap => .trap

private def remapGlobalsBind (m : Src.NatMap GlobalId) : Bind → Bind
  | .glob g => .glob (m.getD g g)
  | .call g as => .call (m.getD g g) as
  | .fn ps b => .fn ps (remapGlobalsExp m b)
  | b => b

private def remapGlobalsAlts (m : Src.NatMap GlobalId) : List Alt → List Alt
  | [] => []
  | .mk k n b :: rest => .mk k n (remapGlobalsExp m b) :: remapGlobalsAlts m rest

private def remapGlobalsOpt (m : Src.NatMap GlobalId) : Option Exp → Option Exp
  | none => none
  | some e => some (remapGlobalsExp m e)
end

/-! ## First-Order Specialization & Pre-P8 Recursive Root-Group Separation (`separateSharedRecPreP8`) -/

private inductive SRes (α : Type) where
  | ok (val : α) (st : Specialize.St)
  | err (msg : String)

private def chargeSpec (cost : Nat × Nat) (st : Specialize.St) : SRes Unit :=
  if st.work + cost.1 > Specialize.maxWork || st.nodes + cost.2 > Specialize.maxNodes then
    .err "specialize: work budget exhausted"
  else .ok () { st with work := st.work + cost.1, nodes := st.nodes + cost.2 }

private def resOpd (σ : List Opd) : Atom → Except String Opd
  | .var i =>
    match σ[i]? with
    | some o => .ok o
    | none => .error s!"walk: variable #{i} out of scope"
  | .lit l => .ok (.lit l)
  | .box => .ok .box

private def resOpdList (σ : List Opd) : List Atom → Except String (List Opd)
  | [] => .ok []
  | a :: as =>
    match resOpd σ a with
    | .error e => .error e
    | .ok o =>
      match resOpdList σ as with
      | .error e => .error e
      | .ok os => .ok (o :: os)

private def resAtom (σ : List Opd) (d : Nat) (a : Atom) : Except String Atom :=
  match resOpd σ a with
  | .error e => .error e
  | .ok o => .ok (o.atom d)

private def resAtomList (σ : List Opd) (d : Nat) : List Atom → Except String (List Atom)
  | [] => .ok []
  | a :: as =>
    match resAtom σ d a with
    | .error e => .error e
    | .ok a' =>
      match resAtomList σ d as with
      | .error e => .error e
      | .ok as' => .ok (a' :: as')

private def substRedirect (r? : Option Walk.Redirect) (σLen : Nat) (g : GlobalId)
    (as : List Atom) (os : List Opd) : Option (GlobalId × List Opd) :=
  match r? with
  | none => none
  | some r =>
    if r.g == g && Walk.fixedAt r σLen as then
      match Walk.redirectArgs r os with
      | some os' => some (r.spec, os')
      | none => none
    else none

private inductive SubTask where
  | exp (σ : List Opd) (d : Nat) (e : Exp)
  | alts (σ : List Opd) (d : Nat) (x' : Atom) (todo acc : List Alt) (dflt : Option Exp)

private def substWalk (r? : Option Walk.Redirect) : Nat → SubTask → Except String Exp
  | 0, _ => .error "walk: fuel"
  | fuel + 1, .alts σ d x' todo acc dflt =>
    match todo with
    | [] =>
      match dflt with
      | none => .ok (.case x' acc.reverse none)
      | some e0 =>
        match substWalk r? fuel (.exp σ d e0) with
        | .error err => .error err
        | .ok d' => .ok (.case x' acc.reverse (some d'))
    | .mk key n b :: rest =>
      match substWalk r? fuel (.exp (paramOpds d n ++ σ) (d + n) b) with
      | .error err => .error err
      | .ok b' => substWalk r? fuel (.alts σ d x' rest (.mk key n b' :: acc) dflt)
  | fuel + 1, .exp σ d e =>
    match e with
    | .trap => .ok .trap
    | .tick b =>
      match substWalk r? fuel (.exp σ d b) with
      | .error err => .error err
      | .ok b' => .ok (.tick b')
    | .ret a =>
      match resAtom σ d a with
      | .error err => .error err
      | .ok a' => .ok (.ret a')
    | .jump j as =>
      match resAtomList σ d as with
      | .error err => .error err
      | .ok as' => .ok (.jump j as')
    | .join n rec b body =>
      match substWalk r? fuel (.exp (paramOpds d n ++ σ) (d + n) b) with
      | .error err => .error err
      | .ok b' =>
        match substWalk r? fuel (.exp σ d body) with
        | .error err => .error err
        | .ok body' => .ok (.join n rec b' body')
    | .case x alts dflt =>
      match resAtom σ d x with
      | .error err => .error err
      | .ok x' => substWalk r? fuel (.alts σ d x' alts [] dflt)
    | .bind c b body =>
      let bRes : Except String Bind :=
        match b with
        | .atom a => (resAtom σ d a).map Bind.atom
        | .con cc as => (resAtomList σ d as).map (Bind.con cc)
        | .proj cc i x => (resAtom σ d x).map (Bind.proj cc i)
        | .prim p as => (resAtomList σ d as).map (Bind.prim p)
        | .glob g => .ok (.glob g)
        | .app f as =>
          match resAtom σ d f with
          | .error err => .error err
          | .ok f' => (resAtomList σ d as).map (Bind.app f')
        | .fn ps fb =>
          let n := ps.length
          (substWalk r? fuel (.exp (paramOpds d n ++ σ) (d + n) fb)).map (Bind.fn ps)
        | .call g as =>
          match resOpdList σ as with
          | .error err => .error err
          | .ok os =>
            match substRedirect r? σ.length g as os with
            | some (sp, os') => .ok (.call sp (Walk.atoms d os'))
            | none => .ok (.call g (Walk.atoms d os))
      match bRes with
      | .error err => .error err
      | .ok b' =>
        match substWalk r? fuel (.exp (.lvl d :: σ) (d + 1) body) with
        | .error err => .error err
        | .ok body' => .ok (.bind c b' body')

private def substFuel : Nat := 1 <<< 24

private def prologueClean (defs : Src.NatMap Specialize.Def) (m : List (Nat × Opd)) (t : Nat) :
    List Nat → Except String (List Bind × List (Nat × Opd))
  | [] => .ok ([], m)
  | l :: ls =>
    let bRes : Except String Bind :=
      match defs.get? l with
      | some (.con c fs) => .ok (Bind.con c (fs.map fun o => (Specialize.mapOpd defs m o).atom t))
      | some (.glob g) => .ok (Bind.glob g)
      | some (.fn df ps body _) =>
        let n := ps.length
        let captured := (List.range df).map fun j => Specialize.mapOpd defs m (.lvl (df - 1 - j))
        match substWalk none substFuel (.exp (paramOpds t n ++ captured) (t + n) body) with
        | .error e => .error e
        | .ok body' => .ok (Bind.fn ps body')
      | some (.pap fl _ _ _ as) =>
        .ok (Bind.app ((Specialize.mapOpd defs m (.lvl fl)).atom t)
          (as.map fun o => (Specialize.mapOpd defs m o).atom t))
      | _ => .error s!"specialize: level {l} has no definition"
    match bRes with
    | .error e => .error e
    | .ok b =>
      match prologueClean defs ((l, .lvl t) :: m) (t + 1) ls with
      | .error e => .error e
      | .ok (bs, m') => .ok (b :: bs, m')

private def buildSpecClean (defs : Src.NatMap Specialize.Def) (t : Specialize.Trees)
    (roots : List (Nat × Opd)) (g : GlobalId) (gd : GDef) (key : Key.GKey) (s : GlobalId) :
    Except String GDef :=
  let H := t.holes.length
  let m0 : List (Nat × Opd) := t.levelHoles.map fun (l, h) => (l, .lvl h)
  match prologueClean defs m0 H (Specialize.sortNats t.needed) with
  | .error e => .error e
  | .ok (pro, m) =>
    let n := gd.ps.length
    let σ := (List.range n).reverse.map fun i => Specialize.specParam defs roots m t i
    let r := Specialize.specRedirect defs roots m t g n s
    match substWalk (some r) substFuel (.exp σ (H + pro.length) gd.body) with
    | .error e => .error e
    | .ok body =>
      let ps := t.holes.map fun
        | .param i => gd.ps.getD i .many
        | _ => .many
      .ok { key, ps, result := gd.result, body := Specialize.binds pro body }

private def specializeClean (src : Program) (inv : Nat) (fkey : Key.GKey)
    (defs : Src.NatMap Specialize.Def) (d : Nat) (g : GlobalId) (gd : GDef)
    (mask : List Bool) (as : List Atom) (st : Specialize.St) :
    SRes (Option (GlobalId × List Atom)) :=
  let (t, keys, roots) := Specialize.siteTrees src defs fkey inv d mask as
  if t.holes.isEmpty || roots.all (fun (_, o) => match o with
      | .lvl l => (t.levelHoles.lookup l).isSome
      | .lit (.nat _) => false
      | _ => true) then
    .ok none st
  else
    let key := Key.GKey.spec gd.key keys
    let args := Specialize.siteArgs t d as
    match st.prog.globalList.find? (fun (_, gd') => decide (gd'.key = key)) with
    | some (s, gd') =>
      if src.size ≤ s then
        match buildSpecClean defs t roots g gd key s with
        | .error e => .err e
        | .ok spec =>
          if spec.ps.length == gd'.ps.length && spec.body.beq gd'.body then .ok (some (s, args)) st
          else .ok none st
      else .ok none st
    | none =>
      let s := st.prog.size
      match buildSpecClean defs t roots g gd key s with
      | .error e => .err e
      | .ok spec =>
        let gs := st.prog.globalList.map (fun (p : GlobalId × GDef) => p.2)
        .ok (some (s, args))
          { st with prog := st.prog.withGlobals (gs ++ [spec]), specs := st.specs + 1 }

private inductive RwTask where
  | exp (defs : Src.NatMap Specialize.Def) (d : Nat) (e : Exp)
  | alts (defs : Src.NatMap Specialize.Def) (d : Nat) (x : Atom) (todo acc : List Alt) (dflt : Option Exp)

private def treesWorkClean (defs : Src.NatMap Specialize.Def) (cap : Nat) :
    Nat → List Opd → Nat → Nat
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, o :: todo, acc =>
    if acc > cap then acc
    else
      match o with
      | .lvl l =>
        match defs.get? l with
        | some (.con _ fs) => treesWorkClean defs cap fuel (fs ++ todo) (acc + 1 + fs.length)
        | some (.fn df ps b _) =>
          let n := expNodesUpToClean cap b
          if acc + n > cap then acc + n + 1
          else
            let frees := b.free ps.length
            let k := frees.length
            if acc + n + k > cap then acc + n + k + 1
            else
              treesWorkClean defs cap fuel
                ((Specialize.dedup frees).map (fun j => Opd.lvl (df - 1 - j)) ++ todo)
                (acc + 1 + n + k)
        | some (.pap fl _ _ _ as) =>
          treesWorkClean defs cap fuel (.lvl fl :: as ++ todo) (acc + 2 + as.length)
        | _ => treesWorkClean defs cap fuel todo (acc + 1)
      | _ => treesWorkClean defs cap fuel todo (acc + 1)

private def siteCostClean (defs : Src.NatMap Specialize.Def) (d : Nat) (gd : GDef)
    (mask : List Bool) (as : List Atom) (size specs : Nat) : Nat × Nat :=
  let masked := ((as.map (·.opd d)).zip mask).filterMap fun (o, m) => if m then some o else none
  let v := min (treesWorkClean defs Specialize.maxTreeWork (Specialize.maxTreeWork + 2) masked 0)
    (Specialize.maxTreeWork + 1)
  let body := expNodesUpToClean Specialize.maxWork gd.body
  (3 * body + body * (body + v) + v * v + size + specs * (v + 1), body + v)

private def rewriteClean (src : Program) (inv : Nat) (fkey : Key.GKey)
    (D : List (GlobalId × List Bool)) : Nat → RwTask → Specialize.St → SRes Exp
  | 0, _, _ => .err "specialize: fuel"
  | fuel + 1, .alts defs d x todo acc dflt, st =>
    match todo with
    | [] =>
      match dflt with
      | none => .ok (.case x acc.reverse none) st
      | some e0 =>
        match rewriteClean src inv fkey D fuel (.exp defs d e0) st with
        | .err err => .err err
        | .ok d' st1 => .ok (.case x acc.reverse (some d')) st1
    | .mk key n b :: rest =>
      match rewriteClean src inv fkey D fuel (.exp (blankDefs defs d n) (d + n) b) st with
      | .err err => .err err
      | .ok b' st1 =>
        rewriteClean src inv fkey D fuel (.alts defs d x rest (.mk key n b' :: acc) dflt) st1
  | fuel + 1, .exp defs d e, st =>
    match e with
    | .bind c b body =>
      let (idx, st1) := match b with
        | .fn .. => (st.fns, { st with fns := st.fns + 1 })
        | _ => (0, st)
      let bRes : SRes Bind := match b with
        | .fn ps fb =>
          match rewriteClean src inv fkey D fuel (.exp (blankDefs defs d ps.length) (d + ps.length) fb) st1 with
          | .err err => .err err
          | .ok fb' st2 => .ok (.fn ps fb') st2
        | .call g as =>
          match D.lookup g, src.global? g with
          | some mask, some gd =>
            match chargeSpec (siteCostClean defs d gd mask as st1.prog.size st1.specs) st1 with
            | .err err => .err err
            | .ok () st2 =>
              if Specialize.fixedOk gd g mask then
                match specializeClean src inv fkey defs d g gd mask as st2 with
                | .err err => .err err
                | .ok (some (s, args)) st3 => .ok (.call s args) st3
                | .ok none st3 => .ok b st3
              else .ok b st2
          | _, _ => .ok b st1
        | _ => .ok b st1
      match bRes with
      | .err err => .err err
      | .ok b' st2 =>
        let df := match b with
          | .glob g => if ((src.arity? g).getD 0) > 0 then Specialize.Def.glob g else .blank
          | .app f as => Specialize.appDef src fkey inv d defs f as
          | _ => Specialize.defOf d defs c b idx
        match rewriteClean src inv fkey D fuel (.exp (defs.insert d df) (d + 1) body) st2 with
        | .err err => .err err
        | .ok body' st3 => .ok (.bind c b' body') st3
    | .join n r jb body =>
      match rewriteClean src inv fkey D fuel (.exp (blankDefs defs d n) (d + n) jb) st with
      | .err err => .err err
      | .ok jb' st1 =>
        match rewriteClean src inv fkey D fuel (.exp defs d body) st1 with
        | .err err => .err err
        | .ok body' st2 => .ok (.join n r jb' body') st2
    | .case x alts dflt =>
      rewriteClean src inv fkey D fuel (.alts defs d x alts [] dflt) st
    | .tick b =>
      match rewriteClean src inv fkey D fuel (.exp defs d b) st with
      | .err err => .err err
      | .ok b' st1 => .ok (.tick b') st1
    | other => .ok other st

private def runSpecLoop (cert : Specialize.Cert) (P : Program) :
    List (GlobalId × GDef) → Specialize.St → Except String Program
  | [], st => .ok st.prog
  | (f, gd) :: rest, st =>
    let D := (cert.decisions.filter (·.caller == f)).map fun d => (d.callee, d.mask)
    if D.isEmpty then runSpecLoop cert P rest st
    else
      let n := gd.ps.length
      match rewriteClean P cert.inv gd.key D (4 * expNodesUpToClean maxGlobalNodes gd.body + 64)
          (.exp (Src.NatMap.ofList ((List.range n).map (·, Specialize.Def.blank))) n gd.body)
          { st with fns := 0 } with
      | .err e => .error e
      | .ok body st1 =>
        let gs := st1.prog.globalList.map fun (g, gd') => if g == f then { gd' with body } else gd'
        runSpecLoop cert P rest { st1 with prog := st1.prog.withGlobals gs }

private def runSpecClean (cert : Specialize.Cert) (P : Program) : Except String Program :=
  runSpecLoop cert P P.globalList { prog := P }

private def specCallerShrinksLoop (P : Program) (p : Shrink.Params) :
    Nat → GDef → Nat → Bool
  | 0, _, prevNodes => prevNodes ≤ 8192
  | rem + 1, cur, _ =>
    match shrinkRoundClean P p.caseOfCase p.smallJoin cur with
    | .error _ => false
    | .ok (next, f) =>
      let nextNodes := expNodesUpToClean 14337 next.body
      if !(nextNodes ≤ 14336 &&
          expDepthUpToClean maxDepth maxGlobalNodes next.body ≤ maxDepth) then
        false
      else if f.total == 0 || nextNodes ≤ 2048 then true
      else specCallerShrinksLoop P p rem next nextNodes

private def specCallerShrinksFast (P : Program) (p : Shrink.Params) (gd : GDef) : Bool :=
  if expNodesLeClean gd.body 1536 &&
      expDepthUpToClean maxDepth maxGlobalNodes gd.body ≤ maxDepth then
    true
  else
    specCallerShrinksLoop P p 6 gd (expNodesUpToClean 14337 gd.body)

private def buildBaseKeyTrie (P : Program) : Defun.KeyTrie :=
  P.globalList.foldl (init := .empty) fun t (g, gd) =>
    t.add (Defun.gkeyCode gd.key) (gd.key, g)

private def specTouchedShrinkOk (p : Shrink.Params) (P : Program) (baseKeyTrie : Defun.KeyTrie)
    (ds : List Specialize.Decision) (S : Program) : Bool :=
  let newPairs : List (Key.GKey × GlobalId) :=
    (List.range (S.size - P.size)).filterMap fun k =>
      (S.global? (P.size + k)).map fun gd' => (gd'.key, P.size + k)
  if (Defun.firstEqualKeysT newPairs baseKeyTrie).isSome then false
  else
    let newOk := (List.range (S.size - P.size)).all fun k =>
      match S.global? (P.size + k) with
      | some gd' => specCallerShrinksFast S p gd'
      | none => true
    if !newOk then false
    else
      let callers := (ds.foldl (init := ((.leaf : Src.NatSet), ([] : List GlobalId)))
        fun (seen, acc) d =>
          if seen.contains d.caller then (seen, acc) else (Src.NatSet.insert seen d.caller, d.caller :: acc)).2
      callers.all fun f =>
        match P.global? f, S.global? f with
        | some gdOld, some gdNew =>
          specCallerShrinksFast S p gdNew || !specCallerShrinksFast P p gdOld
        | _, some gdNew => specCallerShrinksFast S p gdNew
        | _, none => true

private def takeSpecStepClean (p : Shrink.Params) (P : Program) (sc : Specialize.Cert) (cap : Nat) :
    Option Program :=
  if sc.decisions.isEmpty then none
  else
    match runSpecClean sc P with
    | .ok S =>
      if S.size == P.size then none
      else
        let baseKeyTrie := buildBaseKeyTrie P
        if specTouchedShrinkOk p P baseKeyTrie sc.decisions S then
          (checkReachableClean S cap).toOption
        else none
    | .error _ => none

private def countSharedRec (nUser : Nat) (Q : Program) : Nat :=
  let uR := reachAnfFrom Q (Q.roots.take nUser) false
  let lR := reachAnfFrom Q (Q.roots.drop nUser) true
  let dr := Inline.directRecursive Q
  Q.globalList.countP fun (g', gd') =>
    uR.contains g' && lR.contains g' && dr.contains g' &&
      !Q.roots.contains g' && !Walk.isDispatchKey gd'.key

private def tryRecMasks (sp : Shrink.Params) (cur : Program) (nUser cap inv beforeCnt : Nat)
    (g : GlobalId) (callers : List GlobalId) : List (List Bool) → Option Program
  | [] => none
  | mask :: rest =>
    let sc : Specialize.Cert :=
      { inv, decisions := callers.map fun f => { caller := f, callee := g, mask } }
    match takeSpecStepClean sp cur sc cap with
    | some P4 =>
      if countSharedRec nUser P4 < beforeCnt then some P4
      else tryRecMasks sp cur nUser cap inv beforeCnt g callers rest
    | none => tryRecMasks sp cur nUser cap inv beforeCnt g callers rest

private def tryRecSides (sp : Shrink.Params) (cur : Program) (nUser cap inv beforeCnt : Nat)
    (g : GlobalId) (maskCands : List (List Bool)) : List (List GlobalId) → Option Program
  | [] => none
  | callers :: rest =>
    match tryRecMasks sp cur nUser cap inv beforeCnt g callers maskCands with
    | some P4 => some P4
    | none => tryRecSides sp cur nUser cap inv beforeCnt g maskCands rest

private def trySeparateSharedRecs (sp : Shrink.Params) (cur : Program)
    (userReach libReach : Src.NatMap Unit) (nUser cap inv beforeCnt : Nat) :
    List (GlobalId × GDef) → Option Program
  | [] => none
  | (g, gd) :: rest =>
    let fm := Specialize.fixedMask g gd
    if !fm.any id then
      trySeparateSharedRecs sp cur userReach libReach nUser cap inv beforeCnt rest
    else
      let singleBitMasks : List (List Bool) :=
        if fm.countP id ≤ 1 then []
        else (List.range fm.length).filterMap fun i =>
          if fm.getD i false then some ((List.range fm.length).map (· == i)) else none
      let maskCands : List (List Bool) := fm :: singleBitMasks
      let libCallers : List GlobalId :=
        cur.globalList.filterMap fun (f, fgd) =>
          if libReach.contains f && !userReach.contains f && f != g &&
              !Walk.isDispatchKey fgd.key && fgd.body.sites.contains g then
            some f
          else none
      let userCallers : List GlobalId :=
        cur.globalList.filterMap fun (f, fgd) =>
          if userReach.contains f && !libReach.contains f && f != g &&
              !Walk.isDispatchKey fgd.key && fgd.body.sites.contains g then
            some f
          else none
      let sideCands : List (List GlobalId) :=
        [libCallers, userCallers].filter fun cs =>
          !cs.isEmpty && cs.length ≤ Specialize.maxCertDecisions
      match tryRecSides sp cur nUser cap inv beforeCnt g maskCands sideCands with
      | some P4 => some P4
      | none => trySeparateSharedRecs sp cur userReach libReach nUser cap inv beforeCnt rest

private def separateSharedRecLoop (B : Inline.Budgets) (sp : Shrink.Params)
    (nUser cap invBase : Nat) : Nat → Nat → Program → Program
  | 0, _, cur => cur
  | fuel + 1, round, cur =>
    let userReach := reachAnfFrom cur (cur.roots.take nUser) false
    let libReach := reachAnfFrom cur (cur.roots.drop nUser) true
    let directRecs := Inline.directRecursive cur
    let sharedRecs : List (GlobalId × GDef) :=
      cur.globalList.filter fun (g, gd) =>
        userReach.contains g && libReach.contains g &&
          directRecs.contains g && !cur.roots.contains g &&
          !Walk.isDispatchKey gd.key &&
          gd.ps.length ≤ Specialize.maxCertMask
    if sharedRecs.isEmpty then cur
    else
      let sharedRecSet : Src.NatSet :=
        sharedRecs.foldl (init := .leaf) fun s (g, _) => s.insert g
      let bridges : Src.NatSet :=
        cur.globalList.foldl (init := .leaf) fun s (h, hgd) =>
          if userReach.contains h && libReach.contains h &&
              !directRecs.contains h && !cur.roots.contains h &&
              !Walk.isDispatchKey hgd.key &&
              !Inline.isNoInlineKey B.noInline hgd.key &&
              !Inline.hasDirectWrittenContract hgd &&
              expNodesLeClean hgd.body 256 && hgd.body.sites.any sharedRecSet.contains then
            s.insert h
          else s
      let inlined? : Option Program :=
        if bridges.size == 0 then none
        else
          let rBridge : Inline.Round :=
            cur.globalList.filterMap fun (f, fgd) =>
              if !libReach.contains f || userReach.contains f || Walk.isDispatchKey fgd.key then none
              else
                let cs := (fgd.body.sites.foldl
                  (init := ((.leaf : Src.NatSet), ([] : List GlobalId)))
                  fun (seen, acc) h =>
                    if h != f && bridges.contains h && !seen.contains h then
                      match cur.global? h with
                      | some hgd =>
                        if Inline.inlineAllowedFor B fgd.key hgd.key then
                          (Src.NatSet.insert seen h, h :: acc)
                        else (seen, acc)
                      | none => (seen, acc)
                    else (seen, acc)).2.reverse.take Inline.maxCertCallees
                if cs.isEmpty then none else some (f, cs)
          if rBridge.isEmpty then none
          else
            match (takeRoundSmartInfo sp cur rBridge cap 0).1 with
            | some (r', P3) => some (shrinkSubsetBounded sp (touchedSet r') 0 cap 2 P3)
            | none => none
      match inlined? with
      | some P3 => separateSharedRecLoop B sp nUser cap invBase fuel (round + 1) P3
      | none =>
        match trySeparateSharedRecs sp cur userReach libReach nUser cap
            (invBase + round) sharedRecs.length sharedRecs with
        | some P4 => separateSharedRecLoop B sp nUser cap invBase fuel (round + 1) P4
        | none => cur

private def separateSharedRecPreP8 (B : Inline.Budgets) (sp : Shrink.Params)
    (nUser cap invBase : Nat) (P0 : Program) : Program :=
  if nUser == 0 || nUser ≥ P0.roots.length then P0
  else separateSharedRecLoop B sp nUser cap invBase 4 0 P0

private def cloneSharedForLib (nUser : Nat) (P : Program) : Program :=
  let userReach := reachAnfFrom P (P.roots.take nUser) false
  let libReach := reachAnfFrom P (P.roots.drop nUser) true
  let shared := P.globalList.filter fun (g, gd) =>
    userReach.contains g && libReach.contains g && !Walk.isDispatchKey gd.key
  if shared.isEmpty then P
  else
    let (remap, nextId) := shared.foldl
      (init := ((.leaf : Src.NatMap GlobalId), P.size))
      fun (m, nid) (g, _) => (m.insert g nid, nid + 1)
    let updatedOrig := P.globalList.map fun (g, gd) =>
      if libReach.contains g && !userReach.contains g && !Walk.isDispatchKey gd.key then
        (g, { gd with body := remapGlobalsExp remap gd.body })
      else (g, gd)
    let clones := shared.zipIdx.map fun ((g, gd), idx) =>
      let nid := remap.getD g (P.size + idx)
      (nid, { gd with key := IxCC.Key.GKey.entry gd.key nid,
                      body := remapGlobalsExp remap gd.body })
    let newRoots := P.roots.take nUser ++ (P.roots.drop nUser).map fun r => remap.getD r r
    Prune.run
      { P with
        globals := Src.NatMap.ofList (updatedOrig ++ clones)
        size := nextId
        roots := newRoots }

private def separateRootGroups (bInline0 : Inline.Budgets) (sp : Shrink.Params)
    (nUser cap : Nat) (P0 : Program) : Program × Bool :=
  if nUser == 0 || nUser ≥ P0.roots.length then (P0, false)
  else
    let noInline := Inline.expandNoInline bInline0 P0
    let B : Inline.Budgets := { bInline0 with noInline }
    let q1 := collapseDispBridges B sp nUser cap 6 P0
    let q2 := separateSmallBatch B sp nUser cap 8 q1
    let q3 := separateOneByOne B sp nUser cap 24 q2
    let q3b := separateSharedRecPreP8 B sp nUser cap 110 q3
    let q4 := cloneSharedForLib nUser q3b
    let q4b := collapseDispBridges B sp nUser cap 4 q4
    let q4c := inlineTinyLibLoop B sp nUser cap 16 12 q4b
    let q4d := inlineTinyLibLoop B sp nUser cap 64 8 q4c
    let lRf0 := reachAnfFrom q4d (q4d.roots.drop nUser) true
    let q4e := cloneSharedForLib nUser (Prune.run (shrinkMapFixpoint sp lRf0 cap 4 q4d))
    let q4f := inlineTinyLibLoop B sp nUser cap 24 8 q4e
    let lRf := reachAnfFrom q4f (q4f.roots.drop nUser) true
    let q5a := Prune.run (shrinkMapFixpoint sp lRf cap 4 q4f)
    let q5 := cloneSharedForLib nUser q5a
    let lFinal := reachAnfFrom q5 (q5.roots.drop nUser) true
    let hasDisp := q5.globalList.any fun (g, gd) =>
      lFinal.contains g && Walk.isDispatchKey gd.key
    (q5, hasDisp)

/-! ## Fallback Cascade for Stalled HO Phases -/

private def roundEq (r1 r2 : Inline.Round) : Bool :=
  r1 == r2

private def runHoFallback (B : Inline.Budgets) (sp : Shrink.Params) (P : Program)
    (ctx : PhaseCtx) (rAll : Inline.Round) (rAllHoRej : Bool) (cap : Nat) :
    Option Program :=
  let rw := produceSafeInlineClean B P ctx 1024 2048 16
  let (res1, rej1) :=
    if rw.isEmpty then (none, false)
    else if roundEq rw rAll then (none, rAllHoRej)
    else takeRoundSmartInfo sp P rw cap 5000
  match res1 with
  | some (_, p3) => some p3
  | none =>
    let rClosureRaw := Inline.produceClosureRound B P
    let rClosure := rClosureRaw.filterMap fun (f, cs) =>
      let cs' := cs.filter fun g =>
        ctx.hoMap.getD g false || ctx.dictBuilderMap.getD g false
      if cs'.isEmpty then none else some (f, cs')
    let (res2, rej2) :=
      if rClosure.isEmpty then (none, false)
      else if roundEq rClosure rAll then (none, rAllHoRej)
      else if roundEq rClosure rw then (none, false)
      else takeRoundSmartInfo sp P rClosure cap 5000
    match res2 with
    | some (_, p3) => some p3
    | none =>
      let tryRw0 :=
        if rej1 && !rw.isEmpty then (takeRoundSmartInfo sp P rw cap 0).1.map Prod.snd else none
      tryRw0.orElse fun _ =>
      let tryRc0 :=
        if rej2 && !rClosure.isEmpty then (takeRoundSmartInfo sp P rClosure cap 0).1.map Prod.snd else none
      tryRc0.orElse fun _ =>
      if rClosureRaw.isEmpty || roundEq rClosureRaw rClosure || roundEq rClosureRaw rw then none
      else if roundEq rClosureRaw rAll then
        if rAllHoRej then (takeRoundSmartInfo sp P rClosureRaw cap 0).1.map Prod.snd else none
      else
        let (res3, rej3) := takeRoundSmartInfo sp P rClosureRaw cap 5000
        match res3 with
        | some (_, p3) => some p3
        | none =>
          if rej3 then (takeRoundSmartInfo sp P rClosureRaw cap 0).1.map Prod.snd else none

private def prependByte (tag : UInt8) (bs : ByteArray) : ByteArray :=
  wAppend ((wEmpty (bs.size + 1)).push tag) bs

private def handleAnfShrink (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  if req.size < 2 then .error (2, "anfShrink: truncated request")
  else
    let mode := req.get! 0
    match decodeAnfOut (sliceBytes req 1 req.size) with
    | .error e => .error (2, e)
    | .ok inp =>
      let wantCells := (inp.flags &&& 0x08) == 0
      let rawCap := if wantCells then cellsBackCap else IxCC.Anf.maxBackWork
      let dictCap :=
        if wantCells && inp.nUser > 0 && inp.nUser < inp.anf.roots.length && rawCap > IxCC.Anf.maxBackWork then
          rawCap - rawCap / 8
        else rawCap
      let sp : Shrink.Params := { caseOfCase := 8, smallJoin := 2 }
      let bInline : Inline.Budgets := {}
      let (pOut, changed, flag2, tag) :=
        if mode == 0 then
          let (p0, _) := shrinkFixpointBounded sp 5000 dictCap 2 inp.anf false
          let p1 := Prune.run p0
          let p2 :=
            if IxCC.Anf.firstOrder p1 then p1
            else
              let rr := produceRecStarInitClean bInline p1 8192
              match (takeRoundSmartInfo sp p1 rr dictCap 0).1 with
              | some (_, q) => Prune.run (shrinkFixpointBounded sp 5000 dictCap 2 q false).1
              | none => p1
          let p3 := wrapperInitLoop bInline sp dictCap 2 p2
          (p3, true, IxCC.Anf.firstOrder p3, "init")
        else if mode == 1 then
          if IxCC.Anf.firstOrder inp.anf then
            let (p0, ch) := shrinkFixpointBounded sp 5000 dictCap 2 inp.anf false
            let p1 := Prune.run p0
            (p1, ch || p1.size != inp.anf.size, true, "ho")
          else
            let ctx := buildPhaseCtx inp.anf true
            let rr := produceRecStarHoClean bInline sp inp.anf 8192
            let ru := produceKnownConRecUnrollClean bInline inp.anf ctx 512
            let rc := produceClosureConsumerClean bInline inp.anf ctx 1024
            let rs := produceSafeInlineClean bInline inp.anf ctx 512 2048 16
            let rAll := mergeRoundsClean rr (mergeRoundsClean ru (mergeRoundsClean rc rs))
            let (rRes, rAllHoRej) := takeRoundSmartInfo sp inp.anf rAll dictCap 5000
            match rRes with
            | some (_, q) =>
              let (p2, _) := shrinkFixpointBounded sp 5000 dictCap 2 q false
              let p3 := Prune.run p2
              (p3, true, IxCC.Anf.firstOrder p3, "ho")
            | none =>
              let (pShr, shrCh) := shrinkFixpointBounded sp 5000 dictCap 2 inp.anf false
              if shrCh then
                let p3 := Prune.run pShr
                (p3, true, IxCC.Anf.firstOrder p3, "ho")
              else
                match runHoFallback bInline sp pShr ctx rAll rAllHoRej dictCap with
                | some q =>
                  let (p2, _) := shrinkFixpointBounded sp 5000 dictCap 2 q false
                  let p3 := Prune.run p2
                  (p3, true, IxCC.Anf.firstOrder p3, "ho")
                | none =>
                  let p3 := Prune.run pShr
                  (p3, p3.size != inp.anf.size, IxCC.Anf.firstOrder p3, "ho")
        else if mode == 2 then
          let (p0, _) := shrinkFixpointBounded sp 0 dictCap 2 inp.anf false
          let rl := produceLargeLitClean bInline p0
          let p1 := match takeFastBatchRound p0 rl dictCap with
            | some (_, q) => q
            | none => p0
          let (p2, _) := shrinkFixpointBounded sp 0 dictCap 4 p1 false
          let p3 := Prune.run p2
          let p4 :=
            if wantCells && inp.nUser > 0 && inp.nUser < p3.roots.length then
              let bSep : Inline.Budgets := { bInline with noInline := Inline.expandNoInline bInline p3 }
              Prune.run (separateSharedRecPreP8 bSep sp inp.nUser dictCap 100 p3)
            else p3
          (p4, false, IxCC.Anf.firstOrder p4, "final")
        else
          let (p0, _) := shrinkFixpointBounded sp 0 rawCap 4 inp.anf false
          let noInline := Inline.expandNoInline bInline p0
          let hasLibSplit := wantCells && inp.nUser > 0 && inp.nUser < p0.roots.length
          let postCap :=
            if hasLibSplit && rawCap > IxCC.Anf.maxBackWork then rawCap - rawCap / 8
            else rawCap
          let p1 := postP8InlineLoop sp noInline postCap 4 p0
          let rl := produceLargeLitClean { bInline with noInline } p1
          let p2 := match takeFastBatchRound p1 rl postCap with
            | some (_, q) => Prune.run (shrinkFixpointBounded sp 0 postCap 2 q false).1
            | none => Prune.run p1
          let (p3, hasDisp) :=
            if wantCells && inp.nUser > 0 && inp.nUser < p2.roots.length then
              separateRootGroups bInline sp inp.nUser rawCap p2
            else (Prune.run p2, false)
          (p3, false, hasDisp, "post")
      let statusByte : UInt8 := (if changed then 1 else 0) ||| (if flag2 then 2 else 0)
      let payload := prependByte statusByte (encodeAnfOut { inp with anf := pOut })
      .ok (s!"anfShrink({tag}): globals={pOut.size} st={statusByte} wire={payload.size}B", payload)

def stageAnfShrinkRun (req : ByteArray) : ByteArray :=
  match handleAnfShrink req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeError code msg

end IxCC.Bootstrap.SelfHost.StageAnfShrink
