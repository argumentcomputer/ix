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

private def callSiteCounts (P : Anf.Program) (live : Src.NatMap Unit) : Src.NatMap Nat :=
  P.globalList.foldl (fun m (f, gd) =>
    if live.contains f then
      gd.body.sites.foldl (fun m g => m.insert g (m.getD g 0 + 1)) m
    else m) .leaf

private def extCallerCounts (P : Anf.Program) (live : Src.NatMap Unit) : Src.NatMap Nat :=
  P.globalList.foldl (fun m (f, gd) =>
    if live.contains f then
      let (_, uniq) := gd.body.sites.foldl (init := ((.leaf : Src.NatSet), ([] : List Anf.GlobalId)))
        fun (seen, acc) g =>
          if g == f || seen.contains g then (seen, acc) else (Src.NatSet.insert seen g, g :: acc)
      uniq.foldl (fun m2 g => m2.insert g (m2.getD g 0 + 1)) m
    else m) .leaf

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

private def produceLargeLitInlineRound (B : Anf.Inline.Budgets) (P : Anf.Program) :
    Anf.Inline.Round :=
  let live := liveGlobals P
  let recs := Anf.Inline.recursive P
  let largeInl : Src.NatMap Bool :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) =>
      let ok :=
        !Anf.Inline.isNoInlineKey B.noInline gd.key &&
        !Anf.Inline.hasDirectWrittenContract gd &&
        !recs.contains g &&
        !callsRecStar P gd &&
        !P.roots.contains g &&
        gd.body.nodesLe 128 &&
        expHasLargeNat gd.body
      (g, ok))
  P.globalList.filterMap fun (f, gd) =>
    if !live.contains f then none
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

private def produceSafeInlineRound (B : Anf.Inline.Budgets) (P : Anf.Program) (hoCap : Nat)
    (forceInlineCIds : Src.NatSet := .leaf) (singleUseCap : Nat := 2048)
    (smallCap : Nat := 16) :
    Anf.Inline.Round :=
  let live := liveGlobals P
  let recs := Anf.Inline.recursive P
  let counts := callSiteCounts P live
  let isWrapKey (k : Key.GKey) : Bool :=
    match k with | .byName .. | .wrapper .. => true | _ => false
  let hoInl : Src.NatMap Bool :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) =>
      let cnt := counts.getD g 0
      let fnCnt := (Anf.Pipeline.countFn gd.body).1
      let isWrap := isWrapKey gd.key || isDictBuilder gd
      let ok :=
        !Anf.Inline.isNoInlineKey B.noInline gd.key &&
        !Anf.Inline.hasDirectWrittenContract gd &&
        !recs.contains g &&
        !callsRecStar P gd &&
        !(cnt > 1 && fnCnt ≥ 4 && !isWrap && !gd.ps.isEmpty) &&
        (gd.ps.isEmpty ||
          isWrap ||
          (expHasLargeNat gd.body && gd.body.nodesLe 64 && !P.roots.contains g) ||
          ((gkeyCId? gd.key).any forceInlineCIds.contains && gd.body.nodesLe 4096 && !P.roots.contains g) ||
          (Anf.Inline.hasFnOrApp gd.body && gd.body.nodesLe hoCap &&
            (cnt ≤ 1 || fnCnt == 0 || gd.body.nodesLe 32)))
      (g, ok))
  let singleUseInl : Src.NatMap Bool :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) =>
      let ok :=
        !Anf.Inline.isNoInlineKey B.noInline gd.key &&
        !Anf.Inline.hasDirectWrittenContract gd &&
        !recs.contains g &&
        !callsRecStar P gd &&
        counts.getD g 0 == 1 &&
        Anf.Inline.hasFnOrApp gd.body &&
        gd.body.nodesLe singleUseCap &&
        !P.roots.contains g
      (g, ok))
  let effSmallCap := min B.size smallCap
  let smallInl : Src.NatMap Bool :=
    if effSmallCap == 0 then .leaf
    else
      Src.NatMap.ofList (P.globalList.map fun (g, gd) =>
        let cnt := counts.getD g 0
        let fnCnt := (Anf.Pipeline.countFn gd.body).1
        let isWrap := isWrapKey gd.key
        let ok :=
          !Anf.Inline.isNoInlineKey B.noInline gd.key &&
          !Anf.Inline.hasDirectWrittenContract gd &&
          !recs.contains g &&
          !callsRecStar P gd &&
          !(cnt > 1 && fnCnt ≥ 4 && !isWrap && !gd.ps.isEmpty) &&
          gd.body.nodesLe effSmallCap
        (g, ok))
  P.globalList.filterMap fun (f, gd) =>
    if !live.contains f then none
    else
      let allowSmall := effSmallCap > 0 && gd.body.nodesLe 3072
      let allowSingle := gd.body.nodesLe 4096
      let sites : Std.HashSet Anf.GlobalId := gd.body.sites.foldl (·.insert ·) {}
      let refs := (gd.body.refs.foldl (init := (({} : Std.HashSet Anf.GlobalId), ([] : List Anf.GlobalId)))
        fun (seen, acc) g => if seen.contains g then (seen, acc) else (seen.insert g, g :: acc)).2.reverse
      let cs := refs.filter fun g =>
        g != f && (match P.global? g with
          | some gd' =>
            Anf.Inline.inlineAllowedFor B gd.key gd'.key &&
            (hoInl.getD g false ||
              (singleUseInl.getD g false && (allowSingle || gd'.body.nodesLe 256)) ||
              (allowSmall && smallInl.getD g false)) &&
            (gd'.ps.isEmpty || sites.contains g)
          | none => false)
      if cs.isEmpty then none else some (f, cs.take Anf.Inline.maxCertCallees)

private def produceWrapperAndCafInlineRound (B : Anf.Inline.Budgets) (P : Anf.Program) :
    Anf.Inline.Round :=
  let live := liveGlobals P
  let recs := Anf.Inline.recursive P
  let counts := callSiteCounts P live
  let wrapInl : Src.NatMap Bool :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) =>
      let ok :=
        !Anf.Inline.isNoInlineKey B.noInline gd.key &&
        !Anf.Inline.hasDirectWrittenContract gd &&
        !recs.contains g &&
        !callsRecStar P gd &&
        (gd.ps.isEmpty ||
          isDictBuilder gd ||
          (expHasLargeNat gd.body && gd.body.nodesLe 64 && !P.roots.contains g) ||
          (counts.getD g 0 == 1 && gd.body.nodesLe 32 && !P.roots.contains g) ||
          match gd.key with
          | .byName .. | .wrapper .. => true
          | _ => false)
      (g, ok))
  P.globalList.filterMap fun (f, gd) =>
    if !live.contains f then none
    else
      let sites : Std.HashSet Anf.GlobalId := gd.body.sites.foldl (·.insert ·) {}
      let refs := (gd.body.refs.foldl (init := (({} : Std.HashSet Anf.GlobalId), ([] : List Anf.GlobalId)))
        fun (seen, acc) g => if seen.contains g then (seen, acc) else (seen.insert g, g :: acc)).2.reverse
      let cs := refs.filter fun g =>
        g != f && wrapInl.getD g false && (match P.global? g with
          | some gd' =>
            Anf.Inline.inlineAllowedFor B gd.key gd'.key &&
            (gd'.ps.isEmpty || sites.contains g)
          | none => false)
      if cs.isEmpty then none else some (f, cs.take Anf.Inline.maxCertCallees)

private def produceRecStarInlineRound (B : Anf.Inline.Budgets) (P : Anf.Program)
    (tried : Std.HashSet (String × String)) (maxNodes : Nat) : Anf.Inline.Round :=
  let live := liveGlobals P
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
      let sorted := (cs.toArray.qsort fun a b =>
        ((P.global? a).map (·.body.nodesUpTo maxNodes)).getD 0 <
        ((P.global? b).map (·.body.nodesUpTo maxNodes)).getD 0).toList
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
    (maxNodes : Nat) : Anf.Inline.Round :=
  let live := liveGlobals P
  let recs := Anf.Inline.recursive P
  let counts := callSiteCounts P live
  P.globalList.filterMap fun (f, gd) =>
    if !live.contains f then none
    else
      let initDefs := blankDefs .leaf 0 gd.ps.length
      let calls := collectDictSpecExp P f initDefs gd.ps.length gd.body
      let cs := (calls.foldl (init := ((.leaf : Src.NatSet), ([] : List Anf.GlobalId)))
        fun (seen, acc) (g, _, _, _, _) =>
          if seen.contains g then (seen, acc) else (Src.NatSet.insert seen g, g :: acc)).2.reverse
      let cs := cs.filter fun g =>
        g != f && !recs.contains g && !P.roots.contains g &&
        (match P.global? g with
          | some gd' =>
            let cnt := counts.getD g 0
            let isWrap := match gd'.key with | .byName .. | .wrapper .. => true | _ => false
            Anf.Inline.inlineAllowedFor B gd.key gd'.key &&
            !Anf.Inline.hasDirectWrittenContract gd' &&
            !callsRecStar P gd' &&
            !(cnt > 1 && (Anf.Pipeline.countFn gd'.body).1 ≥ 4 && !isWrap && !gd'.ps.isEmpty) &&
            (gd'.body.nodesLe maxNodes || (cnt == 1 && gd.body.nodesLe 3072 && gd'.body.nodesLe 12288))
          | none => false)
      if cs.isEmpty then none else some (f, cs.take Anf.Inline.maxCertCallees)

private def produceKnownConRecUnrollRound (B : Anf.Inline.Budgets) (P : Anf.Program)
    (maxNodes : Nat) : Anf.Inline.Round :=
  let live := liveGlobals P
  let recs := Anf.Inline.recursive P
  let scrutMasks : Src.NatMap (List Bool) :=
    Src.NatMap.ofList (P.globalList.filterMap fun (g, gd) =>
      if (recs.contains g || callsRecStar P gd) &&
          !Anf.Inline.isNoInlineKey B.noInline gd.key &&
          !Anf.Inline.hasDirectWrittenContract gd &&
          !P.roots.contains g &&
          gd.body.nodesLe maxNodes then
        let sm := paramScrutinizedMask gd
        if sm.any id then some (g, sm) else none
      else none)
  P.globalList.filterMap fun (f, gd) =>
    if !live.contains f then none
    else
      let initDefs := blankDefs .leaf 0 gd.ps.length
      let calls := collectDictSpecExp P f initDefs gd.ps.length gd.body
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

private def shrinkCallerToFixed (P : Anf.Program) (p : Anf.Shrink.Params) (gd : Anf.GDef) :
    Option Anf.GDef := Id.run do
  let mut cur := gd
  for _ in [0:16] do
    match Anf.Shrink.round P p cur with
    | .error _ => return none
    | .ok (next, f) =>
      if !(next.body.nodesLe 14336 &&
          decide (next.body.depthUpTo Anf.maxDepth Anf.maxGlobalNodes ≤ Anf.maxDepth)) then
        return none
      if f.total == 0 then return some next
      cur := next
  return none

private def callerShrinksOk (P : Anf.Program) (p : Anf.Shrink.Params) (gd : Anf.GDef) : Bool :=
  (shrinkCallerToFixed P p gd).isSome

private def hoCapOk (hoGrowthCap : Nat) (gdOld gdNew : Anf.GDef) : Bool :=
  if hoGrowthCap == 0 then true
  else if !Anf.Inline.hasFnOrApp gdNew.body || gdNew.body.nodesLe hoGrowthCap then true
  else
    let fnOld := (Anf.Pipeline.countFn gdOld.body).1
    let fnNew := (Anf.Pipeline.countFn gdNew.body).1
    decide (fnNew < fnOld) ||
    decide (gdNew.body.nodesUpTo (Anf.maxGlobalNodes + 1) ≤ gdOld.body.nodesUpTo (Anf.maxGlobalNodes + 1))

private def filterCallerFitting (P : Anf.Program) (p : Anf.Shrink.Params)
    (f : Anf.GlobalId) (cs : List Anf.GlobalId) (hoGrowthCap : Nat := 0) :
    Option (Anf.GlobalId × List Anf.GlobalId) :=
  match P.global? f with
  | none => none
  | some gd =>
    let fits (sub : List Anf.GlobalId) : Bool :=
      match (Anf.Walk.global { prog := P, «inline» := sub } gd).run {} with
      | .error _ => false
      | .ok (gd', _) =>
        if gd'.body.nodesLe Anf.maxGlobalNodes &&
            decide (gd'.body.depthUpTo Anf.maxDepth Anf.maxGlobalNodes ≤ Anf.maxDepth) then
          match shrinkCallerToFixed P p gd' with
          | some gdShrunk => hoCapOk hoGrowthCap gd gdShrunk
          | none => false
        else false
    if fits cs then some (f, cs)
    else if cs.length ≤ 1 then none
    else
      let calleeRank (g : Anf.GlobalId) : Nat :=
        match P.global? g with
        | some gdg =>
          (if Anf.Inline.hasFnOrApp gdg.body then 0 else 100000) + gdg.body.nodesUpTo 8192
        | none => 200000
      let ordered := (cs.toArray.qsort fun a b => calleeRank a < calleeRank b).toList
      let okCs := ordered.filter fun c => fits [c]
      if okCs.isEmpty then none
      else if fits okCs then some (f, okCs)
      else
        let best := okCs.foldl (init := ([] : List Anf.GlobalId)) fun acc c =>
          let cand := acc ++ [c]
          if fits cand then cand else acc
        if best.isEmpty then none else some (f, best)

private def takeRoundSmart (B : Anf.Pipeline.Budgets) (P : Anf.Program) (r : Anf.Inline.Round)
    (backCap : Nat := Anf.maxBackWork) (hoGrowthCap : Nat := 0) :
    Option (Anf.Inline.Round × Anf.Program) :=
  if r.isEmpty || !Anf.Inline.checkCert r then none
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
        let callerSize (f : Anf.GlobalId) : Nat :=
          ((P.global? f).map (·.body.nodesUpTo 4096)).getD 0
        let sorted := (rFit.toArray.qsort fun a b => callerSize a.1 < callerSize b.1).toList
        binarySearchPrefix sorted tryOne
    match tryRaw r with
    | some (Q3, P3) =>
      let bad : Std.HashSet Anf.GlobalId :=
        r.foldl (init := {}) fun acc (f, _) =>
          match P.global? f, Q3.global? f with
          | some gdOld, some gd' =>
            match shrinkCallerToFixed Q3 p gd' with
            | some gdShrunk => if hoCapOk hoGrowthCap gdOld gdShrunk then acc else acc.insert f
            | none => acc.insert f
          | _, some gd' => if callerShrinksOk Q3 p gd' then acc else acc.insert f
          | _, none => acc
      if bad.isEmpty then some (r, P3)
      else
        let rFit := r.filterMap fun (f, cs) =>
          if bad.contains f then filterCallerFitting P p f cs hoGrowthCap else some (f, cs)
        finishFit rFit
    | none =>
      let rFit := r.filterMap fun (f, cs) => filterCallerFitting P p f cs hoGrowthCap
      finishFit rFit

private def produceDictSpecCert (B : Anf.Specialize.Budgets) (inv : Nat) (P : Anf.Program) :
    Anf.Specialize.Cert := Id.run do
  let live := liveGlobals P
  let recs := Anf.Inline.recursive P
  let extCallers := extCallerCounts P live
  let selfMasks : Src.NatMap (List Bool) :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) => (g, Anf.Specialize.fixedMask g gd))
  let hoMap : Src.NatMap Bool :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) => (g, Anf.Inline.hasFnOrApp gd.body))
  let fnCntMap : Src.NatMap Nat :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) => (g, (Anf.Pipeline.countFn gd.body).1))
  let sizeMap : Src.NatMap Nat :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) => (g, gd.body.nodesUpTo 4096))
  let mut byPair : Std.HashMap (Anf.GlobalId × Anf.GlobalId) (Nat × List Bool) := {}
  for (f, gd) in P.globalList do
    if !live.contains f then continue
    let initDefs := blankDefs .leaf 0 gd.ps.length
    let calls := collectDictSpecExp P f initDefs gd.ps.length gd.body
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
            else if dictFixed.any id then dictFixed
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

private def takeSpecStep (p : Anf.Shrink.Params) (P : Anf.Program) (sc : Anf.Specialize.Cert)
    (backCap : Nat := Anf.maxBackWork) :
    Option (Anf.Specialize.Cert × Anf.Program) :=
  if sc.decisions.isEmpty then none
  else
    let baseKeyTrie : Anf.Defun.KeyTrie :=
      P.globalList.foldl (init := .empty) fun t (g, gd) =>
        t.add (Anf.Defun.gkeyCode gd.key) (gd.key, g)
    let touchedShrinkOk (ds : List Anf.Specialize.Decision) (S : Anf.Program) : Bool :=
      let newPairs : List (Key.GKey × Anf.GlobalId) :=
        (List.range (S.size - P.size)).filterMap fun k =>
          (S.global? (P.size + k)).map fun gd' => (gd'.key, P.size + k)
      if (Anf.Defun.firstEqualKeysT newPairs baseKeyTrie).isSome then false
      else
        let newOk := (List.range (S.size - P.size)).all fun k =>
          match S.global? (P.size + k) with
          | some gd' => callerShrinksOk S p gd'
          | none => true
        if !newOk then false
        else
          let callers := (ds.foldl (init := ((.leaf : Src.NatSet), ([] : List Anf.GlobalId)))
            fun (seen, acc) d =>
              if seen.contains d.caller then (seen, acc) else (Src.NatSet.insert seen d.caller, d.caller :: acc)).2
          callers.all fun f =>
            match P.global? f, S.global? f with
            | some gdOld, some gdNew =>
              if callerShrinksOk P p gdOld then callerShrinksOk S p gdNew else true
            | _, some gdNew => callerShrinksOk S p gdNew
            | _, none => true
    let runOne (ds : List Anf.Specialize.Decision) : Option (Anf.Specialize.Cert × Anf.Program) :=
      if ds.isEmpty then none
      else
        let c : Anf.Specialize.Cert := { sc with decisions := ds }
        match Anf.Specialize.run c P with
        | .ok S =>
          if S.size == P.size || !touchedShrinkOk ds S then none
          else match Anf.Pipeline.checkReachable S backCap with
            | .ok P4 => some (c, P4)
            | .error _ => none
        | .error _ => none
    match runOne sc.decisions with
    | some r => some r
    | none =>
      let good := sc.decisions.filter fun d => (runOne [d]).isSome
      match runOne good with
      | some r => some r
      | none =>
        match binarySearchPrefix good runOne with
        | some (_, r) => some r
        | none => none

private def shrinkBounded (P : Anf.Program) (p : Anf.Shrink.Params)
    (hoGrowthCap : Nat) (gd : Anf.GDef) :
    Nat → Nat → Nat → Anf.Walk.Fires → Anf.GDef × Nat × Nat × Anf.Walk.Fires
  | 0, n, work, acc => (gd, n, work, acc)
  | budget + 1, n, work, acc =>
    match Anf.Shrink.round P p gd with
    | .error _ => (gd, n, work, acc)
    | .ok (gd', f) =>
      if f.total == 0 then (gd, n, work, acc)
      else
        let capBlocked : Bool :=
          decide (hoGrowthCap > 0) &&
          Anf.Inline.hasFnOrApp gd'.body &&
          !gd'.body.nodesLe hoGrowthCap &&
          decide (gd'.body.nodesUpTo (Anf.maxGlobalNodes + 1) > gd.body.nodesUpTo (Anf.maxGlobalNodes + 1)) &&
          !decide ((Anf.Pipeline.countFn gd'.body).1 < (Anf.Pipeline.countFn gd.body).1)
        if !capBlocked &&
            gd'.body.nodesLe Anf.maxGlobalNodes &&
            decide (gd'.body.depthUpTo Anf.maxDepth Anf.maxGlobalNodes ≤ Anf.maxDepth) &&
            decide (work + f.work ≤ Anf.maxStepWork) then
          shrinkBounded P p hoGrowthCap gd' budget (n + 1) (work + f.work) (acc.add f)
        else (gd, n, work, acc)

private def produceLiveShrink (B : Anf.Shrink.Budgets) (P : Anf.Program)
    (hoGrowthCap : Nat := 0) :
    Anf.Shrink.Cert × Anf.Program × Anf.Walk.Fires :=
  let live := liveGlobals P
  let rankedLive :=
    (P.globalList.filter (fun (g, _) => live.contains g)).toArray.qsort fun (g1, gd1) (g2, gd2) =>
      let ho1 := Anf.Inline.hasFnOrApp gd1.body
      let ho2 := Anf.Inline.hasFnOrApp gd2.body
      if ho1 != ho2 then ho1
      else
        let fn1 := (Anf.Pipeline.countFn gd1.body).1
        let fn2 := (Anf.Pipeline.countFn gd2.body).1
        if fn1 != fn2 then fn1 > fn2
        else g1 > g2
  let (shrunkMap, roundMap, totalFires, _) :=
    rankedLive.foldl (init := ((.leaf : Src.NatMap Anf.GDef), (.leaf : Src.NatMap Nat), ({} : Anf.Walk.Fires), 0))
      fun (gm, rm, fires, work) (g, gd) =>
        let (gd', n, work', f) := shrinkBounded P B.params hoGrowthCap gd B.rounds 0 work {}
        (gm.insert g gd', rm.insert g n, fires.add f, work')
  let globals' := Src.NatMap.ofList (P.globalList.map fun (g, gd) => (g, shrunkMap.getD g gd))
  let P' := { P with globals := globals' }
  let cert := (List.range P.size).map fun g => roundMap.getD g 0
  (cert, P', totalFires)

private def produceShrinkAll (B : Anf.Shrink.Budgets) (P : Anf.Program) :
    Except String (Anf.Shrink.Cert × Anf.Program) :=
  let (shrunkMap, roundMap, _) :=
    P.globalList.foldl (init := ((.leaf : Src.NatMap Anf.GDef), (.leaf : Src.NatMap Nat), 0))
      fun (gm, rm, work) (g, gd) =>
        let (gd', n, work', _) := shrinkBounded P B.params 0 gd B.rounds 0 work {}
        (gm.insert g gd', rm.insert g n, work')
  let globals' := Src.NatMap.ofList (P.globalList.map fun (g, gd) => (g, shrunkMap.getD g gd))
  let P' := { P with globals := globals' }
  let cert := (List.range P.size).map fun g => roundMap.getD g 0
  .ok (cert, P')

private def liveShrinkFixpoint (B : Anf.Pipeline.Budgets) (reserve : Nat) :
    Nat → Anf.Program → Array Anf.Pipeline.Step → Array (String × Anf.Program) →
      Anf.Walk.Fires → (cap : Nat := Anf.maxBackWork) → (hoGrowthCap : Nat := 0) →
      Anf.Program × Array Anf.Pipeline.Step × Array (String × Anf.Program) × Anf.Walk.Fires
  | 0, P, steps, stages, fires, _, _ => (P, steps, stages, fires)
  | fuel + 1, P, steps, stages, fires, cap, hoGrowthCap =>
    if steps.size + reserve > Anf.Pipeline.maxSteps then (P, steps, stages, fires)
    else
      let (c, P2, f) := produceLiveShrink B.shrink P hoGrowthCap
      if c.all (· == 0) then (P, steps, stages, fires)
      else
        match Anf.Pipeline.checkGlobalNodes P2 cap with
        | .error _ => (P, steps, stages, fires)
        | .ok P2 =>
          liveShrinkFixpoint B reserve fuel P2 (steps.push (.shrink c)) (stages.push ("P2", P2))
            (fires.add f) cap hoGrowthCap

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
      let good := r.filter fun pair => (tryOne [pair]).isSome
      match tryOne good with
      | some P3 => some (good, P3)
      | none => binarySearchPrefix good tryOne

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
      let good := r.filter fun pair => (tryOne [pair]).isSome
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

/-- Dictionary- and recursor-specializing ANF certificate producer. Emits a
standard `Anf.Pipeline.Trace` whose `cert` is replayed by unmodified
`Anf.Pipeline.run`. -/
def produce (B0 : Anf.Pipeline.Budgets) (L : Lam.Program)
    (backCap : Nat := Anf.maxBackWork)
    (forceInlineCIds : Src.NatSet := .leaf) :
    Except String Anf.Pipeline.Trace := do
  let B : Anf.Pipeline.Budgets :=
    { B0 with shrink := { B0.shrink with params := preShrinkParams } }
  let postShrinkParams : Anf.Shrink.Params :=
    { caseOfCase := 256, smallJoin := Anf.Shrink.maxCertSmallJoin }
  let Bpost : Anf.Pipeline.Budgets :=
    { B0 with shrink := { B0.shrink with params := postShrinkParams } }
  let p0 ← Anf.Pipeline.checkLamNodes L >>= Anf.convert
  let p1 ← Anf.Pipeline.checkGlobalNodes p0 backCap
  let mut P := p1
  let mut steps : Array Anf.Pipeline.Step := #[]
  let mut stages : Array (String × Anf.Program) := #[("P1", p1)]
  let mut fires : Anf.Walk.Fires := {}
  let (c, P2, f) := produceLiveShrink B.shrink P 5000
  P ← Anf.Pipeline.checkGlobalNodes P2 backCap
  fires := fires.add f
  steps := steps.push (.shrink c); stages := stages.push ("P2", P)
  P := Anf.Prune.run P
  steps := steps.push .prune; stages := stages.push ("prune", P)
  let applyShrink (reserve maxRounds : Nat) (P0 : Anf.Program) (steps0 : Array Anf.Pipeline.Step)
      (stages0 : Array (String × Anf.Program)) (fires0 : Anf.Walk.Fires) :
      Anf.Program × Array Anf.Pipeline.Step × Array (String × Anf.Program) × Anf.Walk.Fires :=
    liveShrinkFixpoint B reserve maxRounds P0 steps0 stages0 fires0 backCap 5000
  let mut triedRecStars : Std.HashSet (String × String) := {}
  if !liveFirstOrder P (liveGlobals P) && steps.size + 5 ≤ Anf.Pipeline.maxSteps then
    let rr := produceRecStarInlineRound B.inline P triedRecStars 8192
    if let some (r', P3) := takeRoundSmart B P rr backCap then
      triedRecStars := recordTriedRecStars P r' triedRecStars
      steps := steps.push (.inline r'); stages := stages.push ("P3", P3)
      (P, steps, stages, fires) := applyShrink 4 1 P3 steps stages fires
  for _ in [0:2] do
    if liveFirstOrder P (liveGlobals P) || steps.size + 5 > Anf.Pipeline.maxSteps then break
    let rw := produceWrapperAndCafInlineRound B.inline P
    let some (r', P3) := takeRoundSmart B P rw backCap | break
    steps := steps.push (.inline r'); stages := stages.push ("P3", P3)
    (P, steps, stages, fires) := applyShrink 4 1 P3 steps stages fires
  for phase in [0:20] do
    if liveFirstOrder P (liveGlobals P) || steps.size + 7 > Anf.Pipeline.maxSteps then break
    let mut madeProgress := false
    let sc := produceDictSpecCert B.spec phase P
    if let some (sc', P4) := takeSpecStep B.shrink.params P sc backCap then
      P := P4
      steps := steps.push (.specialize sc'); stages := stages.push ("P4", P)
      madeProgress := true
    if !liveFirstOrder P (liveGlobals P) && steps.size + 5 ≤ Anf.Pipeline.maxSteps then
      let rr := produceRecStarInlineRound B.inline P triedRecStars 8192
      let ru := produceKnownConRecUnrollRound B.inline P 512
      let rc := produceClosureConsumerRound B.inline P 1024
      let rs := produceSafeInlineRound B.inline P 512 forceInlineCIds 2048
      let rAll := mergeRounds rr (mergeRounds ru (mergeRounds rc rs))
      if let some (r', P3) := takeRoundSmart B P rAll backCap 5000 then
        triedRecStars := recordTriedRecStars P r' triedRecStars
        P := P3
        steps := steps.push (.inline r'); stages := stages.push ("P3", P)
        madeProgress := true
    if madeProgress then
      (P, steps, stages, fires) := applyShrink 4 1 P steps stages fires
    else
      if steps.size + 6 ≤ Anf.Pipeline.maxSteps then
        let rw := produceSafeInlineRound B.inline P 1024 forceInlineCIds
        let rClosureRaw := Anf.Inline.produceClosureRound B.inline P
        let rClosure := rClosureRaw.filterMap fun (f, cs) =>
          let cs' := cs.filter fun g =>
            match P.global? g with
            | some gd' => Anf.Inline.hasFnOrApp gd'.body || isDictBuilder gd'
            | none => false
          if cs'.isEmpty then none else some (f, cs')
        let fallback :=
          (takeRoundSmart B P rw backCap 5000).orElse fun _ =>
          (takeRoundSmart B P rClosure backCap 5000).orElse fun _ =>
          (takeRoundSmart B P rw backCap).orElse fun _ =>
          (takeRoundSmart B P rClosure backCap).orElse fun _ =>
          (takeRoundSmart B P rClosureRaw backCap 5000).orElse fun _ =>
            takeRoundSmart B P rClosureRaw backCap
        if let some (r', P3) := fallback then
          steps := steps.push (.inline r'); stages := stages.push ("P3", P3)
          (P, steps, stages, fires) := applyShrink 5 1 P3 steps stages fires
        else
          break
      else
        break
  if steps.size + 4 ≤ Anf.Pipeline.maxSteps then
    (P, steps, stages, fires) := liveShrinkFixpoint B 4 2 P steps stages fires backCap
  if steps.size + 3 ≤ Anf.Pipeline.maxSteps then
    let rl := produceLargeLitInlineRound B.inline P
    if !rl.isEmpty then
      if let some (r', P3) := takeLargeLitRound B.shrink.params P rl backCap then
        P := P3
        steps := steps.push (.inline r'); stages := stages.push ("P3", P)
  if steps.size + 2 ≤ Anf.Pipeline.maxSteps then
    (P, steps, stages, fires) := liveShrinkFixpoint B 2 4 P steps stages fires backCap
  if steps.size + 1 ≤ Anf.Pipeline.maxSteps then
    P := Anf.Prune.run P
    steps := steps.push .prune; stages := stages.push ("prune", P)
  let (post, postOut) : Option Anf.Pipeline.PostCert × Option Anf.Program :=
    if Anf.firstOrder P then (none, none)
    else match Anf.defun P backCap with
      | .ok Q8 =>
        let (pc0, Qout0) :=
          open Anf.Pipeline in
          producePostBy Bpost.shrink.params
          (produceShrinkAll Bpost.shrink)
          P.size Q8 (Anf.Inline.expandNoInline B.inline Q8) backCap
        let (pc, Qout) :=
          if pc0.steps.length + 3 ≤ Anf.Pipeline.maxPostSteps then
            let rl := produceLargeLitInlineRound B.inline Qout0
            match takePostLargeLitRound Bpost.shrink.params Qout0 rl backCap with
            | none => (pc0, Qout0)
            | some (r', Q1) =>
              let (steps1, Q2) : List Anf.Pipeline.PostStep × Anf.Program :=
                match produceShrinkAll Bpost.shrink Q1 with
                | .ok (c, _) =>
                  if c.any (· > 0) && c.length ≤ Q1.size && Anf.Shrink.checkCert c then
                    match Anf.Pipeline.PostStep.run Bpost.shrink.params (.shrink c) Q1 backCap with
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

private def reachFrom (P : Anf.Program) (roots : List Anf.GlobalId) : Src.NatMap Unit :=
  let total := P.globalList.foldl (fun n (_, gd) => n + gd.body.refs.length) 0
  Anf.Prune.reach P (P.size + total + roots.length + 1) roots .leaf

private def produceSubsetShrink (B : Anf.Shrink.Budgets) (P : Anf.Program)
    (subset : Anf.GlobalId → Bool) :
    Anf.Shrink.Cert × Anf.Program × Anf.Walk.Fires :=
  let ranked :=
    (P.globalList.filter (fun (g, _) => subset g)).toArray.qsort fun (g1, gd1) (g2, gd2) =>
      let s1 := gd1.body.nodesUpTo 16385
      let s2 := gd2.body.nodesUpTo 16385
      if s1 != s2 then s1 < s2 else g1 < g2
  let (shrunkMap, roundMap, totalFires, _) :=
    ranked.foldl (init := ((.leaf : Src.NatMap Anf.GDef), (.leaf : Src.NatMap Nat), ({} : Anf.Walk.Fires), 0))
      fun (gm, rm, fires, work) (g, gd) =>
        let (gd', n, work', f) := shrinkBounded P B.params 0 gd B.rounds 0 work {}
        (gm.insert g gd', rm.insert g n, fires.add f, work')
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
  for _ in [0:16] do
    if steps.size + 3 > Anf.Pipeline.maxPostSteps then break
    let userReach := reachFrom Q (Q.roots.take nUser)
    let libReach := reachFrom Q (Q.roots.drop nUser)
    let recs := Anf.Inline.recursive Q
    let sharedCands : List (Anf.GlobalId × Nat) :=
      Q.globalList.filterMap fun (g, gd) =>
        if userReach.contains g && libReach.contains g && !recs.contains g &&
            !Q.roots.contains g && !Anf.Walk.isDispatchKey gd.key &&
            !Anf.Inline.isNoInlineKey noInline gd.key &&
            !Anf.Inline.hasDirectWrittenContract gd && gd.body.nodesLe 1024 then
          some (g, gd.body.nodesUpTo 1025)
        else none
    if sharedCands.isEmpty then break
    let ordered := (sharedCands.toArray.qsort fun a b =>
      if a.2 != b.2 then a.2 < b.2 else a.1 < b.1).toList
    let mkRound (pickCaller : Anf.GlobalId → Bool) (g : Anf.GlobalId) : Anf.Inline.Round :=
      match Q.global? g with
      | none => []
      | some gdG =>
        Q.globalList.filterMap fun (f, gd) =>
          if pickCaller f && f != g && !Anf.Walk.isDispatchKey gd.key &&
              gd.body.sites.contains g && Anf.Inline.inlineAllowedFor inlineB gd.key gdG.key then
            some (f, [g])
          else none
    let tryRound (r : Anf.Inline.Round) : Option Anf.Program :=
      if r.isEmpty || !Anf.Inline.checkCert r then none
      else (Anf.Pipeline.PostStep.run p (.inline r) Q backCap).toOption
    let mut picked : Option (Anf.Inline.Round × Anf.Program) := none
    for (g, _) in ordered do
      let rLib := mkRound (fun f => libReach.contains f && !userReach.contains f) g
      let rUser := mkRound (fun f => userReach.contains f && !libReach.contains f) g
      let (r1, r2) := if rLib.length ≤ rUser.length then (rLib, rUser) else (rUser, rLib)
      match tryRound r1 with
      | some Q3 => picked := some (r1, Q3)
      | none =>
        match tryRound r2 with
        | some Q3 => picked := some (r2, Q3)
        | none => pure ()
      if picked.isSome then break
    let some (r, Q3) := picked | break
    anyChange := true
    steps := steps.push (.inline r)
    Q := Q3
    match produceShrinkAll shrinkB Q with
    | .ok (c, _) =>
      if c.any (· > 0) && c.length ≤ Q.size && Anf.Shrink.checkCert c then
        match Anf.Pipeline.PostStep.run p (.shrink c) Q backCap with
        | .ok Q' =>
          Q := Q'
          steps := steps.push (.shrink c)
        | .error _ => pure ()
    | .error _ => pure ()
    let Qp := Anf.Prune.run Q
    if Qp.size < Q.size then
      Q := Qp
      steps := steps.push .prune
  if !anyChange then return tr
  let pc' : Anf.Pipeline.PostCert := { pc with steps := steps.toList }
  if !Anf.Pipeline.checkPostCert pc' || !Anf.firstOrder Q then return tr
  match Anf.Pipeline.checkGlobalNodes Q backCap with
  | .ok Q' => return { tr with cert := { tr.cert with post := some pc' }, postOut := some Q' }
  | .error _ => return tr

end IxCC.Anf.DictSpec
