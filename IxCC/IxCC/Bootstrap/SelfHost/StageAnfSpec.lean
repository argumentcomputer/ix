import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.AnfCodec
import IxCC.Bootstrap.SelfHost.AnfWalkClean
import IxCC.Anf.Specialize
import IxCC.Anf.Shrink
import IxCC.Anf.Inline
import IxCC.Anf.Defun
import IxCC.Anf.Prune
import IxCC.Anf.WellFormed

/-!
# Self-Hosted Compiler Stage: First-Order ANF Specialization (`phaseByte ++ AnfOut` → `statusByte ++ AnfOut`)

100% `StateT`-free, `IxCC.Anf.Walk.walk`-free, `Specialize.rewrite`-free specialization stage:
- Pure first-order substitution + redirect pass (`substWalk`) with ZERO `Kont`/`Fires`.
- Dictionary & higher-order specialization oracle (`produceSpecClean`) matching
  `IxCC.Anf.DictSpec.produceDictSpecCert` (linear-time `directRecursive`, `fnCnt`/`fnBonus`
  prioritization, `sz > 64` guard on non-recursive dictionary callees, `O(log N)` nested
  `NatMap` pair merging).
- Smart batch admission (`takeSpecStepClean`) matching `IxCC.Anf.DictSpec.takeSpecStep`:
  verifies `S.size > P.size` (never reports `ch=true` on a no-op), checks key uniqueness via
  `Anf.Defun.KeyTrie`, validates `callerShrinksFast` on new specializations and modified
  callers, and falls back to per-decision `SingleSpecCtx` filtering + binary-search prefix
  when a full batch overflows budgets.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageAnfSpec

open IxCC
open IxCC.Ixon
open IxCC.Anf
open IxCC.Anf.Specialize
open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.AnfCodec
open IxCC.Bootstrap.SelfHost.AnfWalkClean

private inductive SRes (α : Type) where
  | ok (val : α) (st : St)
  | err (msg : String)

private def chargeSpec (cost : Nat × Nat) (st : St) : SRes Unit :=
  if st.work + cost.1 > IxCC.Anf.Specialize.maxWork ||
      st.nodes + cost.2 > IxCC.Anf.Specialize.maxNodes then
    .err "specialize: work budget exhausted"
  else .ok () { st with work := st.work + cost.1, nodes := st.nodes + cost.2 }

/-! ## Compact Pure Substitution + Redirect Walk (Zero `Anf.Walk.walk`) -/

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

private def prologueClean (defs : Src.NatMap Def) (m : List (Nat × Opd)) (t : Nat) :
    List Nat → Except String (List Bind × List (Nat × Opd))
  | [] => .ok ([], m)
  | l :: ls =>
    let bRes : Except String Bind :=
      match defs.get? l with
      | some (.con c fs) => .ok (Bind.con c (fs.map fun o => (mapOpd defs m o).atom t))
      | some (.glob g) => .ok (Bind.glob g)
      | some (.fn df ps body _) =>
        let n := ps.length
        let captured := (List.range df).map fun j => mapOpd defs m (.lvl (df - 1 - j))
        match substWalk none substFuel (.exp (paramOpds t n ++ captured) (t + n) body) with
        | .error e => .error e
        | .ok body' => .ok (Bind.fn ps body')
      | some (.pap fl _ _ _ as) =>
        .ok (Bind.app ((mapOpd defs m (.lvl fl)).atom t) (as.map fun o => (mapOpd defs m o).atom t))
      | _ => .error s!"specialize: level {l} has no definition"
    match bRes with
    | .error e => .error e
    | .ok b =>
      match prologueClean defs ((l, .lvl t) :: m) (t + 1) ls with
      | .error e => .error e
      | .ok (bs, m') => .ok (b :: bs, m')

private def buildSpecClean (defs : Src.NatMap Def) (t : Trees)
    (roots : List (Nat × Opd)) (g : GlobalId) (gd : GDef) (key : Key.GKey) (s : GlobalId) :
    Except String GDef :=
  let H := t.holes.length
  let m0 : List (Nat × Opd) := t.levelHoles.map fun (l, h) => (l, .lvl h)
  match prologueClean defs m0 H (sortNats t.needed) with
  | .error e => .error e
  | .ok (pro, m) =>
    let n := gd.ps.length
    let σ := (List.range n).reverse.map fun i => specParam defs roots m t i
    let r := specRedirect defs roots m t g n s
    match substWalk (some r) substFuel (.exp σ (H + pro.length) gd.body) with
    | .error e => .error e
    | .ok body =>
      let ps := t.holes.map fun
        | .param i => gd.ps.getD i .many
        | _ => .many
      .ok { key, ps, result := gd.result, body := binds pro body }

private def specializeClean (src : Program) (inv : Nat) (fkey : Key.GKey) (defs : Src.NatMap Def)
    (d : Nat) (g : GlobalId) (gd : GDef) (mask : List Bool) (as : List Atom) (st : St) :
    SRes (Option (GlobalId × List Atom)) :=
  let (t, keys, roots) := siteTrees src defs fkey inv d mask as
  if t.holes.isEmpty || roots.all (fun (_, o) => match o with
      | .lvl l => (t.levelHoles.lookup l).isSome
      | .lit (.nat _) => false
      | _ => true) then
    .ok none st
  else
    let key := Key.GKey.spec gd.key keys
    let args := siteArgs t d as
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

private def blankDefs (defs : Src.NatMap Def) (base n : Nat) : Src.NatMap Def :=
  (List.range n).foldl (fun m i => m.insert (base + i) Def.blank) defs

private inductive RwTask where
  | exp (defs : Src.NatMap Def) (d : Nat) (e : Exp)
  | alts (defs : Src.NatMap Def) (d : Nat) (x : Atom) (todo acc : List Alt) (dflt : Option Exp)

private def treesWorkClean (defs : Src.NatMap Def) (cap : Nat) : Nat → List Opd → Nat → Nat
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

private def siteCostClean (defs : Src.NatMap Def) (d : Nat) (gd : GDef) (mask : List Bool)
    (as : List Atom) (size specs : Nat) : Nat × Nat :=
  let masked := ((as.map (·.opd d)).zip mask).filterMap fun (o, m) => if m then some o else none
  let v := min (treesWorkClean defs maxTreeWork (maxTreeWork + 2) masked 0) (maxTreeWork + 1)
  let body := expNodesUpToClean maxWork gd.body
  (3 * body + body * (body + v) + v * v + size + specs * (v + 1), body + v)

private def rewriteClean (src : Program) (inv : Nat) (fkey : Key.GKey)
    (D : List (GlobalId × List Bool)) : Nat → RwTask → St → SRes Exp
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
              if fixedOk gd g mask then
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
          | .glob g => if ((src.arity? g).getD 0) > 0 then Def.glob g else Def.blank
          | .app f as => appDef src fkey inv d defs f as
          | _ => defOf d defs c b idx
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

private def runSpecLoop (cert : Cert) (P : Program) :
    List (GlobalId × GDef) → St → Except String Program
  | [], st => .ok st.prog
  | (f, gd) :: rest, st =>
    let D := (cert.decisions.filter (·.caller == f)).map fun d => (d.callee, d.mask)
    if D.isEmpty then runSpecLoop cert P rest st
    else
      let n := gd.ps.length
      match rewriteClean P cert.inv gd.key D (4 * expNodesUpToClean maxGlobalNodes gd.body + 64)
          (.exp (Src.NatMap.ofList ((List.range n).map (·, Def.blank))) n gd.body) { st with fns := 0 } with
      | .err e => .error e
      | .ok body st1 =>
        let gs := st1.prog.globalList.map fun (g, gd') => if g == f then { gd' with body } else gd'
        runSpecLoop cert P rest { st1 with prog := st1.prog.withGlobals gs }

private def runSpecClean (cert : Cert) (P : Program) : Except String Program :=
  runSpecLoop cert P P.globalList { prog := P }

/-! ## Strict-Safe Budget, Shrink Check & Key Uniqueness Helpers -/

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

private structure SingleSpecCtx where
  ctors1 : Nat
  baseNodes : Nat
  baseBW : Nat
  perGlobal : Src.NatMap (Nat × Nat)

private def SingleSpecCtx.ofProgram (P : Program) : SingleSpecCtx :=
  let ctors1 := P.ctors.length + 1
  let (baseNodes, baseBW, perGlobal) :=
    P.globalList.foldl (init := (0, 0, (.leaf : Src.NatMap (Nat × Nat)))) fun (tn, tb, m) (g, gd) =>
      let (n, bw) := globalWorkOfClean ctors1 gd
      (tn + n, tb + bw, m.insert g (n, bw))
  { ctors1, baseNodes, baseBW, perGlobal }

private def specReachableOk (ctx : SingleSpecCtx) (P S : Program)
    (caller : GlobalId) (cap : Nat) : Bool :=
  let (oldN, oldBW) := ctx.perGlobal.getD caller (0, 0)
  let (callerN, callerBW, callerOk) := match S.global? caller with
    | some gd' =>
      let (n, bw) := globalWorkOfClean ctx.ctors1 gd'
      (n, bw, n ≤ maxGlobalNodes && expDepthUpToClean maxDepth maxGlobalNodes gd'.body ≤ maxDepth)
    | none => (0, 0, true)
  if !callerOk then false
  else
    let (addN, addBW, newOk) := (List.range (S.size - P.size)).foldl (init := (0, 0, true))
      fun (tn, tb, ok) k =>
        if !ok then (tn, tb, false)
        else match S.global? (P.size + k) with
          | some gd' =>
            let (n, bw) := globalWorkOfClean ctx.ctors1 gd'
            (tn + n, tb + bw,
              n ≤ maxGlobalNodes && expDepthUpToClean maxDepth maxGlobalNodes gd'.body ≤ maxDepth)
          | none => (tn, tb, ok)
    if !newOk then false
    else if ctx.baseNodes - oldN + callerN + addN ≤ maxProgramNodes &&
        ctx.baseBW - oldBW + callerBW + addBW ≤ cap then
      true
    else
      (checkReachableClean S cap).isOk

private def callerShrinksLoop (P : Program) (p : Shrink.Params) :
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
      else callerShrinksLoop P p rem next nextNodes

private def callerShrinksFast (P : Program) (p : Shrink.Params) (gd : GDef) : Bool :=
  if expNodesLeClean gd.body 1536 &&
      expDepthUpToClean maxDepth maxGlobalNodes gd.body ≤ maxDepth then
    true
  else
    callerShrinksLoop P p 6 gd (expNodesUpToClean 14337 gd.body)

/-! ## First-Order Dictionary & Closure Specialization Oracle (`produceSpecClean`) -/

private def defHasClosure (defs : Src.NatMap Def) : Nat → Def → UInt8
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

private def defHasLocalFn (defs : Src.NatMap Def) : Nat → Def → UInt8
  | 0, _ => 0
  | _, .fn .. => 1
  | fuel + 1, .pap fl _ _ _ as =>
    if defHasLocalFn defs fuel ((defs.get? fl).getD .blank) != 0 ||
       as.any fun o => match o with
         | .lvl l => defHasLocalFn defs fuel ((defs.get? l).getD .blank) != 0
         | _ => false
    then 1 else 0
  | fuel + 1, .con _ fs =>
    if fs.any fun o => match o with
      | .lvl l => defHasLocalFn defs fuel ((defs.get? l).getD .blank) != 0
      | _ => false
    then 1 else 0
  | _, _ => 0

private def defIsSharedOrDict (defs : Src.NatMap Def) : Nat → Def → UInt8
  | 0, _ => 0
  | _, .glob _ => 1
  | _, .con _ _ => 1
  | fuel + 1, .pap fl _ _ _ _ => defIsSharedOrDict defs fuel ((defs.get? fl).getD .blank)
  | _, _ => 0

private def atomHasClosure (defs : Src.NatMap Def) (d : Nat) : Atom → UInt8
  | .var i => defHasClosure defs 12 ((defs.get? (d - 1 - i)).getD .blank)
  | _ => 0

private def atomHasLocalFn (defs : Src.NatMap Def) (d : Nat) : Atom → UInt8
  | .var i => defHasLocalFn defs 12 ((defs.get? (d - 1 - i)).getD .blank)
  | _ => 0

private def atomIsSharedOrDict (defs : Src.NatMap Def) (d : Nat) : Atom → UInt8
  | .var i => defIsSharedOrDict defs 12 ((defs.get? (d - 1 - i)).getD .blank)
  | _ => 0

mutual
private def collectDictSpecExp (P : Program) (caller : GlobalId) (defs : Src.NatMap Def) (d : Nat) :
    Exp → List (GlobalId × List Bool × List Bool × List Bool)
  | .bind c b body =>
    let here := collectDictSpecBind P caller defs d b
    let df := match b with
      | .glob g => if ((P.arity? g).getD 0) > 0 then Def.glob g else .blank
      | .app f as => appDef P (.dispatch 0) 0 d defs f as
      | _ => defOf d defs c b 0
    here ++ collectDictSpecExp P caller (defs.insert d df) (d + 1) body
  | .join n _ jb body =>
    collectDictSpecExp P caller (blankDefs defs d n) (d + n) jb ++
    collectDictSpecExp P caller defs d body
  | .case _ alts dflt =>
    collectDictSpecAlts P caller defs d alts ++ collectDictSpecOpt P caller defs d dflt
  | .tick e => collectDictSpecExp P caller defs d e
  | .jump .. | .ret _ | .trap => []

private def collectDictSpecBind (P : Program) (caller : GlobalId) (defs : Src.NatMap Def) (d : Nat) :
    Bind → List (GlobalId × List Bool × List Bool × List Bool)
  | .fn ps fb => collectDictSpecExp P caller (blankDefs defs d ps.length) (d + ps.length) fb
  | .call g as =>
    if g == caller then []
    else
      let rawMask := as.map fun a => atomHasClosure defs d a != 0
      if rawMask.any id then
        let strictSharedMask := as.map fun a => atomHasClosure defs d a != 0 && atomHasLocalFn defs d a == 0
        let dictMask := as.map fun a => atomHasClosure defs d a != 0 && atomIsSharedOrDict defs d a != 0
        [(g, rawMask, strictSharedMask, dictMask)]
      else []
  | _ => []

private def collectDictSpecAlts (P : Program) (caller : GlobalId) (defs : Src.NatMap Def) (d : Nat) :
    List Alt → List (GlobalId × List Bool × List Bool × List Bool)
  | [] => []
  | .mk _ n b :: rest =>
    collectDictSpecExp P caller (blankDefs defs d n) (d + n) b ++
    collectDictSpecAlts P caller defs d rest

private def collectDictSpecOpt (P : Program) (caller : GlobalId) (defs : Src.NatMap Def) (d : Nat) :
    Option Exp → List (GlobalId × List Bool × List Bool × List Bool)
  | none => []
  | some e => collectDictSpecExp P caller defs d e
end

mutual
private def bindHasFnOrApp : Bind → Bool
  | .app .. | .fn .. => true
  | _ => false

private def expHasFnOrApp : Exp → Bool
  | .bind _ b e => bindHasFnOrApp b || expHasFnOrApp e
  | .join _ _ b e => expHasFnOrApp b || expHasFnOrApp e
  | .case _ alts d => altsHasFnOrApp alts || optHasFnOrApp d
  | .tick e => expHasFnOrApp e
  | .jump .. | .ret _ | .trap => false

private def altsHasFnOrApp : List Alt → Bool
  | [] => false
  | .mk _ _ b :: as => expHasFnOrApp b || altsHasFnOrApp as

private def optHasFnOrApp : Option Exp → Bool
  | none => false
  | some e => expHasFnOrApp e
end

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

private def insertPairMap (P : Program) (m : Src.NatMap (Src.NatMap (Nat × List Bool)))
    (caller callee cost : Nat) (mask : List Bool) :
    Src.NatMap (Src.NatMap (Nat × List Bool)) :=
  let inner := m.getD caller .leaf
  let inner' := match inner.get? callee with
    | none => inner.insert callee (cost, mask)
    | some (oldCost, oldMask) =>
      let merged := (oldMask.zip mask).map fun (a, b) => a || b
      let okM := match P.global? callee with
        | some gdg => fixedOk gdg callee merged
        | none => false
      if okM then inner.insert callee (min oldCost cost, merged) else inner
  m.insert caller inner'

private def flattenPairMap (m : Src.NatMap (Src.NatMap (Nat × List Bool))) :
    List ((GlobalId × GlobalId) × Nat × List Bool) :=
  m.toList.foldl (init := []) fun acc (f, inner) =>
    inner.toList.foldl (init := acc) fun acc2 (g, cm) => ((f, g), cm) :: acc2

private def produceSpecClean (inv : Nat) (P : Program) : Cert :=
  let recs : Src.NatSet := IxCC.Anf.Inline.directRecursive P
  let selfMasks : Src.NatMap (List Bool) :=
    Src.NatMap.ofList (P.globalList.filterMap fun (g, gd) =>
      if recs.contains g && gd.body.sites.contains g then some (g, fixedMask g gd) else none)
  let (hoMap, fnCntMap, sizeMap, extCallers) :=
    P.globalList.foldl
      (init := ((.leaf : Src.NatMap Bool), (.leaf : Src.NatMap Nat),
                (.leaf : Src.NatMap Nat), (.leaf : Src.NatMap Nat)))
      fun (hm, fm, szm, em) (f, gd) =>
        let uniq := (gd.body.sites.foldl (init := ((.leaf : Src.NatSet), ([] : List GlobalId)))
          fun (s, acc) g => if g == f || s.contains g then (s, acc) else (Src.NatSet.insert s g, g :: acc)).2
        let em' := uniq.foldl (fun m' g => m'.insert g (m'.getD g 0 + 1)) em
        (hm.insert f (expHasFnOrApp gd.body),
         fm.insert f (countFnOnlyExp 0 gd.body),
         szm.insert f (expNodesUpToClean 4096 gd.body),
         em')
  let applySelf (g : GlobalId) (m : List Bool) : List Bool :=
    match selfMasks.get? g with
    | some fm@(_ :: _) =>
      if fm.length == m.length then (m.zip fm).map fun (a, b) => a && b else []
    | _ => m
  let byPairMap := P.globalList.foldl
    (init := (.leaf : Src.NatMap (Src.NatMap (Nat × List Bool))))
    fun acc (f, gd) =>
      let defs0 := blankDefs .leaf 0 gd.ps.length
      let calls := collectDictSpecExp P f defs0 gd.ps.length gd.body
      calls.foldl (init := acc) fun acc2 (g, cloMask, strictSharedMask, dictMask) =>
        match P.global? g with
        | none => acc2
        | some gdg =>
          if cloMask.length != gdg.ps.length || cloMask.length > maxCertMask then acc2
          else
            let sz := sizeMap.getD g 0
            let strictSharedFixed := applySelf g strictSharedMask
            let dictFixed := applySelf g dictMask
            let mask :=
              if recs.contains g then
                if extCallers.getD g 0 ≤ 1 || sz ≤ 128 then applySelf g cloMask
                else if strictSharedFixed.any id then strictSharedFixed
                else if sz ≤ 512 then applySelf g cloMask
                else []
              else if (sz > 64 || IxCC.Anf.Inline.hasDirectWrittenContract gdg) && dictFixed.any id then
                dictFixed
              else []
            if mask.any id && fixedOk gdg g mask then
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
              insertPairMap P acc2 f g cost mask
            else acc2
  let ranked := ((flattenPairMap byPairMap).toArray.qsort fun a b =>
    a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.1.2 < b.1.2)).toList
  let decisions : List Decision :=
    (ranked.take maxCertDecisions).map fun ((caller, callee), (_, mask)) => { caller, callee, mask }
  { inv, decisions }

private def buildBaseKeyTrie (P : Program) : Defun.KeyTrie :=
  P.globalList.foldl (init := .empty) fun t (g, gd) =>
    t.add (Defun.gkeyCode gd.key) (gd.key, g)

private def touchedShrinkOk (p : Shrink.Params) (P : Program) (baseKeyTrie : Defun.KeyTrie)
    (ds : List Decision) (S : Program) : Bool :=
  let newPairs : List (Key.GKey × GlobalId) :=
    (List.range (S.size - P.size)).filterMap fun k =>
      (S.global? (P.size + k)).map fun gd' => (gd'.key, P.size + k)
  if (Defun.firstEqualKeysT newPairs baseKeyTrie).isSome then false
  else
    let newOk := (List.range (S.size - P.size)).all fun k =>
      match S.global? (P.size + k) with
      | some gd' => callerShrinksFast S p gd'
      | none => true
    if !newOk then false
    else
      let callers := (ds.foldl (init := ((.leaf : Src.NatSet), ([] : List GlobalId)))
        fun (seen, acc) d =>
          if seen.contains d.caller then (seen, acc) else (Src.NatSet.insert seen d.caller, d.caller :: acc)).2
      callers.all fun f =>
        match P.global? f, S.global? f with
        | some gdOld, some gdNew =>
          callerShrinksFast S p gdNew || !callerShrinksFast P p gdOld
        | _, some gdNew => callerShrinksFast S p gdNew
        | _, none => true

private def runSpecBatch (p : Shrink.Params) (P : Program) (baseKeyTrie : Defun.KeyTrie)
    (inv cap : Nat) (ds : List Decision) : Option Program :=
  if ds.isEmpty then none
  else
    match runSpecClean { inv, decisions := ds } P with
    | .ok S' =>
      if S'.size == P.size || !touchedShrinkOk p P baseKeyTrie ds S' then none
      else (checkReachableClean S' cap).toOption
    | .error _ => none

private def binSearchSpec (p : Shrink.Params) (P : Program) (baseKeyTrie : Defun.KeyTrie)
    (inv cap : Nat) (good : List Decision) :
    Nat → Nat → Nat → Option Program → Option Program
  | 0, _, _, best => best
  | fuel + 1, lo, hi, best =>
    if lo ≥ hi then best
    else
      let mid := (lo + hi + 1) / 2
      match runSpecBatch p P baseKeyTrie inv cap (good.take mid) with
      | some P4 => binSearchSpec p P baseKeyTrie inv cap good fuel mid hi (some P4)
      | none => binSearchSpec p P baseKeyTrie inv cap good fuel lo (mid - 1) best

private def fallbackSpecStep (p : Shrink.Params) (P : Program) (baseKeyTrie : Defun.KeyTrie)
    (sc : Cert) (cap : Nat) : Option Program :=
  let sctx := SingleSpecCtx.ofProgram P
  let good := sc.decisions.filter fun d =>
    match runSpecClean { sc with decisions := [d] } P with
    | .ok S' =>
      S'.size > P.size &&
      touchedShrinkOk p P baseKeyTrie [d] S' &&
      specReachableOk sctx P S' d.caller cap
    | .error _ => false
  if good.isEmpty then none
  else
    let tryGood :=
      if good.length < sc.decisions.length then
        runSpecBatch p P baseKeyTrie sc.inv cap good
      else none
    match tryGood with
    | some P4 => some P4
    | none => binSearchSpec p P baseKeyTrie sc.inv cap good 20 0 good.length none

private def takeSpecStepClean (p : Shrink.Params) (P : Program) (sc : Cert) (cap : Nat) :
    Option Program :=
  if sc.decisions.isEmpty then none
  else
    match runSpecClean sc P with
    | .ok S =>
      if S.size == P.size then none
      else
        let baseKeyTrie := buildBaseKeyTrie P
        if touchedShrinkOk p P baseKeyTrie sc.decisions S then
          match checkReachableClean S cap with
          | .ok P4 => some P4
          | .error _ => fallbackSpecStep p P baseKeyTrie sc cap
        else
          fallbackSpecStep p P baseKeyTrie sc cap
    | .error _ =>
      let baseKeyTrie := buildBaseKeyTrie P
      fallbackSpecStep p P baseKeyTrie sc cap

private def prependByte (tag : UInt8) (bs : ByteArray) : ByteArray :=
  wAppend ((wEmpty (bs.size + 1)).push tag) bs

private def handleAnfSpec (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  if req.size < 2 then .error (2, "anfSpec: truncated request")
  else
    let phase := (req.get! 0).toNat
    match decodeAnfOut (sliceBytes req 1 req.size) with
    | .error e => .error (2, e)
    | .ok inp =>
      let wantCells := (inp.flags &&& 0x08) == 0
      let rawCap := if wantCells then cellsBackCap else IxCC.Anf.maxBackWork
      let cap :=
        if wantCells && inp.nUser > 0 && inp.nUser < inp.anf.roots.length && rawCap > IxCC.Anf.maxBackWork then
          rawCap - rawCap / 8
        else rawCap
      let sp : Shrink.Params := { caseOfCase := 8, smallJoin := 2 }
      let sc := produceSpecClean phase inp.anf
      let (pOut, changed) :=
        match takeSpecStepClean sp inp.anf sc cap with
        | some Q' => (Q', true)
        | none => (inp.anf, false)
      let fo := IxCC.Anf.firstOrder pOut
      let statusByte : UInt8 := (if changed then 1 else 0) ||| (if fo then 2 else 0)
      let payload := prependByte statusByte (encodeAnfOut { inp with anf := pOut })
      .ok (s!"anfSpec(p={phase}): globals={pOut.size} ch={changed} fo={fo} wire={payload.size}B", payload)

def stageAnfSpecRun (req : ByteArray) : ByteArray :=
  match handleAnfSpec req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxCC.Bootstrap.SelfHost.StageAnfSpec
