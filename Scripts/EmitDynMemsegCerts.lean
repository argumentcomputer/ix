import Ix.Cert.ProgramBridge.DynMemsegTierBC
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge.KeyStructuralCert
open Ix.Cert.ProgramBridge.DynamicMemsegCert

/-! # Dynamic-Channel `MEMSEG` Witness Generator & Certificate Emitter (Tiers A, B, C)

Builds read-only affine witnesses (`aw`), sparse node witnesses (`nw`), and either Tier A
(`keyCircuitHasForbiddenMemseg_false_of_dynWit`) or unified Tier B/C
(`keyCircuitHasForbiddenMemseg_false_of_dynWitBC`) witnesses across all dynamic-channel circuits of
the shipped keys. Checks every witness natively with the exact kernel checker and emits sharded
`decide +kernel` certificate modules for requested circuit indices. Nothing here is trusted: every
emitted certificate is re-checked by Lean's kernel via `decide +kernel`. -/

def r16Mk {α : Type} (get : Nat → Option α) (n : Nat) : Nat → Nat → Radix16 α
  | 0, idx => match get idx with | some a => .leaf a | none => .empty
  | lvl + 1, pre =>
    if pre * 16 ^ (lvl + 1) ≥ n then .empty else
    let ch := fun d => r16Mk get n lvl (pre * 16 + d)
    let cs := (List.range 16).map ch
    if cs.all (fun c => match c with | .empty => true | _ => false) then .empty else
    .node (ch 0) (ch 1) (ch 2) (ch 3) (ch 4) (ch 5) (ch 6) (ch 7) (ch 8) (ch 9) (ch 10) (ch 11)
      (ch 12) (ch 13) (ch 14) (ch 15)

def r16Of {α : Type} (get : Nat → Option α) (n : Nat) : Radix16 α := r16Mk get n 4 0

def segOf {α : Type} (xs : List α) (leafSize : Nat) : SegTree α :=
  let chunks := (List.range ((xs.length + leafSize - 1) / leafSize)).map fun i =>
    (xs.drop (i * leafSize)).take leafSize
  let rec pair : List (SegTree α) → List (SegTree α)
    | a :: b :: rest => .node a b :: pair rest
    | r => r
  let rec build : List (SegTree α) → Nat → SegTree α
    | [], _ => .leaf []
    | [t], _ => t
    | ts, 0 => .leaf (ts.flatMap SegTree.flatten)
    | ts, fuel + 1 => build (pair ts) fuel
  build (chunks.map .leaf) 64

def zeroFactors (view : AdmissionSpec.CircuitView) (affs : Array (Option AdmissionSpec.Affine)) (z : Nat) :
    Option (Array AdmissionSpec.Affine) :=
  match AdmissionSpec.collectMulFactorsExt view.nodes z affs with
  | some (0, fs) => if fs.size == 2 && fs.all AdmissionSpec.Affine.isCurOnly then some fs else none
  | _ => none

def treeNodes (nodes : Array AdmissionSpec.NodeView) (affs : Array (Option AdmissionSpec.Affine)) :
    Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | fuel + 1, id, acc =>
    match affs[id]? with
    | some (some _) => acc
    | _ =>
      let acc := acc.push id
      match nodes[id]? with
      | some (.neg x) => if x < id then treeNodes nodes affs fuel x acc else acc
      | some (.mul x y) =>
        if x < id && y < id then treeNodes nodes affs fuel y (treeNodes nodes affs fuel x acc) else acc
      | _ => acc

def greedyCover (nonEdges : Array (Nat × Nat)) : List Nat := Id.run do
  let mut rem := nonEdges; let mut vc : List Nat := []
  while !rem.isEmpty do
    let mut cnt : Std.HashMap Nat Nat := {}
    for (u, v) in rem do
      cnt := cnt.insert u ((cnt.getD u 0) + 1); cnt := cnt.insert v ((cnt.getD v 0) + 1)
    let mut bv := 0; let mut bd := 0
    for (v, d) in cnt do if d > bd then bd := d; bv := v
    vc := bv :: vc; rem := rem.filter fun (u, v) => u != bv && v != bv
  return vc

def weightedGreedyCover (nonEdges : Array (Nat × Nat)) (wMap : Std.HashMap Nat Nat) : List Nat := Id.run do
  let mut rem := nonEdges; let mut vc : List Nat := []
  while !rem.isEmpty do
    let mut cnt : Std.HashMap Nat Nat := {}
    for (u, v) in rem do
      cnt := cnt.insert u ((cnt.getD u 0) + 1); cnt := cnt.insert v ((cnt.getD v 0) + 1)
    let mut bv := 0; let mut bestNum := 0; let mut bestDen := 1
    for (v, d) in cnt do
      let w := max 1 (wMap.getD v 1)
      if d * bestDen > bestNum * w then bestNum := d; bestDen := w; bv := v
    vc := bv :: vc; rem := rem.filter fun (u, v) => u != bv && v != bv
  return vc

/-! ## Tier A Witness Builder -/

structure DynWitA where
  aw : Radix16 (Option AdmissionSpec.Affine)
  nw : Radix16 AdmissionSpec.NodeView
  bt : List (Nat × Nat)
  tab : List DisjEntry
  ws : List (Option (List Nat × Nat × List (List Nat)))
  nodesT : SegTree (Node Goldilocks)

def buildWitA (c : KeyCircuit) : Option DynWitA := Id.run do
  let view := Pinned.KeyCircuit.toAdmissionView c
  let affs := AdmissionSpec.computeAffines view.nodes false
  let n := view.nodes.size
  let mut bt : Array (Nat × Nat) := #[]
  let mut btSet : Std.HashSet Nat := {}
  let mut usedZ : Std.HashSet Nat := {}
  let mut rows : Array (Nat × Array AdmissionSpec.Affine) := #[]
  for zi in [0:view.zeros.size] do
    if let some fs := zeroFactors view affs view.zeros[zi]! then
      rows := rows.push (zi, fs)
      for x in recordPairMarkedBools fs[0]! fs[1]! do
        if let some col := AdmissionSpec.isPosMainCur? x then
          if !btSet.contains col then
            btSet := btSet.insert col; bt := bt.push (col, zi); usedZ := usedZ.insert zi
  let mut tab : Array DisjEntry := #[]
  let mut cover : Std.HashMap (Nat × Nat) Nat := {}
  for (zi, fs) in rows do
    for i in [0:2] do
      let p := fs[i]!; let q := fs[1 - i]!
      let some u := AdmissionSpec.isPosMainCur? p | continue
      if !btSet.contains u then continue
      let mut entry : Option DisjEntry := none
      if q.c == 0 && q.terms.size ≥ 2 then
        let fc := q.terms[0]!.2
        if (fc == 1 || fc == AdmissionSpec.GOLDILOCKS_P_MINUS_1) &&
            q.terms.all (fun (k, c) => k % 2 == 0 && c == fc && btSet.contains (k / 2)) then
          entry := some (zi, i, u, true, q.terms.toList.map (·.1 / 2))
      if entry.isNone then
        if let some v := AdmissionSpec.isPosMainCur? q then
          if btSet.contains v then entry := some (zi, i, u, false, [v])
      if let some e := entry then
        let idx := tab.size
        tab := tab.push e
        usedZ := usedZ.insert zi
        for w in e.2.2.2.2 do
          if w != u then
            if !cover.contains (u, w) then cover := cover.insert (u, w) idx
            if !cover.contains (w, u) then cover := cover.insert (w, u) idx
  let mut ws : Array (Option (List Nat × Nat × List (List Nat))) := #[]
  for lk in c.graph.lookups do
    let mConst := (affs[lk.multiplicity]?.join).bind AdmissionSpec.Affine.asConst?
    if lk.multiplicity < n && mConst == some 0 then ws := ws.push none; continue
    let some chId := lk.args[0]? | return none
    let some ca := affs[chId]?.join | return none
    if ca.asConst?.isSome then ws := ws.push none; continue
    let terms := ca.terms.toList
    let posSum := terms.foldl (init := 0) fun s t => s + t.2
    if ca.c + posSum < 16 then ws := ws.push none; continue
    let cols := terms.map (·.1 / 2)
    let mut nonEdges : Array (Nat × Nat) := #[]
    for i in [0:cols.length] do
      for j in [(i+1):cols.length] do
        let a := cols[i]!; let b := cols[j]!
        if a == b || !cover.contains (a, b) then nonEdges := nonEdges.push (a, b)
    let B := greedyCover nonEdges
    let M := terms.foldl (init := 0) fun m t => max m t.2
    let pw := (List.range cols.length).map fun i =>
      ((List.range cols.length).filter (· > i)).map fun j =>
        (cover.get? (cols[i]!, cols[j]!)).getD 0
    ws := ws.push (some (B, M, pw))
  let mut used : Array Nat := #[]
  for zi in usedZ do
    used := treeNodes view.nodes affs (n + 1) view.zeros[zi]! used
  let usedSet : Std.HashSet Nat := used.foldl (fun s i => s.insert i) {}
  let aw := r16Of (fun i => if i < n then some (affs[i]?.join) else none) n
  let nw := r16Of (fun i => if usedSet.contains i then view.nodes[i]? else none) n
  return some { aw, nw, bt := bt.toList, tab := tab.toList, ws := ws.toList,
                nodesT := segOf c.graph.nodes.toList 128 }

/-! ## Tier B + Tier C Witness Builder -/

private def pNat : Nat := AdmissionSpec.GOLDILOCKS_P_NAT

private def evalAffMap (m : Std.HashMap Nat Nat) (a : AdmissionSpec.Affine) : Nat :=
  (a.terms.foldl (init := a.c) fun acc (k, c) => (acc + c * m.getD (k / 2) 0) % pNat) % pNat

/-- Fuel-bounded DFS sparse witness-row solver for `RowSatZeros` making `targetCol := 1`. -/
private def dfsSolveRow (zfs : Array (Array AdmissionSpec.Affine))
    (byCol : Std.HashMap Nat (Array Nat)) (vals : Std.HashMap Nat Nat) (queue : List Nat) :
    Nat → Option (Std.HashMap Nat Nat)
  | 0 => none
  | depth + 1 =>
    match queue with
    | [] => some vals
    | zi :: rest =>
      let fs := zfs[zi]!
      if fs.any (fun f => evalAffMap vals f == 0) then dfsSolveRow zfs byCol vals rest depth
      else Id.run do
        let mut cands : Array (Nat × Nat) := #[]
        for f in fs do
          if f.terms.size == 1 then
            let (k, coeff) := f.terms[0]!
            let col := k / 2
            if !vals.contains col then
              if coeff == 1 then cands := cands.push (col, (pNat - (f.c % pNat)) % pNat)
              else if coeff == AdmissionSpec.GOLDILOCKS_P_MINUS_1 then
                cands := cands.push (col, f.c % pNat)
        for f in fs do
          if f.terms.size > 1 then
            let cur := evalAffMap vals f
            for (k, coeff) in f.terms do
              let col := k / 2
              if !vals.contains col then
                if coeff == 1 then cands := cands.push (col, (pNat - cur) % pNat)
                else if coeff == AdmissionSpec.GOLDILOCKS_P_MINUS_1 then cands := cands.push (col, cur)
        let mut seen : Std.HashSet (Nat × Nat) := {}
        for (col, v) in cands do
          if seen.contains (col, v) then continue
          seen := seen.insert (col, v)
          let vals1 := vals.insert col v
          let q1 := (byCol.getD col #[]).toList ++ rest
          if let some sol := dfsSolveRow zfs byCol vals1 q1 depth then
            return some sol
        return none

private inductive SymStep where
  | r3Bool (p q : AdmissionSpec.Affine)
  | r3LeL  (p q : AdmissionSpec.Affine)
  | r3LeR  (p q : AdmissionSpec.Affine)
  | zwoDir (a b : AdmissionSpec.Affine)
  | zwoTr  (s p c : Nat)

private inductive SymOrigin where
  | base (spec : BaseSpec)
  | step (round : Nat) (st : SymStep)

private inductive SymEdge where
  | le (a b : AdmissionSpec.Affine)
  | zwo (s c : Nat)

private inductive SymAdj where
  | direct (zi : Nat) (swap : Bool) (p q : AdmissionSpec.Affine)
  | excl (zi : Nat) (swap : Bool) (p : AdmissionSpec.Affine) (qcols : List Nat)

private inductive SymUp where
  | self
  | zwo
  | path (es : List SymEdge)

private inductive SymPair where
  | none
  | sum (S : AdmissionSpec.Affine)
  | ups (u a v b : Nat) (S : AdmissionSpec.Affine)
  | anc (u : Nat) (A : AdmissionSpec.Affine) (v : Nat) (C : AdmissionSpec.Affine) (adj : SymAdj)
  | ancExcl (u : Nat) (A : AdmissionSpec.Affine) (v : Nat) (C : AdmissionSpec.Affine)
      (adj : SymAdj) (w : Nat) (flip : Bool)

private inductive SymNeg where
  | posOnly
  | buckets (negPw : List (List SymPair)) (doms : List (Nat × Nat × Nat))
  | sumAnc (posCol posRowIdx : Nat) (negPw : List (List SymPair))
      (ancs : List (AdmissionSpec.Affine × List (Sum Nat SymPair)))

private inductive SymUb where
  | sum
  | outlier (B : List Nat) (M : Nat) (posPw : List (List SymPair))

structure DynWitBC where
  aw : Radix16 (Option AdmissionSpec.Affine)
  nw : Radix16 AdmissionSpec.NodeView
  nodesT : SegTree (Node Goldilocks)
  zerosT : SegTree Nat
  rows : List (List (Nat × Nat))
  data : DynWitBCData

private instance : Hashable DFact where
  hash
  | .bool a => mixHash 1 (hash a)
  | .pair a b => mixHash 2 (mixHash (hash a) (hash b))
  | .le a b => mixHash 3 (mixHash (hash a) (hash b))
  | .zwo s c => mixHash 4 (mixHash (hash s) (hash c))

private def pullFact (orig : Std.HashMap DFact SymOrigin) :
    Nat → DFact → Std.HashSet DFact → Std.HashSet DFact
  | 0, _, acc => acc
  | fuel + 1, f, acc =>
    if acc.contains f then acc else
    let acc := acc.insert f
    match orig.get? f with
    | some (.base _) => acc
    | some (.step _ (.r3Bool p q)) =>
      pullFact orig fuel (.bool q) (pullFact orig fuel (.bool p) (pullFact orig fuel (.pair p q) acc))
    | some (.step _ (.r3LeL p q)) =>
      pullFact orig fuel (.bool q) (pullFact orig fuel (.bool p) (pullFact orig fuel (.pair p q) acc))
    | some (.step _ (.r3LeR p q)) =>
      pullFact orig fuel (.bool q) (pullFact orig fuel (.bool p) (pullFact orig fuel (.pair p q) acc))
    | some (.step _ (.zwoDir a b)) =>
      pullFact orig fuel (.pair a b) acc
    | some (.step _ (.zwoTr s p c)) =>
      pullFact orig fuel (.zwo p c) (pullFact orig fuel (.zwo s p) acc)
    | none => acc

private def reconPath (parent : Std.HashMap AdmissionSpec.Affine (AdmissionSpec.Affine × SymEdge))
    (start : AdmissionSpec.Affine) :
    Nat → AdmissionSpec.Affine → List SymEdge → List SymEdge
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
    if cur == start then acc else
    match parent.get? cur with
    | some (prev, e) => reconPath parent start fuel prev (e :: acc)
    | none => acc

def buildWitBC (c : KeyCircuit) : Option DynWitBC := Id.run do
  let view := Pinned.KeyCircuit.toAdmissionView c
  let affs := AdmissionSpec.computeAffines view.nodes false
  let n := view.nodes.size
  -- 1. Collect base facts (round 0)
  let mut orig : Std.HashMap DFact SymOrigin := {}
  let addFact (o : Std.HashMap DFact SymOrigin) (f : DFact) (src : SymOrigin) :=
    if o.contains f then o else o.insert f src
  orig := addFact orig (.bool (AdmissionSpec.Affine.constant 0)) (.base .constBool)
  orig := addFact orig (.bool (AdmissionSpec.Affine.constant 1)) (.base .constBool)
  let mut boolSet : Std.HashSet AdmissionSpec.Affine :=
    ({} : Std.HashSet AdmissionSpec.Affine).insert (AdmissionSpec.Affine.constant 0)
      |>.insert (AdmissionSpec.Affine.constant 1)
  let mut basePairs : Array (Nat × Bool × AdmissionSpec.Affine × AdmissionSpec.Affine) := #[]
  let mut pairSet : Std.HashSet (AdmissionSpec.Affine × AdmissionSpec.Affine) := {}
  for zi in [0:view.zeros.size] do
    if let some fs := zeroFactors view affs view.zeros[zi]! then
      let a := fs[0]!; let b := fs[1]!
      if !pairSet.contains (a, b) then
        pairSet := pairSet.insert (a, b)
        basePairs := basePairs.push (zi, false, a, b)
        orig := addFact orig (.pair a b) (.base (.pairZero zi false))
      if !pairSet.contains (b, a) then
        pairSet := pairSet.insert (b, a)
        basePairs := basePairs.push (zi, true, b, a)
        orig := addFact orig (.pair b a) (.base (.pairZero zi true))
      for x in recordPairMarkedBools a b do
        boolSet := boolSet.insert x
        orig := addFact orig (.bool x) (.base (.boolZero zi))
  -- 2. Level-by-level fixpoint (matching checkRounds)
  let mut zwo : Std.HashMap Nat (Std.HashSet Nat) := {}
  let mut le : Std.HashMap AdmissionSpec.Affine (Std.HashSet AdmissionSpec.Affine) := {}
  for r in [1:129] do
    let mut newBools : Array (AdmissionSpec.Affine × SymOrigin) := #[]
    let mut newLes : Array (AdmissionSpec.Affine × AdmissionSpec.Affine × SymOrigin) := #[]
    let mut newZwos : Array (Nat × Nat × SymOrigin) := #[]
    if r == 1 then
      for (_, _, a, b) in basePairs do
        if let some s := AdmissionSpec.isOneMinusVar? a then
          if let some col := AdmissionSpec.isSingleVar? b then
            if !(zwo.getD s {}).contains col then
              newZwos := newZwos.push (s, col, .step r (.zwoDir a b))
    for (s, ps) in zwo.toList do
      for p in ps do
        if let some gcs := zwo.get? p then
          for gc in gcs do
            if !(zwo.getD s {}).contains gc then
              newZwos := newZwos.push (s, gc, .step r (.zwoTr s p gc))
    for (_, _, p, q) in basePairs do
      if boolSet.contains p && boolSet.contains q && r3ShapeB p q then
        let s := p.add q
        if !boolSet.contains s then
          newBools := newBools.push (s, .step r (.r3Bool p q))
        if !(le.getD p {}).contains s then
          newLes := newLes.push (p, s, .step r (.r3LeL p q))
        if !(le.getD q {}).contains s then
          newLes := newLes.push (q, s, .step r (.r3LeR p q))
    if newBools.isEmpty && newLes.isEmpty && newZwos.isEmpty then break
    for (s, src) in newBools do
      if !boolSet.contains s then boolSet := boolSet.insert s; orig := addFact orig (.bool s) src
    for (a, s, src) in newLes do
      if !(le.getD a {}).contains s then
        le := le.insert a ((le.getD a {}).insert s); orig := addFact orig (.le a s) src
    for (s, col, src) in newZwos do
      if !(zwo.getD s {}).contains col then
        zwo := zwo.insert s ((zwo.getD s {}).insert col); orig := addFact orig (.zwo s col) src
  -- 3. Post-fixpoint varBool, leExt (with edge provenance), BFS varAnc, varLe, varPosSums, disjAdj
  let mut varBool : Std.HashSet Nat := {}
  for a in boolSet do
    if let some col := AdmissionSpec.isPosMainCur? a then varBool := varBool.insert col
  let mut leExt : Std.HashMap AdmissionSpec.Affine (Array (AdmissionSpec.Affine × SymEdge)) := {}
  for (a, bs) in le.toList do
    for b in bs do
      leExt := leExt.insert a ((leExt.getD a #[]).push (b, .le a b))
  for (s, cs) in zwo.toList do
    if varBool.contains s then
      for col in cs do
        if col != s && varBool.contains col then
          let mc := AdmissionSpec.Affine.mainCur col
          let ms := AdmissionSpec.Affine.mainCur s
          leExt := leExt.insert mc ((leExt.getD mc #[]).push (ms, .zwo s col))
  let mut varAnc : Std.HashMap Nat (Array AdmissionSpec.Affine) := {}
  let mut ancPath : Std.HashMap (Nat × AdmissionSpec.Affine) (List SymEdge) := {}
  let mut varLe : Std.HashMap Nat (Std.HashSet Nat) := {}
  let mut upMap : Std.HashMap (Nat × Nat) SymUp := {}
  for (s, cs) in zwo.toList do
    if varBool.contains s then
      for col in cs do
        if varBool.contains col then
          varLe := varLe.insert col ((varLe.getD col {}).insert s)
          if !upMap.contains (col, s) then upMap := upMap.insert (col, s) .zwo
  for v in varBool do
    let start := AdmissionSpec.Affine.mainCur v
    let mut vis : Std.HashSet AdmissionSpec.Affine := ({} : Std.HashSet AdmissionSpec.Affine).insert start
    let mut par : Std.HashMap AdmissionSpec.Affine (AdmissionSpec.Affine × SymEdge) := {}
    let mut q : Array AdmissionSpec.Affine := #[start]
    let mut h := 0
    while h < q.size do
      let cur := q[h]!; h := h + 1
      for (nxt, edge) in leExt.getD cur #[] do
        if !vis.contains nxt then
          vis := vis.insert nxt; par := par.insert nxt (cur, edge); q := q.push nxt
    varAnc := varAnc.insert v q
    for a in q do
      let es := reconPath par start (q.size + 1) a []
      ancPath := ancPath.insert (v, a) es
      if let some col := AdmissionSpec.isPosMainCur? a then
        if col != v then
          varLe := varLe.insert v ((varLe.getD v {}).insert col)
          if !upMap.contains (v, col) then upMap := upMap.insert (v, col) (.path es)
  let mut posSums : Array AdmissionSpec.Affine := #[]
  let mut varPosSums : Std.HashMap Nat (Array Nat) := {}
  for a in boolSet do
    if a.c == 0 && a.terms.size ≥ 2 &&
        a.terms.all (fun (k, c) => k % 2 == 0 && c == 1 && varBool.contains (k / 2)) then
      let sid := posSums.size; posSums := posSums.push a
      for (k, _) in a.terms do
        varPosSums := varPosSums.insert (k / 2) ((varPosSums.getD (k / 2) #[]).push sid)
  let mut directAdj : Std.HashMap (AdmissionSpec.Affine × AdmissionSpec.Affine) SymAdj := {}
  let mut exclAdj : Std.HashMap (AdmissionSpec.Affine × Nat) SymAdj := {}
  for (zi, swap, p, q) in basePairs do
    if p.c == 0 && q.c == 0 && !p.terms.isEmpty && !q.terms.isEmpty &&
        boolSet.contains p && boolSet.contains q then
      if !directAdj.contains (p, q) then
        let e := SymAdj.direct zi swap p q
        directAdj := directAdj.insert (p, q) e
        directAdj := directAdj.insert (q, p) e
    if p.c == 0 && q.c == 0 && q.terms.size ≥ 2 && boolSet.contains p then
      let fc := q.terms[0]!.2
      if (fc == 1 || fc == AdmissionSpec.GOLDILOCKS_P_MINUS_1) &&
          q.terms.all (fun (k, c) => k % 2 == 0 && c == fc && varBool.contains (k / 2)) then
        let qcols := q.terms.toList.map (·.1 / 2)
        let e := SymAdj.excl zi swap p qcols
        for w in qcols do
          if AdmissionSpec.Affine.mainCur w != p then
            if !exclAdj.contains (p, w) then exclAdj := exclAdj.insert (p, w) e
  let mut disjMap : Std.HashMap AdmissionSpec.Affine (Array (AdmissionSpec.Affine × Bool × SymAdj)) := {}
  for ((a, b), e) in directAdj.toList do
    disjMap := disjMap.insert a ((disjMap.getD a #[]).push (b, false, e))
  for ((p, w), e) in exclAdj.toList do
    let mw := AdmissionSpec.Affine.mainCur w
    disjMap := disjMap.insert p ((disjMap.getD p #[]).push (mw, false, e))
    disjMap := disjMap.insert mw ((disjMap.getD mw #[]).push (p, true, e))
  let findPairWit (u v : Nat) : Option SymPair := Id.run do
    if u == v then return none
    -- Route 1: common posSum
    let su := varPosSums.getD u #[]; let sv := varPosSums.getD v #[]
    for sid in su do
      if sv.contains sid then return some (.sum posSums[sid]!)
    -- Route 2: ups + common posSum
    let uUps := u :: (varLe.getD u {}).toList
    let vUps := v :: (varLe.getD v {}).toList
    for a in uUps do
      let sa := varPosSums.getD a #[]
      if sa.isEmpty then continue
      for b in vUps do
        if a != b then
          let sb := varPosSums.getD b #[]
          for sid in sa do
            if sb.contains sid then return some (.ups u a v b posSums[sid]!)
    -- Route 3: ancestors + disjAdj
    let ua := varAnc.getD u #[]; let va := varAnc.getD v #[]
    let vaSet : Std.HashSet AdmissionSpec.Affine := va.foldl (fun s a => s.insert a) {}
    for a in ua do
      for (b, flip, adj) in disjMap.getD a #[] do
        if vaSet.contains b then
          match adj with
          | .direct .. => return some (.anc u a v b adj)
          | .excl _ _ p _ =>
            if flip then
              if let some w := AdmissionSpec.isPosMainCur? a then
                if b == p then return some (.ancExcl u a v b adj w true)
            else
              if let some w := AdmissionSpec.isPosMainCur? b then
                if a == p then return some (.ancExcl u a v b adj w false)
    return none
  -- 4. Prepare sparse-row solver (only if any lookup has negative terms)
  let mut hasNeg := false
  for lk in c.graph.lookups do
    let mConst := (affs[lk.multiplicity]?.join).bind AdmissionSpec.Affine.asConst?
    if lk.multiplicity < n && mConst == some 0 then continue
    if let some chId := lk.args[0]? then
      if let some ca := affs[chId]?.join then
        if ca.asConst?.isNone && !(negTermsOf ca.terms.toList).isEmpty then hasNeg := true
  let mut zfs : Array (Array AdmissionSpec.Affine) := #[]
  let mut byCol : Std.HashMap Nat (Array Nat) := {}
  if hasNeg then
    for z in view.zeros do
      if let some (0, fs) := AdmissionSpec.collectMulFactorsExt view.nodes z affs then
        if fs.all AdmissionSpec.Affine.isCurOnly then
          let zi := zfs.size; zfs := zfs.push fs
          let mut seen : Std.HashSet Nat := {}
          for f in fs do
            for (k, _) in f.terms do
              let col := k / 2
              if !seen.contains col then
                seen := seen.insert col; byCol := byCol.insert col ((byCol.getD col #[]).push zi)
  let mut rowsArr : Array (List (Nat × Nat)) := #[]
  let mut colRowMap : Std.HashMap Nat Nat := {}
  let ensureRow (col : Nat) (rowsA : Array (List (Nat × Nat))) (crm : Std.HashMap Nat Nat) :
      Option (Nat × Array (List (Nat × Nat)) × Std.HashMap Nat Nat) :=
    match crm.get? col with
    | some ri => some (ri, rowsA, crm)
    | none =>
      let init := ({} : Std.HashMap Nat Nat).insert col 1
      match dfsSolveRow zfs byCol init (byCol.getD col #[]).toList 2000 with
      | none => none
      | some sol =>
        let r := sol.toList.filter (fun (_, v) => v % pNat != 0)
        if !zfs.all (fun fs => prodEval (rowOf r) fs.toList % pNat == 0) then none
        else
          let ri := rowsA.size
          let rowsA' := rowsA.push r
          let crm' := r.foldl (fun m (c', v) => if v % pNat != 0 && !m.contains c' then m.insert c' ri else m) crm
          some (ri, rowsA', crm')
  -- 5. Build symbolic witnesses for every lookup
  let mut symLks : Array (Option (SymNeg × SymUb)) := #[]
  let mut needCols : Std.HashSet Nat := {}
  for lk in c.graph.lookups do
    let mConst := (affs[lk.multiplicity]?.join).bind AdmissionSpec.Affine.asConst?
    if lk.multiplicity < n && mConst == some 0 then symLks := symLks.push none; continue
    let some chId := lk.args[0]? | return none
    let some ca := affs[chId]?.join | return none
    if ca.asConst?.isSome then symLks := symLks.push none; continue
    let ts := ca.terms.toList
    for (k, _) in ts do
      if k % 2 != 0 || !varBool.contains (k / 2) then return none
      needCols := needCols.insert (k / 2)
    let pTerms := posTermsOf ts
    let pCols := posColsOf ts
    let nCols := negColsOf ts
    -- NegWit
    let symNeg ←
      if (negTermsOf ts).isEmpty then pure SymNeg.posOnly
      else
        -- Pairwise disjoint matrix on nCols
        let mut negMat : Array (List SymPair) := #[]
        let nArr := nCols.toArray
        for i in [0:nArr.size] do
          let mut rowP : Array SymPair := #[]
          for j in [(i+1):nArr.size] do
            let some pw := findPairWit nArr[i]! nArr[j]! | return none
            rowP := rowP.push pw
          negMat := negMat.push rowP.toList
        -- Try BUCKETS first
        let mut domOk := true
        let mut doms : Array (Nat × Nat × Nat) := #[]
        for nc in nCols do
          let mut found : Option Nat := none
          for pc in pCols do
            if nc == pc || (varLe.getD nc {}).contains pc then found := some pc; break
          match found with
          | some pc =>
            let some (ri, rA', crm') := ensureRow pc rowsArr colRowMap | return none
            rowsArr := rA'; colRowMap := crm'
            doms := doms.push (nc, pc, ri)
          | none => domOk := false; break
        if domOk then
          pure (SymNeg.buckets negMat.toList doms.toList)
        else
          -- SUM_ANC
          if ca.c != 0 || pCols.isEmpty then return none
          let posSet : Std.HashSet Nat := pCols.foldl (fun s pc => s.insert pc) {}
          let p0 := pCols.head!
          let some (ri0, rA', crm') := ensureRow p0 rowsArr colRowMap | return none
          rowsArr := rA'; colRowMap := crm'
          let mut ancsList : Array (AdmissionSpec.Affine × List (Sum Nat SymPair)) := #[]
          for nc in nCols do
            let mut foundAnc : Option (AdmissionSpec.Affine × List (Sum Nat SymPair)) := none
            for sAff in varAnc.getD nc #[] do
              if sAff.c == 0 && !sAff.terms.isEmpty &&
                  sAff.terms.all (fun (k, coeff) => k % 2 == 0 && coeff == 1) then
                let mut okA := true
                let mut tws : Array (Sum Nat SymPair) := #[]
                for (k, _) in sAff.terms do
                  let col := k / 2
                  if let some pw := findPairWit nc col then
                    tws := tws.push (.inr pw)
                  else if posSet.contains col then
                    match ensureRow col rowsArr colRowMap with
                    | some (ri, rA1, crm1) =>
                      rowsArr := rA1; colRowMap := crm1
                      tws := tws.push (.inl ri)
                    | none => okA := false; break
                  else okA := false; break
                if okA then foundAnc := some (sAff, tws.toList); break
            let some fa := foundAnc | return none
            ancsList := ancsList.push fa
          pure (SymNeg.sumAnc p0 ri0 negMat.toList ancsList.toList)
    -- UbWit
    let pSum := coeffSum pTerms
    let symUb ←
      if ca.c + pSum < 16 then pure SymUb.sum
      else
        let pArr := pTerms.toArray
        let mut pwCache : Std.HashMap (Nat × Nat) SymPair := {}
        let mut nonEdges : Array (Nat × Nat) := #[]
        for i in [0:pArr.size] do
          for j in [(i+1):pArr.size] do
            let a := pArr[i]!.1 / 2; let b := pArr[j]!.1 / 2
            match findPairWit a b with
            | some pw => pwCache := pwCache.insert (a, b) pw
            | none => nonEdges := nonEdges.push (a, b)
        let wMap : Std.HashMap Nat Nat :=
          pTerms.foldl (fun m t => m.insert (t.1 / 2) (m.getD (t.1 / 2) 0 + t.2)) {}
        let B := weightedGreedyCover nonEdges wMap
        let bSet : Std.HashSet Nat := B.foldl (fun s x => s.insert x) {}
        let M := pTerms.foldl (fun m t => max m t.2) 0
        let mut posMat : Array (List SymPair) := #[]
        for i in [0:pArr.size] do
          let mut rowP : Array SymPair := #[]
          for j in [(i+1):pArr.size] do
            let a := pArr[i]!.1 / 2; let b := pArr[j]!.1 / 2
            if bSet.contains a || bSet.contains b then rowP := rowP.push .none
            else
              let some pw := pwCache.get? (a, b) | return none
              rowP := rowP.push pw
          posMat := posMat.push rowP.toList
        pure (SymUb.outlier B M posMat.toList)
    symLks := symLks.push (some (symNeg, symUb))
  -- 6. Intern ONLY the referenced sums, ups, ancs, adjs and collect all needed DFacts
  let mut sumsArr : Array AdmissionSpec.Affine := #[]
  let mut sumIdxMap : Std.HashMap AdmissionSpec.Affine Nat := {}
  let mut upsArr : Array (Nat × Nat) := #[]
  let mut upIdxMap : Std.HashMap (Nat × Nat) Nat := {}
  let mut ancsArr : Array (Nat × AdmissionSpec.Affine) := #[]
  let mut ancIdxMap : Std.HashMap (Nat × AdmissionSpec.Affine) Nat := {}
  let mut adjsArr : Array (SymAdj × AdjRec) := #[]
  let mut adjIdxMap : Std.HashMap (AdmissionSpec.Affine × Option AdmissionSpec.Affine × List Nat) Nat := {}
  let mut needFacts : Std.HashSet DFact := {}
  let addEdgeFacts (es : List SymEdge) (nf : Std.HashSet DFact) : Std.HashSet DFact :=
    es.foldl (init := nf) fun acc e => match e with
      | .le a b => pullFact orig 256 (.le a b) acc
      | .zwo s col =>
        pullFact orig 256 (.bool (AdmissionSpec.Affine.mainCur col))
          (pullFact orig 256 (.bool (AdmissionSpec.Affine.mainCur s))
            (pullFact orig 256 (.zwo s col) acc))
  for col in needCols do
    needFacts := pullFact orig 256 (.bool (AdmissionSpec.Affine.mainCur col)) needFacts
  let internSum (S : AdmissionSpec.Affine) (sA : Array AdmissionSpec.Affine)
      (sM : Std.HashMap AdmissionSpec.Affine Nat) (nf : Std.HashSet DFact) :=
    match sM.get? S with
    | some sid => (sid, sA, sM, nf)
    | none =>
      let sid := sA.size
      let nf := pullFact orig 256 (.bool S) nf
      let nf := S.terms.toList.foldl (init := nf) fun acc (kv : Nat × Nat) =>
        pullFact orig 256 (.bool (AdmissionSpec.Affine.mainCur (kv.1 / 2))) acc
      (sid, sA.push S, sM.insert S sid, nf)
  let internUp (u a : Nat) (uA : Array (Nat × Nat))
      (uM : Std.HashMap (Nat × Nat) Nat) (nf : Std.HashSet DFact) :=
    match uM.get? (u, a) with
    | some uid => (uid, uA, uM, nf)
    | none =>
      let uid := uA.size
      let nf :=
        if u == a then nf
        else match upMap.get? (u, a) with
          | some .zwo =>
            pullFact orig 256 (.bool (AdmissionSpec.Affine.mainCur u))
              (pullFact orig 256 (.bool (AdmissionSpec.Affine.mainCur a))
                (pullFact orig 256 (.zwo a u) nf))
          | some (.path es) =>
            addEdgeFacts es (pullFact orig 256 (.bool (AdmissionSpec.Affine.mainCur u)) nf)
          | _ => nf
      (uid, uA.push (u, a), uM.insert (u, a) uid, nf)
  let internAnc (u : Nat) (A : AdmissionSpec.Affine) (aA : Array (Nat × AdmissionSpec.Affine))
      (aM : Std.HashMap (Nat × AdmissionSpec.Affine) Nat) (nf : Std.HashSet DFact) :=
    match aM.get? (u, A) with
    | some aid => (aid, aA, aM, nf)
    | none =>
      let aid := aA.size
      let es := ancPath.getD (u, A) []
      let nf := addEdgeFacts es (pullFact orig 256 (.bool (AdmissionSpec.Affine.mainCur u)) nf)
      (aid, aA.push (u, A), aM.insert (u, A) aid, nf)
  let internAdj (adj : SymAdj) (jA : Array (SymAdj × AdjRec))
      (jM : Std.HashMap AdjRec Nat) (nf : Std.HashSet DFact) :=
    let arec : AdjRec := match adj with
      | .direct _ _ p q => (p, some q, [])
      | .excl _ _ p qcols => (p, none, qcols)
    match jM.get? arec with
    | some jid => (jid, jA, jM, nf)
    | none =>
      let jid := jA.size
      let nf := match adj with
        | .direct _ _ p q => pullFact orig 256 (.bool q) (pullFact orig 256 (.bool p) nf)
        | .excl _ _ p qcols =>
          qcols.foldl (init := pullFact orig 256 (.bool p) nf) fun acc w =>
            pullFact orig 256 (.bool (AdmissionSpec.Affine.mainCur w)) acc
      (jid, jA.push (adj, arec), jM.insert arec jid, nf)
  -- Translate SymPair -> PairWit while interning table entries
  let mut lksOut : Array (Option (NegWit × UbWit)) := #[]
  let trPair (sp : SymPair)
      (sA : Array AdmissionSpec.Affine) (sM : Std.HashMap AdmissionSpec.Affine Nat)
      (uA : Array (Nat × Nat)) (uM : Std.HashMap (Nat × Nat) Nat)
      (aA : Array (Nat × AdmissionSpec.Affine)) (aM : Std.HashMap (Nat × AdmissionSpec.Affine) Nat)
      (jA : Array (SymAdj × AdjRec)) (jM : Std.HashMap AdjRec Nat)
      (nf : Std.HashSet DFact) :=
    match sp with
    | .none => (PairWit.none, sA, sM, uA, uM, aA, aM, jA, jM, nf)
    | .sum S =>
      let (sid, sA, sM, nf) := internSum S sA sM nf
      (PairWit.sum sid, sA, sM, uA, uM, aA, aM, jA, jM, nf)
    | .ups u a v b S =>
      let (uid, uA, uM, nf) := internUp u a uA uM nf
      let (vid, uA, uM, nf) := internUp v b uA uM nf
      let (sid, sA, sM, nf) := internSum S sA sM nf
      (PairWit.ups uid vid sid, sA, sM, uA, uM, aA, aM, jA, jM, nf)
    | .anc u A v C adj =>
      let (uid, aA, aM, nf) := internAnc u A aA aM nf
      let (vid, aA, aM, nf) := internAnc v C aA aM nf
      let (jid, jA, jM, nf) := internAdj adj jA jM nf
      (PairWit.anc uid vid jid, sA, sM, uA, uM, aA, aM, jA, jM, nf)
    | .ancExcl u A v C adj w flip =>
      let (uid, aA, aM, nf) := internAnc u A aA aM nf
      let (vid, aA, aM, nf) := internAnc v C aA aM nf
      let (jid, jA, jM, nf) := internAdj adj jA jM nf
      (PairWit.ancExcl uid vid jid w flip, sA, sM, uA, uM, aA, aM, jA, jM, nf)
  for li in [0:symLks.size] do
    match symLks[li]! with
    | none => lksOut := lksOut.push none
    | some (sNeg, sUb) =>
      let lk := c.graph.lookups[li]!
      let ca := (affs[lk.args[0]!]?.join).get!
      let nCols := negColsOf ca.terms.toList
      let negW ← match sNeg with
        | .posOnly => pure NegWit.posOnly
        | .buckets nMat doms =>
          let mut nMat' : Array (List PairWit) := #[]
          for row in nMat do
            let mut r' : Array PairWit := #[]
            for sp in row do
              let (pw, sA, sM, uA, uM, aA, aM, jA, jM, nf) :=
                trPair sp sumsArr sumIdxMap upsArr upIdxMap ancsArr ancIdxMap adjsArr adjIdxMap needFacts
              sumsArr := sA; sumIdxMap := sM; upsArr := uA; upIdxMap := uM
              ancsArr := aA; ancIdxMap := aM; adjsArr := jA; adjIdxMap := jM; needFacts := nf
              r' := r'.push pw
            nMat' := nMat'.push r'.toList
          let mut doms' : Array (Nat × Nat × Nat) := #[]
          for (nc, pc, ri) in doms do
            let (uid, uA, uM, nf) := internUp nc pc upsArr upIdxMap needFacts
            upsArr := uA; upIdxMap := uM; needFacts := nf
            doms' := doms'.push (pc, uid, ri)
          pure (NegWit.buckets nMat'.toList doms'.toList)
        | .sumAnc p0 ri0 nMat ancs =>
          let mut nMat' : Array (List PairWit) := #[]
          for row in nMat do
            let mut r' : Array PairWit := #[]
            for sp in row do
              let (pw, sA, sM, uA, uM, aA, aM, jA, jM, nf) :=
                trPair sp sumsArr sumIdxMap upsArr upIdxMap ancsArr ancIdxMap adjsArr adjIdxMap needFacts
              sumsArr := sA; sumIdxMap := sM; upsArr := uA; upIdxMap := uM
              ancsArr := aA; ancIdxMap := aM; adjsArr := jA; adjIdxMap := jM; needFacts := nf
              r' := r'.push pw
            nMat' := nMat'.push r'.toList
          let mut ancs' : Array (Nat × List (Sum Nat PairWit)) := #[]
          for (nc, (sAff, tws)) in nCols.zip ancs do
            let (aid, aA, aM, nf) := internAnc nc sAff ancsArr ancIdxMap needFacts
            ancsArr := aA; ancIdxMap := aM; needFacts := nf
            let mut tws' : Array (Sum Nat PairWit) := #[]
            for tw in tws do
              match tw with
              | .inl ri => tws' := tws'.push (.inl ri)
              | .inr sp =>
                let (pw, sA, sM, uA, uM, aA, aM, jA, jM, nf) :=
                  trPair sp sumsArr sumIdxMap upsArr upIdxMap ancsArr ancIdxMap adjsArr adjIdxMap needFacts
                sumsArr := sA; sumIdxMap := sM; upsArr := uA; upIdxMap := uM
                ancsArr := aA; ancIdxMap := aM; adjsArr := jA; adjIdxMap := jM; needFacts := nf
                tws' := tws'.push (.inr pw)
            ancs' := ancs'.push (aid, tws'.toList)
          pure (NegWit.sumAnc p0 ri0 nMat'.toList ancs'.toList)
      let ubW ← match sUb with
        | .sum => pure UbWit.sum
        | .outlier B M pMat =>
          let mut pMat' : Array (List PairWit) := #[]
          for row in pMat do
            let mut r' : Array PairWit := #[]
            for sp in row do
              let (pw, sA, sM, uA, uM, aA, aM, jA, jM, nf) :=
                trPair sp sumsArr sumIdxMap upsArr upIdxMap ancsArr ancIdxMap adjsArr adjIdxMap needFacts
              sumsArr := sA; sumIdxMap := sM; upsArr := uA; upIdxMap := uM
              ancsArr := aA; ancIdxMap := aM; adjsArr := jA; adjIdxMap := jM; needFacts := nf
              r' := r'.push pw
            pMat' := pMat'.push r'.toList
          pure (UbWit.outlier B M pMat'.toList)
      lksOut := lksOut.push (some (negW, ubW))
  -- 7. Group needed DFacts by round 0..maxR and assign final Radix16 indices
  let mut maxR := 0
  let mut byRound : Std.HashMap Nat (Array (DFact × SymOrigin)) := {}
  for f in needFacts do
    let some src := orig.get? f | return none
    let r := match src with | .base _ => 0 | .step r _ => r
    if r > maxR then maxR := r
    byRound := byRound.insert r ((byRound.getD r #[]).push (f, src))
  if maxR > 128 then return none
  let mut factsArr : Array DFact := #[]
  let mut factIdx : Std.HashMap DFact Nat := {}
  let mut baseSpecs : Array BaseSpec := #[]
  let mut usedZ : Std.HashSet Nat := {}
  for (f, src) in byRound.getD 0 #[] do
    let idx := factsArr.size
    factsArr := factsArr.push f; factIdx := factIdx.insert f idx
    match src with
    | .base bs =>
      baseSpecs := baseSpecs.push bs
      match bs with
      | .boolZero zi => usedZ := usedZ.insert zi
      | .pairZero zi _ => usedZ := usedZ.insert zi
      | .constBool => pure ()
    | _ => return none
  let mut roundsOut : Array (List DerivStep) := #[]
  for r in [1:(maxR + 1)] do
    let mut rSteps : Array DerivStep := #[]
    for (f, src) in byRound.getD r #[] do
      let idx := factsArr.size
      factsArr := factsArr.push f; factIdx := factIdx.insert f idx
      match src with
      | .step _ (.r3Bool p q) =>
        let some pi := factIdx.get? (.pair p q) | return none
        let some bi := factIdx.get? (.bool p) | return none
        let some qi := factIdx.get? (.bool q) | return none
        rSteps := rSteps.push (.r3Bool pi bi qi)
      | .step _ (.r3LeL p q) =>
        let some pi := factIdx.get? (.pair p q) | return none
        let some bi := factIdx.get? (.bool p) | return none
        let some qi := factIdx.get? (.bool q) | return none
        rSteps := rSteps.push (.r3LeL pi bi qi)
      | .step _ (.r3LeR p q) =>
        let some pi := factIdx.get? (.pair p q) | return none
        let some bi := factIdx.get? (.bool p) | return none
        let some qi := factIdx.get? (.bool q) | return none
        rSteps := rSteps.push (.r3LeR pi bi qi)
      | .step _ (.zwoDir a b) =>
        let some pi := factIdx.get? (.pair a b) | return none
        rSteps := rSteps.push (.zwoDir pi)
      | .step _ (.zwoTr s p col) =>
        let some z1 := factIdx.get? (.zwo s p) | return none
        let some z2 := factIdx.get? (.zwo p col) | return none
        rSteps := rSteps.push (.zwoTr z1 z2)
      | _ => return none
    roundsOut := roundsOut.push rSteps.toList
  -- 8. Build indexed specs for colBool, sums, ups, ancs, adjs
  let trEdges (es : List SymEdge) : Option (List IdxStep) :=
    es.mapM fun e => match e with
      | .le a b => (factIdx.get? (.le a b)).map .le
      | .zwo s col => do
        let zi ← factIdx.get? (.zwo s col)
        let si ← factIdx.get? (.bool (AdmissionSpec.Affine.mainCur s))
        let ci ← factIdx.get? (.bool (AdmissionSpec.Affine.mainCur col))
        return .zwo zi si ci
  let mut maxCol := 0
  let mut colBoolMap : Std.HashMap Nat Nat := {}
  for col in needCols do
    let some fid := factIdx.get? (.bool (AdmissionSpec.Affine.mainCur col)) | return none
    colBoolMap := colBoolMap.insert col fid
    if col + 1 > maxCol then maxCol := col + 1
  let mut sumSpecs : Array (Nat × List Nat) := #[]
  for S in sumsArr do
    let some sf := factIdx.get? (.bool S) | return none
    let some tb := S.terms.toList.mapM (fun (k, _) => factIdx.get? (.bool (AdmissionSpec.Affine.mainCur (k / 2)))) | return none
    sumSpecs := sumSpecs.push (sf, tb)
  let mut upSpecs : Array UpSpec := #[]
  for (u, a) in upsArr do
    if u == a then upSpecs := upSpecs.push .self
    else match upMap.get? (u, a) with
      | some .zwo =>
        let some zi := factIdx.get? (.zwo a u) | return none
        let some bi := factIdx.get? (.bool (AdmissionSpec.Affine.mainCur a)) | return none
        let some ui := factIdx.get? (.bool (AdmissionSpec.Affine.mainCur u)) | return none
        upSpecs := upSpecs.push (.zwo zi bi ui)
      | some (.path es) =>
        let some ui := factIdx.get? (.bool (AdmissionSpec.Affine.mainCur u)) | return none
        let some is := trEdges es | return none
        upSpecs := upSpecs.push (.path ui is)
      | _ => return none
  let mut ancSpecs : Array (Nat × List IdxStep) := #[]
  for (u, A) in ancsArr do
    let some ui := factIdx.get? (.bool (AdmissionSpec.Affine.mainCur u)) | return none
    let some is := trEdges (ancPath.getD (u, A) []) | return none
    ancSpecs := ancSpecs.push (ui, is)
  let mut adjSpecs : Array AdjSpec := #[]
  for (adj, _) in adjsArr do
    match adj with
    | .direct zi swap p q =>
      usedZ := usedZ.insert zi
      let some pi := factIdx.get? (.bool p) | return none
      let some qi := factIdx.get? (.bool q) | return none
      adjSpecs := adjSpecs.push (.direct zi swap pi qi)
    | .excl zi swap p qcols =>
      usedZ := usedZ.insert zi
      let some pi := factIdx.get? (.bool p) | return none
      let some qis := qcols.mapM (fun w => factIdx.get? (.bool (AdmissionSpec.Affine.mainCur w))) | return none
      adjSpecs := adjSpecs.push (.excl zi swap pi qis)
  -- 9. Build aw, nw, Radix16 tables, SegTrees
  let mut used : Array Nat := #[]
  if rowsArr.isEmpty then
    for zi in usedZ do
      used := treeNodes view.nodes affs (n + 1) view.zeros[zi]! used
  else
    for z in view.zeros do
      used := treeNodes view.nodes affs (n + 1) z used
  let usedSet : Std.HashSet Nat := used.foldl (fun s i => s.insert i) {}
  let aw := r16Of (fun i => if i < n then some (affs[i]?.join) else none) n
  let nw := r16Of (fun i => if usedSet.contains i then view.nodes[i]? else none) n
  let facts := r16Of (fun i => factsArr[i]?) factsArr.size
  let colBool := r16Of (fun col => colBoolMap.get? col) maxCol
  let sumsR := r16Of (fun i => sumsArr[i]?) sumsArr.size
  let upsR := r16Of (fun i => upsArr[i]?) upsArr.size
  let ancsR := r16Of (fun i => ancsArr[i]?) ancsArr.size
  let adjsR := r16Of (fun i => (adjsArr[i]?).map Prod.snd) adjsArr.size
  let data : DynWitBCData := {
    facts, baseSpecs := baseSpecs.toList, rounds := roundsOut.toList, colBool,
    sumsR, sumSpecs := sumSpecs.toList, upsR, upSpecs := upSpecs.toList,
    ancsR, ancSpecs := ancSpecs.toList, adjsR, adjSpecs := adjSpecs.toList,
    lks := lksOut.toList }
  return some {
    aw, nw, nodesT := segOf c.graph.nodes.toList 128,
    zerosT := segOf c.graph.zeros.toList 64,
    rows := rowsArr.toList, data }

/-! ## Lean-Source Formatting -/

def fmtGoldilocks (g : Goldilocks) : String := s!"(g {g.val.toNat})"
def fmtSource : Cryptix.CertiFRI.Stark.Source → String
  | .preprocessed => ".preprocessed" | .main => ".main" | .stage2 => ".stage2"
def fmtColRef (c : Cryptix.CertiFRI.Stark.ColRef) : String := s!"⟨{fmtSource c.source}, {c.next}, {c.index}⟩"
def fmtNode : Node Goldilocks → String
  | .const g => s!".const {fmtGoldilocks g}"
  | .var c => s!".var {fmtColRef c}"
  | .pub i => s!".pub {i}"
  | .isFirstRow => ".isFirstRow" | .isLastRow => ".isLastRow" | .isTransition => ".isTransition"
  | .add a b => s!".add {a} {b}" | .sub a b => s!".sub {a} {b}"
  | .mul a b => s!".mul {a} {b}" | .neg a => s!".neg {a}"
def fmtNodeView : AdmissionSpec.NodeView → String
  | .mul a b => s!"(.mul {a} {b})" | .neg a => s!"(.neg {a})" | .isTransition => ".isTransition"
  | .add a b => s!"(.add {a} {b})" | .sub a b => s!"(.sub {a} {b})" | .const v => s!"(.const {v})"
  | .publicInput i => s!"(.publicInput {i})" | .isFirstRow => ".isFirstRow" | .isLastRow => ".isLastRow"
  | .var c => s!"(.var ⟨{match c.source with | .main => ".main" | .preprocessed => ".preprocessed" | .stage2 => ".stage2"}, {c.next}, {c.index}⟩)"
def fmtAffine (a : AdmissionSpec.Affine) : String :=
  let ts := ", ".intercalate (a.terms.toList.map fun (k, v) => s!"({k}, {v})")
  s!"⟨{a.c}, #[{ts}]⟩"
def fmtOptAffine : Option AdmissionSpec.Affine → String
  | none => "none" | some a => s!"(some {fmtAffine a})"
def fmtR16 {α : Type} (f : α → String) : Radix16 α → String
  | .empty => ".empty"
  | .leaf a => s!"(.leaf {f a})"
  | .node c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    "(.node " ++ " ".intercalate [fmtR16 f c0, fmtR16 f c1, fmtR16 f c2, fmtR16 f c3, fmtR16 f c4,
      fmtR16 f c5, fmtR16 f c6, fmtR16 f c7, fmtR16 f c8, fmtR16 f c9, fmtR16 f c10, fmtR16 f c11,
      fmtR16 f c12, fmtR16 f c13, fmtR16 f c14, fmtR16 f c15] ++ ")"
def fmtNatList (xs : List Nat) : String := s!"[{", ".intercalate (xs.map toString)}]"
def fmtLookup (l : Cryptix.CertiFRI.Stark.Lookup) : String :=
  s!"⟨{l.multiplicity}, #[{", ".intercalate (l.args.toList.map toString)}]⟩"
def fmtEntry (e : DisjEntry) : String :=
  s!"({e.1}, {e.2.1}, {e.2.2.1}, {e.2.2.2.1}, {fmtNatList e.2.2.2.2})"
def fmtWs : Option (List Nat × Nat × List (List Nat)) → String
  | none => "none"
  | some (B, M, pw) => s!"(some ({fmtNatList B}, {M}, [{", ".intercalate (pw.map fmtNatList)}]))"
def fmtDFact : DFact → String
  | .bool a => s!"(.bool {fmtAffine a})"
  | .pair a b => s!"(.pair {fmtAffine a} {fmtAffine b})"
  | .zwo s c => s!"(.zwo {s} {c})"
  | .le a b => s!"(.le {fmtAffine a} {fmtAffine b})"
def fmtBaseSpec : BaseSpec → String
  | .constBool => ".constBool"
  | .boolZero zi => s!"(.boolZero {zi})"
  | .pairZero zi swap => s!"(.pairZero {zi} {swap})"
def fmtDerivStep : DerivStep → String
  | .r3Bool p b q => s!"(.r3Bool {p} {b} {q})"
  | .r3LeL p b q => s!"(.r3LeL {p} {b} {q})"
  | .r3LeR p b q => s!"(.r3LeR {p} {b} {q})"
  | .zwoDir p => s!"(.zwoDir {p})"
  | .zwoTr z1 z2 => s!"(.zwoTr {z1} {z2})"
def fmtIdxStep : IdxStep → String
  | .le fi => s!"(.le {fi})"
  | .zwo z s c => s!"(.zwo {z} {s} {c})"
def fmtUpSpec : UpSpec → String
  | .self => ".self"
  | .zwo z b u => s!"(.zwo {z} {b} {u})"
  | .path u es => s!"(.path {u} [{", ".intercalate (es.map fmtIdxStep)}])"
def fmtAdjSpec : AdjSpec → String
  | .direct zi sw p q => s!"(.direct {zi} {sw} {p} {q})"
  | .excl zi sw p qs => s!"(.excl {zi} {sw} {p} {fmtNatList qs})"
def fmtAdjRec (r : AdjRec) : String :=
  s!"({fmtAffine r.1}, {fmtOptAffine r.2.1}, {fmtNatList r.2.2})"
def fmtPairWit : PairWit → String
  | .none => ".none"
  | .sum s => s!"(.sum {s})"
  | .ups u v s => s!"(.ups {u} {v} {s})"
  | .anc u v j => s!"(.anc {u} {v} {j})"
  | .ancExcl u v j w fl => s!"(.ancExcl {u} {v} {j} {w} {fl})"
def fmtPairMat (m : List (List PairWit)) : String :=
  s!"[{", ".intercalate (m.map fun row => s!"[{", ".intercalate (row.map fmtPairWit)}]")}]"
def fmtSumTw : Sum Nat PairWit → String
  | .inl ri => s!"(.inl {ri})"
  | .inr pw => s!"(.inr {fmtPairWit pw})"
def fmtNegWit : NegWit → String
  | .posOnly => ".posOnly"
  | .buckets m ds =>
    let dsS := ", ".intercalate (ds.map fun (p, u, r) => s!"({p}, {u}, {r})")
    s!"(.buckets {fmtPairMat m} [{dsS}])"
  | .sumAnc p r m ancs =>
    let aS := ", ".intercalate (ancs.map fun (aid, tws) => s!"({aid}, [{", ".intercalate (tws.map fmtSumTw)}])")
    s!"(.sumAnc {p} {r} {fmtPairMat m} [{aS}])"
def fmtUbWit : UbWit → String
  | .sum => ".sum"
  | .outlier B M m => s!"(.outlier {fmtNatList B} {M} {fmtPairMat m})"
def fmtLkWitBC : Option (NegWit × UbWit) → String
  | none => "none"
  | some (nW, uW) => s!"(some ({fmtNegWit nW}, {fmtUbWit uW}))"
def fmtRow (r : List (Nat × Nat)) : String :=
  s!"[{", ".intercalate (r.map fun (a, b) => s!"({a}, {b})")}]"

/-- Split a `Radix16` into named defs for its depth-2 subtrees. -/
def r16Defs {α : Type} (name ty : String) (f : α → String) (t : Radix16 α) : List String × String :=
  let kids : Radix16 α → List (Radix16 α)
    | .node c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
      [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
    | _ => []
  let isEmpty : Radix16 α → Bool := fun r => match r with | .empty => true | _ => false
  match t with
  | .node .. =>
    let (defs, exprs) := (kids t).zipIdx.foldl (init := (([] : List String), ([] : List String)))
      fun (defs, exprs) (c1, i) =>
        if isEmpty c1 then (defs, exprs ++ [".empty"]) else
        let (defs2, exprs2) := (kids c1).zipIdx.foldl (init := (defs, ([] : List String)))
          fun (defs, exprs) (c2, j) =>
            if isEmpty c2 then (defs, exprs ++ [".empty"]) else
            let nm := s!"{name}_{i}_{j}"
            (defs ++ [s!"noncomputable def {nm} : {ty} := {fmtR16 f c2}\n"], exprs ++ [nm])
        let nm := s!"{name}_{i}"
        (defs2 ++ [s!"noncomputable def {nm} : {ty} := (.node {" ".intercalate exprs2})\n"], exprs ++ [nm])
    (defs, s!"(.node {" ".intercalate exprs})")
  | _ => ([], fmtR16 f t)

/-- Chunked list literal as named defs concatenated with `++`. -/
def listDefs {α : Type} (name ty : String) (f : α → String) (xs : List α) (k : Nat := 128) :
    List String × String :=
  let n := (xs.length + k - 1) / k
  let chunks := (List.range n).map fun i => (xs.drop (i * k)).take k
  let defs := chunks.zipIdx.map fun (ch, i) =>
    s!"noncomputable def {name}_{i} : List ({ty}) := [{", ".intercalate (ch.map f)}]\n"
  let expr := if n == 0 then "[]" else " ++ ".intercalate ((List.range n).map fun i => s!"{name}_{i}")
  (defs, s!"({expr})")

/-- `SegTree` of nodes with per-leaf length and witness-check theorems composed in `O(1)`. -/
def segDefs (t : SegTree (Node Goldilocks)) (base : Nat) (lCtr nCtr : IO.Ref Nat) :
    IO (List String × String × List String × String × String × String) := do
  match t with
  | .leaf xs =>
    let i ← lCtr.modifyGet fun n => (n, n + 1)
    let nm := s!"nl_{i}"
    let thms := [
      s!"theorem th_len_l_{i} : (SegTree.leaf {nm}).length = {xs.length} := by decide +kernel\n\n",
      s!"theorem th_aff_l_{i} : AffWitOk aw {base} (.leaf {nm}) := by\n  unfold AffWitOk; decide +kernel\n\n",
      s!"theorem th_nw_l_{i} : NodesSparseOk nw {base} (.leaf {nm}) := by\n  unfold NodesSparseOk; decide +kernel\n\n"]
    return ([s!"noncomputable def {nm} : List (Node Goldilocks) := [{", ".intercalate (xs.map fmtNode)}]\n"],
      s!"(.leaf {nm})", thms, s!"th_len_l_{i}", s!"th_aff_l_{i}", s!"th_nw_l_{i}")
  | .node l r =>
    let lLen := l.length
    let rLen := r.length
    let (dl, el, tl, lenl, affl, nwl) ← segDefs l base lCtr nCtr
    let (dr, er, tr, lenr, affr, nwr) ← segDefs r (base + lLen) lCtr nCtr
    let k ← nCtr.modifyGet fun n => (n, n + 1)
    let nt := s!"nt_{k}"
    let defN := s!"noncomputable def {nt} : SegTree (Node Goldilocks) := .node {el} {er}\n"
    let thms := [
      s!"theorem th_len_n_{k} : {nt}.length = {lLen + rLen} := by\n  unfold {nt}; exact seg_len_node_eq {lenl} {lenr} rfl\n\n",
      s!"theorem th_aff_n_{k} : AffWitOk aw {base} {nt} := by\n  unfold {nt}; exact affWitOk_node_eq (seg_add_eq {lenl} rfl) {affl} {affr}\n\n",
      s!"theorem th_nw_n_{k} : NodesSparseOk nw {base} {nt} := by\n  unfold {nt}; exact nodesSparseOk_node_eq (seg_add_eq {lenl} rfl) {nwl} {nwr}\n\n"]
    return (dl ++ dr ++ [defN], nt, tl ++ tr ++ thms, s!"th_len_n_{k}", s!"th_aff_n_{k}", s!"th_nw_n_{k}")

/-- `SegTree Nat` of zeros with per-leaf `MultiRowsOk` theorems composed in `O(1)`. -/
def zSegDefs (t : SegTree Nat) (nNodes : Nat) (emitRows : Bool) (lCtr nCtr : IO.Ref Nat) :
    IO (List String × String × List String × String) := do
  match t with
  | .leaf xs =>
    let i ← lCtr.modifyGet fun n => (n, n + 1)
    let nm := s!"zl_{i}"
    let thms := if emitRows then
      [s!"theorem th_rows_l_{i} : MultiRowsOk nw aw {nNodes} rows (.leaf {nm}) := by\n  unfold MultiRowsOk; decide +kernel\n\n"]
      else []
    return ([s!"noncomputable def {nm} : List Nat := {fmtNatList xs}\n"],
      s!"(.leaf {nm})", thms, s!"th_rows_l_{i}")
  | .node l r =>
    let (dl, el, tl, rl) ← zSegDefs l nNodes emitRows lCtr nCtr
    let (dr, er, tr, rr) ← zSegDefs r nNodes emitRows lCtr nCtr
    let k ← nCtr.modifyGet fun n => (n, n + 1)
    let zt := s!"zt_{k}"
    let defN := s!"noncomputable def {zt} : SegTree Nat := .node {el} {er}\n"
    let thms := if emitRows then
      [s!"theorem th_rows_n_{k} : MultiRowsOk nw aw {nNodes} rows {zt} := by\n  unfold {zt}; exact multiRowsOk_node {rl} {rr}\n\n"]
      else []
    return (dl ++ dr ++ [defN], zt, tl ++ tr ++ thms, s!"th_rows_n_{k}")

def emitCert (c : KeyCircuit) (w : DynWitA) (tag : String) : IO String := do
  let lCtr ← IO.mkRef 0
  let nCtr ← IO.mkRef 0
  let nNodes := c.graph.nodes.size
  let (nDefs, nExpr, segThms, lenRoot, affRoot, nwRoot) ← segDefs w.nodesT 0 lCtr nCtr
  let (zDefs, zExpr) := listDefs "zs" "Nat" toString c.graph.zeros.toList
  let (lDefs, lExpr) := listDefs "lks" "Lookup" fmtLookup c.graph.lookups.toList
  let (aDefs, aExpr) := r16Defs "aw" "Radix16 (Option AdmissionSpec.Affine)" fmtOptAffine w.aw
  let (wDefs, wExpr) := r16Defs "nw" "Radix16 AdmissionSpec.NodeView" fmtNodeView w.nw
  let (bDefs, bExpr) := listDefs "bt" "Nat × Nat" (fun (a, b) => s!"({a}, {b})") w.bt
  let (tDefs, tExpr) := listDefs "tab" "DisjEntry" fmtEntry w.tab
  let (sDefs, sExpr) := listDefs "ws" "Option (List Nat × Nat × List (List Nat))" fmtWs w.ws 32
  return "import Ix.Cert.ProgramBridge.DynMemsegTierA\n\n" ++
    "open CertiFri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark\nopen Ix.Cert.MultiStark\n" ++
    "open Ix.Cert.ProgramBridge.KeyStructuralCert\nopen Ix.Cert.ProgramBridge.DynamicMemsegCert\n\n" ++
    s!"namespace DynCert{tag}\n\n" ++
    "private abbrev g (n : Nat) : Goldilocks := Goldilocks.ofNat n\n\n" ++
    String.join nDefs ++
    s!"noncomputable def nodesT : SegTree (Node Goldilocks) := {nExpr}\n\n" ++
    String.join zDefs ++ String.join lDefs ++
    s!"noncomputable def kc : KeyCircuit := \{ mainWidth := {c.mainWidth}, preprocessedWidth := {c.preprocessedWidth}, " ++
    s!"preprocessedHeight := {c.preprocessedHeight}, maxConstraintDegree := {c.maxConstraintDegree}, " ++
    s!"lookupGroupSize := {c.lookupGroupSize}, lookupPrefixLen := {c.lookupPrefixLen}, " ++
    s!"graph := \{ nodes := ⟨nodesT.flatten⟩, zeros := {zExpr}.toArray, lookups := {lExpr}.toArray } }\n\n" ++
    String.join aDefs ++ s!"noncomputable def aw : Radix16 (Option AdmissionSpec.Affine) := {aExpr}\n\n" ++
    String.join wDefs ++ s!"noncomputable def nw : Radix16 AdmissionSpec.NodeView := {wExpr}\n\n" ++
    String.join bDefs ++ s!"noncomputable def bt : List (Nat × Nat) := {bExpr}\n\n" ++
    String.join tDefs ++ s!"noncomputable def tab : List DisjEntry := {tExpr}\n\n" ++
    String.join sDefs ++ s!"noncomputable def ws : List (Option (List Nat × Nat × List (List Nat))) := {sExpr}\n\n" ++
    String.join segThms ++
    s!"theorem aff_ok : AffWitOk aw 0 nodesT := by unfold nodesT; exact {affRoot}\n\n" ++
    s!"theorem nw_ok : NodesSparseOk nw 0 nodesT := by unfold nodesT; exact {nwRoot}\n\n" ++
    s!"theorem cap_ok : nodesT.length ≤ 2 ^ STR_TRIE_DEPTH := by\n  unfold nodesT; rw [{lenRoot}]; decide\n\n" ++
    s!"theorem nNodes_eq : kc.graph.nodes.size = {nNodes} := by\n  change nodesT.flatten.length = {nNodes}\n  rw [← SegTree.length_eq_flatten_length]; unfold nodesT; exact {lenRoot}\n\n" ++
    s!"theorem chk_ok' : checkDynAW nw aw {nNodes} kc.graph.zeros kc.graph.lookups.toList bt tab ws = true := by\n  decide +kernel\n\n" ++
    "theorem chk_ok : checkDynAW nw aw kc.graph.nodes.size kc.graph.zeros kc.graph.lookups.toList bt tab ws = true := by\n" ++
    "  rw [nNodes_eq]; exact chk_ok'\n\n" ++
    "theorem cert : Pinned.keyCircuitHasForbiddenMemseg kc = false :=\n" ++
    "  keyCircuitHasForbiddenMemseg_false_of_dynWit rfl cap_ok aff_ok nw_ok bt tab ws chk_ok\n\n" ++
    s!"end DynCert{tag}\n"

def emitCertBC (c : KeyCircuit) (w : DynWitBC) (tag : String) : IO String := do
  let lCtr ← IO.mkRef 0; let nCtr ← IO.mkRef 0
  let zlCtr ← IO.mkRef 0; let znCtr ← IO.mkRef 0
  let nNodes := c.graph.nodes.size
  let emitRows := !w.rows.isEmpty
  let (nDefs, nExpr, segThms, lenRoot, affRoot, nwRoot) ← segDefs w.nodesT 0 lCtr nCtr
  let (zDefs, zExpr, rowThms, rowRoot) ← zSegDefs w.zerosT nNodes emitRows zlCtr znCtr
  let (lDefs, lExpr) := listDefs "lks" "Lookup" fmtLookup c.graph.lookups.toList
  let (aDefs, aExpr) := r16Defs "aw" "Radix16 (Option AdmissionSpec.Affine)" fmtOptAffine w.aw
  let (wDefs, wExpr) := r16Defs "nw" "Radix16 AdmissionSpec.NodeView" fmtNodeView w.nw
  let (fDefs, fExpr) := r16Defs "facts" "Radix16 DFact" fmtDFact w.data.facts
  let (bsDefs, bsExpr) := listDefs "bs" "BaseSpec" fmtBaseSpec w.data.baseSpecs 64
  let (rdDefs, rdExpr) := listDefs "rds" "List DerivStep"
    (fun r => s!"[{", ".intercalate (r.map fmtDerivStep)}]") w.data.rounds 16
  let (cbDefs, cbExpr) := r16Defs "cb" "Radix16 Nat" toString w.data.colBool
  let (smDefs, smExpr) := r16Defs "sumsR" "Radix16 AdmissionSpec.Affine" fmtAffine w.data.sumsR
  let (ssDefs, ssExpr) := listDefs "sumS" "Nat × List Nat"
    (fun (sf, tb) => s!"({sf}, {fmtNatList tb})") w.data.sumSpecs 32
  let (upDefs, upExpr) := r16Defs "upsR" "Radix16 (Nat × Nat)" (fun (u, a) => s!"({u}, {a})") w.data.upsR
  let (usDefs, usExpr) := listDefs "upS" "UpSpec" fmtUpSpec w.data.upSpecs 32
  let (anDefs, anExpr) := r16Defs "ancsR" "Radix16 (Nat × AdmissionSpec.Affine)"
    (fun (u, A) => s!"({u}, {fmtAffine A})") w.data.ancsR
  let (asDefs, asExpr) := listDefs "ancS" "Nat × List IdxStep"
    (fun (u, es) => s!"({u}, [{", ".intercalate (es.map fmtIdxStep)}])") w.data.ancSpecs 32
  let (ajDefs, ajExpr) := r16Defs "adjsR" "Radix16 AdjRec" fmtAdjRec w.data.adjsR
  let (jsDefs, jsExpr) := listDefs "adjS" "AdjSpec" fmtAdjSpec w.data.adjSpecs 32
  let (lkWDefs, lkWExpr) := listDefs "lkW" "Option (NegWit × UbWit)" fmtLkWitBC w.data.lks 16
  let rowsDef := s!"noncomputable def rows : List (List (Nat × Nat)) := [{", ".intercalate (w.rows.map fmtRow)}]\n\n"
  let hRowsProof :=
    if emitRows then
      s!"theorem rows_ok' : MultiRowsOk nw aw {nNodes} rows zerosT := by unfold zerosT; exact {rowRoot}\n\n" ++
      "theorem rows_ok : rows = [] ∨ MultiRowsOk nw aw kc.graph.nodes.size rows zerosT := by\n  rw [nNodes_eq]; exact Or.inr rows_ok'\n\n"
    else
      "theorem rows_ok : rows = [] ∨ MultiRowsOk nw aw kc.graph.nodes.size rows zerosT := Or.inl rfl\n\n"
  return "import Ix.Cert.ProgramBridge.DynMemsegTierBC\n\n" ++
    "open CertiFri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark\nopen Ix.Cert.MultiStark\n" ++
    "open Ix.Cert.ProgramBridge.KeyStructuralCert\nopen Ix.Cert.ProgramBridge.DynamicMemsegCert\n\n" ++
    s!"namespace DynCert{tag}\n\n" ++
    "private abbrev g (n : Nat) : Goldilocks := Goldilocks.ofNat n\n\n" ++
    String.join nDefs ++
    s!"noncomputable def nodesT : SegTree (Node Goldilocks) := {nExpr}\n\n" ++
    String.join zDefs ++
    s!"noncomputable def zerosT : SegTree Nat := {zExpr}\n\n" ++
    String.join lDefs ++
    s!"noncomputable def kc : KeyCircuit := \{ mainWidth := {c.mainWidth}, preprocessedWidth := {c.preprocessedWidth}, " ++
    s!"preprocessedHeight := {c.preprocessedHeight}, maxConstraintDegree := {c.maxConstraintDegree}, " ++
    s!"lookupGroupSize := {c.lookupGroupSize}, lookupPrefixLen := {c.lookupPrefixLen}, " ++
    s!"graph := \{ nodes := ⟨nodesT.flatten⟩, zeros := ⟨zerosT.flatten⟩, lookups := {lExpr}.toArray } }\n\n" ++
    String.join aDefs ++ s!"noncomputable def aw : Radix16 (Option AdmissionSpec.Affine) := {aExpr}\n\n" ++
    String.join wDefs ++ s!"noncomputable def nw : Radix16 AdmissionSpec.NodeView := {wExpr}\n\n" ++
    rowsDef ++
    String.join fDefs ++ s!"noncomputable def facts : Radix16 DFact := {fExpr}\n\n" ++
    String.join bsDefs ++ s!"noncomputable def baseSpecs : List BaseSpec := {bsExpr}\n\n" ++
    String.join rdDefs ++ s!"noncomputable def rounds : List (List DerivStep) := {rdExpr}\n\n" ++
    String.join cbDefs ++ s!"noncomputable def colBool : Radix16 Nat := {cbExpr}\n\n" ++
    String.join smDefs ++ s!"noncomputable def sumsR : Radix16 AdmissionSpec.Affine := {smExpr}\n\n" ++
    String.join ssDefs ++ s!"noncomputable def sumSpecs : List (Nat × List Nat) := {ssExpr}\n\n" ++
    String.join upDefs ++ s!"noncomputable def upsR : Radix16 (Nat × Nat) := {upExpr}\n\n" ++
    String.join usDefs ++ s!"noncomputable def upSpecs : List UpSpec := {usExpr}\n\n" ++
    String.join anDefs ++ s!"noncomputable def ancsR : Radix16 (Nat × AdmissionSpec.Affine) := {anExpr}\n\n" ++
    String.join asDefs ++ s!"noncomputable def ancSpecs : List (Nat × List IdxStep) := {asExpr}\n\n" ++
    String.join ajDefs ++ s!"noncomputable def adjsR : Radix16 AdjRec := {ajExpr}\n\n" ++
    String.join jsDefs ++ s!"noncomputable def adjSpecs : List AdjSpec := {jsExpr}\n\n" ++
    String.join lkWDefs ++ s!"noncomputable def lkW : List (Option (NegWit × UbWit)) := {lkWExpr}\n\n" ++
    "noncomputable def wit : DynWitBCData := { facts, baseSpecs, rounds, colBool, sumsR, sumSpecs, upsR, upSpecs, ancsR, ancSpecs, adjsR, adjSpecs, lks := lkW }\n\n" ++
    String.join segThms ++
    s!"theorem aff_ok : AffWitOk aw 0 nodesT := by unfold nodesT; exact {affRoot}\n\n" ++
    s!"theorem nw_ok : NodesSparseOk nw 0 nodesT := by unfold nodesT; exact {nwRoot}\n\n" ++
    s!"theorem cap_ok : nodesT.length ≤ 2 ^ STR_TRIE_DEPTH := by\n  unfold nodesT; rw [{lenRoot}]; decide\n\n" ++
    s!"theorem nNodes_eq : kc.graph.nodes.size = {nNodes} := by\n  change nodesT.flatten.length = {nNodes}\n  rw [← SegTree.length_eq_flatten_length]; unfold nodesT; exact {lenRoot}\n\n" ++
    String.join rowThms ++ hRowsProof ++
    s!"theorem chk_ok' : checkDynBCW nw aw {nNodes} kc.graph.zeros kc.graph.lookups.toList rows wit = true := by\n  decide +kernel\n\n" ++
    "theorem chk_ok : checkDynBCW nw aw kc.graph.nodes.size kc.graph.zeros kc.graph.lookups.toList rows wit = true := by\n" ++
    "  rw [nNodes_eq]; exact chk_ok'\n\n" ++
    "theorem cert : Pinned.keyCircuitHasForbiddenMemseg kc = false :=\n" ++
    "  keyCircuitHasForbiddenMemseg_false_of_dynWitBC rfl cap_ok aff_ok nw_ok rfl rows rows_ok wit chk_ok\n\n" ++
    s!"end DynCert{tag}\n"

def isDyn (c : KeyCircuit) : Bool :=
  let cv := Pinned.KeyCircuit.toAdmissionView c
  if (AdmissionSpec.circuitMemsegWidth? cv).isSome || cv.lookups.isEmpty then false else
  let affs := AdmissionSpec.computeAffines cv.nodes false
  cv.lookups.any fun lk =>
    let mConst := (affs[lk.multiplicity]?.join).bind AdmissionSpec.Affine.asConst?
    !(lk.multiplicity < cv.nodes.size && mConst == some 0) && !lk.args.isEmpty &&
      ((affs[lk.args[0]!]?.join).bind AdmissionSpec.Affine.asConst?).isNone

/-- `lean --run Scripts/EmitDynMemsegCerts.lean KEY.bin OUTDIR TAG [ci ...]`: decode the key, build and
natively check the Tier A (or Tier B/C) witness of every dynamic-channel circuit, print the
coverage, and write a kernel-checked certificate module `OUTDIR/DynCert_TAG_ci.lean` for each
listed circuit index. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | keyPath :: outDir :: name :: cis =>
    let emitList := cis.map String.toNat!
    let bytes ← IO.FS.readBinFile keyPath
    let some key := decodeKey bytes | throw (IO.userError "key decode failed")
    let mut nDyn := 0; let mut nA := 0; let mut nBC := 0; let mut fails : Array Nat := #[]
    for ci in [0:key.circuits.size] do
      let c := key.circuits[ci]!
      if !isDyn c then continue
      nDyn := nDyn + 1
      let n := c.graph.nodes.size
      let mut doneA := false
      if let some wA := buildWitA c then
        let okA := checkAffWitTree wA.aw 0 wA.nodesT && checkNodesSparseTree wA.nw 0 wA.nodesT &&
          checkDynAW wA.nw wA.aw n c.graph.zeros c.graph.lookups.toList wA.bt wA.tab wA.ws
        if okA then
          doneA := true
          nA := nA + 1
          if emitList.contains ci then
            let tag := s!"{name.replace "-" "_"}_{ci}"
            IO.FS.writeFile s!"{outDir}/DynCert_{tag}.lean" (← emitCert c wA tag)
            IO.println s!"  emitted TierA {name} ci={ci} nodes={n} ok=true"
      if !doneA then
        match buildWitBC c with
        | none =>
          fails := fails.push ci
          if emitList.contains ci then
            IO.eprintln s!"  refusing to emit {name} ci={ci}: buildWitBC returned none"
        | some wBC =>
          let okRows := wBC.rows.isEmpty || checkMultiRowsTree wBC.nw wBC.aw n wBC.rows wBC.zerosT
          let okBC := checkAffWitTree wBC.aw 0 wBC.nodesT && checkNodesSparseTree wBC.nw 0 wBC.nodesT &&
            okRows && checkDynBCW wBC.nw wBC.aw n c.graph.zeros c.graph.lookups.toList wBC.rows wBC.data
          if okBC then
            nBC := nBC + 1
            if emitList.contains ci then
              let tag := s!"{name.replace "-" "_"}_{ci}"
              IO.FS.writeFile s!"{outDir}/DynCert_{tag}.lean" (← emitCertBC c wBC tag)
              let tier := if wBC.rows.isEmpty then "TierB" else s!"TierC(rows={wBC.rows.length})"
              IO.println s!"  emitted {tier} {name} ci={ci} nodes={n} rounds={wBC.data.rounds.length} base={wBC.data.baseSpecs.length} ok=true"
          else
            fails := fails.push ci
            if emitList.contains ci then
              IO.eprintln s!"  refusing to emit {name} ci={ci}: Tier B/C witness check failed"
    IO.println s!"{name}: dynamicCircuits={nDyn} tierA={nA} tierBC={nBC} pass={nA + nBC}/{nDyn} fail={fails.size} fail={fails}"
    return if fails.isEmpty then 0 else 1
  | _ =>
    IO.eprintln "usage: lean --run Scripts/EmitDynMemsegCerts.lean KEY.bin OUTDIR TAG [ci ...]"
    return 1
