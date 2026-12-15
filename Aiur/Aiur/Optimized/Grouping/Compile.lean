import Aiur.Optimized.Grouping.Packets

namespace Aiur.Optimized.Grouping
open Circuit

variable {F : Type} [Field F] [DecidableEq F]

/-- Fast polynomial simplifier primitives mirroring `Polynomial.simplify` without
re-traversing already-simplified children. -/
private def simpAdd : Polynomial F → Polynomial F → Polynomial F
  | .const a, .const b => .const (a + b)
  | .const a, b => if a = 0 then b else .add (.const a) b
  | a, .const b => if b = 0 then a else .add a (.const b)
  | a, b => .add a b

private def simpSub (a b : Polynomial F) : Polynomial F :=
  if a == b then .const 0
  else match a, b with
  | .const a, .const b => .const (a - b)
  | a, .const b => if b = 0 then a else .sub a (.const b)
  | a, b => .sub a b

private def simpMul : Polynomial F → Polynomial F → Polynomial F
  | .const c, b =>
      if c = 0 then .const 0
      else match b with
      | .const b => .const (c * b)
      | b => if c = 1 then b else .mul (.const c) b
  | a, .const b =>
      if b = 0 then .const 0 else if b = 1 then a else .mul a (.const b)
  | a, b => .mul a b

private def eraseSet (priv : Std.HashSet Nat) (p : Polynomial F) : Polynomial F :=
  substSimpPre (fun v => if priv.contains v then .const 0 else .var v) p

private def silentSet (priv : Std.HashSet Nat) (p : Polynomial F) : Bool :=
  eraseSet priv p == .const 0

private def gateSet (selector : Nat) (priv : Std.HashSet Nat) (p : Polynomial F) : Polynomial F :=
  if silentSet priv p then p.simplify else Polynomial.simplify (.mul (.var selector) p)

/-- Single-pass O(|p|) bottom-up argument selector returning
`(erased, simplified, selected)` with O(1) `HashSet` membership and optional
single extra candidate variable (avoiding `HashSet` copies during greedy search). -/
private def selectArgumentAux (selector : Nat) (priv : Std.HashSet Nat) (extra : Option Nat) :
    Polynomial F → Polynomial F × Polynomial F × Polynomial F
  | .const c =>
      let b := if c = 0 then .const 0 else simpMul (.var selector) (.const c)
      (.const c, .const c, b)
  | .var v =>
      if priv.contains v || extra == some v then
        (.const 0, .var v, .var v)
      else
        (.var v, .var v, .mul (.var selector) (.var v))
  | .add a b =>
      let (ea, sa, ba) := selectArgumentAux selector priv extra a
      let (eb, sb, bb) := selectArgumentAux selector priv extra b
      let e := simpAdd ea eb
      let s := simpAdd sa sb
      if e == .const 0 then (e, s, s)
      else
        let direct := simpMul (.var selector) s
        if direct.degree ≤ 1 then (e, s, direct)
        else
          let cand := simpAdd ba bb
          (e, s, if cand.degree < direct.degree then cand else direct)
  | .sub a b =>
      let (ea, sa, ba) := selectArgumentAux selector priv extra a
      let (eb, sb, bb) := selectArgumentAux selector priv extra b
      let e := simpSub ea eb
      let s := simpSub sa sb
      if e == .const 0 then (e, s, s)
      else
        let direct := simpMul (.var selector) s
        if direct.degree ≤ 1 then (e, s, direct)
        else
          let cand := simpSub ba bb
          (e, s, if cand.degree < direct.degree then cand else direct)
  | .mul a b =>
      let (ea, sa, ba) := selectArgumentAux selector priv extra a
      let (eb, sb, bb) := selectArgumentAux selector priv extra b
      let e := simpMul ea eb
      let s := simpMul sa sb
      if e == .const 0 then (e, s, s)
      else
        let direct := simpMul (.var selector) s
        if direct.degree ≤ 1 then (e, s, direct)
        else
          let left := simpMul ba sb
          let right := simpMul sa bb
          let bestRD := if right.degree < direct.degree then right else direct
          (e, s, if left.degree < bestRD.degree then left else bestRD)

private def selectArgumentSet (selector : Nat) (priv : Std.HashSet Nat)
    (p : Polynomial F) (extra : Option Nat := none) : Polynomial F :=
  (selectArgumentAux selector priv extra p).2.2

/-- Bounded monomial-support heuristic for silencing `p` under already-private
columns `skip`. Short-circuits whenever a factor is already silenced, and avoids
exponential Cartesian blowup on wide products by silencing whichever factor has
fewer support terms when the product would exceed `maxSupportTerms`. -/
private def maxSupportTerms : Nat := 64

private def supportsAvoiding (skip : Std.HashSet Nat) : Polynomial F → List (List Nat)
  | .const x => if x = 0 then [] else [[]]
  | .var v => if skip.contains v then [] else [[v]]
  | .add a b | .sub a b => supportsAvoiding skip a ++ supportsAvoiding skip b
  | .mul a b =>
      let sa := supportsAvoiding skip a
      if sa.isEmpty then []
      else
        let sb := supportsAvoiding skip b
        if sb.isEmpty then []
        else if sa.length * sb.length ≤ maxSupportTerms then
          sa.flatMap fun x => sb.map fun y => (x ++ y).dedup
        else if sa.length ≤ sb.length then sa
        else sb

private def dedupPolys (ps : List (Polynomial F)) : List (Polynomial F) := Id.run do
  let mut seen : Std.HashMap UInt64 (List (Polynomial F)) := {}
  let mut out : List (Polynomial F) := []
  for p in ps do
    let k := equationKey p
    let bucket := seen.getD k []
    if !bucket.contains p then
      seen := seen.insert k (p :: bucket)
      out := p :: out
  return out.reverse

/-- Select the smallest-degree form while keeping the original expression
order. In particular `(1 - branch) * x` can become `(member - branch) * x`
when `branch` is private, avoiding a cubic lookup and its lifted column.
The row and packet certificates check the resulting expressions. -/
def selectArgument (selector : Nat) (privateCols : List Nat) (p : Polynomial F) : Polynomial F :=
  selectArgumentSet selector (Std.HashSet.ofList privateCols) p

private def isUnivariateZeroAtZero (p : Polynomial F) : Bool :=
  if p.degree == 2 then
    match (Polynomial.vars p).eraseDups with
    | [v] => silentSet (({} : Std.HashSet Nat).insert v) p
    | _ => false
  else false

def privateColumns (source : Chip F) (selector : Nat)
    (lookupArgs : List (Polynomial F) := []) (maxConstraintDegree : Nat := 3)
    (allowDeg2Enables : Bool := false) :
    Except String (List Nat) := do
  let quiet := source.sends.map (·.enable) ++ source.memory.map (·.enable)
  let quietReq := if allowDeg2Enables then quiet.filter (·.degree ≥ 2) else quiet
  let boolReq := source.constraints.filter isUnivariateZeroAtZero
  let threshold := maxConstraintDegree - 1
  let required := source.constraints.filter (·.degree > threshold) ++ boolReq ++ quietReq
  let mut columns : List Nat := [selector]
  let mut colSet : Std.HashSet Nat := ({} : Std.HashSet Nat).insert selector
  let mut terms : Array (List Nat) := #[]
  for p in required do
    if !silentSet colSet p then
      for xs in supportsAvoiding colSet p do
        if !xs.isEmpty then
          terms := terms.push xs
  for _ in List.range source.numVars do
    if terms.isEmpty then break
    let mut counts : Std.HashMap Nat Nat := {}
    let mut bestVar : Nat := selector
    let mut bestScore : Nat := 0
    for xs in terms do
      for v in xs do
        if !colSet.contains v then
          let sc := counts.getD v 0 + 1
          counts := counts.insert v sc
          if sc > bestScore || (sc == bestScore && v < bestVar) then
            bestVar := v
            bestScore := sc
    if bestScore == 0 then break
    columns := bestVar :: columns
    colSet := colSet.insert bestVar
    terms := terms.filter fun xs => !xs.contains bestVar
  -- Cancellation can leave an empty support. A conservative fallback is still
  -- cheap for such uncommon chips, and the result is checked independently.
  for p in required do
    unless silentSet colSet p do
      for v in Polynomial.vars p do
        if !colSet.contains v then
          columns := v :: columns
          colSet := colSet.insert v
  -- One additional private factor can silence many quadratic arguments.
  -- Use an inverted variable-to-pending index sorted by upper bound so each
  -- candidate is evaluated only on the pending arguments that mention it.
  let mut pending : Array (Polynomial F) :=
    (dedupPolys (lookupArgs.filter fun p => (selectArgumentSet selector colSet p).degree > 2)).toArray
  for _ in List.range source.numVars do
    if pending.isEmpty then break
    let mut varToPending : Std.HashMap Nat (List Nat) := {}
    for (p, idx) in pending.toList.zipIdx do
      let mut seenVars : Std.HashSet Nat := {}
      for v in Polynomial.vars p do
        if !colSet.contains v && !seenVars.contains v then
          seenVars := seenVars.insert v
          varToPending := varToPending.insert v (idx :: varToPending.getD v [])
    let cands := (varToPending.toList.map fun (v, idxs) => (v, idxs.length, idxs)).mergeSort
      fun a b => if a.2.1 != b.2.1 then a.2.1 > b.2.1 else a.1 ≤ b.1
    let mut bestVar : Nat := selector
    let mut bestScore : Nat := 0
    for (v, upper, idxs) in cands do
      if upper < bestScore || (upper == bestScore && bestScore > 0 && v ≥ bestVar) then
        break
      let mut sc : Nat := 0
      for idx in idxs do
        if let some p := pending[idx]? then
          if (selectArgumentSet selector colSet p (some v)).degree ≤ 2 then
            sc := sc + 1
      if sc > bestScore || (sc == bestScore && sc > 0 && v < bestVar) then
        bestVar := v
        bestScore := sc
    if bestScore == 0 then break
    let nextSet := colSet.insert bestVar
    let remaining := pending.filter fun p => (selectArgumentSet selector nextSet p).degree > 2
    if remaining.size ≥ pending.size then break
    columns := bestVar :: columns
    colSet := nextSet
    pending := remaining
  unless required.all (silentSet colSet) do throw s!"cannot silence group member {source.name}"
  unless columns.all (· < source.numVars) do throw "group private column out of bounds"
  return columns.mergeSort (· ≤ ·)

/-! ### `C7a` / `C7b` / `C2` Heuristics (all verified downstream by `Grouping.certify`) -/

private structure BucketSortKey where
  maxArgDeg : Nat
  enableDeg : Nat
  width : Nat
  channelTag : Nat
  channelId : Nat
  origIdx : Nat

private def bucketSortKeyLe (a b : BucketSortKey) : Bool :=
  if a.maxArgDeg != b.maxArgDeg then a.maxArgDeg > b.maxArgDeg
  else if a.enableDeg != b.enableDeg then a.enableDeg > b.enableDeg
  else if a.width != b.width then a.width > b.width
  else if a.channelTag != b.channelTag then a.channelTag < b.channelTag
  else if a.channelId != b.channelId then a.channelId < b.channelId
  else a.origIdx ≤ b.origIdx

private def lookupChannelKey (id : String → Except String Nat) (origin : Chip F) (k : Nat) :
    Nat × Nat :=
  if hk : k < origin.sends.length then
    let s := origin.sends[k]'hk
    (1, (id s.channel).toOption.getD 0)
  else if hm : k - origin.sends.length < origin.memory.length then
    let mem := origin.memory[k - origin.sends.length]'hm
    (2, mem.value.words.length)
  else
    (3, k)

private def minChannelKey (id : String → Except String Nat) (origin : Chip F) (B : List Nat) :
    Nat × Nat :=
  match B with
  | [] => (3, 0)
  | k :: ks =>
      ks.foldl (fun best j =>
        let cand := lookupChannelKey id origin j
        if cand.1 < best.1 || (cand.1 == best.1 && cand.2 < best.2) then cand else best)
        (lookupChannelKey id origin k)

/-- True when `p` is a subtraction-free affine sum of witness variables (or `0`),
so scaling it by a multi-unit channel tag (`ROM = 2`) inside a compacted `C2`
bucket cannot produce negative `-2 * b` channel-tag terms or nonlinear `args[0]`
expressions that defeat `AdmissionSpec`'s static `MEMSEG = 16` bound check. -/
private def isPosVarSum : Polynomial F → Bool
  | .const c => c == 0
  | .var _ => true
  | .add a b => isPosVarSum a && isPosVarSum b
  | .sub _ _ | .mul _ _ => false

/-- True when `p` is affine (degree `≤ 1`), ensuring `args[0]` of a compacted
`C2` bucket remains affine so clique-based channel upper bounds apply across
arbitrarily large grouped circuits. -/
private def isAffinePoly : Polynomial F → Bool
  | .const _ | .var _ => true
  | .add a b | .sub a b => isAffinePoly a && isAffinePoly b
  | .mul (.const _) b | .mul b (.const _) => isAffinePoly b
  | .mul _ _ => false

/-- Build intra-chip mutually-exclusive raw-packet buckets (`C2`) for one member.
Returns a partition of `List.range origRequired.length` where every bucket is
sorted in ascending index order. Deg-1-only buckets that would rise to deg-2
only merge when `bucket.length ≥ 3` (so `retune` `g=4→2` strictly wins), while
deg-2 buckets (or merges staying deg ≤ 1) merge freely (`≥ 2`). -/
private def buildCompactBuckets (origin : Chip F) (selector : Nat) (privSet : Std.HashSet Nat)
    (origRequired actRequired : List (Lookup F)) (optimizeLookups : Bool)
    (singleton : Bool := false) :
    List (List Nat) := Id.run do
  let origArr := origRequired.toArray
  let actArr := actRequired.toArray
  let n := origArr.size
  if n < 2 then return (List.range n).map fun k => [k]
  let emptyLk : Lookup F := ⟨.const 0, []⟩
  let ctx := ExclCtx.ofConstraints origin.constraints
  let selFn (p : Polynomial F) : Polynomial F :=
    if singleton then p.simplify
    else if optimizeLookups then selectArgumentSet selector privSet p
    else gateSet selector privSet p
  let mut eligibleRev : List (Nat × Nat × Nat × Nat) := []
  let mut singletonsRev : List (List Nat) := []
  for k in List.range n do
    let origL := origArr[k]?.getD emptyLk
    let actL := actArr[k]?.getD emptyLk
    let origArgDeg := origL.args.foldl (fun acc w => max acc w.degree) 0
    let origEn := origL.enable.simplify
    let chSafe := isAffinePoly origEn && (k < origin.sends.length || isPosVarSum origEn) &&
      (singleton || silentSet privSet actL.enable)
    if ctx.isBool origL.enable && chSafe then
      let mut ok := true
      let mut gDeg := 0
      for w in actL.args do
        let raw :=
          if ctx.isZeroWhenOff origL.enable w then w
          else Polynomial.simplify (.mul actL.enable w)
        let sel := selFn raw
        if sel.degree > 2 then
          ok := false
          break
        gDeg := max gDeg sel.degree
      if ok then
        eligibleRev := (k, origArgDeg, gDeg, actL.args.length) :: eligibleRev
      else
        singletonsRev := [k] :: singletonsRev
    else
      singletonsRev := [k] :: singletonsRev
  let eligible := eligibleRev.reverse
  if eligible.length < 2 then return (List.range n).map fun k => [k]
  -- Pack live deg-2 and wider lookups first so compatible partners join them,
  -- and place identically-zero (`origEn = 0`) sends last so they are absorbed
  -- into same-or-wider live buckets for free rather than spawning all-zero slots.
  let isDead (k : Nat) : Bool := (origArr[k]?.getD emptyLk).enable.simplify == .const 0
  let sortedElig := eligible.mergeSort fun a b =>
    let da := isDead a.1
    let db := isDead b.1
    if da != db then !da
    else if a.2.1 != b.2.1 then a.2.1 > b.2.1
    else if a.2.2.2 != b.2.2.2 then a.2.2.2 > b.2.2.2
    else a.1 ≤ b.1
  let mut buckets : Array (List (Nat × Nat × Nat × Nat)) := #[]
  for item in sortedElig do
    let k := item.1
    let ek := (origArr[k]?.getD emptyLk).enable
    let deadK := isDead k
    let mut bestIdx : Option Nat := none
    let mut bestScore : Nat × Nat := (0, 0)
    for bIdx in List.range buckets.size do
      let b := buckets[bIdx]?.getD []
      let curMaxW := b.foldl (fun acc x => max acc x.2.2.2) 0
      let compat :=
        (!deadK || item.2.2.2 ≤ curMaxW) &&
        b.all fun prev =>
          let ep := (origArr[prev.1]?.getD emptyLk).enable
          ctx.isExcl ep ek && ctx.isExcl ek ep
      if compat then
        let newMaxW := max curMaxW item.2.2.2
        let extraW := newMaxW - curMaxW
        let hasDeg2 := if b.any (fun x => x.2.1 ≥ 2) then 0 else 1
        let score := (hasDeg2, extraW)
        match bestIdx with
        | none =>
            bestIdx := some bIdx
            bestScore := score
        | some _ =>
            if score.1 < bestScore.1 || (score.1 == bestScore.1 && score.2 < bestScore.2) then
              bestIdx := some bIdx
              bestScore := score
    match bestIdx with
    | some idx =>
        buckets := buckets.modify idx fun b => item :: b
    | none =>
        buckets := buckets.push [item]
  let mut finalBucketsRev : List (List Nat) := singletonsRev
  for b in buckets do
    let ks := (b.map Prod.fst).mergeSort (· ≤ ·)
    if ks.length ≤ 1 then
      finalBucketsRev := ks :: finalBucketsRev
    else
      let hasLive := b.any fun x => !isDead x.1
      let hadDeg2 := b.any fun x => x.2.1 ≥ 2
      let mergedDeg := b.foldl (fun acc x => max acc x.2.2.1) 0
      let profitable := hadDeg2 || mergedDeg ≤ 1 || ks.length ≥ 3
      let certOK := hasLive && profitable &&
        ctx.allPairwiseExcl (ks.map fun k => (origArr[k]?.getD emptyLk).enable)
      if certOK then
        finalBucketsRev := ks :: finalBucketsRev
      else
        for k in ks do
          finalBucketsRev := [k] :: finalBucketsRev
  return finalBucketsRev.reverse

/-- Local mirror of `lookup_groups::retune`'s `q = 4` dominance check (at standard
`blowup = 4`, `extDegree = 3` for MultiSTARK v6 `ExtVal3`) used by `C7b` to decide
whether a group already runs at quotient degree `q = 4` (so allowing constraint
degree up to `5` is free). -/
private def divCeilNat (a b : Nat) : Nat :=
  let b' := max b 1
  (a + b' - 1) / b'

private def nextPow2Nat (n : Nat) : Nat :=
  if n = 0 then 0
  else if n ≤ 1 then 1
  else 2 ^ (Nat.log2 (n - 1) + 1)

private def chunkLogupDeg (degs : List (Nat × Nat)) : Nat :=
  let sumP := (degs.map Prod.snd).sum
  let prod := sumP + 1
  let mult := degs.foldl (fun acc (md, pd) => max acc (md + sumP - pd)) 0
  max prod mult

private def logupDegChunks (degs : List (Nat × Nat)) (groupSize : Nat) : Nat := Id.run do
  let n := degs.length
  if n == 0 then return 1
  let g := max groupSize 1
  if n ≤ 1 || g ≤ 1 then
    return degs.foldl (fun acc d => max acc (chunkLogupDeg [d])) 1
  let numChunks := divCeilNat n g
  let rem := n % g
  let mut caps : Array Nat := Array.replicate numChunks g
  if rem != 0 then
    caps := caps.set! (numChunks - 1) rem
  let indexed := (degs.zipIdx).mergeSort fun a b =>
    if a.1.2 != b.1.2 then a.1.2 > b.1.2
    else if a.1.1 != b.1.1 then a.1.1 > b.1.1
    else a.2 ≤ b.2
  let mut buckets : Array (List (Nat × Nat)) := Array.replicate numChunks []
  let mut sumP : Array Nat := Array.replicate numChunks 0
  for (d, _) in indexed do
    let (md, pd) := d
    let mut bestB : Nat := 0
    let mut bestKey : Nat × Nat × Nat × Nat := (0, 0, 0, 0)
    let mut found := false
    for b in List.range numChunks do
      let bk := buckets[b]!
      let cap := caps[b]!
      if bk.length < cap then
        let newSum := sumP[b]! + pd
        let prod := newSum + 1
        let mut worstMult := md + newSum - pd
        for (pm, pp) in bk do
          worstMult := max worstMult (pm + newSum - pp)
        let key := (max prod worstMult, newSum, cap, b)
        if !found ||
            key.1 < bestKey.1 ||
            (key.1 == bestKey.1 &&
              (key.2.1 < bestKey.2.1 ||
                (key.2.1 == bestKey.2.1 &&
                  (key.2.2.1 < bestKey.2.2.1 ||
                    (key.2.2.1 == bestKey.2.2.1 && key.2.2.2 < bestKey.2.2.2))))) then
          bestB := b
          bestKey := key
          found := true
    buckets := buckets.modify bestB (d :: ·)
    sumP := sumP.modify bestB (· + pd)
  let mut worst := 1
  for bk in buckets do
    if !bk.isEmpty then
      worst := max worst (chunkLogupDeg bk)
  return worst

private def fftCostFor (stage2 quotient : Nat) (blowup : Nat := 4) (extDeg : Nat := 3) :
    Nat × Nat × Nat × Nat :=
  let logQ := Nat.log2 quotient
  let logB := Nat.log2 blowup
  let qd := quotient * extDeg
  let trace := (blowup + 1) * stage2
  let slope := (blowup + 1) * (stage2 + qd)
  let intercept := qd * (logQ + blowup * logB)
  let one := trace + qd * (max logQ 1 + blowup * max logB 1)
  let two := slope + intercept
  (one, two, slope, intercept)

private def costNoWorse (a b : Nat × Nat × Nat × Nat) : Bool :=
  a.1 ≤ b.1 && a.2.1 ≤ b.2.1 && a.2.2.1 ≤ b.2.2.1

private def costScoreLt (a b : Nat × Nat × Nat × Nat) : Bool :=
  a.2.2.1 < b.2.2.1 ||
    (a.2.2.1 == b.2.2.1 &&
      (a.2.2.2 < b.2.2.2 || (a.2.2.2 == b.2.2.2 && a.1 < b.1)))

/-- Compute `(stage2Width, quotientDeg)` selected by `lookup_groups::retune`
(at standard `blowup = 4`, `extDegree = 3` for MultiSTARK v6 `ExtVal3`). -/
def retuneShape (userMax : Nat) (degs : List (Nat × Nat))
    (blowup : Nat := 4) (extDeg : Nat := 3) : Nat × Nat :=
  let n := degs.length
  let initMaxDeg := max userMax (logupDegChunks degs 1)
  let initQ := nextPow2Nat (max initMaxDeg 2 - 1)
  let initS2 := max (divCeilNat n 1) 1 * extDeg
  let initCost := fftCostFor initS2 initQ blowup extDeg
  let maxGroup := max 1 (min n 8)
  let (_, bestS2, bestQ) := (List.range maxGroup).foldl (fun (bestCost, bestS2, bestQ) g0 =>
    let g := g0 + 1
    let maxD := max userMax (logupDegChunks degs g)
    let q := nextPow2Nat (max maxD 2 - 1)
    if q > blowup then (bestCost, bestS2, bestQ)
    else
      let s2 := max (divCeilNat n g) 1 * extDeg
      let c := fftCostFor s2 q blowup extDeg
      if costNoWorse c bestCost && costScoreLt c bestCost then (c, s2, q)
      else (bestCost, bestS2, bestQ)) (initCost, initS2, initQ)
  (bestS2, bestQ)

/-- Compute `(stage2Width, quotientDeg)` selected by `lookup_groups::retune`
for a grouped `Layout`. -/
def layoutRetuneShape (layout : Layout F) (blowup : Nat := 4) (extDeg : Nat := 3) : Nat × Nat :=
  let userMax := max 2 (layout.constraints.foldl (fun acc p => max acc p.degree) 0)
  let recvArgDeg := layout.receive.foldl (fun acc p => max acc p.degree) 0
  let sendDegs := layout.sends.map fun s =>
    (s.enable.degree, s.args.foldl (fun acc p => max acc p.degree) 0)
  retuneShape userMax ((1, recvArgDeg) :: sendDegs) blowup extDeg

omit [Field F] [DecidableEq F] in
/-- Compute `(stage2Width, quotientDeg)` selected by `lookup_groups::retune`
for an ungrouped `Chip`. -/
def chipRetuneShape (c : Chip F) (blowup : Nat := 4) (extDeg : Nat := 3) : Nat × Nat :=
  let userMax := max 2 (c.constraints.foldl (fun acc p => max acc p.degree) 0)
  let recvArgDeg :=
    let inDeg := if c.inputs.any (fun w => !w.words.isEmpty) then 1 else 0
    c.output.words.foldl (fun acc p => max acc p.degree) inDeg
  let sendDegs := c.sends.map fun s =>
    let resDeg := if s.result.words.isEmpty then 0 else 1
    let argDeg := s.args.foldl (fun acc w => w.words.foldl (fun d p => max d p.degree) acc) resDeg
    let enDeg := if s.enable == .const 0 then 0 else max 1 s.enable.degree
    (enDeg, argDeg)
  let memDegs := c.memory.map fun m =>
    let argDeg := m.value.words.foldl (fun d p => max d p.degree) m.address.degree
    let enDeg := if m.enable == .const 0 then 0 else max 1 m.enable.degree
    (enDeg, argDeg)
  retuneShape userMax ((1, recvArgDeg) :: sendDegs ++ memDegs) blowup extDeg

/-- Returns `true` when `lookup_groups::retune` (at standard `blowup = 4`,
`extDegree = 3` for MultiSTARK v6 `ExtVal3`) already selects quotient degree
`q ≥ 4` for `layout`. -/
def layoutUsesQuotientFour (layout : Layout F) (blowup : Nat := 4) (extDeg : Nat := 3) : Bool :=
  (layoutRetuneShape layout blowup extDeg).2 ≥ 4

/-- Build a candidate grouped layout with an explicit maximum constraint degree
budget `constraintCap` (normally `3` for `q = 2` groups or `5` for `q = 4` groups). -/
def candidateWithCap (name : String) (id : String → Except String Nat)
    (sources : List (Chip F)) (optimizeLookups : Bool := true)
    (compactRaw : Bool := true) (constraintCap : Nat := 3) : Except String (Layout F) := do
  unless sources.length ≥ 1 do throw "a function group needs at least one member"
  let singleton := sources.length == 1
  let selected ← sources.mapM fun origin => do
    let chip := Activation.compile origin
    let (provided, actRequired) ← messages id chip
    let args := if optimizeLookups && !singleton then provided ++ actRequired.flatMap (·.args) else []
    -- Keep `allowDeg2Enables := false`: the in-circuit recursive verifier
    -- (`StarkVerifier::circuit_row_weights`) does not implement conditional
    -- `assumed_one` booleanity analysis, so selector-gated degree-2 lookup
    -- enables (`s * e` on shared `e`) inflate row weights and can exceed the
    -- 16-lane vectorization cap.
    let privCols ← privateColumns chip origin.numVars args constraintCap false
    return (origin, chip, provided, actRequired, privCols)
  let shared := selected.foldl (fun n (origin, _, _, _, privateCols) =>
    max n (origin.numVars + 1 - privateCols.length)) 0
  let mut next := shared
  let mut membersRev : List (Member F) := []
  let mut receive : List (Polynomial F) := []
  let mut sends : List (Lookup F) := []
  for (origin, chip, provided, actRequired, privateCols) in selected do
    let selector := origin.numVars
    let privSet := Std.HashSet.ofList privateCols
    let mut privMap : Std.HashMap Nat Nat := {}
    let mut privIdx : Nat := 0
    for v in privateCols do
      privMap := privMap.insert v (next + privIdx)
      privIdx := privIdx + 1
    let mut sharedIdx : Nat := 0
    let mut colArr : Array Nat := Array.emptyWithCapacity chip.numVars
    for v in List.range chip.numVars do
      match privMap[v]? with
      | some c => colArr := colArr.push c
      | none =>
          colArr := colArr.push sharedIdx
          sharedIdx := sharedIdx + 1
    next := next + privateCols.length
    let columns := colArr
    let root := columns[selector]?.getD 0
    let ren := rename columns
    let (_, origRequired) ← messages id origin
    let mut writesRev : List (Nat × Polynomial F) := []
    let mut writesMap : Std.HashMap UInt64 (List (Nat × Polynomial F)) := {}
    let mut recvOutRev : List (Polynomial F) := []
    for p in provided do
      unless p.degree ≤ 2 do throw s!"lookup degree exceeds two in {chip.name}"
      let sel := if singleton then p.simplify
        else if optimizeLookups then selectArgumentSet selector privSet p
        else gateSet selector privSet p
      let value ← if sel.degree ≤ 2 then
        pure (ren sel).simplify
      else do
        let rp := ren p
        let rk := equationKey rp
        let bucket := writesMap.getD rk []
        if let some (column, _) := bucket.find? (fun (_, value) => value == rp) then
          pure (.var column)
        else
          let column := next
          next := next + 1
          writesRev := (column, rp) :: writesRev
          writesMap := writesMap.insert rk ((column, rp) :: bucket)
          pure (.var column)
      recvOutRev := value :: recvOutRev
    receive := plusArgs receive recvOutRev.reverse
    let origArr := origRequired.toArray
    let actArr := actRequired.toArray
    let emptyLk : Lookup F := ⟨.const 0, []⟩
    let numLookups := actArr.size
    let rawBuckets :=
      if compactRaw then
        buildCompactBuckets origin selector privSet origRequired actRequired optimizeLookups singleton
      else
        (List.range numLookups).map fun k => [k]
    let needCtx := rawBuckets.any fun B => B.length > 1
    let ctxOpt : Option (ExclCtx F) :=
      if needCtx then some (ExclCtx.ofConstraints origin.constraints) else none
    let mut builtBucketsRev : List (List Nat × Lookup F × BucketSortKey) := []
    for B in rawBuckets do
      match B with
      | [] => pure ()
      | [k] =>
          let origL := origArr[k]?.getD emptyLk
          let actL := actArr[k]?.getD emptyLk
          let mut outRev : List (Polynomial F) := []
          for p in actL.args do
            unless p.degree ≤ 2 do throw s!"lookup degree exceeds two in {chip.name}"
            let sel := if singleton then p.simplify
              else if optimizeLookups then selectArgumentSet selector privSet p
              else gateSet selector privSet p
            let value ← if sel.degree ≤ 2 then
              pure (ren sel).simplify
            else do
              let rp := ren p
              let rk := equationKey rp
              let bucket := writesMap.getD rk []
              if let some (column, _) := bucket.find? (fun (_, value) => value == rp) then
                pure (.var column)
              else
                let column := next
                next := next + 1
                writesRev := (column, rp) :: writesRev
                writesMap := writesMap.insert rk ((column, rp) :: bucket)
                pure (.var column)
            outRev := value :: outRev
          let out := outRev.reverse
          let enRaw :=
            if singleton || silentSet privSet actL.enable then actL.enable
            else selectArgumentSet selector privSet origL.enable
          let en := (ren enRaw).simplify
          let lk := Lookup.mk en out
          let (tag, chId) := lookupChannelKey id origin k
          let key : BucketSortKey := {
            maxArgDeg := out.foldl (fun acc p => max acc p.degree) 0
            enableDeg := en.degree
            width := out.length
            channelTag := tag
            channelId := chId
            origIdx := k }
          builtBucketsRev := ([k], lk, key) :: builtBucketsRev
      | _ =>
          let ctx := ctxOpt.getD (ExclCtx.ofConstraints origin.constraints)
          let maxW := B.foldl (fun acc k => max acc (actArr[k]?.getD emptyLk).args.length) 0
          let mut outRev : List (Polynomial F) := []
          for w in List.range maxW do
            let mut accWord : Polynomial F := .const 0
            for k in B do
              let origL := origArr[k]?.getD emptyLk
              let actL := actArr[k]?.getD emptyLk
              let p := word actL.args w
              let raw :=
                if ctx.isZeroWhenOff origL.enable p then p
                else Polynomial.simplify (.mul actL.enable p)
              let sel := if singleton then raw.simplify
                else if optimizeLookups then selectArgumentSet selector privSet raw
                else gateSet selector privSet raw
              let value ← if sel.degree ≤ 2 then
                pure (ren sel).simplify
              else do
                let rp := ren raw
                let rk := equationKey rp
                let bucket := writesMap.getD rk []
                if let some (column, _) := bucket.find? (fun (_, value) => value == rp) then
                  pure (.var column)
                else
                  let column := next
                  next := next + 1
                  writesRev := (column, rp) :: writesRev
                  writesMap := writesMap.insert rk ((column, rp) :: bucket)
                  pure (.var column)
              accWord := plus accWord value
            outRev := accWord :: outRev
          let out := outRev.reverse
          let en := sum (B.map fun k =>
            let origL := origArr[k]?.getD emptyLk
            let actL := actArr[k]?.getD emptyLk
            let enRaw :=
              if singleton || silentSet privSet actL.enable then actL.enable
              else selectArgumentSet selector privSet origL.enable
            (ren enRaw).simplify)
          let lk := Lookup.mk en out
          let (tag, chId) := minChannelKey id origin B
          let key : BucketSortKey := {
            maxArgDeg := out.foldl (fun acc p => max acc p.degree) 0
            enableDeg := en.degree
            width := out.length
            channelTag := tag
            channelId := chId
            origIdx := B.headD 0 }
          builtBucketsRev := (B, lk, key) :: builtBucketsRev
    let builtBuckets := builtBucketsRev.reverse
    -- `C7a`: Sort buckets by `(maxArgDeg desc, enableDeg desc, width desc, channel)`
    -- so degree-2 lookups align across members instead of smearing across degree-1 slots.
    let sortedBuckets :=
      if optimizeLookups then
        builtBuckets.mergeSort fun a b => bucketSortKeyLe a.2.2 b.2.2
      else
        builtBuckets
    let mut slotArr := Array.replicate numLookups 0
    for ((B, _, _), s) in sortedBuckets.zipIdx do
      for k in B do
        if k < slotArr.size then
          slotArr := slotArr.set! k s
    let isIdentity := (List.range numLookups).all fun k => slotArr[k]?.getD k == k
    let slotMap := if isIdentity then #[] else slotArr
    let memberLookups := sortedBuckets.map fun (_, lk, _) => lk
    let sendsArr := sends.toArray
    let memArr := memberLookups.toArray
    sends := (List.range (max sendsArr.size memArr.size)).map fun i =>
      let a := sendsArr[i]?.getD emptyLk
      let b := memArr[i]?.getD emptyLk
      ⟨plus a.enable b.enable, plusArgs a.args b.args⟩
    membersRev := ⟨chip.name, columns, root, writesRev.reverse, origin, privateCols, slotMap⟩ :: membersRev
  let layout := Layout.mk name next membersRev.reverse receive sends
  unless layout.constraints.all (fun p => p.degree ≤ constraintCap && p.inBounds next) do
    throw s!"group {name} exceeds degree or column budget"
  unless (receive ++ sends.flatMap (·.args)).all (fun p => p.degree ≤ 2 && p.inBounds next) &&
      sends.all (fun s => s.enable.degree ≤ 2 && s.enable.inBounds next) do
    throw s!"group {name} has invalid lookup expressions"
  return layout

/-- Members retain their call identities, even when several typed functions
already share one physical chip. Activate each source before choosing columns.
When `maxConstraintDegree` is `none`:
- If any source carries a constraint of degree `> 3` (for example under
  `DegreeBudget` with `maxDegree ≥ 5`) and `maxDegree ≥ 5`, compile directly at
  constraint cap `5` when every source constraint has degree `≤ 5`.
- Otherwise start at constraint cap `3`, and when `optimizeLookups` is enabled
  and `C7b` detects the group already runs at quotient degree `q = 4`, relax the
  constraint degree budget from `3` to `5` whenever that strictly reduces width.
All emitted layouts are certified downstream by `Grouping.certify`. -/
def candidate (name : String) (id : String → Except String Nat)
    (sources : List (Chip F)) (optimizeLookups : Bool := true)
    (compactRaw : Bool := true) (maxConstraintDegree : Option Nat := none)
    (maxDegree : Nat := 5) :
    Except String (Layout F) := do
  match maxConstraintDegree with
  | some cap =>
      candidateWithCap name id sources optimizeLookups compactRaw cap
  | none =>
      let maxRawDeg := sources.foldl (fun acc c =>
        c.constraints.foldl (fun d p =>
          if p.degree ≤ 3 then max d p.degree else max d (Polynomial.simplify p).degree) acc) 0
      if maxRawDeg > 3 then
        if maxRawDeg ≤ 5 && maxDegree ≥ 4 then
          candidateWithCap name id sources optimizeLookups compactRaw 5
        else
          throw s!"group {name} exceeds degree or column budget"
      else
        let base ← candidateWithCap name id sources optimizeLookups compactRaw 3
        if optimizeLookups && layoutUsesQuotientFour base then
          match candidateWithCap name id sources optimizeLookups compactRaw 5 with
          | .ok relaxed =>
              if relaxed.width < base.width then return relaxed else return base
          | .error _ => return base
        else
          return base

/-- The compiler returns a proof-bearing result; uncertified layouts cannot
reach the exporter. Column selection remains an untrusted heuristic. -/
def compile (name : String) (id : String → Except String Nat) (sources : List (Chip F))
    (optimizeLookups : Bool := true) (compactRaw : Bool := true)
    (maxConstraintDegree : Option Nat := none) (maxDegree : Nat := 5) :
    Except String (Checked sources id) := do
  certify sources id (← candidate name id sources optimizeLookups compactRaw maxConstraintDegree maxDegree)

end Aiur.Optimized.Grouping
