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
@[nospecialize] def selectArgument (selector : Nat) (privateCols : List Nat) (p : Polynomial F) : Polynomial F :=
  selectArgumentSet selector (Std.HashSet.ofList privateCols) p

/-- True when `p` is a non-negative unit-coefficient sum of proven-boolean
variables (`v`, `v1 + v2`, ...), unconditionally proven in `[0, k]` by
`StarkVerifier::build_bool_facts_lite` once every variable lies in `vbool`. -/
private def isPosBoolVarSum (boolVars : Std.HashSet Nat) : Polynomial F → Bool
  | .const c => c == 0
  | .var v => boolVars.contains v
  | .add a b => isPosBoolVarSum boolVars a && isPosBoolVarSum boolVars b
  | .mul (.const c) b | .mul b (.const c) => c == 0 || (c == 1 && isPosBoolVarSum boolVars b)
  | _ => false

/-- True when `p` is `1 - v` (in any simplified/linear-normalized form) for a
single proven-boolean variable `v`, unconditionally proven in `[0, 1]` by
`StarkVerifier::aff_nonneg_ub_core` Rule 1 once `v ∈ vbool`. -/
private def isOneMinusBoolVar (boolVars : Std.HashSet Nat) : Polynomial F → Bool
  | .sub (.const c) (.var v) => c == 1 && boolVars.contains v
  | .add (.const c) (.mul (.const k) (.var v))
  | .add (.mul (.const k) (.var v)) (.const c)
  | .add (.const c) (.mul (.var v) (.const k))
  | .add (.mul (.var v) (.const k)) (.const c) =>
      c == 1 && k == (-1 : F) && boolVars.contains v
  | .add (.const c) (.sub (.const z) (.var v))
  | .add (.sub (.const z) (.var v)) (.const c) =>
      c == 1 && z == 0 && boolVars.contains v
  | _ => false

/-- True when a member's original lookup enable `origEn` (before activation)
can safely use a degree-2 selector-gated product `s_m * origEn` with shared
boolean columns while staying unconditionally proven non-negative under
`StarkVerifier::build_bool_facts_lite` (`pulls = 0`, `weight = 1`). -/
def isStarkSafeSharedBoolEnable (boolVars : Std.HashSet Nat) (origEn : Polynomial F) : Bool :=
  let e := origEn.simplify
  e == .const 0 || e == .const 1 ||
    (e.degree == 1 && (isPosBoolVarSum boolVars e || isOneMinusBoolVar boolVars e))

/-- Extract the set of source variables `v < origin.numVars` directly constrained
boolean by a 2-factor quadratic `v * (v - 1) = 0` / `v * (1 - v) = 0` (in either
simplified or `normalizeLinear` form) in `origin.constraints`. Both
`ExclCtx.isBool` and `StarkVerifier::scan_vbool_lite` recognize every variable
in this set unconditionally. -/
def directBoolVarSetWith (ctx : ExclCtx F) (numVars : Nat) : Std.HashSet Nat := Id.run do
  let mut out : Std.HashSet Nat := {}
  for v in List.range numVars do
    let pv : Polynomial F := .var v
    if ctx.isZeroOf (.mul pv (.sub pv (.const 1))) ||
       ctx.isZeroOf (.mul (.sub pv (.const 1)) pv) ||
       ctx.isZeroOf (.mul pv (.add pv (.const (-1)))) ||
       ctx.isZeroOf (.mul (.add pv (.const (-1))) pv) ||
       ctx.isZeroOf (.mul pv (.sub (.const 1) pv)) ||
       ctx.isZeroOf (.mul (.sub (.const 1) pv) pv) then
      out := out.insert v
  return out

def directBoolVarSet (origin : Chip F) : Std.HashSet Nat :=
  directBoolVarSetWith (ExclCtx.ofConstraints origin.constraints) origin.numVars

/-- True when a member's original lookup enable `origEn` (before activation) is
a degree-≤`maxDeg` proven-boolean expression that can be kept out of member-private
columns: either directly via shared boolean source vars (`isStarkSafeSharedBoolEnable`,
including arbitrarily long positive sums `v₁ + … + vₖ` with no `ExclCtx` fuel cap)
or materialized into a shared boolean write column `c ∈ sharedBoolCols`
(`s_m * (c - ren origEn) = 0` of degree `≤ 1 + maxDeg`, enable `s_m * c`) when
`ctx.isBool origEn = true`. -/
def isExemptSharedBoolEnable (boolVars : Std.HashSet Nat) (ctx : ExclCtx F)
    (origEn : Polynomial F) (maxDeg : Nat := 2) : Bool :=
  isStarkSafeSharedBoolEnable boolVars origEn ||
    let e := origEn.simplify
    e.degree ≤ maxDeg && ctx.isBool e

private def balancedSumAux (ps : Array (Polynomial F)) (lo hi : Nat) : Polynomial F :=
  if hle : hi ≤ lo then .const 0
  else if h1 : hi = lo + 1 then ps[lo]?.getD (.const 0)
  else
    let mid := lo + (hi - lo) / 2
    plus (balancedSumAux ps lo mid) (balancedSumAux ps mid hi)
termination_by hi - lo
decreasing_by all_goals omega

/-- Balanced binary-tree sum of non-zero polynomials (`depth ≤ ⌈log₂ M⌉`),
keeping `StarkVerifier::node_nonneg_ub` (`fuel = 32`) well within budget even
for `≥ 64`-member groups with degree-2 shared-boolean lookup enables. -/
private def balancedSum (ps : List (Polynomial F)) : Polynomial F :=
  let nonZero := (ps.filter fun p => p != .const 0).toArray
  if nonZero.isEmpty then .const 0
  else balancedSumAux nonZero 0 nonZero.size

def privateColumns (source : Chip F) (selector : Nat)
    (lookupArgs : List (Polynomial F) := []) (maxConstraintDegree : Nat := 3)
    (allowDeg2Enables : Bool := false)
    (origEnables : Option (List (Polynomial F)) := none)
    (exemptCtx : Option (Std.HashSet Nat × ExclCtx F) := none) :
    Except String (List Nat) := do
  let quiet := source.sends.map (·.enable) ++ source.memory.map (·.enable)
  let quietReq :=
    if allowDeg2Enables then
      quiet.filter (·.degree ≥ 2)
    else
      match origEnables, exemptCtx with
      | some origEns, some (boolVars, ctx) =>
          let maxEnDeg := maxConstraintDegree - 1
          (quiet.zip origEns).filterMap fun (actEn, origEn) =>
            if isExemptSharedBoolEnable boolVars ctx origEn maxEnDeg then none else some actEn
      | _, _ => quiet
  let threshold := maxConstraintDegree - 1
  let required := source.constraints.filter (·.degree > threshold) ++ quietReq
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
    (singleton : Bool := false) (boolVars : Std.HashSet Nat := {})
    (preCtxOpt : Option (ExclCtx F) := none) :
    List (List Nat) := Id.run do
  let origArr := origRequired.toArray
  let actArr := actRequired.toArray
  let n := origArr.size
  if n < 2 then return (List.range n).map fun k => [k]
  let emptyLk : Lookup F := ⟨.const 0, []⟩
  let ctx := preCtxOpt.getD (ExclCtx.ofConstraints origin.constraints)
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
    let enSafe := singleton || silentSet privSet actL.enable ||
      isExemptSharedBoolEnable boolVars ctx origEn
    let chSafe := isAffinePoly origEn && (k < origin.sends.length || isPosVarSum origEn) && enSafe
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

/-- Compute `(privCols, boolVarSet, reqBoolVars, complexEnables)` for one member
`origin` (with activated chip `chip = Activation.compile origin`) in a
multi-member group at `constraintCap`, placing all degree-1 proven-boolean lookup
enables into the group's shared boolean column pool (direct source vars for
`v` / `1 - v` / positive sums, and deduplicated `sharedWrites` for general
complements such as `1 - v₁ - … - vₖ`) instead of member-private columns.
Accepts an optional precomputed `ExclCtx` so callers evaluating both `cap = 3`
and `cap = 5` compute `ExclCtx.ofConstraints` once per chip. -/
@[nospecialize] def groupMemberColumnSplit (origin chip : Chip F)
    (lookupArgs : List (Polynomial F)) (constraintCap : Nat := 3)
    (useSharedBoolPool : Bool := true)
    (ctxOpt : Option (ExclCtx F) := none) :
    Except String (List Nat × Std.HashSet Nat × List Nat × List (Polynomial F)) := do
  if !useSharedBoolPool then
    let privCols ← privateColumns chip origin.numVars lookupArgs constraintCap false
    return (privCols, {}, [], [])
  let ctx := ctxOpt.getD (ExclCtx.ofConstraints origin.constraints)
  let boolVars := directBoolVarSetWith ctx origin.numVars
  let origEns : List (Polynomial F) :=
    origin.sends.map (·.enable) ++ origin.memory.map (·.enable)
  -- When `useSharedBoolPool` is active (multi-member groups), lifted degree-2
  -- lookup arguments are stored in the shared `argWritePool` (`m.sharedWrites`
  -- + `s_m * c`) rather than member-private columns, so we pass `lookupArgs := []`
  -- to `privateColumns` instead of privatizing shared branch selectors to avoid
  -- private writes.
  let privCols ← privateColumns chip origin.numVars [] constraintCap false
    (some origEns) (some (boolVars, ctx))
  let privSet := Std.HashSet.ofList privCols
  let mut reqSet : Std.HashSet Nat := {}
  let mut reqRev : List Nat := []
  let mut complexMap : Std.HashMap UInt64 (List (Polynomial F)) := {}
  let mut complexRev : List (Polynomial F) := []
  for (actEn, origEn) in (chip.sends.map (·.enable) ++ chip.memory.map (·.enable)).zip origEns do
    if !silentSet privSet actEn then
      let oe := origEn.simplify
      if isStarkSafeSharedBoolEnable boolVars oe then
        for v in Polynomial.vars oe do
          if !privSet.contains v && boolVars.contains v && !reqSet.contains v then
            reqSet := reqSet.insert v
            reqRev := v :: reqRev
      else if isExemptSharedBoolEnable boolVars ctx oe (constraintCap - 1) then
        let k := equationKey oe
        let bkt := complexMap.getD k []
        if !bkt.contains oe then
          complexMap := complexMap.insert k (oe :: bkt)
          complexRev := oe :: complexRev
  return (privCols, boolVars, reqRev.reverse, complexRev.reverse)

private structure AlignBucket (F : Type) where
  indices : List Nat
  origWords : Array (Polynomial F)
  rawMaxArgDeg : Nat
  varWords : Nat
  enableDeg : Nat
  width : Nat
  channelTag : Nat
  channelId : Nat
  origIdx : Nat
  deriving Inhabited

private def alignBucketLe (deg2First : Bool) (a b : AlignBucket F) : Bool :=
  let da := a.rawMaxArgDeg > 1
  let db := b.rawMaxArgDeg > 1
  if da != db then (if deg2First then da else !da)
  else if !da && a.varWords != b.varWords then a.varWords < b.varWords
  else if !da && a.width != b.width then a.width < b.width
  else if a.enableDeg != b.enableDeg then a.enableDeg > b.enableDeg
  else if a.width != b.width then a.width > b.width
  else if a.channelTag != b.channelTag then a.channelTag < b.channelTag
  else if a.channelId != b.channelId then a.channelId < b.channelId
  else a.origIdx ≤ b.origIdx

private inductive AlignedWordPlan (F : Type) where
  | sameConst (c : F)
  | trivial
  | sharedCol (col : Nat)
  deriving Inhabited

private structure MemberAlignState (F : Type) where
  origin : Chip F
  chip : Chip F
  selector : Nat
  root : Nat
  privCols : List Nat
  privSet : Std.HashSet Nat
  boolVars : Std.HashSet Nat
  reqBoolVars : List Nat
  complexEnables : List (Polynomial F)
  ctxOpt : Option (ExclCtx F)
  origProvided : Array (Polynomial F)
  actProvided : List (Polynomial F)
  origArr : Array (Lookup F)
  actArr : Array (Lookup F)
  buckets : Array (AlignBucket F)
  colMap : Array (Option Nat)
  usedGen : Array Bool
  freeGenCount : Nat
  freeBoolCount : Nat
  unassignedNonPriv : Nat
  unassignedBoolNonPriv : Nat
  pendingWrites : List (Nat × Polynomial F)

private instance : Inhabited (MemberAlignState F) where
  default :=
    let emptyChip : Chip F := ⟨"", [], ⟨.field, []⟩, 0, [], [], []⟩
    { origin := emptyChip, chip := emptyChip, selector := 0, root := 0,
      privCols := [], privSet := {}, boolVars := {}, reqBoolVars := [],
      complexEnables := [], ctxOpt := none, origProvided := #[], actProvided := [],
      origArr := #[], actArr := #[], buckets := #[], colMap := #[], usedGen := #[],
      freeGenCount := 0, freeBoolCount := 0, unassignedNonPriv := 0,
      unassignedBoolNonPriv := 0, pendingWrites := [] }

private def canDirectPlaceGen (st : MemberAlignState F) (v j : Nat) : Bool :=
  if j < st.usedGen.size && !st.usedGen[j]! && st.freeGenCount > 0 && st.unassignedNonPriv > 0 then
    let isB := st.boolVars.contains v
    let u' := st.unassignedNonPriv - 1
    let ub' := if isB && st.unassignedBoolNonPriv > 0 then st.unassignedBoolNonPriv - 1 else st.unassignedBoolNonPriv
    let fg' := st.freeGenCount - 1
    u' ≤ fg' + min ub' st.freeBoolCount
  else false

private def canWriteGen (st : MemberAlignState F) (j : Nat) : Bool :=
  j < st.usedGen.size && !st.usedGen[j]! && st.freeGenCount > 0 &&
    st.unassignedNonPriv ≤ (st.freeGenCount - 1) + min st.unassignedBoolNonPriv st.freeBoolCount

/-- Try to align a single multi-member lookup (`receive` or send slot `s`) to
degree `≤ 1` using `[sharedBoolPoolSize .. shared)` first and optionally
on-demand extra shared columns `[argWriteBase .. argWriteBase + maxExtraCols)`.
Returns `(updatedStates, wordPlans, addedWrites, newExtraCols)` when every word
succeeds, or `none` (leaving states untouched). -/
private def tryAlignWordGroup (sharedBoolPoolSize genPoolSize argWriteBase : Nat)
    (states : Array (MemberAlignState F))
    (parts : List Nat)
    (getWord : MemberAlignState F → Nat → Polynomial F)
    (maxW : Nat)
    (maxAlignWrites : Nat)
    (curExtraCols : Nat)
    (maxExtraCols : Nat)
    (maxWordDeg : Nat := 1) :
    Option (Array (MemberAlignState F) × Array (AlignedWordPlan F) × Nat × Nat) := Id.run do
  let mut cur := states
  let mut plans : Array (AlignedWordPlan F) := Array.emptyWithCapacity maxW
  let mut addedWrites : Nat := 0
  let mut extraCols := curExtraCols
  let partsArr := parts.toArray
  for w in List.range maxW do
    -- Precompute and simplify raw expressions at word `w` ONCE per participating member.
    let mut words : Array (Polynomial F) := Array.emptyWithCapacity partsArr.size
    let mut allConst := true
    let mut firstConst : Option F := none
    let mut sameConst := true
    let mut allTrivial := true
    let mut allDegOk := true
    for mIdx in partsArr do
      let st := cur[mIdx]!
      let p := (getWord st w).simplify
      if p.degree > maxWordDeg then
        allDegOk := false
        break
      words := words.push p
      match p with
      | .const c =>
          match firstConst with
          | none => firstConst := some c
          | some c0 => if c != c0 then sameConst := false
      | _ =>
          allConst := false
          sameConst := false
          if !silentSet st.privSet p || p.degree > 1 then
            allTrivial := false
    if !allDegOk then return none
    if allConst && sameConst then
      plans := plans.push (.sameConst (firstConst.getD 0))
    else if allTrivial then
      plans := plans.push .trivial
    else
      -- Non-trivial word (degree ≤ 2) across `parts`: first check if every member
      -- already agrees on a single mapped column `c0` (either in shared pool or extra pool).
      let mut alreadyCol : Option Nat := none
      let mut sameMapped := true
      for pi in List.range partsArr.size do
        let st := cur[partsArr[pi]!]!
        match words[pi]?.getD (.const 0) with
        | .var v =>
            match st.colMap[v]?.join with
            | some c =>
                if c < sharedBoolPoolSize + genPoolSize || c ≥ argWriteBase then
                  match alreadyCol with
                  | none => alreadyCol := some c
                  | some c0 => if c != c0 then sameMapped := false
                else
                  sameMapped := false
            | none => sameMapped := false
        | _ => sameMapped := false
      if sameMapped then
        match alreadyCol with
        | some c0 =>
            plans := plans.push (.sharedCol c0)
            continue
        | none => pure ()
      -- Next try columns in `genPool` (`[sharedBoolPoolSize .. shared)`), preferring
      -- already-bound columns and minimizing new `sharedWrites` across `parts`.
      let mut candJs : List Nat := []
      let mut nonDirectWrites : Nat := 0
      for pi in List.range partsArr.size do
        let st := cur[partsArr[pi]!]!
        match words[pi]?.getD (.const 0) with
        | .var v =>
            if v < st.origin.numVars then
              match st.colMap[v]?.join with
              | some c =>
                  nonDirectWrites := nonDirectWrites + 1
                  if c ≥ sharedBoolPoolSize && c < sharedBoolPoolSize + genPoolSize then
                    let j := c - sharedBoolPoolSize
                    if !candJs.contains j then candJs := j :: candJs
              | none => pure ()
            else
              nonDirectWrites := nonDirectWrites + 1
        | _ =>
            nonDirectWrites := nonDirectWrites + 1
      let evalCand (j : Nat) : Option Nat := Id.run do
        let col := sharedBoolPoolSize + j
        let mut writesNeeded : Nat := 0
        for pi in List.range partsArr.size do
          let st := cur[partsArr[pi]!]!
          match words[pi]?.getD (.const 0) with
          | .var v =>
              if v < st.origin.numVars then
                match st.colMap[v]?.join with
                | some c =>
                    if c == col then pure ()
                    else if canWriteGen st j then writesNeeded := writesNeeded + 1
                    else return none
                | none =>
                    if canDirectPlaceGen st v j then pure ()
                    else return none
              else
                if canWriteGen st j then writesNeeded := writesNeeded + 1
                else return none
          | _ =>
              if canWriteGen st j then writesNeeded := writesNeeded + 1
              else return none
        return some writesNeeded
      let mut bestJ : Option Nat := none
      let mut bestWrites : Nat := 0
      for j in candJs do
        if let some wn := evalCand j then
          match bestJ with
          | none => bestJ := some j; bestWrites := wn
          | some _ => if wn < bestWrites then bestJ := some j; bestWrites := wn
          if bestWrites == 0 then break
      -- Every `j ∉ candJs` that succeeds has the exact same write count `nonDirectWrites`,
      -- so only search `j ∉ candJs` if it can improve on `bestJ`, and break on the first hit.
      if bestJ.isNone || bestWrites > nonDirectWrites then
        for j in List.range genPoolSize do
          if !candJs.contains j then
            if let some wn := evalCand j then
              bestJ := some j
              bestWrites := wn
              break
      match bestJ with
      | some j =>
          if addedWrites + bestWrites > maxAlignWrites then return none
          addedWrites := addedWrites + bestWrites
          let col := sharedBoolPoolSize + j
          for pi in List.range partsArr.size do
            let mIdx := partsArr[pi]!
            let st := cur[mIdx]!
            let p := words[pi]?.getD (.const 0)
            match p with
            | .var v =>
                if v < st.origin.numVars then
                  match st.colMap[v]?.join with
                  | some c =>
                      if c == col then pure ()
                      else
                        cur := cur.set! mIdx { st with
                          usedGen := st.usedGen.set! j true
                          freeGenCount := st.freeGenCount - 1
                          pendingWrites := (col, p) :: st.pendingWrites }
                  | none =>
                      let isB := st.boolVars.contains v
                      cur := cur.set! mIdx { st with
                        colMap := st.colMap.set! v (some col)
                        usedGen := st.usedGen.set! j true
                        freeGenCount := st.freeGenCount - 1
                        unassignedNonPriv := st.unassignedNonPriv - 1
                        unassignedBoolNonPriv :=
                          if isB && st.unassignedBoolNonPriv > 0 then st.unassignedBoolNonPriv - 1
                          else st.unassignedBoolNonPriv }
                else
                  cur := cur.set! mIdx { st with
                    usedGen := st.usedGen.set! j true
                    freeGenCount := st.freeGenCount - 1
                    pendingWrites := (col, p) :: st.pendingWrites }
            | _ =>
                cur := cur.set! mIdx { st with
                  usedGen := st.usedGen.set! j true
                  freeGenCount := st.freeGenCount - 1
                  pendingWrites := (col, p) :: st.pendingWrites }
          plans := plans.push (.sharedCol col)
      | none =>
          -- Spill to one fresh shared alignment column `argWriteBase + extraCols` if permitted.
          if extraCols ≥ maxExtraCols then return none
          let extraWrites := nonDirectWrites
          if addedWrites + extraWrites > maxAlignWrites then return none
          addedWrites := addedWrites + extraWrites
          let col := argWriteBase + extraCols
          extraCols := extraCols + 1
          for pi in List.range partsArr.size do
            let mIdx := partsArr[pi]!
            let st := cur[mIdx]!
            let p := words[pi]?.getD (.const 0)
            match p with
            | .var v =>
                if v < st.origin.numVars && (st.colMap[v]?.join).isNone then
                  let isB := st.boolVars.contains v
                  cur := cur.set! mIdx { st with
                    colMap := st.colMap.set! v (some col)
                    unassignedNonPriv := st.unassignedNonPriv - 1
                    unassignedBoolNonPriv :=
                      if isB && st.unassignedBoolNonPriv > 0 then st.unassignedBoolNonPriv - 1
                      else st.unassignedBoolNonPriv }
                else
                  cur := cur.set! mIdx { st with
                    pendingWrites := (col, p) :: st.pendingWrites }
            | _ =>
                cur := cur.set! mIdx { st with
                  pendingWrites := (col, p) :: st.pendingWrites }
          plans := plans.push (.sharedCol col)
  return some (cur, plans, addedWrites, extraCols)

/-- Hash-consing key for exact bottom-up `Polynomial` DAG interning (matches
`multi_stark::graph::Interner` without assuming `[Hashable F]`). -/
private inductive PolyDagKey where
  | zero
  | one
  | negOne
  | const (idx : Nat)
  | var (col : Nat)
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  deriving BEq, Hashable

private structure PolyDagState (F : Type) where
  consts : Array F := #[]
  intern : Std.HashMap PolyDagKey Nat := {}
  nextId : Nat := 0

private def internPolyDagKey (k : PolyDagKey) : StateM (PolyDagState F) Nat := do
  let st ← get
  match st.intern.get? k with
  | some id => pure id
  | none =>
      let id := st.nextId
      set { st with intern := st.intern.insert k id, nextId := id + 1 }
      pure id

private def internPolyDag : Polynomial F → StateM (PolyDagState F) Nat
  | .const c => do
      if c == 0 then internPolyDagKey .zero
      else if c == 1 then internPolyDagKey .one
      else if c == (-1 : F) then internPolyDagKey .negOne
      else
        let st ← get
        let cIdx ←
          match st.consts.findIdx? fun x => decide (x = c) with
          | some i => pure i
          | none =>
              let i := st.consts.size
              set { st with consts := st.consts.push c }
              pure i
        internPolyDagKey (.const cIdx)
  | .var i => internPolyDagKey (.var i)
  | .add a b => do
      let ia ← internPolyDag a
      let ib ← internPolyDag b
      internPolyDagKey (.add ia ib)
  | .sub a b => do
      let ia ← internPolyDag a
      let ib ← internPolyDag b
      internPolyDagKey (.sub ia ib)
  | .mul a b => do
      let ia ← internPolyDag a
      let ib ← internPolyDag b
      internPolyDagKey (.mul ia ib)

/-- Fast uninterned AST node-count upper bound (O(N), zero HashMap allocation). -/
private def polyNodesEst : Polynomial F → Nat
  | .const _ | .var _ => 1
  | .add a b | .sub a b | .mul a b => 1 + polyNodesEst a + polyNodesEst b

/-- Exact interned DAG node count of a grouped `Layout` with O(N) fast-path: if the
uninterned tree-size upper bound is already `≤ 52000`, skip HashMap interning completely;
otherwise run exact bottom-up DAG interning so large groups with shared subexpressions are
not falsely blocked from alignment while staying strictly below Protocol v6/v7's `u16` cap. -/
private def layoutNodesEst (layout : Layout F) : Nat :=
  let cNodes := layout.constraints.foldl (fun acc p => acc + polyNodesEst p) 0
  let rNodes := layout.receive.foldl (fun acc p => acc + polyNodesEst p) 0
  let sNodes := layout.sends.foldl (fun acc s =>
    acc + polyNodesEst s.enable + s.args.foldl (fun a p => a + polyNodesEst p) 0) 0
  let rawEst := cNodes + rNodes + sNodes
  if rawEst ≤ 52000 then
    rawEst
  else
    let go : StateM (PolyDagState F) Unit := do
      for p in layout.receive do
        let _ ← internPolyDag p
      for s in layout.sends do
        let _ ← internPolyDag s.enable
        for p in s.args do
          let _ ← internPolyDag p
      for p in layout.constraints do
        let _ ← internPolyDag p
    (go.run {}).2.nextId

/-- Build one multi-member candidate layout from prepared per-member states under
alignment mode `(doAlign, maxExtraCols, maxAlignedMultiSlots)`:
- `doAlign = false`: baseline unaligned multi-member layout (with unified shared-bool
  pool + `C2` compaction fix, plus free single-member degree-1 slots via `B=[]`).
- `doAlign = true`: greedily aligns multi-member degree-≤2 send slots (cheapest
  `parts * varWords` first, capped at `maxAlignedMultiSlots`) and `receive` (last,
  so inputs do not block sends), spilling to at most `maxExtraCols` shared alignment
  columns when `genPool` is tight. -/
private def buildMultiMemberLayout (name : String) (constraintCap : Nat) (optimizeLookups : Bool)
    (sharedBoolPoolSize genPoolSize argWriteBase : Nat) (sharedBoolCols : List Nat)
    (initStates : Array (MemberAlignState F))
    (doAlign : Bool) (maxExtraCols : Nat) (maxAlignedMultiSlots : Nat)
    (allowSingleDeg1 : Bool := true) :
    Except String (Layout F) := do
  let emptyLk : Lookup F := ⟨.const 0, []⟩
  let maxSlots := initStates.foldl (fun acc st => max acc st.buckets.size) 0
  let maxGroupAlignWrites : Nat := if constraintCap ≥ 5 then 12000 else 6000
  let maxAlignWordDeg : Nat := min 2 (constraintCap - 1)
  let mut prepStates := initStates
  let mut usedAlignWrites : Nat := 0
  let mut extraAlignCols : Nat := 0
  let mut alignedRecvPlan : Option (Array (AlignedWordPlan F)) := none
  let mut alignedSlotPlans : Array (Option (Array (AlignedWordPlan F))) := Array.replicate maxSlots none
  let mut singleAlignedSlots : Array Bool := Array.replicate maxSlots false
  let mut alignedMultiCount : Nat := 0
  if optimizeLookups then
    -- Pass 1: mark single-member slots (deg ≤ 2, materializing deg-2 words via `sharedWrites`)
    -- and collect multi-member slots sorted by alignment cost (`parts * maxVarWords`) ascending
    -- so narrow / few-member slots align first under `needForG3` and `maxExtraCols`.
    let mut multiCandsRev : List (Nat × List Nat × Nat) := []
    for s in List.range maxSlots do
      let mut partsRev : List Nat := []
      for mIdx in List.range prepStates.size do
        if s < prepStates[mIdx]!.buckets.size then
          partsRev := mIdx :: partsRev
      let parts := partsRev.reverse
      match parts with
      | [] => pure ()
      | [mIdx] =>
          if allowSingleDeg1 && prepStates[mIdx]!.buckets[s]!.rawMaxArgDeg ≤ 2 then
            singleAlignedSlots := singleAlignedSlots.set! s true
      | _ =>
          if doAlign then
            let maxVW := parts.foldl (fun acc mIdx => max acc prepStates[mIdx]!.buckets[s]!.varWords) 0
            multiCandsRev := (s, parts, parts.length * max 1 maxVW) :: multiCandsRev
    let multiCands := multiCandsRev.reverse.mergeSort fun a b =>
      if a.2.2 != b.2.2 then a.2.2 < b.2.2 else a.1 ≤ b.1
    for (s, parts, _) in multiCands do
      if doAlign && alignedMultiCount < maxAlignedMultiSlots &&
          usedAlignWrites < maxGroupAlignWrites then
        let slotMaxW := parts.foldl (fun acc mIdx => max acc prepStates[mIdx]!.buckets[s]!.origWords.size) 0
        if slotMaxW > 0 then
          if let some (nextSts, sPlans, nw, nextExtra) := tryAlignWordGroup
              sharedBoolPoolSize genPoolSize argWriteBase prepStates
              parts (fun st w => st.buckets[s]!.origWords[w]?.getD (.const 0)) slotMaxW
              (maxGroupAlignWrites - usedAlignWrites) extraAlignCols maxExtraCols maxAlignWordDeg then
            prepStates := nextSts
            alignedSlotPlans := alignedSlotPlans.set! s (some sPlans)
            usedAlignWrites := usedAlignWrites + nw
            extraAlignCols := nextExtra
            alignedMultiCount := alignedMultiCount + 1
    -- Pass 2: align `receive` LAST (only when `doAlign` is active, so it completes `g=4`/`g=2`
    -- without pinning input variables before send slots).
    if doAlign && usedAlignWrites < maxGroupAlignWrites then
      let allParts := List.range prepStates.size
      let recvMaxW := prepStates.foldl (fun acc st => max acc st.origProvided.size) 0
      if recvMaxW > 0 then
        if let some (nextSts, rPlans, nw, nextExtra) := tryAlignWordGroup
            sharedBoolPoolSize genPoolSize argWriteBase prepStates
            allParts (fun st w => st.origProvided[w]?.getD (.const 0)) recvMaxW
            (maxGroupAlignWrites - usedAlignWrites) extraAlignCols maxExtraCols maxAlignWordDeg then
          prepStates := nextSts
          alignedRecvPlan := some rPlans
          usedAlignWrites := usedAlignWrites + nw
          extraAlignCols := nextExtra
  -- Finalize per-member column maps, `sharedWrites`, `slotMap`, `receive`, and `sends`.
  let mut maxArgWrites : Nat := extraAlignCols
  let mut membersRev : List (Member F) := []
  let mut receive : List (Polynomial F) := []
  let mut slotEnablesRev : Array (List (Polynomial F)) := Array.replicate maxSlots []
  let mut slotArgs : Array (List (Polynomial F)) := Array.replicate maxSlots []
  let mut recvTrivialTerms : Array (List (Polynomial F)) :=
    match alignedRecvPlan with
    | some rp => Array.replicate rp.size []
    | none => #[]
  let mut slotTrivialTerms : Array (Array (List (Polynomial F))) :=
    (List.range maxSlots).toArray.map fun s =>
      match alignedSlotPlans[s]! with
      | some sp => Array.replicate sp.size []
      | none => #[]
  for mIdx in List.range prepStates.size do
    let st := prepStates[mIdx]!
    let origin := st.origin
    let chip := st.chip
    let selector := st.selector
    let privSet := st.privSet
    let boolVars := st.boolVars
    let mut colMap := st.colMap
    let mut usedGen := st.usedGen
    let mut reqPlaced : Nat := 0
    for v in st.reqBoolVars do
      if v < origin.numVars && !privSet.contains v then
        if let some c := colMap[v]?.join then
          if c < sharedBoolPoolSize then
            reqPlaced := max reqPlaced (c + 1)
    let complexBase := reqPlaced
    let mut boolSpillIdx := complexBase + st.complexEnables.length
    if boolSpillIdx < sharedBoolPoolSize then
      for v in List.range origin.numVars do
        if boolSpillIdx < sharedBoolPoolSize && (colMap[v]?.join).isNone && boolVars.contains v then
          colMap := colMap.set! v (some boolSpillIdx)
          boolSpillIdx := boolSpillIdx + 1
    let mut nextGenJ : Nat := 0
    for v in List.range origin.numVars do
      if (colMap[v]?.join).isNone then
        while nextGenJ < genPoolSize && usedGen[nextGenJ]! do
          nextGenJ := nextGenJ + 1
        if nextGenJ < genPoolSize then
          colMap := colMap.set! v (some (sharedBoolPoolSize + nextGenJ))
          usedGen := usedGen.set! nextGenJ true
          nextGenJ := nextGenJ + 1
        else
          throw s!"group {name}: exhausted shared pool for member {chip.name}"
    let columns : Array Nat := (List.range chip.numVars).toArray.map fun v => (colMap[v]?.join).getD 0
    let root := st.root
    let ren := rename columns
    let mut sharedWritesRev : List (Nat × Polynomial F) := []
    let mut complexColMap : Std.HashMap UInt64 (List (Polynomial F × Nat)) := {}
    let mut wIdx : Nat := 0
    for oe in st.complexEnables do
      let col := complexBase + wIdx
      wIdx := wIdx + 1
      sharedWritesRev := (col, (ren oe).simplify) :: sharedWritesRev
      let k := equationKey oe
      complexColMap := complexColMap.insert k ((oe, col) :: complexColMap.getD k [])
    for (col, origW) in st.pendingWrites.reverse do
      sharedWritesRev := (col, (ren origW).simplify) :: sharedWritesRev
    let lookupComplexCol (origEn : Polynomial F) : Option Nat :=
      let oe := origEn.simplify
      let k := equationKey oe
      (complexColMap.getD k []).findSome? fun (e, c) => if e == oe then some c else none
    let mut leftoverGenRev : List Nat := []
    for j in List.range genPoolSize do
      if !usedGen[j]! then
        leftoverGenRev := (sharedBoolPoolSize + j) :: leftoverGenRev
    let mut leftoverGen := leftoverGenRev.reverse
    let mut argWriteIdx : Nat := extraAlignCols
    let mut argWritesMap : Std.HashMap UInt64 (List (Nat × Polynomial F)) := {}
    let allocArgWriteCol (rp : Polynomial F) (sharedWritesRev : List (Nat × Polynomial F))
        (leftoverGen : List Nat) (argWriteIdx : Nat)
        (argWritesMap : Std.HashMap UInt64 (List (Nat × Polynomial F))) :
        Polynomial F × List (Nat × Polynomial F) × List Nat × Nat ×
          Std.HashMap UInt64 (List (Nat × Polynomial F)) :=
      let rk := equationKey rp
      let bucket := argWritesMap.getD rk []
      match bucket.find? (fun (_, value) => value == rp) with
      | some (column, _) =>
          (Polynomial.simplify (.mul (.var root) (.var column)),
            sharedWritesRev, leftoverGen, argWriteIdx, argWritesMap)
      | none =>
          match leftoverGen with
          | c :: rest =>
              (Polynomial.simplify (.mul (.var root) (.var c)),
                (c, rp) :: sharedWritesRev, rest, argWriteIdx,
                argWritesMap.insert rk ((c, rp) :: bucket))
          | [] =>
              let c := argWriteBase + argWriteIdx
              (Polynomial.simplify (.mul (.var root) (.var c)),
                (c, rp) :: sharedWritesRev, [], argWriteIdx + 1,
                argWritesMap.insert rk ((c, rp) :: bucket))
    let allocRawArgWriteCol (rp : Polynomial F) (sharedWritesRev : List (Nat × Polynomial F))
        (leftoverGen : List Nat) (argWriteIdx : Nat)
        (argWritesMap : Std.HashMap UInt64 (List (Nat × Polynomial F))) :
        Polynomial F × List (Nat × Polynomial F) × List Nat × Nat ×
          Std.HashMap UInt64 (List (Nat × Polynomial F)) :=
      let rk := equationKey rp
      let bucket := argWritesMap.getD rk []
      match bucket.find? (fun (_, value) => value == rp) with
      | some (column, _) =>
          (.var column, sharedWritesRev, leftoverGen, argWriteIdx, argWritesMap)
      | none =>
          match leftoverGen with
          | c :: rest =>
              (.var c, (c, rp) :: sharedWritesRev, rest, argWriteIdx,
                argWritesMap.insert rk ((c, rp) :: bucket))
          | [] =>
              let c := argWriteBase + argWriteIdx
              (.var c, (c, rp) :: sharedWritesRev, [], argWriteIdx + 1,
                argWritesMap.insert rk ((c, rp) :: bucket))
    match alignedRecvPlan with
    | some rPlans =>
        for w in List.range rPlans.size do
          match rPlans[w]! with
          | .trivial =>
              let p := st.origProvided[w]?.getD (.const 0)
              let term := (ren (selectArgumentSet selector privSet p)).simplify
              if term != .const 0 then
                recvTrivialTerms := recvTrivialTerms.modify w (term :: ·)
          | _ => pure ()
    | none =>
        let mut recvOutRev : List (Polynomial F) := []
        for p in st.actProvided do
          unless p.degree ≤ 2 do throw s!"lookup degree exceeds two in {chip.name}"
          let sel := if optimizeLookups then selectArgumentSet selector privSet p
            else gateSet selector privSet p
          let value ← if sel.degree ≤ 2 then
            pure (ren sel).simplify
          else
            let rp := (ren p).simplify
            let (v, sw', lg', wi', am') := allocArgWriteCol rp sharedWritesRev leftoverGen argWriteIdx argWritesMap
            sharedWritesRev := sw'; leftoverGen := lg'; argWriteIdx := wi'; argWritesMap := am'
            pure v
          recvOutRev := value :: recvOutRev
        receive := plusArgs receive recvOutRev.reverse
    let numLookups := st.actArr.size
    let mut slotArr := Array.replicate numLookups 0
    for s in List.range st.buckets.size do
      let bkt := st.buckets[s]!
      for k in bkt.indices do
        if k < slotArr.size then
          slotArr := slotArr.set! k s
      let en :=
        match bkt.indices with
        | [k] =>
            let origL := st.origArr[k]?.getD emptyLk
            let actL := st.actArr[k]?.getD emptyLk
            if silentSet privSet actL.enable then
              (ren actL.enable).simplify
            else
              match lookupComplexCol origL.enable with
              | some c => Polynomial.simplify (.mul (.var root) (.var c))
              | none => (ren (selectArgumentSet selector privSet origL.enable)).simplify
        | ks =>
            sum (ks.map fun k =>
              let origL := st.origArr[k]?.getD emptyLk
              let actL := st.actArr[k]?.getD emptyLk
              if silentSet privSet actL.enable then
                (ren actL.enable).simplify
              else
                match lookupComplexCol origL.enable with
                | some c => Polynomial.simplify (.mul (.var root) (.var c))
                | none => (ren (selectArgumentSet selector privSet origL.enable)).simplify)
      if en != .const 0 then
        slotEnablesRev := slotEnablesRev.modify s (en :: ·)
      if singleAlignedSlots[s]! then
        let mut outRev : List (Polynomial F) := []
        for p in bkt.origWords do
          let rp := (ren p).simplify
          if rp.degree ≤ 1 then
            outRev := rp :: outRev
          else
            let (v, sw', lg', wi', am') :=
              allocRawArgWriteCol rp sharedWritesRev leftoverGen argWriteIdx argWritesMap
            sharedWritesRev := sw'; leftoverGen := lg'; argWriteIdx := wi'; argWritesMap := am'
            outRev := v :: outRev
        slotArgs := slotArgs.set! s outRev.reverse
      else
        match alignedSlotPlans[s]! with
        | some sPlans =>
            for w in List.range sPlans.size do
              match sPlans[w]! with
              | .trivial =>
                  let p := bkt.origWords[w]?.getD (.const 0)
                  let term := (ren (selectArgumentSet selector privSet p)).simplify
                  if term != .const 0 then
                    slotTrivialTerms := slotTrivialTerms.modify s fun arr => arr.modify w (term :: ·)
              | _ => pure ()
        | none =>
            let out ←
              match bkt.indices with
              | [k] =>
                  let actL := st.actArr[k]?.getD emptyLk
                  let mut outRev : List (Polynomial F) := []
                  for p in actL.args do
                    unless p.degree ≤ 2 do throw s!"lookup degree exceeds two in {chip.name}"
                    let sel := if optimizeLookups then selectArgumentSet selector privSet p
                      else gateSet selector privSet p
                    let value ← if sel.degree ≤ 2 then
                      pure (ren sel).simplify
                    else
                      let rp := (ren p).simplify
                      let (v, sw', lg', wi', am') := allocArgWriteCol rp sharedWritesRev leftoverGen argWriteIdx argWritesMap
                      sharedWritesRev := sw'; leftoverGen := lg'; argWriteIdx := wi'; argWritesMap := am'
                      pure v
                    outRev := value :: outRev
                  pure outRev.reverse
              | ks =>
                  let ctx := st.ctxOpt.getD (ExclCtx.ofConstraints origin.constraints)
                  let maxW := ks.foldl (fun acc k => max acc (st.actArr[k]?.getD emptyLk).args.length) 0
                  let mut outRev : List (Polynomial F) := []
                  for w in List.range maxW do
                    let mut accWord : Polynomial F := .const 0
                    for k in ks do
                      let origL := st.origArr[k]?.getD emptyLk
                      let actL := st.actArr[k]?.getD emptyLk
                      let p := word actL.args w
                      let raw :=
                        if ctx.isZeroWhenOff origL.enable p then p
                        else Polynomial.simplify (.mul actL.enable p)
                      let sel := if optimizeLookups then selectArgumentSet selector privSet raw
                        else gateSet selector privSet raw
                      let value ← if sel.degree ≤ 2 then
                        pure (ren sel).simplify
                      else
                        let rp := (ren raw).simplify
                        let (v, sw', lg', wi', am') := allocArgWriteCol rp sharedWritesRev leftoverGen argWriteIdx argWritesMap
                        sharedWritesRev := sw'; leftoverGen := lg'; argWriteIdx := wi'; argWritesMap := am'
                        pure v
                      accWord := plus accWord value
                    outRev := accWord :: outRev
                  pure outRev.reverse
            slotArgs := slotArgs.modify s fun as => plusArgs as out
    maxArgWrites := max maxArgWrites argWriteIdx
    let isIdentity := (List.range numLookups).all fun k => slotArr[k]?.getD k == k
    let slotMap := if isIdentity then #[] else slotArr
    membersRev := ⟨chip.name, columns, root, [], sharedWritesRev.reverse, origin, st.privCols, slotMap⟩ :: membersRev
  if let some rPlans := alignedRecvPlan then
    receive := (List.range rPlans.size).map fun w =>
      match rPlans[w]! with
      | .sameConst c => .const c
      | .sharedCol col => .var col
      | .trivial => balancedSum (recvTrivialTerms[w]!.reverse)
  for s in List.range maxSlots do
    if let some sPlans := alignedSlotPlans[s]! then
      let args := (List.range sPlans.size).map fun w =>
        match sPlans[w]! with
        | .sameConst c => .const c
        | .sharedCol col => .var col
        | .trivial => balancedSum (slotTrivialTerms[s]![w]!.reverse)
      slotArgs := slotArgs.set! s args
  let finalWidth := argWriteBase + maxArgWrites
  let sends : List (Lookup F) := (List.range slotEnablesRev.size).map fun i =>
    let ens := (slotEnablesRev[i]?.getD []).reverse
    let args := slotArgs[i]?.getD []
    ⟨balancedSum ens, args⟩
  let layout := Layout.mk name finalWidth membersRev.reverse receive sends sharedBoolCols
  unless layout.constraints.all (fun p => p.degree ≤ constraintCap && p.inBounds finalWidth) do
    throw s!"group {name} exceeds degree or column budget"
  unless (receive ++ sends.flatMap (·.args)).all (fun p => p.degree ≤ 2 && p.inBounds finalWidth) &&
      sends.all (fun s => s.enable.degree ≤ 2 && s.enable.inBounds finalWidth) do
    throw s!"group {name} has invalid lookup expressions"
  return layout

private def layoutV7CostKey (layout : Layout F) : Nat × Nat × Nat × Nat :=
  let (s2, q) := layoutRetuneShape layout 4 5
  (layout.width + s2 + 5 * q, q, s2, layout.width)

private def layoutKeyLt (a b : Nat × Nat × Nat × Nat) : Bool :=
  a.1 < b.1 ||
    (a.1 == b.1 &&
      (a.2.1 < b.2.1 ||
        (a.2.1 == b.2.1 &&
          (a.2.2.1 < b.2.2.1 || (a.2.2.1 == b.2.2.1 && a.2.2.2 < b.2.2.2)))))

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
    let ctxOpt : Option (ExclCtx F) :=
      if singleton then none else some (ExclCtx.ofConstraints origin.constraints)
    let (privCols, boolVars, reqBoolVars, complexEnables) ←
      groupMemberColumnSplit origin chip args constraintCap (useSharedBoolPool := !singleton) ctxOpt
    return (origin, chip, provided, actRequired, privCols, boolVars, reqBoolVars, complexEnables, ctxOpt)
  let sharedBoolPoolSize := selected.foldl (fun n (_, _, _, _, _, _, reqBoolVars, complexEnables, _) =>
    max n (reqBoolVars.length + complexEnables.length)) 0
  let genPoolSize := selected.foldl (fun n (origin, _, _, _, privateCols, boolVars, _, complexEnables, _) =>
    let privSet := Std.HashSet.ofList privateCols
    let nonPriv := origin.numVars + 1 - privateCols.length
    let availBools := (List.range origin.numVars).foldl (fun acc v =>
      if !privSet.contains v && boolVars.contains v then acc + 1 else acc) 0
    let boolCap := sharedBoolPoolSize - complexEnables.length
    let genUsed := nonPriv - min availBools boolCap
    max n genUsed) 0
  let shared := sharedBoolPoolSize + genPoolSize
  let sharedBoolCols : List Nat := List.range sharedBoolPoolSize
  let totalPriv := selected.foldl (fun acc (_, _, _, _, privateCols, _, _, _, _) =>
    acc + privateCols.length) 0
  let argWriteBase := shared + totalPriv
  let emptyLk : Lookup F := ⟨.const 0, []⟩
  if singleton then
    let mut maxArgWrites : Nat := 0
    let mut next := shared
    let mut membersRev : List (Member F) := []
    let mut receive : List (Polynomial F) := []
    let mut slotEnablesRev : Array (List (Polynomial F)) := #[]
    let mut slotArgs : Array (List (Polynomial F)) := #[]
    for (origin, chip, provided, actRequired, privateCols, boolVars, reqBoolVars, complexEnables, preCtxOpt) in selected do
      let selector := origin.numVars
      let privSet := Std.HashSet.ofList privateCols
      let mut privMap : Std.HashMap Nat Nat := {}
      let mut privIdx : Nat := 0
      for v in privateCols do
        privMap := privMap.insert v (next + privIdx)
        privIdx := privIdx + 1
      let mut boolColMap : Std.HashMap Nat Nat := {}
      let mut boolIdx : Nat := 0
      for v in reqBoolVars do
        if !privSet.contains v && !boolColMap.contains v && boolIdx < sharedBoolPoolSize then
          boolColMap := boolColMap.insert v boolIdx
          boolIdx := boolIdx + 1
      let complexBase := boolIdx
      boolIdx := boolIdx + complexEnables.length
      if boolIdx < sharedBoolPoolSize then
        for v in List.range origin.numVars do
          if boolIdx < sharedBoolPoolSize && !privSet.contains v && boolVars.contains v &&
              !boolColMap.contains v then
            boolColMap := boolColMap.insert v boolIdx
            boolIdx := boolIdx + 1
      let mut genIdx : Nat := sharedBoolPoolSize
      let mut colArr : Array Nat := Array.emptyWithCapacity chip.numVars
      for v in List.range chip.numVars do
        match privMap[v]? with
        | some c => colArr := colArr.push c
        | none =>
            match boolColMap[v]? with
            | some c => colArr := colArr.push c
            | none =>
                colArr := colArr.push genIdx
                genIdx := genIdx + 1
      next := next + privateCols.length
      let columns := colArr
      let root := columns[selector]?.getD 0
      let ren := rename columns
      let mut sharedWritesRev : List (Nat × Polynomial F) := []
      let mut complexColMap : Std.HashMap UInt64 (List (Polynomial F × Nat)) := {}
      let mut wIdx : Nat := 0
      for oe in complexEnables do
        let col := complexBase + wIdx
        wIdx := wIdx + 1
        sharedWritesRev := (col, (ren oe).simplify) :: sharedWritesRev
        let k := equationKey oe
        complexColMap := complexColMap.insert k ((oe, col) :: complexColMap.getD k [])
      let (_, origRequired) ← messages id origin
      let mut argWriteIdx : Nat := 0
      let mut argWritesMap : Std.HashMap UInt64 (List (Nat × Polynomial F)) := {}
      let mut recvOutRev : List (Polynomial F) := []
      for p in provided do
        unless p.degree ≤ 2 do throw s!"lookup degree exceeds two in {chip.name}"
        let sel := p.simplify
        let value ← if sel.degree ≤ 2 then
          pure (ren sel).simplify
        else do
          let rp := (ren p).simplify
          let rk := equationKey rp
          let bucket := argWritesMap.getD rk []
          if let some (column, _) := bucket.find? (fun (_, value) => value == rp) then
            pure (Polynomial.simplify (.mul (.var root) (.var column)))
          else
            let column ←
              if genIdx < shared then
                let c := genIdx
                genIdx := genIdx + 1
                pure c
              else
                let c := argWriteBase + argWriteIdx
                argWriteIdx := argWriteIdx + 1
                pure c
            sharedWritesRev := (column, rp) :: sharedWritesRev
            argWritesMap := argWritesMap.insert rk ((column, rp) :: bucket)
            pure (Polynomial.simplify (.mul (.var root) (.var column)))
        recvOutRev := value :: recvOutRev
      receive := plusArgs receive recvOutRev.reverse
      let origArr := origRequired.toArray
      let actArr := actRequired.toArray
      let numLookups := actArr.size
      let rawBuckets :=
        if compactRaw then
          buildCompactBuckets origin selector privSet origRequired actRequired optimizeLookups true boolVars preCtxOpt
        else
          (List.range numLookups).map fun k => [k]
      let needCtx := rawBuckets.any fun B => B.length > 1
      let ctxOpt : Option (ExclCtx F) :=
        if needCtx then
          match preCtxOpt with
          | some c => some c
          | none => some (ExclCtx.ofConstraints origin.constraints)
        else preCtxOpt
      let mut builtBucketsRev : List (List Nat × Lookup F × BucketSortKey) := []
      for B in rawBuckets do
        match B with
        | [] => pure ()
        | [k] =>
            let actL := actArr[k]?.getD emptyLk
            let mut outRev : List (Polynomial F) := []
            for p in actL.args do
              unless p.degree ≤ 2 do throw s!"lookup degree exceeds two in {chip.name}"
              outRev := (ren p.simplify).simplify :: outRev
            let out := outRev.reverse
            let en := (ren actL.enable).simplify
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
                let sel := raw.simplify
                let value ← if sel.degree ≤ 2 then
                  pure (ren sel).simplify
                else do
                  let rp := (ren raw).simplify
                  let rk := equationKey rp
                  let bucket := argWritesMap.getD rk []
                  if let some (column, _) := bucket.find? (fun (_, value) => value == rp) then
                    pure (Polynomial.simplify (.mul (.var root) (.var column)))
                  else
                    let column ←
                      if genIdx < shared then
                        let c := genIdx
                        genIdx := genIdx + 1
                        pure c
                      else
                        let c := argWriteBase + argWriteIdx
                        argWriteIdx := argWriteIdx + 1
                        pure c
                    sharedWritesRev := (column, rp) :: sharedWritesRev
                    argWritesMap := argWritesMap.insert rk ((column, rp) :: bucket)
                    pure (Polynomial.simplify (.mul (.var root) (.var column)))
                accWord := plus accWord value
              outRev := accWord :: outRev
            let out := outRev.reverse
            let en := sum (B.map fun k => (ren (actArr[k]?.getD emptyLk).enable).simplify)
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
      maxArgWrites := max maxArgWrites argWriteIdx
      let sharedWrites := sharedWritesRev.reverse
      let builtBuckets := builtBucketsRev.reverse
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
      let memArr := memberLookups.toArray
      let newLen := max slotEnablesRev.size memArr.size
      if slotEnablesRev.size < newLen then
        let pad := newLen - slotEnablesRev.size
        slotEnablesRev := slotEnablesRev ++ Array.replicate pad []
        slotArgs := slotArgs ++ Array.replicate pad []
      for i in List.range memArr.size do
        let b := memArr[i]?.getD emptyLk
        if b.enable != .const 0 then
          slotEnablesRev := slotEnablesRev.modify i fun es => b.enable :: es
        slotArgs := slotArgs.modify i fun as => plusArgs as b.args
      membersRev := ⟨chip.name, columns, root, [], sharedWrites, origin, privateCols, slotMap⟩ :: membersRev
    let finalWidth := argWriteBase + maxArgWrites
    let sends : List (Lookup F) := (List.range slotEnablesRev.size).map fun i =>
      let ens := (slotEnablesRev[i]?.getD []).reverse
      let args := slotArgs[i]?.getD []
      ⟨balancedSum ens, args⟩
    let layout := Layout.mk name finalWidth membersRev.reverse receive sends sharedBoolCols
    unless layout.constraints.all (fun p => p.degree ≤ constraintCap && p.inBounds finalWidth) do
      throw s!"group {name} exceeds degree or column budget"
    unless (receive ++ sends.flatMap (·.args)).all (fun p => p.degree ≤ 2 && p.inBounds finalWidth) &&
        sends.all (fun s => s.enable.degree ≤ 2 && s.enable.inBounds finalWidth) do
      throw s!"group {name} has invalid lookup expressions"
    return layout
  -- Multi-member group path: prepare member buckets once, then self-gate across
  -- `{baseline, zero-extra, target-g3, full-g4}` using exact v7 `(W1 + S2 + 5*Q)`.
  let mut next := shared
  let mut prepStates : Array (MemberAlignState F) := Array.emptyWithCapacity selected.length
  let mut deg2Members : Nat := 0
  for (origin, chip, provided, actRequired, privateCols, boolVars, reqBoolVars, complexEnables, preCtxOpt) in selected do
    let selector := origin.numVars
    let privSet := Std.HashSet.ofList privateCols
    let (origProvided, origRequired) ← messages id origin
    let origArr := origRequired.toArray
    let actArr := actRequired.toArray
    let numLookups := actArr.size
    let rawBuckets :=
      if compactRaw then
        buildCompactBuckets origin selector privSet origRequired actRequired optimizeLookups false boolVars preCtxOpt
      else
        (List.range numLookups).map fun k => [k]
    let needCtx := rawBuckets.any fun B => B.length > 1
    let ctxOpt : Option (ExclCtx F) :=
      if needCtx then
        match preCtxOpt with
        | some c => some c
        | none => some (ExclCtx.ofConstraints origin.constraints)
      else preCtxOpt
    let mut bkts : Array (AlignBucket F) := Array.emptyWithCapacity rawBuckets.length
    let mut hasRawDeg2 := false
    for B in rawBuckets do
      match B with
      | [] => pure ()
      | [k] =>
          let origL := origArr[k]?.getD emptyLk
          let actL := actArr[k]?.getD emptyLk
          let origWords := origL.args.toArray
          let rawMaxArgDeg := origWords.foldl (fun acc p => max acc p.degree) 0
          if rawMaxArgDeg > 1 then hasRawDeg2 := true
          let varWords := origWords.foldl (fun acc p =>
            if p.degree == 0 || silentSet privSet p then acc else acc + 1) 0
          let enDeg :=
            if silentSet privSet actL.enable || origL.enable.simplify == .const 0 ||
                origL.enable.simplify == .const 1 then 1 else 2
          let (tag, chId) := lookupChannelKey id origin k
          bkts := bkts.push {
            indices := [k], origWords, rawMaxArgDeg, varWords, enableDeg := enDeg,
            width := origWords.size, channelTag := tag, channelId := chId, origIdx := k }
      | _ =>
          let ctx := ctxOpt.getD (ExclCtx.ofConstraints origin.constraints)
          let maxW := B.foldl (fun acc k => max acc (origArr[k]?.getD emptyLk).args.length) 0
          let origWords : Array (Polynomial F) := (List.range maxW).toArray.map fun w =>
            sum (B.map fun k =>
              let origL := origArr[k]?.getD emptyLk
              ctx.gatedWord origL.enable (word origL.args w))
          let rawMaxArgDeg := origWords.foldl (fun acc p => max acc p.degree) 0
          if rawMaxArgDeg > 1 then hasRawDeg2 := true
          let varWords := origWords.foldl (fun acc p =>
            if p.degree == 0 || silentSet privSet p then acc else acc + 1) 0
          let enDeg :=
            if B.all fun k =>
                let oL := origArr[k]?.getD emptyLk
                let aL := actArr[k]?.getD emptyLk
                silentSet privSet aL.enable || oL.enable.simplify == .const 0 ||
                  oL.enable.simplify == .const 1 then 1 else 2
          let (tag, chId) := minChannelKey id origin B
          bkts := bkts.push {
            indices := B, origWords, rawMaxArgDeg, varWords, enableDeg := enDeg,
            width := origWords.size, channelTag := tag, channelId := chId, origIdx := B.headD 0 }
    if hasRawDeg2 then deg2Members := deg2Members + 1
    let mut colMap : Array (Option Nat) := Array.replicate chip.numVars none
    let mut privIdx : Nat := 0
    for v in privateCols do
      if v < colMap.size then
        colMap := colMap.set! v (some (next + privIdx))
      privIdx := privIdx + 1
    let root := (colMap[selector]?.join).getD 0
    next := next + privateCols.length
    let mut boolIdx : Nat := 0
    for v in reqBoolVars do
      if v < origin.numVars && !privSet.contains v && (colMap[v]?.join).isNone &&
          boolIdx < sharedBoolPoolSize then
        colMap := colMap.set! v (some boolIdx)
        boolIdx := boolIdx + 1
    let freeBoolCount := sharedBoolPoolSize - (boolIdx + complexEnables.length)
    let mut unassignedNonPriv : Nat := 0
    let mut unassignedBoolNonPriv : Nat := 0
    for v in List.range origin.numVars do
      if (colMap[v]?.join).isNone then
        unassignedNonPriv := unassignedNonPriv + 1
        if boolVars.contains v then
          unassignedBoolNonPriv := unassignedBoolNonPriv + 1
    prepStates := prepStates.push {
      origin, chip, selector, root, privCols := privateCols, privSet, boolVars,
      reqBoolVars, complexEnables, ctxOpt,
      origProvided := origProvided.toArray, actProvided := provided,
      origArr, actArr, buckets := bkts, colMap,
      usedGen := Array.replicate genPoolSize false,
      freeGenCount := genPoolSize, freeBoolCount,
      unassignedNonPriv, unassignedBoolNonPriv, pendingWrites := [] }
  let deg2First := deg2Members ≥ 2
  if optimizeLookups then
    for mIdx in List.range prepStates.size do
      let st := prepStates[mIdx]!
      let sorted := (st.buckets.toList.mergeSort (alignBucketLe deg2First)).toArray
      prepStates := prepStates.set! mIdx { st with buckets := sorted }
  let maxSlots := prepStates.foldl (fun acc st => max acc st.buckets.size) 0
  -- Always build the clean baseline (unified shared-bool pool + single-member deg-1 slots,
  -- 0 multi-member alignment writes).
  let baseLayout ← buildMultiMemberLayout name constraintCap optimizeLookups
    sharedBoolPoolSize genPoolSize argWriteBase sharedBoolCols prepStates false 0 0 true
  if !optimizeLookups || maxSlots == 0 then
    return baseLayout
  let baseNodes := layoutNodesEst baseLayout
  -- Guard VK `u16` (`65535`) interned DAG node ceiling with generous headroom.
  let nodeCap := max baseNodes 58000
  let bestLayout := baseLayout
  let bestKey := layoutV7CostKey baseLayout
  -- Count multi-member slots to target both `g = 3` (`~2/3` aligned) and `g = 4` / `g = 2` (`100%` aligned).
  let mut multiSlots : Nat := 0
  let mut singleSlots : Nat := 0
  for s in List.range maxSlots do
    let mut cnt : Nat := 0
    for mIdx in List.range prepStates.size do
      if s < prepStates[mIdx]!.buckets.size then cnt := cnt + 1
    if cnt ≥ 2 then multiSlots := multiSlots + 1
    else if cnt == 1 then singleSlots := singleSlots + 1
  if multiSlots == 0 then
    return baseLayout
  let totalLk := maxSlots + 1
  let needForG3 :=
    let targetDeg1 := (totalLk * 2 + 2) / 3
    if targetDeg1 > singleSlots then targetDeg1 - singleSlots else 0
  let fullExtraCap := min (maxSlots * 3) 240
  let g3ExtraCap := min (needForG3 * 2 + 8) 120
  let tryCand (maxExtra maxMulti : Nat) (bestL : Layout F) (bestK : Nat × Nat × Nat × Nat) :
      Layout F × (Nat × Nat × Nat × Nat) :=
    match buildMultiMemberLayout name constraintCap optimizeLookups
        sharedBoolPoolSize genPoolSize argWriteBase sharedBoolCols prepStates true maxExtra maxMulti true with
    | .ok cand =>
        let k := layoutV7CostKey cand
        if layoutKeyLt k bestK && layoutNodesEst cand ≤ nodeCap then
          (cand, k)
        else
          (bestL, bestK)
    | .error _ => (bestL, bestK)
  -- Candidate 1: zero extra W1 cols (all multi slots).
  let (bestLayout, bestKey) := tryCand 0 multiSlots bestLayout bestKey
  -- Candidate 2: target `g = 3 @ Q = 4` (align narrowest ~2/3 of lookups with bounded extra W1 cols).
  let (bestLayout, bestKey) :=
    if needForG3 > 0 && needForG3 < multiSlots then
      tryCand g3ExtraCap needForG3 bestLayout bestKey
    else (bestLayout, bestKey)
  -- Candidate 3: full `g = 4 @ Q = 4` / `g = 2 @ Q = 2` (align all multi slots + `receive`).
  let (bestLayout, _) := tryCand fullExtraCap multiSlots bestLayout bestKey
  return bestLayout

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
@[nospecialize] def candidate (name : String) (id : String → Except String Nat)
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
        if optimizeLookups && layoutUsesQuotientFour base 4 5 then
          match candidateWithCap name id sources optimizeLookups compactRaw 5 with
          | .ok relaxed =>
              if layoutKeyLt (layoutV7CostKey relaxed) (layoutV7CostKey base) &&
                  layoutNodesEst relaxed ≤ max (layoutNodesEst base) 58000 then
                return relaxed
              else
                return base
          | .error _ => return base
        else
          return base

/-- The compiler returns a proof-bearing result; uncertified layouts cannot
reach the exporter. Column selection remains an untrusted heuristic. -/
@[nospecialize] def compile (name : String) (id : String → Except String Nat) (sources : List (Chip F))
    (optimizeLookups : Bool := true) (compactRaw : Bool := true)
    (maxConstraintDegree : Option Nat := none) (maxDegree : Nat := 5) :
    Except String (Checked sources id) := do
  certify sources id (← candidate name id sources optimizeLookups compactRaw maxConstraintDegree maxDegree)

end Aiur.Optimized.Grouping
