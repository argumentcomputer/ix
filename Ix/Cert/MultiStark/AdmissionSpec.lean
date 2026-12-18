module

public import Ix.Aiur.Parameters
public import Std.Data.HashMap
public import Std.Data.HashSet

@[expose] public section

/-! # Single-Source Move 2 Multi-STARK Circuit & Preamble Admission Specification

Canonical, executable, zero-FFI, Mathlib-free admission specification shared by every Lean host
verifier (`StarkKey`, `Preamble`, `PinnedVerifier`, `PinnedProductionVerifier`, and Stage 2's
`FormalAiur`) and mirrored 1-for-1 in Rust (`crates/aiur/src/trace/stark/batch.rs`).

Closes Findings 31, 34, 40, and `#437`:
1. **Canonical segmented `<ROM:w>` verification (`circuitMemsegWidth?`)**: checks exact `rom.rs`
   layout (`preprocessedHeight == 0`, `mainWidth == 1 + lanes * (w + 2)`, `lookups.size == lanes + 2`),
   exact `ROM = 2` receive pulls, exact paired `MEMSEG = 16` push/pull ASTs (`addr` vs `addr + 1`
   or `base_addr` vs `base_addr + Σ active_l`, blocking self-cancelling `addr` vs `addr`), AND
   exact AIR `zeros` (`active*(active-1)`, `count*(1-active)`, prefix contiguity, and
   `IsTransition * next(active)` continuity/stride equations).
2. **Fail-closed non-constant channel tags & bounded non-negative multiplicity analyser
   (`BoolAnalysis`, `circuitHasUnsegmentedRomPull`, `circuitRowWeight`)**:
   - Rejects unconstrained positive-syntax `Var(Main, _)` multiplicities on `ROM = 2` (F34 Vector 3b),
     algebraic negations (`Sub(z, count)`, `Mul(p-1, count)`, `1 - (1 + count)`), and dynamic
     channel tags not statically proven `∈ {0, 1}` (F34 Vector 2).
   - Tracks an explicit integer upper bound `M ≤ MAX_NONNEG_SEND_BOUND = 2^24 << p` through
     `Add`/`Mul` DAG traversal, matching `MAX_ROW_SEND_SUM = 2^24` so
     `MAX_BATCH_ROWS * MAX_ROW_SEND_SUM = 2^63 < p` (`#437`, Beta-31 Vector 2).
   - Preserves zero false positives on honest Aiur function groups (dynamic `args[0] = Σ sel_i ∈ {0, 1}`),
     scalar/vectorized segmented `<ROM:w>`, and read-only fixed tables while counting `K`-lane
     witness-valued preprocessed circuits (`VectorRom`/`WideStage`) at weight `K` (F40 Part C).
   - **Soundness scope:** Neither `BoolAnalysis` nor its Rust mirror
     (`crates/aiur/src/trace/stark/batch.rs`) has a proved semantic soundness theorem showing that
     accepted expressions lie in `{0, 1}` or `[0, M]` on every row satisfying `zeros`. The proved
     lemmas in this file establish arithmetic and specification facts (such as
     `one_le_circuitRowWeight` and `batch_send_sum_no_wrap`); the proved default verification chain
     derives integer LogUp soundness independently from `checkChipEnables` and CertiFRI's executed
     lookup-row budget (`lookupRowsBudget_lt`), using row weights only for `≥ 1` and
     keygen-checked ROM lane bounds (`ProgramLink.romLanes`).
3. **Canonical `KeyAdmitted` & `PreambleAdmitted` predicates** with zero-`sorry`, standard-axioms
   arithmetic and specification lemmas (not semantic soundness of `BoolAnalysis`). -/

namespace Ix.Cert.MultiStark.AdmissionSpec

/-! ## 1. Constants & Lightweight AST View -/

/-- Goldilocks prime `p = 2^64 - 2^32 + 1`. -/
def GOLDILOCKS_P_NAT : Nat := 18446744069414584321

/-- Goldilocks `p - 1 = -1 (mod p)`. -/
def GOLDILOCKS_P_MINUS_1 : Nat := 18446744069414584320

/-- Aiur LogUp `CALL` channel tag (`crates/aiur/src/trace/stark.rs`). -/
def CALL_CHANNEL : Nat := 1

/-- Aiur LogUp `ROM` channel tag (`crates/aiur/src/trace/stark.rs`). -/
def ROM_CHANNEL : Nat := 2

/-- Aiur LogUp `MEMSEG` channel tag (`crates/aiur/src/trace/stark.rs`). -/
def MEMSEG_CHANNEL : Nat := 16

/-- Maximum proven integer upper bound for non-negative send multiplicities:
`2^24`, matching `MAX_ROW_SEND_SUM = 2^24` so that:
1. Single-lookup `m1 + m2 < p` and `m1 * m2 ≤ 2^48 < p` (`#437`);
2. Per-row send-bound sum `≤ 2^24` across all shards (`≤ MAX_BATCH_ROWS = 2^39`) gives
   global sum `≤ 2^39 * 2^24 = 2^63 < Goldilocks p` (Beta-31 Vector 2). -/
def MAX_NONNEG_SEND_BOUND : Nat := 1 <<< 24

/-- Maximum sum of proven non-negative send upper bounds per row across all lookups that can
hit `ROM` / `CALL` in a circuit (`2^24`), guaranteeing `MAX_BATCH_ROWS * MAX_ROW_SEND_SUM = 2^63 < p`. -/
def MAX_ROW_SEND_SUM : Nat := 1 <<< 24

/-- Maximum global logical rows across all shards of a Goldilocks batch (`2^39`). -/
def MAX_BATCH_ROWS : Nat := 1 <<< 39

/-- `C6` vectorized ROM lane schedule (`crates/aiur/src/trace/stark/rom.rs`):
`8` lanes for `w ≤ 4`, `4` lanes for `5 ≤ w ≤ 12`, `1` lane otherwise. -/
def romLanes (w : Nat) : Nat :=
  if w ≤ 4 then 8
  else if w ≤ 12 then 4
  else 1

theorem one_le_romLanes (w : Nat) : 1 ≤ romLanes w := by
  unfold romLanes
  split
  · omega
  · split <;> omega

/-- Column source view independent of CertiFRI / StarkKey representation. -/
inductive ColSourceView where
  | preprocessed
  | main
  | stage2
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Column reference view. -/
structure ColRefView where
  source : ColSourceView
  next : Bool
  index : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Expression DAG node view. Constants are canonical `Nat < GOLDILOCKS_P_NAT`. -/
inductive NodeView where
  | const (val : Nat)
  | var (col : ColRefView)
  | publicInput (index : Nat)
  | isFirstRow
  | isLastRow
  | isTransition
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  | neg (a : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- LogUp lookup entry view. -/
structure LookupView where
  multiplicity : Nat
  args : Array Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Circuit graph view consumed by the single-source admission spec. -/
structure CircuitView where
  mainWidth : Nat
  preprocessedHeight : Nat
  nodes : Array NodeView
  zeros : Array Nat
  lookups : Array LookupView
  deriving Repr, BEq, Inhabited

/-! ## 2. Goldilocks Field Arithmetic & Canonical Affine Normal Form -/

@[inline] def gfMod (x : Nat) : Nat := x % GOLDILOCKS_P_NAT

@[inline] def gfAdd (a b : Nat) : Nat := (a + b) % GOLDILOCKS_P_NAT

@[inline] def gfNeg (a : Nat) : Nat :=
  let r := a % GOLDILOCKS_P_NAT
  if r == 0 then 0 else GOLDILOCKS_P_NAT - r

@[inline] def gfSub (a b : Nat) : Nat := gfAdd a (gfNeg b)

@[inline] def gfMul (a b : Nat) : Nat := (a * b) % GOLDILOCKS_P_NAT

/-- Canonical affine normal form over `Main` current/next columns mod Goldilocks `p`:
`c + ∑ (k, v) * x_k` where `k = 2 * col + (if next then 1 else 0)`, `terms` is sorted
strictly ascending by `k`, and every coefficient `v` satisfies `0 < v < p`. -/
structure Affine where
  c : Nat
  terms : Array (Nat × Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

instance : Hashable Affine where
  hash a :=
    a.terms.foldl (init := hash a.c) fun h (k, v) =>
      mixHash h (mixHash (hash k) (hash v))

namespace Affine

@[inline] def constant (c : Nat) : Affine :=
  { c := gfMod c, terms := #[] }

@[inline] def mainCur (col : Nat) : Affine :=
  { c := 0, terms := #[(2 * col, 1)] }

@[inline] def mainNext (col : Nat) : Affine :=
  { c := 0, terms := #[(2 * col + 1, 1)] }

def neg (a : Affine) : Affine :=
  { c := gfNeg a.c
    terms := a.terms.map fun (k, v) => (k, gfNeg v) }

def scale (a : Affine) (s : Nat) : Affine :=
  let s' := gfMod s
  if s' == 0 then constant 0
  else if s' == 1 then a
  else
    { c := gfMul a.c s'
      terms := a.terms.foldl (init := Array.mkEmpty a.terms.size) fun acc (k, v) =>
        let nv := gfMul v s'
        if nv == 0 then acc else acc.push (k, nv) }

def addMerge (as bs : Array (Nat × Nat)) :
    Nat → Nat → Nat → Array (Nat × Nat) → Array (Nat × Nat)
  | 0, _, _, out => out
  | fuel + 1, i, j, out =>
    if h1 : i < as.size then
      if h2 : j < bs.size then
        let (ka, va) := as[i]
        let (kb, vb) := bs[j]
        if ka < kb then
          addMerge as bs fuel (i + 1) j (out.push (ka, va))
        else if kb < ka then
          addMerge as bs fuel i (j + 1) (out.push (kb, vb))
        else
          let s := gfAdd va vb
          let out' := if s != 0 then out.push (ka, s) else out
          addMerge as bs fuel (i + 1) (j + 1) out'
      else
        addMerge as bs fuel (i + 1) j (out.push as[i])
    else if h2 : j < bs.size then
      addMerge as bs fuel i (j + 1) (out.push bs[j])
    else
      out

def add (a b : Affine) : Affine :=
  { c := gfAdd a.c b.c
    terms := addMerge a.terms b.terms (a.terms.size + b.terms.size) 0 0
      (Array.mkEmpty (a.terms.size + b.terms.size)) }

def subMerge (as bs : Array (Nat × Nat)) :
    Nat → Nat → Nat → Array (Nat × Nat) → Array (Nat × Nat)
  | 0, _, _, out => out
  | fuel + 1, i, j, out =>
    if h1 : i < as.size then
      if h2 : j < bs.size then
        let (ka, va) := as[i]
        let (kb, vb) := bs[j]
        if ka < kb then
          subMerge as bs fuel (i + 1) j (out.push (ka, va))
        else if kb < ka then
          subMerge as bs fuel i (j + 1) (out.push (kb, gfNeg vb))
        else
          let s := gfAdd va (gfNeg vb)
          let out' := if s != 0 then out.push (ka, s) else out
          subMerge as bs fuel (i + 1) (j + 1) out'
      else
        subMerge as bs fuel (i + 1) j (out.push as[i])
    else if h2 : j < bs.size then
      let (kb, vb) := bs[j]
      subMerge as bs fuel i (j + 1) (out.push (kb, gfNeg vb))
    else
      out

def sub (a b : Affine) : Affine :=
  { c := gfAdd a.c (gfNeg b.c)
    terms := subMerge a.terms b.terms (a.terms.size + b.terms.size) 0 0
      (Array.mkEmpty (a.terms.size + b.terms.size)) }

@[inline] def asConst? (a : Affine) : Option Nat :=
  if a.terms.isEmpty then some a.c else none

@[inline] def isCurOnly (a : Affine) : Bool :=
  a.terms.all fun (k, _) => k % 2 == 0

@[inline] def eqUpToSign (a b : Affine) : Bool :=
  a == b || a == b.neg

def findCoeffGo (terms : Array (Nat × Nat)) (target : Nat) :
    Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if hmid : mid < terms.size then
        let (k, v) := terms[mid]
        if k == target then some v
        else if k < target then findCoeffGo terms target fuel (mid + 1) hi
        else findCoeffGo terms target fuel lo mid
      else none
    else none

/-- Binary search for key `target` in sorted `a.terms`. -/
def findCoeff? (a : Affine) (target : Nat) : Option Nat :=
  findCoeffGo a.terms target a.terms.size 0 a.terms.size

end Affine

/-- Extract `col.index` if `nodes[idx]` is `NodeView.neg (NodeView.var { source := .main, next := false, index := col })`. -/
def negMainCurCol? (nodes : Array NodeView) (idx : Nat) : Option Nat :=
  match nodes[idx]? with
  | some (.neg inner) =>
    match nodes[inner]? with
    | some (.var col) =>
      if col.source == .main && !col.next then some col.index else none
    | _ => none
  | _ => none

/-- Compute `Option Affine` for every node in topological order. -/
def computeAffines (nodes : Array NodeView) (allowNext : Bool) : Array (Option Affine) := Id.run do
  let mut out : Array (Option Affine) := Array.mkEmpty nodes.size
  for i in [0:nodes.size] do
    let a : Option Affine := match nodes[i]! with
      | .const c => some (Affine.constant c)
      | .var col =>
        if col.source == .main then
          if !col.next then some (Affine.mainCur col.index)
          else if allowNext then some (Affine.mainNext col.index)
          else none
        else none
      | .neg x =>
        if x < i then (out[x]!).map Affine.neg else none
      | .add x y =>
        if x < i && y < i then
          match out[x]!, out[y]! with
          | some l, some r => some (l.add r)
          | _, _ => none
        else none
      | .sub x y =>
        if x < i && y < i then
          match out[x]!, out[y]! with
          | some l, some r => some (l.sub r)
          | _, _ => none
        else none
      | .mul x y =>
        if x < i && y < i then
          match out[x]!, out[y]! with
          | some l, some r =>
            match l.asConst?, r.asConst? with
            | some c, _ => some (r.scale c)
            | _, some c => some (l.scale c)
            | none, none => none
          | _, _ => none
        else none
      | _ => none
    out := out.push a
  return out

/-- Flatten a product tree of `NodeView.mul` nodes into `(transitionCount, affineFactors)`.
Returns `none` if any non-`IsTransition` leaf is non-affine or a back-edge occurs. -/
def collectMulFactorsExt (nodes : Array NodeView) (root : Nat)
    (affs : Array (Option Affine)) : Option (Nat × Array Affine) :=
  go nodes affs root 0 #[] (nodes.size + 1)
where
  go (nodes : Array NodeView) (affs : Array (Option Affine)) (id : Nat)
      (tc : Nat) (acc : Array Affine) : Nat → Option (Nat × Array Affine)
  | 0 => none
  | fuel + 1 =>
    match affs[id]? with
    | some (some a) => some (tc, acc.push a)
    | _ =>
      match nodes[id]? with
      | some .isTransition => some (tc + 1, acc)
      | some (.neg x) =>
        if x < id then go nodes affs x tc acc fuel else none
      | some (.mul x y) =>
        if x < id && y < id then
          match go nodes affs x tc acc fuel with
          | some (tc1, acc1) => go nodes affs y tc1 acc1 fuel
          | none => none
        else none
      | _ => none

/-! ## 3. Canonical Segmented `<ROM:w>` Verifier (`rom.rs:143-290`) -/

def hasZeroEq (zeroFactors : Array (Nat × Array Affine)) (needTrans : Nat)
    (expA expB : Affine) : Bool :=
  zeroFactors.any fun (tc, fs) =>
    if tc != needTrans || fs.size != 2 then false
    else
      let f0 := fs[0]!
      let f1 := fs[1]!
      (f0.eqUpToSign expA && f1.eqUpToSign expB) ||
        (f0.eqUpToSign expB && f1.eqUpToSign expA)

/-- Verify that `c` is an exact canonical segmented `<ROM:w>` circuit matching
`crates/aiur/src/trace/stark/rom.rs:143-290` (both scalar and vectorized `K`-lane),
checking column layout, exact `ROM = 2` pulls, exact paired `MEMSEG = 16` push/pull ASTs
(`addr` vs `addr + 1` or `base_addr` vs `base_addr + Σ active_l`), AND exact AIR `zeros`. -/
def circuitMemsegWidth? (c : CircuitView) : Option Nat := Id.run do
  if c.preprocessedHeight != 0 || c.lookups.size < 3 || c.zeros.isEmpty then
    return none
  let affs := computeAffines c.nodes true
  -- 1. Find candidate width `w` from any arity-3 `MEMSEG = 16` lookup.
  let mut candW : Option Nat := none
  for lk in c.lookups do
    if lk.args.size == 3 then
      let ch := (affs[lk.args[0]!]?.join).bind Affine.asConst?
      let w := (affs[lk.args[1]!]?.join).bind Affine.asConst?
      match ch, w with
      | some chv, some wv =>
        if chv == MEMSEG_CHANNEL then
          candW := some wv
          break
      | _, _ => pure ()
  let some wVal := candW | return none
  let lanes := if c.lookups.size == 3 then 1 else romLanes wVal
  if c.lookups.size != lanes + 2 then
    return none
  let stride := wVal + 2
  let expectedMainWidth := 1 + lanes * stride
  if c.mainWidth != expectedMainWidth then
    return none

  let one := Affine.constant 1
  let romCh := Affine.constant ROM_CHANNEL
  let memsegCh := Affine.constant MEMSEG_CHANNEL
  let wAff := Affine.constant wVal

  let lookupMatches (lk : LookupView) (expMult : Affine) (expArgs : Array Affine) : Bool :=
    if lk.args.size != expArgs.size then false
    else if (affs[lk.multiplicity]?.join) != some expMult then false
    else Id.run do
      for i in [0:expArgs.size] do
        if (affs[lk.args[i]!]?.join) != some expArgs[i]! then
          return false
      return true

  let mut zeroFactors : Array (Nat × Array Affine) := #[]
  for z in c.zeros do
    if let some (tc, fs) := collectMulFactorsExt c.nodes z affs then
      if fs.size == 2 then
        zeroFactors := zeroFactors.push (tc, fs)

  let mut used : Array Bool := Array.replicate c.lookups.size false
  let matchOne := fun (u : Array Bool) (expMult : Affine) (expArgs : Array Affine) => Id.run do
    for idx in [0:c.lookups.size] do
      if !u[idx]! && lookupMatches c.lookups[idx]! expMult expArgs then
        return some (u.set! idx true)
    return none

  if lanes == 1 then
    -- Scalar layout (`rom.rs:143-170`): col 0 = count, col 1 = active, col 2 = addr,
    -- cols 3..3+w = payload.
    let count := Affine.mainCur 0
    let active := Affine.mainCur 1
    let activeNext := Affine.mainNext 1
    let addr := Affine.mainCur 2
    let addrNext := Affine.mainNext 2
    let mut romArgs : Array Affine := #[romCh, wAff, addr]
    for j in [0:wVal] do
      romArgs := romArgs.push (Affine.mainCur (3 + j))
    let some u1 := matchOne used count.neg romArgs | return none
    used := u1
    let some u2 := matchOne used active #[memsegCh, wAff, addr] | return none
    used := u2
    let some u3 := matchOne used active.neg #[memsegCh, wAff, addr.add one] | return none
    used := u3
    if !hasZeroEq zeroFactors 0 active (active.sub one) then return none
    if !hasZeroEq zeroFactors 0 count (one.sub active) then return none
    if !hasZeroEq zeroFactors 1 activeNext (active.sub one) then return none
    if !hasZeroEq zeroFactors 1 activeNext ((addrNext.sub addr).sub one) then return none
    return some wVal

  -- Vectorized K-lane layout (`rom.rs:198-277`)
  let baseAddr := Affine.mainCur 0
  let baseAddrNext := Affine.mainNext 0
  let countCol (l : Nat) : Nat := 1 + l * stride
  let activeCol (l : Nat) : Nat := 1 + l * stride + 1

  for l in [0:lanes] do
    let cCol := countCol l
    let laneAddr := if l == 0 then baseAddr else baseAddr.add (Affine.constant l)
    let mut romArgs : Array Affine := #[romCh, wAff, laneAddr]
    for j in [0:wVal] do
      romArgs := romArgs.push (Affine.mainCur (1 + l * stride + 2 + j))
    let some uNext := matchOne used (Affine.mainCur cCol).neg romArgs | return none
    used := uNext

  let active0Col := activeCol 0
  let active0 := Affine.mainCur active0Col
  let active0Next := Affine.mainNext active0Col
  let mut endAddr := baseAddr
  for l in [0:lanes] do
    endAddr := endAddr.add (Affine.mainCur (activeCol l))
  let some uP := matchOne used active0 #[memsegCh, wAff, baseAddr] | return none
  used := uP
  let some uQ := matchOne used active0.neg #[memsegCh, wAff, endAddr] | return none
  used := uQ

  for l in [0:lanes] do
    let cAff := Affine.mainCur (countCol l)
    let aAff := Affine.mainCur (activeCol l)
    if !hasZeroEq zeroFactors 0 aAff (aAff.sub one) then return none
    if !hasZeroEq zeroFactors 0 cAff (one.sub aAff) then return none
  for l in [0:(lanes - 1)] do
    let cur := Affine.mainCur (activeCol l)
    let nxt := Affine.mainCur (activeCol (l + 1))
    if !hasZeroEq zeroFactors 0 nxt (one.sub cur) then return none
  let lastActive := Affine.mainCur (activeCol (lanes - 1))
  if !hasZeroEq zeroFactors 1 active0Next (lastActive.sub one) then return none
  let baseStep := (baseAddrNext.sub baseAddr).sub (Affine.constant lanes)
  if !hasZeroEq zeroFactors 1 active0Next baseStep then return none
  return some wVal

/-! ## 4. Interned Boolean / Bounded Non-Negative Multiplicity Prover (`BoolAnalysis`) -/

def isSingleVar? (a : Affine) : Option Nat :=
  if a.c == 0 && a.terms.size == 1 then
    let (k, v) := a.terms[0]!
    if k % 2 == 0 && (v == 1 || v == GOLDILOCKS_P_MINUS_1) then some (k / 2) else none
  else none

def isPosMainCur? (a : Affine) : Option Nat :=
  if a.c == 0 && a.terms.size == 1 then
    let (k, v) := a.terms[0]!
    if k % 2 == 0 && v == 1 then some (k / 2) else none
  else none

def isOneMinusVar? (a : Affine) : Option Nat :=
  if a.terms.size == 1 then
    let (k, v) := a.terms[0]!
    if k % 2 == 0 &&
        ((a.c == 1 && v == GOLDILOCKS_P_MINUS_1) || (a.c == GOLDILOCKS_P_MINUS_1 && v == 1)) then
      some (k / 2)
    else none
  else none

def sortedContainsGo (arr : Array Nat) (target : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if hmid : mid < arr.size then
        let v := arr[mid]
        if v == target then true
        else if v < target then sortedContainsGo arr target fuel (mid + 1) hi
        else sortedContainsGo arr target fuel lo mid
      else false
    else false

def sortedContains (arr : Array Nat) (target : Nat) : Bool :=
  sortedContainsGo arr target arr.size 0 arr.size

def sortedDedup (arr : Array Nat) : Array Nat := Id.run do
  let s := arr.qsort (· < ·)
  let mut out : Array Nat := Array.mkEmpty s.size
  for x in s do
    if out.isEmpty || out.back! != x then
      out := out.push x
  return out

def sortedHasCommonGo (a b : Array Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, i, j =>
    if h1 : i < a.size then
      if h2 : j < b.size then
        let va := a[i]
        let vb := b[j]
        if va == vb then true
        else if va < vb then sortedHasCommonGo a b fuel (i + 1) j
        else sortedHasCommonGo a b fuel i (j + 1)
      else false
    else false

def sortedHasCommon (a b : Array Nat) : Bool :=
  sortedHasCommonGo a b (a.size + b.size) 0 0

/-- Choice-free empty `Std.HashMap.Raw` with 8 buckets (power-of-two, kernel-reducible). -/
@[inline] def rawMapEmpty {α β : Type} : Std.HashMap.Raw α β :=
  ⟨⟨0, Array.replicate 8 .nil⟩⟩

/-- Choice-free empty `Std.HashSet.Raw` with 8 buckets (power-of-two, kernel-reducible). -/
@[inline] def rawSetEmpty {α : Type} : Std.HashSet.Raw α :=
  ⟨rawMapEmpty⟩

/-- Interned boolean / bounded non-negative affine prover over a circuit's `zeros`
(exact 1-for-1 mirror of `crates/aiur/src/trace/stark/batch.rs::BoolAnalysis`). -/
structure BoolAnalysis where
  internMap : Std.HashMap.Raw Affine Nat
  affs : Array Affine
  isBool : Array Bool
  multiBoolIds : Array Nat
  zeroVars : Std.HashSet.Raw Nat
  varBool : Std.HashSet.Raw Nat
  varLe : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)
  zwoCols : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)
  varAnc : Std.HashMap.Raw Nat (Array Nat)
  leEdges : Std.HashMap.Raw Nat (Array Nat)
  varPosSums : Std.HashMap.Raw Nat (Array Nat)
  disjAdj : Array (Array Nat)
  prodSet : Std.HashSet.Raw (Nat × Nat)
  gateVars : Array Nat

namespace BoolAnalysis

structure BuildState where
  internMap : Std.HashMap.Raw Affine Nat := rawMapEmpty
  affs : Array Affine := #[]
  isBool : Array Bool := #[]
  zeroVars : Std.HashSet.Raw Nat := rawSetEmpty
  prodPairs : Array (Nat × Nat) := #[]
  prodSet : Std.HashSet.Raw (Nat × Nat) := rawSetEmpty

def internSt (st : BuildState) (a : Affine) : Nat × BuildState :=
  match st.internMap[a]? with
  | some id => (id, st)
  | none =>
    let id := st.affs.size
    (id, { st with
      internMap := st.internMap.insert a id
      affs := st.affs.push a
      isBool := st.isBool.push false })

def markBoolSt (st : BuildState) (x : Affine) : Bool × BuildState :=
  let (id, st) := internSt st x
  if st.isBool[id]! then (false, st)
  else (true, { st with isBool := st.isBool.set! id true })

def recordPairSt (st : BuildState) (a b : Affine) : Bool × BuildState := Id.run do
  let one := Affine.constant 1
  let mut st := st
  let mut added := false
  if a == b || a == b.neg then
    if let some v := isSingleVar? a then
      if !st.zeroVars.contains v then
        st := { st with zeroVars := st.zeroVars.insert v }
        added := true
  if b == a.sub one then
    let (f1, s1) := markBoolSt st a
    let (f2, s2) := markBoolSt s1 (one.sub a)
    st := s2; added := added || f1 || f2
  else if a == b.sub one then
    let (f1, s1) := markBoolSt st b
    let (f2, s2) := markBoolSt s1 (one.sub b)
    st := s2; added := added || f1 || f2
  else if a.add b == one then
    let (f1, s1) := markBoolSt st a
    let (f2, s2) := markBoolSt s1 b
    st := s2; added := added || f1 || f2
  else if b == a.add one then
    let na := a.neg
    let (f1, s1) := markBoolSt st na
    let (f2, s2) := markBoolSt s1 (one.sub na)
    st := s2; added := added || f1 || f2
  else if a == b.add one then
    let nb := b.neg
    let (f1, s1) := markBoolSt st nb
    let (f2, s2) := markBoolSt s1 (one.sub nb)
    st := s2; added := added || f1 || f2
  else if a.add b == one.neg then
    let (f1, s1) := markBoolSt st a.neg
    let (f2, s2) := markBoolSt s1 b.neg
    st := s2; added := added || f1 || f2
  let (aid, s1) := internSt st a
  let (bid, s2) := internSt s1 b
  st := s2
  if !st.prodSet.contains (aid, bid) then
    st := { st with prodSet := st.prodSet.insert (aid, bid), prodPairs := st.prodPairs.push (aid, bid) }
    added := true
  if !st.prodSet.contains (bid, aid) then
    st := { st with prodSet := st.prodSet.insert (bid, aid), prodPairs := st.prodPairs.push (bid, aid) }
    added := true
  return (added, st)

def insertLeEdge (m : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) (u v : Nat) :
    Bool × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) :=
  let s := m.getD u rawSetEmpty
  if s.contains v then (false, m)
  else (true, m.insert u (s.insert v))

def sortPairs (s : BuildState) : BuildState :=
  { s with prodPairs := s.prodPairs.qsort fun (p1, q1) (p2, q2) =>
      s.affs[p1]!.terms.size + s.affs[q1]!.terms.size <
      s.affs[p2]!.terms.size + s.affs[q2]!.terms.size }

def dropZeroVarsOpt (a : Affine) (zvars : Std.HashSet.Raw Nat) : Option Affine :=
  if zvars.isEmpty ||
      !a.terms.any (fun (k, _) => k % 2 == 0 && zvars.contains (k / 2)) then
    none
  else
    some { c := a.c
           terms := a.terms.filter fun (k, _) => !(k % 2 == 0 && zvars.contains (k / 2)) }

def extractZeroVars (d : Affine) (s : BuildState) : Bool × BuildState := Id.run do
  if d.c != 0 || d.terms.isEmpty || d.terms.size ≥ GOLDILOCKS_P_NAT then
    return (false, s)
  if let some v := isSingleVar? d then
    if s.zeroVars.contains v then
      return (false, s)
    else
      return (true, { s with zeroVars := s.zeroVars.insert v })
  let c0 := d.terms[0]!.2
  if c0 != 1 && c0 != GOLDILOCKS_P_MINUS_1 then
    return (false, s)
  let mut cols : Array Nat := Array.mkEmpty d.terms.size
  for (k, coeff) in d.terms do
    if k % 2 != 0 || coeff != c0 then
      return (false, s)
    let col := k / 2
    let isB := match s.internMap[Affine.mainCur col]? with
      | some id => s.isBool[id]!
      | none => false
    if !isB then
      return (false, s)
    cols := cols.push col
  let mut zvars := s.zeroVars
  let mut added := false
  for col in cols do
    if !zvars.contains col then
      zvars := zvars.insert col
      added := true
  return (added, { s with zeroVars := zvars })

def discoverZeroVarsStep (baseProdLen : Nat) (linearZeros : Array Affine) (st0 : BuildState) :
    Bool × BuildState := Id.run do
  let mut st := st0
  let mut zChanged := false
  for idx in [0:baseProdLen] do
    let (pi, qi) := st.prodPairs[idx]!
    if pi > qi then continue
    let da := (dropZeroVarsOpt st.affs[pi]! st.zeroVars).getD st.affs[pi]!
    let db := (dropZeroVarsOpt st.affs[qi]! st.zeroVars).getD st.affs[qi]!
    if da.eqUpToSign db then
      let (added, st') := extractZeroVars da st
      if added then
        st := st'
        zChanged := true
  for lz in linearZeros do
    let dlz := (dropZeroVarsOpt lz st.zeroVars).getD lz
    let (added, st') := extractZeroVars dlz st
    if added then
      st := st'
      zChanged := true
  return (zChanged, st)

def discoverZeroVarsFixpoint (baseProdLen : Nat) (linearZeros : Array Affine) :
    Nat → BuildState → Bool → Bool × BuildState
  | 0, st, anyAdded => (anyAdded, st)
  | fuel + 1, st, anyAdded =>
    let (zChanged, st') := discoverZeroVarsStep baseProdLen linearZeros st
    if zChanged then discoverZeroVarsFixpoint baseProdLen linearZeros fuel st' true
    else (anyAdded, st')

def buildInnerStep (assumedOne : Option Nat) (baseProdLen baseAffLen zFuel : Nat)
    (tripleZeros : Array (Nat × Nat × Nat)) (linearZeros : Array Affine)
    (isFirstIter : Bool) (prevZeroLen0 prevBoolCount0 : Nat)
    (st0 : BuildState) (leEdges0 zwoCols0 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) :
    Bool × Nat × Nat × BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) :=
  Id.run do
  let one := Affine.constant 1
  let mut st := st0
  let mut leEdges := leEdges0
  let mut zwoCols := zwoCols0
  let mut prevZeroLen := prevZeroLen0
  let mut prevBoolCount := prevBoolCount0
  let mut changed := false

  -- 0. Discover zero-forced variables from self-annihilating boolean sums
  --    `±(x_1 + ... + x_m) * (x_1 + ... + x_m) = 0` and uniform-sign boolean
  --    linear zeros `±(x_1 + ... + x_m) = 0` (top-level analysis only; under
  --    `assumedOne = some s` inactive sibling selectors already vanish via
  --    `zwoCols` without re-projecting the whole group's `prodPairs`).
  let curBoolCount := st.isBool.foldl (init := 0) fun acc b => if b then acc + 1 else acc
  if assumedOne.isNone &&
      (isFirstIter || curBoolCount > prevBoolCount || st.zeroVars.size > prevZeroLen) then
    prevBoolCount := curBoolCount
    let (zAdded, st') := discoverZeroVarsFixpoint baseProdLen linearZeros zFuel st false
    st := st'
    if zAdded then
      changed := true

  -- 0b. Project original `prodPairs` and `isBool` through newly discovered
  --     `zeroVars` (top-level only, when `zeroVars` actually grew).
  if assumedOne.isNone && st.zeroVars.size > prevZeroLen then
    prevZeroLen := st.zeroVars.size
    let mut droppedPairs : Array (Affine × Affine) := #[]
    for idx in [0:baseProdLen] do
      let (pi, qi) := st.prodPairs[idx]!
      if pi > qi then continue
      let daOpt := dropZeroVarsOpt st.affs[pi]! st.zeroVars
      let dbOpt := dropZeroVarsOpt st.affs[qi]! st.zeroVars
      if daOpt.isNone && dbOpt.isNone then continue
      let da := daOpt.getD st.affs[pi]!
      let db := dbOpt.getD st.affs[qi]!
      if da.terms.isEmpty || db.terms.isEmpty then continue
      let already := match st.internMap[da]?, st.internMap[db]? with
        | some aid, some bid => st.prodSet.contains (aid, bid)
        | _, _ => false
      if !already then
        droppedPairs := droppedPairs.push (da, db)
    if !droppedPairs.isEmpty then
      for (a, b) in droppedPairs do
        let (f, st') := recordPairSt st a b
        st := st'; changed := changed || f
    let mut droppedBools : Array Affine := #[]
    for id in [0:baseAffLen] do
      if !st.isBool[id]! then continue
      if let some da := dropZeroVarsOpt st.affs[id]! st.zeroVars then
        let alreadyBool := match st.internMap[da]? with
          | some did => st.isBool[did]!
          | none => false
        if !alreadyBool then
          droppedBools := droppedBools.push da
    for da in droppedBools do
      let (did, st1) := internSt st da
      st := st1
      if !st.isBool[did]! then
        st := { st with isBool := st.isBool.set! did true }
        changed := true

  for (pi, qi) in st.prodPairs do
    match isOneMinusVar? st.affs[pi]!, isSingleVar? st.affs[qi]! with
    | some s, some col =>
      let cur := zwoCols.getD s rawSetEmpty
      if !cur.contains col then
        zwoCols := zwoCols.insert s (cur.insert col)
    | _, _ => pure ()
  -- Transitive closure of `zwoCols`: `(1 - s) * p = 0` and `(1 - p) * c = 0`
  -- imply `s = 0 => p = 0 => c = 0`, so `c` also vanishes at `s = 0`.
  let zwoSnap := zwoCols.toArray
  for (s, ps) in zwoSnap do
    let mut entry := zwoCols.getD s rawSetEmpty
    let mut updated := false
    for p in ps do
      if let some gcs := zwoCols[p]? then
        for gc in gcs do
          if !entry.contains gc then
            entry := entry.insert gc
            updated := true
    if updated then
      zwoCols := zwoCols.insert s entry
      changed := true

  let mut newPairs : Array (Affine × Affine) := #[]

  -- 1. Lift gated 3-factor zeros `s * a * b = 0` when `a` or `b` vanishes at `s = 0`.
  for (i0, i1, i2) in tripleZeros do
    let perms := #[(i0, i1, i2), (i1, i0, i2), (i2, i0, i1)]
    for (si, ai, bi) in perms do
      if let some s := isSingleVar? st.affs[si]! then
        let sOk := match st.internMap[Affine.mainCur s]? with
          | some sid => st.isBool[sid]!
          | none => false
        if sOk && !st.prodSet.contains (ai, bi) then
          let zset := zwoCols.getD s rawSetEmpty
          let zwo (e : Affine) : Bool :=
            e.c == 0 && e.terms.all fun (k, _) =>
              k % 2 == 0 && (let col := k / 2; col == s || st.zeroVars.contains col || zset.contains col)
          if zwo st.affs[ai]! || zwo st.affs[bi]! then
            newPairs := newPairs.push (st.affs[ai]!, st.affs[bi]!)

  -- 1b. Lift linear branch-sum equalities `L = 0` (`fs.size == 1`):
  --     - `1 - Σ b_i = 0` (all `b_i ∈ bools`) => `Σ b_i = 1 ∈ bools` (pairwise disjoint).
  --     - `s - Σ b_i = 0` (`s ∈ bools`, all `b_i ∈ bools`) => `Σ b_i = s ∈ bools`
  --       (all `b_i` pairwise disjoint AND `b_i ≤ s`).
  for lz in linearZeros do
    let dlz := (dropZeroVarsOpt lz st.zeroVars).getD lz
    for cand in #[dlz, dlz.neg] do
      if cand.c == 1 && cand.terms.size ≥ 2 &&
          cand.terms.all (fun (k, coeff) =>
            k % 2 == 0 && coeff == GOLDILOCKS_P_MINUS_1 &&
              match st.internMap[Affine.mainCur (k / 2)]? with
              | some id => st.isBool[id]!
              | none => false) then
        let b := one.sub cand
        let (bid, st1) := internSt st b
        st := st1
        if !st.isBool[bid]! then
          st := { st with isBool := st.isBool.set! bid true }
          changed := true
      else if cand.c == 0 && cand.terms.size ≥ 2 then
        let mut posSingle : Option Nat := none
        let mut negCols : Array Nat := #[]
        let mut ok := true
        for (k, coeff) in cand.terms do
          if k % 2 != 0 then ok := false; break
          let col := k / 2
          if coeff == 1 then
            if posSingle.isSome then ok := false; break
            posSingle := some col
          else if coeff == GOLDILOCKS_P_MINUS_1 then
            negCols := negCols.push col
          else
            ok := false; break
        if ok && !negCols.isEmpty then
          if let some s := posSingle then
            let sidOpt := match st.internMap[Affine.mainCur s]? with
              | some id => if st.isBool[id]! then some id else none
              | none => none
            let allNegBool := negCols.all fun c =>
              match st.internMap[Affine.mainCur c]? with
              | some id => st.isBool[id]!
              | none => false
            if let (some sid, true) := (sidOpt, allNegBool) then
              let b := (Affine.mainCur s).sub cand
              let (bid, st1) := internSt st b
              st := st1
              if !st.isBool[bid]! then
                st := { st with isBool := st.isBool.set! bid true }
                changed := true
              let curB := leEdges.getD bid rawSetEmpty
              if !curB.contains sid then
                leEdges := leEdges.insert bid (curB.insert sid)
                changed := true
              for c in negCols do
                if let some cid := st.internMap[Affine.mainCur c]? then
                  let curC := leEdges.getD cid rawSetEmpty
                  if !curC.contains sid then
                    leEdges := leEdges.insert cid (curC.insert sid)
                    changed := true

  -- 2. Boolean self-cancellation: `a * (±(1 - a) ± r) = 0 => a * r = 0`.
  for (pi, qi) in st.prodPairs do
    let qAff := st.affs[qi]!
    let qc := qAff.c
    if qc != 1 && qc != GOLDILOCKS_P_MINUS_1 then continue
    let pAff := st.affs[pi]!
    if pAff.c != 0 || pAff.terms.isEmpty then continue
    let pPos : Option Affine :=
      if st.isBool[pi]! then some pAff
      else
        let np := pAff.neg
        match st.internMap[np]? with
        | some id => if st.isBool[id]! then some np else none
        | none => none
    if let some pa := pPos then
      let r := if qc == 1 then (one.sub pa).sub qAff else (one.sub pa).add qAff
      if r.c == 0 && !r.terms.isEmpty && r.terms.size < qAff.terms.size then
        let already := match st.internMap[pa]?, st.internMap[r]? with
          | some aId, some rId => st.prodSet.contains (aId, rId)
          | _, _ => false
        if !already then
          newPairs := newPairs.push (pa, r)

  -- 2b. Product-zero term cancellation: `p * q = 0 ∧ p * x_k = 0 => p * (q - c_k * x_k) = 0`.
  let mut zeroWithVars : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := rawMapEmpty
  for (pi, qi) in st.prodPairs do
    if let some col := isSingleVar? st.affs[qi]! then
      let cur := zeroWithVars.getD pi rawSetEmpty
      zeroWithVars := zeroWithVars.insert pi (cur.insert col)
  for (pi, qi) in st.prodPairs do
    if let some zcols := zeroWithVars[pi]? then
      let qAff := st.affs[qi]!
      let hasDrop := qAff.terms.any fun (k, _) => k % 2 == 0 && zcols.contains (k / 2)
      if hasDrop then
        let terms := qAff.terms.filter fun (k, _) => !(k % 2 == 0 && zcols.contains (k / 2))
        if !terms.isEmpty then
          let qRed : Affine := { c := qAff.c, terms := terms }
          let already := match st.internMap[qRed]? with
            | some rid => st.prodSet.contains (pi, rid)
            | none => false
          if !already then
            newPairs := newPairs.push (st.affs[pi]!, qRed)

  -- 2c. Exhaustive boolean sum rule: `∀ x_j ∈ B, x_j * (B - 1) = 0 => B ∈ bools`.
  let mut candSums : Std.HashSet.Raw Nat := rawSetEmpty
  for (pi, qi) in st.prodPairs do
    let qAff := st.affs[qi]!
    if (isSingleVar? st.affs[pi]!).isSome &&
        (qAff.c == 1 || qAff.c == GOLDILOCKS_P_MINUS_1) && qAff.terms.size ≥ 2 then
      candSums := candSums.insert qi
  for qi in candSums do
    let qAff := st.affs[qi]!
    let bAff := if qAff.c == GOLDILOCKS_P_MINUS_1 then one.add qAff else one.sub qAff
    if bAff.c != 0 || bAff.terms.size < 2 ||
        !bAff.terms.all (fun (k, coeff) => k % 2 == 0 && coeff == 1) then
      continue
    let alreadyBool := match st.internMap[bAff]? with
      | some bid => st.isBool[bid]!
      | none => false
    if alreadyBool then continue
    let allOk := bAff.terms.all fun (k, _) =>
      let col := k / 2
      let vAff := Affine.mainCur col
      let nvAff := vAff.neg
      let vBool := match st.internMap[vAff]? with | some vid => st.isBool[vid]! | none => false
      let hitsQ :=
        (match st.internMap[vAff]? with | some vid => st.prodSet.contains (vid, qi) | none => false) ||
        (match st.internMap[nvAff]? with | some vid => st.prodSet.contains (vid, qi) | none => false)
      vBool && hitsQ
    if allOk then
      let (bid, st1) := internSt st bAff
      st := st1
      if !st.isBool[bid]! then
        st := { st with isBool := st.isBool.set! bid true }
        changed := true
      for (k, _) in bAff.terms do
        if let some vid := st.internMap[Affine.mainCur (k / 2)]? then
          let (f, le') := insertLeEdge leEdges vid bid
          leEdges := le'; changed := changed || f

  if !newPairs.isEmpty then
    for (a, b) in newPairs do
      let (f, st') := recordPairSt st a b
      st := st'; changed := changed || f
    st := sortPairs st

  -- 3. Disjoint boolean sums, inverse split, and activated complements.
  let snapLen := st.prodPairs.size
  for idx in [0:snapLen] do
    let (pi, qi) := st.prodPairs[idx]!
    let pAff := st.affs[pi]!
    let qAff := st.affs[qi]!
    let pc := pAff.c
    let qc := qAff.c
    if pc == 0 && qc == 0 && !pAff.terms.isEmpty && !qAff.terms.isEmpty then
      let paId : Option Nat :=
        if st.isBool[pi]! then some pi
        else
          match st.internMap[pAff.neg]? with
          | some id => if st.isBool[id]! then some id else none
          | none => none
      let qaId : Option Nat :=
        if st.isBool[qi]! then some qi
        else
          match st.internMap[qAff.neg]? with
          | some id => if st.isBool[id]! then some id else none
          | none => none
      match paId, qaId with
      | some pai, some qai =>
        let s := st.affs[pai]!.add st.affs[qai]!
        if s.c == 0 && !s.terms.isEmpty then
          let (sid, st1) := internSt st s
          st := st1
          if !st.isBool[sid]! then
            st := { st with isBool := st.isBool.set! sid true }
            changed := true
          let (f1, le1) := insertLeEdge leEdges pai sid
          let (f2, le2) := insertLeEdge le1 qai sid
          leEdges := le2; changed := changed || f1 || f2
      | _, _ => pure ()
      -- Inverse split: `A * B = 0 ∧ A + B ∈ bools => A, B ∈ bools`.
      let sumAB := pAff.add qAff
      if sumAB.c == 0 && !sumAB.terms.isEmpty then
        if let some sid := st.internMap[sumAB]? then
          if st.isBool[sid]! then
            if !st.isBool[pi]! then
              st := { st with isBool := st.isBool.set! pi true }; changed := true
            if !st.isBool[qi]! then
              st := { st with isBool := st.isBool.set! qi true }; changed := true
            let (f1, le1) := insertLeEdge leEdges pi sid
            let (f2, le2) := insertLeEdge le1 qi sid
            leEdges := le2; changed := changed || f1 || f2
      let diffAB := pAff.sub qAff
      if diffAB.c == 0 && !diffAB.terms.isEmpty then
        if let some sid := st.internMap[diffAB]? then
          if st.isBool[sid]! then
            let (nqid, st1) := internSt st qAff.neg
            st := st1
            if !st.isBool[pi]! then
              st := { st with isBool := st.isBool.set! pi true }; changed := true
            if !st.isBool[nqid]! then
              st := { st with isBool := st.isBool.set! nqid true }; changed := true
            let (f1, le1) := insertLeEdge leEdges pi sid
            let (f2, le2) := insertLeEdge le1 nqid sid
            leEdges := le2; changed := changed || f1 || f2

    if (pc == 1 || pc == GOLDILOCKS_P_MINUS_1) && qc == 0 && !qAff.terms.isEmpty then
      let a := if pc == 1 then one.sub pAff else one.add pAff
      if a.c == 0 && !a.terms.isEmpty then
        if let some aid := st.internMap[a]? then
          if st.isBool[aid]! then
            for qCand in #[qAff, qAff.neg] do
              if qCand.terms.all (fun (_, c) => c == GOLDILOCKS_P_MINUS_1) then
                continue
              let b := a.sub qCand
              if b.c == 0 then
                if let some bid := st.internMap[b]? then
                  if st.isBool[bid]! then
                    let (qid, st1) := internSt st qCand
                    st := st1
                    if !st.isBool[qid]! then
                      st := { st with isBool := st.isBool.set! qid true }; changed := true
                    let (f1, le1) := insertLeEdge leEdges qid aid
                    let (f2, le2) := insertLeEdge le1 bid aid
                    leEdges := le2; changed := changed || f1 || f2
                    if !st.affs[bid]!.terms.isEmpty then
                      if !st.prodSet.contains (qid, bid) then
                        st := { st with prodSet := st.prodSet.insert (qid, bid), prodPairs := st.prodPairs.push (qid, bid) }
                        changed := true
                      if !st.prodSet.contains (bid, qid) then
                        st := { st with prodSet := st.prodSet.insert (bid, qid), prodPairs := st.prodPairs.push (bid, qid) }
                        changed := true
              if let some qid := st.internMap[qCand]? then
                if st.isBool[qid]! then
                  let d := a.sub qCand
                  if d.c == 0 && !d.terms.isEmpty then
                    let (did, st1) := internSt st d
                    st := st1
                    if !st.isBool[did]! then
                      st := { st with isBool := st.isBool.set! did true }; changed := true
                    let (f1, le1) := insertLeEdge leEdges qid aid
                    let (f2, le2) := insertLeEdge le1 did aid
                    leEdges := le2; changed := changed || f1 || f2
                    if !st.prodSet.contains (qid, did) then
                      st := { st with prodSet := st.prodSet.insert (qid, did), prodPairs := st.prodPairs.push (qid, did) }
                      changed := true
                    if !st.prodSet.contains (did, qid) then
                      st := { st with prodSet := st.prodSet.insert (did, qid), prodPairs := st.prodPairs.push (did, qid) }
                      changed := true

  -- 3b. Lift `zwoCols` (`(1 - s) * v = 0`) to any proven boolean `B` whose terms vanish at `s = 0`.
  let curLen := st.affs.size
  let mut zwoBools : Array (Nat × Nat) := #[]
  for (s, zset) in zwoCols do
    if let some sid := st.internMap[Affine.mainCur s]? then
      if st.isBool[sid]! then
        for bid in [0:curLen] do
          if st.isBool[bid]! && bid != sid then
            let bAff := st.affs[bid]!
            if bAff.c == 0 && bAff.terms.size ≥ 2 then
              let allZwo := bAff.terms.all fun (k, _) =>
                k % 2 == 0 && (let col := k / 2; col == s || zset.contains col)
              if allZwo then
                zwoBools := zwoBools.push (sid, bid)
  for (sid, bid) in zwoBools do
    let d := st.affs[sid]!.sub st.affs[bid]!
    if d.c == 0 && !d.terms.isEmpty then
      let (did, st1) := internSt st d
      st := st1
      if !st.isBool[did]! then
        st := { st with isBool := st.isBool.set! did true }; changed := true
      let (f1, le1) := insertLeEdge leEdges bid sid
      let (f2, le2) := insertLeEdge le1 did sid
      leEdges := le2; changed := changed || f1 || f2
      if !st.prodSet.contains (bid, did) then
        st := { st with prodSet := st.prodSet.insert (bid, did), prodPairs := st.prodPairs.push (bid, did) }
        changed := true
      if !st.prodSet.contains (did, bid) then
        st := { st with prodSet := st.prodSet.insert (did, bid), prodPairs := st.prodPairs.push (did, bid) }
        changed := true
  return (changed, prevZeroLen, prevBoolCount, st, leEdges, zwoCols)

def buildInnerFixpoint (assumedOne : Option Nat) (baseProdLen baseAffLen zFuel : Nat)
    (tripleZeros : Array (Nat × Nat × Nat)) (linearZeros : Array Affine) :
    Nat → Bool → Nat → Nat → BuildState →
    Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) → Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) →
    BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)
  | 0, _, _, _, st, leEdges, zwoCols => (st, leEdges, zwoCols)
  | fuel + 1, isFirstIter, prevZeroLen, prevBoolCount, st, leEdges, zwoCols =>
    let (changed, prevZeroLen', prevBoolCount', st', leEdges', zwoCols') :=
      buildInnerStep assumedOne baseProdLen baseAffLen zFuel tripleZeros linearZeros
        isFirstIter prevZeroLen prevBoolCount st leEdges zwoCols
    if changed then
      buildInnerFixpoint assumedOne baseProdLen baseAffLen zFuel tripleZeros linearZeros
        fuel false prevZeroLen' prevBoolCount' st' leEdges' zwoCols'
    else (st', leEdges', zwoCols')

def bfsAncestorsGo (leEdges : Std.HashMap.Raw Nat (Array Nat)) :
    Nat → Std.HashSet.Raw Nat → Array Nat → Nat → Std.HashSet.Raw Nat
  | 0, visited, _, _ => visited
  | fuel + 1, visited, queue, head =>
    if h : head < queue.size then
      let cur := queue[head]
      let (visited', queue') :=
        match leEdges[cur]? with
        | none => (visited, queue)
        | some nexts =>
          nexts.foldl (init := (visited, queue)) fun (vis, q) nxt =>
            if vis.contains nxt then (vis, q)
            else (vis.insert nxt, q.push nxt)
      bfsAncestorsGo leEdges fuel visited' queue' (head + 1)
    else
      visited

def bfsAncestors (leEdges : Std.HashMap.Raw Nat (Array Nat)) (fuel start : Nat) : Array Nat :=
  let visited := bfsAncestorsGo leEdges fuel ((rawSetEmpty : Std.HashSet.Raw Nat).insert start) #[start] 0
  sortedDedup visited.toArray

def buildInner (nodes : Array NodeView) (zeros : Array Nat)
    (nodeAffs : Array (Option Affine)) (assumedOne : Option Nat) : BoolAnalysis := Id.run do
  let one := Affine.constant 1
  let mut st : BuildState := {}
  let (_, s0) := markBoolSt st (Affine.constant 0)
  let (_, s1) := markBoolSt s0 one
  st := s1
  let mut tripleZeros : Array (Nat × Nat × Nat) := #[]
  let mut linearZeros : Array Affine := #[]

  for z in zeros do
    if let some (tc, fs) := collectMulFactorsExt nodes z nodeAffs then
      if tc == 0 && fs.all Affine.isCurOnly then
        if fs.size == 1 then
          if let some v := isSingleVar? fs[0]! then
            st := { st with zeroVars := st.zeroVars.insert v }
          else if !fs[0]!.terms.isEmpty then
            linearZeros := linearZeros.push fs[0]!
        else if fs.size == 2 then
          let (_, st') := recordPairSt st fs[0]! fs[1]!
          st := st'
        else if fs.size == 3 then
          let mut lifted := false
          if let some s := assumedOne then
            let perms := #[(fs[0]!, fs[1]!, fs[2]!), (fs[1]!, fs[0]!, fs[2]!), (fs[2]!, fs[0]!, fs[1]!)]
            for (sf, af, bf) in perms do
              if isSingleVar? sf == some s then
                let (_, st') := recordPairSt st af bf
                st := st'
                lifted := true
                break
          if !lifted then
            let (i0, t0) := internSt st fs[0]!
            let (i1, t1) := internSt t0 fs[1]!
            let (i2, t2) := internSt t1 fs[2]!
            st := t2
            tripleZeros := tripleZeros.push (i0, i1, i2)

  let mut leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := rawMapEmpty
  let mut zwoCols : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := rawMapEmpty

  st := sortPairs st
  let baseProdLen := st.prodPairs.size
  let baseAffLen := st.affs.size
  let zFuel := st.affs.foldl (init := 1) (fun acc a => acc + a.terms.size) +
    linearZeros.foldl (init := 0) (fun acc a => acc + a.terms.size)
  let (st', leEdges', zwoCols') :=
    buildInnerFixpoint assumedOne baseProdLen baseAffLen zFuel tripleZeros linearZeros
      128 true 0 0 st leEdges zwoCols
  st := st'
  leEdges := leEdges'
  zwoCols := zwoCols'
  -- Build disjointness adjacency list among `isBool` IDs.
  let mut disjAdj : Array (Array Nat) := Array.replicate st.affs.size #[]
  for (pi, qi) in st.prodPairs do
    let pAff := st.affs[pi]!
    let qAff := st.affs[qi]!
    if pAff.c == 0 && qAff.c == 0 && !pAff.terms.isEmpty && !qAff.terms.isEmpty then
      let paId : Option Nat :=
        if st.isBool[pi]! then some pi
        else match st.internMap[pAff.neg]? with
          | some id => if st.isBool[id]! then some id else none
          | none => none
      let qaId : Option Nat :=
        if st.isBool[qi]! then some qi
        else match st.internMap[qAff.neg]? with
          | some id => if st.isBool[id]! then some id else none
          | none => none
      match paId, qaId with
      | some pai, some qai =>
        disjAdj := disjAdj.set! pai (disjAdj[pai]!.push qai)
        disjAdj := disjAdj.set! qai (disjAdj[qai]!.push pai)
      | _, _ => pure ()
  -- Positive-sum zero rule (`exclusive_zero`): if `p * (b_1 + ... + b_m) = 0`
  -- (up to sign, `m < p`) where `p ∈ isBool` and every `b_j ∈ isBool` (single boolean
  -- variable with uniform sign `+1` or `-1`), then `p * b_j = 0` for every `j`.
  for (pi, qi) in st.prodPairs do
    let pAff := st.affs[pi]!
    let qAff := st.affs[qi]!
    if pAff.c == 0 && qAff.c == 0 && qAff.terms.size ≥ 2 then
      let paId : Option Nat :=
        if st.isBool[pi]! then some pi
        else match st.internMap[pAff.neg]? with
          | some id => if st.isBool[id]! then some id else none
          | none => none
      if let some pai := paId then
        let firstC := qAff.terms[0]!.2
        if firstC == 1 || firstC == GOLDILOCKS_P_MINUS_1 then
          let mut termIds : Array Nat := #[]
          let mut allBoolVars := true
          for (k, coeff) in qAff.terms do
            if k % 2 != 0 || coeff != firstC then
              allBoolVars := false; break
            match st.internMap[Affine.mainCur (k / 2)]? with
            | some bid =>
              if st.isBool[bid]! then termIds := termIds.push bid
              else allBoolVars := false; break
            | none => allBoolVars := false; break
          if allBoolVars then
            for bid in termIds do
              if bid != pai then
                disjAdj := disjAdj.set! pai (disjAdj[pai]!.push bid)
                disjAdj := disjAdj.set! bid (disjAdj[bid]!.push pai)
  -- Match-tag disjointness rule: if `p * (x_k - v_1) = 0` and
  -- `q * (x_k - v_2) = 0` with `v_1 ≠ v_2 (mod p)`, then `p * q = 0`.
  let mut tagEqs : Std.HashMap.Raw Nat (Array (Nat × Nat)) := rawMapEmpty
  for (pi, qi) in st.prodPairs do
    let pAff := st.affs[pi]!
    let qAff := st.affs[qi]!
    if pAff.c == 0 && !pAff.terms.isEmpty && qAff.terms.size == 1 then
      let (k, coeff) := qAff.terms[0]!
      let valOpt : Option Nat :=
        if coeff == 1 then some (if qAff.c == 0 then 0 else GOLDILOCKS_P_NAT - qAff.c)
        else if coeff == GOLDILOCKS_P_MINUS_1 then some qAff.c
        else none
      if let some val := valOpt then
        let paId : Option Nat :=
          if st.isBool[pi]! then some pi
          else match st.internMap[pAff.neg]? with
            | some id => if st.isBool[id]! then some id else none
            | none => none
        if let some pai := paId then
          tagEqs := tagEqs.insert k ((tagEqs.getD k #[]).push (pai, val))
  for (_, rawEntries) in tagEqs do
    let sorted := rawEntries.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
    let mut entries : Array (Nat × Nat) := #[]
    for e in sorted do
      if entries.back? != some e then
        entries := entries.push e
    if entries.size ≤ 512 then
      for i in [0:entries.size] do
        let (id1, v1) := entries[i]!
        for j in [(i + 1):entries.size] do
          let (id2, v2) := entries[j]!
          if id1 != id2 && v1 != v2 then
            disjAdj := disjAdj.set! id1 (disjAdj[id1]!.push id2)
            disjAdj := disjAdj.set! id2 (disjAdj[id2]!.push id1)
  disjAdj := disjAdj.map sortedDedup

  let mut varBool : Std.HashSet.Raw Nat := rawSetEmpty
  let mut multiBoolIds : Array Nat := #[]
  for id in [0:st.affs.size] do
    if !st.isBool[id]! then continue
    let a := st.affs[id]!
    if a.c == 0 && a.terms.size == 1 then
      let (k, v) := a.terms[0]!
      if k % 2 == 0 && v == 1 then
        varBool := varBool.insert (k / 2)
    if a.c == 0 && a.terms.size ≥ 2 && a.terms.all (fun (k, _) => k % 2 == 0) then
      multiBoolIds := multiBoolIds.push id
  multiBoolIds := multiBoolIds.qsort fun a b => st.affs[b]!.terms.size < st.affs[a]!.terms.size

  let mut gateSet : Std.HashSet.Raw Nat := rawSetEmpty
  if assumedOne.isNone then
    for (i0, i1, i2) in tripleZeros do
      for idx in #[i0, i1, i2] do
        if let some s := isSingleVar? st.affs[idx]! then
          if varBool.contains s then
            gateSet := gateSet.insert s
  let gateVars := sortedDedup gateSet.toArray

  let mut varLe : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := rawMapEmpty
  for (s, cols) in zwoCols do
    if varBool.contains s then
      for c in cols do
        if varBool.contains c then
          let cur := varLe.getD c rawSetEmpty
          varLe := varLe.insert c (cur.insert s)

  -- Include 1-variable `zwoCols` (`(1 - s) * c = 0` for boolean `s, c`, i.e. `c ≤ s`)
  -- in `leEdges` BEFORE BFS so `varAnc` and `varLe` capture full transitive dominance
  -- `u ≤ p ≤ s_m` across nested branch hierarchies.
  for (s, cols) in zwoCols do
    if let some sid := st.internMap[Affine.mainCur s]? then
      if st.isBool[sid]! then
        for c in cols do
          if c != s then
            if let some cid := st.internMap[Affine.mainCur c]? then
              if st.isBool[cid]! then
                let cur := leEdges.getD cid rawSetEmpty
                leEdges := leEdges.insert cid (cur.insert sid)

  let mut leEdgesVec : Std.HashMap.Raw Nat (Array Nat) := rawMapEmpty
  for (k, vs) in leEdges do
    leEdgesVec := leEdgesVec.insert k (sortedDedup vs.toArray)

  let mut varAnc : Std.HashMap.Raw Nat (Array Nat) := rawMapEmpty
  for v in varBool do
    if let some vid := st.internMap[Affine.mainCur v]? then
      let ancVec := bfsAncestors leEdgesVec (st.affs.size + 1) vid
      for aid in ancVec do
        let a := st.affs[aid]!
        if a.c == 0 && a.terms.size == 1 then
          let (k, coeff) := a.terms[0]!
          if k % 2 == 0 && coeff == 1 then
            let col := k / 2
            if col != v then
              let cur := varLe.getD v rawSetEmpty
              varLe := varLe.insert v (cur.insert col)
      varAnc := varAnc.insert v ancVec

  let mut varPosSums : Std.HashMap.Raw Nat (Array Nat) := rawMapEmpty
  for id in [0:st.affs.size] do
    if !st.isBool[id]! then continue
    let a := st.affs[id]!
    if a.c != 0 || a.terms.size < 2 then continue
    let allPosBool := a.terms.all fun (k, coeff) =>
      k % 2 == 0 && coeff == 1 && varBool.contains (k / 2)
    if allPosBool then
      for (k, _) in a.terms do
        let col := k / 2
        varPosSums := varPosSums.insert col ((varPosSums.getD col #[]).push id)
  let mut varPosSumsSorted : Std.HashMap.Raw Nat (Array Nat) := rawMapEmpty
  for (col, ids) in varPosSums do
    varPosSumsSorted := varPosSumsSorted.insert col (sortedDedup ids)

  return {
    internMap := st.internMap
    affs := st.affs
    isBool := st.isBool
    multiBoolIds := multiBoolIds
    zeroVars := st.zeroVars
    varBool := varBool
    varLe := varLe
    zwoCols := zwoCols
    varAnc := varAnc
    leEdges := leEdgesVec
    varPosSums := varPosSumsSorted
    disjAdj := disjAdj
    prodSet := st.prodSet
    gateVars := gateVars
  }

def build (nodes : Array NodeView) (zeros : Array Nat) (nodeAffs : Array (Option Affine)) :
    BoolAnalysis :=
  buildInner nodes zeros nodeAffs none

def dropZeroVars (ba : BoolAnalysis) (a : Affine) : Affine :=
  if ba.zeroVars.isEmpty then a
  else { c := a.c, terms := a.terms.filter fun (k, _) => !(k % 2 == 0 && ba.zeroVars.contains (k / 2)) }

def containsBool (ba : BoolAnalysis) (a : Affine) : Bool :=
  match ba.internMap[a]? with
  | some id => ba.isBool[id]!
  | none => false

def containsProdUpToSign (ba : BoolAnalysis) (p q : Affine) : Bool := Id.run do
  let pIds := #[ba.internMap[p]?, ba.internMap[p.neg]?]
  let qIds := #[ba.internMap[q]?, ba.internMap[q.neg]?]
  for piOpt in pIds do
    if let some pi := piOpt then
      for qiOpt in qIds do
        if let some qi := qiOpt then
          if ba.prodSet.contains (pi, qi) then
            return true
  return false

def varsDisjoint (ba : BoolAnalysis) (u v : Nat) : Bool := Id.run do
  if u == v then return false
  match ba.varPosSums[u]?, ba.varPosSums[v]? with
  | some su, some sv =>
    if sortedHasCommon su sv then return true
  | _, _ => pure ()
  -- Ancestor disjointness through `varPosSums`: if `u ≤ a`, `v ≤ b`, and `a ≠ b`
  -- appear together in a proven boolean sum `S = ... + a + ... + b + ... ∈ {0, 1}`,
  -- then `a * b = 0 => u * v ≤ a * b = 0`.
  let uUps : Array Nat := (#[u] ++ (ba.varLe.getD u rawSetEmpty).toArray)
  let vUps : Array Nat := (#[v] ++ (ba.varLe.getD v rawSetEmpty).toArray)
  for a in uUps do
    if let some sa := ba.varPosSums[a]? then
      for b in vUps do
        if a != b then
          if let some sb := ba.varPosSums[b]? then
            if sortedHasCommon sa sb then return true
  let some au := ba.varAnc[u]? | return false
  let some av := ba.varAnc[v]? | return false
  for s in au do
    let adj := ba.disjAdj[s]!
    if adj.isEmpty then continue
    for t in av do
      if sortedContains adj t then
        return true
  return false

def idAncestors (ba : BoolAnalysis) (start : Nat) : Array Nat :=
  bfsAncestors ba.leEdges (ba.affs.size + 1) start

def idsDisjoint (ba : BoolAnalysis) (id1 id2 : Nat) : Bool := Id.run do
  if id1 == id2 then return false
  let a1 := ba.idAncestors id1
  let a2 := ba.idAncestors id2
  for s in a1 do
    let adj := ba.disjAdj[s]!
    if adj.isEmpty then continue
    for t in a2 do
      if sortedContains adj t then
        return true
  return false

def allPairsDisjoint (ba : BoolAnalysis) (xs : Array Nat) : Bool := Id.run do
  for i in [0:xs.size] do
    for j in [(i + 1):xs.size] do
      if !ba.varsDisjoint xs[i]! xs[j]! then
        return false
  return true

/-- True iff `raw` is mathematically proven to evaluate in `{0, 1}` on every row
satisfying `zeros`. -/
def isProvenBoolAff (ba : BoolAnalysis) (raw : Affine) : Bool := Id.run do
  let a := ba.dropZeroVars raw
  if ba.containsBool a then return true
  let one := Affine.constant 1
  if a.c == 0 then
    let mut pos : Array Nat := #[]
    let mut neg : Array Nat := #[]
    for (k, coeff) in a.terms do
      if k % 2 != 0 then return false
      let col := k / 2
      if coeff == 1 then pos := pos.push col
      else if coeff == GOLDILOCKS_P_MINUS_1 then neg := neg.push col
      else return false
    if pos.size == 1 && !neg.isEmpty then
      let s := pos[0]!
      if !ba.varBool.contains s || !neg.all (ba.varBool.contains ·) then
        return false
      let oneMinusS := one.sub (Affine.mainCur s)
      let silent := ba.containsProdUpToSign oneMinusS a ||
        ba.containsProdUpToSign oneMinusS raw ||
        neg.all fun u => u == s || (ba.varLe.getD u rawSetEmpty).contains s
      if !silent then return false
      return allPairsDisjoint ba neg
    if neg.isEmpty && !pos.isEmpty then
      if !pos.all (ba.varBool.contains ·) then return false
      return allPairsDisjoint ba pos
  if a.c == 1 && !a.terms.isEmpty &&
      a.terms.all (fun (k, coeff) => k % 2 == 0 && coeff == GOLDILOCKS_P_MINUS_1) then
    let neg := a.terms.map fun (k, _) => k / 2
    if !neg.all (ba.varBool.contains ·) then return false
    return allPairsDisjoint ba neg
  return false

/-- Check if `a` equals `s - (b_1 + ... + b_k)` where `s ∈ varBool`, `r = s - a`
vanishes at `s = 0`, and `r` decomposes into pairwise-disjoint `isBool` IDs. -/
def isComplementOfDisjointBools (ba : BoolAnalysis) (a : Affine) : Bool := Id.run do
  if a.c != 0 then return false
  let mut posSingle : Option Nat := none
  for (k, coeff) in a.terms do
    if k % 2 != 0 then return false
    if coeff == 1 then
      if posSingle.isSome then return false
      posSingle := some (k / 2)
  let some s := posSingle | return false
  if !ba.varBool.contains s then return false
  let r := (Affine.mainCur s).sub a
  if r.c != 0 || r.terms.isEmpty then return false
  let oneMinusS := (Affine.constant 1).sub (Affine.mainCur s)
  let zset := ba.zwoCols.getD s rawSetEmpty
  let vanishes := ba.containsProdUpToSign oneMinusS r || ba.containsProdUpToSign oneMinusS a ||
    r.terms.all fun (k, _) =>
      k % 2 == 0 && (let col := k / 2; col == s || zset.contains col || (ba.varLe.getD col rawSetEmpty).contains s)
  if !vanishes then return false
  let mut rem := r
  let mut parts : Array Nat := #[]
  let checkParts (ps : Array Nat) : Bool := Id.run do
    for i in [0:ps.size] do
      for j in [(i + 1):ps.size] do
        if !ba.idsDisjoint ps[i]! ps[j]! then return false
    return true
  for _ in [0:8] do
    if rem.terms.isEmpty then
      return checkParts parts
    if let some rid := ba.internMap[rem]? then
      if ba.isBool[rid]! then
        return checkParts (parts.push rid)
    let mut foundId : Option Nat := none
    for bid in ba.multiBoolIds do
      let b := ba.affs[bid]!
      if b.terms.size ≤ rem.terms.size &&
          b.terms.all (fun (k, coeff) => rem.findCoeff? k == some coeff) then
        foundId := some bid
        break
    if let some bid := foundId then
      rem := rem.sub ba.affs[bid]!
      parts := parts.push bid
    else
      for (k, coeff) in rem.terms do
        if k % 2 != 0 || coeff != 1 then return false
        let some vid := ba.internMap[Affine.mainCur (k / 2)]? | return false
        if !ba.isBool[vid]! then return false
        parts := parts.push vid
      return checkParts parts
  return false

/-- Core unpeeled check returning a proven integer upper bound `M ≤ MAX_NONNEG_SEND_BOUND`. -/
def nonnegBoolAffBoundUnpeeled (ba : BoolAnalysis) (a : Affine) : Option Nat := Id.run do
  if ba.isProvenBoolAff a then return some 1
  if a.c > 64 then return none
  let mut pos : Array Nat := #[]
  let mut neg : Array Nat := #[]
  let mut posCols : Array Nat := #[]
  let mut posCoeffSum : Nat := 0
  let mut maxPosCoeff : Nat := 0
  for (k, coeff) in a.terms do
    if k % 2 != 0 then return none
    let col := k / 2
    if !ba.varBool.contains col then return none
    if 1 ≤ coeff && coeff ≤ 64 then
      posCoeffSum := posCoeffSum + coeff
      posCols := posCols.push col
      if coeff > maxPosCoeff then maxPosCoeff := coeff
      for _ in [0:coeff] do
        pos := pos.push col
    else if coeff ≥ GOLDILOCKS_P_MINUS_1 - 63 then
      let d := (GOLDILOCKS_P_MINUS_1 - coeff) + 1
      for _ in [0:d] do
        neg := neg.push col
    else
      return none
  let termUb :=
    if posCols.size ≥ 2 && allPairsDisjoint ba posCols then maxPosCoeff else posCoeffSum
  let upper := a.c + termUb
  if upper > MAX_NONNEG_SEND_BOUND then return none
  if neg.isEmpty then return some upper
  if a.c ≥ 1 && (neg.size ≤ a.c || allPairsDisjoint ba neg) then return some upper
  let mut buckets : Array (Array Nat) := Array.replicate pos.size #[]
  let mut allPlaced := true
  for n in neg do
    let mut placed := false
    for pi in [0:pos.size] do
      let p := pos[pi]!
      let dom := n == p || (ba.varLe.getD n rawSetEmpty).contains p
      if dom && buckets[pi]!.all (fun m => ba.varsDisjoint n m) then
        buckets := buckets.set! pi (buckets[pi]!.push n)
        placed := true
        break
    if !placed then
      allPlaced := false
      break
  if allPlaced then return some upper
  if a.c == 0 && pos.size == 1 then
    let oneMinusS := (Affine.constant 1).sub (Affine.mainCur pos[0]!)
    if ba.containsProdUpToSign oneMinusS a && allPairsDisjoint ba neg then
      return some 1
  -- Multi-bucket sum-ancestor dominance
  if a.c == 0 && !pos.isEmpty then
    let mut cliques : Array (Array Nat) := #[]
    for n in neg do
      let mut added := false
      for ci in [0:cliques.size] do
        if cliques[ci]!.all (fun m => ba.varsDisjoint n m) then
          cliques := cliques.set! ci (cliques[ci]!.push n)
          added := true
          break
      if !added then
        cliques := cliques.push #[n]
    let mut availPos : Std.HashSet.Raw Nat := rawSetEmpty
    for p in pos do availPos := availPos.insert p
    let mut allCliquesOk := true
    for cl in cliques do
      let mut usedInCl : Std.HashSet.Raw Nat := rawSetEmpty
      for n in cl do
        let ancs := ba.varAnc.getD n #[]
        let found := ancs.find? fun aid =>
          let sAff := ba.affs[aid]!
          sAff.c == 0 && !sAff.terms.isEmpty &&
            sAff.terms.all fun (k, coeff) =>
              k % 2 == 0 && coeff == 1 &&
                (let col := k / 2; availPos.contains col || ba.varsDisjoint n col)
        if let some aid := found then
          for (k, _) in ba.affs[aid]!.terms do
            let col := k / 2
            if availPos.contains col && !ba.varsDisjoint n col then
              usedInCl := usedInCl.insert col
        else
          allCliquesOk := false
          break
      if !allCliquesOk then break
      for col in usedInCl do
        availPos := availPos.erase col
    if allCliquesOk then return some upper
  return none

/-- Compute a mathematically sound tight upper bound on an affine expression `a` ALREADY
proven non-negative (`a ≥ 0`): partition positive boolean terms into pairwise-disjoint cliques
`C_1, ..., C_r` (`u * v = 0` within each clique) so `a ≤ a.c + Σ_j max_{(x, c) ∈ C_j} c`
(dropping negative boolean terms `-d * y ≤ 0`). -/
def tightCliqueUpperBound (ba : BoolAnalysis) (a : Affine) : Option Nat := Id.run do
  if a.c > MAX_NONNEG_SEND_BOUND then return none
  let mut posTerms : Array (Nat × Nat) := #[]
  for (k, coeff) in a.terms do
    if k % 2 != 0 then return none
    let col := k / 2
    if !ba.varBool.contains col then return none
    if 1 ≤ coeff && coeff ≤ 64 then
      posTerms := posTerms.push (col, coeff)
    else if coeff ≥ GOLDILOCKS_P_MINUS_1 - 63 then
      pure ()
    else
      return none
  let sorted := posTerms.qsort fun x y =>
    if x.2 != y.2 then x.2 > y.2 else x.1 < y.1
  let mut cliques : Array (Array Nat × Nat) := #[]
  for (col, coeff) in sorted do
    let mut placed := false
    for ci in [0:cliques.size] do
      let (cols, maxC) := cliques[ci]!
      if cols.all (fun m => ba.varsDisjoint col m) then
        cliques := cliques.set! ci (cols.push col, max maxC coeff)
        placed := true
        break
    if !placed then
      cliques := cliques.push (#[col], coeff)
  let mut sum := a.c
  for (_, maxC) in cliques do
    sum := sum + maxC
    if sum > MAX_NONNEG_SEND_BOUND then return none
  return some sum

def nonnegBoolAffBoundCore (ba : BoolAnalysis) (base : Affine) : Option Nat := Id.run do
  if let some m := ba.nonnegBoolAffBoundUnpeeled base then return some m
  if ba.isComplementOfDisjointBools base then return some 1
  if base.c > 64 || ba.multiBoolIds.isEmpty then return none
  let mut a := base
  let mut peeledCount : Nat := 0
  for _ in [0:32] do
    let mut best : Option (Nat × Nat × Nat × Nat) := none
    for nbId in ba.multiBoolIds do
      let nb := ba.affs[nbId]!
      let mut negHits := 0
      let mut unexpHits := 0
      let mut exactHits := 0
      let mut ok := true
      for (k, coeff) in nb.terms do
        let col := k / 2
        let isUnexp (ac : Nat) : Bool := !(1 ≤ ac && ac ≤ 64) || !ba.varBool.contains col
        match a.findCoeff? k with
        | some ac =>
          if ac == coeff then
            exactHits := exactHits + 1
            if ac == GOLDILOCKS_P_MINUS_1 then negHits := negHits + 1
            if isUnexp ac then unexpHits := unexpHits + 1
          else if 1 ≤ coeff && coeff ≤ 64 && ac ≥ coeff && ac ≤ 128 then
            if isUnexp ac then unexpHits := unexpHits + 1
          else if coeff == GOLDILOCKS_P_MINUS_1 && ac ≤ 63 then
            if !ba.varBool.contains col then ok := false; break
          else
            ok := false; break
        | none =>
          if coeff == GOLDILOCKS_P_MINUS_1 then
            if !ba.varBool.contains col then ok := false; break
          else
            ok := false; break
      if ok && unexpHits > 0 then
        let better := match best with
          | none => true
          | some (bn, bu, be, _) =>
            (negHits > bn) || (negHits == bn && (unexpHits > bu || (unexpHits == bu && exactHits > be)))
        if better then
          best := some (negHits, unexpHits, exactHits, nbId)
    let some (_, _, _, nbId) := best | break
    a := a.sub ba.affs[nbId]!
    peeledCount := peeledCount + 1
    if let some rem := ba.nonnegBoolAffBoundUnpeeled a then
      let tightRem := min rem ((ba.tightCliqueUpperBound a).getD rem)
      let tot := peeledCount + tightRem
      if tot ≤ MAX_NONNEG_SEND_BOUND then return some tot else return none
  return none

/-- Return `some M` with `M ≤ MAX_NONNEG_SEND_BOUND << p` iff affine expression `raw` is
mathematically proven to evaluate in `[0, M]` on every row satisfying `zeros`. -/
def nonnegBoolAffBound (ba : BoolAnalysis) (raw : Affine) : Option Nat :=
  let base := ba.dropZeroVars raw
  match ba.nonnegBoolAffBoundCore base with
  | none => none
  | some ub =>
    let tight := (ba.tightCliqueUpperBound base).getD ub
    some (min ub tight)

/-- Check `a` under gated specialization `s = 1` when `(1 - s) * a = 0` holds in `zeros`. -/
def nonnegUnderGateBound (ba : BoolAnalysis) (nodes : Array NodeView) (zeros : Array Nat)
    (nodeAffs : Array (Option Affine)) (a : Affine)
    (cache : Std.HashMap.Raw Nat BoolAnalysis) : Option Nat × Std.HashMap.Raw Nat BoolAnalysis := Id.run do
  if ba.gateVars.isEmpty then return (none, cache)
  let one := Affine.constant 1
  let base := ba.dropZeroVars a
  let mut cache := cache
  for s in ba.gateVars do
    let oneMinusS := one.sub (Affine.mainCur s)
    let zset := ba.zwoCols.getD s rawSetEmpty
    let vanishes := ba.containsProdUpToSign oneMinusS base ||
      ba.containsProdUpToSign oneMinusS a ||
      (base.c == 0 && base.terms.all fun (k, _) =>
        k % 2 == 0 && (let col := k / 2; col == s || zset.contains col || (ba.varLe.getD col rawSetEmpty).contains s))
    if !vanishes then continue
    let sub ← match cache[s]? with
      | some sub => pure sub
      | none =>
        let built := buildInner nodes zeros nodeAffs (some s)
        cache := cache.insert s built
        pure built
    if let some m := sub.nonnegBoolAffBound a then
      return (some m, cache)
  return (none, cache)

/-- Memoized `O(nodes.size)` DAG evaluator returning `some M` with `M ≤ MAX_NONNEG_SEND_BOUND << p`
iff `nodes[root]` is statically proven to evaluate in `[0, M]` on every row satisfying `zeros`. -/
def provenNonnegGo (ba : BoolAnalysis) (nodes : Array NodeView) (zeros : Array Nat)
    (nodeAffs : Array (Option Affine)) :
    Nat → Std.HashMap.Raw Nat BoolAnalysis → Array (Option (Option Nat)) → Array (Nat × Bool) →
    Array (Option (Option Nat)) × Std.HashMap.Raw Nat BoolAnalysis
  | 0, cache, memo, _ => (memo, cache)
  | fuel + 1, cache, memo, stack =>
    if stack.isEmpty then
      (memo, cache)
    else
      let (id, expanded) := stack.back!
      let stack := stack.pop
      if memo[id]!.isSome then
        provenNonnegGo ba nodes zeros nodeAffs fuel cache memo stack
      else if !expanded then
        let (resolved, cache) : Option Nat × Std.HashMap.Raw Nat BoolAnalysis :=
          match nodeAffs[id]? with
          | some (some a) =>
            match ba.nonnegBoolAffBound a with
            | some m => (some m, cache)
            | none => ba.nonnegUnderGateBound nodes zeros nodeAffs a cache
          | _ => (none, cache)
        -- Gated-factor specialization for `.mul sel aff` (or `.mul aff sel`) when `nodeAffs[id]`
        -- is `none`: if one operand is `1 * MainCur(s)` with `s ∈ gateVars ∩ varBool` and the other
        -- is affine `a`, then `s = 0` gives `0 ∈ [0, m]` and `s = 1` gives `a ∈ [0, m]` via
        -- `buildInner nodes zeros nodeAffs (some s)`.
        let (resolved, cache) : Option Nat × Std.HashMap.Raw Nat BoolAnalysis :=
          if resolved.isSome || !nodeAffs[id]?.join.isNone || ba.gateVars.isEmpty then
            (resolved, cache)
          else
            match nodes[id]! with
            | .mul x y =>
              if x < id && y < id then
                Id.run do
                  let mut cache := cache
                  for (selIdx, affIdx) in #[(x, y), (y, x)] do
                    match nodeAffs[selIdx]?, nodeAffs[affIdx]? with
                    | some (some sa), some (some a) =>
                      if let some s := isPosMainCur? sa then
                        if sortedContains ba.gateVars s && ba.varBool.contains s then
                          let sub ← match cache[s]? with
                            | some sub => pure sub
                            | none =>
                              let built := buildInner nodes zeros nodeAffs (some s)
                              cache := cache.insert s built
                              pure built
                          if let some m := sub.nonnegBoolAffBound a then
                            return (some m, cache)
                    | _, _ => pure ()
                  return (none, cache)
              else (none, cache)
            | _ => (none, cache)
        match resolved with
        | some m =>
          provenNonnegGo ba nodes zeros nodeAffs fuel cache (memo.set! id (some (some m))) stack
        | none =>
          match nodes[id]! with
          | .add x y | .mul x y =>
            if x < id && y < id then
              let stack := stack.push (id, true)
              let stack := if memo[y]!.isNone then stack.push (y, false) else stack
              let stack := if memo[x]!.isNone then stack.push (x, false) else stack
              provenNonnegGo ba nodes zeros nodeAffs fuel cache memo stack
            else
              provenNonnegGo ba nodes zeros nodeAffs fuel cache (memo.set! id (some none)) stack
          | _ =>
            provenNonnegGo ba nodes zeros nodeAffs fuel cache (memo.set! id (some none)) stack
      else
        let res : Option Nat := match nodes[id]! with
          | .add x y =>
            match memo[x]!.join, memo[y]!.join with
            | some a, some b =>
              let m := a + b
              if m ≤ MAX_NONNEG_SEND_BOUND then some m else none
            | _, _ => none
          | .mul x y =>
            match memo[x]!.join, memo[y]!.join with
            | some a, some b =>
              let m := a * b
              if m ≤ MAX_NONNEG_SEND_BOUND then some m else none
            | _, _ => none
          | _ => none
        provenNonnegGo ba nodes zeros nodeAffs fuel cache (memo.set! id (some res)) stack

def provenNonnegUpperBound? (ba : BoolAnalysis) (nodes : Array NodeView) (zeros : Array Nat)
    (root : Nat) (nodeAffs : Array (Option Affine))
    (gatedCache : Std.HashMap.Raw Nat BoolAnalysis := rawMapEmpty) :
    Option Nat × Std.HashMap.Raw Nat BoolAnalysis :=
  if root ≥ nodes.size then (none, gatedCache)
  else
    let memo0 : Array (Option (Option Nat)) := Array.replicate (root + 1) none
    let (memo, cache) :=
      provenNonnegGo ba nodes zeros nodeAffs (3 * (root + 1) + 2) gatedCache memo0 #[(root, false)]
    (memo[root]!.join, cache)

end BoolAnalysis

/-! ## 5. Unified Circuit Admission Functions (`circuitRomWidth?`, `circuitHasUnsegmentedRomPull`, `circuitRowWeight`) -/

/-- Bottom-up `O(nodes.size)` pass computing, for each node index `i`, whether the DAG rooted at
`nodes[i]` transitively references any `Main` column. -/
def nodesRefMain (nodes : Array NodeView) : Array Bool := Id.run do
  let mut refs : Array Bool := Array.mkEmpty nodes.size
  for node in nodes do
    let r := match node with
      | .var col => col.source == .main
      | .add a b | .sub a b | .mul a b => refs.getD a false || refs.getD b false
      | .neg a => refs.getD a false
      | _ => false
    refs := refs.push r
  return refs

/-- True iff `c` has `preprocessedHeight > 0` and at least one lookup whose `args` transitively
reference a `Main` column (witness-valued fixed-address ROM / periodic circuit such as
`WideStage`, `VectorRom`, `Periodic.Compact`, `SingleCircuit.pack`). Read-only fixed tables
reference `Main` only in `multiplicity`, returning `false`. -/
def circuitHasPrepMainArgLookup (c : CircuitView) : Bool :=
  if c.preprocessedHeight == 0 || c.lookups.isEmpty then false
  else
    let refs := nodesRefMain c.nodes
    c.lookups.any fun lk => lk.args.any fun a => refs.getD a false

/-- Extract the ROM payload width from a `<ROM:w>` circuit, either canonical segmented
(`circuitMemsegWidth?`) or unsegmented (`preprocessedHeight == 0`, non-empty lookups, every
lookup is a `ROM = 2` receive pull with `w + 3` args for the same `w` — fail-closed against
any non-zero multiplicity not statically proven a bounded non-negative send). -/
def circuitRomWidth? (c : CircuitView) : Option Nat :=
  match circuitMemsegWidth? c with
  | some w => some w
  | none =>
    if c.preprocessedHeight != 0 || c.lookups.isEmpty then none
    else Id.run do
      let affs := computeAffines c.nodes false
      let mut baOpt : Option BoolAnalysis := none
      let mut gCache : Std.HashMap.Raw Nat BoolAnalysis := rawMapEmpty
      let mut romWidth : Option Nat := none
      for lk in c.lookups do
        if lk.args.size < 3 then return none
        let ch := (affs[lk.args[0]!]?.join).bind Affine.asConst?
        let wOpt := (affs[lk.args[1]!]?.join).bind Affine.asConst?
        if ch != some ROM_CHANNEL then return none
        let some wVal := wOpt | return none
        if wVal + 3 != lk.args.size then return none
        let mConst := (affs[lk.multiplicity]?.join).bind Affine.asConst?
        if mConst == some 0 || mConst == some 1 then return none
        if (negMainCurCol? c.nodes lk.multiplicity).isNone then
          let ba ← match baOpt with
            | some ba => pure ba
            | none =>
              let built := BoolAnalysis.build c.nodes c.zeros affs
              baOpt := some built
              pure built
          let (boundOpt, gc') := ba.provenNonnegUpperBound? c.nodes c.zeros lk.multiplicity affs gCache
          gCache := gc'
          if boundOpt.isSome then return none
        match romWidth with
        | none => romWidth := some wVal
        | some prev => if prev != wVal then return none
      return romWidth

/-- True iff a non-canonical-`<ROM:w>` circuit (`circuitMemsegWidth? c = none`) emits any
non-zero-multiplicity lookup with explicit `args[0] = MEMSEG (16)` or empty `args`
(unconditionally forbidden on EVERY system, 1-shard or multi-shard; exact mirror of
`batch.rs::circuit_has_explicit_forbidden_memseg`). -/
def circuitHasExplicitForbiddenMemseg (c : CircuitView) : Bool :=
  if (circuitMemsegWidth? c).isSome then false
  else if c.lookups.isEmpty then false
  else Id.run do
    let affs := computeAffines c.nodes false
    for lk in c.lookups do
      let mConst := (affs[lk.multiplicity]?.join).bind Affine.asConst?
      if mConst == some 0 then continue
      if lk.args.isEmpty then return true
      let chConst := (affs[lk.args[0]!]?.join).bind Affine.asConst?
      if chConst == some MEMSEG_CHANNEL then return true
    return false

/-- True iff a non-canonical-`<ROM:w>` circuit (`circuitMemsegWidth? c = none`) emits any
non-zero-multiplicity lookup that can hit `MEMSEG = 16` (explicit `Const(16)`, empty `args`,
or a dynamic `args[0]` not statically proven `< 16`). Exact mirror of
`batch.rs::circuit_has_forbidden_memseg`. -/
def circuitHasForbiddenMemseg (c : CircuitView) : Bool :=
  if (circuitMemsegWidth? c).isSome then false
  else if c.lookups.isEmpty then false
  else Id.run do
    let affs := computeAffines c.nodes false
    let mut baOpt : Option BoolAnalysis := none
    let mut gCache : Std.HashMap.Raw Nat BoolAnalysis := rawMapEmpty
    for lk in c.lookups do
      let mConst := (affs[lk.multiplicity]?.join).bind Affine.asConst?
      if mConst == some 0 then continue
      if lk.args.isEmpty then return true
      let chId := lk.args[0]!
      let chAff := affs[chId]?.join
      if let some chVal := chAff.bind Affine.asConst? then
        if chVal == MEMSEG_CHANNEL then return true
        else continue
      let ba ← match baOpt with
        | some ba => pure ba
        | none =>
          let built := BoolAnalysis.build c.nodes c.zeros affs
          baOpt := some built
          pure built
      if let some ca := chAff then
        if ba.isProvenBoolAff ca then continue
      let (boundOpt, gc') := ba.provenNonnegUpperBound? c.nodes c.zeros chId affs gCache
      gCache := gc'
      match boundOpt with
      | some ub => if ub < MEMSEG_CHANNEL then continue else return true
      | none => return true
    return false

/-- True iff `circuits` contains a forbidden non-canonical `MEMSEG = 16` lookup:
either ANY non-canonical circuit emits an explicit `Const(16)` lookup, OR the system contains
a canonical `<ROM:w>` circuit AND any non-canonical circuit emits a non-zero-mult lookup whose
dynamic `args[0]` is not statically proven `< 16` (exact 1-for-1 mirror of
`batch.rs::has_forbidden_memseg`, closing Finding 58 V1 + Finding 59 V3b). -/
def systemHasForbiddenMemseg (circuits : Array CircuitView) : Bool :=
  if circuits.any (fun c => (circuitMemsegWidth? c).isSome) then
    circuits.any circuitHasForbiddenMemseg
  else
    circuits.any circuitHasExplicitForbiddenMemseg

/-- True iff `c` carries an unsegmented ROM / witness-valued preprocessed lookup, a forbidden
non-canonical `MEMSEG = 16` lookup, or per-row `ROM` send multiplicities summing past
`MAX_ROW_SEND_SUM = 2^24` (exact 1-for-1 mirror of
`crates/aiur/src/trace/stark/batch.rs::circuit_has_unsegmented_rom_pull`). -/
def circuitHasUnsegmentedRomPull (c : CircuitView) : Bool :=
  if (circuitMemsegWidth? c).isSome then false
  else if circuitHasPrepMainArgLookup c then true
  else if circuitHasForbiddenMemseg c then true
  else if c.lookups.isEmpty then false
  else Id.run do
    let affs := computeAffines c.nodes false
    let mut baOpt : Option BoolAnalysis := none
    let mut gCache : Std.HashMap.Raw Nat BoolAnalysis := rawMapEmpty
    let mut romRowSendSum : Nat := 0
    for lk in c.lookups do
      if lk.args.isEmpty then return true
      let mConst := (affs[lk.multiplicity]?.join).bind Affine.asConst?
      if mConst == some 0 then continue
      let chAff := affs[lk.args[0]!]?.join
      let chConst := chAff.bind Affine.asConst?
      if let some chVal := chConst then
        if chVal != ROM_CHANNEL then continue
      if mConst == some 1 then
        romRowSendSum := romRowSendSum + 1
        if romRowSendSum > MAX_ROW_SEND_SUM then return true
        continue
      let ba ← match baOpt with
        | some ba => pure ba
        | none =>
          let built := BoolAnalysis.build c.nodes c.zeros affs
          baOpt := some built
          pure built
      let chIsBool := match chAff with
        | some ca => ba.isProvenBoolAff ca
        | none => false
      -- Honest function-group receive lookups have `args[0] = Σ sel_i ∈ {0, 1}`,
      -- which can never equal `ROM = 2`.
      if chConst.isNone && chIsBool then continue
      let (boundOpt, gc') := ba.provenNonnegUpperBound? c.nodes c.zeros lk.multiplicity affs gCache
      gCache := gc'
      match boundOpt with
      | some ub =>
        romRowSendSum := romRowSendSum + ub
        if romRowSendSum > MAX_ROW_SEND_SUM then return true
      | none => return true
    return false

/-- True iff any circuit in `circuits` carries an unsegmented ROM / witness-valued preprocessed lookup. -/
def systemHasUnsegmentedRom (circuits : Array CircuitView) : Bool :=
  circuits.any circuitHasUnsegmentedRomPull

/-- Collect all distinct canonical `MEMSEG = 16` ROM payload widths declared by `circuits`. -/
def romWidthsOfCircuits (circuits : Array CircuitView) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for c in circuits do
    if let some w := circuitMemsegWidth? c then
      if !out.contains w then
        out := out.push w
  return out

/-- Logical entry weight per row of `c` for `MAX_BATCH_ROWS` / `row_cap` accounting
(single canonical Lean implementation, exact 1-for-1 mirror of
`crates/aiur/src/trace/stark/batch.rs::circuit_row_weight`):
- conservatively counts every lookup whose multiplicity is NOT `Const(0)` and NOT a statically
  proven non-negative send within the per-row `MAX_ROW_SEND_SUM = 2^24` budget, and whose channel
  tag `args[0]` is NOT a constant outside `{CALL, ROM}` (covering `CALL = 1`, `ROM = 2`, and
  dynamic channel tags, including multi-lane preprocessed `CALL` circuits);
- `≥ K = romLanes w` for vectorized `<ROM:w>` circuits (canonical segmented or unsegmented). -/
def circuitLanePullWeight (c : CircuitView) : Nat :=
  let (lanePulls, rowSendSum) : Nat × Nat := Id.run do
    let affs := computeAffines c.nodes false
    let mut baOpt : Option BoolAnalysis := none
    let mut gCache : Std.HashMap.Raw Nat BoolAnalysis := rawMapEmpty
    let mut count : Nat := 0
    let mut sendSum : Nat := 0
    for lk in c.lookups do
      let mConst := (affs[lk.multiplicity]?.join).bind Affine.asConst?
      if mConst == some 0 then continue
      let chConst := (lk.args[0]?.bind fun id => affs[id]?.join).bind Affine.asConst?
      if let some tag := chConst then
        if tag != CALL_CHANNEL && tag != ROM_CHANNEL then continue
      if mConst == some 1 then
        sendSum := sendSum + 1
        continue
      if (negMainCurCol? c.nodes lk.multiplicity).isSome then
        count := count + 1
      else
        let ba ← match baOpt with
          | some ba => pure ba
          | none =>
            let built := BoolAnalysis.build c.nodes c.zeros affs
            baOpt := some built
            pure built
        let (boundOpt, gc') := ba.provenNonnegUpperBound? c.nodes c.zeros lk.multiplicity affs gCache
        gCache := gc'
        match boundOpt with
        | some ub =>
          sendSum := sendSum + ub
        | none =>
          count := count + 1
    return (count, sendSum)
  let overflowWeight :=
    if rowSendSum > MAX_ROW_SEND_SUM then
      (rowSendSum + MAX_ROW_SEND_SUM - 1) / MAX_ROW_SEND_SUM
    else 0
  max (lanePulls + overflowWeight) 1

theorem one_le_circuitLanePullWeight (c : CircuitView) : 1 ≤ circuitLanePullWeight c := by
  unfold circuitLanePullWeight
  exact Nat.le_max_right _ 1

def circuitRowWeight (c : CircuitView) : Nat :=
  let wFn := circuitLanePullWeight c
  match circuitRomWidth? c with
  | some w =>
    let k := romLanes w
    let expectedLookups := if (circuitMemsegWidth? c).isSome then k + 2 else k
    if decide (k > 1) && (c.lookups.size == expectedLookups) &&
        (c.mainWidth == 1 + k * (w + 2)) then
      max k wFn
    else wFn
  | none => wFn

/-- Finding 61 Vector 1 & Finding 62 defense-in-depth for external `--dynamic-vk` admission
(exact 1-for-1 mirror of `batch.rs::circuit_has_dynamic_vk_unsafe_weight`):
returns `true` iff `c` carries any `CALL`/`ROM`/dynamic/inert-`MEMSEG` lookup shape whose
true logical row weight exceeds or could hijack the legacy syntactic in-circuit
`StarkVerifier` weight (before Stage 2 upgrades in-circuit `circuit_row_weight`):
1. `preprocessedHeight > 0`: reject witness-valued preprocessed tables with `wt > 1`, OR
   any preprocessed circuit with `wt > 16` or `(preprocessedHeight > 65536 && wt > 1)`
   (allowing honest read-only fixed tables like `<table:byte_inputs>` `ph=256, wt=2` and
   `<table:pair_inputs>` `ph=65536, wt=7`, while blocking oversized/witness-valued spoofs);
2. canonical segmented `<ROM:w>` circuits must use literal `Node.const` for `args[0]` and
   `args[1]` (blocking Finding 62 Vector 1C `Add(Const 0, Const 16)`/`Add(Const 0, Const 2)`);
3. non-canonical circuits must not carry any lookup (even `mConst == some 0`) with
   `args.size == 3` and literal `args[0] == Node.const 16` (blocking Finding 62 Vector 1D);
4. `rowSendSum > MAX_ROW_SEND_SUM` (`2^24`);
5. any `negMainCurCol?` pull on `CALL`/`ROM`/dynamic must have literal `Node.const` `args[0]`
   (`CALL` or `ROM`) and total `negPulls ≤ 16` (blocking Finding 62 Vectors 1A & 1B);
6. any non-zero, non-`Const(1)`, non-literal-`Neg(Var(Main, Cur, _))`, unproven multiplicity
   on `CALL`/`ROM`/dynamic (e.g. `Sub(0, Var)` or `Mul(p-1, Var)`). -/
def circuitHasDynamicVkUnsafeWeight (c : CircuitView) : Bool := Id.run do
  let litConst (id : Nat) : Option Nat :=
    match c.nodes[id]? with
    | some (.const v) => some v
    | _ => none
  let isCanonRom := (circuitMemsegWidth? c).isSome
  if isCanonRom then
    for lk in c.lookups do
      if (lk.args[0]?.bind litConst).isNone || (lk.args[1]?.bind litConst).isNone then
        return true
  if c.preprocessedHeight > 0 then
    let wt := circuitRowWeight c
    if circuitHasPrepMainArgLookup c && wt > 1 then
      return true
    if wt > 16 || (c.preprocessedHeight > 65536 && wt > 1) then
      return true
  let affs := computeAffines c.nodes false
  let mut baOpt : Option BoolAnalysis := none
  let mut gCache : Std.HashMap.Raw Nat BoolAnalysis := rawMapEmpty
  let mut rowSendSum : Nat := 0
  let mut negPulls : Nat := 0
  let mut dynBoolNegPulls : Nat := 0
  let wt := circuitRowWeight c
  for lk in c.lookups do
    if !isCanonRom && lk.args.size == 3 && (lk.args[0]?.bind litConst) == some MEMSEG_CHANNEL then
      return true
    let mConst := (affs[lk.multiplicity]?.join).bind Affine.asConst?
    if mConst == some 0 then continue
    let chConst := (lk.args[0]?.bind fun id => affs[id]?.join).bind Affine.asConst?
    if let some tag := chConst then
      if tag != CALL_CHANNEL && tag != ROM_CHANNEL then continue
    if mConst == some 1 then
      rowSendSum := rowSendSum + 1
      if rowSendSum > MAX_ROW_SEND_SUM then return true
      continue
    if (negMainCurCol? c.nodes lk.multiplicity).isSome then
      match lk.args[0]?.bind litConst with
      | some tag =>
        if tag != CALL_CHANNEL && tag != ROM_CHANNEL then return true
        negPulls := negPulls + 1
        if !isCanonRom && negPulls > 16 then return true
        continue
      | none =>
        -- Honest grouped chips use a single boolean `sel` (`chConst = none`) receive pull with
        -- `wt = 1`, which matches legacy in-circuit `wt = 1` with zero undercount. Reject any
        -- non-literal constant (`Add(0, 1)`), any second dynamic pull, or any circuit with `wt > 1`.
        if chConst.isNone && dynBoolNegPulls == 0 && wt == 1 then
          dynBoolNegPulls := 1
          continue
        return true
    let ba ← match baOpt with
      | some ba => pure ba
      | none =>
        let built := BoolAnalysis.build c.nodes c.zeros affs
        baOpt := some built
        pure built
    let (boundOpt, gc') := ba.provenNonnegUpperBound? c.nodes c.zeros lk.multiplicity affs gCache
    gCache := gc'
    match boundOpt with
    | some ub =>
      rowSendSum := rowSendSum + ub
      if rowSendSum > MAX_ROW_SEND_SUM then return true
    | none => return true
  return false

/-- True iff any circuit in `circuits` has an unsafe external dynamic VK weight shape
(Finding 61 Vector 1). -/
def systemHasDynamicVkUnsafeWeight (circuits : Array CircuitView) : Bool :=
  circuits.any circuitHasDynamicVkUnsafeWeight

/-! ## 6. Canonical `KeyAdmitted` & `PreambleAdmitted` Predicates -/

/-- Canonical single-source key admission record summarizing the structural, security-floor,
and CertiFRI admissibility obligations checked by all host verifiers. -/
structure KeyAdmissionSummary where
  stage1Pinning : Bool
  securityFloorOk : Bool
  vkDigestOk : Bool
  preprocessedTrailerOk : Bool
  constraintsPlainOk : Bool
  lookupsPlainOk : Bool
  mainWidthOk : Bool
  systemAdmissibleOk : Bool
  pinningBudgetOk : Bool
  circuits : Array CircuitView
  deriving Repr

/-- **Canonical Single-Source Key Admission Predicate (`KeyAdmitted`)**: a Protocol `v6`
key is admitted iff stage-1 pinning, security floor, `vk_digest`, preprocessed trailer,
`constraintsPlainOk`, `lookupsPlainOk`, `mainWidthOk`, `System.admissible`, and
`Admissible.pinningOk` all hold. -/
def KeyAdmitted (k : KeyAdmissionSummary) : Bool :=
  k.stage1Pinning && k.securityFloorOk && k.vkDigestOk && k.preprocessedTrailerOk &&
  k.constraintsPlainOk && k.lookupsPlainOk && k.mainWidthOk &&
  k.systemAdmissibleOk && k.pinningBudgetOk && !systemHasForbiddenMemseg k.circuits

/-- **Canonical External Dynamic VK Admission (`ExternalDynamicKeyAdmitted`)**: `KeyAdmitted`
plus absence of any unsegmented ROM / witness-valued fixed-address circuit AND absence of
any unsafe external dynamic VK weight shape (Finding 61 Vector 1, required for multi-shard
Shape-17 `aggr_dynamic_link`). -/
def ExternalDynamicKeyAdmitted (k : KeyAdmissionSummary) : Bool :=
  KeyAdmitted k && !systemHasUnsegmentedRom k.circuits && !systemHasDynamicVkUnsafeWeight k.circuits

/-- Canonical single-source batch preamble admission record. -/
structure PreambleAdmissionSummary where
  shards : Nat
  rowCap : Nat
  weightedRows : Nat
  closurePairsOk : Bool
  numClosurePairs : Nat
  closureWidthsInKey : Bool
  maxLogDegreeCap : Option Nat
  deriving Repr

/-- **Canonical Single-Source Preamble Admission Predicate (`PreambleAdmitted`)**:
- `KeyAdmitted key`
- `shards > 0`
- `rowCap ≤ MAX_BATCH_ROWS` and `weightedRows ≤ rowCap`
- `closurePairsOk`, `numClosurePairs ≤ shards * (romWidthsOfCircuits key.circuits).size`,
  `closureWidthsInKey`
- Unsegmented-ROM single-shard restriction: `systemHasUnsegmentedRom key.circuits → shards = 1`
- Optional QROM preprocessed height cap (`∀ c ∈ key.circuits, c.preprocessedHeight ≤ 2^cap`). -/
def PreambleAdmitted (k : KeyAdmissionSummary) (p : PreambleAdmissionSummary) : Bool :=
  let widths := romWidthsOfCircuits k.circuits
  let prepCapOk := match p.maxLogDegreeCap with
    | none => true
    | some cap => k.circuits.all fun c => c.preprocessedHeight ≤ 2 ^ cap
  KeyAdmitted k &&
  decide (0 < p.shards) &&
  decide (p.rowCap ≤ MAX_BATCH_ROWS) &&
  decide (p.weightedRows ≤ p.rowCap) &&
  p.closurePairsOk &&
  decide (p.numClosurePairs ≤ p.shards * widths.size) &&
  p.closureWidthsInKey &&
  (!systemHasUnsegmentedRom k.circuits || p.shards == 1) &&
  prepCapOk

/-! ## 7. Algebraic & Structural Soundness Theorems -/

/-- Evaluate an `Affine` expression over Goldilocks `p` given `(cur, next)` column assignments. -/
def evalAffine (cur next : Nat → Nat) (a : Affine) : Nat :=
  (a.terms.foldl (init := a.c) fun acc (k, coeff) =>
    let v := if k % 2 == 0 then cur (k / 2) else next (k / 2)
    acc + coeff * v) % GOLDILOCKS_P_NAT

theorem evalAffine_constant (cur next : Nat → Nat) (c : Nat) :
    evalAffine cur next (Affine.constant c) = c % GOLDILOCKS_P_NAT := by
  simp [evalAffine, Affine.constant, gfMod]

theorem evalAffine_mainCur (cur next : Nat → Nat) (col : Nat) :
    evalAffine cur next (Affine.mainCur col) = cur col % GOLDILOCKS_P_NAT := by
  simp [evalAffine, Affine.mainCur]

theorem evalAffine_mainNext (cur next : Nat → Nat) (col : Nat) :
    evalAffine cur next (Affine.mainNext col) = next col % GOLDILOCKS_P_NAT := by
  have hdiv : (2 * col + 1) / 2 = col := by omega
  simp [evalAffine, Affine.mainNext, Nat.mul_add_mod_self_left, hdiv]

/-- Goldilocks `p = 2^64 - 2^32 + 1` is strictly greater than `2`. -/
theorem goldilocks_p_gt_two : 2 < GOLDILOCKS_P_NAT := by decide

/-- `#437` anti-wraparound bound (addition): two bounded non-negative send multiplicities
`≤ MAX_NONNEG_SEND_BOUND = 2^30` can NEVER wrap modulo Goldilocks `p`. -/
theorem nonneg_add_no_wrap {m1 m2 : Nat}
    (h1 : m1 ≤ MAX_NONNEG_SEND_BOUND) (h2 : m2 ≤ MAX_NONNEG_SEND_BOUND) :
    m1 + m2 < GOLDILOCKS_P_NAT := by
  have hbound : 2 * MAX_NONNEG_SEND_BOUND < GOLDILOCKS_P_NAT := by decide
  omega

/-- `#437` / Beta-31 anti-wraparound bound (multiplication): the product of two bounded
non-negative send multiplicities `≤ MAX_NONNEG_SEND_BOUND = 2^24` is `≤ 2^48 < p`, so it can
NEVER wrap modulo Goldilocks `p` to a negative pull (`p - count`). -/
theorem nonneg_mul_no_wrap {m1 m2 : Nat}
    (h1 : m1 ≤ MAX_NONNEG_SEND_BOUND) (h2 : m2 ≤ MAX_NONNEG_SEND_BOUND) :
    m1 * m2 < GOLDILOCKS_P_NAT := by
  have hsq : MAX_NONNEG_SEND_BOUND * MAX_NONNEG_SEND_BOUND < GOLDILOCKS_P_NAT := by decide
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h1 h2) hsq

/-- Beta-31 Vector 2 cross-row / cross-lookup anti-wraparound bound: across ALL shards, circuits,
rows (`≤ MAX_BATCH_ROWS = 2^39`), and per-row send-bound sums (`≤ MAX_ROW_SEND_SUM = 2^24`), the
total positive multiplicity sum is `≤ 2^63 < 2^64 - 2^32 + 1 = GOLDILOCKS_P_NAT`, so cross-row /
cross-lookup Goldilocks wraparound to a forged negative pull (`p - count`) is mathematically
impossible. -/
theorem batch_send_sum_no_wrap {rows rowSum : Nat}
    (hr : rows ≤ MAX_BATCH_ROWS) (hs : rowSum ≤ MAX_ROW_SEND_SUM) :
    rows * rowSum < GOLDILOCKS_P_NAT := by
  have hprod : MAX_BATCH_ROWS * MAX_ROW_SEND_SUM < GOLDILOCKS_P_NAT := by decide
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hr hs) hprod

/-- Finding 59 Vector 1 weighted anti-wraparound theorem: when `rowSum` exceeds
`MAX_ROW_SEND_SUM` and `w ≥ ⌈rowSum / MAX_ROW_SEND_SUM⌉` (as enforced by `circuitRowWeight`),
any batch with `rows * w ≤ MAX_BATCH_ROWS` satisfies `rows * rowSum < GOLDILOCKS_P_NAT`. -/
theorem weighted_batch_send_sum_no_wrap {rows w rowSum : Nat}
    (hcap : rows * w ≤ MAX_BATCH_ROWS)
    (hw : rowSum ≤ w * MAX_ROW_SEND_SUM) :
    rows * rowSum < GOLDILOCKS_P_NAT := by
  have h1 : rows * rowSum ≤ (rows * w) * MAX_ROW_SEND_SUM := by
    calc rows * rowSum ≤ rows * (w * MAX_ROW_SEND_SUM) := Nat.mul_le_mul_left rows hw
    _ = (rows * w) * MAX_ROW_SEND_SUM := (Nat.mul_assoc rows w MAX_ROW_SEND_SUM).symm
  have h2 : (rows * w) * MAX_ROW_SEND_SUM < GOLDILOCKS_P_NAT :=
    batch_send_sum_no_wrap hcap (Nat.le_refl _)
  exact Nat.lt_of_le_of_lt h1 h2

/-- Disjoint boolean sum soundness: if `a, b ∈ {0, 1}` and `a * b ≡ 0 (mod p)`, then
`(a + b) % p ∈ {0, 1}`. -/
theorem disjoint_bool_add_bool {a b : Nat}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hprod : (a * b) % GOLDILOCKS_P_NAT = 0) :
    (a + b) % GOLDILOCKS_P_NAT = 0 ∨ (a + b) % GOLDILOCKS_P_NAT = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · left; decide
  · right; decide
  · right; decide
  · exfalso; revert hprod; decide

/-- Activated complement soundness: if `a, b ∈ {0, 1}` and `(1 - a) * b ≡ 0 (mod p)`, then
`(a - b) mod p ∈ {0, 1}` (and `b ≤ a`). -/
theorem activated_complement_bool {a b : Nat}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hprod : ((1 + GOLDILOCKS_P_NAT - a) * b) % GOLDILOCKS_P_NAT = 0) :
    (a + GOLDILOCKS_P_NAT - b) % GOLDILOCKS_P_NAT = 0 ∨
      (a + GOLDILOCKS_P_NAT - b) % GOLDILOCKS_P_NAT = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · left; decide
  · exfalso; revert hprod; decide
  · right; decide
  · left; decide

/-- Exhaustive boolean sum soundness (`BoolAnalysis` Rule 2c): if every term `x_j ∈ {0, 1}`
and `x_j * (S - 1) = 0` whenever `x_j = 1`, then the sum `S` satisfies `S ∈ {0, 1}`. -/
theorem exhaustive_bool_sum_bool {xs : List Nat}
    (hbool : ∀ x ∈ xs, x = 0 ∨ x = 1)
    (hexh : ∀ x ∈ xs, x = 1 → xs.sum = 1) :
    xs.sum = 0 ∨ xs.sum = 1 := by
  by_cases h1 : ∃ x ∈ xs, x = 1
  · rcases h1 with ⟨x, hmem, rfl⟩
    right; exact hexh 1 hmem rfl
  · left
    have hall0 : ∀ x ∈ xs, x = 0 := by
      intro x hmem
      rcases hbool x hmem with h0 | h1'
      · exact h0
      · exact False.elim (h1 ⟨x, hmem, h1'⟩)
    clear hbool hexh h1
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.sum_cons]
      have hy : y = 0 := hall0 y (by simp)
      have hys : ys.sum = 0 := ih (fun z hz => hall0 z (by simp [hz]))
      omega

/-! ### Primality of `GOLDILOCKS_P_NAT` (Mathlib-free Pocklington Certificate) & Step 0 Soundness -/

private def pow2Mod (b : Nat) : Nat → Nat → Nat
  | 0, m => b % m
  | k + 1, m =>
    let x := pow2Mod b k m
    (x * x) % m

private theorem pow2Mod_eq (b k m : Nat) : pow2Mod b k m = b ^ (2 ^ k) % m := by
  induction k with
  | zero => simp [pow2Mod]
  | succ k ih =>
    simp only [pow2Mod, ih, Nat.pow_succ, Nat.mul_two, Nat.pow_add]
    exact (Nat.mul_mod _ _ _).symm

private def pockB : Nat := 1753635133440165772

/-- Pocklington witness `pockB = 7^(2^32 - 1) mod p` satisfies `pow2Mod pockB 31 p = p - 1`. -/
private theorem goldilocks_pocklington_witness :
    pow2Mod pockB 31 GOLDILOCKS_P_NAT = GOLDILOCKS_P_MINUS_1 := by
  decide

private def IsPrimeNat (q : Nat) : Prop :=
  2 ≤ q ∧ ∀ d, d ∣ q → d = 1 ∨ d = q

private theorem exists_prime_dvd (n : Nat) (hn : 2 ≤ n) : ∃ q, IsPrimeNat q ∧ q ∣ n := by
  by_cases hcomp : ∃ d < n, 2 ≤ d ∧ d ∣ n
  · rcases hcomp with ⟨d, hdlt, hd2, hdn⟩
    rcases exists_prime_dvd d hd2 with ⟨q, hqp, hqd⟩
    exact ⟨q, hqp, Nat.dvd_trans hqd hdn⟩
  · refine ⟨n, ⟨hn, ?_⟩, Nat.dvd_refl n⟩
    intro d hdn
    have hdpos : 0 < d := by
      cases d with
      | zero =>
        rcases hdn with ⟨k, hk⟩
        simp at hk
        omega
      | succ _ => exact Nat.succ_pos _
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases h2 : d = n
      · exact Or.inr h2
      · exact False.elim (hcomp ⟨d, by omega, by omega, hdn⟩)
termination_by n

private theorem prime_coprime_of_not_dvd {q a : Nat} (hq : IsPrimeNat q) (h : ¬ q ∣ a) :
    Nat.gcd q a = 1 := by
  rcases hq.2 (Nat.gcd q a) (Nat.gcd_dvd_left q a) with h1 | hqeq
  · exact h1
  · exfalso
    apply h
    rw [← hqeq]
    exact Nat.gcd_dvd_right q a

private theorem coprime_dvd_mul_left {q a b : Nat} (hgcd : Nat.gcd q a = 1) (h : q ∣ a * b) :
    q ∣ b := by
  have h1 : q ∣ Nat.gcd (q * b) (a * b) := Nat.dvd_gcd (Nat.dvd_mul_right q b) h
  rwa [Nat.gcd_mul_right, hgcd, Nat.one_mul] at h1

private theorem prime_dvd_mul {q a b : Nat} (hq : IsPrimeNat q) (h : q ∣ a * b) :
    q ∣ a ∨ q ∣ b := by
  by_cases ha : q ∣ a
  · exact Or.inl ha
  · exact Or.inr (coprime_dvd_mul_left (prime_coprime_of_not_dvd hq ha) h)

private def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

private theorem chooseNat_self : ∀ n, chooseNat n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ m k, m < k → chooseNat m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
      | succ m ih =>
        intro k hk
        cases k with
        | zero => omega
        | succ k =>
          simp only [chooseNat, ih k (by omega), ih (k + 1) (by omega)]
    simp only [chooseNat, chooseNat_self n, hgt n (n + 1) (by omega)]

private theorem succ_mul_chooseNat : ∀ n k, (k + 1) * chooseNat (n + 1) (k + 1) = (n + 1) * chooseNat n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ k => simp [chooseNat]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      simp only [chooseNat]
      have h0 := ih 0
      simp only [chooseNat, Nat.mul_one] at h0
      omega
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have hstep : (k + 2) * chooseNat (n + 2) (k + 2) =
          (k + 1) * chooseNat (n + 1) (k + 1) + chooseNat (n + 1) (k + 1) +
            (k + 2) * chooseNat (n + 1) (k + 2) := by
        simp only [chooseNat]
        rw [Nat.mul_add, Nat.add_mul (k + 1) 1]
        simp [Nat.one_mul]
      rw [hstep, h1, h2]
      have hrhs : (n + 1 + 1) * chooseNat (n + 1) (k + 1) =
          (n + 1) * chooseNat n k + chooseNat (n + 1) (k + 1) + (n + 1) * chooseNat n (k + 1) := by
        have hch : (n + 1) * chooseNat (n + 1) (k + 1) =
            (n + 1) * chooseNat n k + (n + 1) * chooseNat n (k + 1) := by
          change (n + 1) * (chooseNat n k + chooseNat n (k + 1)) = _
          exact Nat.mul_add (n + 1) (chooseNat n k) (chooseNat n (k + 1))
        rw [Nat.add_mul (n + 1) 1, Nat.one_mul, hch]
        omega
      omega

private theorem prime_dvd_chooseNat {q k : Nat} (hq : IsPrimeNat q)
    (hk0 : 0 < k) (hkq : k < q) : q ∣ chooseNat q k := by
  cases q with
  | zero => exact absurd hq.1 (by omega)
  | succ q' =>
    cases k with
    | zero => omega
    | succ k' =>
      have hmul : (k' + 1) * chooseNat (q' + 1) (k' + 1) = (q' + 1) * chooseNat q' k' :=
        succ_mul_chooseNat q' k'
      have hdvd : (q' + 1) ∣ (k' + 1) * chooseNat (q' + 1) (k' + 1) := ⟨chooseNat q' k', hmul⟩
      rcases prime_dvd_mul hq hdvd with hdivk | hdivc
      · have hle := Nat.le_of_dvd hk0 hdivk
        omega
      · exact hdivc

private def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumUpTo f n + f n

private theorem sumUpTo_add (f g : Nat → Nat) : ∀ n,
    sumUpTo (fun k => f k + g k) n = sumUpTo f n + sumUpTo g n
  | 0 => rfl
  | n + 1 => by
    simp only [sumUpTo, sumUpTo_add f g n]
    omega

private theorem sumUpTo_mul_right (f : Nat → Nat) (c : Nat) : ∀ n,
    sumUpTo f n * c = sumUpTo (fun k => f k * c) n
  | 0 => by simp [sumUpTo]
  | n + 1 => by
    simp only [sumUpTo, Nat.add_mul, sumUpTo_mul_right f c n]

private theorem sumUpTo_succ_shift (f : Nat → Nat) : ∀ n,
    sumUpTo f (n + 1) = f 0 + sumUpTo (fun k => f (k + 1)) n
  | 0 => by simp [sumUpTo]
  | n + 1 => by
    change sumUpTo f (n + 1) + f (n + 1) = f 0 + (sumUpTo (fun k => f (k + 1)) n + f (n + 1))
    rw [sumUpTo_succ_shift f n]
    omega

private theorem binom_expand (x : Nat) : ∀ n,
    (x + 1) ^ n = sumUpTo (fun k => chooseNat n k * x ^ k) (n + 1)
  | 0 => by simp [sumUpTo, chooseNat]
  | n + 1 => by
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, binom_expand x n, sumUpTo_mul_right]
    have hmul : sumUpTo (fun k => chooseNat n k * x ^ k * x) (n + 1) =
        sumUpTo (fun k => chooseNat n k * x ^ (k + 1)) n + chooseNat n n * x ^ (n + 1) := by
      simp only [sumUpTo, Nat.mul_assoc, ← Nat.pow_succ]
    have hshift : sumUpTo (fun k => chooseNat n k * x ^ k) (n + 1) =
        chooseNat n 0 * x ^ 0 + sumUpTo (fun k => chooseNat n (k + 1) * x ^ (k + 1)) n :=
      sumUpTo_succ_shift (fun k => chooseNat n k * x ^ k) n
    have hrhs1 : sumUpTo (fun k => chooseNat (n + 1) k * x ^ k) (n + 2) =
        sumUpTo (fun k => chooseNat (n + 1) k * x ^ k) (n + 1) +
          chooseNat (n + 1) (n + 1) * x ^ (n + 1) := rfl
    have hrhs2 : sumUpTo (fun k => chooseNat (n + 1) k * x ^ k) (n + 1) =
        chooseNat (n + 1) 0 * x ^ 0 +
          sumUpTo (fun k => chooseNat (n + 1) (k + 1) * x ^ (k + 1)) n :=
      sumUpTo_succ_shift (fun k => chooseNat (n + 1) k * x ^ k) n
    have hmid : sumUpTo (fun k => chooseNat (n + 1) (k + 1) * x ^ (k + 1)) n =
        sumUpTo (fun k => chooseNat n k * x ^ (k + 1)) n +
          sumUpTo (fun k => chooseNat n (k + 1) * x ^ (k + 1)) n := by
      rw [← sumUpTo_add]
      congr 1
      funext k
      simp only [chooseNat, Nat.add_mul]
    rw [hmul, hshift, hrhs1, hrhs2, hmid, chooseNat_self n, chooseNat_self (n + 1)]
    simp only [chooseNat]
    omega

private theorem dvd_sumUpTo {q : Nat} {f : Nat → Nat} : ∀ n,
    (∀ k < n, q ∣ f k) → q ∣ sumUpTo f n
  | 0, _ => ⟨0, rfl⟩
  | n + 1, h => by
    simp only [sumUpTo]
    exact Nat.dvd_add (dvd_sumUpTo n (fun k hk => h k (by omega))) (h n (by omega))

private theorem pow_succ_mod_prime {q x : Nat} (hq : IsPrimeNat q) :
    (x + 1) ^ q % q = (x ^ q + 1) % q := by
  have hqpos : 0 < q := by have := hq.1; omega
  rw [binom_expand x q]
  have hsplit : sumUpTo (fun k => chooseNat q k * x ^ k) (q + 1) =
      sumUpTo (fun k => chooseNat q k * x ^ k) q + chooseNat q q * x ^ q := rfl
  rw [hsplit, chooseNat_self q, Nat.one_mul]
  cases q with
  | zero => omega
  | succ q' =>
    rw [sumUpTo_succ_shift]
    have h0 : chooseNat (q' + 1) 0 * x ^ 0 = 1 := by simp [chooseNat]
    rw [h0]
    have hmid : (q' + 1) ∣ sumUpTo (fun k => chooseNat (q' + 1) (k + 1) * x ^ (k + 1)) q' := by
      apply dvd_sumUpTo
      intro k hk
      exact Nat.dvd_mul_right_of_dvd (prime_dvd_chooseNat hq (by omega) (by omega)) _
    rcases hmid with ⟨m, hm⟩
    rw [hm]
    have heq : 1 + (q' + 1) * m + x ^ (q' + 1) = (x ^ (q' + 1) + 1) + (q' + 1) * m := by omega
    rw [heq, Nat.add_mul_mod_self_left]

private theorem fermat_pow_mod_prime {q a : Nat} (hq : IsPrimeNat q) :
    a ^ q % q = a % q := by
  induction a with
  | zero =>
    have hqne : q ≠ 0 := by have := hq.1; omega
    simp [Nat.zero_pow (Nat.pos_of_ne_zero hqne)]
  | succ a ih =>
    rw [pow_succ_mod_prime hq, Nat.add_mod, ih, ← Nat.add_mod]

private theorem fermat_little {q a : Nat} (hq : IsPrimeNat q) (ha : ¬ q ∣ a) :
    a ^ (q - 1) % q = 1 := by
  have hq2 : 2 ≤ q := hq.1
  have hapos : 0 < a := by
    cases a with
    | zero => exact absurd ⟨0, rfl⟩ ha
    | succ _ => exact Nat.succ_pos _
  have hpowpos : 0 < a ^ (q - 1) := Nat.pow_pos hapos
  have hsplit : a ^ q = a * a ^ (q - 1) := by
    have hqeq : q = (q - 1) + 1 := by omega
    have h1 : a ^ ((q - 1) + 1) = a * a ^ (q - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [← hqeq] at h1
    exact h1
  have hmod : (a * a ^ (q - 1)) % q = a % q := by
    rw [← hsplit]
    exact fermat_pow_mod_prime hq
  have hdvd : q ∣ a * (a ^ (q - 1) - 1) := by
    have hsub : a * (a ^ (q - 1) - 1) + a = a * a ^ (q - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hle : a ≤ a * a ^ (q - 1) := Nat.le_mul_of_pos_right a hpowpos
      omega
    rw [Nat.dvd_iff_mod_eq_zero]
    have h1 : (a * (a ^ (q - 1) - 1) + a) % q = a % q := by rw [hsub]; exact hmod
    have h2 : (a * (a ^ (q - 1) - 1) % q + a % q) % q = a % q := by
      rw [← Nat.add_mod]; exact h1
    have hlt1 : a * (a ^ (q - 1) - 1) % q < q := Nat.mod_lt _ (by omega)
    have hlt2 : a % q < q := Nat.mod_lt _ (by omega)
    by_cases hsum : a * (a ^ (q - 1) - 1) % q + a % q < q
    · rw [Nat.mod_eq_of_lt hsum] at h2
      omega
    · have hmodsub : (a * (a ^ (q - 1) - 1) % q + a % q) % q =
          a * (a ^ (q - 1) - 1) % q + a % q - q := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmodsub] at h2
      omega
  rcases prime_dvd_mul hq hdvd with hda | hdp
  · exact absurd hda ha
  · rcases hdp with ⟨k, hk⟩
    have heq : a ^ (q - 1) = q * k + 1 := by omega
    rw [heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem pow_mul_mod_eq_one {b q m k : Nat} (hq : 1 < q) (hm : b ^ m % q = 1) :
    b ^ (m * k) % q = 1 := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hq]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hm, Nat.mul_one, Nat.mod_eq_of_lt hq]

private theorem pow_mod_gcd {b q : Nat} (hq : 1 < q) :
    (m n : Nat) → b ^ m % q = 1 → b ^ n % q = 1 → b ^ (Nat.gcd m n) % q = 1
  | 0, n, _, hn => by simpa using hn
  | m' + 1, n, hm, hn => by
    have hpos : 0 < m' + 1 := Nat.succ_pos m'
    have hrem : b ^ (n % (m' + 1)) % q = 1 := by
      have hdiv : n = (m' + 1) * (n / (m' + 1)) + n % (m' + 1) := (Nat.div_add_mod n (m' + 1)).symm
      have h1 : b ^ ((m' + 1) * (n / (m' + 1)) + n % (m' + 1)) % q =
          (b ^ ((m' + 1) * (n / (m' + 1))) % q * (b ^ (n % (m' + 1)) % q)) % q := by
        rw [Nat.pow_add, Nat.mul_mod]
      rw [← hdiv, hn, pow_mul_mod_eq_one hq hm, Nat.one_mul, Nat.mod_mod] at h1
      exact h1.symm
    rw [Nat.gcd_rec]
    exact pow_mod_gcd hq (n % (m' + 1)) (m' + 1) hrem hm
termination_by m _ _ _ => m
decreasing_by exact Nat.mod_lt n (Nat.succ_pos m')

private theorem dvd_two_pow_cases : ∀ k g, g ∣ 2 ^ (k + 1) → g = 2 ^ (k + 1) ∨ g ∣ 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro g hg
    have hpos : 0 < g := by
      cases g with
      | zero => rcases hg with ⟨c, hc⟩; simp at hc
      | succ _ => exact Nat.succ_pos _
    have hle : g ≤ 2 := Nat.le_of_dvd (by decide) hg
    by_cases h2 : g = 2
    · exact Or.inl h2
    · right
      have h1 : g = 1 := by omega
      subst h1
      exact Nat.one_dvd _
  | succ k ih =>
    intro g hg
    have h2prime : IsPrimeNat 2 := by
      refine ⟨Nat.le_refl 2, fun d hd => ?_⟩
      have hdpos : 0 < d := by
        cases d with
        | zero => rcases hd with ⟨c, hc⟩; simp at hc
        | succ _ => exact Nat.succ_pos _
      have hdle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
      omega
    by_cases h2g : 2 ∣ g
    · rcases h2g with ⟨g', rfl⟩
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at hg
      have hg' : g' ∣ 2 ^ (k + 1) := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hg
      rcases ih g' hg' with rfl | hdvd
      · left; rw [hpow]
      · right
        have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow1]
        exact Nat.mul_dvd_mul_left 2 hdvd
    · right
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at hg
      have hcop : Nat.gcd g 2 = 1 := by
        rw [Nat.gcd_comm]
        exact prime_coprime_of_not_dvd h2prime h2g
      exact coprime_dvd_mul_left hcop hg

/-- Every prime divisor `q` of `GOLDILOCKS_P_NAT = 2^64 - 2^32 + 1` satisfies `2^(k+1) + 1 ≤ q`
when `b^(2^k) ≡ p - 1 (mod p)`. -/
private theorem goldilocks_prime_dvd_ge_aux (b k : Nat)
    (hbw : b ^ (2 ^ k) % GOLDILOCKS_P_NAT = GOLDILOCKS_P_MINUS_1)
    {q : Nat} (hq : IsPrimeNat q)
    (hdvd : q ∣ GOLDILOCKS_P_NAT) : 2 ^ (k + 1) + 1 ≤ q := by
  have hq2 : 2 ≤ q := hq.1
  have hqodd : q ≠ 2 := by
    intro h2
    subst h2
    rcases hdvd with ⟨m, hm⟩
    have hmod : GOLDILOCKS_P_NAT % 2 = 1 := by decide
    omega
  have hqgt2 : 2 < q := by omega
  have hp_dvd_add1 : GOLDILOCKS_P_NAT ∣ b ^ (2 ^ k) + 1 := by
    have hadd := Nat.add_mod (b ^ (2 ^ k)) 1 GOLDILOCKS_P_NAT
    rw [hbw] at hadd
    exact Nat.dvd_of_mod_eq_zero (hadd.trans (by decide))
  have hq_dvd_add1 : q ∣ b ^ (2 ^ k) + 1 := Nat.dvd_trans hdvd hp_dvd_add1
  have hnot1 : b ^ (2 ^ k) % q ≠ 1 := by
    intro heq
    have hq_dvd2 : q ∣ 2 := by
      have hadd := Nat.add_mod (b ^ (2 ^ k)) 1 q
      rw [heq, Nat.mod_eq_of_lt (by omega : 1 < q)] at hadd
      rw [Nat.dvd_iff_mod_eq_zero] at hq_dvd_add1 ⊢
      rw [← hadd]
      exact hq_dvd_add1
    have hle := Nat.le_of_dvd (by decide) hq_dvd2
    omega
  have hsq1 : b ^ (2 ^ (k + 1)) % q = 1 := by
    have hpow : b ^ (2 ^ (k + 1)) = b ^ (2 ^ k) * b ^ (2 ^ k) := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
    have hmodp : b ^ (2 ^ (k + 1)) % GOLDILOCKS_P_NAT = 1 := by
      have hmul := Nat.mul_mod (b ^ (2 ^ k)) (b ^ (2 ^ k)) GOLDILOCKS_P_NAT
      rw [← hpow, hbw] at hmul
      exact hmul.trans (by decide)
    rcases hdvd with ⟨m, hm⟩
    have h1 := Nat.div_add_mod (b ^ (2 ^ (k + 1))) GOLDILOCKS_P_NAT
    rw [hmodp, hm] at h1
    have h2 : b ^ (2 ^ (k + 1)) = q * (m * (b ^ (2 ^ (k + 1)) / (q * m))) + 1 := by
      rw [← Nat.mul_assoc]; exact h1.symm
    rw [h2, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hqnotb : ¬ q ∣ b := by
    intro hqb
    have hpow0 : q ∣ b ^ (2 ^ (k + 1)) := by
      have hpos : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
      have heq : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by omega
      rw [heq, Nat.pow_succ]
      exact Nat.dvd_mul_left_of_dvd hqb _
    rw [Nat.dvd_iff_mod_eq_zero] at hpow0
    rw [hsq1] at hpow0
    exact Nat.one_ne_zero hpow0
  have hflt : b ^ (q - 1) % q = 1 := fermat_little hq hqnotb
  have hgcd1 : b ^ (Nat.gcd (2 ^ (k + 1)) (q - 1)) % q = 1 :=
    pow_mod_gcd (by omega) (2 ^ (k + 1)) (q - 1) hsq1 hflt
  have hgdvd : Nat.gcd (2 ^ (k + 1)) (q - 1) ∣ 2 ^ (k + 1) := Nat.gcd_dvd_left _ _
  rcases dvd_two_pow_cases k (Nat.gcd (2 ^ (k + 1)) (q - 1)) hgdvd with heq | hdvd31
  · have h2k : 2 ^ (k + 1) ∣ q - 1 := by
      rw [← heq]
      exact Nat.gcd_dvd_right _ _
    have hle := Nat.le_of_dvd (by omega : 0 < q - 1) h2k
    omega
  · exfalso
    rcases hdvd31 with ⟨m, hm⟩
    have hk1 : b ^ (2 ^ k) % q = 1 := by
      rw [hm]
      exact pow_mul_mod_eq_one (by omega) hgcd1
    exact hnot1 hk1

private theorem goldilocks_prime_dvd_ge {q : Nat} (hq : IsPrimeNat q)
    (hdvd : q ∣ GOLDILOCKS_P_NAT) : 2 ^ 32 + 1 ≤ q :=
  goldilocks_prime_dvd_ge_aux pockB 31
    ((pow2Mod_eq pockB 31 GOLDILOCKS_P_NAT).symm.trans goldilocks_pocklington_witness) hq hdvd

/-- Goldilocks modulus `p = 2^64 - 2^32 + 1` is prime (Pocklington certificate, Mathlib-free). -/
private theorem goldilocks_p_isPrime : IsPrimeNat GOLDILOCKS_P_NAT := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hdpos : 0 < d := by
    cases d with
    | zero =>
      rcases hd with ⟨k, hk⟩
      simp [GOLDILOCKS_P_NAT] at hk
    | succ _ => exact Nat.succ_pos _
  have hdle : d ≤ GOLDILOCKS_P_NAT := Nat.le_of_dvd (by decide) hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases h2 : d = GOLDILOCKS_P_NAT
    · exact Or.inr h2
    · exfalso
      rcases hd with ⟨e, he⟩
      have hd2 : 2 ≤ d := by omega
      have he2 : 2 ≤ e := by
        cases e with
        | zero => simp [GOLDILOCKS_P_NAT] at he
        | succ e' =>
          cases e' with
          | zero => simp at he; omega
          | succ _ => omega
      rcases exists_prime_dvd d hd2 with ⟨q1, hq1p, hq1d⟩
      rcases exists_prime_dvd e he2 with ⟨q2, hq2p, hq2e⟩
      have hq1_ge : 2 ^ 32 + 1 ≤ q1 :=
        goldilocks_prime_dvd_ge hq1p (Nat.dvd_trans hq1d ⟨e, he⟩)
      have hq2_ge : 2 ^ 32 + 1 ≤ q2 :=
        goldilocks_prime_dvd_ge hq2p (Nat.dvd_trans hq2e ⟨d, by rw [Nat.mul_comm]; exact he⟩)
      have hq1le : q1 ≤ d := Nat.le_of_dvd (by omega) hq1d
      have hq2le : q2 ≤ e := Nat.le_of_dvd (by omega) hq2e
      have hprod : (2 ^ 32 + 1) * (2 ^ 32 + 1) ≤ GOLDILOCKS_P_NAT := by
        rw [he]
        exact Nat.mul_le_mul (Nat.le_trans hq1_ge hq1le) (Nat.le_trans hq2_ge hq2le)
      have hlt : GOLDILOCKS_P_NAT < (2 ^ 32 + 1) * (2 ^ 32 + 1) := by decide
      omega

/-- Goldilocks modulus `p = 2^64 - 2^32 + 1` is prime: `(a * b) % p = 0 → a % p = 0 ∨ b % p = 0`. -/
theorem goldilocks_p_dvd_mul {a b : Nat}
    (h : (a * b) % GOLDILOCKS_P_NAT = 0) :
    a % GOLDILOCKS_P_NAT = 0 ∨ b % GOLDILOCKS_P_NAT = 0 := by
  have hdvd : GOLDILOCKS_P_NAT ∣ a * b := Nat.dvd_of_mod_eq_zero h
  rcases prime_dvd_mul goldilocks_p_isPrime hdvd with ha | hb
  · exact Or.inl (Nat.mod_eq_zero_of_dvd ha)
  · exact Or.inr (Nat.mod_eq_zero_of_dvd hb)

private theorem bool_list_sum_le_length {xs : List Nat}
    (hbool : ∀ x ∈ xs, x = 0 ∨ x = 1) : xs.sum ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.sum_cons, List.length_cons]
    have hy : y ≤ 1 := by
      rcases hbool y (by simp) with rfl | rfl <;> omega
    have hys : ys.sum ≤ ys.length := ih (fun z hz => hbool z (by simp [hz]))
    omega

private theorem list_sum_eq_zero_forall {xs : List Nat} (hsum : xs.sum = 0) :
    ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [List.sum_cons] at hsum
    intro x hx
    cases hx with
    | head => omega
    | tail _ hmem => exact ih (by omega) x hmem

/-- Uniform-sign boolean linear zero soundness (`BoolAnalysis` Step 0, linear branch):
if `x_1, ..., x_m ∈ {0, 1}` with `m < GOLDILOCKS_P_NAT`, and `c * (x_1 + ... + x_m) ≡ 0 (mod p)`
with uniform sign `c ∈ {1, p - 1}`, then every `x_j = 0`. -/
theorem uniform_bool_sum_zero {xs : List Nat} {c : Nat}
    (hlen : xs.length < GOLDILOCKS_P_NAT)
    (hbool : ∀ x ∈ xs, x = 0 ∨ x = 1)
    (hc : c = 1 ∨ c = GOLDILOCKS_P_MINUS_1)
    (hzero : (c * xs.sum) % GOLDILOCKS_P_NAT = 0) :
    ∀ x ∈ xs, x = 0 := by
  have hsum_lt : xs.sum < GOLDILOCKS_P_NAT :=
    Nat.lt_of_le_of_lt (bool_list_sum_le_length hbool) hlen
  have hc_ne : c % GOLDILOCKS_P_NAT ≠ 0 := by
    rcases hc with rfl | rfl <;> decide
  rcases goldilocks_p_dvd_mul hzero with hcz | hsz
  · exact absurd hcz hc_ne
  · rw [Nat.mod_eq_of_lt hsum_lt] at hsz
    exact list_sum_eq_zero_forall hsz

/-- Self-annihilating boolean sum soundness (`BoolAnalysis` Step 0, quadratic branch):
if `x_1, ..., x_m ∈ {0, 1}` with `m < GOLDILOCKS_P_NAT`, and
`c * (x_1 + ... + x_m)^2 ≡ 0 (mod p)` with uniform sign `c ∈ {1, p - 1}`, then every `x_j = 0`. -/
theorem self_annihilating_bool_sum_zero {xs : List Nat} {c : Nat}
    (hlen : xs.length < GOLDILOCKS_P_NAT)
    (hbool : ∀ x ∈ xs, x = 0 ∨ x = 1)
    (hc : c = 1 ∨ c = GOLDILOCKS_P_MINUS_1)
    (hzero : (c * (xs.sum * xs.sum)) % GOLDILOCKS_P_NAT = 0) :
    ∀ x ∈ xs, x = 0 := by
  have hsum_lt : xs.sum < GOLDILOCKS_P_NAT :=
    Nat.lt_of_le_of_lt (bool_list_sum_le_length hbool) hlen
  have hc_ne : c % GOLDILOCKS_P_NAT ≠ 0 := by
    rcases hc with rfl | rfl <;> decide
  rcases goldilocks_p_dvd_mul hzero with hcz | hsqz
  · exact absurd hcz hc_ne
  · rcases goldilocks_p_dvd_mul hsqz with hsz | hsz <;>
    · rw [Nat.mod_eq_of_lt hsum_lt] at hsz
      exact list_sum_eq_zero_forall hsz

/-- Combined Step 0 soundness (`BoolAnalysis.buildInner` Step 0):
for booleans `x_1, ..., x_m ∈ {0, 1}` with `m < GOLDILOCKS_P_NAT` and uniform sign
`c ∈ {1, GOLDILOCKS_P_MINUS_1}`, either `±(x_1 + ... + x_m) ≡ 0 (mod p)` OR
`±(x_1 + ... + x_m)^2 ≡ 0 (mod p)` forces `∀ j, x_j = 0`. -/
theorem step0_bool_sum_zero_forcing {xs : List Nat} {c : Nat}
    (hlen : xs.length < GOLDILOCKS_P_NAT)
    (hbool : ∀ x ∈ xs, x = 0 ∨ x = 1)
    (hc : c = 1 ∨ c = GOLDILOCKS_P_MINUS_1)
    (hzero : (c * xs.sum) % GOLDILOCKS_P_NAT = 0 ∨
      (c * (xs.sum * xs.sum)) % GOLDILOCKS_P_NAT = 0) :
    ∀ x ∈ xs, x = 0 := by
  rcases hzero with hlin | hquad
  · exact uniform_bool_sum_zero hlen hbool hc hlin
  · exact self_annihilating_bool_sum_zero hlen hbool hc hquad

/-- `isPosMainCur? sa = some s` characterizes `sa = Affine.mainCur s` (coefficient `+1`, never `-1`). -/
theorem isPosMainCur?_eq_some {sa : Affine} {s : Nat} (h : isPosMainCur? sa = some s) :
    sa = Affine.mainCur s := by
  cases sa with
  | mk c terms =>
    cases terms with
    | mk l =>
      cases l with
      | nil => simp [isPosMainCur?] at h
      | cons hd tl =>
        cases tl with
        | cons _ _ => simp [isPosMainCur?] at h
        | nil =>
          cases hd with
          | mk k v =>
            unfold isPosMainCur? at h
            dsimp only at h
            have hsz : (Array.mk [(k, v)]).size = 1 := rfl
            have hget : (Array.mk [(k, v)])[0]! = (k, v) := rfl
            rw [hsz, hget] at h
            by_cases hc : c = 0
            · subst hc
              by_cases hmod : k % 2 = 0
              · by_cases hv : v = 1
                · subst hv
                  simp [hmod] at h
                  have hk : k = 2 * s := by omega
                  subst hk
                  rfl
                · simp [hmod, hv] at h
              · simp [hmod] at h
            · simp [hc] at h

/-- If `isPosMainCur? sa = some s`, then `evalAffine cur next sa = cur s % GOLDILOCKS_P_NAT`. -/
theorem evalAffine_of_isPosMainCur {cur next : Nat → Nat} {sa : Affine} {s : Nat}
    (h : isPosMainCur? sa = some s) :
    evalAffine cur next sa = cur s % GOLDILOCKS_P_NAT := by
  rw [isPosMainCur?_eq_some h, evalAffine_mainCur]

/-- Gated-factor non-negativity soundness (`BoolAnalysis` `.mul sel aff` rule):
if `s ∈ {0, 1}` and under `s = 1` we have `a % p ≤ m` (with `m ≤ MAX_NONNEG_SEND_BOUND`),
then `(s * a) % p ≤ m < GOLDILOCKS_P_NAT` (both `s = 0 ⇒ 0 ∈ [0, m]` and `s = 1 ⇒ a ∈ [0, m]`,
never wrapping modulo Goldilocks `p` to a negative pull). -/
theorem gated_mul_nonneg_bound {s a m : Nat}
    (hs : s = 0 ∨ s = 1)
    (hm : m ≤ MAX_NONNEG_SEND_BOUND)
    (h1 : s = 1 → a % GOLDILOCKS_P_NAT ≤ m) :
    (s * a) % GOLDILOCKS_P_NAT ≤ m ∧ (s * a) % GOLDILOCKS_P_NAT < GOLDILOCKS_P_NAT := by
  have hmp : m < GOLDILOCKS_P_NAT := by
    have hmax : MAX_NONNEG_SEND_BOUND < GOLDILOCKS_P_NAT := by decide
    omega
  rcases hs with rfl | rfl
  · simp [Nat.zero_mul, Nat.zero_mod]
    omega
  · rw [Nat.one_mul]
    have hle := h1 rfl
    exact ⟨hle, Nat.lt_of_le_of_lt hle hmp⟩

/-- Affine-level soundness of the `.mul sel aff` gated-factor branch in `provenNonnegUpperBound?`:
if `sa` represents `1 * MainCur(s)` with `cur s ∈ {0, 1}` and under `cur s = 1` the affine operand
`a` evaluates in `[0, m]` (`m ≤ MAX_NONNEG_SEND_BOUND`), then the Goldilocks product
`(evalAffine cur next sa * evalAffine cur next a) % GOLDILOCKS_P_NAT` lies in `[0, m]` and
cannot wrap to a negative pull. -/
theorem gated_mul_evalAffine_bound {cur next : Nat → Nat} {sa a : Affine} {s m : Nat}
    (hsa : isPosMainCur? sa = some s)
    (hbool : cur s = 0 ∨ cur s = 1)
    (hm : m ≤ MAX_NONNEG_SEND_BOUND)
    (hsub : cur s = 1 → evalAffine cur next a ≤ m) :
    (evalAffine cur next sa * evalAffine cur next a) % GOLDILOCKS_P_NAT ≤ m ∧
    (evalAffine cur next sa * evalAffine cur next a) % GOLDILOCKS_P_NAT < GOLDILOCKS_P_NAT := by
  rw [evalAffine_of_isPosMainCur hsa]
  have hp : 1 < GOLDILOCKS_P_NAT := by decide
  have hmod : cur s % GOLDILOCKS_P_NAT = cur s := by
    rcases hbool with h0 | h1
    · rw [h0]; exact Nat.zero_mod _
    · rw [h1]; exact Nat.mod_eq_of_lt hp
  rw [hmod]
  have hmodA : evalAffine cur next a % GOLDILOCKS_P_NAT = evalAffine cur next a := by
    unfold evalAffine
    exact Nat.mod_mod _ _
  exact gated_mul_nonneg_bound hbool hm (fun h1 => by rw [hmodA]; exact hsub h1)

/-- Every circuit has logical per-row weight at least `1`. -/
theorem one_le_circuitRowWeight (c : CircuitView) : 1 ≤ circuitRowWeight c := by
  unfold circuitRowWeight
  have hw := one_le_circuitLanePullWeight c
  cases circuitRomWidth? c with
  | none => exact hw
  | some w =>
    dsimp only
    split <;> split <;> first | exact hw | exact Nat.le_trans hw (Nat.le_max_right _ _)

/-- Any canonical segmented `<ROM:w>` circuit (`circuitMemsegWidth? c = some w`) is NOT flagged
as an unsegmented ROM circuit. -/
theorem circuitHasUnsegmentedRomPull_of_memseg_some {c : CircuitView} {w : Nat}
    (h : circuitMemsegWidth? c = some w) :
    circuitHasUnsegmentedRomPull c = false := by
  unfold circuitHasUnsegmentedRomPull
  simp [h]

/-- Any batch accepted by `PreambleAdmitted` for a key with an unsegmented ROM circuit has
strictly `1` shard (`p.shards = 1`). -/
theorem PreambleAdmitted_unsegmentedRom_one_shard
    {k : KeyAdmissionSummary} {p : PreambleAdmissionSummary}
    (h : PreambleAdmitted k p = true)
    (hu : systemHasUnsegmentedRom k.circuits = true) :
    p.shards = 1 := by
  simp only [PreambleAdmitted, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  rcases h.1.2 with hfalse | hone
  · rw [hu] at hfalse; cases hfalse
  · exact hone

/-- Any batch accepted by `PreambleAdmitted` respects `KeyAdmitted`, `weightedRows ≤ rowCap ≤ MAX_BATCH_ROWS`,
and the optional QROM preprocessed height cap `∀ c ∈ k.circuits, c.preprocessedHeight ≤ 2^cap`. -/
theorem PreambleAdmitted_spec
    {k : KeyAdmissionSummary} {p : PreambleAdmissionSummary}
    (h : PreambleAdmitted k p = true) :
    KeyAdmitted k = true ∧
    0 < p.shards ∧
    p.rowCap ≤ MAX_BATCH_ROWS ∧
    p.weightedRows ≤ p.rowCap ∧
    (∀ cap, p.maxLogDegreeCap = some cap →
      ∀ c ∈ k.circuits.toList, c.preprocessedHeight ≤ 2 ^ cap) := by
  simp only [PreambleAdmitted, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, ?_⟩
  intro cap hcap c hc
  have hprep := h.2
  rw [hcap] at hprep
  have hall := Array.all_eq_true.mp hprep
  have ⟨i, hi, hci⟩ := List.getElem_of_mem hc
  have hmem := hall i (by simpa using hi)
  have hle : k.circuits[i].preprocessedHeight ≤ 2 ^ cap := by simpa using hmem
  have hci' : k.circuits[i] = c := by simpa using hci
  rw [← hci']
  exact hle

/-- Any `KeyAdmitted` key is unconditionally free of forbidden non-canonical `MEMSEG = 16`
lookups (Beta-31 Vector 1, holding even on single-shard batches). -/
theorem KeyAdmitted_no_forbidden_memseg {k : KeyAdmissionSummary}
    (h : KeyAdmitted k = true) :
    systemHasForbiddenMemseg k.circuits = false := by
  simp only [KeyAdmitted, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

/-- Any `ExternalDynamicKeyAdmitted` key is `KeyAdmitted`, free of unsegmented ROMs, and free of
unsafe external dynamic VK weight shapes (Finding 61 Vector 1). -/
theorem ExternalDynamicKeyAdmitted_spec {k : KeyAdmissionSummary}
    (h : ExternalDynamicKeyAdmitted k = true) :
    KeyAdmitted k = true ∧
    systemHasUnsegmentedRom k.circuits = false ∧
    systemHasDynamicVkUnsafeWeight k.circuits = false := by
  simp only [ExternalDynamicKeyAdmitted, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end Ix.Cert.MultiStark.AdmissionSpec

/-! ## Axiom Fences -/

/-- info: 'Ix.Cert.MultiStark.AdmissionSpec.nonneg_add_no_wrap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.AdmissionSpec.nonneg_add_no_wrap

/-- info: 'Ix.Cert.MultiStark.AdmissionSpec.nonneg_mul_no_wrap' does not depend on any axioms -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.AdmissionSpec.nonneg_mul_no_wrap

/-- info: 'Ix.Cert.MultiStark.AdmissionSpec.batch_send_sum_no_wrap' does not depend on any axioms -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.AdmissionSpec.batch_send_sum_no_wrap

/-- info: 'Ix.Cert.MultiStark.AdmissionSpec.weighted_batch_send_sum_no_wrap' depends on axioms: [propext] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.AdmissionSpec.weighted_batch_send_sum_no_wrap

/-- info: 'Ix.Cert.MultiStark.AdmissionSpec.KeyAdmitted_no_forbidden_memseg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms Ix.Cert.MultiStark.AdmissionSpec.KeyAdmitted_no_forbidden_memseg

/-- info: 'Ix.Cert.MultiStark.AdmissionSpec.disjoint_bool_add_bool' does not depend on any axioms -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.AdmissionSpec.disjoint_bool_add_bool

/-- info: 'Ix.Cert.MultiStark.AdmissionSpec.activated_complement_bool' does not depend on any axioms -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.AdmissionSpec.activated_complement_bool

/-- info: 'Ix.Cert.MultiStark.AdmissionSpec.exhaustive_bool_sum_bool' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.AdmissionSpec.exhaustive_bool_sum_bool

/-- info: 'Ix.Cert.MultiStark.AdmissionSpec.goldilocks_p_dvd_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.AdmissionSpec.goldilocks_p_dvd_mul

/-- info: 'Ix.Cert.MultiStark.AdmissionSpec.uniform_bool_sum_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.AdmissionSpec.uniform_bool_sum_zero

/-- info: 'Ix.Cert.MultiStark.AdmissionSpec.self_annihilating_bool_sum_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.AdmissionSpec.self_annihilating_bool_sum_zero

/-- info: 'Ix.Cert.MultiStark.AdmissionSpec.step0_bool_sum_zero_forcing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.AdmissionSpec.step0_bool_sum_zero_forcing

/-- info: 'Ix.Cert.MultiStark.AdmissionSpec.one_le_circuitRowWeight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.AdmissionSpec.one_le_circuitRowWeight

/-- info: 'Ix.Cert.MultiStark.AdmissionSpec.circuitHasUnsegmentedRomPull_of_memseg_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.AdmissionSpec.circuitHasUnsegmentedRomPull_of_memseg_some

/-- info: 'Ix.Cert.MultiStark.AdmissionSpec.PreambleAdmitted_unsegmentedRom_one_shard' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.AdmissionSpec.PreambleAdmitted_unsegmentedRom_one_shard

/-- info: 'Ix.Cert.MultiStark.AdmissionSpec.PreambleAdmitted_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ix.Cert.MultiStark.AdmissionSpec.PreambleAdmitted_spec
