import IxCCAiur.Compression.FastBoolFacts
import IxCCAiur.Compression.FastTiling2

/-!
# Pure-Lean Table-Backed Fixed `IxVM` Verifying-Key Verifier (`FixedIxvmPure`)

Provides a table-backed specialization of `CompressWrapPure` and `AggregatePure` for a single
pinned Protocol `v6` `IxVM` verifying key (`kind = 0`), while keeping `kind = 1` (recursive
aggregation children) and Shape 17 (`aggrDynamicLink`) on the generic dynamic verifier path.

All verifier logic stays pure total Lean 4 with structural recursion. Nine read-only lookup
accessors (`fkMeta`, `fkNode`, `fkId`, `fkLookup`, `fkCircuit`, `fkTlimb`, `fkPrepCap`,
`fkWeight`, `fkRomWidth`) carry `@[circuit_intrinsic "fixed_ixvm.*"]` so the `IxCCAiur` backend
lowers them directly to `FixedIxvmKey::key_*` static table maps.

Under `FixedKeyData.admitted sys = true`, every fixed-key helper is proved identical to its dynamic
counterpart in `CompressWrapPure` / `AggregatePure` under standard axioms only
(`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

open scoped Ix.Circuit
open StarkWire CompressWrapPure AggregatePure FastBoolFacts

namespace FixedIxvmPure

/-! ## Section 1: Flattened Fixed-Key ADTs & Nine Static-Table Accessors -/

/-- One flattened lookup descriptor row matching `FixedIxvmKey::key_lookup` (`[Field; 3]`). -/
structure FixedLookupRow where
  multNode : Nat
  argBase : Nat
  argCount : Nat
  deriving BEq, DecidableEq, Repr

/-- Monomorphic list of flattened lookup rows. -/
inductive FixedLookupList where
  | nil
  | cons (head : FixedLookupRow) (tail : FixedLookupList)
  deriving BEq, DecidableEq, Repr

/-- One flattened circuit metadata row matching `FixedIxvmKey::key_circuit` (`[Field; 13]`). -/
structure FixedCircuitRow where
  nodeBase : Nat
  nodeCount : Nat
  zeroBase : Nat
  zeroCount : Nat
  maxDegree : Nat
  lkBase : Nat
  lkCount : Nat
  lookupGroupSize : Nat
  mainWidth : Nat
  prepWidth : Nat
  prepHeight : Nat
  stage2Width : Nat
  prepIdxPlus1 : Nat
  deriving BEq, DecidableEq, Repr

/-- Monomorphic list of flattened circuit metadata rows. -/
inductive FixedCircuitList where
  | nil
  | cons (head : FixedCircuitRow) (tail : FixedCircuitList)
  deriving BEq, DecidableEq, Repr

/-- Pure-Lean flattened representation of a Protocol `v6` `IxVM` verifying key and its
precomputed VK admission summary. -/
structure FixedKeyData where
  metaVals : NatList
  nodes : SysNodeList
  ids : NatList
  lookups : FixedLookupList
  circuits : FixedCircuitList
  tlimbs : U64List
  prepCap : U64List
  weights : NatList
  romWidths : NatList
  deriving BEq, DecidableEq, Repr

/-- Recursive two-constructor wrapper so `TypedRep.dataIsPtr = true` (single pointer field). -/
inductive FixedKeyBox where
  | nil
  | box (data : FixedKeyData) (rest : FixedKeyBox)
  deriving BEq, DecidableEq, Repr

@[circuit_inline]
def defaultLookupRow : FixedLookupRow :=
  { multNode := 0, argBase := 0, argCount := 0 }

@[circuit_inline]
def defaultCircuitRow : FixedCircuitRow :=
  { nodeBase := 0, nodeCount := 0, zeroBase := 0, zeroCount := 0
    maxDegree := 0, lkBase := 0, lkCount := 0, lookupGroupSize := 0
    mainWidth := 0, prepWidth := 0, prepHeight := 0, stage2Width := 0
    prepIdxPlus1 := 0 }

@[circuit_noinline]
def natListLookup (xs : NatList) : Nat → Nat
  | 0 => match xs with | .nil => 0 | .cons x _ => x
  | idx + 1 => match xs with | .nil => 0 | .cons _ rest => natListLookup rest idx
termination_by structural idx => idx

@[circuit_noinline]
def fixedLookupListLookup (xs : FixedLookupList) : Nat → FixedLookupRow
  | 0 => match xs with | .nil => defaultLookupRow | .cons x _ => x
  | idx + 1 => match xs with | .nil => defaultLookupRow | .cons _ rest => fixedLookupListLookup rest idx
termination_by structural idx => idx

@[circuit_noinline]
def fixedCircuitListLookup (xs : FixedCircuitList) : Nat → FixedCircuitRow
  | 0 => match xs with | .nil => defaultCircuitRow | .cons x _ => x
  | idx + 1 => match xs with | .nil => defaultCircuitRow | .cons _ rest => fixedCircuitListLookup rest idx
termination_by structural idx => idx

@[circuit_noinline]
def fkNodeListLookup : Nat → SysNodeList → SysNode
  | 0, xs => match xs with | .nil => .const 0 | .cons nd _ => nd
  | idx + 1, xs => match xs with | .nil => .const 0 | .cons _ rest => fkNodeListLookup idx rest
termination_by structural idx => idx

@[circuit_noinline]
def fkLookupListLookup : Nat → FixedLookupList → FixedLookupRow
  | 0, xs => match xs with | .nil => defaultLookupRow | .cons x _ => x
  | idx + 1, xs => match xs with | .nil => defaultLookupRow | .cons _ rest => fkLookupListLookup idx rest
termination_by structural idx => idx

/-- Read scalar metadata slot `slot` (`0..22`) from `FixedIxvmKey::key_meta`. -/
@[circuit_noinline, circuit_intrinsic "fixed_ixvm.meta"]
def fkMeta (fk : FixedKeyBox) (slot : Nat) : Nat :=
  match fk with
  | .nil => 0
  | .box d _ => natListLookup d.metaVals slot

/-- Read flat constraint-graph node `idx` from `FixedIxvmKey::key_node`. -/
@[circuit_noinline, circuit_intrinsic "fixed_ixvm.node"]
def fkNode (fk : FixedKeyBox) (idx : Nat) : SysNode :=
  match fk with
  | .nil => .const 0
  | .box d _ => fkNodeListLookup idx d.nodes

/-- Read flat node-id entry `idx` (`zeros` and lookup `args`) from `FixedIxvmKey::key_id`. -/
@[circuit_noinline, circuit_intrinsic "fixed_ixvm.id"]
def fkId (fk : FixedKeyBox) (idx : Nat) : Nat :=
  match fk with
  | .nil => 0
  | .box d _ => natListLookup d.ids idx

/-- Read flat lookup row `idx` from `FixedIxvmKey::key_lookup`. -/
@[circuit_noinline, circuit_intrinsic "fixed_ixvm.lookup"]
def fkLookup (fk : FixedKeyBox) (idx : Nat) : FixedLookupRow :=
  match fk with
  | .nil => defaultLookupRow
  | .box d _ => fkLookupListLookup idx d.lookups

/-- Read circuit metadata row `idx` from `FixedIxvmKey::key_circuit`. -/
@[circuit_noinline, circuit_intrinsic "fixed_ixvm.circuit"]
def fkCircuit (fk : FixedKeyBox) (idx : Nat) : FixedCircuitRow :=
  match fk with
  | .nil => defaultCircuitRow
  | .box d _ => fixedCircuitListLookup d.circuits idx

/-- Read transcript limb `idx` from `FixedIxvmKey::key_tlimb`. -/
@[circuit_noinline, circuit_intrinsic "fixed_ixvm.tlimb"]
def fkTlimb (fk : FixedKeyBox) (idx : Nat) : U64Bytes :=
  match fk with
  | .nil => u64Zero
  | .box d _ => u64ListLookup d.tlimbs idx

/-- Read preprocessed cap limb `idx` (`0..3`) from `FixedIxvmKey::key_prep_cap`. -/
@[circuit_noinline, circuit_intrinsic "fixed_ixvm.prep_cap"]
def fkPrepCap (fk : FixedKeyBox) (idx : Nat) : U64Bytes :=
  match fk with
  | .nil => u64Zero
  | .box d _ => u64ListLookup d.prepCap idx

/-- Read precomputed row weight for circuit `ci` from `FixedIxvmKey::key_weight`. -/
@[circuit_noinline, circuit_intrinsic "fixed_ixvm.weight"]
def fkWeight (fk : FixedKeyBox) (ci : Nat) : Nat :=
  match fk with
  | .nil => 0
  | .box d _ => natListLookup d.weights ci

/-- Read precomputed canonical ROM width `i` from `FixedIxvmKey::key_rom_width`. -/
@[circuit_noinline, circuit_intrinsic "fixed_ixvm.rom_width"]
def fkRomWidth (fk : FixedKeyBox) (i : Nat) : Nat :=
  match fk with
  | .nil => 0
  | .box d _ => natListLookup d.romWidths i

/-! ## Section 2: Metadata Readers & Short-List Materializers -/

/-- Packed 8-word BLAKE3 digest of the pinned `IxVM` verifying key (`meta[0..7]`). -/
@[circuit_inline]
def fkDigest (fk : FixedKeyBox) : Digest32Words :=
  { w0 := fkMeta fk 0, w1 := fkMeta fk 1, w2 := fkMeta fk 2, w3 := fkMeta fk 3
    w4 := fkMeta fk 4, w5 := fkMeta fk 5, w6 := fkMeta fk 6, w7 := fkMeta fk 7 }

/-- Protocol `v6` system parameters of the pinned `IxVM` verifying key (`meta[8..15]`). -/
@[circuit_inline]
def fkParams (fk : FixedKeyBox) : SysParams :=
  { logBlowup := fkMeta fk 8
    capHeight := fkMeta fk 9
    logFinalPolyLen := fkMeta fk 10
    maxLogArity := fkMeta fk 11
    numQueries := fkMeta fk 12
    commitPowBits := fkMeta fk 13
    queryPowBits := fkMeta fk 14
    pinning := fkMeta fk 15 }

@[circuit_inline] def fkNumCircuits (fk : FixedKeyBox) : Nat := fkMeta fk 16
@[circuit_inline] def fkNumTlimbs (fk : FixedKeyBox) : Nat := fkMeta fk 17
@[circuit_inline] def fkHasCommit (fk : FixedKeyBox) : Nat := fkMeta fk 18
@[circuit_inline] def fkHasUnsegRom (fk : FixedKeyBox) : Nat := fkMeta fk 19
@[circuit_inline] def fkMsgLen (fk : FixedKeyBox) : Nat := fkMeta fk 20
@[circuit_inline] def fkNumRomWidths (fk : FixedKeyBox) : Nat := fkMeta fk 21
@[circuit_inline] def fkLookupsTotal (fk : FixedKeyBox) : Nat := fkMeta fk 22

@[circuit_noinline]
def fkTlimbsLoop (fk : FixedKeyBox) (i : Nat) : Nat → U64List
  | 0 => .nil
  | rem + 1 => .cons (fkTlimb fk i) (fkTlimbsLoop fk (i + 1) rem)
termination_by structural rem => rem

@[circuit_inline]
def fkPrepCapList (fk : FixedKeyBox) : DigestBytesList :=
  if fkHasCommit fk == 0 then .nil
  else
    .cons { d0 := fkPrepCap fk 0, d1 := fkPrepCap fk 1
            d2 := fkPrepCap fk 2, d3 := fkPrepCap fk 3 } .nil

@[circuit_noinline]
def fkRomWidthsLoop (fk : FixedKeyBox) (i : Nat) : Nat → NatList
  | 0 => .nil
  | rem + 1 => .cons (fkRomWidth fk i) (fkRomWidthsLoop fk (i + 1) rem)
termination_by structural rem => rem

/-! ## Section 3: Pure-Lean Table-Backed STARK & Aggregation Helpers -/

/-- Fuel-free table-backed AIR `SysNode` DAG evaluator (`termination_by i`) with pre-indexed
`EvalCtxTrie` so Aiur call-table deduplication evaluates every shared node at most once across
all DAG depths. -/
@[circuit_noinline]
def evalAtFixedMemo (fk : FixedKeyBox) (nodeBase : Nat)
    (ctx : CompressionFastTiling2.EvalCtxTrie) (i : Nat) : ExtGl :=
  match fkNode fk (nodeBase + i) with
  | .const c => extOfBase c
  | .var src off idx =>
    let sel := src + src + off
    if sel == 0 then ctx.prep.get idx
    else if sel == 1 then ctx.prepNext.get idx
    else if sel == 2 then ctx.main.get idx
    else if sel == 3 then ctx.mainNext.get idx
    else if sel == 4 then ctx.s2.get idx
    else ctx.s2Next.get idx
  | .pub idx => ctx.publics.get idx
  | .isFirstRow => ctx.isf
  | .isLastRow => ctx.isl
  | .isTransition => ctx.ist
  | .add a b =>
    if a < i then
      if b < i then extAdd (evalAtFixedMemo fk nodeBase ctx a) (evalAtFixedMemo fk nodeBase ctx b)
      else extZero
    else extZero
  | .sub a b =>
    if a < i then
      if b < i then extSub (evalAtFixedMemo fk nodeBase ctx a) (evalAtFixedMemo fk nodeBase ctx b)
      else extZero
    else extZero
  | .mul a b =>
    if a < i then
      if b < i then extMul (evalAtFixedMemo fk nodeBase ctx a) (evalAtFixedMemo fk nodeBase ctx b)
      else extZero
    else extZero
  | .neg a =>
    if a < i then extNeg (evalAtFixedMemo fk nodeBase ctx a)
    else extZero
termination_by i

@[circuit_noinline]
def foldRootsFixed (fk : FixedKeyBox) (acc alpha : ExtGl) (zeroIdx : Nat) :
    Nat → Nat → CompressionFastTiling2.EvalCtxTrie → ExtGl
  | 0, _, _ => acc
  | rem + 1, nodeBase, ctx =>
    let z := fkId fk zeroIdx
    let v := evalAtFixedMemo fk nodeBase ctx z
    foldRootsFixed fk (oodFold acc alpha v) alpha (zeroIdx + 1) rem nodeBase ctx
termination_by structural rem => rem

@[circuit_noinline]
def logupFingerprintFixed (fk : FixedKeyBox) (argIdx : Nat) :
    Nat → ExtTriple → Nat → CompressionFastTiling2.EvalCtxTrie → ExtTriple
  | 0, _, _, _ => { e0 := extZero, e1 := extZero, e2 := extZero }
  | rem + 1, gv, nodeBase, ctx =>
    let f := logupFingerprintFixed fk (argIdx + 1) rem gv nodeBase ctx
    let m := tripleMul f gv
    let a := fkId fk argIdx
    let av := evalAtFixedMemo fk nodeBase ctx a
    { e0 := extAdd m.e0 av, e1 := m.e1, e2 := m.e2 }
termination_by structural rem => rem

@[circuit_noinline]
def logupStepsFoldFixed (fk : FixedKeyBox) (acc alpha : ExtGl) (lkBase j : Nat) :
    Nat → Nat → Nat → Nat → Nat → ExtTriple → ExtTriple → ExtTriple → ExtTriple → ExtTriple →
    Nat → CompressionFastTiling2.EvalCtxTrie → ExtGl
  | 0, _, _, _, _, _, _, _, _, _, _, _ => acc
  | lkRem + 1, lcount, g, rem, k, pv, rv, inj, bv, gv, nodeBase, ctx =>
    let lk := fkLookup fk (lkBase + j)
    let f := logupFingerprintFixed fk lk.argBase lk.argCount gv nodeBase ctx
    let mv : ExtTriple := { e0 := extAdd f.e0 bv.e0, e1 := extAdd f.e1 bv.e1, e2 := extAdd f.e2 bv.e2 }
    let mult := evalAtFixedMemo fk nodeBase ctx lk.multNode
    let rm := tripleMul rv mv
    let nr : ExtTriple :=
      { e0 := extAdd rm.e0 (extMul mult pv.e0)
        e1 := extAdd rm.e1 (extMul mult pv.e1)
        e2 := extAdd rm.e2 (extMul mult pv.e2) }
    let np := tripleMul pv mv
    if j + 1 == lcount then
      let g3 := g + g + g
      let s0 := ctx.s2.get g3
      let s1 := ctx.s2.get (g3 + 1)
      let s2v := ctx.s2.get (g3 + 2)
      let t0 := extAdd (ctx.s2Next.get 0) inj.e0
      let t1 := extAdd (ctx.s2Next.get 1) inj.e1
      let t2 := extAdd (ctx.s2Next.get 2) inj.e2
      let c := tripleMul np { e0 := extSub t0 s0, e1 := extSub t1 s1, e2 := extSub t2 s2v }
      oodFold (oodFold (oodFold acc alpha (extSub c.e0 nr.e0)) alpha (extSub c.e1 nr.e1))
        alpha (extSub c.e2 nr.e2)
    else if rem == 1 then
      let g3 := g + g + g
      let s0 := ctx.s2.get g3
      let s1 := ctx.s2.get (g3 + 1)
      let s2v := ctx.s2.get (g3 + 2)
      let t0 := ctx.s2.get (g3 + 3)
      let t1 := ctx.s2.get (g3 + 4)
      let t2 := ctx.s2.get (g3 + 5)
      let c := tripleMul np { e0 := extSub t0 s0, e1 := extSub t1 s1, e2 := extSub t2 s2v }
      let acc1 := oodFold (oodFold (oodFold acc alpha (extSub c.e0 nr.e0)) alpha (extSub c.e1 nr.e1))
        alpha (extSub c.e2 nr.e2)
      logupStepsFoldFixed fk acc1 alpha lkBase (j + 1) lkRem lcount (g + 1) k k
        { e0 := extOne, e1 := extZero, e2 := extZero }
        { e0 := extZero, e1 := extZero, e2 := extZero }
        inj bv gv nodeBase ctx
    else
      logupStepsFoldFixed fk acc alpha lkBase (j + 1) lkRem lcount g (rem - 1) k
        np nr inj bv gv nodeBase ctx
termination_by structural lkRem => lkRem

@[circuit_noinline]
def oodCompositionFixed (fk : FixedKeyBox) (c : FixedCircuitRow) (ctx : EvalCtx)
    (lch fch accp naccp alpha : ExtGl) (inorm : Nat) : ExtGl :=
  let ctxT := CompressionFastTiling2.EvalCtxTrie.ofCtx ctx
  let base := foldRootsFixed fk extZero alpha c.zeroBase c.zeroCount c.nodeBase ctxT
  let bv : ExtTriple := { e0 := extOfBase lch.c0, e1 := extOfBase lch.c1, e2 := extOfBase lch.c2 }
  let gv : ExtTriple := { e0 := extOfBase fch.c0, e1 := extOfBase fch.c1, e2 := extOfBase fch.c2 }
  let inj : ExtTriple :=
    { e0 := extMul ctxT.isl (extMul (extSub (extOfBase naccp.c0) (extOfBase accp.c0)) (extOfBase inorm))
      e1 := extMul ctxT.isl (extMul (extSub (extOfBase naccp.c1) (extOfBase accp.c1)) (extOfBase inorm))
      e2 := extMul ctxT.isl (extMul (extSub (extOfBase naccp.c2) (extOfBase accp.c2)) (extOfBase inorm)) }
  if c.lkCount == 0 then
    let a1 := oodFold base alpha (extAdd (extSub (ctxT.s2Next.get 0) (ctxT.s2.get 0)) inj.e0)
    let a2 := oodFold a1 alpha (extAdd (extSub (ctxT.s2Next.get 1) (ctxT.s2.get 1)) inj.e1)
    oodFold a2 alpha (extAdd (extSub (ctxT.s2Next.get 2) (ctxT.s2.get 2)) inj.e2)
  else
    logupStepsFoldFixed fk base alpha c.lkBase 0 c.lkCount c.lkCount 0 c.lookupGroupSize c.lookupGroupSize
      { e0 := extOne, e1 := extZero, e2 := extZero }
      { e0 := extZero, e1 := extZero, e2 := extZero }
      inj bv gv c.nodeBase ctxT

@[circuit_noinline]
def oodLoopFixed (fk : FixedKeyBox) (circIds : NatList) (prepIndices : OptIdxList)
    (logDegrees : NatList) (accs : ExtGlList) (stage1 stage2 : OpenedRound)
    (prepOpt : PreprocessedOpt) (qOpened : OpenedRound) (accp lch fch alpha zeta : ExtGl) : Nat :=
  match circIds with
  | .nil =>
    match prepIndices, logDegrees, accs, stage1, stage2, qOpened with
    | .nil, .nil, .nil, .nil, .nil, .nil =>
      match prepOpt with
      | .noPreprocessed => 1
      | .somePreprocessed .nil => 1
      | .somePreprocessed (.cons _ _) => 0
    | _, _, _, _, _, _ => 0
  | .cons ci rest =>
    match prepIndices, logDegrees, accs, stage1, stage2, qOpened with
    | .cons pi piRest, .cons ld ldRest, .cons naccp accRest,
      .cons (.cons main (.cons mainNext .nil)) s1Rest,
      .cons (.cons s2row (.cons s2next .nil)) s2Rest,
      .cons (.cons qrow .nil) qRest =>
      if ld ≥ 32 then 0
      else
        let circ := fkCircuit fk ci
        let pr := oodPrepRows prepOpt pi
        if pr.ok == 0 then 0
        else if extGlListLen main != circ.mainWidth || extGlListLen mainNext != circ.mainWidth then 0
        else if extGlListLen s2row != circ.stage2Width || extGlListLen s2next != circ.stage2Width then 0
        else if extGlListLen pr.prep != circ.prepWidth || extGlListLen pr.prepNext != circ.prepWidth then 0
        else
          let sel := traceSelectors zeta ld
          if extIsZero (extSub sel.zetaPowN extOne) == 1 then 0
          else
            let publics := buildPublics lch fch accp naccp
            let height := glPow2 ld
            if circ.prepHeight != 0 && height != circ.prepHeight then 0
            else
              let inorm := glInv (glMul height sel.gen)
              let ctx : EvalCtx :=
                { main := main, mainNext := mainNext, prep := pr.prep, prepNext := pr.prepNext
                  s2 := s2row, s2Next := s2next, publics := publics
                  isf := sel.isFirst, isl := sel.isLast, ist := sel.isTrans }
              let comp := oodCompositionFixed fk circ ctx lch fch accp naccp alpha inorm
              let qd := quotientDegreeOf circ.maxDegree
              if extGlListLen qrow != qd + qd + qd then 0
              else
                let slices := reconstructExtRowFuel qd qrow
                let quot := quotientEval slices sel.zetaPowN extOne
                if extEq (extMul comp sel.invVan) quot == 0 then 0
                else oodLoopFixed fk rest piRest ldRest accRest s1Rest s2Rest pr.nextOpt qRest naccp lch fch alpha zeta
    | _, _, _, _, _, _ => 0
termination_by structural circIds

structure SelectActiveFixedOut where
  ok : Nat
  circIds : NatList
  prepIndices : OptIdxList
  deriving BEq, DecidableEq, Repr

@[circuit_noinline]
def selectActiveFixed (fk : FixedKeyBox) (ci : Nat) :
    Nat → NatList → SelectActiveFixedOut
  | 0, active =>
    match active with
    | .nil => { ok := 1, circIds := .nil, prepIndices := .nil }
    | .cons _ _ => { ok := 0, circIds := .nil, prepIndices := .nil }
  | rem + 1, active =>
    match active with
    | .nil => { ok := 0, circIds := .nil, prepIndices := .nil }
    | .cons b arest =>
      let c := fkCircuit fk ci
      if b == 0 then
        if c.prepHeight != 0 || c.prepIdxPlus1 != 0 then
          { ok := 0, circIds := .nil, prepIndices := .nil }
        else selectActiveFixed fk (ci + 1) rem arest
      else
        let oi : OptIdx := if c.prepIdxPlus1 == 0 then .noIdx else .someIdx (c.prepIdxPlus1 - 1)
        let t := selectActiveFixed fk (ci + 1) rem arest
        { ok := t.ok, circIds := .cons ci t.circIds, prepIndices := .cons oi t.prepIndices }
termination_by structural rem => rem

@[circuit_noinline]
def shardRowsCheckFixed (fk : FixedKeyBox) (ci : Nat) :
    Nat → NatList → NatList → NatPair
  | 0, active, lds =>
    match active, lds with
    | .nil, .nil => { fst := 1, snd := 0 }
    | _, _ => { fst := 0, snd := 0 }
  | rem + 1, active, lds =>
    match active with
    | .nil => { fst := 0, snd := 0 }
    | .cons b arest =>
      if b != 0 && b != 1 then { fst := 0, snd := 0 }
      else if b == 0 then shardRowsCheckFixed fk (ci + 1) rem arest lds
      else
        match lds with
        | .nil => { fst := 0, snd := 0 }
        | .cons ld lrest =>
          if ld > 32 then { fst := 0, snd := 0 }
          else
            let wt := fkWeight fk ci
            let tail := shardRowsCheckFixed fk (ci + 1) rem arest lrest
            { fst := tail.fst, snd := wt * pow2NatSmall ld + tail.snd }
termination_by structural rem => rem

@[circuit_noinline]
def batchRowsOkFixed (fk : FixedKeyBox) (numCircs : Nat) (headers : ShardHeaderList) (acc : Nat) : Nat :=
  match headers with
  | .nil => 1
  | .cons h rest =>
    let sr := shardRowsCheckFixed fk 0 numCircs h.active h.logDegrees
    let total := acc + sr.snd
    if sr.fst == 1 && total ≤ maxBatchRows then batchRowsOkFixed fk numCircs rest total else 0
termination_by structural headers

@[circuit_noinline]
def shardBudgetRowsFixed (fk : FixedKeyBox) (ci : Nat) :
    Nat → NatList → NatList → BudgetPair
  | 0, _, _ => { fst := 0, snd := 0 }
  | rem + 1, active, lds =>
    match active with
    | .nil => { fst := 0, snd := 0 }
    | .cons b arest =>
      if b == 0 then shardBudgetRowsFixed fk (ci + 1) rem arest lds
      else
        match lds with
        | .nil => { fst := 0, snd := 0 }
        | .cons ld lrest =>
          let tail := shardBudgetRowsFixed fk (ci + 1) rem arest lrest
          let h := pow2NatExact ld
          let c := fkCircuit fk ci
          { fst := h + tail.fst, snd := h * c.lkCount + tail.snd }
termination_by structural rem => rem

@[circuit_noinline]
def batchBudgetRowsFixed (fk : FixedKeyBox) (numCircs : Nat) (headers : ShardHeaderList) : BudgetPair :=
  match headers with
  | .nil => { fst := 0, snd := 0 }
  | .cons h rest =>
    let s := shardBudgetRowsFixed fk 0 numCircs h.active h.logDegrees
    let t := batchBudgetRowsFixed fk numCircs rest
    { fst := s.fst + t.fst, snd := s.snd + t.snd }
termination_by structural headers

@[circuit_noinline]
def rowBudgetOkFixed (fk : FixedKeyBox) (enforceFloor : Nat) (headers : ShardHeaderList) : Nat :=
  let p := fkParams fk
  let cs := headersClaimsStats headers 0 3
  let len := fkMsgLen fk
  let effLen := if len < cs.snd then cs.snd else len
  let claimsBound := if cs.fst < 65536 then 65536 else cs.fst
  let fixedItems := claimsBound + 131072
  let s := batchBudgetRowsFixed fk (fkNumCircuits fk) headers
  let beta0 := (s.snd + fixedItems) * 2
  if p.pinning == 1 then
    let budget := if enforceFloor == 0 then rowsBudgetNat else rowsBudgetOfPreset p.logBlowup p.numQueries
    if budget == 0 || s.fst > budget || beta0 > shardRoundBudget || beta0 * effLen > shardRoundBudget then 0
    else 1
  else if beta0 > shardRoundBudget || beta0 * effLen > shardRoundBudget then 0
  else if shardHeaderListLen headers == 1 then 1
  else if checkPinningRule p == 0 then 0
  else
    let rows :=
      if p.logBlowup == 1 then 2147483648
      else if p.logBlowup == 2 then 1073741824
      else if p.logBlowup == 3 then 536870912
      else if p.logBlowup == 4 then 268435456
      else 0
    if rows == 0 then 0
    else
      let beta := (65536 * (rows * fkLookupsTotal fk) + fixedItems) * 2
      if beta > shardRoundBudget || beta * effLen > shardRoundBudget then 0 else 1

@[circuit_noinline]
def shardPinsOkFixed (fk : FixedKeyBox) (ci : Nat) :
    Nat → NatList → ExtGlListList → Nat
  | 0, _, pins => match pins with | .nil => 1 | .cons _ _ => 0
  | rem + 1, active, pins =>
    match active with
    | .nil => 0
    | .cons b arest =>
      if b == 0 then shardPinsOkFixed fk (ci + 1) rem arest pins
      else
        match pins with
        | .nil => 0
        | .cons row rows =>
          let c := fkCircuit fk ci
          let pw := if c.prepIdxPlus1 == 0 then c.mainWidth else c.prepWidth + c.mainWidth
          if extGlListLen row != pw then 0
          else shardPinsOkFixed fk (ci + 1) rem arest rows
termination_by structural rem => rem

@[circuit_noinline]
def pinsOkFixed (fk : FixedKeyBox) (numCircs : Nat) (headers : ShardHeaderList)
    (pinned : OpenedRound) : Nat :=
  match headers with
  | .nil => match pinned with | .nil => 1 | .cons _ _ => 0
  | .cons h hrest =>
    match pinned with
    | .nil => 0
    | .cons pins prest =>
      if shardPinsOkFixed fk 0 numCircs h.active pins == 0 then 0
      else pinsOkFixed fk numCircs hrest prest
termination_by structural headers

@[circuit_noinline]
def batchChallengesFixed (fk : FixedKeyBox) (headers : ShardHeaderList)
    (messages : BatchMessageList) (pinned : OpenedRound) : BatchChOut :=
  let bad : BatchChOut := { ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil }
  let prepCap := fkPrepCapList fk
  let tlimbs := fkTlimbsLoop fk 0 (fkNumTlimbs fk)
  if (fkParams fk).pinning == 1 then
    if pinsOkFixed fk (fkNumCircuits fk) headers pinned == 0 then bad
    else pinnedFiatShamir tlimbs prepCap headers messages pinned
  else
    match pinned with
    | .cons _ _ => bad
    | .nil =>
      let bfs := batchFiatShamir tlimbs prepCap headers messages
      { ok := bfs.ok, z0 := extZero, lch := bfs.lch, fch := bfs.fch, input := bfs.input }

@[circuit_noinline]
def splitPinsFixed (fk : FixedKeyBox) (circIds : NatList) (aprep : OptIdxList)
    (pins : ExtGlListList) : SplitPinsOut :=
  match circIds with
  | .nil => { ok := 1, mains := .nil, fixeds := .nil }
  | .cons ci crest =>
    match aprep, pins with
    | .cons prep prest, .cons row rows =>
      let t := splitPinsFixed fk crest prest rows
      match prep with
      | .noIdx => { ok := t.ok, mains := .cons row t.mains, fixeds := t.fixeds }
      | .someIdx _ =>
        let c := fkCircuit fk ci
        { ok := t.ok
          mains := .cons (extGlListDrop c.prepWidth row) t.mains
          fixeds := .cons (takeExtList row c.prepWidth) t.fixeds }
    | _, _ => { ok := 0, mains := .nil, fixeds := .nil }
termination_by structural circIds

@[circuit_noinline]
def pinnedOpeningsFixed (fk : FixedKeyBox) (pinning : Nat) (z0 : ExtGl) (logDegrees : NatList)
    (logBlowup : Nat) (circIds : NatList) (aprep : OptIdxList) (pins : ExtGlListList)
    (stage1 : OpenedRound) (prepOpt : PreprocessedOpt) : PinnedOpeningsOut :=
  let bad : PinnedOpeningsOut := { ok := 0, stage1 := .nil, prepOpt := .noPreprocessed }
  if pinning != 1 then { ok := 1, stage1 := stage1, prepOpt := prepOpt }
  else if pinningPointOk z0 logDegrees logBlowup == 0 then bad
  else
    let sp := splitPinsFixed fk circIds aprep pins
    if sp.ok == 0 then bad
    else
      let s1 := appendPinRows stage1 sp.mains
      if s1.ok == 0 then bad
      else
        match prepOpt with
        | .noPreprocessed =>
          match sp.fixeds with
          | .nil => { ok := 1, stage1 := s1.round, prepOpt := .noPreprocessed }
          | .cons _ _ => bad
        | .somePreprocessed r =>
          let pr := appendPinRows r sp.fixeds
          if pr.ok == 0 then bad
          else { ok := 1, stage1 := s1.round, prepOpt := .somePreprocessed pr.round }

@[circuit_noinline]
def verifyShardFixed (fk : FixedKeyBox) (enforceFloor : Nat) (header : ShardHeader) (shard : Nat)
    (proof : ShardProof) (input : ByteList) (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    VerifyShardOut :=
  let bad : VerifyShardOut := { ok := 0, lastAcc := extZero }
  let p := fkParams fk
  let numCircs := fkNumCircuits fk
  if p.capHeight != 0 then bad
  else if p.maxLogArity == 0 || p.maxLogArity > 3 then bad
  else if p.logBlowup < 1 || p.numQueries < 1 || p.commitPowBits > 32 || p.queryPowBits > 32 then bad
  else if enforceFloor != 0 && checkSecurityFloor p == 0 then bad
  else
    let numCircuits := extGlListLen proof.intermediateAccs
    if numCircuits == 0 then bad
    else if openedRoundLen proof.stage1Opened != numCircuits then bad
    else if openedRoundLen proof.stage2Opened != numCircuits then bad
    else if openedRoundLen proof.quotientOpened != numCircuits then bad
    else if assertBits proof.active == 0 then bad
    else if natListLen proof.active != numCircs then bad
    else
      let ac := selectActiveFixed fk 0 numCircs proof.active
      if ac.ok == 0 then bad
      else if natListLen ac.circIds != numCircuits then bad
      else if assertSameNatList header.active proof.active == 0 then bad
      else if assertSameCap header.stage1 proof.commitments.stage1 == 0 then bad
      else if assertSameNatList header.logDegrees proof.logDegrees == 0 then bad
      else if assertLogDegreesOk proof.logDegrees == 0 then bad
      else if countOnes proof.active != natListLen proof.logDegrees then bad
      else
        let prepMatch := match fkHasCommit fk, proof.preprocessedOpened with
          | 0, .noPreprocessed => 1
          | _ + 1, .somePreprocessed _ => 1
          | _, _ => 0
        if prepMatch == 0 then bad
        else
          let fs := shardFiatShamir input shard proof.commitments.stage2 proof.commitments.quotient proof.intermediateAccs
          if fs.ok == 0 || extIsZero fs.zeta == 1 then bad
          else
            let acc0Res := claimsAcc extZero header.claims lch fch
            if acc0Res.ok == 0 then bad
            else if oodLoopFixed fk ac.circIds ac.prepIndices proof.logDegrees proof.intermediateAccs
              proof.stage1Opened proof.stage2Opened proof.preprocessedOpened proof.quotientOpened
              acc0Res.lastAcc lch fch fs.alpha fs.zeta == 0 then bad
            else
              let po := pinnedOpeningsFixed fk p.pinning z0 proof.logDegrees p.logBlowup ac.circIds
                ac.prepIndices pins proof.stage1Opened proof.preprocessedOpened
              if po.ok == 0 then bad
              else if pcsFriVerify fs.postZetaInput po.stage1 proof.stage2Opened
                proof.quotientOpened po.prepOpt proof.openingProof
                proof.commitments.stage1 proof.commitments.stage2 proof.commitments.quotient
                (fkPrepCapList fk) ac.prepIndices proof.logDegrees fs.zeta
                p.logBlowup p.logFinalPolyLen p.maxLogArity p.numQueries
                p.commitPowBits p.queryPowBits p.pinning z0 == 0 then bad
              else { ok := 1, lastAcc := lastAcc proof.intermediateAccs }

@[circuit_noinline]
def verifyShardsFixed (fk : FixedKeyBox) (enforceFloor : Nat) (headers : ShardHeaderList)
    (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat) (input : ByteList)
    (lch fch z0 acc : ExtGl) : VerifyShardOut :=
  match headers with
  | .nil =>
    match proofs with
    | .nil => { ok := 1, lastAcc := acc }
    | .cons _ _ => { ok := 0, lastAcc := extZero }
  | .cons h hrest =>
    match proofs with
    | .nil => { ok := 0, lastAcc := extZero }
    | .cons p prest =>
      let r := verifyShardFixed fk enforceFloor h shard p input lch fch z0 (nextPins pinned)
      if r.ok == 0 then { ok := 0, lastAcc := extZero }
      else verifyShardsFixed fk enforceFloor hrest prest (restPins pinned) (shard + 1) input
        lch fch z0 (extAdd acc r.lastAcc)
termination_by structural headers

@[circuit_noinline]
def verifyBatchFixed (fk : FixedKeyBox) (enforceFloor : Nat) (batch : BatchProof) : VerifyBatchOut :=
  let bad : VerifyBatchOut := { ok := 0, claims := .nil }
  let numShards := shardHeaderListLen batch.headers
  if numShards == 0 || numShards > 65536 then bad
  else if shardProofListLen batch.proofs != numShards then bad
  else if batchRowsOkFixed fk (fkNumCircuits fk) batch.headers 0 == 0 then bad
  else if rowBudgetOkFixed fk enforceFloor batch.headers == 0 then bad
  else if assertClosurePairs batch.messages u64Zero u64Zero 0 == 0 then bad
  else
    let numRw := fkNumRomWidths fk
    let romWidths := fkRomWidthsLoop fk 0 numRw
    let cw := assertClosureWidthsLoop batch.messages romWidths 0
    if cw.fst == 0 || cw.snd > numShards * numRw then bad
    else if numShards != 1 && fkHasUnsegRom fk != 0 then bad
    else
      let bch := batchChallengesFixed fk batch.headers batch.messages batch.pinned
      if bch.ok == 0 then bad
      else
        let mAcc := messagesAcc extZero batch.messages bch.lch bch.fch
        if mAcc.ok == 0 then bad
        else
          let total := verifyShardsFixed fk enforceFloor batch.headers batch.proofs
            batch.pinned 0 bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc
          if total.ok == 0 || extIsZero total.lastAcc == 0 then bad
          else { ok := 1, claims := batchClaims batch.headers }

/-- Verify a `kind = 0` (`IxVM`) child batch proof against the pinned fixed key. -/
@[circuit_noinline]
def verifyChildDigestFixed (fk : FixedKeyBox) (enforceFloor : Nat) (ap : AllowedParams)
    (claimsBytes proofBytes : ByteList) : VerifyChildDigestOut :=
  let bad : VerifyChildDigestOut := { ok := 0, digest := zeroDigest32Words }
  if digest32WordsEq (fkDigest fk) ap.ixvmVkDigest == 0 then bad
  else
    let pClaims := readClaims claimsBytes
    if pClaims.ok == 0 then bad
    else
      let pBatch := readBatchProof (fkParams fk).pinning proofBytes
      if pBatch.ok == 0 then bad
      else
        let vb := verifyBatchFixed fk enforceFloor pBatch.val
        if vb.ok == 0 then bad
        else if assertSameClaims vb.claims pClaims.val == 0 then bad
        else extractChildDigest 0 ap zeroDigest32Words pClaims

/-- Dispatch child verification: `kind = 0` uses `FixedIxvmKey`, `kind ≠ 0` uses dynamic VK
(reusing `selfAdm?` to skip `analyzeVkCircuitsV2` when present). -/
@[circuit_noinline]
def verifyChildDigestDispatchWithSelfAdm (fk : FixedKeyBox) (enforceFloor kind : Nat)
    (ap : AllowedParams) (selfAdm? : OptVkAdm) (allowedDigest : Digest32Words)
    (w : ChildProofWitness) : VerifyChildDigestOut :=
  if kind == 0 then verifyChildDigestFixed fk enforceFloor ap w.claimsBytes w.proofBytes
  else verifyChildDigestWithSelfAdm enforceFloor kind ap selfAdm? allowedDigest w

/-- Dispatch child verification: `kind = 0` uses `FixedIxvmKey`, `kind ≠ 0` uses dynamic VK. -/
@[circuit_inline]
def verifyChildDigestDispatch (fk : FixedKeyBox) (enforceFloor kind : Nat) (ap : AllowedParams)
    (allowedDigest : Digest32Words) (w : ChildProofWitness) : VerifyChildDigestOut :=
  verifyChildDigestDispatchWithSelfAdm fk enforceFloor kind ap .none allowedDigest w

@[circuit_noinline]
def aggrVerifyRangeFixed (fk : FixedKeyBox) (enforceFloor : Nat)
    (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat) :
    Nat → ByteList → ExtGl → ExtGl → ExtGl → ExtGl → VerifyRangeOut
  | 0, _, _, _, _, acc =>
    match proofs with
    | .nil => { ok := 1, residual := acc }
    | .cons _ _ => { ok := 0, residual := extZero }
  | n + 1, input, lch, fch, z0, acc =>
    match headers, proofs with
    | .cons h hrest, .cons p prest =>
      let r := verifyShardFixed fk enforceFloor h shard p input lch fch z0 (nextPins pinned)
      if r.ok == 0 then { ok := 0, residual := extZero }
      else aggrVerifyRangeFixed fk enforceFloor hrest prest (restPins pinned) (shard + 1) n
        input lch fch z0 (extAdd acc r.lastAcc)
    | _, _ => { ok := 0, residual := extZero }
termination_by structural n => n

/-! ### `self_vk_adm` Trailer Parser (`parseAllowedBlobWithSelfAdm`) -/

/-- Dummy `VkAdmissionRes` for fail-closed error paths. -/
@[circuit_inline]
def dummyVkAdm : CompressionFastLookupExtra.VkAdmissionRes :=
  { lookupsOk := false, callPullsOk := false, weights := .nil,
    hasCanon := false, forbidStatic := false, forbidDyn := false,
    romWidths := .nil, hasUnseg := false }

/-- Result of parsing the `5 + 2*N + 2*M` `self_vk_adm` trailer. -/
structure ParseSelfVkAdmOut where
  ok : Nat
  val : CompressionFastLookupExtra.VkAdmissionRes
  deriving BEq, DecidableEq, Repr

/-- Result of parsing `allowed_blob` (`80` B legacy or `80 + 5 + 2*N + 2*M` B with `self_vk_adm`). -/
structure ParseAllowedSelfAdmOut where
  ok : Nat
  val : AllowedParams
  selfAdm : OptVkAdm
  deriving BEq, DecidableEq, Repr

/-- Read `n` little-endian `u16` values into a `NatList`. -/
@[circuit_noinline]
def readU16VecN (s : ByteList) : Nat → ParseNatList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readU16LE s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readU16VecN r.rest n
      if t.ok == 0 then { ok := 0, val := .nil, rest := .nil }
      else { ok := 1, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

/-- Parse a `5 + 2*N + 2*M` `self_vk_adm` trailer encoding a multi-shard `VkAdmissionRes`:
`flags (u8, bits 6–7 = 0) ‖ N (u16 LE, N > 0) ‖ M (u16 LE, M ≤ N) ‖ weights[N] ‖ romWidths[M]`. -/
@[circuit_noinline]
def parseSelfVkAdm (s : ByteList) : ParseSelfVkAdmOut :=
  let bad : ParseSelfVkAdmOut := { ok := 0, val := dummyVkAdm }
  let rFlags := readU8 s
  if rFlags.ok == 0 || rFlags.val / 64 != 0 then bad
  else
    let rN := readU16LE rFlags.rest
    if rN.ok == 0 || rN.val == 0 then bad
    else
      let rM := readU16LE rN.rest
      if rM.ok == 0 || rM.val > rN.val then bad
      else
        let rW := readU16VecN rM.rest rN.val
        if rW.ok == 0 then bad
        else
          let rRw := readU16VecN rW.rest rM.val
          if rRw.ok == 0 then bad
          else
            match rRw.rest with
            | .nil =>
              let f := rFlags.val
              { ok := 1
                val :=
                  { lookupsOk := f % 2 == 1
                    callPullsOk := (f / 2) % 2 == 1
                    weights := rW.val
                    hasCanon := (f / 4) % 2 == 1
                    forbidStatic := (f / 8) % 2 == 1
                    forbidDyn := (f / 16) % 2 == 1
                    romWidths := rRw.val
                    hasUnseg := (f / 32) % 2 == 1 } }
            | .cons _ _ => bad

/-- Parse and verify `allowed_blob` (`80` B legacy or `80 + 5 + 2*N + 2*M` B with `self_vk_adm`)
hashing to `allowedDigest`. Legacy 80-byte blobs delegate directly to `parseAllowedBlob` with
`selfAdm := .none`. -/
@[circuit_noinline]
def parseAllowedBlobWithSelfAdm (allowedDigest : Digest32Words) (allowedBytes : ByteList) :
    ParseAllowedSelfAdmOut :=
  let bad : ParseAllowedSelfAdmOut := { ok := 0, val := dummyAllowedParams, selfAdm := .none }
  if byteListLen allowedBytes == 80 then
    let pa := parseAllowedBlob allowedDigest allowedBytes
    { ok := pa.ok, val := pa.val, selfAdm := .none }
  else if digest32WordsEq (packDigest (blake3HashBytes allowedBytes)) allowedDigest == 0 then bad
  else
    let rIxvm := readDigest allowedBytes
    if rIxvm.ok == 0 then bad
    else
      let rVidx := readU64LE rIxvm.rest
      if rVidx.ok == 0 || glLtPBytes rVidx.val == 0 then bad
      else
        let rSelf := readDigest rVidx.rest
        if rSelf.ok == 0 then bad
        else
          let rAidx := readU64LE rSelf.rest
          if rAidx.ok == 0 || glLtPBytes rAidx.val == 0 then bad
          else
            match rAidx.rest with
            | .nil => bad
            | .cons _ _ =>
              let rAdm := parseSelfVkAdm rAidx.rest
              if rAdm.ok == 0 then bad
              else
                { ok := 1
                  val :=
                    { ixvmVkDigest := packAddress rIxvm.val
                      verifyIdx := glValBytes rVidx.val
                      selfVkDigest := packAddress rSelf.val
                      aggrIdx := glValBytes rAidx.val }
                  selfAdm := .some rAdm.val }

/-! ## Section 4: Fixed-`IxVM`-VK Aggregation Shapes & Step Dispatcher -/

@[circuit_noinline]
def verifyShapeWrapFixedAdm (fk : FixedKeyBox) (enforceFloor kind : Nat) (ap : AllowedParams)
    (selfAdm? : OptVkAdm) (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  let c := verifyChildDigestDispatchWithSelfAdm fk enforceFloor kind ap selfAdm? allowedDigest w.child0
  if c.ok == 0 then 0 else digest32WordsEq c.digest outClaimDigest

@[circuit_inline]
def verifyShapeWrapFixed (fk : FixedKeyBox) (enforceFloor kind : Nat) (ap : AllowedParams)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  verifyShapeWrapFixedAdm fk enforceFloor kind ap .none allowedDigest outClaimDigest w

@[circuit_noinline]
def verifyShapePairFlatFixedAdm (fk : FixedKeyBox) (enforceFloor leftKind rightKind : Nat)
    (ap : AllowedParams) (selfAdm? : OptVkAdm) (allowedDigest outClaimDigest : Digest32Words)
    (w : AggrStepWitness) : Nat :=
  let cL := verifyChildDigestDispatchWithSelfAdm fk enforceFloor leftKind ap selfAdm? allowedDigest w.child0
  if cL.ok == 0 then 0 else
  let cR := verifyChildDigestDispatchWithSelfAdm fk enforceFloor rightKind ap selfAdm? allowedDigest w.child1
  if cR.ok == 0 then 0 else
  if checkPreimageDigest cL.digest w.child0Preimage == 0 then 0 else
  if checkPreimageDigest cR.digest w.child1Preimage == 0 then 0 else
  if checkPreimageDigest outClaimDigest w.outputBytes == 0 then 0 else
  let pL := aggrParseCheckEnv w.child0Preimage
  let pR := aggrParseCheckEnv w.child1Preimage
  let pO := aggrParseCheckEnv w.outputBytes
  if pL.ok * pR.ok * pO.ok == 0 then 0 else
  if aggrAssertSameContextBase pL.ctx pR.ctx == 0 then 0 else
  if aggrAssertSameContextBase pL.ctx pO.ctx == 0 then 0 else
  if aggrAssertAxiomsMerge pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
      w.leftAxTreeBytes w.rightAxTreeBytes w.outAxTreeBytes == 0 then 0 else
  let tLS := aggrCheckCanonicalTree pL.root w.leftSubjTreeBytes
  let tRS := aggrCheckCanonicalTree pR.root w.rightSubjTreeBytes
  let tLA := aggrCheckOptionalTree pL.assumptions w.leftAsmTreeBytes
  let tRA := aggrCheckOptionalTree pR.assumptions w.rightAsmTreeBytes
  let tOS := aggrCheckCanonicalTree pO.root w.outSubjTreeBytes
  let tOA := aggrCheckOptionalTree pO.assumptions w.outAsmTreeBytes
  if tLS.ok * tRS.ok * tLA.ok * tRA.ok * tOS.ok * tOA.ok == 0 then 0 else
  if aggrAssertDisjoint tLS.val tLA.val == 0 then 0 else
  if aggrAssertDisjoint tRS.val tRA.val == 0 then 0 else
  if aggrAssertDisjointUnion tLS.val tRS.val tOS.val == 0 then 0 else
  aggrAssertDifference tLA.val tRA.val tLS.val tOA.val

@[circuit_inline]
def verifyShapePairFlatFixed (fk : FixedKeyBox) (enforceFloor leftKind rightKind : Nat)
    (ap : AllowedParams) (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  verifyShapePairFlatFixedAdm fk enforceFloor leftKind rightKind ap .none allowedDigest outClaimDigest w

@[circuit_noinline]
def verifyShapePairStructuralFixedAdm (fk : FixedKeyBox) (enforceFloor leftKind rightKind : Nat)
    (ap : AllowedParams) (selfAdm? : OptVkAdm) (allowedDigest outClaimDigest : Digest32Words)
    (w : AggrStepWitness) : Nat :=
  if leftKind != 0 && rightKind != 0 then
    verifyShapePairStructuralSharedVkWithSelfAdm enforceFloor leftKind rightKind ap selfAdm?
      allowedDigest outClaimDigest w
  else
    let cL := verifyChildDigestDispatchWithSelfAdm fk enforceFloor leftKind ap selfAdm? allowedDigest w.child0
    if cL.ok == 0 then 0 else
    let cR := verifyChildDigestDispatchWithSelfAdm fk enforceFloor rightKind ap selfAdm? allowedDigest w.child1
    if cR.ok == 0 then 0 else
    verifyPairStructuralBody outClaimDigest cL.digest cR.digest w

@[circuit_inline]
def verifyShapePairStructuralFixed (fk : FixedKeyBox) (enforceFloor leftKind rightKind : Nat)
    (ap : AllowedParams) (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  verifyShapePairStructuralFixedAdm fk enforceFloor leftKind rightKind ap .none allowedDigest outClaimDigest w

@[circuit_noinline]
def verifyShapeRangeLeafFixed (fk : FixedKeyBox) (enforceFloor : Nat) (ap : AllowedParams)
    (outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  if digest32WordsEq (fkDigest fk) ap.ixvmVkDigest == 0 then 0 else
  if checkPreimageDigest outClaimDigest w.outputBytes == 0 then 0 else
  let pRng := aggrParseRange w.outputBytes
  if pRng.ok == 0 then 0 else
  let pPre := aggrCheckPreamble pRng.batchDigest (fkParams fk).pinning w.rangePreambleBytes
  if pPre.ok == 0 then 0 else
  let bfs := batchChallengesFixed fk pPre.headers pPre.messages pPre.pinned
  if bfs.ok == 0 then 0 else
  if u64BytesLe pRng.lo pRng.hi == 0 then 0 else
  let lo := glValBytes pRng.lo
  let hi := glValBytes pRng.hi
  let n := hi - lo
  let rCnt := readCount w.rangeShardProofsBytes
  if rCnt.ok == 0 || rCnt.val != n then 0 else
  let rPrfs := readShardProofVecN rCnt.rest n
  if rPrfs.ok == 0 then 0 else
  match rPrfs.rest with
  | .cons _ _ => 0
  | .nil =>
    let vr := aggrVerifyRangeFixed fk enforceFloor
      (shardHeaderListDrop lo pPre.headers) rPrfs.val (openedRoundDrop lo pPre.pinned) lo n
      bfs.input bfs.lch bfs.fch bfs.z0 extZero
    if vr.ok == 0 then 0 else extEq vr.residual pRng.residual

@[circuit_noinline]
def verifyShapeRangeJoinAdm (enforceFloor : Nat) (ap : AllowedParams) (selfAdm? : OptVkAdm)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  let cL := verifyChildDigestWithSelfAdm enforceFloor 1 ap selfAdm? allowedDigest w.child0
  if cL.ok == 0 then 0 else
  let cR := verifyChildDigestWithSelfAdm enforceFloor 1 ap selfAdm? allowedDigest w.child1
  if cR.ok == 0 then 0 else
  if checkPreimageDigest cL.digest w.child0Preimage == 0 then 0 else
  if checkPreimageDigest cR.digest w.child1Preimage == 0 then 0 else
  if checkPreimageDigest outClaimDigest w.outputBytes == 0 then 0 else
  let pL := aggrParseRange w.child0Preimage
  let pR := aggrParseRange w.child1Preimage
  let pO := aggrParseRange w.outputBytes
  if pL.ok * pR.ok * pO.ok == 0 then 0 else
  if digestBytesEq pL.batchDigest pR.batchDigest == 0 then 0 else
  if digestBytesEq pO.batchDigest pL.batchDigest == 0 then 0 else
  if glValBytes pL.hi != glValBytes pR.lo then 0 else
  if glValBytes pO.lo != glValBytes pL.lo then 0 else
  if glValBytes pO.hi != glValBytes pR.hi then 0 else
  extEq (extAdd pL.residual pR.residual) pO.residual

@[circuit_noinline]
def verifyShapeRangeRootFixedAdm (fk : FixedKeyBox) (enforceFloor : Nat) (ap : AllowedParams)
    (selfAdm? : OptVkAdm) (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  let c0 := verifyChildDigestWithSelfAdm enforceFloor 1 ap selfAdm? allowedDigest w.child0
  if c0.ok == 0 then 0 else
  if checkPreimageDigest c0.digest w.child0Preimage == 0 then 0 else
  let pRng := aggrParseRange w.child0Preimage
  if pRng.ok == 0 then 0 else
  if digest32WordsEq (fkDigest fk) ap.ixvmVkDigest == 0 then 0 else
  let pPre := aggrCheckPreamble pRng.batchDigest (fkParams fk).pinning w.rangePreambleBytes
  if pPre.ok == 0 then 0 else
  let k := shardHeaderListLen pPre.headers
  if k == 0 || k > 65536 then 0 else
  if batchRowsOkFixed fk (fkNumCircuits fk) pPre.headers 0 == 0 then 0 else
  if rowBudgetOkFixed fk 1 pPre.headers == 0 then 0 else
  if glValBytes pRng.lo != 0 || glValBytes pRng.hi != k then 0 else
  if assertClosurePairs pPre.messages u64Zero u64Zero 0 == 0 then 0 else
  let numRw := fkNumRomWidths fk
  let romWidths := fkRomWidthsLoop fk 0 numRw
  let cw := assertClosureWidthsLoop pPre.messages romWidths 0
  if cw.fst == 0 || cw.snd > k * numRw then 0 else
  if k != 1 && fkHasUnsegRom fk != 0 then 0 else
  let bfs := batchChallengesFixed fk pPre.headers pPre.messages pPre.pinned
  if bfs.ok == 0 then 0 else
  let total := messagesAcc pRng.residual pPre.messages bfs.lch bfs.fch
  if total.ok == 0 || extIsZero total.lastAcc == 0 then 0 else
  let oc := aggrOnlyClaim (batchClaims pPre.headers)
  if oc.ok == 0 then 0 else
  if u64ListLen oc.claim != 10 then 0 else
  if aggrClaimField oc.claim 0 != 1 then 0 else
  if aggrClaimField oc.claim 1 != ap.verifyIdx then 0 else
  digest32WordsEq (aggrClaimDigest oc.claim 2) outClaimDigest

@[circuit_inline]
def verifyShapeRangeRootFixed (fk : FixedKeyBox) (enforceFloor : Nat) (ap : AllowedParams)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  verifyShapeRangeRootFixedAdm fk enforceFloor ap .none allowedDigest outClaimDigest w

@[circuit_noinline]
def verifyShapeDischargeBindingFixedAdm (fk : FixedKeyBox) (enforceFloor kind : Nat)
    (ap : AllowedParams) (selfAdm? : OptVkAdm) (allowedDigest outClaimDigest : Digest32Words)
    (w : AggrStepWitness) : Nat :=
  let c0 := verifyChildDigestDispatchWithSelfAdm fk enforceFloor kind ap selfAdm? allowedDigest w.child0
  if c0.ok == 0 then 0 else
  let cB := verifyChildDigestFixed fk enforceFloor ap w.child1.claimsBytes w.child1.proofBytes
  if cB.ok == 0 then 0 else
  if checkPreimageDigest c0.digest w.child0Preimage == 0 then 0 else
  if checkPreimageDigest cB.digest w.child1Preimage == 0 then 0 else
  if checkPreimageDigest outClaimDigest w.outputBytes == 0 then 0 else
  let pC := aggrParseCheckEnv w.child0Preimage
  if pC.ok == 0 || pC.ctx.validator != 4 then 0 else
  let pB := aggrParseBinding w.child1Preimage
  if pB.ok == 0 then 0 else
  if digestBytesEq pC.ctx.spec pB.spec == 0 || digestBytesEq pC.ctx.binding pB.binding == 0 then 0 else
  let pO := aggrParseCheckEnv w.outputBytes
  if pO.ok == 0 then 0 else
  let expectedCtx : CheckEnvCtx := { pC.ctx with validator := 3 }
  if aggrAssertSameContext expectedCtx pO.ctx == 0 then 0 else
  if digestBytesEq pC.root pO.root == 0 then 0 else
  optAddrEq pC.assumptions pO.assumptions

@[circuit_inline]
def verifyShapeDischargeBindingFixed (fk : FixedKeyBox) (enforceFloor kind : Nat) (ap : AllowedParams)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  verifyShapeDischargeBindingFixedAdm fk enforceFloor kind ap .none allowedDigest outClaimDigest w

@[circuit_noinline]
def aggrVerifyBridgeCertFixedAdm (fk : FixedKeyBox) (enforceFloor : Nat)
    (expectedSpec expectedBinding certConst : DigestBytes)
    (ap : AllowedParams) (selfAdm? : OptVkAdm) (allowedDigest : Digest32Words)
    (w : AggrStepWitness) : Nat :=
  if w.auxKind0 != 0 && w.auxKind0 != 1 then 0 else
  let cCert := verifyChildDigestDispatchWithSelfAdm fk enforceFloor w.auxKind0 ap selfAdm? allowedDigest w.child1
  if cCert.ok == 0 then 0 else
  if checkPreimageDigest cCert.digest w.child1Preimage == 0 then 0 else
  let certClaimAddr := bytesToAddr w.child1Preimage
  let rTag := readU8 w.child1Preimage
  if rTag.ok == 0 then 0 else
  if rTag.val == 228 then
    let pC := aggrParseCheck w.child1Preimage
    if pC.ok == 0 then 0 else
    if pC.ctx.validator != 3 then 0 else
    if digestBytesEq pC.ctx.spec expectedSpec == 0 then 0 else
    if digestBytesEq pC.ctx.binding expectedBinding == 0 then 0 else
    if optAddrEq pC.ctx.axioms .none == 0 then 0 else
    if optAddrEq pC.assumptions .none == 0 then 0 else
    if digestBytesEq certClaimAddr certConst == 1 || digestBytesEq pC.root certConst == 1 then 1 else 0
  else if rTag.val == 229 then
    let pC := aggrParseCheckEnv w.child1Preimage
    if pC.ok == 0 then 0 else
    if pC.ctx.validator != 3 then 0 else
    if digestBytesEq pC.ctx.spec expectedSpec == 0 then 0 else
    if digestBytesEq pC.ctx.binding expectedBinding == 0 then 0 else
    if optAddrEq pC.ctx.axioms .none == 0 then 0 else
    if optAddrEq pC.assumptions .none == 0 then 0 else
    digestBytesEq certClaimAddr certConst
  else 0

@[circuit_inline]
def aggrVerifyBridgeCertFixed (fk : FixedKeyBox) (enforceFloor : Nat)
    (expectedSpec expectedBinding certConst : DigestBytes)
    (ap : AllowedParams) (allowedDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  aggrVerifyBridgeCertFixedAdm fk enforceFloor expectedSpec expectedBinding certConst ap .none allowedDigest w

@[circuit_noinline]
def verifyShapeDynamicLinkFixedAdm (fk : FixedKeyBox) (enforceFloor : Nat) (ap : AllowedParams)
    (selfAdm? : OptVkAdm) (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  let extVkAddr := bytesToAddr w.child0.vkBytes
  let pSys := readSystem w.child0.vkBytes
  if pSys.ok == 0 then 0 else
  if !circuitsPlainBoundsOk pSys.val.circuits then 0 else
  if enforceFloor != 0 && aggrAssertSecurityEnvelope pSys.val.params == 0 then 0 else
  let vc := verifyChildBatchFast enforceFloor w.child0
  if vc.ok == 0 then 0 else
  let oc := aggrOnlyClaim vc.val
  if oc.ok == 0 then 0 else
  if checkPreimageDigest outClaimDigest w.outputBytes == 0 then 0 else
  let pDL := aggrParseDynamicLink w.outputBytes
  if pDL.ok == 0 then 0 else
  if digestBytesEq pDL.vkDigest extVkAddr == 0 then 0 else
  let expectedClaim : U64List :=
    .cons (u64BytesOfU32 1) (.cons pDL.entryIdx (u64ListAppend pDL.pubInputs pDL.pubOutputs))
  if assertSameLimbs oc.claim expectedClaim == 0 then 0 else
  match pDL.bridge with
  | .noBridge => 1
  | .someBridge bSpec bBind _ codec certConst =>
    if aggrAssertCodecArity codec pDL.pubInputs pDL.pubOutputs == 0 then 0 else
    aggrVerifyBridgeCertFixedAdm fk enforceFloor bSpec bBind certConst ap selfAdm? allowedDigest w

@[circuit_inline]
def verifyShapeDynamicLinkFixed (fk : FixedKeyBox) (enforceFloor : Nat) (ap : AllowedParams)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  verifyShapeDynamicLinkFixedAdm fk enforceFloor ap .none allowedDigest outClaimDigest w

@[circuit_noinline]
def verifyShapeDischargeEvalFixedAdm (fk : FixedKeyBox) (enforceFloor : Nat) (ap : AllowedParams)
    (selfAdm? : OptVkAdm) (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  if (w.auxKind0 != 0 && w.auxKind0 != 1) || (w.auxKind1 != 0 && w.auxKind1 != 1) then 0 else
  let c0 := verifyChildDigestDispatchWithSelfAdm fk enforceFloor w.auxKind0 ap selfAdm? allowedDigest w.child0
  if c0.ok == 0 then 0 else
  let c1 := verifyChildDigestDispatchWithSelfAdm fk enforceFloor w.auxKind1 ap selfAdm? allowedDigest w.child1
  if c1.ok == 0 then 0 else
  if checkPreimageDigest c0.digest w.child0Preimage == 0 then 0 else
  if checkPreimageDigest c1.digest w.child1Preimage == 0 then 0 else
  if checkPreimageDigest outClaimDigest w.outputBytes == 0 then 0 else
  let p0 := aggrParseEvalAssumed w.child0Preimage
  if p0.ok == 0 then 0 else
  let pOut := aggrParseEvalDischargeOut w.outputBytes p0.tag p0.ctx.validator
  if pOut.ok == 0 then 0 else
  if digestBytesEq p0.ctx.spec pOut.ctx.spec == 0 then 0 else
  if digestBytesEq p0.ctx.binding pOut.ctx.binding == 0 then 0 else
  if digestBytesEq p0.target pOut.target == 0 then 0 else
  if optAddrEq p0.assumptions pOut.assumptions == 0 then 0 else
  let tEval0 := aggrCheckCanonicalTree p0.evalRoot w.leftSubjTreeBytes
  let tEvalOut := aggrCheckOptionalTree pOut.evalOpt w.rightSubjTreeBytes
  if tEval0.ok * tEvalOut.ok == 0 then 0 else
  let rem := aggrExtractRemovedLeaf tEval0.val tEvalOut.val
  if rem.ok == 0 then 0 else
  if checkPreimageDigest (packAddress rem.removed) w.extraPreimage0 == 0 then 0 else
  let pLeaf := aggrParseEvalAssumption w.extraPreimage0
  if pLeaf.ok == 0 then 0 else
  let rC1Tag := readU8 w.child1Preimage
  if rC1Tag.ok == 0 then 0 else
  if rC1Tag.val == 228 then
    if optAddrEq p0.linked .none == 0 then 0 else
    if optAddrEq pOut.linkedOpt .none == 0 then 0 else
    let pC1 := aggrParseCheck w.child1Preimage
    if pC1.ok == 0 then 0 else
    if pC1.ctx.validator != 3 then 0 else
    if digestBytesEq p0.ctx.spec pC1.ctx.spec == 0 then 0 else
    if digestBytesEq p0.ctx.binding pC1.ctx.binding == 0 then 0 else
    if optAddrEq pC1.assumptions .none == 0 then 0 else
    if aggrVerifyEqCheckRecord pC1.root p0.ctx.binding pLeaf.lhs pLeaf.rhs pLeaf.typ
        w.extraPreimage1 w.extraPreimage2 == 0 then 0 else
    aggrAssertAxiomsMerge p0.ctx.axioms pC1.ctx.axioms pOut.ctx.axioms
      w.leftAxTreeBytes w.rightAxTreeBytes w.outAxTreeBytes
  else if rC1Tag.val == 232 then
    if w.auxKind1 != 1 then 0 else
    let pDL := aggrParseDynamicLink w.child1Preimage
    if pDL.ok == 0 then 0 else
    match pLeaf.circuit, pDL.bridge with
    | .someCircuitRef leafVk leafEntry, .someBridge dlSpec dlBind tgtConst codec certConst =>
      if digestBytesEq pDL.vkDigest leafVk == 0 then 0 else
      if u64BytesEq pDL.entryIdx leafEntry == 0 then 0 else
      if digestBytesEq dlSpec p0.ctx.spec == 0 then 0 else
      if digestBytesEq dlBind p0.ctx.binding == 0 then 0 else
      if u64BytesEq codec (u64BytesOfU32 1) == 0 then 0 else
      if aggrAssertPackedAddrU64s pDL.pubInputs pLeaf.lhs == 0 then 0 else
      if aggrAssertPackedAddrU64s pDL.pubOutputs pLeaf.rhs == 0 then 0 else
      let entryAddr := aggrLinkedEntryAddr pDL.vkDigest pDL.entryIdx codec tgtConst certConst
        pLeaf.typ dlSpec dlBind
      if aggrAssertLinkedMerge p0.linked (.some entryAddr) pOut.linkedOpt
          w.leftAsmTreeBytes w.rightAsmTreeBytes == 0 then 0 else
      aggrAssertAxiomsMerge p0.ctx.axioms .none pOut.ctx.axioms
        w.leftAxTreeBytes w.rightAxTreeBytes w.outAxTreeBytes
    | _, _ => 0
  else 0

@[circuit_inline]
def verifyShapeDischargeEvalFixed (fk : FixedKeyBox) (enforceFloor : Nat) (ap : AllowedParams)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  verifyShapeDischargeEvalFixedAdm fk enforceFloor ap .none allowedDigest outClaimDigest w

@[circuit_noinline]
def verifyShapeCrossBindingAdm (enforceFloor : Nat) (ap : AllowedParams) (selfAdm? : OptVkAdm)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  let cL := verifyChildDigestWithSelfAdm enforceFloor 1 ap selfAdm? allowedDigest w.child0
  if cL.ok == 0 then 0 else
  let cR := verifyChildDigestWithSelfAdm enforceFloor 1 ap selfAdm? allowedDigest w.child1
  if cR.ok == 0 then 0 else
  if checkPreimageDigest cL.digest w.child0Preimage == 0 then 0 else
  if checkPreimageDigest cR.digest w.child1Preimage == 0 then 0 else
  if checkPreimageDigest outClaimDigest w.outputBytes == 0 then 0 else
  let pL := aggrParseCheckEnv w.child0Preimage
  let pR := aggrParseCheckEnv w.child1Preimage
  let pO := aggrParseCheckEnv w.outputBytes
  if pL.ok * pR.ok * pO.ok == 0 then 0 else
  let clsL := aggrContextClass pL.ctx w.extraPreimage0
  let clsR := aggrContextClass pR.ctx w.extraPreimage1
  if clsL.ok * clsR.ok == 0 then 0 else
  if digestBytesEq clsL.cls clsR.cls == 0 then 0 else
  let expL : CheckEnvCtx := { spec := pL.ctx.spec, binding := clsL.cls, axioms := pL.ctx.axioms, validator := 5 }
  let expR : CheckEnvCtx := { spec := pR.ctx.spec, binding := clsR.cls, axioms := pR.ctx.axioms, validator := 5 }
  if aggrAssertSameContextBase expL pO.ctx == 0 then 0 else
  if aggrAssertSameContextBase expR pO.ctx == 0 then 0 else
  if aggrAssertAxiomsMerge pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
      w.leftAxTreeBytes w.rightAxTreeBytes w.outAxTreeBytes == 0 then 0 else
  if digestBytesEq pL.root pR.root == 1 then 0 else
  if digestBytesEq pO.root (aggrNodeHash pL.root pR.root) == 0 then 0 else
  if optAddrEq pL.assumptions .none == 0 then 0 else
  if optAddrEq pR.assumptions .none == 0 then 0 else
  optAddrEq pO.assumptions .none

@[circuit_noinline]
def verifyShapeCatalogJoinAdm (enforceFloor : Nat) (ap : AllowedParams) (selfAdm? : OptVkAdm)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  let cL := verifyChildDigestWithSelfAdm enforceFloor 1 ap selfAdm? allowedDigest w.child0
  if cL.ok == 0 then 0 else
  let cR := verifyChildDigestWithSelfAdm enforceFloor 1 ap selfAdm? allowedDigest w.child1
  if cR.ok == 0 then 0 else
  let left := aggrCatalogPart cL.digest w.child0Preimage w.leftSubjTreeBytes
  let right := aggrCatalogPart cR.digest w.child1Preimage w.rightSubjTreeBytes
  if left.ok * right.ok == 0 then 0 else
  if checkPreimageDigest outClaimDigest w.outputBytes == 0 then 0 else
  let pOut := aggrParseCatalog w.outputBytes
  if pOut.ok == 0 then 0 else
  let outTree := aggrCheckCanonicalTree pOut.members w.outSubjTreeBytes
  if outTree.ok == 0 then 0 else
  aggrAssertUnion left.val right.val outTree.val

/-- Full 19-shape aggregation step body given already-parsed `(ap, selfAdm?)`, specialized to
`fk : FixedKeyBox` for `kind = 0` and reusing `selfAdm?` for `kind = 1` when present. -/
@[circuit_noinline]
def verifyAggregateStepBodyFixedWithSelfAdm (fk : FixedKeyBox) (enforceFloor : Nat)
    (ap : AllowedParams) (selfAdm? : OptVkAdm)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  if w.shape == 0 then verifyShapeWrapFixedAdm fk enforceFloor 0 ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 1 then verifyShapeWrapFixedAdm fk enforceFloor 1 ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 2 then verifyShapePairFlatFixedAdm fk enforceFloor 0 0 ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 3 then verifyShapePairFlatFixedAdm fk enforceFloor 0 1 ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 4 then verifyShapePairFlatFixedAdm fk enforceFloor 1 0 ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 5 then verifyShapePairFlatFixedAdm fk enforceFloor 1 1 ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 6 then verifyShapePairStructuralFixedAdm fk enforceFloor 0 0 ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 7 then verifyShapePairStructuralFixedAdm fk enforceFloor 0 1 ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 8 then verifyShapePairStructuralFixedAdm fk enforceFloor 1 0 ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 9 then verifyShapePairStructuralFixedAdm fk enforceFloor 1 1 ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 10 then verifyShapeRangeLeafFixed fk enforceFloor ap outClaimDigest w
  else if w.shape == 11 then verifyShapeRangeJoinAdm enforceFloor ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 12 then verifyShapeRangeRootFixedAdm fk enforceFloor ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 13 then verifyShapeDischargeBindingFixedAdm fk enforceFloor 0 ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 14 then verifyShapeDischargeBindingFixedAdm fk enforceFloor 1 ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 15 then verifyShapeCrossBindingAdm enforceFloor ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 16 then verifyShapeCatalogJoinAdm enforceFloor ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 17 then verifyShapeDynamicLinkFixedAdm fk enforceFloor ap selfAdm? allowedDigest outClaimDigest w
  else if w.shape == 18 then verifyShapeDischargeEvalFixedAdm fk enforceFloor ap selfAdm? allowedDigest outClaimDigest w
  else 0

/-- Pure 19-shape step-body dispatch matching `AggregatePure.verifyAggregateStepWithFloor` once
`ap : AllowedParams` has been parsed. -/
def verifyAggregateStepBodySpec (enforceFloor : Nat) (ap : AllowedParams)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  if w.shape == 0 then verifyShapeWrap enforceFloor 0 ap allowedDigest outClaimDigest w
  else if w.shape == 1 then verifyShapeWrap enforceFloor 1 ap allowedDigest outClaimDigest w
  else if w.shape == 2 then verifyShapePairFlat enforceFloor 0 0 ap allowedDigest outClaimDigest w
  else if w.shape == 3 then verifyShapePairFlat enforceFloor 0 1 ap allowedDigest outClaimDigest w
  else if w.shape == 4 then verifyShapePairFlat enforceFloor 1 0 ap allowedDigest outClaimDigest w
  else if w.shape == 5 then verifyShapePairFlat enforceFloor 1 1 ap allowedDigest outClaimDigest w
  else if w.shape == 6 then verifyShapePairStructural enforceFloor 0 0 ap allowedDigest outClaimDigest w
  else if w.shape == 7 then verifyShapePairStructural enforceFloor 0 1 ap allowedDigest outClaimDigest w
  else if w.shape == 8 then verifyShapePairStructural enforceFloor 1 0 ap allowedDigest outClaimDigest w
  else if w.shape == 9 then verifyShapePairStructural enforceFloor 1 1 ap allowedDigest outClaimDigest w
  else if w.shape == 10 then verifyShapeRangeLeaf enforceFloor ap outClaimDigest w
  else if w.shape == 11 then verifyShapeRangeJoin enforceFloor ap allowedDigest outClaimDigest w
  else if w.shape == 12 then verifyShapeRangeRoot enforceFloor ap allowedDigest outClaimDigest w
  else if w.shape == 13 then verifyShapeDischargeBinding enforceFloor 0 ap allowedDigest outClaimDigest w
  else if w.shape == 14 then verifyShapeDischargeBinding enforceFloor 1 ap allowedDigest outClaimDigest w
  else if w.shape == 15 then verifyShapeCrossBinding enforceFloor ap allowedDigest outClaimDigest w
  else if w.shape == 16 then verifyShapeCatalogJoin enforceFloor ap allowedDigest outClaimDigest w
  else if w.shape == 17 then verifyShapeDynamicLink enforceFloor ap allowedDigest outClaimDigest w
  else if w.shape == 18 then verifyShapeDischargeEval enforceFloor ap allowedDigest outClaimDigest w
  else 0

/-- Full 19-shape aggregation step verifier specialized to `fk : FixedKeyBox` for `kind = 0`. -/
@[circuit_noinline]
def verifyAggregateStepFixedWithFloor (fk : FixedKeyBox) (enforceFloor : Nat)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  let pa := parseAllowedBlob allowedDigest w.allowedBytes
  if pa.ok == 0 then 0
  else verifyAggregateStepBodyFixedWithSelfAdm fk enforceFloor pa.val .none allowedDigest outClaimDigest w

/-- Production fixed-`IxVM`-VK aggregation step verifier (`enforceFloor = 1`). -/
@[circuit_inline]
def verifyAggregateStepFixed (fk : FixedKeyBox) (allowedDigest outClaimDigest : Digest32Words)
    (w : AggrStepWitness) : Nat :=
  verifyAggregateStepFixedWithFloor fk 1 allowedDigest outClaimDigest w

/-- Production fixed-`IxVM`-VK aggregation step verifier (`enforceFloor = 1`) accepting an
optional `self_vk_adm` trailer in `w.allowedBytes` to skip `analyzeVkCircuitsV2` on `kind = 1`. -/
@[circuit_noinline]
def verifyAggregateStepFixedWithSelfAdm (fk : FixedKeyBox)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  let pa := parseAllowedBlobWithSelfAdm allowedDigest w.allowedBytes
  if pa.ok == 0 then 0
  else verifyAggregateStepBodyFixedWithSelfAdm fk 1 pa.val pa.selfAdm allowedDigest outClaimDigest w

/-! ## Section 5: Pure Table Construction (`FixedKeyData.ofVkBytes`) & Admission Predicate -/

def natListAppend : NatList → NatList → NatList
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (natListAppend xs ys)

def sysNodeListLen : SysNodeList → Nat
  | .nil => 0
  | .cons _ rest => 1 + sysNodeListLen rest

def sysNodeListAppend : SysNodeList → SysNodeList → SysNodeList
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (sysNodeListAppend xs ys)

def fixedLookupListLen : FixedLookupList → Nat
  | .nil => 0
  | .cons _ rest => 1 + fixedLookupListLen rest

def fixedLookupListAppend : FixedLookupList → FixedLookupList → FixedLookupList
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (fixedLookupListAppend xs ys)

def fixedCircuitListAppend : FixedCircuitList → FixedCircuitList → FixedCircuitList
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (fixedCircuitListAppend xs ys)

def optIdxListLen : OptIdxList → Nat
  | .nil => 0
  | .cons _ rest => 1 + optIdxListLen rest

/-- Flatten a circuit's `SysLookupList` into `(idsSuffix, lookupRows)` starting at `idBase`. -/
def flattenLookups (idBase : Nat) : SysLookupList → NatList × FixedLookupList
  | .nil => (.nil, .nil)
  | .cons lk rest =>
    let ac := natListLen lk.args
    let (tailIds, tailRows) := flattenLookups (idBase + ac) rest
    (natListAppend lk.args tailIds,
     .cons { multNode := lk.multNode, argBase := idBase, argCount := ac } tailRows)

/-- Flatten all circuits paired with `prepIndices` starting at `(nodeBase, idBase, lkBase)`. -/
def flattenCircuits (nodeBase idBase lkBase : Nat) :
    SysCircuitList → OptIdxList → SysNodeList × NatList × FixedLookupList × FixedCircuitList
  | .nil, _ => (.nil, .nil, .nil, .nil)
  | .cons c crest, prepIndices =>
    let (pi, prest) : OptIdx × OptIdxList := match prepIndices with
      | .nil => (.noIdx, .nil)
      | .cons p pr => (p, pr)
    let nc := sysNodeListLen c.nodes
    let zc := natListLen c.zeros
    let (lkIds, lkRows) := flattenLookups (idBase + zc) c.lookups
    let lkc := sysLookupListLen c.lookups
    let idsHere := natListAppend c.zeros lkIds
    let idsHereLen := natListLen idsHere
    let (tNodes, tIds, tLks, tCircs) :=
      flattenCircuits (nodeBase + nc) (idBase + idsHereLen) (lkBase + lkc) crest prest
    let piPlus1 := match pi with | .noIdx => 0 | .someIdx v => v + 1
    let row : FixedCircuitRow :=
      { nodeBase := nodeBase, nodeCount := c.nodeCount
        zeroBase := idBase, zeroCount := zc
        maxDegree := c.maxDegree
        lkBase := lkBase, lkCount := lkc
        lookupGroupSize := c.lookupGroupSize
        mainWidth := c.mainWidth, prepWidth := c.prepWidth
        prepHeight := c.prepHeight, stage2Width := c.stage2Width
        prepIdxPlus1 := piPlus1 }
    (sysNodeListAppend c.nodes tNodes,
     natListAppend idsHere tIds,
     fixedLookupListAppend lkRows tLks,
     .cons row tCircs)

/-- Build the 23-entry `meta` table matching `FixedIxvmKey::key_meta`. -/
def buildMetaList (dig : Digest32Words) (sys : SysKey) (hasCommit hasUnsegRom numRomWidths : Nat) :
    NatList :=
  let p := sys.params
  .cons dig.w0 (.cons dig.w1 (.cons dig.w2 (.cons dig.w3
  (.cons dig.w4 (.cons dig.w5 (.cons dig.w6 (.cons dig.w7
  (.cons p.logBlowup (.cons p.capHeight (.cons p.logFinalPolyLen (.cons p.maxLogArity
  (.cons p.numQueries (.cons p.commitPowBits (.cons p.queryPowBits (.cons p.pinning
  (.cons (sysCircuitListLen sys.circuits) (.cons (u64ListLen sys.transcriptLimbs)
  (.cons hasCommit (.cons hasUnsegRom (.cons (messageLenMax sys.circuits 3)
  (.cons numRomWidths (.cons (lookupsTotal sys.circuits) .nil))))))))))))))))))))))

/-- Preprocessed cap limbs (`0` or `4` `U64Bytes` rows). -/
def prepCapLimbsOf : OptCommit → Nat × U64List
  | .noCommit => (0, .nil)
  | .someCommit (.cons d .nil) => (1, .cons d.d0 (.cons d.d1 (.cons d.d2 (.cons d.d3 .nil))))
  | .someCommit _ => (0, .nil)

/-- Construct `FixedKeyData` directly from a verifying key's raw bytes and decoded `SysKey`. -/
def FixedKeyData.ofVkBytes (vkBytes : ByteList) (sys : SysKey) : FixedKeyData :=
  let dig := packDigest (blake3HashBytes vkBytes)
  let adm := analyzeVkCircuitsV2 sys.circuits true
  let (hasCommit, prepCap) := prepCapLimbsOf sys.prepCommit
  let hasUnseg := if adm.hasUnseg then 1 else 0
  let numRw := natListLen adm.romWidths
  let (nodes, ids, lookups, circuits) := flattenCircuits 0 0 0 sys.circuits sys.prepIndices
  { metaVals := buildMetaList dig sys hasCommit hasUnseg numRw
    nodes := nodes
    ids := ids
    lookups := lookups
    circuits := circuits
    tlimbs := sys.transcriptLimbs
    prepCap := prepCap
    weights := adm.weights
    romWidths := adm.romWidths }

/-- Construct the boxed `FixedKeyBox` for a verifying key. -/
def FixedKeyBox.ofVkBytes (vkBytes : ByteList) (sys : SysKey) : FixedKeyBox :=
  .box (FixedKeyData.ofVkBytes vkBytes sys) .nil

/-- Check every node child reference is `< nc`. -/
def nodeInBounds (nc : Nat) : SysNode → Bool
  | .add a b | .sub a b | .mul a b => decide (a < nc) && decide (b < nc)
  | .neg a => decide (a < nc)
  | _ => true

def nodesTopoOk (idx : Nat) : SysNodeList → Bool
  | .nil => true
  | .cons nd rest => nodeInBounds idx nd && nodesTopoOk (idx + 1) rest

def natListAllLt (nc : Nat) : NatList → Bool
  | .nil => true
  | .cons x rest => decide (x < nc) && natListAllLt nc rest

def lookupsInBounds (nc : Nat) : SysLookupList → Bool
  | .nil => true
  | .cons lk rest =>
    decide (lk.multNode < nc) && natListAllLt nc lk.args && lookupsInBounds nc rest

def circuitShapeOk (c : SysCircuit) : Bool :=
  sysNodeListLen c.nodes == c.nodeCount &&
  nodesTopoOk 0 c.nodes &&
  natListAllLt c.nodeCount c.zeros &&
  lookupsInBounds c.nodeCount c.lookups

def circuitsShapeOk : SysCircuitList → Bool
  | .nil => true
  | .cons c rest => circuitShapeOk c && circuitsShapeOk rest

def prepCommitShapeOk : OptCommit → Bool
  | .noCommit => true
  | .someCommit (.cons _ .nil) => true
  | .someCommit _ => false

/-- Static export-time admissibility predicate for a pinned `IxVM` `SysKey`:
verifies single-root preprocessed cap, exact `prepIndices` length, in-bounds node IDs, and
both 1-shard and multi-shard `analyzeVkCircuitsV2` admission checks. -/
def FixedKeyData.admitted (sys : SysKey) : Bool :=
  let admSingle := analyzeVkCircuitsV2 sys.circuits false
  let admMulti := analyzeVkCircuitsV2 sys.circuits true
  prepCommitShapeOk sys.prepCommit &&
  (optIdxListLen sys.prepIndices == sysCircuitListLen sys.circuits) &&
  circuitsShapeOk sys.circuits &&
  admSingle.lookupsOk && admSingle.callPullsOk &&
  !(if admSingle.hasCanon then admSingle.forbidDyn else admSingle.forbidStatic) &&
  !admSingle.hasUnseg &&
  admMulti.lookupsOk && admMulti.callPullsOk &&
  !(if admMulti.hasCanon then admMulti.forbidDyn else admMulti.forbidStatic) &&
  (admSingle.weights == admMulti.weights) &&
  (admSingle.romWidths == admMulti.romWidths)

/-! ## Section 6: Exact Equivalence Proofs (`FixedIxvmPure` = `CompressWrapPure` / `AggregatePure`) -/

private theorem natListLookup_append_left (xs ys : NatList) {i : Nat} (h : i < natListLen xs) :
    natListLookup (natListAppend xs ys) i = natListLookup xs i := by
  induction xs generalizing i with
  | nil => simp [natListLen] at h
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [natListLen] at h
      exact ih (by omega)

private theorem natListLookup_append_right (xs ys : NatList) (i : Nat) :
    natListLookup (natListAppend xs ys) (natListLen xs + i) = natListLookup ys i := by
  induction xs with
  | nil => simp [natListAppend, natListLen]
  | cons x rest ih =>
    have hadd : 1 + natListLen rest + i = (natListLen rest + i) + 1 := by omega
    simp only [natListAppend, natListLen, hadd, natListLookup]
    exact ih

private theorem sysNodeLookup_append_left (xs ys : SysNodeList) {i : Nat} (h : i < sysNodeListLen xs) :
    sysNodeLookup (sysNodeListAppend xs ys) i = sysNodeLookup xs i := by
  induction xs generalizing i with
  | nil => simp [sysNodeListLen] at h
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [sysNodeListLen] at h
      exact ih (by omega)

private theorem sysNodeLookup_append_right (xs ys : SysNodeList) (i : Nat) :
    sysNodeLookup (sysNodeListAppend xs ys) (sysNodeListLen xs + i) = sysNodeLookup ys i := by
  induction xs with
  | nil => simp [sysNodeListAppend, sysNodeListLen]
  | cons x rest ih =>
    have hadd : 1 + sysNodeListLen rest + i = (sysNodeListLen rest + i) + 1 := by omega
    simp only [sysNodeListAppend, sysNodeListLen, hadd, sysNodeLookup]
    exact ih

private theorem fixedLookupListLookup_append_left (xs ys : FixedLookupList) {i : Nat}
    (h : i < fixedLookupListLen xs) :
    fixedLookupListLookup (fixedLookupListAppend xs ys) i = fixedLookupListLookup xs i := by
  induction xs generalizing i with
  | nil => simp [fixedLookupListLen] at h
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [fixedLookupListLen] at h
      exact ih (by omega)

private theorem fixedLookupListLookup_append_right (xs ys : FixedLookupList) (i : Nat) :
    fixedLookupListLookup (fixedLookupListAppend xs ys) (fixedLookupListLen xs + i) =
      fixedLookupListLookup ys i := by
  induction xs with
  | nil => simp [fixedLookupListAppend, fixedLookupListLen]
  | cons x rest ih =>
    have hadd : 1 + fixedLookupListLen rest + i = (fixedLookupListLen rest + i) + 1 := by omega
    simp only [fixedLookupListAppend, fixedLookupListLen, hadd, fixedLookupListLookup]
    exact ih

private theorem flattenLookups_len (idBase : Nat) (lks : SysLookupList) :
    fixedLookupListLen (flattenLookups idBase lks).2 = sysLookupListLen lks := by
  induction lks generalizing idBase with
  | nil => rfl
  | cons lk rest ih =>
    simp only [flattenLookups, fixedLookupListLen, sysLookupListLen, ih]

private theorem u64ListLookup_loop_eq (xs : U64List) (i : Nat) (fk : FixedKeyBox)
    (h : ∀ j, j < u64ListLen xs → fkTlimb fk (i + j) = u64ListLookup xs j) :
    fkTlimbsLoop fk i (u64ListLen xs) = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    have hlen : u64ListLen (.cons x rest) = u64ListLen rest + 1 := by
      simp [u64ListLen]; omega
    rw [hlen, fkTlimbsLoop]
    have h0 : fkTlimb fk i = x := by
      have := h 0 (by simp [u64ListLen]; omega)
      simpa [u64ListLookup] using this
    rw [h0, ih (i + 1)]
    intro j hj
    have := h (j + 1) (by simp [u64ListLen]; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 j, u64ListLookup] using this

private theorem natListLookup_romWidthsLoop_eq (xs : NatList) (i : Nat) (fk : FixedKeyBox)
    (h : ∀ j, j < natListLen xs → fkRomWidth fk (i + j) = natListLookup xs j) :
    fkRomWidthsLoop fk i (natListLen xs) = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    have hlen : natListLen (.cons x rest) = natListLen rest + 1 := by
      simp [natListLen]; omega
    rw [hlen, fkRomWidthsLoop]
    have h0 : fkRomWidth fk i = x := by
      have := h 0 (by simp [natListLen]; omega)
      simpa [natListLookup] using this
    rw [h0, ih (i + 1)]
    intro j hj
    have := h (j + 1) (by simp [natListLen]; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 j, natListLookup] using this

private theorem nodeInBounds_of_nodesTopoOk {nodes : SysNodeList} :
    ∀ {idx i : Nat}, nodesTopoOk idx nodes = true → i < sysNodeListLen nodes →
      nodeInBounds (idx + i) (sysNodeLookup nodes i) = true := by
  induction nodes with
  | nil => intro _ _ _ hi; simp [sysNodeListLen] at hi
  | cons nd rest ih =>
    intro idx i hb hi
    simp only [nodesTopoOk, Bool.and_eq_true] at hb
    cases i with
    | zero => simpa [sysNodeLookup] using hb.1
    | succ k =>
      simp only [sysNodeListLen] at hi
      have h := ih (idx := idx + 1) (i := k) hb.2 (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k, sysNodeLookup] using h

private theorem evalAtFixedMemo_eq (fk : FixedKeyBox) (nodeBase : Nat) (nodes : SysNodeList)
    (nc : Nat) (hLen : sysNodeListLen nodes = nc) (hb : nodesTopoOk 0 nodes = true)
    (hNode : ∀ k, k < nc → fkNode fk (nodeBase + k) = sysNodeLookup nodes k)
    (ctx : EvalCtx) (i fuel : Nat) (hi : i < nc) (hf : i < fuel) :
    evalAtFixedMemo fk nodeBase (CompressionFastTiling2.EvalCtxTrie.ofCtx ctx) i =
      evalAtFuel nodes ctx fuel i := by
  induction i using Nat.strongRecOn generalizing fuel with
  | ind i ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hnd := nodeInBounds_of_nodesTopoOk hb (by omega : i < sysNodeListLen nodes)
      simp only [Nat.zero_add] at hnd
      rw [evalAtFixedMemo]
      unfold evalAtFuel
      rw [hNode i hi]
      cases hget : sysNodeLookup nodes i with
      | const c => rfl
      | var src off idx =>
        simp only [CompressionFastTiling2.EvalCtxTrie.ofCtx, CompressionFastLookup.ExtTrie.get_ofList]
      | pub idx =>
        simp only [CompressionFastTiling2.EvalCtxTrie.ofCtx, CompressionFastLookup.ExtTrie.get_ofList]
      | isFirstRow => rfl
      | isLastRow => rfl
      | isTransition => rfl
      | add a b =>
        rw [hget] at hnd
        simp only [nodeInBounds, Bool.and_eq_true, decide_eq_true_eq] at hnd
        simp only [hnd.1, hnd.2, ↓reduceIte]
        rw [ih a hnd.1 fuel' (by omega) (by omega), ih b hnd.2 fuel' (by omega) (by omega)]
      | sub a b =>
        rw [hget] at hnd
        simp only [nodeInBounds, Bool.and_eq_true, decide_eq_true_eq] at hnd
        simp only [hnd.1, hnd.2, ↓reduceIte]
        rw [ih a hnd.1 fuel' (by omega) (by omega), ih b hnd.2 fuel' (by omega) (by omega)]
      | mul a b =>
        rw [hget] at hnd
        simp only [nodeInBounds, Bool.and_eq_true, decide_eq_true_eq] at hnd
        simp only [hnd.1, hnd.2, ↓reduceIte]
        rw [ih a hnd.1 fuel' (by omega) (by omega), ih b hnd.2 fuel' (by omega) (by omega)]
      | neg a =>
        rw [hget] at hnd
        simp only [nodeInBounds, decide_eq_true_eq] at hnd
        simp only [hnd, ↓reduceIte]
        rw [ih a hnd fuel' (by omega) (by omega)]

private theorem foldRootsFixed_eq (fk : FixedKeyBox) (nodeBase zeroBase : Nat)
    (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (hLen : sysNodeListLen nodes = nc) (hb : nodesTopoOk 0 nodes = true)
    (hzb : natListAllLt nc zeros = true)
    (hNode : ∀ k, k < nc → fkNode fk (nodeBase + k) = sysNodeLookup nodes k)
    (hId : ∀ k, k < natListLen zeros → fkId fk (zeroBase + k) = natListLookup zeros k)
    (acc alpha : ExtGl) (ctx : EvalCtx) (fuel : Nat) (hFuel : nc ≤ fuel) :
    foldRootsFixed fk acc alpha zeroBase (natListLen zeros) nodeBase
        (CompressionFastTiling2.EvalCtxTrie.ofCtx ctx) =
      foldRoots acc alpha zeros nodes ctx fuel := by
  induction zeros generalizing zeroBase acc with
  | nil => rfl
  | cons z rest ih =>
    simp only [natListAllLt, Bool.and_eq_true, decide_eq_true_eq] at hzb
    have hlen : natListLen (.cons z rest) = natListLen rest + 1 := by
      simp [natListLen]; omega
    rw [hlen]; unfold foldRootsFixed foldRoots; dsimp only
    have hz0 : fkId fk zeroBase = z := by
      have := hId 0 (by simp [natListLen]; omega)
      simpa [natListLookup] using this
    rw [hz0, evalAtFixedMemo_eq fk nodeBase nodes nc hLen hb hNode ctx z fuel hzb.1 (by omega)]
    exact ih (zeroBase + 1) hzb.2 (fun k hk => by
      have := hId (k + 1) (by simp [natListLen]; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k, natListLookup] using this)
      (oodFold acc alpha (evalAtFuel nodes ctx fuel z))

private theorem logupFingerprintFixed_eq (fk : FixedKeyBox) (nodeBase argBase : Nat)
    (nodes : SysNodeList) (nc : Nat) (args : NatList)
    (hLen : sysNodeListLen nodes = nc) (hb : nodesTopoOk 0 nodes = true)
    (hab : natListAllLt nc args = true)
    (hNode : ∀ k, k < nc → fkNode fk (nodeBase + k) = sysNodeLookup nodes k)
    (hId : ∀ k, k < natListLen args → fkId fk (argBase + k) = natListLookup args k)
    (gv : ExtTriple) (ctx : EvalCtx) (fuel : Nat) (hFuel : nc ≤ fuel) :
    logupFingerprintFixed fk argBase (natListLen args) gv nodeBase
        (CompressionFastTiling2.EvalCtxTrie.ofCtx ctx) =
      logupFingerprint args gv nodes ctx fuel := by
  induction args generalizing argBase with
  | nil => rfl
  | cons a rest ih =>
    simp only [natListAllLt, Bool.and_eq_true, decide_eq_true_eq] at hab
    have hlen : natListLen (.cons a rest) = natListLen rest + 1 := by
      simp [natListLen]; omega
    rw [hlen, logupFingerprintFixed, logupFingerprint]
    have ha0 : fkId fk argBase = a := by
      have := hId 0 (by simp [natListLen]; omega)
      simpa [natListLookup] using this
    rw [ha0, evalAtFixedMemo_eq fk nodeBase nodes nc hLen hb hNode ctx a fuel hab.1 (by omega)]
    rw [ih (argBase + 1) hab.2 (fun k hk => by
      have := hId (k + 1) (by simp [natListLen]; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k, natListLookup] using this)]

private def LookupsAt (fk : FixedKeyBox) : Nat → SysLookupList → Prop
  | _, .nil => True
  | lkIdx, .cons lk rest =>
    let row := fkLookup fk lkIdx
    row.multNode = lk.multNode ∧
    row.argCount = natListLen lk.args ∧
    (∀ k, k < natListLen lk.args → fkId fk (row.argBase + k) = natListLookup lk.args k) ∧
    LookupsAt fk (lkIdx + 1) rest

private theorem logupStepsFoldFixed_eq (fk : FixedKeyBox) (nodeBase lkBase : Nat)
    (nodes : SysNodeList) (nc : Nat) (lks : SysLookupList)
    (hLen : sysNodeListLen nodes = nc) (hb : nodesTopoOk 0 nodes = true)
    (hlb : lookupsInBounds nc lks = true)
    (hNode : ∀ k, k < nc → fkNode fk (nodeBase + k) = sysNodeLookup nodes k)
    (j : Nat) (hLk : LookupsAt fk (lkBase + j) lks)
    (acc alpha : ExtGl) (lcount g rem k : Nat)
    (pv rv inj bv gv : ExtTriple) (ctx : EvalCtx) (fuel : Nat) (hFuel : nc ≤ fuel) :
    logupStepsFoldFixed fk acc alpha lkBase j (sysLookupListLen lks) lcount g rem k
      pv rv inj bv gv nodeBase (CompressionFastTiling2.EvalCtxTrie.ofCtx ctx) =
      logupStepsFold acc alpha lks j lcount g rem k pv rv inj bv gv nodes ctx fuel := by
  induction lks generalizing j acc g rem pv rv with
  | nil => rfl
  | cons lk rest ih =>
    simp only [lookupsInBounds, Bool.and_eq_true, decide_eq_true_eq] at hlb
    obtain ⟨⟨hmLt, haLt⟩, hrestLb⟩ := hlb
    obtain ⟨hMult, hAc, hArgs, hRestLk⟩ := hLk
    have hlen : sysLookupListLen (.cons lk rest) = sysLookupListLen rest + 1 := by
      simp [sysLookupListLen]; omega
    rw [hlen, logupStepsFoldFixed, logupStepsFold]
    dsimp only
    rw [hMult, hAc,
      logupFingerprintFixed_eq fk nodeBase (fkLookup fk (lkBase + j)).argBase nodes nc lk.args
        hLen hb haLt hNode hArgs gv ctx fuel hFuel,
      evalAtFixedMemo_eq fk nodeBase nodes nc hLen hb hNode ctx lk.multNode fuel hmLt (by omega)]
    have hRestLk' : LookupsAt fk (lkBase + (j + 1)) rest := by
      simpa [Nat.add_assoc] using hRestLk
    by_cases hlast : (j + 1 == lcount) = true
    · simp only [hlast, ↓reduceIte, CompressionFastTiling2.EvalCtxTrie.ofCtx,
        CompressionFastLookup.ExtTrie.get_ofList]
    · simp only [hlast, Bool.false_eq_true, ↓reduceIte]
      by_cases hrem : (rem == 1) = true
      · simp only [hrem, ↓reduceIte, CompressionFastTiling2.EvalCtxTrie.ofCtx,
          CompressionFastLookup.ExtTrie.get_ofList]
        exact ih hrestLb (j + 1) hRestLk' _ (g + 1) k _ _
      · simp only [hrem, Bool.false_eq_true, ↓reduceIte]
        exact ih hrestLb (j + 1) hRestLk' acc g (rem - 1) _ _

/-- Per-circuit alignment invariant tying `fkCircuit fk ci` to `(c, pi)`. -/
private def CircuitAt (fk : FixedKeyBox) (ci : Nat) (c : SysCircuit) (pi : OptIdx) : Prop :=
  let r := fkCircuit fk ci
  r.nodeCount = c.nodeCount ∧
  r.zeroCount = natListLen c.zeros ∧
  r.maxDegree = c.maxDegree ∧
  r.lkCount = sysLookupListLen c.lookups ∧
  r.lookupGroupSize = c.lookupGroupSize ∧
  r.mainWidth = c.mainWidth ∧
  r.prepWidth = c.prepWidth ∧
  r.prepHeight = c.prepHeight ∧
  r.stage2Width = c.stage2Width ∧
  r.prepIdxPlus1 = (match pi with | .noIdx => 0 | .someIdx v => v + 1) ∧
  (∀ k, k < sysNodeListLen c.nodes → fkNode fk (r.nodeBase + k) = sysNodeLookup c.nodes k) ∧
  (∀ k, k < natListLen c.zeros → fkId fk (r.zeroBase + k) = natListLookup c.zeros k) ∧
  LookupsAt fk r.lkBase c.lookups

private def CircuitsAt (fk : FixedKeyBox) : Nat → SysCircuitList → OptIdxList → Prop
  | _, .nil, .nil => True
  | ci, .cons c crest, .cons pi prest =>
    CircuitAt fk ci c pi ∧ CircuitsAt fk (ci + 1) crest prest
  | _, _, _ => False

private def WeightsAt (fk : FixedKeyBox) : Nat → NatList → Prop
  | _, .nil => True
  | ci, .cons wt wrest => fkWeight fk ci = wt ∧ WeightsAt fk (ci + 1) wrest

private theorem oodCompositionFixed_eq (fk : FixedKeyBox) (ci : Nat) (c : SysCircuit) (pi : OptIdx)
    (hShape : circuitShapeOk c = true) (hC : CircuitAt fk ci c pi)
    (ctx : EvalCtx) (lch fch accp naccp alpha : ExtGl) (inorm : Nat) :
    oodCompositionFixed fk (fkCircuit fk ci) ctx lch fch accp naccp alpha inorm =
      oodComposition c.nodes c.nodeCount c.zeros c.lookups c.lookupGroupSize ctx
        lch fch accp naccp alpha inorm := by
  simp only [circuitShapeOk, Bool.and_eq_true, beq_iff_eq] at hShape
  obtain ⟨⟨⟨hLen, hNb⟩, hZb⟩, hLb⟩ := hShape
  obtain ⟨_, hZc, _, hLkc, hK, _, _, _, _, _, hNode, hZero, hLk⟩ := hC
  have hNode' : ∀ k, k < c.nodeCount →
      fkNode fk ((fkCircuit fk ci).nodeBase + k) = sysNodeLookup c.nodes k := fun k hk =>
    hNode k (by omega)
  unfold oodCompositionFixed oodComposition
  dsimp only
  rw [hZc, hLkc, hK,
    foldRootsFixed_eq fk (fkCircuit fk ci).nodeBase (fkCircuit fk ci).zeroBase
      c.nodes c.nodeCount c.zeros hLen hNb hZb hNode' hZero extZero alpha ctx
      (c.nodeCount + 1) (by omega)]
  cases hLks : c.lookups with
  | nil =>
    simp [sysLookupListLen, CompressionFastTiling2.EvalCtxTrie.ofCtx,
      CompressionFastLookup.ExtTrie.get_ofList]
  | cons lk0 lkr =>
    have hne : (sysLookupListLen (.cons lk0 lkr) == 0) = false := by
      simp [sysLookupListLen]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [hLks] at hLb hLk
    have hLk0 : LookupsAt fk ((fkCircuit fk ci).lkBase + 0) (.cons lk0 lkr) := by
      simpa using hLk
    exact logupStepsFoldFixed_eq fk (fkCircuit fk ci).nodeBase (fkCircuit fk ci).lkBase
      c.nodes c.nodeCount (.cons lk0 lkr) hLen hNb hLb hNode' 0 hLk0 _ alpha
      (sysLookupListLen (.cons lk0 lkr)) 0 c.lookupGroupSize c.lookupGroupSize _ _ _ _ _ ctx
      (c.nodeCount + 1) (by omega)

private def ActiveCircsAligned (fk : FixedKeyBox) :
    NatList → SysCircuitList → OptIdxList → Prop
  | .nil, .nil, .nil => True
  | .cons ci crest, .cons c ctail, .cons pi ptail =>
    circuitShapeOk c = true ∧ CircuitAt fk ci c pi ∧ ActiveCircsAligned fk crest ctail ptail
  | _, _, _ => False

private theorem oodLoopFixed_eq (fk : FixedKeyBox) (circIds : NatList) (circs : SysCircuitList)
    (prepIndices : OptIdxList) (hAl : ActiveCircsAligned fk circIds circs prepIndices)
    (logDegrees : NatList) (accs : ExtGlList) (stage1 stage2 : OpenedRound)
    (prepOpt : PreprocessedOpt) (qOpened : OpenedRound) (accp lch fch alpha zeta : ExtGl) :
    oodLoopFixed fk circIds prepIndices logDegrees accs stage1 stage2 prepOpt qOpened
      accp lch fch alpha zeta =
      oodLoop circs prepIndices logDegrees accs stage1 stage2 prepOpt qOpened
        accp lch fch alpha zeta := by
  induction circIds generalizing circs prepIndices logDegrees accs stage1 stage2 prepOpt qOpened accp with
  | nil =>
    cases circs with
    | cons _ _ => cases hAl
    | nil =>
      cases prepIndices with
      | cons _ _ => cases hAl
      | nil => rfl
  | cons ci rest ih =>
    cases circs with
    | nil => cases hAl
    | cons c ctail =>
      cases prepIndices with
      | nil => cases hAl
      | cons pi ptail =>
        obtain ⟨hShape, hC, hRest⟩ := hAl
        have ⟨_, _, hMd, _, _, hMw, hPw, hPh, hS2w, _, _, _, _⟩ := hC
        unfold oodLoopFixed oodLoop
        cases logDegrees with
        | nil => rfl
        | cons ld ldRest =>
        cases accs with
        | nil => rfl
        | cons naccp accRest =>
        cases stage1 with
        | nil => rfl
        | cons s1m s1Rest =>
        cases s1m with
        | nil => rfl
        | cons main s1m1 =>
        cases s1m1 with
        | nil => rfl
        | cons mainNext s1m2 =>
        cases s1m2 with
        | cons _ _ => rfl
        | nil =>
        cases stage2 with
        | nil => rfl
        | cons s2m s2Rest =>
        cases s2m with
        | nil => rfl
        | cons s2row s2m1 =>
        cases s2m1 with
        | nil => rfl
        | cons s2next s2m2 =>
        cases s2m2 with
        | cons _ _ => rfl
        | nil =>
        cases qOpened with
        | nil => rfl
        | cons qm qRest =>
        cases qm with
        | nil => rfl
        | cons qrow qm1 =>
        cases qm1 with
        | cons _ _ => rfl
        | nil =>
          dsimp only
          rw [hMw, hS2w, hPw, hPh, hMd]
          by_cases hld : ld ≥ 32
          · simp only [hld, ↓reduceIte]
          · simp only [hld, ↓reduceIte]
            by_cases hpr : ((oodPrepRows prepOpt pi).ok == 0) = true
            · simp only [hpr, ↓reduceIte]
            · simp only [hpr, Bool.false_eq_true, ↓reduceIte]
              by_cases hw1 : (extGlListLen main != c.mainWidth || extGlListLen mainNext != c.mainWidth) = true
              · simp only [hw1, ↓reduceIte]
              · simp only [hw1, Bool.false_eq_true, ↓reduceIte]
                by_cases hw2 : (extGlListLen s2row != c.stage2Width || extGlListLen s2next != c.stage2Width) = true
                · simp only [hw2, ↓reduceIte]
                · simp only [hw2, Bool.false_eq_true, ↓reduceIte]
                  by_cases hw3 : (extGlListLen (oodPrepRows prepOpt pi).prep != c.prepWidth ||
                      extGlListLen (oodPrepRows prepOpt pi).prepNext != c.prepWidth) = true
                  · simp only [hw3, ↓reduceIte]
                  · simp only [hw3, Bool.false_eq_true, ↓reduceIte]
                    by_cases hz : (extIsZero (extSub (traceSelectors zeta ld).zetaPowN extOne) == 1) = true
                    · simp only [hz, ↓reduceIte]
                    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
                      by_cases hph : (c.prepHeight != 0 && glPow2 ld != c.prepHeight) = true
                      · simp only [hph, ↓reduceIte]
                      · simp only [hph, Bool.false_eq_true, ↓reduceIte]
                        rw [oodCompositionFixed_eq fk ci c pi hShape hC]
                        by_cases hq : (extGlListLen qrow != quotientDegreeOf c.maxDegree +
                            quotientDegreeOf c.maxDegree + quotientDegreeOf c.maxDegree) = true
                        · simp only [hq, ↓reduceIte]
                        · simp only [hq, Bool.false_eq_true, ↓reduceIte]
                          split
                          · rfl
                          · exact ih ctail ptail hRest ldRest accRest s1Rest s2Rest
                              (oodPrepRows prepOpt pi).nextOpt qRest naccp

private theorem selectActiveFixed_spec (fk : FixedKeyBox) (ci : Nat)
    (circs : SysCircuitList) (preps : OptIdxList)
    (hShape : circuitsShapeOk circs = true) (hCs : CircuitsAt fk ci circs preps)
    (active : NatList) :
    let res := selectActiveFixed fk ci (sysCircuitListLen circs) active
    let ac := selectActiveCircuits circs active
    let ap := selectActivePrep preps active
    (res.ok == 0) = (ac.ok == 0 || ap.ok == 0) ∧
    (res.ok ≠ 0 →
      natListLen res.circIds = sysCircuitListLen ac.circuits ∧
      res.prepIndices = ap.prepIndices ∧
      ActiveCircsAligned fk res.circIds ac.circuits ap.prepIndices) := by
  induction circs generalizing ci preps active with
  | nil =>
    cases preps with
    | cons _ _ => cases hCs
    | nil =>
      cases active with
      | nil => simp [selectActiveFixed, selectActiveCircuits, selectActivePrep, sysCircuitListLen,
          natListLen, ActiveCircsAligned]
      | cons _ _ => simp [selectActiveFixed, selectActiveCircuits, selectActivePrep, sysCircuitListLen]
  | cons c crest ih =>
    cases preps with
    | nil => cases hCs
    | cons pi prest =>
      simp only [circuitsShapeOk, Bool.and_eq_true] at hShape
      obtain ⟨hC, hRest⟩ := hCs
      have hPh := hC.2.2.2.2.2.2.2.1
      have hPi := hC.2.2.2.2.2.2.2.2.2.1
      have hlen : sysCircuitListLen (.cons c crest) = sysCircuitListLen crest + 1 := by
        simp [sysCircuitListLen]; omega
      rw [hlen]
      cases active with
      | nil =>
        simp [selectActiveFixed, selectActiveCircuits, selectActivePrep]
      | cons b arest =>
        unfold selectActiveFixed selectActiveCircuits selectActivePrep
        dsimp only
        by_cases hb : (b == 0) = true
        · simp only [hb, ↓reduceIte, hPh, hPi]
          cases pi with
          | noIdx =>
            simp only [bne_self_eq_false, Bool.or_false]
            by_cases hph0 : (c.prepHeight != 0) = true
            · simp [hph0]
            · simp only [hph0, Bool.false_eq_true, ↓reduceIte]
              exact ih (ci + 1) prest hShape.2 hRest arest
          | someIdx v =>
            have hne : (v + 1 != 0) = true := by simp
            simp [hne]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, hPi]
          obtain ⟨hok, hrest⟩ := ih (ci + 1) prest hShape.2 hRest arest
          refine ⟨by simpa using hok, fun hnz => ?_⟩
          obtain ⟨hLenEq, hPrepEq, hAl⟩ := hrest hnz
          refine ⟨by simp [natListLen, sysCircuitListLen, hLenEq], ?_, ⟨hShape.1, hC, hAl⟩⟩
          cases pi <;> simp [hPrepEq]

private theorem shardRowsCheckFixed_eq (fk : FixedKeyBox) (ci : Nat) (weights : NatList)
    (hW : WeightsAt fk ci weights) (active lds : NatList) :
    shardRowsCheckFixed fk ci (natListLen weights) active lds =
      shardRowsCheck weights active lds := by
  induction weights generalizing ci active lds with
  | nil => rfl
  | cons wt wrest ih =>
    obtain ⟨hw0, hwr⟩ := hW
    have hlen : natListLen (.cons wt wrest) = natListLen wrest + 1 := by
      simp [natListLen]; omega
    rw [hlen]
    cases active with
    | nil => rfl
    | cons b arest =>
      unfold shardRowsCheckFixed shardRowsCheck
      dsimp only
      by_cases hb : (b != 0 && b != 1) = true
      · simp [hb]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        by_cases hb0 : (b == 0) = true
        · simp only [hb0, ↓reduceIte]
          exact ih (ci + 1) hwr arest lds
        · simp only [hb0, Bool.false_eq_true, ↓reduceIte]
          cases lds with
          | nil => rfl
          | cons ld lrest =>
            by_cases hld : ld > 32
            · simp [hld]
            · simp only [hld, ↓reduceIte, hw0, ih (ci + 1) hwr arest lrest]

private theorem batchRowsOkFixed_eq (fk : FixedKeyBox) (weights : NatList)
    (hW : WeightsAt fk 0 weights) (headers : ShardHeaderList) (acc : Nat) :
    batchRowsOkFixed fk (natListLen weights) headers acc = batchRowsOk weights headers acc := by
  induction headers generalizing acc with
  | nil => rfl
  | cons h rest ih =>
    unfold batchRowsOkFixed batchRowsOk
    rw [shardRowsCheckFixed_eq fk 0 weights hW h.active h.logDegrees]
    dsimp only
    split
    · exact ih _
    · rfl

private theorem shardBudgetRowsFixed_eq (fk : FixedKeyBox) (ci : Nat)
    (circs : SysCircuitList) (preps : OptIdxList) (hCs : CircuitsAt fk ci circs preps)
    (active lds : NatList) :
    shardBudgetRowsFixed fk ci (sysCircuitListLen circs) active lds =
      shardBudgetRows circs active lds := by
  induction circs generalizing ci preps active lds with
  | nil => rfl
  | cons c crest ih =>
    cases preps with
    | nil => cases hCs
    | cons pi prest =>
      obtain ⟨hC, hRest⟩ := hCs
      have hLkc := hC.2.2.2.1
      have hlen : sysCircuitListLen (.cons c crest) = sysCircuitListLen crest + 1 := by
        simp [sysCircuitListLen]; omega
      rw [hlen]
      cases active with
      | nil => rfl
      | cons b arest =>
        unfold shardBudgetRowsFixed shardBudgetRows
        dsimp only
        by_cases hb0 : (b == 0) = true
        · simp only [hb0, ↓reduceIte]
          exact ih (ci + 1) prest hRest arest lds
        · simp only [hb0, Bool.false_eq_true, ↓reduceIte]
          cases lds with
          | nil => rfl
          | cons ld lrest =>
            dsimp only
            rw [ih (ci + 1) prest hRest arest lrest, hLkc, budgetLookupLenAux_eq, Nat.add_zero]

private theorem batchBudgetRowsFixed_eq (fk : FixedKeyBox)
    (circs : SysCircuitList) (preps : OptIdxList) (hCs : CircuitsAt fk 0 circs preps)
    (headers : ShardHeaderList) :
    batchBudgetRowsFixed fk (sysCircuitListLen circs) headers = batchBudgetRows circs headers := by
  induction headers with
  | nil => rfl
  | cons h rest ih =>
    simp only [batchBudgetRowsFixed, batchBudgetRows]
    rw [shardBudgetRowsFixed_eq fk 0 circs preps hCs h.active h.logDegrees, ih]

private theorem shardPinsOkFixed_eq (fk : FixedKeyBox) (ci : Nat)
    (circs : SysCircuitList) (preps : OptIdxList) (hCs : CircuitsAt fk ci circs preps)
    (active : NatList) (pins : ExtGlListList) :
    shardPinsOkFixed fk ci (sysCircuitListLen circs) active pins =
      shardPinsOk circs preps active pins := by
  induction circs generalizing ci preps active pins with
  | nil =>
    cases preps with
    | cons _ _ => cases hCs
    | nil => rfl
  | cons c crest ih =>
    cases preps with
    | nil => cases hCs
    | cons pi prest =>
      obtain ⟨hC, hRest⟩ := hCs
      have hMw := hC.2.2.2.2.2.1
      have hPw := hC.2.2.2.2.2.2.1
      have hPi := hC.2.2.2.2.2.2.2.2.2.1
      have hlen : sysCircuitListLen (.cons c crest) = sysCircuitListLen crest + 1 := by
        simp [sysCircuitListLen]; omega
      rw [hlen]
      cases active with
      | nil => rfl
      | cons b arest =>
        unfold shardPinsOkFixed shardPinsOk
        dsimp only
        by_cases hb0 : (b == 0) = true
        · simp only [hb0, ↓reduceIte]
          exact ih (ci + 1) prest hRest arest pins
        · simp only [hb0, Bool.false_eq_true, ↓reduceIte]
          cases pins with
          | nil => rfl
          | cons row rows =>
            have hPinW : (if (fkCircuit fk ci).prepIdxPlus1 == 0 then (fkCircuit fk ci).mainWidth
                else (fkCircuit fk ci).prepWidth + (fkCircuit fk ci).mainWidth) = pinnedWidth c pi := by
              rw [hPi, hMw, hPw]
              cases pi <;> simp [pinnedWidth]
            rw [hPinW]
            by_cases hl : (extGlListLen row != pinnedWidth c pi) = true
            · simp [hl]
            · simp only [hl, Bool.false_eq_true, ↓reduceIte]
              exact ih (ci + 1) prest hRest arest rows

private theorem pinsOkFixed_eq (fk : FixedKeyBox)
    (circs : SysCircuitList) (preps : OptIdxList) (hCs : CircuitsAt fk 0 circs preps)
    (headers : ShardHeaderList) (pinned : OpenedRound) :
    pinsOkFixed fk (sysCircuitListLen circs) headers pinned =
      pinsOk circs preps headers pinned := by
  induction headers generalizing pinned with
  | nil => rfl
  | cons h hrest ih =>
    cases pinned with
    | nil => rfl
    | cons pins prest =>
      simp only [pinsOkFixed, pinsOk]
      rw [shardPinsOkFixed_eq fk 0 circs preps hCs h.active pins]
      by_cases hok : (shardPinsOk circs preps h.active pins == 0) = true
      · simp [hok]
      · simp only [hok, Bool.false_eq_true, ↓reduceIte]
        exact ih prest

private theorem splitPinsFixed_eq (fk : FixedKeyBox) (circIds : NatList) (circs : SysCircuitList)
    (aprep : OptIdxList) (hAl : ActiveCircsAligned fk circIds circs aprep)
    (pins : ExtGlListList) :
    splitPinsFixed fk circIds aprep pins = splitPins circs aprep pins := by
  induction circIds generalizing circs aprep pins with
  | nil =>
    cases circs with
    | cons _ _ => cases hAl
    | nil => rfl
  | cons ci crest ih =>
    cases circs with
    | nil => cases hAl
    | cons c ctail =>
      cases aprep with
      | nil => cases hAl
      | cons prep prest =>
        obtain ⟨_, hC, hRest⟩ := hAl
        have hPw := hC.2.2.2.2.2.2.1
        cases pins with
        | nil => rfl
        | cons row rows =>
          simp only [splitPinsFixed, splitPins]
          rw [ih ctail prest hRest rows]
          cases prep <;> simp [hPw]

private theorem pinnedOpeningsFixed_eq (fk : FixedKeyBox) (pinning : Nat) (z0 : ExtGl)
    (logDegrees : NatList) (logBlowup : Nat) (circIds : NatList) (circs : SysCircuitList)
    (aprep : OptIdxList) (hAl : ActiveCircsAligned fk circIds circs aprep)
    (pins : ExtGlListList) (stage1 : OpenedRound) (prepOpt : PreprocessedOpt) :
    pinnedOpeningsFixed fk pinning z0 logDegrees logBlowup circIds aprep pins stage1 prepOpt =
      pinnedOpenings pinning z0 logDegrees logBlowup circs aprep pins stage1 prepOpt := by
  simp only [pinnedOpeningsFixed, pinnedOpenings, splitPinsFixed_eq fk circIds circs aprep hAl pins]
  rfl

private theorem flattenLookups_spec (fk : FixedKeyBox) (idBase lkBase : Nat)
    (lks : SysLookupList)
    (hId : ∀ k, k < natListLen (flattenLookups idBase lks).1 →
      fkId fk (idBase + k) = natListLookup (flattenLookups idBase lks).1 k)
    (hLk : ∀ k, k < sysLookupListLen lks →
      fkLookup fk (lkBase + k) = fixedLookupListLookup (flattenLookups idBase lks).2 k) :
    LookupsAt fk lkBase lks := by
  induction lks generalizing idBase lkBase with
  | nil => trivial
  | cons lk rest ih =>
    unfold LookupsAt
    have h0 : fkLookup fk lkBase = { multNode := lk.multNode, argBase := idBase, argCount := natListLen lk.args } := by
      have := hLk 0 (by simp [sysLookupListLen]; omega)
      simpa [flattenLookups, fixedLookupListLookup] using this
    rw [h0]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro k hk
      have hlen : k < natListLen (natListAppend lk.args (flattenLookups (idBase + natListLen lk.args) rest).1) := by
        have hApp : ∀ a b, natListLen (natListAppend a b) = natListLen a + natListLen b := by
          intro a b; induction a with
          | nil => simp [natListAppend, natListLen]
          | cons _ r ihr => simp [natListAppend, natListLen, ihr]; omega
        rw [hApp]; omega
      have hid := hId k (by simpa [flattenLookups] using hlen)
      simpa [flattenLookups, natListLookup_append_left lk.args _ hk] using hid
    · apply ih (idBase + natListLen lk.args) (lkBase + 1)
      · intro k hk
        have hApp : ∀ a b, natListLen (natListAppend a b) = natListLen a + natListLen b := by
          intro a b; induction a with
          | nil => simp [natListAppend, natListLen]
          | cons _ r ihr => simp [natListAppend, natListLen, ihr]; omega
        have hlt : natListLen lk.args + k <
            natListLen (flattenLookups idBase (.cons lk rest)).1 := by
          simp only [flattenLookups, hApp]; omega
        have hid := hId (natListLen lk.args + k) hlt
        simpa [flattenLookups, Nat.add_assoc, natListLookup_append_right] using hid
      · intro k hk
        have hlt : k + 1 < sysLookupListLen (.cons lk rest) := by
          simp [sysLookupListLen]; omega
        have hlk := hLk (k + 1) hlt
        simpa [flattenLookups, Nat.add_assoc, Nat.add_comm 1 k, fixedLookupListLookup] using hlk

private theorem natListLen_append (a b : NatList) :
    natListLen (natListAppend a b) = natListLen a + natListLen b := by
  induction a with
  | nil => simp [natListAppend, natListLen]
  | cons _ r ih => simp [natListAppend, natListLen, ih]; omega

private theorem sysNodeListLen_append (a b : SysNodeList) :
    sysNodeListLen (sysNodeListAppend a b) = sysNodeListLen a + sysNodeListLen b := by
  induction a with
  | nil => simp [sysNodeListAppend, sysNodeListLen]
  | cons _ r ih => simp [sysNodeListAppend, sysNodeListLen, ih]; omega

private def optIdxPlus1 : OptIdx → Nat
  | .noIdx => 0
  | .someIdx v => v + 1

private theorem flattenCircuits_spec (fk : FixedKeyBox) (nodeBase idBase lkBase ci : Nat)
    (circs : SysCircuitList) (preps : OptIdxList)
    (hLenEq : optIdxListLen preps = sysCircuitListLen circs)
    (hNode : ∀ k, k < sysNodeListLen (flattenCircuits nodeBase idBase lkBase circs preps).1 →
      fkNode fk (nodeBase + k) = sysNodeLookup (flattenCircuits nodeBase idBase lkBase circs preps).1 k)
    (hId : ∀ k, k < natListLen (flattenCircuits nodeBase idBase lkBase circs preps).2.1 →
      fkId fk (idBase + k) = natListLookup (flattenCircuits nodeBase idBase lkBase circs preps).2.1 k)
    (hLk : ∀ k, k < fixedLookupListLen (flattenCircuits nodeBase idBase lkBase circs preps).2.2.1 →
      fkLookup fk (lkBase + k) =
        fixedLookupListLookup (flattenCircuits nodeBase idBase lkBase circs preps).2.2.1 k)
    (hCirc : ∀ k, k < sysCircuitListLen circs →
      fkCircuit fk (ci + k) =
        fixedCircuitListLookup (flattenCircuits nodeBase idBase lkBase circs preps).2.2.2 k) :
    CircuitsAt fk ci circs preps := by
  induction circs generalizing nodeBase idBase lkBase ci preps with
  | nil =>
    cases preps with
    | nil => trivial
    | cons _ _ => simp [optIdxListLen, sysCircuitListLen] at hLenEq
  | cons c crest ih =>
    cases preps with
    | nil => simp [optIdxListLen, sysCircuitListLen] at hLenEq; omega
    | cons pi prest =>
      simp only [optIdxListLen, sysCircuitListLen] at hLenEq
      have hLenRest : optIdxListLen prest = sysCircuitListLen crest := by omega
      have hCirc0 : fkCircuit fk ci =
          { nodeBase := nodeBase, nodeCount := c.nodeCount
            zeroBase := idBase, zeroCount := natListLen c.zeros
            maxDegree := c.maxDegree
            lkBase := lkBase, lkCount := sysLookupListLen c.lookups
            lookupGroupSize := c.lookupGroupSize
            mainWidth := c.mainWidth, prepWidth := c.prepWidth
            prepHeight := c.prepHeight, stage2Width := c.stage2Width
            prepIdxPlus1 := optIdxPlus1 pi } := by
        have h0 := hCirc 0 (by simp [sysCircuitListLen]; omega)
        simp only [Nat.add_zero] at h0
        rw [h0]
        cases pi <;> rfl
      let fl := flattenLookups (idBase + natListLen c.zeros) c.lookups
      let idsHere := natListAppend c.zeros fl.1
      let tail := flattenCircuits (nodeBase + sysNodeListLen c.nodes)
        (idBase + natListLen idsHere) (lkBase + sysLookupListLen c.lookups) crest prest
      have hIdEq : (flattenCircuits nodeBase idBase lkBase (.cons c crest) (.cons pi prest)).2.1 =
          natListAppend idsHere tail.2.1 := rfl
      have hLkEq : (flattenCircuits nodeBase idBase lkBase (.cons c crest) (.cons pi prest)).2.2.1 =
          fixedLookupListAppend fl.2 tail.2.2.1 := rfl
      have hNodeEq : (flattenCircuits nodeBase idBase lkBase (.cons c crest) (.cons pi prest)).1 =
          sysNodeListAppend c.nodes tail.1 := rfl
      refine ⟨?_, ?_⟩
      · unfold CircuitAt
        rw [hCirc0]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by cases pi <;> rfl, ?_, ?_, ?_⟩
        · intro k hk
          have hlt : k < sysNodeListLen (sysNodeListAppend c.nodes tail.1) := by
            rw [sysNodeListLen_append]; omega
          have := hNode k (by rw [hNodeEq]; exact hlt)
          rw [hNodeEq, sysNodeLookup_append_left c.nodes tail.1 hk] at this
          exact this
        · intro k hk
          have hlt : k < natListLen (natListAppend idsHere tail.2.1) := by
            rw [natListLen_append, natListLen_append]; omega
          have := hId k (by rw [hIdEq]; exact hlt)
          rw [hIdEq, natListLookup_append_left idsHere tail.2.1 (by rw [natListLen_append]; omega),
            natListLookup_append_left c.zeros fl.1 hk] at this
          exact this
        · apply flattenLookups_spec fk (idBase + natListLen c.zeros) lkBase c.lookups
          · intro k hk
            have hk' : k < natListLen fl.1 := hk
            have hIdsLen : natListLen idsHere = natListLen c.zeros + natListLen fl.1 :=
              natListLen_append c.zeros fl.1
            have hlt : natListLen c.zeros + k < natListLen (natListAppend idsHere tail.2.1) := by
              rw [natListLen_append, hIdsLen]; omega
            have := hId (natListLen c.zeros + k) (by rw [hIdEq]; exact hlt)
            rw [hIdEq, natListLookup_append_left idsHere tail.2.1 (by rw [hIdsLen]; omega),
              natListLookup_append_right c.zeros fl.1 k] at this
            simpa [Nat.add_assoc] using this
          · intro k hk
            have hflLen : fixedLookupListLen fl.2 = sysLookupListLen c.lookups :=
              flattenLookups_len (idBase + natListLen c.zeros) c.lookups
            have hlt : k < fixedLookupListLen (fixedLookupListAppend fl.2 tail.2.2.1) := by
              have hApp : ∀ a b, fixedLookupListLen (fixedLookupListAppend a b) =
                  fixedLookupListLen a + fixedLookupListLen b := by
                intro a b; induction a with
                | nil => simp [fixedLookupListAppend, fixedLookupListLen]
                | cons _ r ihr => simp [fixedLookupListAppend, fixedLookupListLen, ihr]; omega
              rw [hApp, hflLen]; omega
            have := hLk k (by rw [hLkEq]; exact hlt)
            rw [hLkEq, fixedLookupListLookup_append_left fl.2 tail.2.2.1 (by omega)] at this
            exact this
      · apply ih (nodeBase + sysNodeListLen c.nodes) (idBase + natListLen idsHere)
          (lkBase + sysLookupListLen c.lookups) (ci + 1) prest hLenRest
        · intro k hk
          have hk' : k < sysNodeListLen tail.1 := hk
          have hlt : sysNodeListLen c.nodes + k < sysNodeListLen (sysNodeListAppend c.nodes tail.1) := by
            rw [sysNodeListLen_append]; omega
          have := hNode (sysNodeListLen c.nodes + k) (by rw [hNodeEq]; exact hlt)
          rw [hNodeEq, sysNodeLookup_append_right c.nodes tail.1 k] at this
          simpa [Nat.add_assoc] using this
        · intro k hk
          have hk' : k < natListLen tail.2.1 := hk
          have hAll : natListLen (natListAppend idsHere tail.2.1) =
              natListLen idsHere + natListLen tail.2.1 := natListLen_append idsHere tail.2.1
          have hlt : natListLen idsHere + k < natListLen (natListAppend idsHere tail.2.1) := by
            omega
          have := hId (natListLen idsHere + k) (by rw [hIdEq]; exact hlt)
          rw [hIdEq, natListLookup_append_right idsHere tail.2.1 k] at this
          simpa [Nat.add_assoc] using this
        · intro k hk
          have hk' : k < fixedLookupListLen tail.2.2.1 := hk
          have hflLen : fixedLookupListLen fl.2 = sysLookupListLen c.lookups :=
            flattenLookups_len (idBase + natListLen c.zeros) c.lookups
          have hApp : ∀ a b, fixedLookupListLen (fixedLookupListAppend a b) =
              fixedLookupListLen a + fixedLookupListLen b := by
            intro a b; induction a with
            | nil => simp [fixedLookupListAppend, fixedLookupListLen]
            | cons _ r ihr => simp [fixedLookupListAppend, fixedLookupListLen, ihr]; omega
          have hlt : sysLookupListLen c.lookups + k <
              fixedLookupListLen (fixedLookupListAppend fl.2 tail.2.2.1) := by
            rw [hApp, hflLen]; omega
          have := hLk (sysLookupListLen c.lookups + k) (by rw [hLkEq]; exact hlt)
          rw [hLkEq, ← hflLen, fixedLookupListLookup_append_right fl.2 tail.2.2.1 k, hflLen] at this
          simpa [Nat.add_assoc] using this
        · intro k hk
          have hlt : k + 1 < sysCircuitListLen (.cons c crest) := by
            simp [sysCircuitListLen]; omega
          have := hCirc (k + 1) hlt
          simpa [flattenCircuits, Nat.add_assoc, Nat.add_comm 1 k, fixedCircuitListLookup] using this

private theorem weightsAt_of_lookup (fk : FixedKeyBox) (weights : NatList) (ci : Nat)
    (h : ∀ k, k < natListLen weights → fkWeight fk (ci + k) = natListLookup weights k) :
    WeightsAt fk ci weights := by
  induction weights generalizing ci with
  | nil => trivial
  | cons wt wrest ih =>
    refine ⟨?_, ih (ci + 1) ?_⟩
    · have := h 0 (by simp [natListLen]; omega)
      simpa [natListLookup] using this
    · intro k hk
      have := h (k + 1) (by simp [natListLen]; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k, natListLookup] using this

private theorem weights_len_eq (circuits : SysCircuitList) (checkUnseg : Bool) :
    natListLen (analyzeVkCircuitsV2 circuits checkUnseg).weights = sysCircuitListLen circuits := by
  induction circuits with
  | nil => rfl
  | cons c rest ih =>
    simp [analyzeVkCircuitsV2, natListLen, sysCircuitListLen, ih]

private theorem ofVkBytes_prepCap (vkBytes : ByteList) (sys : SysKey)
    (hPrep : prepCommitShapeOk sys.prepCommit = true) :
    fkPrepCapList (FixedKeyBox.ofVkBytes vkBytes sys) = optCommitCap sys.prepCommit ∧
    (∀ po : PreprocessedOpt,
      (match fkHasCommit (FixedKeyBox.ofVkBytes vkBytes sys), po with
       | 0, .noPreprocessed => 1
       | _ + 1, .somePreprocessed _ => 1
       | _, _ => 0) =
      (match sys.prepCommit, po with
       | .noCommit, .noPreprocessed => 1
       | .someCommit _, .somePreprocessed _ => 1
       | _, _ => 0)) := by
  cases hp : sys.prepCommit with
  | noCommit =>
    refine ⟨by simp [fkPrepCapList, fkHasCommit, fkMeta, FixedKeyBox.ofVkBytes, FixedKeyData.ofVkBytes,
      prepCapLimbsOf, hp, buildMetaList, natListLookup, optCommitCap], ?_⟩
    intro po
    cases po <;> simp [fkHasCommit, fkMeta, FixedKeyBox.ofVkBytes, FixedKeyData.ofVkBytes,
      prepCapLimbsOf, hp, buildMetaList, natListLookup]
  | someCommit cap =>
    rw [hp] at hPrep
    cases cap with
    | nil => cases hPrep
    | cons d rest =>
      cases rest with
      | cons _ _ => cases hPrep
      | nil =>
        refine ⟨by simp [fkPrepCapList, fkHasCommit, fkPrepCap, fkMeta, FixedKeyBox.ofVkBytes,
          FixedKeyData.ofVkBytes, prepCapLimbsOf, hp, buildMetaList, natListLookup, u64ListLookup,
          optCommitCap], ?_⟩
        intro po
        cases po <;> simp [fkHasCommit, fkMeta, FixedKeyBox.ofVkBytes, FixedKeyData.ofVkBytes,
          prepCapLimbsOf, hp, buildMetaList, natListLookup]

private theorem fkNodeListLookup_eq (idx : Nat) (xs : SysNodeList) :
    fkNodeListLookup idx xs = sysNodeLookup xs idx := by
  induction idx generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih =>
    cases xs with
    | nil => rfl
    | cons _ rest => exact ih rest

private theorem fkLookupListLookup_eq (idx : Nat) (xs : FixedLookupList) :
    fkLookupListLookup idx xs = fixedLookupListLookup xs idx := by
  induction idx generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih =>
    cases xs with
    | nil => rfl
    | cons _ rest => exact ih rest

private theorem ofVkBytes_circuitsAt (vkBytes : ByteList) (sys : SysKey)
    (hLenEq : optIdxListLen sys.prepIndices = sysCircuitListLen sys.circuits) :
    CircuitsAt (FixedKeyBox.ofVkBytes vkBytes sys) 0 sys.circuits sys.prepIndices := by
  apply flattenCircuits_spec (FixedKeyBox.ofVkBytes vkBytes sys) 0 0 0 0 sys.circuits sys.prepIndices
    hLenEq
  · intro k _; simp [fkNode, fkNodeListLookup_eq, FixedKeyBox.ofVkBytes, FixedKeyData.ofVkBytes]
  · intro k _; simp [fkId, FixedKeyBox.ofVkBytes, FixedKeyData.ofVkBytes]
  · intro k _; simp [fkLookup, fkLookupListLookup_eq, FixedKeyBox.ofVkBytes, FixedKeyData.ofVkBytes]
  · intro k _; simp [fkCircuit, FixedKeyBox.ofVkBytes, FixedKeyData.ofVkBytes]

private theorem ofVkBytes_tlimbs (vkBytes : ByteList) (sys : SysKey) :
    fkTlimbsLoop (FixedKeyBox.ofVkBytes vkBytes sys) 0
      (fkNumTlimbs (FixedKeyBox.ofVkBytes vkBytes sys)) = sys.transcriptLimbs := by
  have hNum : fkNumTlimbs (FixedKeyBox.ofVkBytes vkBytes sys) = u64ListLen sys.transcriptLimbs := rfl
  rw [hNum]
  apply u64ListLookup_loop_eq sys.transcriptLimbs 0 (FixedKeyBox.ofVkBytes vkBytes sys)
  intro j _; simp [fkTlimb, FixedKeyBox.ofVkBytes, FixedKeyData.ofVkBytes]

private theorem ofVkBytes_romWidths (vkBytes : ByteList) (sys : SysKey) :
    fkRomWidthsLoop (FixedKeyBox.ofVkBytes vkBytes sys) 0
      (fkNumRomWidths (FixedKeyBox.ofVkBytes vkBytes sys)) =
      (analyzeVkCircuitsV2 sys.circuits true).romWidths := by
  have hNum : fkNumRomWidths (FixedKeyBox.ofVkBytes vkBytes sys) =
      natListLen (analyzeVkCircuitsV2 sys.circuits true).romWidths := rfl
  rw [hNum]
  apply natListLookup_romWidthsLoop_eq (analyzeVkCircuitsV2 sys.circuits true).romWidths 0
    (FixedKeyBox.ofVkBytes vkBytes sys)
  intro j _; simp [fkRomWidth, FixedKeyBox.ofVkBytes, FixedKeyData.ofVkBytes]

theorem batchChallengesFixed_eq (vkBytes : ByteList) (sys : SysKey)
    (hAdm : FixedKeyData.admitted sys = true)
    (headers : ShardHeaderList) (messages : BatchMessageList) (pinned : OpenedRound) :
    batchChallengesFixed (FixedKeyBox.ofVkBytes vkBytes sys) headers messages pinned =
      batchChallenges sys headers messages pinned := by
  simp only [FixedKeyData.admitted, Bool.and_eq_true, beq_iff_eq] at hAdm
  have hPrep := hAdm.1.1.1.1.1.1.1.1.1.1.1
  have hLenEq := hAdm.1.1.1.1.1.1.1.1.1.1.2
  have hCs := ofVkBytes_circuitsAt vkBytes sys hLenEq
  have ⟨hCap, _⟩ := ofVkBytes_prepCap vkBytes sys hPrep
  have hTl := ofVkBytes_tlimbs vkBytes sys
  have hPin : (fkParams (FixedKeyBox.ofVkBytes vkBytes sys)).pinning = sys.params.pinning := rfl
  have hNc : fkNumCircuits (FixedKeyBox.ofVkBytes vkBytes sys) = sysCircuitListLen sys.circuits := rfl
  unfold batchChallengesFixed batchChallenges
  dsimp only
  rw [hCap, hTl, hPin, hNc, pinsOkFixed_eq _ sys.circuits sys.prepIndices hCs headers pinned]
  rfl

theorem rowBudgetOkFixed_eq (vkBytes : ByteList) (sys : SysKey)
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor : Nat) (headers : ShardHeaderList) :
    rowBudgetOkFixed (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor headers =
      rowBudgetOkWithFloor enforceFloor sys headers := by
  simp only [FixedKeyData.admitted, Bool.and_eq_true, beq_iff_eq] at hAdm
  have hLenEq := hAdm.1.1.1.1.1.1.1.1.1.1.2
  have hCs := ofVkBytes_circuitsAt vkBytes sys hLenEq
  have hP : fkParams (FixedKeyBox.ofVkBytes vkBytes sys) = sys.params := rfl
  have hMl : fkMsgLen (FixedKeyBox.ofVkBytes vkBytes sys) = messageLenMax sys.circuits 3 := rfl
  have hNc : fkNumCircuits (FixedKeyBox.ofVkBytes vkBytes sys) = sysCircuitListLen sys.circuits := rfl
  have hLt : fkLookupsTotal (FixedKeyBox.ofVkBytes vkBytes sys) = lookupsTotal sys.circuits := rfl
  unfold rowBudgetOkFixed rowBudgetOkWithFloor
  rw [hP, hMl, hNc, hLt, batchBudgetRowsFixed_eq _ sys.circuits sys.prepIndices hCs headers]

theorem verifyShardFixed_eq (vkBytes : ByteList) (sys : SysKey)
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor : Nat) (header : ShardHeader) (shard : Nat) (proof : ShardProof)
    (input : ByteList) (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    verifyShardFixed (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor header shard proof input
      lch fch z0 pins =
      verifyShardWithFloor enforceFloor sys header shard proof input lch fch z0 pins := by
  simp only [FixedKeyData.admitted, Bool.and_eq_true, beq_iff_eq] at hAdm
  have hPrep := hAdm.1.1.1.1.1.1.1.1.1.1.1
  have hLenEq := hAdm.1.1.1.1.1.1.1.1.1.1.2
  have hShape := hAdm.1.1.1.1.1.1.1.1.1.2
  have hCs := ofVkBytes_circuitsAt vkBytes sys hLenEq
  have ⟨hCap, hMatch⟩ := ofVkBytes_prepCap vkBytes sys hPrep
  have hP : fkParams (FixedKeyBox.ofVkBytes vkBytes sys) = sys.params := rfl
  have hNc : fkNumCircuits (FixedKeyBox.ofVkBytes vkBytes sys) = sysCircuitListLen sys.circuits := rfl
  unfold verifyShardFixed verifyShardWithFloor
  dsimp only
  rw [hP, hNc]
  by_cases h1 : (sys.params.capHeight != 0) = true; · simp [h1]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : (sys.params.maxLogArity == 0 || sys.params.maxLogArity > 3) = true; · simp [h2]
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (decide (sys.params.logBlowup < 1) || decide (sys.params.numQueries < 1) ||
      decide (sys.params.commitPowBits > 32) || decide (sys.params.queryPowBits > 32)) = true
  · simp only [h3, ↓reduceIte]
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  by_cases h4 : (enforceFloor != 0 && checkSecurityFloor sys.params == 0) = true; · simp [h4]
  simp only [h4, Bool.false_eq_true, ↓reduceIte]
  by_cases h5 : (extGlListLen proof.intermediateAccs == 0) = true; · simp [h5]
  simp only [h5, Bool.false_eq_true, ↓reduceIte]
  by_cases h6 : (openedRoundLen proof.stage1Opened != extGlListLen proof.intermediateAccs) = true; · simp [h6]
  simp only [h6, Bool.false_eq_true, ↓reduceIte]
  by_cases h7 : (openedRoundLen proof.stage2Opened != extGlListLen proof.intermediateAccs) = true; · simp [h7]
  simp only [h7, Bool.false_eq_true, ↓reduceIte]
  by_cases h8 : (openedRoundLen proof.quotientOpened != extGlListLen proof.intermediateAccs) = true; · simp [h8]
  simp only [h8, Bool.false_eq_true, ↓reduceIte]
  by_cases h9 : (assertBits proof.active == 0) = true; · simp [h9]
  simp only [h9, Bool.false_eq_true, ↓reduceIte]
  by_cases h10 : (natListLen proof.active != sysCircuitListLen sys.circuits) = true; · simp [h10]
  simp only [h10, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hSelOk, hSelGood⟩ := selectActiveFixed_spec (FixedKeyBox.ofVkBytes vkBytes sys) 0
    sys.circuits sys.prepIndices hShape hCs proof.active
  rw [hSelOk]
  by_cases h11 : ((selectActiveCircuits sys.circuits proof.active).ok == 0 ||
      (selectActivePrep sys.prepIndices proof.active).ok == 0) = true
  · simp only [h11, ↓reduceIte]
  · simp only [h11, Bool.false_eq_true, ↓reduceIte]
    have hResNz : (selectActiveFixed (FixedKeyBox.ofVkBytes vkBytes sys) 0
        (sysCircuitListLen sys.circuits) proof.active).ok ≠ 0 := by
      intro hz
      have : ((selectActiveFixed (FixedKeyBox.ofVkBytes vkBytes sys) 0
          (sysCircuitListLen sys.circuits) proof.active).ok == 0) = true := by simp [hz]
      rw [hSelOk] at this
      exact h11 this
    obtain ⟨hLenC, hPrepEq, hAl⟩ := hSelGood hResNz
    simp only [hLenC, hPrepEq, hMatch, hCap,
      oodLoopFixed_eq _ _ _ _ hAl, pinnedOpeningsFixed_eq _ _ _ _ _ _ _ _ hAl]
    rfl

theorem verifyShardsFixed_eq (vkBytes : ByteList) (sys : SysKey)
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor : Nat) (headers : ShardHeaderList) (proofs : ShardProofList)
    (pinned : OpenedRound) (shard : Nat) (input : ByteList) (lch fch z0 acc : ExtGl) :
    verifyShardsFixed (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor headers proofs pinned
      shard input lch fch z0 acc =
      verifyShardsWithFloor enforceFloor sys headers proofs pinned shard input lch fch z0 acc := by
  induction headers generalizing proofs pinned shard acc with
  | nil => rfl
  | cons h hrest ih =>
    cases proofs with
    | nil => rfl
    | cons p prest =>
      simp only [verifyShardsFixed, verifyShardsWithFloor]
      rw [verifyShardFixed_eq vkBytes sys hAdm]
      by_cases hok : ((verifyShardWithFloor enforceFloor sys h shard p input lch fch z0 (nextPins pinned)).ok == 0) = true
      · simp [hok]
      · simp only [hok, Bool.false_eq_true, ↓reduceIte]
        exact ih prest (restPins pinned) (shard + 1) _

private theorem natList_beq_eq : ∀ a b : NatList, (a == b) = true → a = b
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _, h => by cases h
  | .cons _ _, .nil, h => by cases h
  | .cons x ra, .cons y rb, h => by
    have h' : (x == y && ra == rb) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    rw [h'.1, natList_beq_eq ra rb h'.2]

theorem verifyBatchFixed_eq (vkBytes : ByteList) (sys : SysKey)
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor : Nat) (batch : BatchProof) :
    verifyBatchFixed (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor batch =
      CompressWrapPure.verifyBatchWithFloor enforceFloor sys batch := by
  rw [verifyBatchWithFloor_eq_fused_v2]
  have hAdmAll := hAdm
  simp only [FixedKeyData.admitted, Bool.and_eq_true, Bool.not_eq_true'] at hAdm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hSL⟩, hSC⟩, hSF⟩, hSU⟩, hML⟩, hMC⟩, hMF⟩, hWEqB⟩, hREqB⟩ := hAdm
  have hWEq := natList_beq_eq _ _ hWEqB
  have hREq := natList_beq_eq _ _ hREqB
  have hWAt : WeightsAt (FixedKeyBox.ofVkBytes vkBytes sys) 0
      (analyzeVkCircuitsV2 sys.circuits true).weights := by
    apply weightsAt_of_lookup
    intro k _; simp [fkWeight, FixedKeyBox.ofVkBytes, FixedKeyData.ofVkBytes]
  have hNc : fkNumCircuits (FixedKeyBox.ofVkBytes vkBytes sys) =
      natListLen (analyzeVkCircuitsV2 sys.circuits true).weights := by
    show sysCircuitListLen sys.circuits = _
    exact (weights_len_eq sys.circuits true).symm
  unfold verifyBatchFixed verifyBatchWithFloorFusedV2 verifyBatchWithAdm
  dsimp only
  by_cases hns : (shardHeaderListLen batch.headers == 0 || shardHeaderListLen batch.headers > 65536) = true
  · simp [hns]
  simp only [hns, Bool.false_eq_true, ↓reduceIte]
  by_cases hpl : (shardProofListLen batch.proofs != shardHeaderListLen batch.headers) = true
  · simp [hpl]
  simp only [hpl, Bool.false_eq_true, ↓reduceIte]
  have hRw := ofVkBytes_romWidths vkBytes sys
  have hNumRw : fkNumRomWidths (FixedKeyBox.ofVkBytes vkBytes sys) =
      natListLen (analyzeVkCircuitsV2 sys.circuits true).romWidths := rfl
  have hUnseg : fkHasUnsegRom (FixedKeyBox.ofVkBytes vkBytes sys) =
      if (analyzeVkCircuitsV2 sys.circuits true).hasUnseg then 1 else 0 := rfl
  cases hMulti : (shardHeaderListLen batch.headers != 1) with
  | false =>
    simp only [hSL, hSC, hSF, hSU, Bool.not_true, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
    rw [hNc, batchRowsOkFixed_eq _ _ hWAt, ← hWEq,
      rowBudgetOkFixed_eq vkBytes sys hAdmAll, hRw, hNumRw, ← hREq,
      batchChallengesFixed_eq vkBytes sys hAdmAll,
      verifyShardsFixed_eq vkBytes sys hAdmAll]
  | true =>
    simp only [hML, hMC, hMF, Bool.not_true, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
    rw [hNc, batchRowsOkFixed_eq _ _ hWAt,
      rowBudgetOkFixed_eq vkBytes sys hAdmAll, hRw, hNumRw, hUnseg,
      batchChallengesFixed_eq vkBytes sys hAdmAll,
      verifyShardsFixed_eq vkBytes sys hAdmAll]
    cases (analyzeVkCircuitsV2 sys.circuits true).hasUnseg <;> simp

theorem verifyChildDigestFixed_eq (vkBytes : ByteList) (sys : SysKey)
    (hSys : readSystem vkBytes = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor : Nat) (ap : AllowedParams) (allowedDigest : Digest32Words)
    (claimsBytes proofBytes : ByteList) :
    verifyChildDigestFixed (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor ap claimsBytes proofBytes =
      AggregatePure.verifyChildDigestWithFloor enforceFloor 0 ap allowedDigest
        { vkBytes := vkBytes, claimsBytes := claimsBytes, proofBytes := proofBytes } := by
  rw [← verifyChildDigestFast_eq]
  unfold verifyChildDigestFixed verifyChildDigestFast verifyChildBatchFast
  dsimp only
  have hDig : fkDigest (FixedKeyBox.ofVkBytes vkBytes sys) = packDigest (blake3HashBytes vkBytes) := rfl
  have hPin : (fkParams (FixedKeyBox.ofVkBytes vkBytes sys)).pinning = sys.params.pinning := rfl
  rw [hDig, hPin, hSys]
  have h10 : ((1 : Nat) == 0) = false := rfl
  by_cases hd : (digest32WordsEq (packDigest (blake3HashBytes vkBytes)) ap.ixvmVkDigest == 0) = true
  · simp [hd]
  · simp only [hd, h10, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    by_cases hc : ((readClaims claimsBytes).ok == 0) = true
    · simp [hc]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      by_cases hb : ((readBatchProof sys.params.pinning proofBytes).ok == 0) = true
      · simp [hb]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [← verifyBatchWithFloor_eq_fused_v2, verifyBatchFixed_eq vkBytes sys hAdm]
        by_cases hv : ((CompressWrapPure.verifyBatchWithFloor enforceFloor sys
            (readBatchProof sys.params.pinning proofBytes).val).ok == 0) = true
        · simp [hv]
        · simp only [hv, Bool.false_eq_true, ↓reduceIte]
          by_cases hsc : (assertSameClaims (CompressWrapPure.verifyBatchWithFloor enforceFloor sys
              (readBatchProof sys.params.pinning proofBytes).val).claims
              (readClaims claimsBytes).val == 0) = true
          · simp [hsc]
          · simp only [hsc, hc, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, extractChildDigest]

theorem verifyChildDigestDispatchWithSelfAdm_eq (vkBytes : ByteList) (sys : SysKey)
    (hSys : readSystem vkBytes = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor kind : Nat) (ap : AllowedParams) (selfAdm? : OptVkAdm)
    (hSelf : SelfAdmSound ap.selfVkDigest selfAdm?)
    (allowedDigest : Digest32Words) (w : ChildProofWitness) :
    verifyChildDigestDispatchWithSelfAdm (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor kind
      ap selfAdm? allowedDigest w =
      AggregatePure.verifyChildDigestWithFloor enforceFloor kind ap allowedDigest
        (if kind == 0 then { w with vkBytes := vkBytes } else w) := by
  unfold verifyChildDigestDispatchWithSelfAdm
  by_cases hk : (kind == 0) = true
  · have hk0 : kind = 0 := beq_iff_eq.mp hk
    subst hk0
    simp only [beq_self_eq_true, ↓reduceIte]
    exact verifyChildDigestFixed_eq vkBytes sys hSys hAdm enforceFloor ap allowedDigest w.claimsBytes w.proofBytes
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    exact verifyChildDigestWithSelfAdm_eq enforceFloor kind ap selfAdm? hSelf allowedDigest w

theorem verifyChildDigestDispatch_eq (vkBytes : ByteList) (sys : SysKey)
    (hSys : readSystem vkBytes = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor kind : Nat) (ap : AllowedParams) (allowedDigest : Digest32Words)
    (w : ChildProofWitness) :
    verifyChildDigestDispatch (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor kind ap allowedDigest w =
      AggregatePure.verifyChildDigestWithFloor enforceFloor kind ap allowedDigest
        (if kind == 0 then { w with vkBytes := vkBytes } else w) :=
  verifyChildDigestDispatchWithSelfAdm_eq vkBytes sys hSys hAdm enforceFloor kind ap .none trivial
    allowedDigest w

theorem aggrVerifyRangeFixed_eq (vkBytes : ByteList) (sys : SysKey)
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor : Nat) (headers : ShardHeaderList) (proofs : ShardProofList)
    (pinned : OpenedRound) (shard n : Nat) (input : ByteList) (lch fch z0 acc : ExtGl) :
    aggrVerifyRangeFixed (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor headers proofs pinned
      shard n input lch fch z0 acc =
      aggrVerifyRangeWithFloor enforceFloor sys headers proofs pinned shard n input lch fch z0 acc := by
  induction n generalizing headers proofs pinned shard acc with
  | zero => rfl
  | succ n ih =>
    cases headers with
    | nil => rfl
    | cons h hrest =>
      cases proofs with
      | nil => rfl
      | cons p prest =>
        simp only [aggrVerifyRangeFixed, aggrVerifyRangeWithFloor]
        rw [verifyShardFixed_eq vkBytes sys hAdm]
        by_cases hok : ((verifyShardWithFloor enforceFloor sys h shard p input lch fch z0 (nextPins pinned)).ok == 0) = true
        · simp [hok]
        · simp only [hok, Bool.false_eq_true, ↓reduceIte]
          exact ih hrest prest (restPins pinned) (shard + 1) _

private def rangeLeafBody (outClaimDigest : Digest32Words)
    (outputBytes rangePreambleBytes rangeShardProofsBytes : ByteList)
    (pinning : Nat)
    (bc : ShardHeaderList → BatchMessageList → OpenedRound → BatchChOut)
    (avr : ShardHeaderList → ShardProofList → OpenedRound → Nat → Nat → ByteList →
      ExtGl → ExtGl → ExtGl → ExtGl → VerifyRangeOut)
    (m : ByteList → (Nat → ByteList → Nat) → (Unit → Nat) → Nat) : Nat :=
  if checkPreimageDigest outClaimDigest outputBytes == 0 then 0 else
  let pRng := aggrParseRange outputBytes
  if pRng.ok == 0 then 0 else
  let pPre := aggrCheckPreamble pRng.batchDigest pinning rangePreambleBytes
  if pPre.ok == 0 then 0 else
  let bfs := bc pPre.headers pPre.messages pPre.pinned
  if bfs.ok == 0 then 0 else
  if u64BytesLe pRng.lo pRng.hi == 0 then 0 else
  let lo := glValBytes pRng.lo
  let hi := glValBytes pRng.hi
  let n := hi - lo
  let rCnt := readCount rangeShardProofsBytes
  if rCnt.ok == 0 || rCnt.val != n then 0 else
  let rPrfs := readShardProofVecN rCnt.rest n
  if rPrfs.ok == 0 then 0 else
  m rPrfs.rest (fun _ _ => 0) fun _ =>
    let vr := avr (shardHeaderListDrop lo pPre.headers) rPrfs.val (openedRoundDrop lo pPre.pinned)
      lo n bfs.input bfs.lch bfs.fch bfs.z0 extZero
    if vr.ok == 0 then 0 else extEq vr.residual pRng.residual

theorem verifyShapeRangeLeafFixed_eq (vkBytes : ByteList) (sys : SysKey)
    (hSys : readSystem vkBytes = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor : Nat) (ap : AllowedParams) (outClaimDigest : Digest32Words) (w : AggrStepWitness) :
    verifyShapeRangeLeafFixed (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor ap outClaimDigest w =
      AggregatePure.verifyShapeRangeLeaf enforceFloor ap outClaimDigest { w with rangeVkBytes := vkBytes } := by
  have hDig : fkDigest (FixedKeyBox.ofVkBytes vkBytes sys) = packDigest (blake3HashBytes vkBytes) := rfl
  have hPin : (fkParams (FixedKeyBox.ofVkBytes vkBytes sys)).pinning = sys.params.pinning := rfl
  have hBC' : batchChallengesFixed (FixedKeyBox.ofVkBytes vkBytes sys) = batchChallenges sys := by
    funext h m p; exact batchChallengesFixed_eq vkBytes sys hAdm h m p
  have hAVR' : aggrVerifyRangeFixed (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor =
      aggrVerifyRangeWithFloor enforceFloor sys := by
    funext h pr pin s n inp l f z a
    exact aggrVerifyRangeFixed_eq vkBytes sys hAdm enforceFloor h pr pin s n inp l f z a
  have hMatch : verifyShapeRangeLeafFixed.match_1 (fun _ => Nat) =
      AggregatePure.aggrCheckCanonicalTree.match_1 (fun _ => Nat) := by
    funext r a b; cases r <;> rfl
  have hIf : ∀ (pSys : ParseSysKey) (f : SysKey → Nat),
      pSys = { ok := 1, val := sys, rest := .nil } →
      (if pSys.ok == 0 then 0 else f pSys.val) = f sys := by
    intro pSys f hp; subst hp; rfl
  let w' : AggrStepWitness := { w with rangeVkBytes := vkBytes }
  have hL : verifyShapeRangeLeafFixed (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor ap outClaimDigest w =
      if digest32WordsEq (fkDigest (FixedKeyBox.ofVkBytes vkBytes sys)) ap.ixvmVkDigest == 0 then 0
      else rangeLeafBody outClaimDigest w.outputBytes w.rangePreambleBytes w.rangeShardProofsBytes
        (fkParams (FixedKeyBox.ofVkBytes vkBytes sys)).pinning
        (batchChallengesFixed (FixedKeyBox.ofVkBytes vkBytes sys))
        (aggrVerifyRangeFixed (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor)
        (verifyShapeRangeLeafFixed.match_1 (fun _ => Nat)) := rfl
  have hR : AggregatePure.verifyShapeRangeLeaf enforceFloor ap outClaimDigest w' =
      if digest32WordsEq (packDigest (blake3HashBytes w'.rangeVkBytes)) ap.ixvmVkDigest == 0 then 0
      else
        let pSys := readSystem w'.rangeVkBytes
        if pSys.ok == 0 then 0
        else rangeLeafBody outClaimDigest w'.outputBytes w'.rangePreambleBytes w'.rangeShardProofsBytes
          pSys.val.params.pinning
          (batchChallenges pSys.val)
          (aggrVerifyRangeWithFloor enforceFloor pSys.val)
          (AggregatePure.aggrCheckCanonicalTree.match_1 (fun _ => Nat)) := rfl
  have hVk : w'.rangeVkBytes = vkBytes := rfl
  have hOut : w'.outputBytes = w.outputBytes := rfl
  have hPre : w'.rangePreambleBytes = w.rangePreambleBytes := rfl
  have hPrf : w'.rangeShardProofsBytes = w.rangeShardProofsBytes := rfl
  change verifyShapeRangeLeafFixed (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor ap outClaimDigest w =
      AggregatePure.verifyShapeRangeLeaf enforceFloor ap outClaimDigest w'
  rw [hL, hR, hDig, hPin, hVk, hOut, hPre, hPrf, hBC', hAVR', hMatch]
  rw [hIf (readSystem vkBytes) (fun s => rangeLeafBody outClaimDigest w.outputBytes
    w.rangePreambleBytes w.rangeShardProofsBytes s.params.pinning
    (batchChallenges s) (aggrVerifyRangeWithFloor enforceFloor s) _) hSys]

theorem verifyShapeRangeRootFixedAdm_eq (vkBytes : ByteList) (sys : SysKey)
    (hSys : readSystem vkBytes = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor : Nat) (ap : AllowedParams) (selfAdm? : OptVkAdm)
    (hSelf : SelfAdmSound ap.selfVkDigest selfAdm?)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) :
    verifyShapeRangeRootFixedAdm (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor ap selfAdm?
      allowedDigest outClaimDigest w =
      AggregatePure.verifyShapeRangeRoot enforceFloor ap allowedDigest outClaimDigest
        { w with rangeVkBytes := vkBytes } := by
  have hAdmAll := hAdm
  have hV2EqM := analyzeVkCircuitsV2_eq sys.circuits true
  have hAdmMulti := CompressionFastLookupExtra.analyzeVkCircuits_spec sys.circuits true
  rw [← hV2EqM] at hAdmMulti
  obtain ⟨hLkSpec, hCpSpec, hWtSpec, hCanSpec, hFsSpec, hFdSpec, hRwSpec, hUnSpec⟩ := hAdmMulti
  simp only [FixedKeyData.admitted, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hAdm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hML⟩, hMC⟩, hMF⟩, _⟩, _⟩ := hAdm
  have hLookupsOk : lookupsCountOk sys.circuits = 1 := by
    rw [hLkSpec, hML]; rfl
  have hCallPullsOk : circuitCallPullsOk sys.circuits = 1 := by
    rw [hCpSpec, hMC]; rfl
  have hWeightsEq : (analyzeVkCircuitsV2 sys.circuits true).weights = circuitRowWeights sys.circuits :=
    hWtSpec.symm
  have hRomEq : (analyzeVkCircuitsV2 sys.circuits true).romWidths = systemRomWidths sys.circuits :=
    hRwSpec.symm
  have hForbidOk : assertNoForbiddenMemseg sys.circuits = 1 := by
    unfold assertNoForbiddenMemseg
    cases hhc : (analyzeVkCircuitsV2 sys.circuits true).hasCanon with
    | false =>
      rw [hhc] at hCanSpec hMF
      simp only [Bool.false_eq_true, ↓reduceIte] at hMF
      have h0 : sysHasCanonRom sys.circuits = 0 := by simpa using hCanSpec
      simp only [h0, hFsSpec, hMF]; rfl
    | true =>
      rw [hhc] at hCanSpec hMF
      simp only [↓reduceIte] at hMF
      have h1 : sysHasCanonRom sys.circuits = 1 := by simpa using hCanSpec
      simp only [h1, hFdSpec, hMF]; rfl
  have hWAt : WeightsAt (FixedKeyBox.ofVkBytes vkBytes sys) 0
      (analyzeVkCircuitsV2 sys.circuits true).weights := by
    apply weightsAt_of_lookup
    intro k _; simp [fkWeight, FixedKeyBox.ofVkBytes, FixedKeyData.ofVkBytes]
  have hNc : fkNumCircuits (FixedKeyBox.ofVkBytes vkBytes sys) =
      natListLen (analyzeVkCircuitsV2 sys.circuits true).weights := by
    show sysCircuitListLen sys.circuits = _
    exact (weights_len_eq sys.circuits true).symm
  have hDig : fkDigest (FixedKeyBox.ofVkBytes vkBytes sys) = packDigest (blake3HashBytes vkBytes) := rfl
  have hPin : (fkParams (FixedKeyBox.ofVkBytes vkBytes sys)).pinning = sys.params.pinning := rfl
  have hRw := ofVkBytes_romWidths vkBytes sys
  have hNumRw : fkNumRomWidths (FixedKeyBox.ofVkBytes vkBytes sys) =
      natListLen (analyzeVkCircuitsV2 sys.circuits true).romWidths := rfl
  have hUnseg : fkHasUnsegRom (FixedKeyBox.ofVkBytes vkBytes sys) =
      if (analyzeVkCircuitsV2 sys.circuits true).hasUnseg then 1 else 0 := rfl
  have hUnsegSpec : (analyzeVkCircuitsV2 sys.circuits true).hasUnseg = sysHasUnsegmentedRom sys.circuits := by
    simpa using hUnSpec.symm
  unfold verifyShapeRangeRootFixedAdm AggregatePure.verifyShapeRangeRoot
  dsimp only
  rw [verifyChildDigestWithSelfAdm_eq enforceFloor 1 ap selfAdm? hSelf, hDig, hPin, hSys, hLookupsOk, hCallPullsOk, hForbidOk,
    hNc, batchRowsOkFixed_eq _ _ hWAt, hWeightsEq,
    rowBudgetOkFixed_eq vkBytes sys hAdmAll, rowBudgetOk,
    hRw, hNumRw, hRomEq, hUnseg, hUnsegSpec,
    batchChallengesFixed_eq vkBytes sys hAdmAll]
  have h10 : ((1 : Nat) == 0) = false := rfl
  simp only [h10, Bool.false_eq_true, ↓reduceIte]
  have hUnsegEq : ∀ hs : ShardHeaderList,
      ((shardHeaderListLen hs != 1) && (if sysHasUnsegmentedRom sys.circuits then 1 else 0) != 0) =
      (assertUnsegmentedRomShardsOk sys.circuits hs == 0) := by
    intro hs
    unfold assertUnsegmentedRomShardsOk
    cases hlen : (shardHeaderListLen hs == 1) <;> cases hu : sysHasUnsegmentedRom sys.circuits <;>
      simp [bne, hlen]
  rw [hUnsegEq]

theorem verifyShapeRangeRootFixed_eq (vkBytes : ByteList) (sys : SysKey)
    (hSys : readSystem vkBytes = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor : Nat) (ap : AllowedParams) (allowedDigest outClaimDigest : Digest32Words)
    (w : AggrStepWitness) :
    verifyShapeRangeRootFixed (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor ap allowedDigest outClaimDigest w =
      AggregatePure.verifyShapeRangeRoot enforceFloor ap allowedDigest outClaimDigest
        { w with rangeVkBytes := vkBytes } :=
  verifyShapeRangeRootFixedAdm_eq vkBytes sys hSys hAdm enforceFloor ap .none trivial
    allowedDigest outClaimDigest w

/-- Substitute `ixvmVkBytes` into every `kind = 0` child / range slot of `w` according to `w.shape`. -/
def withFixedIxvmVk (w : AggrStepWitness) (ixvmVkBytes : ByteList) : AggrStepWitness :=
  let c0Fixed := { w.child0 with vkBytes := ixvmVkBytes }
  let c1Fixed := { w.child1 with vkBytes := ixvmVkBytes }
  if w.shape == 0 then { w with child0 := c0Fixed }
  else if w.shape == 2 || w.shape == 6 || w.shape == 13 then { w with child0 := c0Fixed, child1 := c1Fixed }
  else if w.shape == 3 || w.shape == 7 then { w with child0 := c0Fixed }
  else if w.shape == 4 || w.shape == 8 || w.shape == 14 then { w with child1 := c1Fixed }
  else if w.shape == 10 || w.shape == 12 then { w with rangeVkBytes := ixvmVkBytes }
  else if w.shape == 17 then
    if w.auxKind0 == 0 then { w with child1 := c1Fixed } else w
  else if w.shape == 18 then
    { w with
      child0 := if w.auxKind0 == 0 then c0Fixed else w.child0
      child1 := if w.auxKind1 == 0 then c1Fixed else w.child1 }
  else w

private theorem withFixedIxvmVk_shape (w : AggrStepWitness) (vkBytes : ByteList) :
    (withFixedIxvmVk w vkBytes).shape = w.shape := by
  unfold withFixedIxvmVk; dsimp only
  cases (w.shape == 0)
  · cases (w.shape == 2 || w.shape == 6 || w.shape == 13)
    · cases (w.shape == 3 || w.shape == 7)
      · cases (w.shape == 4 || w.shape == 8 || w.shape == 14)
        · cases (w.shape == 10 || w.shape == 12)
          · cases (w.shape == 17)
            · cases (w.shape == 18) <;> rfl
            · cases (w.auxKind0 == 0) <;> rfl
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

private theorem withFixedIxvmVk_allowed (w : AggrStepWitness) (vkBytes : ByteList) :
    (withFixedIxvmVk w vkBytes).allowedBytes = w.allowedBytes := by
  unfold withFixedIxvmVk; dsimp only
  cases (w.shape == 0)
  · cases (w.shape == 2 || w.shape == 6 || w.shape == 13)
    · cases (w.shape == 3 || w.shape == 7)
      · cases (w.shape == 4 || w.shape == 8 || w.shape == 14)
        · cases (w.shape == 10 || w.shape == 12)
          · cases (w.shape == 17)
            · cases (w.shape == 18) <;> rfl
            · cases (w.auxKind0 == 0) <;> rfl
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

/-- `parseAllowedBlobWithSelfAdm` always returns `ok ∈ {0, 1}`. -/
theorem parseAllowedBlobWithSelfAdm_ok_01 (a : Digest32Words) (bs : ByteList) :
    (parseAllowedBlobWithSelfAdm a bs).ok = 0 ∨ (parseAllowedBlobWithSelfAdm a bs).ok = 1 := by
  unfold parseAllowedBlobWithSelfAdm
  dsimp only
  by_cases hlen : (byteListLen bs == 80) = true
  · simp only [hlen, ↓reduceIte]
    unfold parseAllowedBlob
    dsimp only
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inl rfl
          · split
            · exact Or.inl rfl
            · split
              · exact Or.inl rfl
              · split
                · exact Or.inl rfl
                · exact Or.inr rfl
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inl rfl
          · split
            · exact Or.inl rfl
            · split
              · exact Or.inl rfl
              · split
                · exact Or.inl rfl
                · exact Or.inr rfl

/-- Acceptance of `parseAllowedBlobWithSelfAdm` binds `bs` to `allowedDigest` via BLAKE3. -/
theorem parseAllowedBlobWithSelfAdm_digest {a : Digest32Words} {bs : ByteList}
    (hok : (parseAllowedBlobWithSelfAdm a bs).ok = 1) :
    packDigest (blake3HashBytes bs) = a := by
  unfold parseAllowedBlobWithSelfAdm at hok
  dsimp only at hok
  by_cases hlen : (byteListLen bs == 80) = true
  · simp only [hlen, ↓reduceIte, parseAllowedBlob] at hok
    have hne : (byteListLen bs != 80) = false := by simp [bne, hlen]
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hd : digest32WordsEq (packDigest (blake3HashBytes bs)) a = 0
    · simp [hd] at hok
    · exact digest32WordsEq_eq_of_ne_zero hd
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hd : digest32WordsEq (packDigest (blake3HashBytes bs)) a = 0
    · simp [hd] at hok
    · exact digest32WordsEq_eq_of_ne_zero hd

/-- On legacy 80-byte blobs, `parseAllowedBlobWithSelfAdm` coincides with `parseAllowedBlob` and
yields `selfAdm = .none`. -/
theorem parseAllowedBlobWithSelfAdm_eq_of_len80 (a : Digest32Words) (bs : ByteList)
    (hlen : byteListLen bs = 80) :
    parseAllowedBlobWithSelfAdm a bs =
      { ok := (parseAllowedBlob a bs).ok, val := (parseAllowedBlob a bs).val, selfAdm := .none } := by
  simp only [parseAllowedBlobWithSelfAdm, hlen, beq_self_eq_true, ↓reduceIte]

private theorem verifyShapeWrapFixedAdm_eq (vkBytes : ByteList) (sys : SysKey)
    (hSys : readSystem vkBytes = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor kind : Nat) (ap : AllowedParams) (selfAdm? : OptVkAdm)
    (hSelf : SelfAdmSound ap.selfVkDigest selfAdm?)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) :
    verifyShapeWrapFixedAdm (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor kind ap selfAdm?
      allowedDigest outClaimDigest w =
      AggregatePure.verifyShapeWrap enforceFloor kind ap allowedDigest outClaimDigest
        (if kind == 0 then { w with child0 := { w.child0 with vkBytes := vkBytes } } else w) := by
  unfold verifyShapeWrapFixedAdm AggregatePure.verifyShapeWrap
  rw [verifyChildDigestDispatchWithSelfAdm_eq vkBytes sys hSys hAdm enforceFloor kind ap selfAdm? hSelf]
  cases hk : (kind == 0) <;> simp

private theorem verifyShapePairFlatFixedAdm_eq (vkBytes : ByteList) (sys : SysKey)
    (hSys : readSystem vkBytes = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor lk rk : Nat) (ap : AllowedParams) (selfAdm? : OptVkAdm)
    (hSelf : SelfAdmSound ap.selfVkDigest selfAdm?)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) :
    verifyShapePairFlatFixedAdm (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor lk rk ap selfAdm?
      allowedDigest outClaimDigest w =
      AggregatePure.verifyShapePairFlat enforceFloor lk rk ap allowedDigest outClaimDigest
        { w with
          child0 := if lk == 0 then { w.child0 with vkBytes := vkBytes } else w.child0
          child1 := if rk == 0 then { w.child1 with vkBytes := vkBytes } else w.child1 } := by
  unfold verifyShapePairFlatFixedAdm AggregatePure.verifyShapePairFlat
  rw [verifyChildDigestDispatchWithSelfAdm_eq vkBytes sys hSys hAdm enforceFloor lk ap selfAdm? hSelf,
    verifyChildDigestDispatchWithSelfAdm_eq vkBytes sys hSys hAdm enforceFloor rk ap selfAdm? hSelf]

private theorem verifyShapePairStructuralFixedAdm_eq (vkBytes : ByteList) (sys : SysKey)
    (hSys : readSystem vkBytes = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor lk rk : Nat) (ap : AllowedParams) (selfAdm? : OptVkAdm)
    (hSelf : SelfAdmSound ap.selfVkDigest selfAdm?)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) :
    verifyShapePairStructuralFixedAdm (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor lk rk ap
      selfAdm? allowedDigest outClaimDigest w =
      AggregatePure.verifyShapePairStructural enforceFloor lk rk ap allowedDigest outClaimDigest
        { w with
          child0 := if lk == 0 then { w.child0 with vkBytes := vkBytes } else w.child0
          child1 := if rk == 0 then { w.child1 with vkBytes := vkBytes } else w.child1 } := by
  unfold verifyShapePairStructuralFixedAdm
  by_cases h11 : (lk != 0 && rk != 0) = true
  · simp only [h11, ↓reduceIte]
    have hlk : (lk == 0) = false :=
      beq_false_of_ne (by simpa [bne] using (Bool.and_eq_true_iff.mp h11).1)
    have hrk : (rk == 0) = false :=
      beq_false_of_ne (by simpa [bne] using (Bool.and_eq_true_iff.mp h11).2)
    simp only [hlk, hrk, Bool.false_eq_true, ↓reduceIte]
    exact verifyShapePairStructuralSharedVkWithSelfAdm_eq enforceFloor lk rk ap selfAdm? hSelf
      allowedDigest outClaimDigest w
  · simp only [h11, Bool.false_eq_true, ↓reduceIte]
    unfold AggregatePure.verifyShapePairStructural verifyPairStructuralBody
    rw [verifyChildDigestDispatchWithSelfAdm_eq vkBytes sys hSys hAdm enforceFloor lk ap selfAdm? hSelf,
      verifyChildDigestDispatchWithSelfAdm_eq vkBytes sys hSys hAdm enforceFloor rk ap selfAdm? hSelf]

private theorem verifyShapeRangeJoinAdm_eq (enforceFloor : Nat) (ap : AllowedParams)
    (selfAdm? : OptVkAdm) (hSelf : SelfAdmSound ap.selfVkDigest selfAdm?)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) :
    verifyShapeRangeJoinAdm enforceFloor ap selfAdm? allowedDigest outClaimDigest w =
      AggregatePure.verifyShapeRangeJoin enforceFloor ap allowedDigest outClaimDigest w := by
  unfold verifyShapeRangeJoinAdm AggregatePure.verifyShapeRangeJoin
  rw [verifyChildDigestWithSelfAdm_eq enforceFloor 1 ap selfAdm? hSelf,
    verifyChildDigestWithSelfAdm_eq enforceFloor 1 ap selfAdm? hSelf]

private theorem verifyShapeDischargeBindingFixedAdm_eq (vkBytes : ByteList) (sys : SysKey)
    (hSys : readSystem vkBytes = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor kind : Nat) (ap : AllowedParams) (selfAdm? : OptVkAdm)
    (hSelf : SelfAdmSound ap.selfVkDigest selfAdm?)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) :
    verifyShapeDischargeBindingFixedAdm (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor kind ap
      selfAdm? allowedDigest outClaimDigest w =
      AggregatePure.verifyShapeDischargeBinding enforceFloor kind ap allowedDigest outClaimDigest
        { w with
          child0 := if kind == 0 then { w.child0 with vkBytes := vkBytes } else w.child0
          child1 := { w.child1 with vkBytes := vkBytes } } := by
  unfold verifyShapeDischargeBindingFixedAdm AggregatePure.verifyShapeDischargeBinding
  rw [verifyChildDigestDispatchWithSelfAdm_eq vkBytes sys hSys hAdm enforceFloor kind ap selfAdm? hSelf,
    verifyChildDigestFixed_eq vkBytes sys hSys hAdm enforceFloor ap allowedDigest]

private theorem aggrVerifyBridgeCertFixedAdm_eq (vkBytes : ByteList) (sys : SysKey)
    (hSys : readSystem vkBytes = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor : Nat) (expectedSpec expectedBinding certConst : DigestBytes)
    (ap : AllowedParams) (selfAdm? : OptVkAdm) (hSelf : SelfAdmSound ap.selfVkDigest selfAdm?)
    (allowedDigest : Digest32Words) (w : AggrStepWitness) :
    aggrVerifyBridgeCertFixedAdm (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor
      expectedSpec expectedBinding certConst ap selfAdm? allowedDigest w =
      AggregatePure.aggrVerifyBridgeCert enforceFloor
        expectedSpec expectedBinding certConst ap allowedDigest
        (if w.auxKind0 == 0 then { w with child1 := { w.child1 with vkBytes := vkBytes } } else w) := by
  unfold aggrVerifyBridgeCertFixedAdm AggregatePure.aggrVerifyBridgeCert
  rw [verifyChildDigestDispatchWithSelfAdm_eq vkBytes sys hSys hAdm enforceFloor w.auxKind0 ap selfAdm? hSelf]
  cases ha : (w.auxKind0 == 0) <;> rfl

private theorem verifyShapeDynamicLinkFixedAdm_eq (vkBytes : ByteList) (sys : SysKey)
    (hSys : readSystem vkBytes = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor : Nat) (ap : AllowedParams) (selfAdm? : OptVkAdm)
    (hSelf : SelfAdmSound ap.selfVkDigest selfAdm?)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) :
    verifyShapeDynamicLinkFixedAdm (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor ap selfAdm?
      allowedDigest outClaimDigest w =
      AggregatePure.verifyShapeDynamicLink enforceFloor ap allowedDigest outClaimDigest
        (if w.auxKind0 == 0 then { w with child1 := { w.child1 with vkBytes := vkBytes } } else w) := by
  unfold verifyShapeDynamicLinkFixedAdm AggregatePure.verifyShapeDynamicLink
  rw [← verifyChildBatchWithFloor_eq_fast]
  cases ha : (w.auxKind0 == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (aggrParseDynamicLink w.outputBytes).bridge with
    | noBridge => rfl
    | someBridge bSpec bBind bTgt codec certConst =>
      dsimp only
      rw [aggrVerifyBridgeCertFixedAdm_eq vkBytes sys hSys hAdm enforceFloor bSpec bBind certConst ap selfAdm? hSelf]
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    cases (aggrParseDynamicLink w.outputBytes).bridge with
    | noBridge => rfl
    | someBridge bSpec bBind bTgt codec certConst =>
      dsimp only
      rw [aggrVerifyBridgeCertFixedAdm_eq vkBytes sys hSys hAdm enforceFloor bSpec bBind certConst ap selfAdm? hSelf]
      simp only [ha, ↓reduceIte]

private theorem verifyShapeDischargeEvalFixedAdm_eq (vkBytes : ByteList) (sys : SysKey)
    (hSys : readSystem vkBytes = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor : Nat) (ap : AllowedParams) (selfAdm? : OptVkAdm)
    (hSelf : SelfAdmSound ap.selfVkDigest selfAdm?)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) :
    verifyShapeDischargeEvalFixedAdm (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor ap selfAdm?
      allowedDigest outClaimDigest w =
      AggregatePure.verifyShapeDischargeEval enforceFloor ap allowedDigest outClaimDigest
        { w with
          child0 := if w.auxKind0 == 0 then { w.child0 with vkBytes := vkBytes } else w.child0
          child1 := if w.auxKind1 == 0 then { w.child1 with vkBytes := vkBytes } else w.child1 } := by
  unfold verifyShapeDischargeEvalFixedAdm AggregatePure.verifyShapeDischargeEval
  dsimp only
  rw [verifyChildDigestDispatchWithSelfAdm_eq vkBytes sys hSys hAdm enforceFloor w.auxKind0 ap selfAdm? hSelf,
    verifyChildDigestDispatchWithSelfAdm_eq vkBytes sys hSys hAdm enforceFloor w.auxKind1 ap selfAdm? hSelf]
  cases (aggrParseEvalAssumption w.extraPreimage0).circuit <;>
    cases (aggrParseDynamicLink w.child1Preimage).bridge <;> rfl

private theorem verifyShapeCrossBindingAdm_eq (enforceFloor : Nat) (ap : AllowedParams)
    (selfAdm? : OptVkAdm) (hSelf : SelfAdmSound ap.selfVkDigest selfAdm?)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) :
    verifyShapeCrossBindingAdm enforceFloor ap selfAdm? allowedDigest outClaimDigest w =
      AggregatePure.verifyShapeCrossBinding enforceFloor ap allowedDigest outClaimDigest w := by
  unfold verifyShapeCrossBindingAdm AggregatePure.verifyShapeCrossBinding
  rw [verifyChildDigestWithSelfAdm_eq enforceFloor 1 ap selfAdm? hSelf,
    verifyChildDigestWithSelfAdm_eq enforceFloor 1 ap selfAdm? hSelf]

private theorem verifyShapeCatalogJoinAdm_eq (enforceFloor : Nat) (ap : AllowedParams)
    (selfAdm? : OptVkAdm) (hSelf : SelfAdmSound ap.selfVkDigest selfAdm?)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) :
    verifyShapeCatalogJoinAdm enforceFloor ap selfAdm? allowedDigest outClaimDigest w =
      AggregatePure.verifyShapeCatalogJoin enforceFloor ap allowedDigest outClaimDigest w := by
  unfold verifyShapeCatalogJoinAdm AggregatePure.verifyShapeCatalogJoin
  rw [verifyChildDigestWithSelfAdm_eq enforceFloor 1 ap selfAdm? hSelf,
    verifyChildDigestWithSelfAdm_eq enforceFloor 1 ap selfAdm? hSelf]

/-- `AggregatePure.verifyAggregateStepWithFloor` factors through `parseAllowedBlob` and
`verifyAggregateStepBodySpec`. -/
theorem verifyAggregateStepWithFloor_eq_body (enforceFloor : Nat)
    (a c : Digest32Words) (w : AggrStepWitness) :
    AggregatePure.verifyAggregateStepWithFloor enforceFloor a c w =
      let pa := parseAllowedBlob a w.allowedBytes
      if pa.ok == 0 then 0 else verifyAggregateStepBodySpec enforceFloor pa.val a c w := rfl

/-- Universal step-body equivalence theorem: for any admissible Protocol `v6` verifying key
`vkBytes` and any sound `selfAdm?` bound to `ap.selfVkDigest`,
`verifyAggregateStepBodyFixedWithSelfAdm` equals `verifyAggregateStepBodySpec` on
`withFixedIxvmVk w vkBytes` across all 19 aggregation shapes `0..18`. -/
theorem verifyAggregateStepBodyFixedWithSelfAdm_eq (vkBytes : ByteList) (sys : SysKey)
    (hSys : readSystem vkBytes = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor : Nat) (ap : AllowedParams) (selfAdm? : OptVkAdm)
    (hSelf : SelfAdmSound ap.selfVkDigest selfAdm?)
    (a c : Digest32Words) (w : AggrStepWitness) :
    verifyAggregateStepBodyFixedWithSelfAdm (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor
      ap selfAdm? a c w =
      verifyAggregateStepBodySpec enforceFloor ap a c (withFixedIxvmVk w vkBytes) := by
  have hShapeEq := withFixedIxvmVk_shape w vkBytes
  unfold verifyAggregateStepBodyFixedWithSelfAdm verifyAggregateStepBodySpec
  rw [hShapeEq]
  by_cases hs0 : w.shape = 0
  · have hw : withFixedIxvmVk w vkBytes = { w with child0 := { w.child0 with vkBytes := vkBytes } } := by
      unfold withFixedIxvmVk; simp only [hs0, beq_self_eq_true, ↓reduceIte]
    simp only [hs0, beq_self_eq_true, ↓reduceIte, hw,
      verifyShapeWrapFixedAdm_eq vkBytes sys hSys hAdm enforceFloor 0 ap selfAdm? hSelf]
  by_cases hs1 : w.shape = 1
  · have hw : withFixedIxvmVk w vkBytes = w := by
      unfold withFixedIxvmVk; simp only [hs1, Nat.reduceBEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [hs1, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw,
      verifyShapeWrapFixedAdm_eq vkBytes sys hSys hAdm enforceFloor 1 ap selfAdm? hSelf]
  by_cases hs2 : w.shape = 2
  · have hw : withFixedIxvmVk w vkBytes =
        { w with child0 := { w.child0 with vkBytes := vkBytes },
                 child1 := { w.child1 with vkBytes := vkBytes } } := by
      unfold withFixedIxvmVk; simp only [hs2, Nat.reduceBEq, beq_self_eq_true, Bool.true_or,
        Bool.false_eq_true, ↓reduceIte]
    simp only [hs2, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw,
      verifyShapePairFlatFixedAdm_eq vkBytes sys hSys hAdm enforceFloor 0 0 ap selfAdm? hSelf]
  by_cases hs3 : w.shape = 3
  · have hw : withFixedIxvmVk w vkBytes = { w with child0 := { w.child0 with vkBytes := vkBytes } } := by
      unfold withFixedIxvmVk; simp only [hs3, Nat.reduceBEq, beq_self_eq_true, Bool.true_or,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [hs3, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw,
      verifyShapePairFlatFixedAdm_eq vkBytes sys hSys hAdm enforceFloor 0 1 ap selfAdm? hSelf]
  by_cases hs4 : w.shape = 4
  · have hw : withFixedIxvmVk w vkBytes = { w with child1 := { w.child1 with vkBytes := vkBytes } } := by
      unfold withFixedIxvmVk; simp only [hs4, Nat.reduceBEq, beq_self_eq_true, Bool.true_or,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [hs4, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw,
      verifyShapePairFlatFixedAdm_eq vkBytes sys hSys hAdm enforceFloor 1 0 ap selfAdm? hSelf]
  by_cases hs5 : w.shape = 5
  · have hw : withFixedIxvmVk w vkBytes = w := by
      unfold withFixedIxvmVk; simp only [hs5, Nat.reduceBEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [hs5, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw]
    rw [verifyShapePairFlatFixedAdm_eq vkBytes sys hSys hAdm enforceFloor 1 1 ap selfAdm? hSelf]; rfl
  by_cases hs6 : w.shape = 6
  · have hw : withFixedIxvmVk w vkBytes =
        { w with child0 := { w.child0 with vkBytes := vkBytes },
                 child1 := { w.child1 with vkBytes := vkBytes } } := by
      unfold withFixedIxvmVk; simp only [hs6, Nat.reduceBEq, beq_self_eq_true, Bool.true_or,
        Bool.or_true, Bool.false_eq_true, ↓reduceIte]
    simp only [hs6, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw,
      verifyShapePairStructuralFixedAdm_eq vkBytes sys hSys hAdm enforceFloor 0 0 ap selfAdm? hSelf]
  by_cases hs7 : w.shape = 7
  · have hw : withFixedIxvmVk w vkBytes = { w with child0 := { w.child0 with vkBytes := vkBytes } } := by
      unfold withFixedIxvmVk; simp only [hs7, Nat.reduceBEq, beq_self_eq_true, Bool.or_true,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [hs7, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw,
      verifyShapePairStructuralFixedAdm_eq vkBytes sys hSys hAdm enforceFloor 0 1 ap selfAdm? hSelf]
  by_cases hs8 : w.shape = 8
  · have hw : withFixedIxvmVk w vkBytes = { w with child1 := { w.child1 with vkBytes := vkBytes } } := by
      unfold withFixedIxvmVk; simp only [hs8, Nat.reduceBEq, beq_self_eq_true, Bool.or_true,
        Bool.true_or, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [hs8, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw,
      verifyShapePairStructuralFixedAdm_eq vkBytes sys hSys hAdm enforceFloor 1 0 ap selfAdm? hSelf]
  by_cases hs9 : w.shape = 9
  · have hw : withFixedIxvmVk w vkBytes = w := by
      unfold withFixedIxvmVk; simp only [hs9, Nat.reduceBEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [hs9, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw]
    rw [verifyShapePairStructuralFixedAdm_eq vkBytes sys hSys hAdm enforceFloor 1 1 ap selfAdm? hSelf]; rfl
  by_cases hs10 : w.shape = 10
  · have hw : withFixedIxvmVk w vkBytes = { w with rangeVkBytes := vkBytes } := by
      unfold withFixedIxvmVk; simp only [hs10, Nat.reduceBEq, beq_self_eq_true, Bool.true_or,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [hs10, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw,
      verifyShapeRangeLeafFixed_eq vkBytes sys hSys hAdm]
  by_cases hs11 : w.shape = 11
  · have hw : withFixedIxvmVk w vkBytes = w := by
      unfold withFixedIxvmVk; simp only [hs11, Nat.reduceBEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [hs11, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw,
      verifyShapeRangeJoinAdm_eq enforceFloor ap selfAdm? hSelf]
  by_cases hs12 : w.shape = 12
  · have hw : withFixedIxvmVk w vkBytes = { w with rangeVkBytes := vkBytes } := by
      unfold withFixedIxvmVk; simp only [hs12, Nat.reduceBEq, beq_self_eq_true, Bool.or_true,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [hs12, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw,
      verifyShapeRangeRootFixedAdm_eq vkBytes sys hSys hAdm enforceFloor ap selfAdm? hSelf]
  by_cases hs13 : w.shape = 13
  · have hw : withFixedIxvmVk w vkBytes =
        { w with child0 := { w.child0 with vkBytes := vkBytes },
                 child1 := { w.child1 with vkBytes := vkBytes } } := by
      unfold withFixedIxvmVk; simp only [hs13, Nat.reduceBEq, beq_self_eq_true, Bool.or_true,
        Bool.false_eq_true, ↓reduceIte]
    simp only [hs13, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw,
      verifyShapeDischargeBindingFixedAdm_eq vkBytes sys hSys hAdm enforceFloor 0 ap selfAdm? hSelf]
  by_cases hs14 : w.shape = 14
  · have hw : withFixedIxvmVk w vkBytes = { w with child1 := { w.child1 with vkBytes := vkBytes } } := by
      unfold withFixedIxvmVk; simp only [hs14, Nat.reduceBEq, beq_self_eq_true, Bool.or_true,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [hs14, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw,
      verifyShapeDischargeBindingFixedAdm_eq vkBytes sys hSys hAdm enforceFloor 1 ap selfAdm? hSelf]
  by_cases hs15 : w.shape = 15
  · have hw : withFixedIxvmVk w vkBytes = w := by
      unfold withFixedIxvmVk; simp only [hs15, Nat.reduceBEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [hs15, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw,
      verifyShapeCrossBindingAdm_eq enforceFloor ap selfAdm? hSelf]
  by_cases hs16 : w.shape = 16
  · have hw : withFixedIxvmVk w vkBytes = w := by
      unfold withFixedIxvmVk; simp only [hs16, Nat.reduceBEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [hs16, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw,
      verifyShapeCatalogJoinAdm_eq enforceFloor ap selfAdm? hSelf]
  by_cases hs17 : w.shape = 17
  · have hw : withFixedIxvmVk w vkBytes =
        if w.auxKind0 == 0 then { w with child1 := { w.child1 with vkBytes := vkBytes } } else w := by
      unfold withFixedIxvmVk; simp only [hs17, Nat.reduceBEq, beq_self_eq_true, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]
    simp only [hs17, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw,
      verifyShapeDynamicLinkFixedAdm_eq vkBytes sys hSys hAdm enforceFloor ap selfAdm? hSelf]
  by_cases hs18 : w.shape = 18
  · have hw : withFixedIxvmVk w vkBytes =
        { w with
          child0 := if w.auxKind0 == 0 then { w.child0 with vkBytes := vkBytes } else w.child0
          child1 := if w.auxKind1 == 0 then { w.child1 with vkBytes := vkBytes } else w.child1 } := by
      unfold withFixedIxvmVk; simp only [hs18, Nat.reduceBEq, beq_self_eq_true, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]
    simp only [hs18, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw,
      verifyShapeDischargeEvalFixedAdm_eq vkBytes sys hSys hAdm enforceFloor ap selfAdm? hSelf]
  simp only [beq_false_of_ne hs0, beq_false_of_ne hs1, beq_false_of_ne hs2, beq_false_of_ne hs3,
    beq_false_of_ne hs4, beq_false_of_ne hs5, beq_false_of_ne hs6, beq_false_of_ne hs7,
    beq_false_of_ne hs8, beq_false_of_ne hs9, beq_false_of_ne hs10, beq_false_of_ne hs11,
    beq_false_of_ne hs12, beq_false_of_ne hs13, beq_false_of_ne hs14, beq_false_of_ne hs15,
    beq_false_of_ne hs16, beq_false_of_ne hs17, beq_false_of_ne hs18, Bool.false_eq_true, ↓reduceIte]

/-- Universal equivalence theorem: for any admissible Protocol `v6` verifying key `vkBytes`,
`verifyAggregateStepFixedWithFloor` equals `AggregatePure.verifyAggregateStepWithFloor` on
`withFixedIxvmVk w vkBytes` across all 19 aggregation shapes `0..18`. -/
theorem verifyAggregateStepFixedWithFloor_eq (vkBytes : ByteList) (sys : SysKey)
    (hSys : readSystem vkBytes = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    (enforceFloor : Nat) (a c : Digest32Words) (w : AggrStepWitness) :
    verifyAggregateStepFixedWithFloor (FixedKeyBox.ofVkBytes vkBytes sys) enforceFloor a c w =
      AggregatePure.verifyAggregateStepWithFloor enforceFloor a c (withFixedIxvmVk w vkBytes) := by
  unfold verifyAggregateStepFixedWithFloor
  rw [verifyAggregateStepWithFloor_eq_body, withFixedIxvmVk_allowed]
  by_cases hpa : ((parseAllowedBlob a w.allowedBytes).ok == 0) = true
  · simp only [hpa, ↓reduceIte]
  · simp only [hpa, Bool.false_eq_true, ↓reduceIte]
    exact verifyAggregateStepBodyFixedWithSelfAdm_eq vkBytes sys hSys hAdm enforceFloor
      (parseAllowedBlob a w.allowedBytes).val .none trivial a c w

/-- Production (`enforceFloor = 1`) equivalence theorem. -/
theorem verifyAggregateStepFixed_eq (vkBytes : ByteList) (sys : SysKey)
    (hSys : readSystem vkBytes = { ok := 1, val := sys, rest := .nil })
    (hAdm : FixedKeyData.admitted sys = true)
    (a c : Digest32Words) (w : AggrStepWitness) :
    verifyAggregateStepFixed (FixedKeyBox.ofVkBytes vkBytes sys) a c w =
      AggregatePure.verifyAggregateStep a c (withFixedIxvmVk w vkBytes) :=
  verifyAggregateStepFixedWithFloor_eq vkBytes sys hSys hAdm 1 a c w

/-- On legacy 80-byte allowed blobs, `verifyAggregateStepFixedWithSelfAdm` coincides with
`verifyAggregateStepFixed`. -/
theorem verifyAggregateStepFixedWithSelfAdm_eq_of_len80 (fk : FixedKeyBox)
    (a c : Digest32Words) (w : AggrStepWitness) (hlen : byteListLen w.allowedBytes = 80) :
    verifyAggregateStepFixedWithSelfAdm fk a c w = verifyAggregateStepFixed fk a c w := by
  simp only [verifyAggregateStepFixedWithSelfAdm, verifyAggregateStepFixed,
    verifyAggregateStepFixedWithFloor,
    parseAllowedBlobWithSelfAdm_eq_of_len80 a w.allowedBytes hlen]

/-- info: 'FixedIxvmPure.parseAllowedBlobWithSelfAdm_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseAllowedBlobWithSelfAdm_digest

/-- info: 'FixedIxvmPure.verifyAggregateStepBodyFixedWithSelfAdm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyAggregateStepBodyFixedWithSelfAdm_eq

/-- info: 'FixedIxvmPure.verifyAggregateStepFixedWithSelfAdm_eq_of_len80' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyAggregateStepFixedWithSelfAdm_eq_of_len80

/-- info: 'FixedIxvmPure.verifyAggregateStepFixed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyAggregateStepFixed_eq

end FixedIxvmPure
