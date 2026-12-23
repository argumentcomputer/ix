module

public import Ix.Version
public import IxCK.Ixon.Codec
public import IxCK.Ixon.V6.Types

/-!
# Untrusted `IxON v6` Sidecars (`.ixh` & `.ixsplit`)

Zero effect on canonical `ConstantV6` `Address` or `.ixe` `stored_root`:
* **`.ixh` (`[0xE9, 0x15, 0x00, 0x06]`)**: lazy per-shard RLE `node_id`-indexed
  `PropWhen` + `waveRank` sidecar, strictly sorted by `Addr64` (`64 B`).
* **`.ixsplit` (`[0xE9, 0x16, 0x00, 0x06]`)**: compositional sub-declaration
  sharding witness strictly sorted by `target : Addr64`, supporting:
  - **A1**: syntactic `Prop` sub-proof hoisting (`cuts : Array (nodeId, auxAddr)`).
  - **A2**: `Eq.trans` `decide` step-trace slicing via `EvalAssumption` + Shape 18 Mode 2.
  - **B1**: typed-judgment checkpoint reserve (`trieRoot, ctxDigest, a, b`).
Zero ASCII magics; fail-closed on version (`0xFF.*`, non-`IxVersion.current`), tag, order,
duplicate, address width, or trailing bytes.
-/

@[expose] public section

namespace Ix.IxonV6.SidecarsV6

open Ixon
open Ixon.V6

/-- Header tag bytes for `.ixh` (`[0xE9, 0x15, major, minor]`). -/
def IXH_TAG_0 : UInt8 := 0xE9
def IXH_TAG_1 : UInt8 := 0x15

/-- Header tag bytes for `.ixsplit` (`[0xE9, 0x16, major, minor]`). -/
def IXSPLIT_TAG_0 : UInt8 := 0xE9
def IXSPLIT_TAG_1 : UInt8 := 0x16

def checkVersionHeader (t0 t1 : UInt8) (label : String) : GetM IxVersion := do
  let b0 ← getU8; let b1 ← getU8; let maj ← getU8; let min ← getU8
  if b0 != t0 || b1 != t1 then
    throw s!"{label}: unexpected tag [{b0}, {b1}]"
  let ver : IxVersion := ⟨maj, min⟩
  match IxVersion.validateProduction ver with
  | .error e => throw s!"{label}: {e.toMessage}"
  | .ok v => pure v

def putVersionHeader (t0 t1 : UInt8) (ver : IxVersion) : PutM Unit := do
  putU8 t0; putU8 t1; putU8 ver.major; putU8 ver.minor

/-! ## `.ixh` Sidecar (`[0xE9, 0x15, 0x00, 0x06]`) -/

/-- One `PropWhen` value in `.ixh` (untrusted advisory witness validated by `IxVM`). -/
inductive PwDatum where
  | never
  | zero
  | ifAllZero (params : Array UInt64)
  | undecided
  deriving BEq, DecidableEq, Repr, Inhabited

namespace PwDatum

def tag : PwDatum → UInt8
  | .never => 0
  | .zero => 1
  | .ifAllZero _ => 2
  | .undecided => 3

def put : PwDatum → PutM Unit
  | .never => putU8 0
  | .zero => putU8 1
  | .ifAllZero ps => do
    putU8 2
    putTagN0 0 ps.size.toUInt64
    for p in ps do putTagN0 0 p
  | .undecided => putU8 3

def get : GetM PwDatum := do
  let t ← getU8
  match t with
  | 0 => pure .never
  | 1 => pure .zero
  | 2 =>
    let k := (← getTagN0).value
    checkCount k 1
    let mut ps := Array.mkEmpty k.toNat
    for _ in [0:k.toNat] do ps := ps.push (← getTagN0).value
    if ps.isEmpty then throw "PwDatum.ifAllZero: empty params must use zero (tag 1)"
    for i in [1:ps.size] do
      if !(ps[i - 1]! < ps[i]!) then
        throw "PwDatum.ifAllZero: params must be strictly ascending"
    pure (.ifAllZero ps)
  | 3 => pure .undecided
  | _ => throw s!"PwDatum: invalid tag {t}"

end PwDatum

/-- One RLE run `(node_id_start, datum, runLen >= 1)` in `.ixh`. -/
structure IxhRun where
  nodeIdStart : UInt64
  datum : PwDatum
  runLen : UInt64
  deriving BEq, Repr, Inhabited

/-- One declaration's advisory `PropWhen` + `waveRank` entry. -/
structure IxhEntry where
  addr : Addr64
  waveRank : UInt32
  runs : Array IxhRun
  deriving BEq, Repr, Inhabited

/-- Complete `.ixh` sidecar file (`[0xE9, 0x15, 0x00, 0x06]`). -/
structure IxhSidecar where
  version : IxVersion := IxVersion.current
  entries : Array IxhEntry
  deriving BEq, Repr, Inhabited

def encodeIxh (s : IxhSidecar) : Except String ByteArray := do
  match IxVersion.validateProduction s.version with
  | .error e => throw s!"encodeIxh: {e.toMessage}"
  | .ok _ => pure ()
  if !Addr64.tableValid (s.entries.map (·.addr)) then
    throw "encodeIxh: entries must be 64B strictly ascending by addr"
  for e in s.entries do
    for r in e.runs do
      if r.runLen == 0 then
        throw "encodeIxh: RLE runLen must be >= 1"
    for i in [1:e.runs.size] do
      let prev := e.runs[i - 1]!
      let cur := e.runs[i]!
      if cur.nodeIdStart < prev.nodeIdStart + prev.runLen then
        throw "encodeIxh: RLE runs overlap or are unsorted"
      if cur.nodeIdStart == prev.nodeIdStart + prev.runLen && cur.datum == prev.datum then
        throw "encodeIxh: adjacent identical RLE runs must be merged"
  return runPut do
    putVersionHeader IXH_TAG_0 IXH_TAG_1 s.version
    putTagN0 0 s.entries.size.toUInt64
    for e in s.entries do
      putBytes e.addr.hash
      putTagN0 0 e.waveRank.toUInt64
      putTagN0 0 e.runs.size.toUInt64
      for r in e.runs do
        putTagN0 0 r.nodeIdStart
        putU8 (0x80 ||| r.datum.tag)
        match r.datum with
        | .ifAllZero ps =>
          putTagN0 0 ps.size.toUInt64
          for p in ps do putTagN0 0 p
        | _ => pure ()
        putTagN0 0 r.runLen

def decodeIxh (bytes : ByteArray) : Except String IxhSidecar := do
  let s ← runGetExact (do
    let version ← checkVersionHeader IXH_TAG_0 IXH_TAG_1 "decodeIxh"
    let nEntries := (← getTagN0).value
    checkCount nEntries 66
    let mut entries := Array.mkEmpty nEntries.toNat
    for _ in [0:nEntries.toNat] do
      let addr : Addr64 := ⟨← getBytes 64⟩
      let wr := (← getTagN0).value
      if wr.toNat ≥ UInt32.size then throw "decodeIxh: waveRank exceeds u32"
      let nRuns := (← getTagN0).value
      checkCount nRuns 3
      let mut runs := Array.mkEmpty nRuns.toNat
      for _ in [0:nRuns.toNat] do
        let nodeIdStart := (← getTagN0).value
        let hdr ← getU8
        if hdr &&& 0x80 == 0 then throw "decodeIxh: expected RLE datum marker bit 0x80"
        let datum ←
          match hdr &&& 0x7F with
          | 0 => pure .never
          | 1 => pure .zero
          | 2 =>
            let k := (← getTagN0).value
            checkCount k 1
            let mut ps := Array.mkEmpty k.toNat
            for _ in [0:k.toNat] do ps := ps.push (← getTagN0).value
            if ps.isEmpty then throw "decodeIxh: empty ifAllZero params must use zero"
            for i in [1:ps.size] do
              if !(ps[i - 1]! < ps[i]!) then throw "decodeIxh: ifAllZero params unsorted"
            pure (.ifAllZero ps)
          | 3 => pure .undecided
          | t => throw s!"decodeIxh: invalid PwDatum tag {t}"
        let runLen := (← getTagN0).value
        if runLen == 0 then throw "decodeIxh: runLen must be >= 1"
        runs := runs.push { nodeIdStart, datum, runLen }
      entries := entries.push { addr, waveRank := wr.toUInt32, runs }
    pure { version, entries }) bytes
  let re ← encodeIxh s
  if re != bytes then
    throw "decodeIxh: non-canonical encoding (re-encode mismatch)"
  pure s

/-! ## `.ixsplit` Sidecar (`[0xE9, 0x16, 0x00, 0x06]`) -/

/-- One A1 `Prop` sub-proof cut (`node_id -> hoisted aux_thm`). -/
structure SplitCutA1 where
  nodeId : UInt64
  auxAddr : Addr64
  deriving BEq, Repr, Inhabited

/-- One A2 `Eq.trans` `decide` reduction step (`m_j = m_{j+1} := Eq.refl`). -/
structure SplitStepA2 where
  lhsAddr : Addr64
  rhsAddr : Addr64
  stepProofAddr : Addr64
  deriving BEq, Repr, Inhabited

/-- Compositional sub-declaration decomposition variant (A1 / A2 / B1). -/
inductive SplitPlan where
  /-- A1: syntactic `Prop` sub-proof hoisting (cuts sorted by `nodeId`). -/
  | a1Hoist (cuts : Array SplitCutA1)
  /-- A2: `Eq.trans` reduction-trace slicing via `EvalAssumption` + Shape 18 Mode 2. -/
  | a2EqTrace (lhsRoot rhsRoot eqRootAddr : Addr64) (steps : Array SplitStepA2)
  /-- B1: typed-judgment checkpoint reserve. -/
  | b1Judgment (trieRoot ctxDigest termA termB : Addr64)
  deriving BEq, Repr, Inhabited

structure IxsplitEntry where
  target : Addr64
  plan : SplitPlan
  deriving BEq, Repr, Inhabited

/-- Complete `.ixsplit` sidecar file (`[0xE9, 0x16, 0x00, 0x06]`). -/
structure IxsplitSidecar where
  version : IxVersion := IxVersion.current
  entries : Array IxsplitEntry
  deriving BEq, Repr, Inhabited

def encodeIxsplit (s : IxsplitSidecar) : Except String ByteArray := do
  match IxVersion.validateProduction s.version with
  | .error e => throw s!"encodeIxsplit: {e.toMessage}"
  | .ok _ => pure ()
  if !Addr64.tableValid (s.entries.map (·.target)) then
    throw "encodeIxsplit: entries must be 64B strictly ascending by target"
  for e in s.entries do
    match e.plan with
    | .a1Hoist cuts =>
      if cuts.isEmpty then throw "encodeIxsplit A1: empty cuts rejected"
      for c in cuts do
        if !c.auxAddr.isValid then throw "encodeIxsplit A1: non-64B auxAddr"
      for i in [1:cuts.size] do
        if !(cuts[i - 1]!.nodeId < cuts[i]!.nodeId) then
          throw "encodeIxsplit A1: cuts must be strictly ascending by nodeId"
    | .a2EqTrace l r eqRoot steps =>
      if !l.isValid || !r.isValid || !eqRoot.isValid then
        throw "encodeIxsplit A2: non-64B root address"
      if steps.isEmpty then throw "encodeIxsplit A2: empty steps rejected"
      for st in steps do
        if !st.lhsAddr.isValid || !st.rhsAddr.isValid || !st.stepProofAddr.isValid then
          throw "encodeIxsplit A2: non-64B step address"
      if steps[0]!.lhsAddr != l || steps[steps.size - 1]!.rhsAddr != r then
        throw "encodeIxsplit A2: step endpoints do not match (lhsRoot, rhsRoot)"
      for i in [1:steps.size] do
        if steps[i - 1]!.rhsAddr != steps[i]!.lhsAddr then
          throw "encodeIxsplit A2: broken Eq.trans chain"
    | .b1Judgment t ctx a b =>
      if !t.isValid || !ctx.isValid || !a.isValid || !b.isValid then
        throw "encodeIxsplit B1: non-64B judgment address"
  return runPut do
    putVersionHeader IXSPLIT_TAG_0 IXSPLIT_TAG_1 s.version
    putTagN0 0 s.entries.size.toUInt64
    for e in s.entries do
      putBytes e.target.hash
      match e.plan with
      | .a1Hoist cuts =>
        putU8 1
        putTagN0 0 cuts.size.toUInt64
        for c in cuts do
          putTagN0 0 c.nodeId
          putBytes c.auxAddr.hash
      | .a2EqTrace l r eqRoot steps =>
        putU8 2
        putBytes l.hash
        putBytes r.hash
        putBytes eqRoot.hash
        putTagN0 0 steps.size.toUInt64
        for st in steps do
          putBytes st.lhsAddr.hash
          putBytes st.rhsAddr.hash
          putBytes st.stepProofAddr.hash
      | .b1Judgment t ctx a b =>
        putU8 3
        putBytes t.hash
        putBytes ctx.hash
        putBytes a.hash
        putBytes b.hash

def decodeIxsplit (bytes : ByteArray) : Except String IxsplitSidecar := do
  let s ← runGetExact (do
    let version ← checkVersionHeader IXSPLIT_TAG_0 IXSPLIT_TAG_1 "decodeIxsplit"
    let nEntries := (← getTagN0).value
    checkCount nEntries 65
    let mut entries := Array.mkEmpty nEntries.toNat
    for _ in [0:nEntries.toNat] do
      let target : Addr64 := ⟨← getBytes 64⟩
      let kind ← getU8
      let plan ←
        match kind with
        | 1 =>
          let n := (← getTagN0).value
          checkCount n 65
          let mut cuts := Array.mkEmpty n.toNat
          for _ in [0:n.toNat] do
            let nodeId := (← getTagN0).value
            let auxAddr : Addr64 := ⟨← getBytes 64⟩
            cuts := cuts.push { nodeId, auxAddr }
          pure (.a1Hoist cuts)
        | 2 =>
          let l : Addr64 := ⟨← getBytes 64⟩
          let r : Addr64 := ⟨← getBytes 64⟩
          let eqRoot : Addr64 := ⟨← getBytes 64⟩
          let n := (← getTagN0).value
          checkCount n 192
          let mut steps := Array.mkEmpty n.toNat
          for _ in [0:n.toNat] do
            let la : Addr64 := ⟨← getBytes 64⟩
            let ra : Addr64 := ⟨← getBytes 64⟩
            let pa : Addr64 := ⟨← getBytes 64⟩
            steps := steps.push { lhsAddr := la, rhsAddr := ra, stepProofAddr := pa }
          pure (.a2EqTrace l r eqRoot steps)
        | 3 =>
          let t : Addr64 := ⟨← getBytes 64⟩
          let ctx : Addr64 := ⟨← getBytes 64⟩
          let a : Addr64 := ⟨← getBytes 64⟩
          let b : Addr64 := ⟨← getBytes 64⟩
          pure (.b1Judgment t ctx a b)
        | _ => throw s!"decodeIxsplit: invalid plan kind {kind}"
      entries := entries.push { target, plan }
    pure { version, entries }) bytes
  let re ← encodeIxsplit s
  if re != bytes then
    throw "decodeIxsplit: non-canonical encoding (re-encode mismatch)"
  pure s

end Ix.IxonV6.SidecarsV6
