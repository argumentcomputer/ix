module

public import IxCK.Ixon.V6.Types
public import IxCK.Ixon.V6.NodeV6
public import IxCK.Ixon.V6.CodecV6
public import Std.Data.HashMap

/-!
# Linear-Time `WireCheckV6` Bijectivity Gate (`O(N)`)

Enforces every canonicality condition of `IxON v6` (§3.1–§3.2):
* Header legality: `Defn` `.thm` has empty `DefAsserts`; `Muts` non-empty;
  `CtorHdr.fieldModes` canonical; projections have 0 tables/nodes/roots and
  exact 64-byte `block`.
* Table canonicality: 64-byte `B2M16` addresses strictly ascending (`constRefs`,
  `natBlobs`, `strBlobs`), `univs` strictly ascending by `putUniv` bytes, and
  **100% table utilization** (every table entry referenced `>= 1` time).
* Post-order `NodeV6` DAG canonicality (`O(N)` single pass):
  - Rejects any `NodeV6` failing `nodeWF`.
  - Rejects any explicit slot with `d >= i`, `c == top - 1`, or
    `isInlineNode (nodes[c]) == true`.
  - Rejects any implicit slot with `top == 0`.
  - Rejects any `*_MODED` opcode on a `.thm` root or reachable from a `.thm` root.
  - Rejects duplicate `!isInline` node keys (non-minimal DAG).
  - Rejects un-fused `deg = 1` spine children (`APP`, `LAM`/`LAM_MODED`, `ALL`/`ALL_MODED`).
  - Rejects unreferenced non-root nodes and out-of-range root deltas.
  - Verifies exact post-order DFS finish order (`encodeDagV6` match in `O(N)`).
-/

@[expose] public section

namespace Ixon.V6.WireCheck

open Ixon
open Ixon.V6.NodeCodec
open Ixon.V6.Codec

/-- Resolved semantic key for a single `NodeV6` after resolving child IDs and
canonically identifying repeated `!isInline` sub-DAGs. -/
inductive ResolvedKey where
  | sort (uIdx : UInt64)
  | var (bvar : UInt64)
  | ref (idx : UInt64) (us : Array UInt64)
  | recur (idx : UInt64) (us : Array UInt64)
  | prj (idx field : UInt64) (child : Nat)
  | str (idx : UInt64)
  | natImm (v : UInt64)
  | natBlob (idx : UInt64)
  | app (children : Array Nat)
  | lam (children : Array Nat) (modes : Array AllMode)
  | all (children : Array Nat) (modes : Array AllMode)
  | letE (nonDep : Bool) (mode : LetMode) (ty val body : Nat)
  deriving BEq, Hashable

/-- Spine family tag for checking maximal `deg = 1` telescope fusion. -/
inductive SpineKind where
  | none | app | lam | all
  deriving BEq

def nodeSpineKind : NodeV6 → SpineKind
  | .app _ => .app
  | .lam _ | .lamModed .. => .lam
  | .all _ | .allModed .. => .all
  | _ => .none

/-- Resolve a `ConstantV6` node array into `(lo[], resolvedChildIds[][], refCount[])`
while validating `O(N)` slot canonicality, table bounds/usage, and `.thm` mode ban. -/
def resolveAndCheckNodes (c : ConstantV6) :
    Except String (Array (Array Nat) × Array Nat × Array Nat) := do
  let n := c.nodes.size
  let nRefs := c.constRefs.size
  let nNats := c.natBlobs.size
  let nStrs := c.strBlobs.size
  let nUnivs := c.univs.size
  let mut refUsed := Array.replicate nRefs false
  let mut natUsed := Array.replicate nNats false
  let mut strUsed := Array.replicate nStrs false
  let mut univUsed := Array.replicate nUnivs false
  let mut lo := Array.replicate n 0
  let mut childIds : Array (Array Nat) := Array.mkEmpty n
  let mut nodeDeg := Array.replicate n 0
  let mut hasModed := Array.replicate n false
  for i in [0:n] do
    let nd := c.nodes[i]!
    if !nodeWF nd then
      throw s!"WireCheckV6: node {i} violates NodeV6 invariants"
    -- Mark header table uses and check bounds.
    match nd with
    | .sort u =>
      if u.toNat ≥ nUnivs then throw s!"WireCheckV6: node {i} sort univ out of bounds"
      univUsed := univUsed.set! u.toNat true
    | .ref r us =>
      if r.toNat ≥ nRefs then throw s!"WireCheckV6: node {i} ref out of bounds"
      refUsed := refUsed.set! r.toNat true
      for u in us do
        if u.toNat ≥ nUnivs then throw s!"WireCheckV6: node {i} ref univ out of bounds"
        univUsed := univUsed.set! u.toNat true
    | .recur _ us =>
      for u in us do
        if u.toNat ≥ nUnivs then throw s!"WireCheckV6: node {i} recur univ out of bounds"
        univUsed := univUsed.set! u.toNat true
    | .prj r _ _ =>
      if r.toNat ≥ nRefs then throw s!"WireCheckV6: node {i} prj ref out of bounds"
      refUsed := refUsed.set! r.toNat true
    | .str s =>
      if s.toNat ≥ nStrs then throw s!"WireCheckV6: node {i} str blob out of bounds"
      strUsed := strUsed.set! s.toNat true
    | .natBlob b =>
      if b.toNat ≥ nNats then throw s!"WireCheckV6: node {i} nat blob out of bounds"
      natUsed := natUsed.set! b.toNat true
    | _ => pure ()
    -- Validate post-order slots right-to-left using `lo[]`.
    let slots := nd.childSlots
    let mut resolved := Array.replicate slots.size 0
    let mut top := i
    let mut s := slots.size
    let mut modedSub := nd.isModed
    while s > 0 do
      s := s - 1
      match slots[s]! with
      | .implicit =>
        if top == 0 then
          throw s!"WireCheckV6: node {i} slot {s} implicit underflow (top = 0)"
        let cid := top - 1
        resolved := resolved.set! s cid
        nodeDeg := nodeDeg.set! cid (nodeDeg[cid]! + 1)
        modedSub := modedSub || hasModed[cid]!
        top := lo[cid]!
      | .explicit d =>
        if d.toNat ≥ i then
          throw s!"WireCheckV6: node {i} slot {s} explicit delta {d} >= node index {i}"
        let cid := i - 1 - d.toNat
        if top > 0 && cid == top - 1 then
          throw s!"WireCheckV6: node {i} slot {s} explicit ref hits implicit top-1 ({cid})"
        if isInlineNode c.nodes[cid]! then
          throw s!"WireCheckV6: node {i} slot {s} explicit ref targets inline leaf {cid}"
        resolved := resolved.set! s cid
        nodeDeg := nodeDeg.set! cid (nodeDeg[cid]! + 1)
        modedSub := modedSub || hasModed[cid]!
    lo := lo.set! i top
    childIds := childIds.push resolved
    hasModed := hasModed.set! i modedSub
  -- Check root deltas and `.thm` mode ban.
  let rootThm := c.hdr.rootIsThm
  if c.roots.size != c.hdr.nRoots then
    throw s!"WireCheckV6: expected {c.hdr.nRoots} roots, got {c.roots.size}"
  let mut rootIds := Array.mkEmpty c.roots.size
  for r in [0:c.roots.size] do
    let d := c.roots[r]!
    if d.toNat ≥ n then
      throw s!"WireCheckV6: root {r} delta {d} >= nodes.size {n}"
    let rid := n - 1 - d.toNat
    rootIds := rootIds.push rid
    nodeDeg := nodeDeg.set! rid (nodeDeg[rid]! + 1)
    if r < rootThm.size && rootThm[r]! && hasModed[rid]! then
      throw s!"WireCheckV6: theorem root {r} contains forbidden moded opcode (0xC..0xE)"
  -- Enforce 100% table utilization.
  for i in [0:nRefs] do
    if !refUsed[i]! then throw s!"WireCheckV6: unused constRefs[{i}]"
  for i in [0:nNats] do
    if !natUsed[i]! then throw s!"WireCheckV6: unused natBlobs[{i}]"
  for i in [0:nStrs] do
    if !strUsed[i]! then throw s!"WireCheckV6: unused strBlobs[{i}]"
  for i in [0:nUnivs] do
    if !univUsed[i]! then throw s!"WireCheckV6: unused univs[{i}]"
  -- Enforce every node is reachable and verify minimal DAG + maximal fusion.
  let mut seenKeys : Std.HashMap ResolvedKey Nat := {}
  let mut canonId := Array.replicate n 0
  for i in [0:n] do
    if nodeDeg[i]! == 0 then
      throw s!"WireCheckV6: unreachable dead node {i}"
    let nd := c.nodes[i]!
    let cs := childIds[i]!
    let ccs := cs.map (canonId[·]!)
    let key : ResolvedKey :=
      match nd with
      | .sort u => .sort u
      | .var b => .var b
      | .ref r us => .ref r us
      | .recur r us => .recur r us
      | .prj r f _ => .prj r f ccs[0]!
      | .str s => .str s
      | .natImm v => .natImm v
      | .natBlob b => .natBlob b
      | .app _ => .app ccs
      | .lam _ => .lam ccs (Array.replicate (ccs.size - 1) {})
      | .all _ => .all ccs (Array.replicate (ccs.size - 1) {})
      | .letE nonDep _ _ _ => .letE nonDep (.value .many) ccs[0]! ccs[1]! ccs[2]!
      | .letModed nonDep m _ _ _ => .letE nonDep m ccs[0]! ccs[1]! ccs[2]!
      | .lamModed _ ms => .lam ccs ms
      | .allModed _ ms => .all ccs ms
    if !isInlineNode nd then
      if seenKeys.contains key then
        throw s!"WireCheckV6: duplicate non-inline DAG node {i}"
      seenKeys := seenKeys.insert key i
      canonId := canonId.set! i i
      -- Check maximal `deg = 1` telescope fusion: head of APP or body of LAM/ALL
      -- cannot be a `deg = 1` node of the same spine family.
      match nodeSpineKind nd with
      | .app =>
        let head := cs[0]!
        if nodeDeg[head]! == 1 && nodeSpineKind c.nodes[head]! == .app then
          throw s!"WireCheckV6: un-fused deg=1 APP spine at node {i} -> {head}"
      | .lam =>
        let body := cs[cs.size - 1]!
        if nodeDeg[body]! == 1 && nodeSpineKind c.nodes[body]! == .lam then
          throw s!"WireCheckV6: un-fused deg=1 LAM spine at node {i} -> {body}"
      | .all =>
        let body := cs[cs.size - 1]!
        if nodeDeg[body]! == 1 && nodeSpineKind c.nodes[body]! == .all then
          throw s!"WireCheckV6: un-fused deg=1 ALL spine at node {i} -> {body}"
      | .none => pure ()
    else
      canonId := canonId.set! i (seenKeys[key]?.getD i)
      seenKeys := seenKeys.insert key (seenKeys[key]?.getD i)
  -- Verify exact 1-pass left-to-right post-order DFS emission order (`O(N)`).
  let mut visited := Array.replicate n false
  let mut stack : Array (Nat × Bool) := #[]
  let mut ri := rootIds.size
  while ri > 0 do
    ri := ri - 1
    stack := stack.push (rootIds[ri]!, false)
  let mut expectedPos := 0
  while !stack.isEmpty do
    let (id, isFinish) := stack.back!
    stack := stack.pop
    if !isFinish then
      if visited[id]! then continue
      stack := stack.push (id, true)
      let cs := childIds[id]!
      let mut j := cs.size
      while j > 0 do
        j := j - 1
        stack := stack.push (cs[j]!, false)
    else
      if visited[id]! then continue
      if id != expectedPos then
        throw s!"WireCheckV6: non-canonical DFS finish order (expected node {expectedPos}, got {id})"
      visited := visited.set! id true
      expectedPos := expectedPos + 1
  if expectedPos != n then
    throw s!"WireCheckV6: DFS visited {expectedPos} nodes, expected {n}"
  pure (childIds, lo, rootIds)

/-- Check `VariantHdr` well-formedness (`.thm` asserts, 64B proj block, non-empty `muts`). -/
def checkVariantHdr (hdr : VariantHdr) : Except String Unit := do
  match hdr with
  | .defn .thm _ asserts _ =>
    if asserts != {} then throw "WireCheckV6: theorem has non-empty DefAsserts"
  | .cPrj _ _ blk | .rPrj _ blk | .iPrj _ blk | .dPrj _ blk =>
    if !blk.isValid then throw "WireCheckV6: projection block address is not 64 bytes"
  | .muts members =>
    if members.isEmpty then throw "WireCheckV6: empty mutual block"
    for m in members do
      match m with
      | .defn .thm _ asserts _ =>
        if asserts != {} then throw "WireCheckV6: mutual theorem has non-empty DefAsserts"
      | .indc _ _ _ _ ctors =>
        for ctor in ctors do
          if !ctor.fieldModes.isInherited &&
             ctor.fieldModes.toArray.size != ctor.fields.toNat then
            throw "WireCheckV6: constructor fieldModes length mismatch"
      | _ => pure ()
  | _ => pure ()

/-- Complete linear-time `O(N)` bijectivity admission check for a `ConstantV6`. -/
def checkConstantV6 (c : ConstantV6) : Except String Unit := do
  checkVariantHdr c.hdr
  if c.hdr.isProj then
    if !c.constRefs.isEmpty || !c.natBlobs.isEmpty || !c.strBlobs.isEmpty ||
       !c.univs.isEmpty || !c.nodes.isEmpty || !c.roots.isEmpty then
      throw "WireCheckV6: projection constant must carry 0 tables/nodes/roots"
    return ()
  if !Addr64.tableValid c.constRefs then
    throw "WireCheckV6: constRefs must be 64-byte strictly ascending"
  if !Addr64.tableValid c.natBlobs then
    throw "WireCheckV6: natBlobs must be 64-byte strictly ascending"
  if !Addr64.tableValid c.strBlobs then
    throw "WireCheckV6: strBlobs must be 64-byte strictly ascending"
  if !univTableSorted c.univs then
    throw "WireCheckV6: univs must be strictly ascending by putUniv bytes"
  if c.nodes.isEmpty then
    throw "WireCheckV6: non-projection constant must have >= 1 node"
  let _ ← resolveAndCheckNodes c
  pure ()

/-- Canonical `IxON v6` decoder: parses wire bytes, enforces `WireCheckV6`, AND
verifies exact canonical re-encoding (`encodeConstantV6 c == .ok bytes`). -/
def decodeConstantV6Checked (bytes : ByteArray) : Except String ConstantV6 := do
  let c ← decodeConstantV6 bytes
  checkConstantV6 c
  let re ← encodeConstantV6 c
  if re != bytes then
    throw "decodeConstantV6Checked: non-canonical wire encoding (re-encode mismatch)"
  pure c

end Ixon.V6.WireCheck
