import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import Blake3.Pure
import IxCCAiur.Compression.FixedIxvmPure

/-!
# Export Tool for Compiled `FixedIxvmKey` Static Tables (`FixedIxvmExport`)

Decodes a Protocol `v6` (layout 7, stage-1 pinning) `IxVM` verifying key binary into
`StarkWire.SysKey` in linear time over `ByteArray`, validates `FixedIxvmPure.FixedKeyData.admitted`
using O(1) `Array`-indexed mirrors of `FastBoolFacts.analyzeVkCircuitsV2`, and serializes the nine
static tables to the `ixcc-aiur/fixed-ixvm-tables/1` JSON format consumed by
`ixcc-aiur --ixvm-tables <path>`.

CLI usage:
```bash
IxCCAiur/.lake/build/bin/fixed-ixvm-export <vk.bin> <out.json>
```
-/

set_option autoImplicit false

open StarkWire CompressWrapPure CompressionFastLookupExtra FastBoolFacts FixedIxvmPure

namespace FixedIxvmExport

private def readU8 (bytes : ByteArray) (pos : Nat) : Except String (UInt8 × Nat) :=
  if h : pos < bytes.size then .ok (bytes[pos], pos + 1)
  else .error s!"fixed-ixvm-export: unexpected EOF reading u8 at offset {pos}"

private def readU16LE (bytes : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  let (b0, p1) ← readU8 bytes pos
  let (b1, p2) ← readU8 bytes p1
  pure (b0.toNat + 256 * b1.toNat, p2)

private def readU32LE (bytes : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  let (lo, p1) ← readU16LE bytes pos
  let (hi, p2) ← readU16LE bytes p1
  pure (lo + 65536 * hi, p2)

private def readU64LE (bytes : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  let (lo, p1) ← readU32LE bytes pos
  let (hi, p2) ← readU32LE bytes p1
  pure (lo + 4294967296 * hi, p2)

private def readBytesExact (bytes : ByteArray) (pos n : Nat) : Except String (ByteArray × Nat) :=
  if pos + n ≤ bytes.size then .ok (bytes.extract pos (pos + n), pos + n)
  else .error s!"fixed-ixvm-export: unexpected EOF reading {n} bytes at offset {pos}"

private def u64BytesOfNatFast (n : Nat) : U64Bytes :=
  { b0 := n % 256
    b1 := (n / 256) % 256
    b2 := (n / 65536) % 256
    b3 := (n / 16777216) % 256
    b4 := (n / 4294967296) % 256
    b5 := (n / 1099511627776) % 256
    b6 := (n / 281474976710656) % 256
    b7 := (n / 72057594037927936) % 256 }

@[inline] private def byteGetD (bs : ByteArray) (idx : Nat) : UInt8 :=
  if h : idx < bs.size then bs[idx] else 0

private def u64BytesFromSlice (bs : ByteArray) (off : Nat) : U64Bytes :=
  let getB (k : Nat) : Nat := (byteGetD bs (off + k)).toNat
  { b0 := getB 0, b1 := getB 1, b2 := getB 2, b3 := getB 3
    b4 := getB 4, b5 := getB 5, b6 := getB 6, b7 := getB 7 }

private def digestBytesFromSlice (bs : ByteArray) (off : Nat) : DigestBytes :=
  { d0 := u64BytesFromSlice bs off
    d1 := u64BytesFromSlice bs (off + 8)
    d2 := u64BytesFromSlice bs (off + 16)
    d3 := u64BytesFromSlice bs (off + 24) }

private def natListOfArray (xs : Array Nat) : NatList :=
  xs.foldr (fun x acc => .cons x acc) .nil

private def sysNodeListOfArray (xs : Array SysNode) : SysNodeList :=
  xs.foldr (fun x acc => .cons x acc) .nil

private def sysLookupListOfArray (xs : Array SysLookup) : SysLookupList :=
  xs.foldr (fun x acc => .cons x acc) .nil

private def sysCircuitListOfArray (xs : Array SysCircuit) : SysCircuitList :=
  xs.foldr (fun x acc => .cons x acc) .nil

private def optIdxListOfArray (xs : Array OptIdx) : OptIdxList :=
  xs.foldr (fun x acc => .cons x acc) .nil

private def u64ListOfArray (xs : Array U64Bytes) : U64List :=
  xs.foldr (fun x acc => .cons x acc) .nil

private def arrayOfNatList (xs : NatList) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut cur := xs
  while true do
    match cur with
    | .nil => break
    | .cons x rest =>
      out := out.push x
      cur := rest
  return out

private def arrayOfSysNodeList (xs : SysNodeList) : Array SysNode := Id.run do
  let mut out : Array SysNode := #[]
  let mut cur := xs
  while true do
    match cur with
    | .nil => break
    | .cons x rest =>
      out := out.push x
      cur := rest
  return out

private def arrayOfU64List (xs : U64List) : Array U64Bytes := Id.run do
  let mut out : Array U64Bytes := #[]
  let mut cur := xs
  while true do
    match cur with
    | .nil => break
    | .cons x rest =>
      out := out.push x
      cur := rest
  return out

private def readNodesGo (bytes : ByteArray) (pos nodeIdx : Nat) :
    Nat → Array SysNode → Except String (Array SysNode × Nat)
  | 0, acc => .ok (acc, pos)
  | rem + 1, acc => do
    let (tagB, p1) ← readU8 bytes pos
    let (nd, p2) ← match tagB.toNat with
      | 0 => do
        let (c, p2) ← readU16LE bytes p1
        pure (.const c, p2)
      | 1 => do
        let (c, p2) ← readU64LE bytes p1
        if 65536 ≤ c && c < glPrime then pure (.const c, p2)
        else .error s!"fixed-ixvm-export: non-canonical ConstBig {c} at node {nodeIdx}"
      | 2 => do
        let (idxB, p2) ← readU8 bytes p1
        if idxB.toNat < 12 then pure (.pub idxB.toNat, p2)
        else .error s!"fixed-ixvm-export: public input index {idxB.toNat} out of bounds"
      | 3 => pure (.isFirstRow, p1)
      | 4 => pure (.isLastRow, p1)
      | 5 => pure (.isTransition, p1)
      | 6 => do
        let (a, p2) ← readU16LE bytes p1
        let (b, p3) ← readU16LE bytes p2
        if a < nodeIdx && b < nodeIdx then pure (.add a b, p3)
        else .error s!"fixed-ixvm-export: add child out of topological order at node {nodeIdx}"
      | 7 => do
        let (a, p2) ← readU16LE bytes p1
        let (b, p3) ← readU16LE bytes p2
        if a < nodeIdx && b < nodeIdx then pure (.sub a b, p3)
        else .error s!"fixed-ixvm-export: sub child out of topological order at node {nodeIdx}"
      | 8 => do
        let (a, p2) ← readU16LE bytes p1
        let (b, p3) ← readU16LE bytes p2
        if a < nodeIdx && b < nodeIdx then pure (.mul a b, p3)
        else .error s!"fixed-ixvm-export: mul child out of topological order at node {nodeIdx}"
      | 9 => do
        let (a, p2) ← readU16LE bytes p1
        if a < nodeIdx then pure (.neg a, p2)
        else .error s!"fixed-ixvm-export: neg child out of topological order at node {nodeIdx}"
      | 10 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 0 0 idx, p2)
      | 11 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 0 1 idx, p2)
      | 12 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 1 0 idx, p2)
      | 13 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 1 1 idx, p2)
      | 14 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 2 0 idx, p2)
      | 15 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 2 1 idx, p2)
      | t => .error s!"fixed-ixvm-export: unknown SysNode tag {t} at node {nodeIdx}"
    readNodesGo bytes p2 (nodeIdx + 1) rem (acc.push nd)

private def readU16sGo (bytes : ByteArray) (pos : Nat) :
    Nat → Array Nat → Except String (Array Nat × Nat)
  | 0, acc => .ok (acc, pos)
  | rem + 1, acc => do
    let (v, p1) ← readU16LE bytes pos
    readU16sGo bytes p1 rem (acc.push v)

private def readLookupsGo (bytes : ByteArray) (pos : Nat) :
    Nat → Array SysLookup → Except String (Array SysLookup × Nat)
  | 0, acc => .ok (acc, pos)
  | rem + 1, acc => do
    let (mid, p1) ← readU16LE bytes pos
    let (ac, p2) ← readU16LE bytes p1
    let (args, p3) ← readU16sGo bytes p2 ac (Array.mkEmpty ac)
    readLookupsGo bytes p3 rem (acc.push { multNode := mid, args := natListOfArray args })

private def readCircuitFast (bytes : ByteArray) (pos : Nat) :
    Except String (SysCircuit × Array U64Bytes × Nat) := do
  let (mw, p1) ← readU16LE bytes pos
  unless mw > 0 do
    .error "fixed-ixvm-export: main_width must be positive"
  let (pw, p2) ← readU16LE bytes p1
  let (ph, p3) ← readU32LE bytes p2
  unless (pw == 0) == (ph == 0) do
    .error "fixed-ixvm-export: preprocessed_width == 0 must match preprocessed_height == 0"
  unless ph == 0 || (ph &&& (ph - 1)) == 0 do
    .error "fixed-ixvm-export: preprocessed_height must be zero or a power of two"
  let (md, p4) ← readU16LE bytes p3
  let (kB, p5) ← readU8 bytes p4
  let k := kB.toNat
  unless 1 ≤ k && k ≤ 8 do
    .error s!"fixed-ixvm-export: lookup_group_size {k} must be in 1..8"
  let (ncount, p6) ← readU16LE bytes p5
  let (lplen, p7) ← readU16LE bytes p6
  unless lplen ≤ ncount do
    .error "fixed-ixvm-export: lookup_prefix_len exceeds node_count"
  let (nodes, p8) ← readNodesGo bytes p7 0 ncount (Array.mkEmpty ncount)
  let (zcount, p9) ← readU16LE bytes p8
  let (zeros, p10) ← readU16sGo bytes p9 zcount (Array.mkEmpty zcount)
  let (lcount, p11) ← readU16LE bytes p10
  let (lookups, p12) ← readLookupsGo bytes p11 lcount (Array.mkEmpty lcount)
  let logupGroups := (lcount + k - 1) / k
  let s2w := max logupGroups 1 * 3
  let constraintCount := zcount + s2w
  let circ : SysCircuit :=
    { nodes := sysNodeListOfArray nodes
      nodeCount := ncount
      zeros := natListOfArray zeros
      maxDegree := md
      lookups := sysLookupListOfArray lookups
      lookupGroupSize := k
      mainWidth := mw
      prepWidth := pw
      prepHeight := ph
      stage2Width := s2w }
  let limbs : Array U64Bytes :=
    #[ u64BytesOfNatFast constraintCount
     , u64BytesOfNatFast md
     , u64BytesOfNatFast ph
     , u64BytesOfNatFast pw
     , u64BytesOfNatFast mw
     , u64BytesOfNatFast s2w
     , u64BytesOfNatFast k ]
  pure (circ, limbs, p12)

private def readCircuitsGo (bytes : ByteArray) (pos : Nat) :
    Nat → Array SysCircuit → Array U64Bytes →
    Except String (Array SysCircuit × Array U64Bytes × Nat)
  | 0, accC, accL => .ok (accC, accL, pos)
  | rem + 1, accC, accL => do
    let (c, ls, p1) ← readCircuitFast bytes pos
    readCircuitsGo bytes p1 rem (accC.push c) (accL ++ ls)

private def readOptCommitFast (bytes : ByteArray) (pos : Nat) :
    Except String (OptCommit × Nat) := do
  let (tagB, p1) ← readU8 bytes pos
  match tagB.toNat with
  | 0 => pure (.noCommit, p1)
  | 1 => do
    let (n, p2) ← readU16LE bytes p1
    unless n == 1 do
      .error s!"fixed-ixvm-export: expected single-root preprocessed cap, got {n}"
    let (capBytes, p3) ← readBytesExact bytes p2 32
    pure (.someCommit (.cons (digestBytesFromSlice capBytes 0) .nil), p3)
  | t => .error s!"fixed-ixvm-export: invalid opt_commit tag {t}"

private def readOptIndicesGo (bytes : ByteArray) (pos cnt : Nat) (hasCommit : Bool) :
    Nat → Array OptIdx → Except String (Array OptIdx × Nat)
  | 0, acc => .ok (acc, pos)
  | rem + 1, acc => do
    let (v, p1) ← readU16LE bytes pos
    if v == 65535 then
      readOptIndicesGo bytes p1 cnt hasCommit rem (acc.push .noIdx)
    else do
      unless hasCommit do
        .error "fixed-ixvm-export: preprocessed index requires preprocessed commit"
      unless v == cnt do
        .error s!"fixed-ixvm-export: preprocessed index {v} does not match rank {cnt}"
      readOptIndicesGo bytes p1 (cnt + 1) hasCommit rem (acc.push (.someIdx v))

/-- Parse Protocol `v6` layout 7 verifying-key bytes directly into `StarkWire.SysKey`. -/
def parseVkFast (bytes : ByteArray) : Except String SysKey := do
  let (protoVer, p1) ← readU16LE bytes 0
  unless protoVer == 7 do
    .error s!"fixed-ixvm-export: expected key layout 7, got {protoVer}"
  let (extDeg, p2) ← readU16LE bytes p1
  unless extDeg == 3 do
    .error s!"fixed-ixvm-export: expected Fp^3 (degree 3), got {extDeg}"
  let (friBatching, p3) ← readU16LE bytes p2
  unless friBatching == 1 do
    .error s!"fixed-ixvm-export: expected FriBatching::Tensor (tag 1), got {friBatching}"
  let (vkDigestBytes, p4) ← readBytesExact bytes p3 32
  let (p0, q1) ← readU16LE bytes p4
  let (pp1, q2) ← readU16LE bytes q1
  let (pp2, q3) ← readU16LE bytes q2
  let (pp3, q4) ← readU16LE bytes q3
  let (pp4, q5) ← readU16LE bytes q4
  let (pp5, q6) ← readU16LE bytes q5
  let (pp6, q7) ← readU16LE bytes q6
  let (pp7, q7b) ← readU16LE bytes q7
  unless pp7 == 1 do
    .error s!"fixed-ixvm-export: stage-1 pinning required, got {pp7}"
  unless 1 ≤ p0 && p0 ≤ 4 do
    .error s!"fixed-ixvm-export: log_blowup {p0} out of range 1..4"
  let (n, q8) ← readU16LE bytes q7b
  let (circuitsArr, shapeCircLimbs, q9) ←
    readCircuitsGo bytes q8 n (Array.mkEmpty n) (Array.mkEmpty (7 * n))
  let (prepCommit, q10) ← readOptCommitFast bytes q9
  let hasCommit := match prepCommit with | .noCommit => false | .someCommit _ => true
  let (prepIndicesArr, q11) ← readOptIndicesGo bytes q10 0 hasCommit n (Array.mkEmpty n)
  unless q11 == bytes.size do
    .error s!"fixed-ixvm-export: trailing bytes ({bytes.size - q11} unread)"
  let circuits := sysCircuitListOfArray circuitsArr
  let prepIndices := optIdxListOfArray prepIndicesArr
  unless trailerOk prepCommit circuits prepIndices == 1 do
    .error "fixed-ixvm-export: trailer rank check failed"
  unless assertCircuitsQdOk circuits (pow2Lb p0) == 1 do
    .error "fixed-ixvm-export: circuit quotient degree exceeds 2^log_blowup"
  let vkDig := digestBytesFromSlice vkDigestBytes 0
  let seedHead : Array U64Bytes :=
    #[ u64BytesOfNatFast 3, u64BytesOfNatFast 2, u64BytesOfNatFast 0, u64BytesOfNatFast 1
     , u64BytesOfNatFast p0, u64BytesOfNatFast pp1, u64BytesOfNatFast pp2
     , u64BytesOfNatFast pp3, u64BytesOfNatFast pp4, u64BytesOfNatFast pp5
     , u64BytesOfNatFast pp6, u64BytesOfNatFast 1 ]
  let shapeHead : Array U64Bytes :=
    #[ u64BytesOfNatFast 3, u64BytesOfNatFast 2
     , vkDig.d0, vkDig.d1, vkDig.d2, vkDig.d3
     , u64BytesOfNatFast n ]
  let tlimbs := u64ListOfArray (seedHead ++ shapeHead ++ shapeCircLimbs)
  let params : SysParams :=
    { logBlowup := p0, capHeight := pp1, logFinalPolyLen := pp2, maxLogArity := pp3
      numQueries := pp4, commitPowBits := pp5, queryPowBits := pp6, pinning := pp7 }
  pure { params, transcriptLimbs := tlimbs, circuits, prepCommit, prepIndices }

/-! ## Fast O(1) Array-Indexed Mirror of `FastBoolFacts.analyzeVkCircuitsV2` -/

private def getAff (affs : Array OptAff) (id : Nat) : OptAff :=
  affs.getD id .none

private def getNode (nodes : Array SysNode) (id : Nat) : SysNode :=
  nodes.getD id (.const 0)

private def nodeIsConstEqArr (affs : Array OptAff) (id target : Nat) : Nat :=
  let r := affAsConst (getAff affs id)
  if r.fst == 1 && glEq r.snd target == 1 then 1 else 0

private def nodeIsNegMainCurArr (nodes : Array SysNode) (id : Nat) : Nat :=
  match getNode nodes id with
  | .neg a =>
    match getNode nodes a with
    | .var src off _ => if src == 1 && off == 0 then 1 else 0
    | _ => 0
  | _ => 0

private def buildAffsArr (nodes : Array SysNode) : Array OptAff := Id.run do
  let mut affs : Array OptAff := Array.mkEmpty nodes.size
  for nd in nodes do
    let cur : OptAff := match nd with
      | .const c => .some c .nil
      | .var src off col =>
        if src == 1 && off == 0 then .some 0 (.cons { col := col, coeff := 1 } .nil) else .none
      | .neg a =>
        match affs.getD a .none with
        | .some ca ta => .some (glNeg ca) (affTermsScale ta (glNeg 1))
        | .none => .none
      | .add a b =>
        match affs.getD a .none, affs.getD b .none with
        | .some ca ta, .some cb tb =>
          let r := affTermsAdd ta tb 1024
          if r.ok == 1 then .some (glAdd ca cb) r.terms else .none
        | _, _ => .none
      | .sub a b =>
        match affs.getD a .none, affs.getD b .none with
        | .some ca ta, .some cb tb =>
          let r := affTermsAdd ta (affTermsScale tb (glNeg 1)) 1024
          if r.ok == 1 then .some (glSub ca cb) r.terms else .none
        | _, _ => .none
      | .mul a b =>
        let oa := affs.getD a .none
        let ob := affs.getD b .none
        let ca := affAsConst oa
        if ca.fst == 1 then
          match ob with
          | .some cb tb => .some (glMul ca.snd cb) (affTermsScale tb ca.snd)
          | .none => .none
        else
          let cb := affAsConst ob
          if cb.fst == 1 then
            match oa with
            | .some ca2 ta => .some (glMul ca2 cb.snd) (affTermsScale ta cb.snd)
            | .none => .none
          else .none
      | _ => .none
    affs := affs.push cur
  return affs

private def buildRefsMainArr (nodes : Array SysNode) : Array Bool := Id.run do
  let mut refs : Array Bool := Array.mkEmpty nodes.size
  for nd in nodes do
    let r := match nd with
      | .var src _ _ => src == 1
      | .add a b | .sub a b | .mul a b => refs.getD a false || refs.getD b false
      | .neg a => refs.getD a false
      | _ => false
    refs := refs.push r
  return refs

private def argsRefMainArr (refs : Array Bool) : NatList → Bool
  | .nil => false
  | .cons a rest => refs.getD a false || argsRefMainArr refs rest

private def lookupsRefMainArgArr (refs : Array Bool) : SysLookupList → Bool
  | .nil => false
  | .cons lk rest => argsRefMainArr refs lk.args || lookupsRefMainArgArr refs rest

private def findMemsegCandWArr (affs : Array OptAff) : SysLookupList → NatPair
  | .nil => { fst := 0, snd := 0 }
  | .cons lk rest =>
    let hit : NatPair := match lk.args with
      | .cons a0 (.cons a1 (.cons _ .nil)) =>
        let r0 := affAsConst (getAff affs a0)
        let r1 := affAsConst (getAff affs a1)
        if r0.fst == 1 && r1.fst == 1 && glEq r0.snd 16 == 1 then { fst := 1, snd := r1.snd }
        else { fst := 0, snd := 0 }
      | _ => { fst := 0, snd := 0 }
    if hit.fst == 1 then hit else findMemsegCandWArr affs rest

private def romPayloadMatchArr (affs : Array OptAff) (args : NatList) (col : Nat) : Nat → Nat
  | 0 => match args with | .nil => 1 | _ => 0
  | rem + 1 =>
    match args with
    | .cons a rest =>
      if affIsMainPlusConst (getAff affs a) col 0 == 1 then
        romPayloadMatchArr affs rest (col + 1) rem
      else 0
    | .nil => 0

private def hasLookupRomPullArr (affs : Array OptAff) (lks : SysLookupList)
    (countCol w baseCol addrOff payloadCol : Nat) : Nat :=
  match lks with
  | .nil => 0
  | .cons lk rest =>
    let hit :=
      if affIsNegMain (getAff affs lk.multNode) countCol == 1 then
        match lk.args with
        | .cons a0 (.cons a1 (.cons a2 r3)) =>
          if nodeIsConstEqArr affs a0 2 == 1 &&
             nodeIsConstEqArr affs a1 w == 1 &&
             affIsMainPlusConst (getAff affs a2) baseCol addrOff == 1 then
            romPayloadMatchArr affs r3 payloadCol w
          else 0
        | _ => 0
      else 0
    if hit == 1 then 1 else hasLookupRomPullArr affs rest countCol w baseCol addrOff payloadCol

private def hasLookupMemsegArr (affs : Array OptAff) (lks : SysLookupList)
    (isPull activeCol w addrCol stride lanes : Nat) : Nat :=
  match lks with
  | .nil => 0
  | .cons lk rest =>
    let mOk :=
      if isPull == 0 then affIsMainPlusConst (getAff affs lk.multNode) activeCol 0
      else affIsNegMain (getAff affs lk.multNode) activeCol
    let hit :=
      if mOk == 1 then
        match lk.args with
        | .cons a0 (.cons a1 (.cons a2 .nil)) =>
          let a2Ok :=
            if isPull == 0 then affIsMainPlusConst (getAff affs a2) addrCol 0
            else if lanes == 1 then affIsMainPlusConst (getAff affs a2) addrCol 1
            else affIsBasePlusActives (getAff affs a2) stride lanes
          if nodeIsConstEqArr affs a0 16 == 1 &&
             nodeIsConstEqArr affs a1 w == 1 && a2Ok == 1 then 1 else 0
        | _ => 0
      else 0
    if hit == 1 then 1 else hasLookupMemsegArr affs rest isPull activeCol w addrCol stride lanes

private def checkVecRomLookupsArr (affs : Array OptAff) (lks : SysLookupList)
    (w stride l : Nat) : Nat → Nat
  | 0 => 1
  | rem + 1 =>
    let cCol := 1 + l * stride
    let pCol := 1 + l * stride + 2
    if hasLookupRomPullArr affs lks cCol w 0 l pCol == 1 then
      checkVecRomLookupsArr affs lks w stride (l + 1) rem
    else 0

private def nodeIsMainNextColArr (nodes : Array SysNode) (id expCol : Nat) : Nat :=
  match getNode nodes id with
  | .var src off col => if src == 1 && off == 1 && col == expCol then 1 else 0
  | _ => 0

private def nodeIsAddrStepArr (nodes : Array SysNode) (affs : Array OptAff)
    (id addrCol step : Nat) : Nat :=
  let id2 := match getNode nodes id with | .neg inner => inner | _ => id
  match getNode nodes id2 with
  | .sub a b =>
    let c1 := match getNode nodes a with
      | .sub x y =>
        if nodeIsMainNextColArr nodes x addrCol == 1 &&
           affIsMainPlusConst (getAff affs y) addrCol 0 == 1 &&
           nodeIsConstEqArr affs b step == 1 then 1 else 0
      | _ => 0
    if c1 == 1 then 1
    else if nodeIsMainNextColArr nodes a addrCol == 1 &&
            affIsMainPlusConst (getAff affs b) addrCol step == 1 then 1
    else if affIsMainPlusConst (getAff affs a) addrCol step == 1 &&
            nodeIsMainNextColArr nodes b addrCol == 1 then 1
    else 0
  | _ => 0

private def nodeIsTransAndNextArr (nodes : Array SysNode) (id actCol : Nat) : Nat :=
  let id2 := match getNode nodes id with | .neg inner => inner | _ => id
  match getNode nodes id2 with
  | .mul a b =>
    let m1 := match getNode nodes a with
      | .isTransition =>
        match getNode nodes b with
        | .var src off col => if src == 1 && off == 1 && col == actCol then 1 else 0
        | .neg inner => nodeIsMainNextColArr nodes inner actCol
        | _ => 0
      | _ => 0
    if m1 == 1 then 1
    else match getNode nodes b with
      | .isTransition =>
        match getNode nodes a with
        | .var src off col => if src == 1 && off == 1 && col == actCol then 1 else 0
        | .neg inner => nodeIsMainNextColArr nodes inner actCol
        | _ => 0
      | _ => 0
  | _ => 0

private def hasZeroRomEqArr (nodes : Array SysNode) (affs : Array OptAff) (zeros : NatList)
    (kind c1 c2 k : Nat) : Nat :=
  match zeros with
  | .nil => 0
  | .cons z rest =>
    let z2 := match getNode nodes z with | .neg inner => inner | _ => z
    let hit := match getNode nodes z2 with
      | .mul a b =>
        if kind == 0 then
          let oa := getAff affs a
          let ob := getAff affs b
          if (affIsVarUpToSign oa c1 == 1 && affIsOneMinusVarUpToSign ob c2 == 1) ||
             (affIsVarUpToSign ob c1 == 1 && affIsOneMinusVarUpToSign oa c2 == 1) then 1 else 0
        else if kind == 1 then
          if (nodeIsTransAndNextArr nodes a c1 == 1 && affIsOneMinusVarUpToSign (getAff affs b) c2 == 1) ||
             (nodeIsTransAndNextArr nodes b c1 == 1 && affIsOneMinusVarUpToSign (getAff affs a) c2 == 1) then 1 else 0
        else
          if (nodeIsTransAndNextArr nodes a c1 == 1 && nodeIsAddrStepArr nodes affs b c2 k == 1) ||
             (nodeIsTransAndNextArr nodes b c1 == 1 && nodeIsAddrStepArr nodes affs a c2 k == 1) then 1 else 0
      | _ => 0
    if hit == 1 then 1 else hasZeroRomEqArr nodes affs rest kind c1 c2 k

private def checkVecRomZerosArr (nodes : Array SysNode) (affs : Array OptAff) (zeros : NatList)
    (stride l : Nat) : Nat → Nat
  | 0 => 1
  | rem + 1 =>
    let cCol := 1 + l * stride
    let aCol := 2 + l * stride
    let okLane :=
      hasZeroRomEqArr nodes affs zeros 0 aCol aCol 0 == 1 &&
      hasZeroRomEqArr nodes affs zeros 0 cCol aCol 0 == 1
    let okPref :=
      if rem == 0 then true
      else hasZeroRomEqArr nodes affs zeros 0 (2 + (l + 1) * stride) aCol 0 == 1
    if okLane && okPref then checkVecRomZerosArr nodes affs zeros stride (l + 1) rem else 0

private def circuitMemsegWidthArr (circ : SysCircuit) (nodes : Array SysNode)
    (affs : Array OptAff) : NatPair :=
  let lcount := sysLookupListLen circ.lookups
  let zcount := natListLen circ.zeros
  if circ.prepHeight != 0 || circ.prepWidth != 0 || lcount ≤ 2 || zcount ≤ 3 then { fst := 0, snd := 0 }
  else
    let cand := findMemsegCandWArr affs circ.lookups
    if cand.fst == 0 then { fst := 0, snd := 0 }
    else
      let w := cand.snd
      let lanes := if lcount == 3 then 1 else romLanesOf w
      let stride := w + 2
      if lcount != lanes + 2 || circ.mainWidth != 1 + lanes * stride then { fst := 0, snd := 0 }
      else if lanes == 1 then
        let lksOk :=
          hasLookupRomPullArr affs circ.lookups 0 w 2 0 3 == 1 &&
          hasLookupMemsegArr affs circ.lookups 0 1 w 2 stride 1 == 1 &&
          hasLookupMemsegArr affs circ.lookups 1 1 w 2 stride 1 == 1
        let zsOk :=
          hasZeroRomEqArr nodes affs circ.zeros 0 1 1 0 == 1 &&
          hasZeroRomEqArr nodes affs circ.zeros 0 0 1 0 == 1 &&
          hasZeroRomEqArr nodes affs circ.zeros 1 1 1 0 == 1 &&
          hasZeroRomEqArr nodes affs circ.zeros 2 1 2 1 == 1
        if lksOk && zsOk then { fst := 1, snd := w } else { fst := 0, snd := 0 }
      else
        let lksOk :=
          checkVecRomLookupsArr affs circ.lookups w stride 0 lanes == 1 &&
          hasLookupMemsegArr affs circ.lookups 0 2 w 0 stride lanes == 1 &&
          hasLookupMemsegArr affs circ.lookups 1 2 w 0 stride lanes == 1
        let lastAct := 2 + (lanes - 1) * stride
        let zsOk :=
          checkVecRomZerosArr nodes affs circ.zeros stride 0 lanes == 1 &&
          hasZeroRomEqArr nodes affs circ.zeros 1 2 lastAct 0 == 1 &&
          hasZeroRomEqArr nodes affs circ.zeros 2 2 0 lanes == 1
        if lksOk && zsOk then { fst := 1, snd := w } else { fst := 0, snd := 0 }

private def collectMulFactorsArr (nodes : Array SysNode) (affs : Array OptAff) (id : Nat) :
    Nat → CollectMulOut
  | 0 =>
    match getAff affs id with
    | .some c ts => { ok := 1, count := 1, factors := .cons { c := c, ts := ts } .nil }
    | .none => { ok := 0, count := 0, factors := .nil }
  | fuel' + 1 =>
    match getAff affs id with
    | .some c ts => { ok := 1, count := 1, factors := .cons { c := c, ts := ts } .nil }
    | .none =>
      match getNode nodes id with
      | .neg a => collectMulFactorsArr nodes affs a fuel'
      | .mul a b =>
        let r1 := collectMulFactorsArr nodes affs a fuel'
        if r1.ok == 1 then
          let r2 := collectMulFactorsArr nodes affs b fuel'
          if r2.ok == 1 then
            let tot := r1.count + r2.count
            if tot < 4 then { ok := 1, count := tot, factors := affNodesAppend r1.factors r2.factors }
            else { ok := 0, count := 0, factors := .nil }
          else { ok := 0, count := 0, factors := .nil }
        else { ok := 0, count := 0, factors := .nil }
      | _ => { ok := 0, count := 0, factors := .nil }

private structure NatSet where
  list : NatList := .nil
  set : Std.HashSet Nat := ∅

private def NatSet.contains (s : NatSet) (x : Nat) : Bool :=
  s.set.contains x

private def NatSet.add (s : NatSet) (x : Nat) : NatSet :=
  if s.set.contains x then s else { list := .cons x s.list, set := s.set.insert x }

private def NatSet.allIn (s : NatSet) : NatList → Bool
  | .nil => true
  | .cons x rest => s.set.contains x && s.allIn rest

private structure PairSet where
  list : FieldPairList := .nil
  set : Std.HashSet (Nat × Nat) := ∅

private def PairSet.contains (s : PairSet) (a b : Nat) : Bool :=
  s.set.contains (a, b)

private def PairSet.add (s : PairSet) (a b : Nat) : PairSet :=
  if s.set.contains (a, b) then s
  else { list := .cons { fst := a, snd := b } s.list, set := s.set.insert (a, b) }

private def PairSet.addPairsWith (s : PairSet) (u : Nat) : NatList → PairSet
  | .nil => s
  | .cons v rest =>
    let s1 := if u == v then s else s.add u v
    s1.addPairsWith u rest

private def PairSet.addCliquePairs (s : PairSet) : NatList → PairSet
  | .nil => s
  | .cons v rest => (s.addPairsWith v rest).addCliquePairs rest

private def PairSet.addCrossPairs (s : PairSet) (bs : NatList) : NatList → PairSet
  | .nil => s
  | .cons a rest => (s.addPairsWith a bs).addCrossPairs bs rest

private def PairSet.addZwoList (s : PairSet) (p : Nat) : NatList → PairSet
  | .nil => s
  | .cons v rest => (s.add p v).addZwoList p rest

private def affTermsKey (ts : AffTermList) : List (Nat × Nat) :=
  match ts with
  | .nil => []
  | .cons t rest => (t.col, t.coeff) :: affTermsKey rest

private def natListKey (xs : NatList) : List Nat :=
  match xs with
  | .nil => []
  | .cons x rest => x :: natListKey rest

private structure MboolSet where
  list : AffNodeList := .nil
  set : Std.HashSet (List (Nat × Nat)) := ∅

private def MboolSet.add (s : MboolSet) (ts : AffTermList) : MboolSet :=
  let k := affTermsKey ts
  if s.set.contains k then s
  else { list := .cons { c := 0, ts := ts } s.list, set := s.set.insert k }

private structure FastScanState where
  zvars : NatSet := {}
  vbool : NatSet := {}
  zwo : PairSet := {}
  disj : PairSet := {}
  zaffs : ZwoAffList := .nil
  excls : ExclEdgeList := .nil
  tags : TagEqList := .nil
  mbools : MboolSet := {}
  mExcls : ColListPairList := .nil
  leSums : ExclEdgeList := .nil
  lins : AffNodeList := .nil
  triples : TripleZeroList := .nil

private def checkMboolPairFast (ca : Nat) (ta : AffTermList) (cb : Nat) (tb : AffTermList)
    (mbools : MboolSet) (mExcls : ColListPairList) : MboolSet × ColListPairList :=
  if glIsZero ca == 0 || affTermsHasTwo ta == 0 then (mbools, mExcls)
  else
    let isCbM1 := glIsZero (glAdd cb 1)
    let isCbP1 := glEq cb 1
    let mb1 :=
      if isCbM1 == 1 || isCbP1 == 1 then
        let eqSame := affTermsEq ta tb
        if isCbM1 == 1 && eqSame == 1 then mbools.add ta
        else if isCbP1 == 1 && eqSame == 1 then mbools.add (affTermsScale ta (glNeg 1))
        else
          let negTb := affTermsScale tb (glNeg 1)
          let eqOpp := affTermsEq ta negTb
          if isCbP1 == 1 && eqOpp == 1 then mbools.add ta
          else if isCbM1 == 1 && eqOpp == 1 then mbools.add (affTermsScale ta (glNeg 1))
          else mbools
      else mbools
    let ua := affUniformCols 0 ta
    let me1 :=
      if ua.ok == 0 then mExcls
      else if isCbP1 == 1 || isCbM1 == 1 then
        let dr := affDropAllCols tb ua.cols (glNeg cb)
        if dr.ok == 1 then
          let ur := affUniformCols 0 dr.terms
          if ur.ok == 1 then .cons { acols := ua.cols, rcols := ur.cols } mExcls
          else mExcls
        else mExcls
      else if glIsZero cb == 1 then
        let ub := affUniformCols 0 tb
        if ub.ok == 1 then .cons { acols := ua.cols, rcols := ub.cols } mExcls
        else mExcls
      else mExcls
    (mb1, me1)

private def processPairDirFast (ca : Nat) (ta : AffTermList) (cb : Nat) (tb : AffTermList)
    (st : FastScanState) : FastScanState :=
  let (mb1, me1) := checkMboolPairFast ca ta cb tb st.mbools st.mExcls
  let om := affOneMinusVar ca ta
  let svB := affSingleVar cb tb
  let zwo1 := if om.fst == 1 && svB.fst == 1 then st.zwo.add om.snd svB.snd else st.zwo
  let zaffs1 :=
    if om.fst == 1 && svB.fst == 0 && glIsZero cb == 1 then
      match tb with
      | .nil => st.zaffs
      | _ => .cons { sCol := om.snd, c := cb, ts := tb } st.zaffs
    else st.zaffs
  let svA := affSingleVar ca ta
  let omB := affOneMinusVar cb tb
  let vbool1 :=
    if svA.fst == 1 && omB.fst == 1 && svA.snd == omB.snd then st.vbool.add svA.snd
    else st.vbool
  let disj1 :=
    if svA.fst == 1 && svB.fst == 1 && svA.snd != svB.snd then st.disj.add svA.snd svB.snd
    else st.disj
  let excls1 :=
    if svA.fst == 1 then
      let u := svA.snd
      let uc := affUniformCols cb tb
      let e1 := if uc.ok == 1 then .cons { uCol := u, cols := uc.cols } st.excls else st.excls
      if glEq cb 1 == 1 || glIsZero (glAdd cb 1) == 1 then
        let dr := affDropTerm tb u (glNeg cb)
        if dr.ok == 1 then
          let ur := affUniformCols 0 dr.terms
          if ur.ok == 1 then .cons { uCol := u, cols := ur.cols } e1 else e1
        else e1
      else e1
    else st.excls
  let ls1 :=
    if svA.fst == 1 then checkLeSumPair svA.snd cb tb st.leSums else st.leSums
  let tags1 :=
    if svA.fst == 1 then
      let tv := affVarMinusConst cb tb
      if tv.ok == 1 then .cons { xCol := tv.col, uCol := svA.snd, val := tv.val } st.tags
      else st.tags
    else st.tags
  { st with
    vbool := vbool1, zwo := zwo1, disj := disj1, zaffs := zaffs1, excls := excls1,
    tags := tags1, mbools := mb1, mExcls := me1, leSums := ls1 }

private def processPairFast (a b : AffNode) (st : FastScanState) : FastScanState :=
  let svA := affSingleVar a.c a.ts
  let zv1 :=
    if svA.fst == 1 && affEqUpToSign a.c a.ts b.c b.ts == 1 then st.zvars.add svA.snd
    else st.zvars
  let st1 := processPairDirFast a.c a.ts b.c b.ts { st with zvars := zv1 }
  processPairDirFast b.c b.ts a.c a.ts st1

private def scanVboolLiteArr (nodes : Array SysNode) (affs : Array OptAff)
    (zeros : NatList) : ScanVboolLiteOut := Id.run do
  let mut zvars : NatSet := {}
  let mut vbool : NatSet := {}
  let mut cur := zeros
  while true do
    match cur with
    | .nil => break
    | .cons z rest =>
      cur := rest
      let r := collectMulFactorsArr nodes affs z 8
      if r.ok == 1 then
        if r.count == 1 then
          match r.factors with
          | .cons f0 _ =>
            let sv := affSingleVar f0.c f0.ts
            if sv.fst == 1 then zvars := zvars.add sv.snd
          | .nil => pure ()
        else if r.count == 2 then
          match r.factors with
          | .cons f0 (.cons f1 _) =>
            let svA := affSingleVar f0.c f0.ts
            let omB := affOneMinusVar f1.c f1.ts
            if svA.fst == 1 && omB.fst == 1 && svA.snd == omB.snd then
              vbool := vbool.add svA.snd
            let svB := affSingleVar f1.c f1.ts
            let omA := affOneMinusVar f0.c f0.ts
            if svB.fst == 1 && omA.fst == 1 && svB.snd == omA.snd then
              vbool := vbool.add svB.snd
          | _ => pure ()
  return { zvars := zvars.list, vbool := vbool.list }

private def scanZerosFactsArr (nodes : Array SysNode) (affs : Array OptAff)
    (zeros : NatList) : FastScanState := Id.run do
  let mut st : FastScanState := {}
  let mut cur := zeros
  while true do
    match cur with
    | .nil => break
    | .cons z rest =>
      cur := rest
      let r := collectMulFactorsArr nodes affs z 8
      if r.ok == 1 then
        if r.count == 1 then
          match r.factors with
          | .cons f0 _ =>
            let sv := affSingleVar f0.c f0.ts
            let zv1 := if sv.fst == 1 then st.zvars.add sv.snd else st.zvars
            let ln1 := if sv.fst == 0 then .cons f0 st.lins else st.lins
            st := { st with zvars := zv1, lins := ln1 }
          | .nil => pure ()
        else if r.count == 2 then
          match r.factors with
          | .cons f0 (.cons f1 _) =>
            st := processPairFast f0 f1 st
          | _ => pure ()
        else if r.count == 3 then
          match r.factors with
          | .cons f0 (.cons f1 (.cons f2 _)) =>
            st := { st with triples := .cons { f0 := f0, f1 := f1, f2 := f2 } st.triples }
          | _ => pure ()
  return st

private def zwoCloseSet (zwo : PairSet) (rounds : Nat) : PairSet := Id.run do
  let mut cur := zwo
  for _ in [:rounds] do
    let mut byFst : Std.HashMap Nat (Array Nat) := ∅
    let mut scan := cur.list
    while true do
      match scan with
      | .nil => break
      | .cons pr rest =>
        scan := rest
        let arr := byFst.getD pr.fst #[]
        byFst := byFst.insert pr.fst (arr.push pr.snd)
    let mut next := cur
    let mut added := false
    let mut rem := cur.list
    while true do
      match rem with
      | .nil => break
      | .cons pr rest =>
        rem := rest
        if let some targets := byFst[pr.snd]? then
          for q in targets do
            if pr.fst != q && !next.contains pr.fst q then
              next := next.add pr.fst q
              added := true
    cur := next
    if !added then break
  return cur

private def affTermsZwoSet (ts : AffTermList) (s : Nat) (zwo : PairSet) : Bool :=
  match ts with
  | .nil => true
  | .cons t rest =>
    if t.col == s || zwo.contains s t.col then affTermsZwoSet rest s zwo else false

private def affVanishesAtSet (a : AffNode) (s : Nat) (zwo : PairSet) : Bool :=
  glIsZero a.c == 1 && affTermsZwoSet a.ts s zwo

private def tryLiftTriplePermSet (sf af bf : AffNode) (st : FastScanState) : FastScanState :=
  let sv := affSingleVar sf.c sf.ts
  if sv.fst == 1 && st.vbool.contains sv.snd &&
     (affVanishesAtSet af sv.snd st.zwo || affVanishesAtSet bf sv.snd st.zwo) then
    processPairFast af bf st
  else st

private def liftTriplesSet (triples : TripleZeroList) (st : FastScanState) : FastScanState := Id.run do
  let mut cur := st
  let mut rem := triples
  while true do
    match rem with
    | .nil => break
    | .cons tr rest =>
      rem := rest
      cur := tryLiftTriplePermSet tr.f0 tr.f1 tr.f2 cur
      cur := tryLiftTriplePermSet tr.f1 tr.f0 tr.f2 cur
      cur := tryLiftTriplePermSet tr.f2 tr.f0 tr.f1 cur
  return cur

private def liftZaffsZwoSet (zaffs : ZwoAffList) (vbool : NatSet) (zwo : PairSet) : PairSet :=
  match zaffs with
  | .nil => zwo
  | .cons za rest =>
    let uc := affUniformCols za.c za.ts
    let zw1 :=
      if uc.ok == 1 && vbool.allIn uc.cols && fieldLe128 (natListLen uc.cols) == 1 then
        zwo.addZwoList za.sCol uc.cols
      else zwo
    liftZaffsZwoSet rest vbool zw1

private def splitLinSbSet (ts : AffTermList) (posCnt posCol : Nat) (negs : NatList)
    (vbool : NatSet) : SplitLinSbOut :=
  match ts with
  | .nil => { ok := if posCnt == 1 then 1 else 0, posCol := posCol, negs := negs }
  | .cons t rest =>
    if !vbool.contains t.col then { ok := 0, posCol := 0, negs := .nil }
    else if glEq t.coeff 1 == 1 then
      if posCnt == 0 then splitLinSbSet rest 1 t.col negs vbool
      else { ok := 0, posCol := 0, negs := .nil }
    else if glIsZero (glAdd t.coeff 1) == 1 then
      splitLinSbSet rest posCnt posCol (.cons t.col negs) vbool
    else { ok := 0, posCol := 0, negs := .nil }

private def liftLinsSet (lins : AffNodeList) (vbool : NatSet)
    (zwo disj : PairSet) : PairSet × PairSet :=
  match lins with
  | .nil => (zwo, disj)
  | .cons ln rest =>
    let (z1, d1) :=
      if glEq ln.c 1 == 1 || glIsZero (glAdd ln.c 1) == 1 then
        let u := affUniformVars ln.ts (glNeg ln.c)
        if u.ok == 1 && vbool.allIn u.cols then
          (zwo, disj.addCliquePairs u.cols)
        else (zwo, disj)
      else if glIsZero ln.c == 1 then
        let r1 := splitLinSbSet ln.ts 0 0 .nil vbool
        if r1.ok == 1 then
          (zwo.addZwoList r1.posCol r1.negs, disj.addCliquePairs r1.negs)
        else
          let r2 := splitLinSbSet (affTermsScale ln.ts (glNeg 1)) 0 0 .nil vbool
          if r2.ok == 1 then
            (zwo.addZwoList r2.posCol r2.negs, disj.addCliquePairs r2.negs)
          else (zwo, disj)
      else (zwo, disj)
    liftLinsSet rest vbool z1 d1

private def liftMboolsCliquesSet (mbools : AffNodeList) (vbool : NatSet)
    (disj : PairSet) : PairSet × Std.HashSet (List Nat) := Id.run do
  let mut dj := disj
  let mut um : Std.HashSet (List Nat) := ∅
  let mut cur := mbools
  while true do
    match cur with
    | .nil => break
    | .cons mb rest =>
      cur := rest
      let u := affUniformVars mb.ts 1
      if u.ok == 1 && vbool.allIn u.cols && fieldLe128 (natListLen u.cols) == 1 then
        dj := dj.addCliquePairs u.cols
        um := um.insert (natListKey u.cols)
  return (dj, um)

private def splitDiffMboolSet (ts : AffTermList) (vbool : NatSet) : SplitDiffMboolOut :=
  match ts with
  | .nil => { ok := 1, pcols := .nil, ncols := .nil }
  | .cons t rest =>
    if !vbool.contains t.col then { ok := 0, pcols := .nil, ncols := .nil }
    else if glEq t.coeff 1 == 1 then
      let r := splitDiffMboolSet rest vbool
      if r.ok == 1 then { ok := 1, pcols := .cons t.col r.pcols, ncols := r.ncols }
      else { ok := 0, pcols := .nil, ncols := .nil }
    else if glIsZero (glAdd t.coeff 1) == 1 then
      let r := splitDiffMboolSet rest vbool
      if r.ok == 1 then { ok := 1, pcols := r.pcols, ncols := .cons t.col r.ncols }
      else { ok := 0, pcols := .nil, ncols := .nil }
    else { ok := 0, pcols := .nil, ncols := .nil }

private def liftDiffMboolsSet (mbools : AffNodeList) (vbool : NatSet)
    (zwo disj : PairSet) (unifMbools : Std.HashSet (List Nat)) (leSums : ExclEdgeList) :
    PairSet × PairSet × Std.HashSet (List Nat) × ExclEdgeList := Id.run do
  let mut zw := zwo
  let mut dj := disj
  let mut um := unifMbools
  let mut ls := leSums
  let mut cur := mbools
  while true do
    match cur with
    | .nil => break
    | .cons mb rest =>
      cur := rest
      let sd := splitDiffMboolSet mb.ts vbool
      if sd.ok == 1 then
        match sd.pcols, sd.ncols with
        | .cons p .nil, .cons _ _ =>
          if fieldLe128 (natListLen sd.ncols) == 1 then
            um := um.insert (natListKey sd.ncols)
            zw := zw.addZwoList p sd.ncols
            dj := dj.addCliquePairs sd.ncols
        | .cons _ (.cons _ _), .cons _ _ =>
          if um.contains (natListKey sd.pcols) && fieldLe128 (natListLen sd.ncols) == 1 then
            um := um.insert (natListKey sd.ncols)
            dj := dj.addCliquePairs sd.ncols
            ls := addLeSumList sd.pcols sd.ncols ls
        | _, _ => pure ()
  return (zw, dj, um, ls)

private def liftExclsSet (excls : ExclEdgeList) (vbool : NatSet) (disj : PairSet) : PairSet :=
  match excls with
  | .nil => disj
  | .cons ex rest =>
    let d1 :=
      if vbool.contains ex.uCol && vbool.allIn ex.cols then
        disj.addPairsWith ex.uCol ex.cols
      else disj
    liftExclsSet rest vbool d1

private def liftMExclsSet (mExcls : ColListPairList) (unifMbools : Std.HashSet (List Nat))
    (vbool : NatSet) (disj : PairSet) : PairSet :=
  match mExcls with
  | .nil => disj
  | .cons me rest =>
    let d1 :=
      if unifMbools.contains (natListKey me.acols) && vbool.allIn me.rcols &&
         fieldLe128 (natListLen me.rcols) == 1 then
        disj.addCrossPairs me.rcols me.acols
      else disj
    liftMExclsSet rest unifMbools vbool d1

private def liftTagsSet (tags : TagEqList) (vbool : NatSet) (disj : PairSet) : PairSet := Id.run do
  let mut byX : Std.HashMap Nat (Array (Nat × Nat)) := ∅
  let mut cur := tags
  while true do
    match cur with
    | .nil => break
    | .cons tg rest =>
      cur := rest
      if vbool.contains tg.uCol then
        let arr := byX.getD tg.xCol #[]
        byX := byX.insert tg.xCol (arr.push (tg.uCol, tg.val))
  let mut dj := disj
  for (_, grp) in byX.toList do
    for i in [:grp.size] do
      let (u1, v1) := grp[i]!
      for j in [i + 1 : grp.size] do
        let (u2, v2) := grp[j]!
        if u1 != u2 && glEq v1 v2 == 0 then
          dj := dj.add u1 u2
  return dj

private def buildAncMap (vbool : NatSet) (zwo : PairSet) : Std.HashMap Nat (Array Nat) := Id.run do
  let mut rev : Std.HashMap Nat (Array Nat) := ∅
  let mut cur := zwo.list
  while true do
    match cur with
    | .nil => break
    | .cons pr rest =>
      cur := rest
      if vbool.contains pr.fst then
        let arr := rev.getD pr.snd #[]
        if !arr.contains pr.fst then
          rev := rev.insert pr.snd (arr.push pr.fst)
  let mut out : Std.HashMap Nat (Array Nat) := ∅
  let mut vc := vbool.list
  while true do
    match vc with
    | .nil => break
    | .cons v rest =>
      vc := rest
      let extra := rev.getD v #[]
      let ancs := if extra.contains v then extra else extra.push v
      out := out.insert v ancs
  return out

private def liftLeSumsSet (leSums : ExclEdgeList) (vbool : NatSet)
    (ancMap : Std.HashMap Nat (Array Nat)) (disj : PairSet) : PairSet := Id.run do
  let mut dj := disj
  let vArr := arrayOfNatList vbool.list
  let mut cur := leSums
  while true do
    match cur with
    | .nil => break
    | .cons ls rest =>
      cur := rest
      if vbool.contains ls.uCol && vbool.allIn ls.cols && fieldLe128 (natListLen ls.cols) == 1 then
        let colArr := arrayOfNatList ls.cols
        let colAncs := colArr.map fun c => ancMap.getD c #[c]
        for v in vArr do
          if ls.uCol != v && !dj.contains ls.uCol v then
            let av := ancMap.getD v #[v]
            let mut allOk := true
            for ci in [:colArr.size] do
              let c := colArr[ci]!
              if v == c then
                allOk := false
                break
              let ac := colAncs[ci]!
              let mut found := false
              for a in av do
                for b in ac do
                  if disj.contains a b || disj.contains b a then
                    found := true
                    break
                if found then break
              if !found then
                allOk := false
                break
            if allOk then
              dj := dj.add ls.uCol v
  return dj

private def buildBoolFactsLiteArr (nodes : Array SysNode) (affs : Array OptAff)
    (zeros : NatList) : BoolFacts :=
  let r := scanVboolLiteArr nodes affs zeros
  { zvars := r.zvars, vbool := r.vbool, zwo := .nil, disj := .nil, zaffs := .nil, mbools := .nil }

private def buildBoolFactsArr (nodes : Array SysNode) (affs : Array OptAff)
    (zeros : NatList) : BoolFacts :=
  let s0 := scanZerosFactsArr nodes affs zeros
  let zw0b := liftZaffsZwoSet s0.zaffs s0.vbool s0.zwo
  let zw1 := zwoCloseSet zw0b 4
  let p2 := liftTriplesSet s0.triples { s0 with zwo := zw1 }
  let zw2b := liftZaffsZwoSet p2.zaffs p2.vbool p2.zwo
  let (zw3, dj3) := liftLinsSet s0.lins p2.vbool zw2b p2.disj
  let (dj3b, um0) := liftMboolsCliquesSet p2.mbools.list p2.vbool dj3
  let (zw3c, dj3c, um1, ls1) := liftDiffMboolsSet p2.mbools.list p2.vbool zw3 dj3b um0 p2.leSums
  let zw4 := zwoCloseSet zw3c 2
  let dj4 := liftExclsSet p2.excls p2.vbool dj3c
  let dj5 := liftMExclsSet p2.mExcls um1 p2.vbool dj4
  let dj6 := liftTagsSet p2.tags p2.vbool dj5
  let ancMap := buildAncMap p2.vbool zw4
  let dj7 := liftLeSumsSet ls1 p2.vbool ancMap dj6
  let dj8 := liftLeSumsSet ls1 p2.vbool ancMap dj7
  { zvars := p2.zvars.list, vbool := p2.vbool.list, zwo := zw4.list, disj := dj8.list
    zaffs := p2.zaffs, mbools := p2.mbools.list }

private def getLiteIdxArr (nodes : Array SysNode) (affs : Array OptAff) (zeros : NatList)
    (fc : FactsIdxCache) : FactsIdxCache :=
  if fc.hasLite == 1 then fc
  else { fc with hasLite := 1, lite := FactsIdx.ofLite (buildBoolFactsLiteArr nodes affs zeros) }

private def getFullIdxArr (nodes : Array SysNode) (affs : Array OptAff) (zeros : NatList)
    (fc : FactsIdxCache) : FactsIdxCache :=
  if fc.hasFull == 1 then fc
  else { fc with hasFull := 1, full := FactsIdx.ofFull (buildBoolFactsArr nodes affs zeros) }

private def nodeNonnegUbMemoGo (nodes : Array SysNode) (affs : Array OptAff)
    (idx : FactsIdx) (id : Nat) : Nat → StateM (Std.HashMap (Nat × Nat) NatPair) NatPair
  | 0 => do
    let key := (id, 0)
    if let some cached := (← get)[key]? then return cached
    let affRes := match getAff affs id with
      | .some c ts => affNonnegUbIdx idx c ts
      | .none => { fst := 0, snd := 0 }
    let res : NatPair := if affRes.fst == 1 then { fst := 1, snd := affRes.snd } else { fst := 0, snd := 0 }
    modify (·.insert key res)
    return res
  | fuel' + 1 => do
    let key := (id, fuel' + 1)
    if let some cached := (← get)[key]? then return cached
    let affRes := match getAff affs id with
      | .some c ts => affNonnegUbIdx idx c ts
      | .none => { fst := 0, snd := 0 }
    let res : NatPair ←
      if affRes.fst == 1 then pure { fst := 1, snd := affRes.snd }
      else
        match getNode nodes id with
        | .add x y => do
          let r1 ← nodeNonnegUbMemoGo nodes affs idx x fuel'
          if r1.fst == 1 then
            let r2 ← nodeNonnegUbMemoGo nodes affs idx y fuel'
            let s := r1.snd + r2.snd
            if r2.fst == 1 && fieldLeU24 s == 1 then pure { fst := 1, snd := s }
            else pure { fst := 0, snd := 0 }
          else pure { fst := 0, snd := 0 }
        | .mul x y => do
          let r1 ← nodeNonnegUbMemoGo nodes affs idx x fuel'
          if r1.fst == 1 then
            let r2 ← nodeNonnegUbMemoGo nodes affs idx y fuel'
            let pr := r1.snd * r2.snd
            if r2.fst == 1 && fieldLeU24 pr == 1 then pure { fst := 1, snd := pr }
            else pure { fst := 0, snd := 0 }
          else pure { fst := 0, snd := 0 }
        | _ => pure { fst := 0, snd := 0 }
    modify (·.insert key res)
    return res

private def nodeNonnegUbArr (nodes : Array SysNode) (affs : Array OptAff)
    (idx : FactsIdx) (id fuel : Nat) : NatPair :=
  (nodeNonnegUbMemoGo nodes affs idx id fuel).run' ∅

private def circuitLanePullsLoopArr (nodes : Array SysNode) (affs : Array OptAff)
    (zeros : NatList) (lks : SysLookupList)
    (hasF : Nat) (idx : FactsIdx) (fc : FactsIdxCache) (pulls sendSum : Nat) :
    NatPairIdxCacheOut :=
  match lks with
  | .nil => { res := { fst := pulls, snd := sendSum }, fc := fc }
  | .cons lk rest =>
    let mc := affAsConst (getAff affs lk.multNode)
    if mc.fst == 1 && glIsZero mc.snd == 1 then
      circuitLanePullsLoopArr nodes affs zeros rest hasF idx fc pulls sendSum
    else
      let skipCh := match lk.args with
        | .cons a0 _ =>
          let c0 := affAsConst (getAff affs a0)
          c0.fst == 1 && glEq c0.snd 1 == 0 && glEq c0.snd 2 == 0
        | .nil => false
      if skipCh then
        circuitLanePullsLoopArr nodes affs zeros rest hasF idx fc pulls sendSum
      else if mc.fst == 1 && glEq mc.snd 1 == 1 then
        circuitLanePullsLoopArr nodes affs zeros rest hasF idx fc pulls (sendSum + 1)
      else if nodeIsNegMainCurArr nodes lk.multNode == 1 then
        circuitLanePullsLoopArr nodes affs zeros rest hasF idx fc (pulls + 1) sendSum
      else
        let fc1 := if hasF == 1 then fc else getLiteIdxArr nodes affs zeros fc
        let lite : NatPair :=
          if hasF == 1 then { fst := 0, snd := 0 }
          else
            let nnL := nodeNonnegUbArr nodes affs fc1.lite lk.multNode 32
            { fst := nnL.fst * fieldLeU24 (sendSum + nnL.snd), snd := nnL.snd }
        if lite.fst == 1 then
          circuitLanePullsLoopArr nodes affs zeros rest 0 idx fc1 pulls (sendSum + lite.snd)
        else
          let fc2 := if hasF == 1 then fc1 else getFullIdxArr nodes affs zeros fc1
          let f2 := if hasF == 1 then idx else fc2.full
          let nn := nodeNonnegUbArr nodes affs f2 lk.multNode 32
          if nn.fst == 1 then
            circuitLanePullsLoopArr nodes affs zeros rest 1 f2 fc2 pulls (sendSum + nn.snd)
          else
            circuitLanePullsLoopArr nodes affs zeros rest 1 f2 fc2 (pulls + 1) sendSum

private def circuitUnsegRomLoopArr (nodes : Array SysNode) (affs : Array OptAff)
    (zeros : NatList) (lks : SysLookupList)
    (hasW curW hasF : Nat) (idx : FactsIdx) (fc : FactsIdxCache) : NatPairIdxCacheOut :=
  match lks with
  | .nil => { res := { fst := hasW, snd := if hasW == 1 then curW else 0 }, fc := fc }
  | .cons lk rest =>
    let hdr : NatPair := match lk.args with
      | .cons a0 (.cons a1 (.cons _ r3)) =>
        let r0 := affAsConst (getAff affs a0)
        let r1 := affAsConst (getAff affs a1)
        let len := 3 + natListLen r3
        if r0.fst == 1 && r1.fst == 1 && glEq r0.snd 2 == 1 &&
           glEq (glAdd r1.snd 3) len == 1 then { fst := 1, snd := r1.snd }
        else { fst := 0, snd := 0 }
      | _ => { fst := 0, snd := 0 }
    if hdr.fst == 0 || (hasW == 1 && hdr.snd != curW) then
      { res := { fst := 0, snd := 0 }, fc := fc }
    else
      let mc := affAsConst (getAff affs lk.multNode)
      if mc.fst == 1 && (glIsZero mc.snd == 1 || glEq mc.snd 1 == 1) then
        { res := { fst := 0, snd := 0 }, fc := fc }
      else if nodeIsNegMainCurArr nodes lk.multNode == 1 then
        circuitUnsegRomLoopArr nodes affs zeros rest 1 hdr.snd hasF idx fc
      else
        let fc1 := if hasF == 1 then fc else getLiteIdxArr nodes affs zeros fc
        let liteOk : Nat :=
          if hasF == 1 then 0
          else (nodeNonnegUbArr nodes affs fc1.lite lk.multNode 32).fst
        if liteOk == 1 then { res := { fst := 0, snd := 0 }, fc := fc1 }
        else
          let fc2 := if hasF == 1 then fc1 else getFullIdxArr nodes affs zeros fc1
          let f2 := if hasF == 1 then idx else fc2.full
          let nn := nodeNonnegUbArr nodes affs f2 lk.multNode 32
          if nn.fst == 1 then { res := { fst := 0, snd := 0 }, fc := fc2 }
          else circuitUnsegRomLoopArr nodes affs zeros rest 1 hdr.snd 1 f2 fc2

private def circuitForbiddenMemsegLoopArr (nodes : Array SysNode) (affs : Array OptAff)
    (zeros : NatList) (lks : SysLookupList)
    (checkDyn hasF : Nat) (idx : FactsIdx) (fc : FactsIdxCache) : NatIdxCacheOut :=
  match lks with
  | .nil => { res := 0, fc := fc }
  | .cons lk rest =>
    let mc := affAsConst (getAff affs lk.multNode)
    if mc.fst == 1 && glIsZero mc.snd == 1 then
      circuitForbiddenMemsegLoopArr nodes affs zeros rest checkDyn hasF idx fc
    else
      match lk.args with
      | .nil => { res := 1, fc := fc }
      | .cons a0 _ =>
        let c0 := affAsConst (getAff affs a0)
        if c0.fst == 1 then
          if glEq c0.snd 16 == 1 then { res := 1, fc := fc }
          else circuitForbiddenMemsegLoopArr nodes affs zeros rest checkDyn hasF idx fc
        else if checkDyn == 0 then
          circuitForbiddenMemsegLoopArr nodes affs zeros rest checkDyn hasF idx fc
        else
          let fc1 := if hasF == 1 then fc else getFullIdxArr nodes affs zeros fc
          let f2 := if hasF == 1 then idx else fc1.full
          let ch := nodeNonnegUbArr nodes affs f2 a0 32
          if ch.fst == 1 && fieldLt16 ch.snd == 1 then
            circuitForbiddenMemsegLoopArr nodes affs zeros rest checkDyn 1 f2 fc1
          else { res := 1, fc := fc1 }

private def circuitUnsegRomLksLoopArr (nodes : Array SysNode) (affs : Array OptAff)
    (zeros : NatList) (lks : SysLookupList)
    (hasF : Nat) (idx : FactsIdx) (fc : FactsIdxCache) (romSendSum : Nat) : Nat :=
  match lks with
  | .nil => 0
  | .cons lk rest =>
    match lk.args with
    | .nil => 1
    | .cons a0 _ =>
      let mc := affAsConst (getAff affs lk.multNode)
      if mc.fst == 1 && glIsZero mc.snd == 1 then
        circuitUnsegRomLksLoopArr nodes affs zeros rest hasF idx fc romSendSum
      else
        let chAff := getAff affs a0
        let c0 := affAsConst chAff
        if c0.fst == 1 && glEq c0.snd 2 == 0 then
          circuitUnsegRomLksLoopArr nodes affs zeros rest hasF idx fc romSendSum
        else if mc.fst == 1 && glEq mc.snd 1 == 1 then
          let s1 := romSendSum + 1
          if fieldLeU24 s1 == 1 then
            circuitUnsegRomLksLoopArr nodes affs zeros rest hasF idx fc s1
          else 1
        else
          let fc1 :=
            if hasF == 0 && c0.fst == 1 then getLiteIdxArr nodes affs zeros fc else fc
          let lite : NatPair :=
            if hasF == 0 && c0.fst == 1 then
              let nnL := nodeNonnegUbArr nodes affs fc1.lite lk.multNode 32
              let s1L := romSendSum + nnL.snd
              { fst := nnL.fst * fieldLeU24 s1L, snd := s1L }
            else { fst := 0, snd := 0 }
          if lite.fst == 1 then
            circuitUnsegRomLksLoopArr nodes affs zeros rest 0 idx fc1 lite.snd
          else
            let fc2 := if hasF == 1 then fc1 else getFullIdxArr nodes affs zeros fc1
            let f2 := if hasF == 1 then idx else fc2.full
            let chIsBool :=
              if c0.fst == 1 then false
              else match chAff with
                | .some cc ct =>
                  let b := affNonnegUbIdx f2 cc ct
                  b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1)
                | .none => false
            if chIsBool then
              circuitUnsegRomLksLoopArr nodes affs zeros rest 1 f2 fc2 romSendSum
            else
              let nn := nodeNonnegUbArr nodes affs f2 lk.multNode 32
              let s1 := romSendSum + nn.snd
              if nn.fst == 1 && fieldLeU24 s1 == 1 then
                circuitUnsegRomLksLoopArr nodes affs zeros rest 1 f2 fc2 s1
              else 1

private def analyzeOneVkCircuitArr (c : SysCircuit) (checkUnseg : Bool) : OneCircuitRes :=
  let lOk : Bool := sysLookupListLen c.lookups < 16777216
  match c.lookups with
  | .nil =>
    { lookupsOk := lOk, callPullOk := true, weight := 1,
      hasCanon := false, romWidth := 0,
      forbidStatic := false, forbidDyn := false, hasUnseg := false }
  | .cons _ _ =>
    let nodesArr := arrayOfSysNodeList c.nodes
    let affsArr := buildAffsArr nodesArr
    let mw := circuitMemsegWidthArr c nodesArr affsArr
    if mw.fst == 1 then
      let k := romLanesOf mw.snd
      let wt :=
        if sysLookupListLen c.lookups == k + 2 && c.mainWidth == 1 + k * (mw.snd + 2) then k else 1
      { lookupsOk := lOk, callPullOk := true, weight := wt,
        hasCanon := true, romWidth := mw.snd,
        forbidStatic := false, forbidDyn := false, hasUnseg := false }
    else
      let fc0 : FactsIdxCache :=
        { hasLite := 0, lite := FactsIdx.empty, hasFull := 0, full := FactsIdx.empty }
      let lpOut := circuitLanePullsLoopArr nodesArr affsArr c.zeros c.lookups
        0 FactsIdx.empty fc0 0 0
      let raw := lpOut.res.fst + overflowWeightOf lpOut.res.snd
      let wFn := callPullWeight raw
      let cpOk := wFn != 0
      let urOut : NatPairIdxCacheOut :=
        if c.prepHeight == 0 then
          circuitUnsegRomLoopArr nodesArr affsArr c.zeros c.lookups
            0 0 0 FactsIdx.empty lpOut.fc
        else { res := { fst := 0, snd := 0 }, fc := lpOut.fc }
      let wt :=
        if c.prepHeight == 0 && urOut.res.fst == 1 then
          let k := romLanesOf urOut.res.snd
          if sysLookupListLen c.lookups == k && c.mainWidth == 1 + k * (urOut.res.snd + 2) then
            if k < wFn then wFn else k
          else wFn
        else wFn
      let fms0 :=
        (circuitForbiddenMemsegLoopArr nodesArr affsArr c.zeros c.lookups 0 0 FactsIdx.empty urOut.fc).res
      let fms1 :=
        circuitForbiddenMemsegLoopArr nodesArr affsArr c.zeros c.lookups
          1 0 FactsIdx.empty urOut.fc
      let unseg :=
        if checkUnseg then
          let prepMain :=
            if c.prepHeight == 0 then false
            else lookupsRefMainArgArr (buildRefsMainArr nodesArr) c.lookups
          if prepMain then true
          else if fms1.res == 1 then true
          else circuitUnsegRomLksLoopArr nodesArr affsArr c.zeros c.lookups
            0 FactsIdx.empty fms1.fc 0 == 1
        else false
      { lookupsOk := lOk, callPullOk := cpOk, weight := wt,
        hasCanon := false, romWidth := 0,
        forbidStatic := fms0 == 1, forbidDyn := fms1.res == 1, hasUnseg := unseg }

private def arrayOfSysCircuitList (xs : SysCircuitList) : Array SysCircuit := Id.run do
  let mut out : Array SysCircuit := #[]
  let mut cur := xs
  while true do
    match cur with
    | .nil => break
    | .cons x rest =>
      out := out.push x
      cur := rest
  return out

private def analyzeVkCircuitsArr (circuits : SysCircuitList) (checkUnseg : Bool) : VkAdmissionRes :=
  let circArr := arrayOfSysCircuitList circuits
  let tasks := circArr.map fun c => Task.spawn fun () => analyzeOneVkCircuitArr c checkUnseg
  let results := tasks.map Task.get
  results.foldr (init :=
    { lookupsOk := true, callPullsOk := true, weights := .nil,
      hasCanon := false, forbidStatic := false, forbidDyn := false,
      romWidths := .nil, hasUnseg := false }) fun one tail =>
    let rw :=
      if one.hasCanon then
        if natInList tail.romWidths one.romWidth == 1 then tail.romWidths
        else .cons one.romWidth tail.romWidths
      else tail.romWidths
    { lookupsOk := one.lookupsOk && tail.lookupsOk
      callPullsOk := one.callPullOk && tail.callPullsOk
      weights := .cons one.weight tail.weights
      hasCanon := one.hasCanon || tail.hasCanon
      forbidStatic := one.forbidStatic || tail.forbidStatic
      forbidDyn := one.forbidDyn || tail.forbidDyn
      romWidths := rw
      hasUnseg := one.hasUnseg || tail.hasUnseg }

/-! ## Linear-Time Flattening & Streaming JSON Serialization -/

structure FlatExportData where
  metaVals : Array Nat
  nodes : Array SysNode
  ids : Array Nat
  lookups : Array FixedLookupRow
  circuits : Array FixedCircuitRow
  tlimbs : Array U64Bytes
  prepCap : Array U64Bytes
  weights : Array Nat
  romWidths : Array Nat

private def flattenCircuitsArr (circuits : SysCircuitList) (prepIndices : OptIdxList) :
    Array SysNode × Array Nat × Array FixedLookupRow × Array FixedCircuitRow := Id.run do
  let mut nodesOut : Array SysNode := #[]
  let mut idsOut : Array Nat := #[]
  let mut lksOut : Array FixedLookupRow := #[]
  let mut circsOut : Array FixedCircuitRow := #[]
  let mut curC := circuits
  let mut curP := prepIndices
  while true do
    match curC with
    | .nil => break
    | .cons c crest =>
      curC := crest
      let (pi, prest) : OptIdx × OptIdxList := match curP with
        | .nil => (.noIdx, .nil)
        | .cons p pr => (p, pr)
      curP := prest
      let nodeBase := nodesOut.size
      let mut nc := c.nodes
      while true do
        match nc with
        | .nil => break
        | .cons nd nr =>
          nodesOut := nodesOut.push nd
          nc := nr
      let zeroBase := idsOut.size
      let mut zc := c.zeros
      let mut zeroCount := 0
      while true do
        match zc with
        | .nil => break
        | .cons z zr =>
          idsOut := idsOut.push z
          zeroCount := zeroCount + 1
          zc := zr
      let lkBase := lksOut.size
      let mut lc := c.lookups
      let mut lkCount := 0
      while true do
        match lc with
        | .nil => break
        | .cons lk lr =>
          let argBase := idsOut.size
          let mut ac := lk.args
          let mut argCount := 0
          while true do
            match ac with
            | .nil => break
            | .cons a ar =>
              idsOut := idsOut.push a
              argCount := argCount + 1
              ac := ar
          lksOut := lksOut.push { multNode := lk.multNode, argBase := argBase, argCount := argCount }
          lkCount := lkCount + 1
          lc := lr
      let prepIdxPlus1 := match pi with | .noIdx => 0 | .someIdx v => v + 1
      circsOut := circsOut.push
        { nodeBase := nodeBase
          nodeCount := c.nodeCount
          zeroBase := zeroBase
          zeroCount := zeroCount
          maxDegree := c.maxDegree
          lkBase := lkBase
          lkCount := lkCount
          lookupGroupSize := c.lookupGroupSize
          mainWidth := c.mainWidth
          prepWidth := c.prepWidth
          prepHeight := c.prepHeight
          stage2Width := c.stage2Width
          prepIdxPlus1 := prepIdxPlus1 }
  return (nodesOut, idsOut, lksOut, circsOut)

private structure CV8 where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32

private def blake3IV : CV8 :=
  { w0 := 0x6A09E667, w1 := 0xBB67AE85, w2 := 0x3C6EF372, w3 := 0xA54FF53A
    w4 := 0x510E527F, w5 := 0x9B05688C, w6 := 0x1F83D9AB, w7 := 0x5BE0CD19 }

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def loadWordLE (bytes : ByteArray) (base off endOff : Nat) : UInt32 :=
  let p := base + off
  let b0 : UInt32 := if p < endOff then (byteGetD bytes p).toUInt32 else 0
  let b1 : UInt32 := if p + 1 < endOff then (byteGetD bytes (p + 1)).toUInt32 else 0
  let b2 : UInt32 := if p + 2 < endOff then (byteGetD bytes (p + 2)).toUInt32 else 0
  let b3 : UInt32 := if p + 3 < endOff then (byteGetD bytes (p + 3)).toUInt32 else 0
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

private def blake3Compress8 (cv : CV8)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : UInt32)
    (counter : UInt64) (blockLen flags : UInt32) : CV8 := Id.run do
  let mut v0 := cv.w0; let mut v1 := cv.w1; let mut v2 := cv.w2; let mut v3 := cv.w3
  let mut v4 := cv.w4; let mut v5 := cv.w5; let mut v6 := cv.w6; let mut v7 := cv.w7
  let mut v8 : UInt32 := 0x6A09E667; let mut v9 : UInt32 := 0xBB67AE85
  let mut v10 : UInt32 := 0x3C6EF372; let mut v11 : UInt32 := 0xA54FF53A
  let mut v12 : UInt32 := counter.toUInt32
  let mut v13 : UInt32 := (counter >>> 32).toUInt32
  let mut v14 : UInt32 := blockLen
  let mut v15 : UInt32 := flags
  let mut x0 := m0; let mut x1 := m1; let mut x2 := m2; let mut x3 := m3
  let mut x4 := m4; let mut x5 := m5; let mut x6 := m6; let mut x7 := m7
  let mut x8 := m8; let mut x9 := m9; let mut x10 := m10; let mut x11 := m11
  let mut x12 := m12; let mut x13 := m13; let mut x14 := m14; let mut x15 := m15
  for r in [:7] do
    -- Column step
    v0 := v0 + v4 + x0; v12 := rotr32 (v12 ^^^ v0) 16; v8 := v8 + v12; v4 := rotr32 (v4 ^^^ v8) 12
    v0 := v0 + v4 + x1; v12 := rotr32 (v12 ^^^ v0) 8;  v8 := v8 + v12; v4 := rotr32 (v4 ^^^ v8) 7
    v1 := v1 + v5 + x2; v13 := rotr32 (v13 ^^^ v1) 16; v9 := v9 + v13; v5 := rotr32 (v5 ^^^ v9) 12
    v1 := v1 + v5 + x3; v13 := rotr32 (v13 ^^^ v1) 8;  v9 := v9 + v13; v5 := rotr32 (v5 ^^^ v9) 7
    v2 := v2 + v6 + x4; v14 := rotr32 (v14 ^^^ v2) 16; v10 := v10 + v14; v6 := rotr32 (v6 ^^^ v10) 12
    v2 := v2 + v6 + x5; v14 := rotr32 (v14 ^^^ v2) 8;  v10 := v10 + v14; v6 := rotr32 (v6 ^^^ v10) 7
    v3 := v3 + v7 + x6; v15 := rotr32 (v15 ^^^ v3) 16; v11 := v11 + v15; v7 := rotr32 (v7 ^^^ v11) 12
    v3 := v3 + v7 + x7; v15 := rotr32 (v15 ^^^ v3) 8;  v11 := v11 + v15; v7 := rotr32 (v7 ^^^ v11) 7
    -- Diagonal step
    v0 := v0 + v5 + x8;  v15 := rotr32 (v15 ^^^ v0) 16; v10 := v10 + v15; v5 := rotr32 (v5 ^^^ v10) 12
    v0 := v0 + v5 + x9;  v15 := rotr32 (v15 ^^^ v0) 8;  v10 := v10 + v15; v5 := rotr32 (v5 ^^^ v10) 7
    v1 := v1 + v6 + x10; v12 := rotr32 (v12 ^^^ v1) 16; v11 := v11 + v12; v6 := rotr32 (v6 ^^^ v11) 12
    v1 := v1 + v6 + x11; v12 := rotr32 (v12 ^^^ v1) 8;  v11 := v11 + v12; v6 := rotr32 (v6 ^^^ v11) 7
    v2 := v2 + v7 + x12; v13 := rotr32 (v13 ^^^ v2) 16; v8 := v8 + v13;   v7 := rotr32 (v7 ^^^ v8) 12
    v2 := v2 + v7 + x13; v13 := rotr32 (v13 ^^^ v2) 8;  v8 := v8 + v13;   v7 := rotr32 (v7 ^^^ v8) 7
    v3 := v3 + v4 + x14; v14 := rotr32 (v14 ^^^ v3) 16; v9 := v9 + v14;   v4 := rotr32 (v4 ^^^ v9) 12
    v3 := v3 + v4 + x15; v14 := rotr32 (v14 ^^^ v3) 8;  v9 := v9 + v14;   v4 := rotr32 (v4 ^^^ v9) 7
    if r < 6 then
      let n0 := x2;  let n1 := x6;  let n2 := x3;  let n3 := x10
      let n4 := x7;  let n5 := x0;  let n6 := x4;  let n7 := x13
      let n8 := x1;  let n9 := x11; let n10 := x12; let n11 := x5
      let n12 := x9; let n13 := x14; let n14 := x15; let n15 := x8
      x0 := n0; x1 := n1; x2 := n2; x3 := n3
      x4 := n4; x5 := n5; x6 := n6; x7 := n7
      x8 := n8; x9 := n9; x10 := n10; x11 := n11
      x12 := n12; x13 := n13; x14 := n14; x15 := n15
  pure
    { w0 := v0 ^^^ v8,  w1 := v1 ^^^ v9,  w2 := v2 ^^^ v10, w3 := v3 ^^^ v11
      w4 := v4 ^^^ v12, w5 := v5 ^^^ v13, w6 := v6 ^^^ v14, w7 := v7 ^^^ v15 }

private def blake3ChunkCV (bytes : ByteArray) (off len : Nat) (counter : UInt64)
    (isRoot : Bool) : CV8 := Id.run do
  let endOff := off + len
  let numBlocks := if len == 0 then 1 else (len + 63) / 64
  let mut cv := blake3IV
  for b in [:numBlocks] do
    let base := off + 64 * b
    let blen : UInt32 := (min 64 (endOff - base)).toUInt32
    let mut flags : UInt32 := 0
    if b == 0 then flags := flags ||| 1
    if b + 1 == numBlocks then
      flags := flags ||| 2
      if isRoot then flags := flags ||| 8
    cv := blake3Compress8 cv
      (loadWordLE bytes base 0 endOff)  (loadWordLE bytes base 4 endOff)
      (loadWordLE bytes base 8 endOff)  (loadWordLE bytes base 12 endOff)
      (loadWordLE bytes base 16 endOff) (loadWordLE bytes base 20 endOff)
      (loadWordLE bytes base 24 endOff) (loadWordLE bytes base 28 endOff)
      (loadWordLE bytes base 32 endOff) (loadWordLE bytes base 36 endOff)
      (loadWordLE bytes base 40 endOff) (loadWordLE bytes base 44 endOff)
      (loadWordLE bytes base 48 endOff) (loadWordLE bytes base 52 endOff)
      (loadWordLE bytes base 56 endOff) (loadWordLE bytes base 60 endOff)
      counter blen flags
  pure cv

private def blake3SubtreeFast (bytes : ByteArray) (off len : Nat) (counter : UInt64)
    (isRoot : Bool) : CV8 :=
  if len ≤ 1024 then
    blake3ChunkCV bytes off len counter isRoot
  else
    let split := Blake3.Pure.leftLen len
    let left := blake3SubtreeFast bytes off split counter false
    let right := blake3SubtreeFast bytes (off + split) (len - split) (counter + (split / 1024).toUInt64) false
    let flags : UInt32 := if isRoot then 12 else 4
    blake3Compress8 blake3IV
      left.w0 left.w1 left.w2 left.w3 left.w4 left.w5 left.w6 left.w7
      right.w0 right.w1 right.w2 right.w3 right.w4 right.w5 right.w6 right.w7
      0 64 flags
termination_by len
decreasing_by
  · exact Blake3.Pure.leftLen_lt (by omega)
  · have := Blake3.Pure.leftLen_positive len; omega

private def blake3DigestWordsFast (bytes : ByteArray) : Digest32Words :=
  let cv := blake3SubtreeFast bytes 0 bytes.size 0 true
  { w0 := cv.w0.toNat, w1 := cv.w1.toNat, w2 := cv.w2.toNat, w3 := cv.w3.toNat
    w4 := cv.w4.toNat, w5 := cv.w5.toNat, w6 := cv.w6.toNat, w7 := cv.w7.toNat }

/-- Parse, validate, and flatten a Protocol `v6` layout-7 verifying key in O(N) time. -/
def buildFlatExportData (vkBytes : ByteArray) : Except String FlatExportData := do
  let sys ← parseVkFast vkBytes
  unless prepCommitShapeOk sys.prepCommit do
    .error "fixed-ixvm-export: preprocessed commit must be empty or single-root"
  unless optIdxListLen sys.prepIndices == sysCircuitListLen sys.circuits do
    .error "fixed-ixvm-export: prepIndices length mismatch"
  unless circuitsShapeOk sys.circuits do
    .error "fixed-ixvm-export: circuit DAG shape/bounds check failed"
  let adm := analyzeVkCircuitsArr sys.circuits true
  unless adm.lookupsOk && adm.callPullsOk do
    .error "fixed-ixvm-export: verifying key rejected by lookup/call-pull admission"
  unless !(if adm.hasCanon then adm.forbidDyn else adm.forbidStatic) do
    .error "fixed-ixvm-export: verifying key rejected by forbidden-memseg admission"
  let dig := blake3DigestWordsFast vkBytes
  let (hasCommit, prepCapList) := prepCapLimbsOf sys.prepCommit
  let hasUnseg := if adm.hasUnseg then 1 else 0
  let numRw := natListLen adm.romWidths
  let (nodes, ids, lookups, circuits) := flattenCircuitsArr sys.circuits sys.prepIndices
  let metaVals := arrayOfNatList (buildMetaList dig sys hasCommit hasUnseg numRw)
  pure
    { metaVals := metaVals
      nodes := nodes
      ids := ids
      lookups := lookups
      circuits := circuits
      tlimbs := arrayOfU64List sys.transcriptLimbs
      prepCap := arrayOfU64List prepCapList
      weights := arrayOfNatList adm.weights
      romWidths := arrayOfNatList adm.romWidths }

private def natRowJson (xs : Array Nat) : Lean.Json :=
  Lean.Json.arr (xs.map fun (n : Nat) => Lean.Json.num n)

private def sysNodeRowJson : SysNode → Lean.Json
  | .const v => natRowJson #[0, v, 0, 0]
  | .var s o c => natRowJson #[1, s, o, c]
  | .pub i => natRowJson #[2, i, 0, 0]
  | .isFirstRow => natRowJson #[3, 0, 0, 0]
  | .isLastRow => natRowJson #[4, 0, 0, 0]
  | .isTransition => natRowJson #[5, 0, 0, 0]
  | .add a b => natRowJson #[6, a, b, 0]
  | .sub a b => natRowJson #[7, a, b, 0]
  | .mul a b => natRowJson #[8, a, b, 0]
  | .neg a => natRowJson #[9, a, 0, 0]

/-- Build the `ixcc-aiur/fixed-ixvm-tables/1` JSON object from raw Protocol `v6` VK bytes. -/
def buildFlatFixedJson (vkBytes : ByteArray) : Except String Lean.Json := do
  let d ← buildFlatExportData vkBytes
  pure <| Lean.Json.mkObj [
    ("format", Lean.Json.str "ixcc-aiur/fixed-ixvm-tables/1"),
    ("meta", natRowJson d.metaVals),
    ("nodes", Lean.Json.arr (d.nodes.map sysNodeRowJson)),
    ("ids", natRowJson d.ids),
    ("lookups", Lean.Json.arr (d.lookups.map fun r => natRowJson #[r.multNode, r.argBase, r.argCount])),
    ("circuits", Lean.Json.arr (d.circuits.map fun r => natRowJson
      #[ r.nodeBase, r.nodeCount, r.zeroBase, r.zeroCount, r.maxDegree
       , r.lkBase, r.lkCount, r.lookupGroupSize, r.mainWidth, r.prepWidth
       , r.prepHeight, r.stage2Width, r.prepIdxPlus1 ])),
    ("tlimbs", Lean.Json.arr (d.tlimbs.map fun u => natRowJson
      #[u.b0, u.b1, u.b2, u.b3, u.b4, u.b5, u.b6, u.b7])),
    ("prep_cap", Lean.Json.arr (d.prepCap.map fun u => natRowJson
      #[u.b0, u.b1, u.b2, u.b3, u.b4, u.b5, u.b6, u.b7])),
    ("weights", natRowJson d.weights),
    ("rom_widths", natRowJson d.romWidths)
  ]

private def writeArrayChunks {α : Type} (h : IO.FS.Handle) (xs : Array α)
    (fmt : α → String) : IO Unit := do
  h.putStr "["
  let mut buf := ""
  let mut first := true
  for x in xs do
    if first then first := false else buf := buf.push ','
    buf := buf ++ fmt x
    if buf.utf8ByteSize ≥ 65536 then
      h.putStr buf
      buf := ""
  if !buf.isEmpty then h.putStr buf
  h.putStr "]"

private def fmtSysNode : SysNode → String
  | .const v => s!"[0,{v},0,0]"
  | .var s o c => s!"[1,{s},{o},{c}]"
  | .pub i => s!"[2,{i},0,0]"
  | .isFirstRow => "[3,0,0,0]"
  | .isLastRow => "[4,0,0,0]"
  | .isTransition => "[5,0,0,0]"
  | .add a b => s!"[6,{a},{b},0]"
  | .sub a b => s!"[7,{a},{b},0]"
  | .mul a b => s!"[8,{a},{b},0]"
  | .neg a => s!"[9,{a},0,0]"

private def fmtLookup (r : FixedLookupRow) : String :=
  s!"[{r.multNode},{r.argBase},{r.argCount}]"

private def fmtCircuit (r : FixedCircuitRow) : String :=
  s!"[{r.nodeBase},{r.nodeCount},{r.zeroBase},{r.zeroCount},{r.maxDegree},{r.lkBase},{r.lkCount},{r.lookupGroupSize},{r.mainWidth},{r.prepWidth},{r.prepHeight},{r.stage2Width},{r.prepIdxPlus1}]"

private def fmtU64 (u : U64Bytes) : String :=
  s!"[{u.b0},{u.b1},{u.b2},{u.b3},{u.b4},{u.b5},{u.b6},{u.b7}]"

/-- Stream the `ixcc-aiur/fixed-ixvm-tables/1` JSON directly to `outPath` without materializing a
multi-million-node `Lean.Json` AST. -/
def writeFlatFixedJson (outPath : System.FilePath) (d : FlatExportData) : IO Unit := do
  IO.FS.withFile outPath .write fun h => do
    h.putStr "{\"format\":\"ixcc-aiur/fixed-ixvm-tables/1\",\"meta\":"
    writeArrayChunks h d.metaVals toString
    h.putStr ",\"nodes\":"
    writeArrayChunks h d.nodes fmtSysNode
    h.putStr ",\"ids\":"
    writeArrayChunks h d.ids toString
    h.putStr ",\"lookups\":"
    writeArrayChunks h d.lookups fmtLookup
    h.putStr ",\"circuits\":"
    writeArrayChunks h d.circuits fmtCircuit
    h.putStr ",\"tlimbs\":"
    writeArrayChunks h d.tlimbs fmtU64
    h.putStr ",\"prep_cap\":"
    writeArrayChunks h d.prepCap fmtU64
    h.putStr ",\"weights\":"
    writeArrayChunks h d.weights toString
    h.putStr ",\"rom_widths\":"
    writeArrayChunks h d.romWidths toString
    h.putStr "}"

private def pushU16LE (buf : ByteArray) (v : Nat) : ByteArray :=
  (buf.push (v % 256).toUInt8).push ((v / 256) % 256).toUInt8

/-- Serialize a multi-shard `VkAdmissionRes` into the `5 + 2*N + 2*M` binary trailer format:
`flags (u8) ‖ N (u16 LE) ‖ M (u16 LE) ‖ weights[N] (u16 LE) ‖ romWidths[M] (u16 LE)`. -/
def encodeSelfVkAdm (adm : VkAdmissionRes) : Except String ByteArray := do
  let weights := arrayOfNatList adm.weights
  let romWidths := arrayOfNatList adm.romWidths
  unless weights.size > 0 do
    .error "fixed-ixvm-export: self_vk_adm requires N > 0 circuits"
  unless weights.size < 65536 do
    .error s!"fixed-ixvm-export: self_vk_adm circuit count {weights.size} exceeds u16"
  unless romWidths.size ≤ weights.size do
    .error s!"fixed-ixvm-export: self_vk_adm romWidths count {romWidths.size} exceeds N={weights.size}"
  for i in [:weights.size] do
    unless weights[i]! < 65536 do
      .error s!"fixed-ixvm-export: self_vk_adm weight[{i}]={weights[i]!} exceeds u16"
  for i in [:romWidths.size] do
    unless romWidths[i]! < 65536 do
      .error s!"fixed-ixvm-export: self_vk_adm romWidth[{i}]={romWidths[i]!} exceeds u16"
  let flags : UInt8 :=
    (if adm.lookupsOk then 1 else 0) |||
    (if adm.callPullsOk then 2 else 0) |||
    (if adm.hasCanon then 4 else 0) |||
    (if adm.forbidStatic then 8 else 0) |||
    (if adm.forbidDyn then 16 else 0) |||
    (if adm.hasUnseg then 32 else 0)
  let mut buf := ByteArray.empty.push flags
  buf := pushU16LE buf weights.size
  buf := pushU16LE buf romWidths.size
  for w in weights do
    buf := pushU16LE buf w
  for rw in romWidths do
    buf := pushU16LE buf rw
  pure buf

private def formatUnsegCircuits (circuits : SysCircuitList) : String := Id.run do
  let mut parts : Array String := #[]
  let mut cur := circuits
  let mut idx := 0
  while true do
    match cur with
    | .nil => break
    | .cons c rest =>
      cur := rest
      let r := analyzeOneVkCircuitArr c true
      if r.hasUnseg then
        let nodesArr := arrayOfSysNodeList c.nodes
        let prepMain :=
          if c.prepHeight == 0 then false
          else lookupsRefMainArgArr (buildRefsMainArr nodesArr) c.lookups
        let reason :=
          if prepMain then "prepMain"
          else if r.forbidDyn then "forbidDyn"
          else "unsegRomLks"
        parts := parts.push s!"#{idx}({reason},mainW={c.mainWidth},prepW={c.prepWidth},prepH={c.prepHeight},nodes={c.nodeCount},lks={sysLookupListLen c.lookups},wt={r.weight})"
      idx := idx + 1
  return ", ".intercalate parts.toList

/-- Compute, cross-check, and encode the `5 + 2*N + 2*M` `self_vk_adm` trailer for a Protocol `v6`
verifying key binary. -/
def buildSelfVkAdmBytes (vkBytes : ByteArray) : Except String ByteArray := do
  let sys ← parseVkFast vkBytes
  let admSingle := analyzeVkCircuitsArr sys.circuits false
  let admMulti := analyzeVkCircuitsArr sys.circuits true
  unless admSingle.hasUnseg == false do
    .error "fixed-ixvm-export: single-shard admission unexpectedly set hasUnseg"
  unless admSingle == { admMulti with hasUnseg := false } do
    .error "fixed-ixvm-export: single-shard and multi-shard admission results diverged"
  unless admMulti.lookupsOk && admMulti.callPullsOk do
    .error "fixed-ixvm-export: verifying key rejected by lookup/call-pull admission"
  unless !(if admMulti.hasCanon then admMulti.forbidDyn else admMulti.forbidStatic) do
    .error "fixed-ixvm-export: verifying key rejected by forbidden-memseg admission"
  unless !admMulti.hasUnseg do
    .error s!"fixed-ixvm-export: verifying key has unsegmented ROM circuits (hasUnsegMulti=1, unsafe for multi-shard batches): {formatUnsegCircuits sys.circuits}"
  encodeSelfVkAdm admMulti

def main (args : List String) : IO Unit := do
  match args with
  | ["--self-adm", vkPath, outPath] =>
    let vkBytes ← IO.FS.readBinFile vkPath
    let admBytes ← IO.ofExcept (buildSelfVkAdmBytes vkBytes)
    IO.FS.writeBinFile outPath admBytes
    IO.println s!"Wrote self VK admission trailer to {outPath} ({vkBytes.size} VK bytes, {admBytes.size} trailer bytes)"
  | [vkPath, outPath] =>
    let vkBytes ← IO.FS.readBinFile vkPath
    let data ← IO.ofExcept (buildFlatExportData vkBytes)
    writeFlatFixedJson outPath data
    IO.println s!"Wrote fixed IxVM tables to {outPath} ({vkBytes.size} VK bytes, {data.circuits.size} circuits, {data.nodes.size} nodes, {data.lookups.size} lookups)"
  | _ =>
    throw (IO.userError "usage: FixedIxvmExport [--self-adm] <vk.bin> <out>")

end FixedIxvmExport

def main (args : List String) : IO Unit := FixedIxvmExport.main args
