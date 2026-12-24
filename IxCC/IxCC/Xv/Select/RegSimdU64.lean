import IxCC.Xv.Select.Basic
import IxCC.Xv.Select.RegSimd
import IxCC.Xv.Select.RegSimdMulti

/-!
# Certified 2-Lane `u64` SSE2 SLP Vectorizer (`Xv.Select.RegSimdU64`)

Certified post-selection pass on `Xv.Func VReg` performing 2-lane `u64` (`w64`)
128-bit SSE2 superword-level parallelization (SLP):

1. **Multi-pointer & indexed addressing**:
   - Pairwise-disjoint 16-byte destination rows (`disp`, `disp + 8`) under `dst`,
   - Up to three optional read-only contiguous `u64` source windows (`src`, `src2`, `src3`),
   - Full `[base + idx * scale + disp]` addressing on every pointer prefix.
2. **Vectorized operations** (pure existing `X86.VecReg` ISA):
   - 16-byte `u64×2` zero-fill (`vzero` + `vstore128`),
   - 16-byte `u64×2` copy (`vload128` + `vstore128`),
   - 2-lane `u64` arithmetic/bitwise trees (`paddq`, `pxor`, `por`, `pand`) including
     in-place 2-pointer updates (`dst[i] ^= src[i]`, `dst[i] += src[i]`),
     3-pointer ops (`dst[i] = a[i] ^ b[i]`), and 4-pointer ops (`dst[i] = (a[i] ^ b[i]) + c[i]`),
     covering both standalone `load.64` + `alu.rr`/`lea.add` and folded `alu.load` (`op r64, [m]`).
3. **Zero-guard vs wraparound-safe runtime guard**:
   - When all source reads precede the first destination store, rewrites in-place
     with zero runtime overhead.
   - When any source region is read after a destination store, emits a wraparound-safe
     non-overlap runtime guard dispatching to the vectorized fast path or exact scalar
     fallback, preserving the identity clock map (`Sem.Sim Eq id`).

Every rewrite is gated by the small trusted symbolic equivalence validator
`validateU64Slice` (`Xv.Select.Proof.RegSimdU64.validateU64Slice_sound`). -/

set_option autoImplicit false

namespace IxCC.Xv.Select.RegSimdU64

open IxCC.Lir (VReg Label Word)
open IxCC.X86 (Width XMM)
open IxCC.Xv
open IxCC.Xv.Select
open IxCC.Xv.Select.RegSimd hiding hasCandidate optFunc optProgram
open IxCC.Xv.Select.RegSimdMulti hiding hasCandidate optFunc optProgram

/-! ## 1. 2-lane `u64` rows & `LaneDagU64` -/

/-- Two 64-bit lanes representing one 16-byte XMM register or aligned/unaligned memory row. -/
structure Row2 (α : Type) where
  lo : α
  hi : α
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Row2

def get {α : Type} (r : Row2 α) (i : Fin 2) : α :=
  if i.val == 0 then r.lo else r.hi

def set {α : Type} (r : Row2 α) (i : Fin 2) (x : α) : Row2 α :=
  if i.val == 0 then { r with lo := x } else { r with hi := x }

def ofFn {α : Type} (f : Fin 2 → α) : Row2 α :=
  ⟨f ⟨0, by decide⟩, f ⟨1, by decide⟩⟩

def replicate {α : Type} (x : α) : Row2 α :=
  ⟨x, x⟩

def allBool (r : Row2 Bool) : Bool :=
  r.lo && r.hi

end Row2

/-- Certified 64-bit lane binary operations supported by baseline SSE2 (`paddq`, `pxor`, `por`, `pand`). -/
inductive U64BinOp where
  | add
  | xor
  | or
  | and
  deriving DecidableEq, BEq, Repr, Inhabited

namespace U64BinOp

def toVecBinOp : U64BinOp → X86.VecBinOp
  | .add => .paddq
  | .xor => .pxor
  | .or  => .por
  | .and => .pand

def ofVecBinOp? : X86.VecBinOp → Option U64BinOp
  | .paddq => some .add
  | .pxor  => some .xor
  | .por   => some .or
  | .pand  => some .and
  | _      => none

def ofMnemonic? : X86.Mnemonic → Option U64BinOp
  | .add => some .add
  | .xor => some .xor
  | .or  => some .or
  | .and => some .and
  | _    => none

def eval : U64BinOp → Word → Word → Word
  | .add, a, b => a + b
  | .xor, a, b => a ^^^ b
  | .or,  a, b => a ||| b
  | .and, a, b => a &&& b

end U64BinOp

/-- Hash-consed symbolic expression node for a single 64-bit lane. -/
inductive LaneNodeU64 where
  | init (idx : Nat)
  | zero
  | bin (op : U64BinOp) (a b : Nat)
  deriving DecidableEq, BEq, Repr, Inhabited

abbrev LaneDagU64 := Array LaneNodeU64

namespace LaneDagU64

def intern (dag : LaneDagU64) (node : LaneNodeU64) : Nat × LaneDagU64 :=
  match dag.findIdx? (· == node) with
  | some id => (id, dag)
  | none => (dag.size, dag.push node)

def mkZero (dag : LaneDagU64) : Nat × LaneDagU64 :=
  dag.intern .zero

/-- All 4 `U64BinOp` operations are commutative, so canonicalize `a ≤ b`. -/
def mkBin (dag : LaneDagU64) (op : U64BinOp) (a b : Nat) : Nat × LaneDagU64 :=
  let (a', b') := if a ≤ b then (a, b) else (b, a)
  dag.intern (.bin op a' b')

end LaneDagU64

/-- Build initial DAG with `2 * numDstRows + srcCount + src2Count + src3Count` leaf nodes:
- `dst` row `r`, lane `l` gets node `2 * r + l`
- `src` word `k` gets node `2 * numDstRows + k`
- `src2` word `k` gets node `2 * numDstRows + srcCount + k`
- `src3` word `k` gets node `2 * numDstRows + srcCount + src2Count + k`. -/
def initDagU64 (numDstRows srcCount src2Count src3Count : Nat) :
    LaneDagU64 × Array (Row2 Nat) × Array Nat × Array Nat × Array Nat :=
  let baseSrc := 2 * numDstRows
  let baseSrc2 := baseSrc + srcCount
  let baseSrc3 := baseSrc2 + src2Count
  let total := baseSrc3 + src3Count
  let dag : LaneDagU64 := Array.ofFn (n := total) fun i => .init i.val
  let dstMem : Array (Row2 Nat) := Array.ofFn (n := numDstRows) fun r =>
    ⟨2 * r.val, 2 * r.val + 1⟩
  let srcNodes : Array Nat := Array.ofFn (n := srcCount) fun k => baseSrc + k.val
  let src2Nodes : Array Nat := Array.ofFn (n := src2Count) fun k => baseSrc2 + k.val
  let src3Nodes : Array Nat := Array.ofFn (n := src3Count) fun k => baseSrc3 + k.val
  (dag, dstMem, srcNodes, src2Nodes, src3Nodes)

/-! ## 2. Multi-pointer `u64` layout (`LayoutU64`) -/

/-- Multi-region 64-bit memory layout: pairwise-disjoint 16-byte destination rows under `dst`,
plus up to three optional read-only contiguous `u64` source word windows (`src`, `src2`, `src3`). -/
structure LayoutU64 where
  dst : AddrPrefix
  dstRows : Array Int32
  src : AddrPrefix
  srcDisp0 : Int32
  srcCount : Nat
  src2 : AddrPrefix
  src2Disp0 : Int32
  src2Count : Nat
  src3 : AddrPrefix
  src3Disp0 : Int32
  src3Count : Nat
  deriving DecidableEq, BEq, Repr, Inhabited

namespace LayoutU64

def dstSpan (L : LayoutU64) : Nat :=
  match L.dstRows[0]?, L.dstRows[L.dstRows.size - 1]? with
  | some d0, some dLast => (dLast.toInt - d0.toInt).toNat + 16
  | _, _ => 0

def dstDisp0 (L : LayoutU64) : Int32 :=
  L.dstRows.getD 0 0

def srcSpan (L : LayoutU64) : Nat := 8 * L.srcCount
def src2Span (L : LayoutU64) : Nat := 8 * L.src2Count
def src3Span (L : LayoutU64) : Nat := 8 * L.src3Count

/-- Check static well-formedness of one optional read-only `u64` source window. -/
def srcRegionOk (dstSpan : Nat) (disp0 : Int32) (count : Nat) : Bool :=
  count == 0 ||
    (decide (2 ≤ count) &&
     decide (count ≤ 64) &&
     decide (disp0.toInt + 8 * count ≤ 2147483647) &&
     decide (dstSpan + 8 * count < 2147483648))

/-- Static well-formedness of a `LayoutU64`: non-empty pairwise-disjoint destination rows,
in-range signed 32-bit displacements, and guard span sums fitting signed 32 bits. -/
def ok (L : LayoutU64) : Bool :=
  rowOffsOk L.dstRows &&
  decide (0 < L.dstSpan) &&
  decide (L.dstDisp0.toInt + L.dstSpan - 1 ≤ 2147483647) &&
  srcRegionOk L.dstSpan L.srcDisp0 L.srcCount &&
  srcRegionOk L.dstSpan L.src2Disp0 L.src2Count &&
  srcRegionOk L.dstSpan L.src3Disp0 L.src3Count

/-- Check whether `am` addresses lane `0` (`+0`) or `1` (`+8`) of destination row `r`. -/
def lookupDstLane (L : LayoutU64) (am : Amode VReg) : Option (Nat × Fin 2) :=
  if am.base != L.dst.base || am.index != L.dst.index then none
  else
    let rec go : Nat → Option (Nat × Fin 2)
      | 0 => none
      | n + 1 =>
          let r := L.dstRows.size - (n + 1)
          match L.dstRows[r]? with
          | none => go n
          | some off =>
              let d := am.disp.toInt - off.toInt
              if d == 0 then some (r, ⟨0, by decide⟩)
              else if d == 8 then some (r, ⟨1, by decide⟩)
              else go n
    go L.dstRows.size

/-- Check whether `am` addresses the 16-byte start of destination row `r`. -/
def lookupDstRow (L : LayoutU64) (am : Amode VReg) : Option Nat :=
  if am.base != L.dst.base || am.index != L.dst.index then none
  else
    let rec go : Nat → Option Nat
      | 0 => none
      | n + 1 =>
          let r := L.dstRows.size - (n + 1)
          match L.dstRows[r]? with
          | none => go n
          | some off => if am.disp == off then some r else go n
    go L.dstRows.size

/-- Generic lookup of a `u64` word index inside a read-only source window. -/
def lookupWindowWord (pfx : AddrPrefix) (disp0 : Int32) (count : Nat) (am : Amode VReg) : Option Nat :=
  if count == 0 || am.base != pfx.base || am.index != pfx.index then none
  else
    let d := am.disp.toInt - disp0.toInt
    if decide (0 ≤ d) && d % 8 == 0 then
      let k := (d / 8).toNat
      if k < count then some k else none
    else none

/-- Generic lookup of a 16-byte (2-word) row start inside a read-only source window. -/
def lookupWindowRow (pfx : AddrPrefix) (disp0 : Int32) (count : Nat) (am : Amode VReg) : Option Nat :=
  match lookupWindowWord pfx disp0 count am with
  | some k => if k + 2 ≤ count then some k else none
  | none => none

def lookupSrcWord (L : LayoutU64) (am : Amode VReg) : Option Nat :=
  lookupWindowWord L.src L.srcDisp0 L.srcCount am

def lookupSrcRow (L : LayoutU64) (am : Amode VReg) : Option Nat :=
  lookupWindowRow L.src L.srcDisp0 L.srcCount am

def lookupSrc2Word (L : LayoutU64) (am : Amode VReg) : Option Nat :=
  lookupWindowWord L.src2 L.src2Disp0 L.src2Count am

def lookupSrc2Row (L : LayoutU64) (am : Amode VReg) : Option Nat :=
  lookupWindowRow L.src2 L.src2Disp0 L.src2Count am

def lookupSrc3Word (L : LayoutU64) (am : Amode VReg) : Option Nat :=
  lookupWindowWord L.src3 L.src3Disp0 L.src3Count am

def lookupSrc3Row (L : LayoutU64) (am : Amode VReg) : Option Nat :=
  lookupWindowRow L.src3 L.src3Disp0 L.src3Count am

/-- End-byte address of the destination span (`dstDisp0 + dstSpan - 1`). -/
def guardDstEndAmode (L : LayoutU64) : Amode VReg :=
  L.dst.amode (Int32.ofInt (L.dstDisp0.toInt + L.dstSpan - 1))

end LayoutU64

/-! ## 3. Symbolic scalar & vector evaluators and trusted validator (`validateU64Slice`) -/

abbrev SymRegsU64 := List (VReg × Nat)

def SymRegsU64.get? (regs : SymRegsU64) (r : VReg) : Option Nat :=
  (regs.find? (·.1 == r)).map Prod.snd

def SymRegsU64.set (regs : SymRegsU64) (r : VReg) (id : Nat) : SymRegsU64 :=
  (r, id) :: regs.filter (·.1 != r)

structure SymScalarU64 where
  dag : LaneDagU64
  regs : SymRegsU64
  dstMem : Array (Row2 Nat)
  srcNodes : Array Nat
  src2Nodes : Array Nat
  src3Nodes : Array Nat
  dstReadMask : Array (Row2 Bool)
  dstWriteMask : Array (Row2 Bool)
  srcReadMask : Array Bool
  src2ReadMask : Array Bool
  src3ReadMask : Array Bool
  seenDstWrite : Bool
  srcReadAfterDstWrite : Bool
  src2ReadAfterDstWrite : Bool
  src3ReadAfterDstWrite : Bool

def getRow2Mem? (arr : Array (Row2 Nat)) (r : Nat) (lane : Fin 2) : Option Nat :=
  (arr[r]?).map (·.get lane)

def setRow2Mem (arr : Array (Row2 Nat)) (r : Nat) (lane : Fin 2) (id : Nat) : Array (Row2 Nat) :=
  match arr[r]? with
  | some row => arr.set! r (row.set lane id)
  | none => arr

def markMask2 (arr : Array (Row2 Bool)) (r : Nat) (lane : Fin 2) : Array (Row2 Bool) :=
  match arr[r]? with
  | some row => arr.set! r (row.set lane true)
  | none => arr

def symReadMem64 (L : LayoutU64) (st : SymScalarU64) (am : Amode VReg) :
    Option (Nat × SymScalarU64) :=
  match L.lookupDstLane am with
  | some (r, lane) => do
      let id ← getRow2Mem? st.dstMem r lane
      some (id, { st with dstReadMask := markMask2 st.dstReadMask r lane })
  | none =>
      match L.lookupSrcWord am with
      | some k => do
          let id ← st.srcNodes[k]?
          some (id, { st with
            srcReadMask := st.srcReadMask.set! k true
            srcReadAfterDstWrite := st.srcReadAfterDstWrite || st.seenDstWrite })
      | none =>
          match L.lookupSrc2Word am with
          | some k => do
              let id ← st.src2Nodes[k]?
              some (id, { st with
                src2ReadMask := st.src2ReadMask.set! k true
                src2ReadAfterDstWrite := st.src2ReadAfterDstWrite || st.seenDstWrite })
          | none =>
              match L.lookupSrc3Word am with
              | some k => do
                  let id ← st.src3Nodes[k]?
                  some (id, { st with
                    src3ReadMask := st.src3ReadMask.set! k true
                    src3ReadAfterDstWrite := st.src3ReadAfterDstWrite || st.seenDstWrite })
              | none => none

/-- Certified x86 row constants used by scalar `u64` instructions. -/
def mov64RM : X86.Op := { mn := .mov, w := .w64, form := .RM, src := .w64 }
def mov64MR : X86.Op := { mn := .mov, w := .w64, form := .MR, src := .w64 }
def mov64MI : X86.Op := { mn := .mov, w := .w64, form := .MI, src := .w64 }
def mov64OI : X86.Op := { mn := .mov, w := .w64, form := .OI, src := .w64 }
def mov32OI : X86.Op := { mn := .mov, w := .w32, form := .OI, src := .w32 }
def mov32MI : X86.Op := { mn := .mov, w := .w32, form := .MI, src := .w32 }

/-- Symbolically execute one scalar `u64` instruction against `L`. -/
def symStepScalarU64 (L : LayoutU64) (st : SymScalarU64) :
    Inst VReg → Option SymScalarU64
  | .zero dst =>
      let (id, dag) := st.dag.mkZero
      some { st with dag, regs := st.regs.set dst id }
  | .move dst src => do
      let id ← st.regs.get? src
      some { st with regs := st.regs.set dst id }
  | .op o [dst] [.r src] =>
      if o == mov64RM || o == mov64MR then do
        let id ← st.regs.get? src
        some { st with regs := st.regs.set dst id }
      else none
  | .op o [dst] [.i c] =>
      if c == 0 && (o == mov64OI || o == mov64MI || o == mov32OI || o == mov32MI) then
        let (id, dag) := st.dag.mkZero
        some { st with dag, regs := st.regs.set dst id }
      else none
  | .op o [dst] [.m am] =>
      if o == mov64RM then do
        let (id, st1) ← symReadMem64 L st am
        some { st1 with regs := st1.regs.set dst id }
      else if o == leaRow then
        match am with
        | { base := some (.r a), index := some (b, .one), disp := 0 } => do
            let ia ← st.regs.get? a
            let ib ← st.regs.get? b
            let (id, dag) := st.dag.mkBin .add ia ib
            some { st with dag, regs := st.regs.set dst id }
        | _ => none
      else none
  | .op o [] [.m am, .r src] =>
      if o == mov64MR then do
        let (r, lane) ← L.lookupDstLane am
        let id ← st.regs.get? src
        some { st with
          dstMem := setRow2Mem st.dstMem r lane id
          dstWriteMask := markMask2 st.dstWriteMask r lane
          seenDstWrite := true }
      else none
  | .op o [] [.m am, .i c] =>
      if o == mov64MI && c == 0 then do
        let (r, lane) ← L.lookupDstLane am
        let (id, dag) := st.dag.mkZero
        some { st with
          dag
          dstMem := setRow2Mem st.dstMem r lane id
          dstWriteMask := markMask2 st.dstWriteMask r lane
          seenDstWrite := true }
      else none
  | .op o [dst] [.r a, .r b] =>
      if o.w == .w64 && o.src == .w64 && (o.form == .MR || o.form == .RM) then do
        let bop ← U64BinOp.ofMnemonic? o.mn
        let ia ← st.regs.get? a
        let ib ← st.regs.get? b
        let (id, dag) := st.dag.mkBin bop ia ib
        some { st with dag, regs := st.regs.set dst id }
      else none
  | .op o [dst] [.r a, .m am] =>
      if o.w == .w64 && o.src == .w64 && o.form == .RM then do
        let bop ← U64BinOp.ofMnemonic? o.mn
        let ia ← st.regs.get? a
        let (ib, st1) ← symReadMem64 L st am
        let (id, dag) := st1.dag.mkBin bop ia ib
        some { st1 with dag, regs := st1.regs.set dst id }
      else none
  | _ => none

def symExecScalarU64 (L : LayoutU64) (slice : List (Inst VReg)) : Option SymScalarU64 :=
  let (dag, dstMem, srcNodes, src2Nodes, src3Nodes) :=
    initDagU64 L.dstRows.size L.srcCount L.src2Count L.src3Count
  let init : SymScalarU64 := {
    dag
    regs := []
    dstMem
    srcNodes
    src2Nodes
    src3Nodes
    dstReadMask := Array.replicate L.dstRows.size (Row2.replicate false)
    dstWriteMask := Array.replicate L.dstRows.size (Row2.replicate false)
    srcReadMask := Array.replicate L.srcCount false
    src2ReadMask := Array.replicate L.src2Count false
    src3ReadMask := Array.replicate L.src3Count false
    seenDstWrite := false
    srcReadAfterDstWrite := false
    src2ReadAfterDstWrite := false
    src3ReadAfterDstWrite := false
  }
  slice.foldlM (symStepScalarU64 L) init

/-- Symbolic XMM register state for 2-lane `u64` vectors. -/
def symXmm2Get (xs : Array (Option (Row2 Nat))) (r : XMM) : Option (Row2 Nat) :=
  (xs[X86.xmmIndex r]?).join

def symXmm2Set (xs : Array (Option (Row2 Nat))) (r : XMM) (v : Row2 Nat) :
    Array (Option (Row2 Nat)) :=
  xs.set! (X86.xmmIndex r) (some v)

structure SymVecU64 where
  dag : LaneDagU64
  xmms : Array (Option (Row2 Nat))
  dstMem : Array (Row2 Nat)
  srcNodes : Array Nat
  src2Nodes : Array Nat
  src3Nodes : Array Nat
  dstReadRows : Array Bool
  dstWriteRows : Array Bool
  srcReadMask : Array Bool
  src2ReadMask : Array Bool
  src3ReadMask : Array Bool
  seenDstStore : Bool
  srcLoadAfterDstStore : Bool
  src2LoadAfterDstStore : Bool
  src3LoadAfterDstStore : Bool

def markRange2 (arr : Array Bool) (k : Nat) : Array Bool :=
  (arr.set! k true).set! (k + 1) true

def readNodes2? (nodes : Array Nat) (k : Nat) : Option (Row2 Nat) :=
  if h : k + 2 ≤ nodes.size then
    some ⟨nodes[k]'(by omega), nodes[k + 1]'(by omega)⟩
  else none

def applyBinRow2 (dag : LaneDagU64) (bop : U64BinOp) (a b : Row2 Nat) :
    Row2 Nat × LaneDagU64 :=
  let (lo, d1) := dag.mkBin bop a.lo b.lo
  let (hi, d2) := d1.mkBin bop a.hi b.hi
  (⟨lo, hi⟩, d2)

/-- Symbolically execute one 128-bit vector instruction against `L`. -/
def symStepVecU64 (L : LayoutU64) (st : SymVecU64) :
    VecInst VReg → Option SymVecU64
  | .vload128 dst src =>
      match L.lookupDstRow src with
      | some r => do
          let row ← st.dstMem[r]?
          some { st with
            xmms := symXmm2Set st.xmms dst row
            dstReadRows := st.dstReadRows.set! r true }
      | none =>
          match L.lookupSrcRow src with
          | some k => do
              let row ← readNodes2? st.srcNodes k
              some { st with
                xmms := symXmm2Set st.xmms dst row
                srcReadMask := markRange2 st.srcReadMask k
                srcLoadAfterDstStore := st.srcLoadAfterDstStore || st.seenDstStore }
          | none =>
              match L.lookupSrc2Row src with
              | some k => do
                  let row ← readNodes2? st.src2Nodes k
                  some { st with
                    xmms := symXmm2Set st.xmms dst row
                    src2ReadMask := markRange2 st.src2ReadMask k
                    src2LoadAfterDstStore := st.src2LoadAfterDstStore || st.seenDstStore }
              | none =>
                  match L.lookupSrc3Row src with
                  | some k => do
                      let row ← readNodes2? st.src3Nodes k
                      some { st with
                        xmms := symXmm2Set st.xmms dst row
                        src3ReadMask := markRange2 st.src3ReadMask k
                        src3LoadAfterDstStore := st.src3LoadAfterDstStore || st.seenDstStore }
                  | none => none
  | .vstore128 dst src => do
      guard (!dst.hitsProtectedCtx 16)
      let r ← L.lookupDstRow dst
      let row ← symXmm2Get st.xmms src
      some { st with
        dstMem := st.dstMem.set! r row
        dstWriteRows := st.dstWriteRows.set! r true
        seenDstStore := true }
  | .vmov dst src => do
      let row ← symXmm2Get st.xmms src
      some { st with xmms := symXmm2Set st.xmms dst row }
  | .vzero dst =>
      let (z, dag) := st.dag.mkZero
      some { st with dag, xmms := symXmm2Set st.xmms dst (Row2.replicate z) }
  | .vbin op dst src => do
      let bop ← U64BinOp.ofVecBinOp? op
      let a ← symXmm2Get st.xmms dst
      let b ← symXmm2Get st.xmms src
      let (row, dag) := applyBinRow2 st.dag bop a b
      some { st with dag, xmms := symXmm2Set st.xmms dst row }
  | _ => none

/-- Which read-only source windows require runtime non-overlap guards against `dst`. -/
structure GuardFlags where
  needSrc : Bool
  needSrc2 : Bool
  needSrc3 : Bool
  deriving DecidableEq, BEq, Repr, Inhabited

def GuardFlags.any (g : GuardFlags) : Bool :=
  g.needSrc || g.needSrc2 || g.needSrc3

/-- **Trusted symbolic validator** for 2-lane `u64` SSE2 SLP slices.
Returns `some g` iff `vec` preserves exact memory and all non-dead registers of `slice`
whenever every source region flagged in `g` is disjoint from `dst`. -/
def validateU64Slice (L : LayoutU64) (slice : List (Inst VReg)) (vec : List (VecInst VReg))
    (dead : List VReg) : Option GuardFlags := do
  guard L.ok
  guard (L.dst.safe slice dead)
  guard (L.srcCount == 0 || L.src.safe slice dead)
  guard (L.src2Count == 0 || L.src2.safe slice dead)
  guard (L.src3Count == 0 || L.src3.safe slice dead)
  guard (defsInDead slice dead)
  guard (!vec.isEmpty)
  let sc ← symExecScalarU64 L slice
  let (_, dstMem0, srcNodes0, src2Nodes0, src3Nodes0) :=
    initDagU64 L.dstRows.size L.srcCount L.src2Count L.src3Count
  let vcInit : SymVecU64 := {
    dag := sc.dag
    xmms := Array.replicate 16 none
    dstMem := dstMem0
    srcNodes := srcNodes0
    src2Nodes := src2Nodes0
    src3Nodes := src3Nodes0
    dstReadRows := Array.replicate L.dstRows.size false
    dstWriteRows := Array.replicate L.dstRows.size false
    srcReadMask := Array.replicate L.srcCount false
    src2ReadMask := Array.replicate L.src2Count false
    src3ReadMask := Array.replicate L.src3Count false
    seenDstStore := false
    srcLoadAfterDstStore := false
    src2LoadAfterDstStore := false
    src3LoadAfterDstStore := false
  }
  let vc ← vec.foldlM (symStepVecU64 L) vcInit
  guard ((List.range L.dstRows.size).any fun r =>
    (sc.dstReadMask.getD r (Row2.replicate false)).lo ||
    (sc.dstReadMask.getD r (Row2.replicate false)).hi ||
    (sc.dstWriteMask.getD r (Row2.replicate false)).lo ||
    (sc.dstWriteMask.getD r (Row2.replicate false)).hi)
  guard (L.srcCount == 0 || (List.range L.srcCount).any fun k => sc.srcReadMask.getD k false)
  guard (L.src2Count == 0 || (List.range L.src2Count).any fun k => sc.src2ReadMask.getD k false)
  guard (L.src3Count == 0 || (List.range L.src3Count).any fun k => sc.src3ReadMask.getD k false)
  guard ((List.range L.dstRows.size).all fun r =>
    (!vc.dstReadRows.getD r false || (sc.dstReadMask.getD r (Row2.replicate false)).allBool) &&
    (!vc.dstWriteRows.getD r false || (sc.dstWriteMask.getD r (Row2.replicate false)).allBool) &&
    (sc.dstMem[r]? == vc.dstMem[r]?))
  guard ((List.range L.srcCount).all fun k =>
    !vc.srcReadMask.getD k false || sc.srcReadMask.getD k false)
  guard ((List.range L.src2Count).all fun k =>
    !vc.src2ReadMask.getD k false || sc.src2ReadMask.getD k false)
  guard ((List.range L.src3Count).all fun k =>
    !vc.src3ReadMask.getD k false || sc.src3ReadMask.getD k false)
  pure {
    needSrc  := L.srcCount  != 0 && (sc.srcReadAfterDstWrite  || vc.srcLoadAfterDstStore)
    needSrc2 := L.src2Count != 0 && (sc.src2ReadAfterDstWrite || vc.src2LoadAfterDstStore)
    needSrc3 := L.src3Count != 0 && (sc.src3ReadAfterDstWrite || vc.src3LoadAfterDstStore)
  }

/-! ## 4. Runtime non-overlap guard emission (single & multi-source) -/

/-- List of `(srcPrefix, srcDisp0, dstSpan + srcSpan - 1)` checks required by `g`. -/
def guardChecksU64 (L : LayoutU64) (g : GuardFlags) : List (AddrPrefix × Int32 × Nat) :=
  (if g.needSrc  then [(L.src,  L.srcDisp0,  L.dstSpan + L.srcSpan  - 1)] else []) ++
  (if g.needSrc2 then [(L.src2, L.src2Disp0, L.dstSpan + L.src2Span - 1)] else []) ++
  (if g.needSrc3 then [(L.src3, L.src3Disp0, L.dstSpan + L.src3Span - 1)] else [])

/-- Emit guard body instructions inside `bGuard`:
- Single check: optimal 3-instruction `lea`/`lea`/`sub` (paired with `cmp`/`jae`).
- Multiple checks (2 or 3 guarded source pointers): computes boolean conjunction in `t5`
  using `lea`/`sub`/`cmp+setae`/`and` (paired with `test t5, t5; jne`). -/
def guardInstsU64 (L : LayoutU64) (g : GuardFlags) (t1 t2 t3 t4 t5 : VReg) : List (Inst VReg) :=
  match guardChecksU64 L g with
  | [(p, d0, _)] =>
      [ .op leaRow [t1] [.m L.guardDstEndAmode],
        .op leaRow [t2] [.m (p.amode d0)],
        .op (row .sub .w64 .MR) [t3] [.r t1, .r t2] ]
  | (p0, d0, sp0) :: rest =>
      let head : List (Inst VReg) :=
        [ .op leaRow [t1] [.m L.guardDstEndAmode],
          .op leaRow [t2] [.m (p0.amode d0)],
          .op (row .sub .w64 .MR) [t3] [.r t1, .r t2],
          .fused (row .cmp .w64 .MI) [.r t3, .i (UInt64.ofNat sp0)] (X86.Op.setccM .unsignedGe) [t5] [] ]
      let tail : List (Inst VReg) := rest.flatMap fun (p, d, sp) =>
        [ .op leaRow [t2] [.m (p.amode d)],
          .op (row .sub .w64 .MR) [t3] [.r t1, .r t2],
          .fused (row .cmp .w64 .MI) [.r t3, .i (UInt64.ofNat sp)] (X86.Op.setccM .unsignedGe) [t4] [],
          .op (row .and .w64 .MR) [t5] [.r t5, .r t4] ]
      head ++ tail
  | [] => []

/-- Emit guard terminator for `bGuard`. -/
def guardTermU64 (L : LayoutU64) (g : GuardFlags) (t3 t5 : VReg) (fastLabel slowLabel : Label) : Term VReg :=
  match guardChecksU64 L g with
  | [(_, _, sp0)] =>
      .jcc (row .cmp .w64 .MI) [.r t3, .i (UInt64.ofNat sp0)] []
        .unsignedGe { target := fastLabel } { target := slowLabel }
  | _ =>
      .jcc (row .test .w64 .MR) [.r t5, .r t5] []
        .ne { target := fastLabel } { target := slowLabel }

/-! ## 5. Untrusted SLP synthesizer & whole-function / whole-program pass -/

/-- Whether an instruction can participate in a 2-lane `u64` SLP slice. -/
def isEligibleU64Inst : Inst VReg → Bool
  | .zero _ | .move _ _ => true
  | .op o [_] [.r _] => o == mov64RM || o == mov64MR
  | .op o [_] [.i c] => c == 0 && (o == mov64OI || o == mov64MI || o == mov32OI || o == mov32MI)
  | .op o [_] [.m _] => o == mov64RM || o == leaRow
  | .op o [] [.m _, .r _] => o == mov64MR
  | .op o [] [.m _, .i c] => o == mov64MI && c == 0
  | .op o [_] [.r _, .r _] =>
      o.w == .w64 && o.src == .w64 && (o.form == .MR || o.form == .RM) &&
      (U64BinOp.ofMnemonic? o.mn).isSome
  | .op o [_] [.r _, .m _] =>
      o.w == .w64 && o.src == .w64 && o.form == .RM &&
      (U64BinOp.ofMnemonic? o.mn).isSome
  | _ => false

/-- Extract `(amode, isStore)` for any 64-bit memory access in an eligible instruction. -/
def instMem64Kind? : Inst VReg → Option (Amode VReg × Bool)
  | .op o [_] [.m am] => if o == mov64RM then some (am, false) else none
  | .op o [] [.m am, .r _] => if o == mov64MR then some (am, true) else none
  | .op o [] [.m am, .i c] => if o == mov64MI && c == 0 then some (am, true) else none
  | .op o [_] [.r _, .m am] =>
      if o.w == .w64 && o.src == .w64 && o.form == .RM && (U64BinOp.ofMnemonic? o.mn).isSome then
        some (am, false)
      else none
  | _ => none

/-- Split a block body into maximal contiguous eligible runs `(startIdx, run)`. -/
def findEligibleRunsU64 (body : List (Inst VReg)) : List (Nat × List (Inst VReg)) :=
  let rec go (idx : Nat) (curStart : Nat) (curRev : List (Inst VReg))
      (acc : List (Nat × List (Inst VReg))) : List (Inst VReg) → List (Nat × List (Inst VReg))
    | [] =>
        let acc := if curRev.length ≥ 2 then (curStart, curRev.reverse) :: acc else acc
        acc.reverse
    | i :: rest =>
        if isEligibleU64Inst i then
          if curRev.isEmpty then go (idx + 1) idx [i] acc rest
          else go (idx + 1) curStart (i :: curRev) acc rest
        else
          let acc := if curRev.length ≥ 2 then (curStart, curRev.reverse) :: acc else acc
          go (idx + 1) (idx + 1) [] acc rest
  go 0 0 [] [] body

/-- Trim leading/trailing instructions that have no 64-bit memory accesses and aren't needed
by the slice (keeping leading `.zero`/`.op mov 0` that feed the first store). -/
def trimRunToMem64 (startIdx : Nat) (run : List (Inst VReg)) : Nat × List (Inst VReg) :=
  let rec dropBack (rev : List (Inst VReg)) : List (Inst VReg) :=
    match rev with
    | [] => []
    | i :: rest =>
        match instMem64Kind? i with
        | some (_, true) => rev
        | _ => dropBack rest
  let trimmedBack := (dropBack run.reverse).reverse
  let rec dropFront (s : Nat) : List (Inst VReg) → Nat × List (Inst VReg)
    | [] => (s, [])
    | i :: rest =>
        if (instMem64Kind? i).isSome then (s, i :: rest)
        else
          match i with
          | .zero _ => (s, i :: rest)
          | .op o [_] [.i c] => if c == 0 && (o == mov64OI || o == mov64MI || o == mov32OI || o == mov32MI) then (s, i :: rest) else dropFront (s + 1) rest
          | _ => dropFront (s + 1) rest
  dropFront startIdx trimmedBack

def insertInt32U64 (x : Int32) : List Int32 → List Int32
  | [] => [x]
  | y :: ys =>
      if x == y then y :: ys
      else if x.toInt < y.toInt then x :: y :: ys
      else y :: insertInt32U64 x ys

/-- Group sorted `u64` displacements into pairwise-disjoint 16-byte rows `(d, d+8)`. -/
def groupWord64Rows (disps : List Int32) : List Int32 :=
  let rec go (lastEnd : Option Int) (acc : List Int32) : List Int32 → List Int32
    | [] => acc.reverse
    | d :: rest =>
        let okSep := match lastEnd with | none => true | some e => e ≤ d.toInt
        if okSep && disps.contains (Int32.ofInt (d.toInt + 8)) then
          go (some (d.toInt + 16)) (d :: acc) rest
        else
          go lastEnd acc rest
  go none [] disps

/-- Infer one read-only `u64` source window `(prefix, disp0, count)` from a non-empty list
of memory accesses sharing a prefix. -/
def inferWindow64? (mems : List (Amode VReg × Bool)) : Option (AddrPrefix × Int32 × Nat) := do
  let some (firstM, _) := mems.head? | none
  let pfx : AddrPrefix := { base := firstM.base, index := firstM.index }
  let disps := mems.foldl (init := []) fun acc (am, _) => insertInt32U64 am.disp acc
  let some dMin := disps.head? | none
  let some dMax := disps.getLast? | none
  guard (disps.all fun d => (d.toInt - dMin.toInt) % 8 == 0)
  let span := dMax.toInt - dMin.toInt
  guard (decide (0 ≤ span) && span % 8 == 0)
  let count := (span / 8).toNat + 1
  some (pfx, dMin, count)

/-- Infer a `LayoutU64` (`dst` + up to 3 read-only sources) from a candidate run. -/
def inferLayoutU64? (slice : List (Inst VReg)) : Option LayoutU64 := do
  let mems := slice.filterMap instMem64Kind?
  let stores := mems.filter Prod.snd
  let some (firstSt, _) := stores.head? | none
  let dst : AddrPrefix := { base := firstSt.base, index := firstSt.index }
  guard (stores.all fun (am, _) => am.base == dst.base && am.index == dst.index)
  let dstMems := mems.filter fun (am, _) => am.base == dst.base && am.index == dst.index
  let dstDisps := dstMems.foldl (init := []) fun acc (am, _) => insertInt32U64 am.disp acc
  let dstRows := (groupWord64Rows dstDisps).toArray
  guard (!dstRows.isEmpty && rowOffsOk dstRows)
  let rem1 := mems.filter fun (am, _) => am.base != dst.base || am.index != dst.index
  if rem1.isEmpty then
    let L : LayoutU64 := {
      dst, dstRows,
      src := dst, srcDisp0 := 0, srcCount := 0,
      src2 := dst, src2Disp0 := 0, src2Count := 0,
      src3 := dst, src3Disp0 := 0, src3Count := 0 }
    guard L.ok; some L
  else
    guard (rem1.all fun (_, isSt) => !isSt)
    let some (m1, _) := rem1.head? | none
    let s1Mems := rem1.filter fun (am, _) => am.base == m1.base && am.index == m1.index
    let rem2 := rem1.filter fun (am, _) => am.base != m1.base || am.index != m1.index
    let (src, srcDisp0, srcCount) ← inferWindow64? s1Mems
    if rem2.isEmpty then
      let L : LayoutU64 := {
        dst, dstRows, src, srcDisp0, srcCount,
        src2 := dst, src2Disp0 := 0, src2Count := 0,
        src3 := dst, src3Disp0 := 0, src3Count := 0 }
      guard L.ok; some L
    else
      let some (m2, _) := rem2.head? | none
      let s2Mems := rem2.filter fun (am, _) => am.base == m2.base && am.index == m2.index
      let rem3 := rem2.filter fun (am, _) => am.base != m2.base || am.index != m2.index
      let (src2, src2Disp0, src2Count) ← inferWindow64? s2Mems
      if rem3.isEmpty then
        let L : LayoutU64 := {
          dst, dstRows, src, srcDisp0, srcCount, src2, src2Disp0, src2Count,
          src3 := dst, src3Disp0 := 0, src3Count := 0 }
        guard L.ok; some L
      else
        let some (m3, _) := rem3.head? | none
        guard (rem3.all fun (am, _) => am.base == m3.base && am.index == m3.index)
        let (src3, src3Disp0, src3Count) ← inferWindow64? rem3
        let L : LayoutU64 := {
          dst, dstRows, src, srcDisp0, srcCount, src2, src2Disp0, src2Count,
          src3, src3Disp0, src3Count }
        guard L.ok; some L

/-- Available XMM registers for SLP synthesis. -/
def allXmmsU64 : Array XMM :=
  #[.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
    .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]

/-- Check if a pair of initial leaf IDs `(lo, hi)` corresponds to a contiguous 16-byte load
from `dst`, `src`, `src2`, or `src3`. -/
def matchInitRow64? (L : LayoutU64) (lo hi : Nat) : Option (Amode VReg) :=
  let baseSrc := 2 * L.dstRows.size
  let baseSrc2 := baseSrc + L.srcCount
  let baseSrc3 := baseSrc2 + L.src2Count
  if hi == lo + 1 then
    if lo < baseSrc && lo % 2 == 0 then
      let r := lo / 2
      (L.dstRows[r]?).map L.dst.amode
    else if baseSrc ≤ lo && lo + 2 ≤ baseSrc2 then
      let k := lo - baseSrc
      some (L.src.amode (Int32.ofInt (L.srcDisp0.toInt + 8 * (k : Int))))
    else if baseSrc2 ≤ lo && lo + 2 ≤ baseSrc3 then
      let k := lo - baseSrc2
      some (L.src2.amode (Int32.ofInt (L.src2Disp0.toInt + 8 * (k : Int))))
    else if baseSrc3 ≤ lo && lo + 2 ≤ baseSrc3 + L.src3Count then
      let k := lo - baseSrc3
      some (L.src3.amode (Int32.ofInt (L.src3Disp0.toInt + 8 * (k : Int))))
    else none
  else none

/-- Untrusted recursive SLP code generator emitting `VecInst` into register `dst`
(using scratch registers `[dst+1 .. 15]`) to materialize `Row2 Nat` `(lo, hi)`. -/
def synthRow2 (L : LayoutU64) (dag : LaneDagU64) :
    Nat → Row2 Nat → Nat → Option (List (VecInst VReg))
  | 0, _, _ => none
  | fuel + 1, row, regIdx => do
      let dst ← allXmmsU64[regIdx]?
      let nLo ← dag[row.lo]?
      let nHi ← dag[row.hi]?
      match nLo, nHi with
      | .zero, .zero =>
          some [.vzero dst]
      | .init i0, .init i1 => do
          let am ← matchInitRow64? L i0 i1
          some [.vload128 dst am]
      | .bin op0 a0 b0, .bin op1 a1 b1 =>
          if op0 != op1 then none
          else
            let tryOrder (lRow rRow : Row2 Nat) : Option (List (VecInst VReg)) := do
              let codeL ← synthRow2 L dag fuel lRow regIdx
              let codeR ← synthRow2 L dag fuel rRow (regIdx + 1)
              let rReg ← allXmmsU64[regIdx + 1]?
              some (codeL ++ codeR ++ [.vbin op0.toVecBinOp dst rReg])
            match tryOrder ⟨a0, a1⟩ ⟨b0, b1⟩ with
            | some code => some code
            | none => tryOrder ⟨a0, b1⟩ ⟨b0, a1⟩
      | _, _ => none

/-- Synthesize a complete `List (VecInst VReg)` for `slice` under `L` by:
1. Computing every written row's final `Row2 Nat` expression from `symExecScalarU64`,
2. Materializing all needed rows BEFORE emitting stores (or per-row if a single row)
   so all source loads happen before destination stores whenever possible! -/
def slpSynthesizeU64 (L : LayoutU64) (slice : List (Inst VReg)) : Option (List (VecInst VReg)) := do
  let sc ← symExecScalarU64 L slice
  let writtenRows := (List.range L.dstRows.size).filter fun r =>
    let m := sc.dstWriteMask.getD r (Row2.replicate false)
    m.lo || m.hi
  guard (!writtenRows.isEmpty)
  -- Try computing all written rows into distinct XMM registers before storing (eliminates guards
  -- when all source reads precede stores, e.g. multi-row memcpy/xor/add up to 12 rows!).
  let tryBatched : Option (List (VecInst VReg)) := do
    guard (writtenRows.length ≤ 12)
    let rec buildAll (idx : Nat) : List Nat → Option (List (VecInst VReg) × List (Nat × XMM))
      | [] => some ([], [])
      | r :: rest => do
          let row ← sc.dstMem[r]?
          let reg ← allXmmsU64[idx]?
          let code ← synthRow2 L sc.dag (sc.dag.size + 1) row idx
          let (restCode, pairs) ← buildAll (idx + 1) rest
          some (code ++ restCode, (r, reg) :: pairs)
    let (loadsAndOps, pairs) ← buildAll 0 writtenRows
    let stores ← pairs.mapM fun (r, reg) => do
      let off ← L.dstRows[r]?
      some (.vstore128 (L.dst.amode off) reg)
    some (loadsAndOps ++ stores)
  -- Fallback: row-by-row compute-and-store (uses only low XMMs for large row counts).
  let tryPerRow : Option (List (VecInst VReg)) := do
    let chunks ← writtenRows.mapM fun r => do
      let row ← sc.dstMem[r]?
      let off ← L.dstRows[r]?
      let code ← synthRow2 L sc.dag (sc.dag.size + 1) row 0
      some (code ++ [.vstore128 (L.dst.amode off) .xmm0])
    some chunks.flatten
  match tryBatched with
  | some v => some v
  | none => tryPerRow

/-- Plan for rewriting one straight-line `u64` slice inside a block. -/
structure PlanU64 where
  pfx : List (Inst VReg)
  slice : List (Inst VReg)
  vec : List (VecInst VReg)
  sfx : List (Inst VReg)
  layout : LayoutU64
  dead : List VReg
  guards : GuardFlags

def findBlockPlanU64 (b : Block VReg) : Option PlanU64 :=
  let body := b.body.toList
  let runs := findEligibleRunsU64 body
  runs.findSome? fun (rawStart, rawRun) =>
    let (startIdx, run) := trimRunToMem64 rawStart rawRun
    if run.length < 2 then none
    else do
      let L ← inferLayoutU64? run
      let vec ← slpSynthesizeU64 L run
      let dead := sliceDefs run
      let guards ← validateU64Slice L run vec dead
      if guards.any then
        guard (vec.length < run.length)
      else
        guard (vec.length ≤ run.length)
      let pfx := body.take startIdx
      let sfx := body.drop (startIdx + run.length)
      guard (body == pfx ++ run ++ sfx)
      some { pfx, slice := run, vec, sfx, layout := L, dead, guards }

def planAvoidsU64 (dead : List VReg) : Block VReg × Option PlanU64 → Bool
  | (b, none) => blockAvoids dead b
  | (b, some sp) =>
      instsAvoid dead sp.pfx &&
      sp.layout.dst.uses.all (fun r => !dead.contains r) &&
      (sp.layout.srcCount == 0 || sp.layout.src.uses.all (fun r => !dead.contains r)) &&
      (sp.layout.src2Count == 0 || sp.layout.src2.uses.all (fun r => !dead.contains r)) &&
      (sp.layout.src3Count == 0 || sp.layout.src3.uses.all (fun r => !dead.contains r)) &&
      instsAvoid dead sp.sfx &&
      termAvoids dead b.term

/-- Fast O(n) pre-filter: at least 2 `u64` memory operations in some block. -/
def hasCandidate (f : Func VReg) : Bool :=
  f.blocks.toList.any fun b =>
    let cnt := b.body.toList.foldl (init := 0) fun c i =>
      if (instMem64Kind? i).isSome then c + 1 else c
    2 ≤ cnt

def applyNoGuardU64 (remap : Label → Label) : Block VReg × Option PlanU64 → Block VReg
  | (b, none) => { b with term := mapTerm remap b.term }
  | (b, some sp) =>
      if sp.guards.any then { b with term := mapTerm remap b.term }
      else { b with body := (sp.pfx ++ sp.vec.map Inst.vec ++ sp.sfx).toArray,
                    term := mapTerm remap b.term }

/-- Rewrite a single function using certified 2-lane `u64` SSE2 SLP vectorization.
Supports arbitrary unguarded blocks plus at most one guarded 4-block split per pass,
preserving the exact identity clock map (`Sem.Sim Eq id`). -/
def optFunc (f : Func VReg) : Func VReg :=
  if funcHasVec f || !hasCandidate f then f
  else
    let plans := f.blocks.toList.map fun b => (b, findBlockPlanU64 b)
    if plans.all (fun p => p.2.isNone) then f
    else
      let guardIdx? : Option Nat :=
        plans.findIdx? fun p => match p.2 with | some sp => sp.guards.any | none => false
      let effPlans := (List.range plans.length).map fun i =>
        match plans[i]? with
        | none => ({ params := [], body := #[], term := .trap }, none)
        | some (b, none) => (b, none)
        | some (b, some sp) =>
            if sp.guards.any then
              if guardIdx? == some i then (b, some sp) else (b, none)
            else (b, some sp)
      let maxV := maxVRegFunc f
      let t1 : VReg := maxV + 1
      let t2 : VReg := maxV + 2
      let t3 : VReg := maxV + 3
      let t4 : VReg := maxV + 4
      let t5 : VReg := maxV + 5
      let deadBase := effPlans.flatMap fun p => match p.2 with | some sp => sp.dead | none => []
      let dead := match guardIdx? with
        | some _ => t1 :: t2 :: t3 :: t4 :: t5 :: deadBase
        | none => deadBase
      if !effPlans.all (planAvoidsU64 dead) then f
      else
        match guardIdx? with
        | none =>
            { f with blocks := (effPlans.map (applyNoGuardU64 id)).toArray }
        | some l0 =>
            let remap := shiftLabel l0
            let newBlocks : List (Block VReg) :=
              (List.range effPlans.length).flatMap fun i =>
                match effPlans[i]? with
                | none => []
                | some (b, some sp) =>
                    if i == l0 && sp.guards.any then
                      let bGuard : Block VReg :=
                        { params := b.params
                          body := (sp.pfx ++ guardInstsU64 sp.layout sp.guards t1 t2 t3 t4 t5).toArray
                          term := guardTermU64 sp.layout sp.guards t3 t5 (l0 + 1) (l0 + 2)
                          cold := b.cold }
                      let bFast : Block VReg :=
                        { params := []
                          body := (sp.vec.map Inst.vec).toArray
                          term := .jmp { target := l0 + 3 }
                          cold := b.cold }
                      let bSlow : Block VReg :=
                        { params := []
                          body := sp.slice.toArray
                          term := .jmp { target := l0 + 3 }
                          cold := true }
                      let bJoin : Block VReg :=
                        { params := []
                          body := sp.sfx.toArray
                          term := mapTerm remap b.term
                          cold := b.cold }
                      [bGuard, bFast, bSlow, bJoin]
                    else
                      [applyNoGuardU64 remap (b, some sp)]
                | some (b, none) =>
                    [applyNoGuardU64 remap (b, none)]
            { f with blocks := newBlocks.toArray }

def optProgram (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map optFunc).toArray }

end IxCC.Xv.Select.RegSimdU64
