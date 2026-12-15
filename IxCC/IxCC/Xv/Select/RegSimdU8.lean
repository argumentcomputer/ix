import IxCC.Xv.Select.Basic
import IxCC.Xv.Select.RegSimd
import IxCC.Xv.Select.RegSimdMulti

/-!
# Certified 16-Lane `u8` SSE2 SLP Vectorization (`Xv.Select.RegSimdU8`)

Certified post-selection pass on `Xv.Func VReg` vectorizing straight-line 16-byte
`u8` scalar slices into 128-bit register-resident SSE2/SSSE3 vector operations
(`movdqu`, `pxor`, `por`, `pand`, `paddb`, `psubb`, `pcmpeqb`, `pmovmskb`, `pshufd`):

1. **Multi-region & indexed 16-byte layouts (`LayoutU8`)**:
   - Pairwise-disjoint 16-byte destination rows under `dst` (`[base + idx*scale + disp]`),
   - Optional read-only contiguous byte window under `src` (`16..128` bytes, supporting
     overlapping unaligned 16-byte `movdqu` stencil loads),
   - Optional second read-only contiguous byte window under `src2` (`16..128` bytes,
     when all `src2` reads precede the first `dst` write).
2. **Zero-guard vs wraparound-safe guarded execution**:
   - Zero runtime overhead when `src` is unused or all `src` reads precede the first
     `dst` write.
   - When `dst` writes and `src` reads are interleaved, emits the 3-instruction
     `lea`/`lea`/`sub` + `cmp`/`jae` non-overlap guard dispatching to the vectorized
     fast path or the exact original scalar slice, preserving `Sem.Sim Eq id`.
3. **16-byte horizontal equality reduction (`bytesEq16`)**:
   - Recognizes read-only 16-byte `(a[0]^b[0]) | ... | (a[15]^b[15]) == 0` (or `!= 0`)
     reductions and replaces them with `vload128` + `vload128` + `pcmpeqb` + `vpmovmskb`
     + `cmp 0xffff; sete/setne` with zero runtime guard.

Every transformation is gated by small trusted symbolic validators (`validateU8Slice`
and `validateEq16Slice`) so soundness (`Xv.Select.Proof.RegSimdU8`) depends only on
the validators, never on the untrusted synthesizer.
-/

set_option autoImplicit false

namespace IxCC.Xv.Select.RegSimdU8

open IxCC.Lir (VReg Label Word)
open IxCC.Xv.Select.RegSimd
open IxCC.Xv.Select.RegSimdMulti

/-! ## 1. Fixed 16-lane row container & byte-level symbolic DAG -/

/-- Exact 16-element lane tuple backed by a fixed-size array. -/
structure Row16 (α : Type) where
  arr : Array α
  hsz : arr.size = 16

namespace Row16

def ofFn {α : Type} (f : Fin 16 → α) : Row16 α :=
  ⟨Array.ofFn f, by simp⟩

def replicate {α : Type} (x : α) : Row16 α :=
  ⟨Array.replicate 16 x, by simp⟩

def get {α : Type} (r : Row16 α) (i : Fin 16) : α :=
  r.arr[i.val]'(by rw [r.hsz]; exact i.isLt)

def set {α : Type} (r : Row16 α) (i : Fin 16) (v : α) : Row16 α :=
  ⟨r.arr.set i.val v (by rw [r.hsz]; exact i.isLt), by simp [r.hsz]⟩

def allBool (r : Row16 Bool) : Bool :=
  (List.finRange 16).all fun i => r.get i

def anyBool (r : Row16 Bool) : Bool :=
  (List.finRange 16).any fun i => r.get i

def beq {α : Type} [BEq α] (a b : Row16 α) : Bool :=
  (List.finRange 16).all fun i => a.get i == b.get i

instance {α : Type} [BEq α] : BEq (Row16 α) := ⟨Row16.beq⟩

instance {α : Type} [Inhabited α] : Inhabited (Row16 α) := ⟨Row16.replicate default⟩

end Row16

/-- Byte-lane binary operations supported by certified SSE2 16-lane vector ops. -/
inductive U8BinOp where
  | xor | or | and | add | sub | eqMask
  deriving DecidableEq, BEq, Repr, Inhabited

namespace U8BinOp

def isComm : U8BinOp → Bool
  | .sub => false
  | _ => true

def toNat : U8BinOp → Nat
  | .xor => 0 | .or => 1 | .and => 2 | .add => 3 | .sub => 4 | .eqMask => 5

def ofMnemonic? : X86.Mnemonic → Option U8BinOp
  | .xor => some .xor
  | .or => some .or
  | .and => some .and
  | .add => some .add
  | .sub => some .sub
  | _ => none

def ofVecBinOp? : X86.VecBinOp → Option U8BinOp
  | .pxor => some .xor
  | .por => some .or
  | .pand => some .and
  | .paddb => some .add
  | .psubb => some .sub
  | .pcmpeqb => some .eqMask
  | _ => none

def toVecBinOp : U8BinOp → X86.VecBinOp
  | .xor => .pxor
  | .or => .por
  | .and => .pand
  | .add => .paddb
  | .sub => .psubb
  | .eqMask => .pcmpeqb

def eval : U8BinOp → UInt8 → UInt8 → UInt8
  | .xor, a, b => a ^^^ b
  | .or, a, b => a ||| b
  | .and, a, b => a &&& b
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .eqMask, a, b => if a == b then 0xff else 0x00

end U8BinOp

/-- Hash-consed symbolic byte-lane expression node. -/
inductive LaneNodeU8 where
  | row (r : Nat) (lane : Fin 16)
  | const (v : UInt8)
  | bin (op : U8BinOp) (a b : Nat)
  deriving DecidableEq, BEq, Repr, Inhabited

abbrev LaneDagU8 := Array LaneNodeU8

namespace LaneDagU8

def intern (dag : LaneDagU8) (nd : LaneNodeU8) : Nat × LaneDagU8 :=
  match dag.findIdx? (· == nd) with
  | some id => (id, dag)
  | none => (dag.size, dag.push nd)

def mkRow (dag : LaneDagU8) (r : Nat) (lane : Fin 16) : Nat × LaneDagU8 :=
  dag.intern (.row r lane)

def mkConst (dag : LaneDagU8) (v : UInt8) : Nat × LaneDagU8 :=
  dag.intern (.const v)

/-- Construct a canonical binary byte node. Normalizes commutative operand order,
folds `eqMask x x = 0xff`, and folds `0 - (eqMask x y &&& 1) = eqMask x y` so
scalar branchless `0 - (a == b)` matches `pcmpeqb` directly. -/
def mkBin (dag : LaneDagU8) (op : U8BinOp) (a b : Nat) : Nat × LaneDagU8 :=
  let (a', b') := if op.isComm && b < a then (b, a) else (a, b)
  match op with
  | .eqMask =>
      if a' == b' then dag.mkConst 0xff
      else dag.intern (.bin .eqMask a' b')
  | .sub =>
      match dag[a']?, dag[b']? with
      | some (.const 0), some (.bin .and x y) =>
          match dag[x]?, dag[y]? with
          | some (.bin .eqMask p q), some (.const 1) =>
              if p == q then dag.mkConst 0xff
              else dag.intern (.bin .eqMask (min p q) (max p q))
          | some (.const 1), some (.bin .eqMask p q) =>
              if p == q then dag.mkConst 0xff
              else dag.intern (.bin .eqMask (min p q) (max p q))
          | _, _ => dag.intern (.bin .sub a' b')
      | _, _ => dag.intern (.bin .sub a' b')
  | _ => dag.intern (.bin op a' b')

end LaneDagU8

/-- Pack a byte `c` four times into a 32-bit word `0x01010101 * c`. -/
def splat4Word (c : UInt8) : Word :=
  let b : Word := c.toUInt64
  b ||| (b <<< 8) ||| (b <<< 16) ||| (b <<< 24)

/-- Decode a 32-bit constant word if all 4 bytes are equal. -/
def unsplat4Byte? (w : Word) : Option UInt8 :=
  let b := w.toUInt8
  if X86.Width.w32.truncate w == splat4Word b then some b else none

/-! ## 2. 16-byte multi-region layout (`LayoutU8`) -/

/-- Multi-region 16-byte layout:
- `dst` / `dstRows`: pairwise-disjoint 16-byte destination rows (empty for read-only `bytesEq16`);
- `src` / `srcDisp0` / `srcCount`: optional contiguous byte window (`16..128` bytes);
- `src2` / `src2Disp0` / `src2Count`: optional second contiguous byte window (`16..128` bytes),
  valid when all reads of `src2` precede the first write to `dst`. -/
structure LayoutU8 where
  dst : AddrPrefix
  dstRows : Array Int32
  src : AddrPrefix
  srcDisp0 : Int32
  srcCount : Nat
  src2 : AddrPrefix
  src2Disp0 : Int32
  src2Count : Nat
  deriving DecidableEq, BEq, Repr, Inhabited

namespace LayoutU8

def dstSpan (L : LayoutU8) : Nat :=
  match L.dstRows[0]?, L.dstRows[L.dstRows.size - 1]? with
  | some d0, some dLast => (dLast.toInt - d0.toInt).toNat + 16
  | _, _ => 0

def srcSpan (L : LayoutU8) : Nat := L.srcCount

def dstDisp0 (L : LayoutU8) : Int32 := L.dstRows.getD 0 0

def ok (L : LayoutU8) : Bool :=
  if L.dstRows.isEmpty then
    L.srcCount == 16 &&
    L.src2Count == 16 &&
    decide (L.srcDisp0.toInt + 16 ≤ 2147483647) &&
    decide (L.src2Disp0.toInt + 16 ≤ 2147483647)
  else
    rowOffsOk L.dstRows &&
    decide (0 < L.dstSpan) &&
    decide (L.dstDisp0.toInt + L.dstSpan - 1 ≤ 2147483647) &&
    (L.srcCount == 0 ||
      (decide (16 ≤ L.srcCount) &&
       decide (L.srcCount ≤ 128) &&
       decide (L.srcDisp0.toInt + L.srcCount ≤ 2147483647) &&
       decide (L.dstSpan + L.srcSpan < 2147483648))) &&
    (L.src2Count == 0 ||
      (decide (16 ≤ L.src2Count) &&
       decide (L.src2Count ≤ 128) &&
       decide (L.src2Disp0.toInt + L.src2Count ≤ 2147483647)))

def lookupDstLane (L : LayoutU8) (am : Amode VReg) : Option (Nat × Fin 16) :=
  if am.base != L.dst.base || am.index != L.dst.index then none
  else
    let rec go : Nat → Option (Nat × Fin 16)
      | 0 => none
      | n + 1 =>
          let r := L.dstRows.size - (n + 1)
          match L.dstRows[r]? with
          | none => go n
          | some off =>
              let d := am.disp.toInt - off.toInt
              if h : 0 ≤ d ∧ d < 16 then
                some (r, ⟨d.toNat, by omega⟩)
              else go n
    go L.dstRows.size

def lookupDstRow (L : LayoutU8) (am : Amode VReg) : Option Nat :=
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

def lookupSrcByte (L : LayoutU8) (am : Amode VReg) : Option Nat :=
  if L.srcCount == 0 || am.base != L.src.base || am.index != L.src.index then none
  else
    let d := am.disp.toInt - L.srcDisp0.toInt
    if decide (0 ≤ d) then
      let k := d.toNat
      if k < L.srcCount then some k else none
    else none

def lookupSrcRow (L : LayoutU8) (am : Amode VReg) : Option Nat :=
  match L.lookupSrcByte am with
  | some k => if k + 16 ≤ L.srcCount then some k else none
  | none => none

def lookupSrc2Byte (L : LayoutU8) (am : Amode VReg) : Option Nat :=
  if L.src2Count == 0 || am.base != L.src2.base || am.index != L.src2.index then none
  else
    let d := am.disp.toInt - L.src2Disp0.toInt
    if decide (0 ≤ d) then
      let k := d.toNat
      if k < L.src2Count then some k else none
    else none

def lookupSrc2Row (L : LayoutU8) (am : Amode VReg) : Option Nat :=
  match L.lookupSrc2Byte am with
  | some k => if k + 16 ≤ L.src2Count then some k else none
  | none => none

def dstRowAmode (L : LayoutU8) (off : Int32) : Amode VReg :=
  L.dst.amode off

def srcRowAmode (L : LayoutU8) (k : Nat) : Amode VReg :=
  L.src.amode (Int32.ofInt (L.srcDisp0.toInt + k))

def src2RowAmode (L : LayoutU8) (k : Nat) : Amode VReg :=
  L.src2.amode (Int32.ofInt (L.src2Disp0.toInt + k))

def guardDstEndAmode (L : LayoutU8) : Amode VReg :=
  L.dst.amode (Int32.ofInt (L.dstDisp0.toInt + L.dstSpan - 1))

def guardSrcStartAmode (L : LayoutU8) : Amode VReg :=
  L.src.amode L.srcDisp0

end LayoutU8

/-! ## 3. Trusted symbolic scalar & vector execution -/

/-- Initialize the shared byte DAG:
- destination byte leaves `(r, lane)` for `r < numDst`, `lane : Fin 16`;
- `src` byte leaves `(numDst + k, 0)` for `k < srcCount`;
- `src2` byte leaves `(numDst + srcCount + k, 0)` for `k < src2Count`. -/
def initDagU8 (numDst srcCount src2Count : Nat) :
    LaneDagU8 × Array (Row16 Nat) × Array Nat × Array Nat :=
  let (dag0, dstRows) :=
    (List.range numDst).foldl (init := ((#[] : LaneDagU8), (#[] : Array (Row16 Nat)))) fun (dag, rows) r =>
      let (dag', ids) :=
        (List.finRange 16).foldl (init := (dag, (#[] : Array Nat))) fun (d, acc) i =>
          let (nid, d') := LaneDagU8.mkRow d r i
          (d', acc.push nid)
      let row : Row16 Nat := Row16.ofFn fun i => ids.getD i.val 0
      (dag', rows.push row)
  let (dag1, srcNodes) :=
    (List.range srcCount).foldl (init := (dag0, (#[] : Array Nat))) fun (dag, sn) k =>
      let (nid, dag') := LaneDagU8.mkRow dag (numDst + k) ⟨0, by decide⟩
      (dag', sn.push nid)
  let (dag2, src2Nodes) :=
    (List.range src2Count).foldl (init := (dag1, (#[] : Array Nat))) fun (dag, sn) k =>
      let (nid, dag') := LaneDagU8.mkRow dag (numDst + srcCount + k) ⟨0, by decide⟩
      (dag', sn.push nid)
  (dag2, dstRows, srcNodes, src2Nodes)

/-- Register map tracking `(byteDagId, isZeroExtendedU8)` per virtual register. -/
abbrev SymRegsU8 := List (VReg × Nat × Bool)

def SymRegsU8.get? (regs : SymRegsU8) (r : VReg) : Option (Nat × Bool) :=
  match regs.find? (·.1 == r) with
  | some (_, id, isU8) => some (id, isU8)
  | none => none

def SymRegsU8.set (regs : SymRegsU8) (r : VReg) (id : Nat) (isU8 : Bool) : SymRegsU8 :=
  (r, id, isU8) :: regs.filter (·.1 != r)

def getRow16Mem? (mem : Array (Row16 Nat)) (r : Nat) (lane : Fin 16) : Option Nat :=
  (mem[r]?).map (·.get lane)

def setRow16Mem (mem : Array (Row16 Nat)) (r : Nat) (lane : Fin 16) (v : Nat) : Array (Row16 Nat) :=
  match mem[r]? with
  | some row => mem.set! r (row.set lane v)
  | none => mem

def markMask16 (mask : Array (Row16 Bool)) (r : Nat) (lane : Fin 16) : Array (Row16 Bool) :=
  match mask[r]? with
  | some row => mask.set! r (row.set lane true)
  | none => mask

structure SymScalarU8 where
  dag : LaneDagU8
  regs : SymRegsU8
  dstMem : Array (Row16 Nat)
  srcNodes : Array Nat
  src2Nodes : Array Nat
  dstReadMask : Array (Row16 Bool)
  dstWriteMask : Array (Row16 Bool)
  srcReadMask : Array Bool
  src2ReadMask : Array Bool
  seenDstWrite : Bool
  srcReadAfterDstWrite : Bool
  src2ReadAfterDstWrite : Bool

def symReadMem8 (L : LayoutU8) (st : SymScalarU8) (am : Amode VReg) :
    Option (Nat × SymScalarU8) :=
  match L.lookupDstLane am with
  | some (r, lane) => do
      let id ← getRow16Mem? st.dstMem r lane
      some (id, { st with dstReadMask := markMask16 st.dstReadMask r lane })
  | none =>
      match L.lookupSrcByte am with
      | some k => do
          let id ← st.srcNodes[k]?
          some (id, { st with
            srcReadMask := st.srcReadMask.set! k true
            srcReadAfterDstWrite := st.srcReadAfterDstWrite || st.seenDstWrite })
      | none =>
          match L.lookupSrc2Byte am with
          | some k => do
              let id ← st.src2Nodes[k]?
              some (id, { st with
                src2ReadMask := st.src2ReadMask.set! k true
                src2ReadAfterDstWrite := st.src2ReadAfterDstWrite || st.seenDstWrite })
          | none => none

/-- Certified x86 row constants used by scalar `u8` instructions and splats. -/
def movzx8Row : X86.Op := { mn := .movzx, w := .w32, form := .RM, src := .w8 }
def mov8StoreR : X86.Op := { mn := .mov, w := .w8, form := .MR, src := .w8 }
def mov8StoreI : X86.Op := { mn := .mov, w := .w8, form := .MI, src := .w8 }
def mov32OI : X86.Op := { mn := .mov, w := .w32, form := .OI, src := .w32 }
def mov32MI : X86.Op := { mn := .mov, w := .w32, form := .MI, src := .w32 }
def mov32RM : X86.Op := { mn := .mov, w := .w32, form := .RM, src := .w32 }
def mov32MR : X86.Op := { mn := .mov, w := .w32, form := .MR, src := .w32 }

/-- Symbolically execute one scalar `u8`/narrowed-`u32` instruction against `L`. -/
def symStepScalarU8 (L : LayoutU8) (st : SymScalarU8) :
    Inst VReg → Option SymScalarU8
  | .zero dst =>
      let (id, dag) := st.dag.mkConst 0
      some { st with dag, regs := st.regs.set dst id true }
  | .move dst src => do
      let (id, isU8) ← st.regs.get? src
      some { st with regs := st.regs.set dst id isU8 }
  | .op o [dst] [.r src] =>
      if o == movzx8Row then do
        let (id, _) ← st.regs.get? src
        some { st with regs := st.regs.set dst id true }
      else if o == mov32RM || o == mov32MR then do
        let (id, isU8) ← st.regs.get? src
        some { st with regs := st.regs.set dst id isU8 }
      else none
  | .op o [dst] [.i c] =>
      if o == mov32OI || o == mov32MI then
        let (id, dag) := st.dag.mkConst c.toUInt8
        some { st with dag, regs := st.regs.set dst id (decide (c.toNat < 256)) }
      else none
  | .op o [dst] [.m am] =>
      if o == movzx8Row then do
        let (id, st1) ← symReadMem8 L st am
        some { st1 with regs := st1.regs.set dst id true }
      else none
  | .op o [] [.m am, .r src] =>
      if o == mov8StoreR then do
        let (r, lane) ← L.lookupDstLane am
        let (id, _) ← st.regs.get? src
        some { st with
          dstMem := setRow16Mem st.dstMem r lane id
          dstWriteMask := markMask16 st.dstWriteMask r lane
          seenDstWrite := true }
      else none
  | .op o [] [.m am, .i c] =>
      if o == mov8StoreI then do
        let (r, lane) ← L.lookupDstLane am
        let (id, dag) := st.dag.mkConst c.toUInt8
        some { st with
          dag
          dstMem := setRow16Mem st.dstMem r lane id
          dstWriteMask := markMask16 st.dstWriteMask r lane
          seenDstWrite := true }
      else none
  | .op o [dst] [.r a, .r b] =>
      if o.w == .w32 && o.src == .w32 && o.form == .MR then do
        let bop ← U8BinOp.ofMnemonic? o.mn
        let (ia, u8a) ← st.regs.get? a
        let (ib, u8b) ← st.regs.get? b
        let (id, dag) := st.dag.mkBin bop ia ib
        let isU8 := (bop == .xor || bop == .or || bop == .and) && u8a && u8b
        some { st with dag, regs := st.regs.set dst id isU8 }
      else none
  | .op o [dst] [.r a, .i c] =>
      if o.w == .w32 && o.src == .w32 && (o.form == .MI8 || o.form == .MI) then do
        let bop ← U8BinOp.ofMnemonic? o.mn
        let (ia, u8a) ← st.regs.get? a
        let (ic, dag1) := st.dag.mkConst c.toUInt8
        let (id, dag2) := dag1.mkBin bop ia ic
        let cSmall := decide (c.toNat < 256)
        let isU8 := (bop == .and && cSmall) || ((bop == .xor || bop == .or) && u8a && cSmall)
        some { st with dag := dag2, regs := st.regs.set dst id isU8 }
      else none
  | .fused p [.r a, .r b] c [dst] [] =>
      if (p == row .cmp .w8 .MR || p == row .cmp .w32 .MR) && c == X86.Op.setccM .eq then do
        let (ia, u8a) ← st.regs.get? a
        let (ib, u8b) ← st.regs.get? b
        guard (p == row .cmp .w8 .MR || (u8a && u8b))
        let (ieq, dag1) := st.dag.mkBin .eqMask ia ib
        let (i1, dag2) := dag1.mkConst 1
        let (id, dag3) := dag2.mkBin .and ieq i1
        some { st with dag := dag3, regs := st.regs.set dst id true }
      else none
  | _ => none

def symExecScalarU8 (L : LayoutU8) (slice : List (Inst VReg)) : Option SymScalarU8 :=
  let (dag0, dstRows0, srcNodes0, src2Nodes0) := initDagU8 L.dstRows.size L.srcCount L.src2Count
  let falses := Array.replicate L.dstRows.size (Row16.replicate false)
  let init : SymScalarU8 :=
    { dag := dag0, regs := [], dstMem := dstRows0, srcNodes := srcNodes0, src2Nodes := src2Nodes0
      dstReadMask := falses, dstWriteMask := falses
      srcReadMask := Array.replicate L.srcCount false
      src2ReadMask := Array.replicate L.src2Count false
      seenDstWrite := false, srcReadAfterDstWrite := false, src2ReadAfterDstWrite := false }
  slice.foldlM (symStepScalarU8 L) init

/-! ### Symbolic 16-lane vector execution (`SymVecU8`) -/

def symXmm16Get (xs : Array (Option (Row16 Nat))) (r : X86.XMM) : Option (Row16 Nat) :=
  (xs[X86.xmmIndex r]?).join

def symXmm16Set (xs : Array (Option (Row16 Nat))) (r : X86.XMM) (v : Row16 Nat) :
    Array (Option (Row16 Nat)) :=
  xs.set! (X86.xmmIndex r) (some v)

structure SymVecU8 where
  dag : LaneDagU8
  xmms : Array (Option (Row16 Nat))
  splatGprs : List (VReg × UInt8)
  dstMem : Array (Row16 Nat)
  srcNodes : Array Nat
  src2Nodes : Array Nat
  dstReadRows : Array Bool
  dstWriteRows : Array Bool
  srcReadMask : Array Bool
  src2ReadMask : Array Bool
  seenDstStore : Bool
  srcLoadAfterDstStore : Bool
  src2LoadAfterDstStore : Bool

def markRange16 (arr : Array Bool) (k : Nat) : Array Bool :=
  (List.range 16).foldl (init := arr) fun a i => a.set! (k + i) true

def readNodes16? (nodes : Array Nat) (k : Nat) : Option (Row16 Nat) :=
  if h : k + 16 ≤ nodes.size then
    some (Row16.ofFn fun i => nodes[k + i.val]'(by omega))
  else none

def applyBinRow16 (dag : LaneDagU8) (bop : U8BinOp) (a b : Row16 Nat) :
    Row16 Nat × LaneDagU8 :=
  let (d', arr) :=
    (List.finRange 16).foldl (init := (dag, #[])) fun (d, acc) i =>
      let (nid, d1) := d.mkBin bop (a.get i) (b.get i)
      (d1, acc.push nid)
  (Row16.ofFn fun i => arr.getD i.val 0, d')

def symStepVecU8 (L : LayoutU8) (dead : List VReg) (st : SymVecU8) :
    Inst VReg → Option SymVecU8
  | .op o [t] [.i w] => do
      guard (o == mov32OI)
      guard (dead.contains t)
      guard (!L.dst.uses.contains t && (L.srcCount == 0 || !L.src.uses.contains t) &&
             (L.src2Count == 0 || !L.src2.uses.contains t))
      let b ← unsplat4Byte? w
      some { st with splatGprs := (t, b) :: st.splatGprs.filter (·.1 != t) }
  | .vec (.vmovdFromGpr dst t) => do
      let (_, b) ← st.splatGprs.find? (·.1 == t)
      let (ib, dag1) := st.dag.mkConst b
      let (iz, dag2) := dag1.mkConst 0
      let row := Row16.ofFn fun i => if i.val < 4 then ib else iz
      some { st with dag := dag2, xmms := symXmm16Set st.xmms dst row }
  | .vec (.vpshufd dst src imm) => do
      guard (imm == 0)
      let a ← symXmm16Get st.xmms src
      let row := Row16.ofFn fun i => a.get ⟨i.val % 4, by omega⟩
      some { st with xmms := symXmm16Set st.xmms dst row }
  | .vec (.vload128 dst src) =>
      match L.lookupDstRow src with
      | some r => do
          let row ← st.dstMem[r]?
          some { st with
            xmms := symXmm16Set st.xmms dst row
            dstReadRows := st.dstReadRows.set! r true }
      | none =>
          match L.lookupSrcRow src with
          | some k => do
              let row ← readNodes16? st.srcNodes k
              some { st with
                xmms := symXmm16Set st.xmms dst row
                srcReadMask := markRange16 st.srcReadMask k
                srcLoadAfterDstStore := st.srcLoadAfterDstStore || st.seenDstStore }
          | none =>
              match L.lookupSrc2Row src with
              | some k => do
                  let row ← readNodes16? st.src2Nodes k
                  some { st with
                    xmms := symXmm16Set st.xmms dst row
                    src2ReadMask := markRange16 st.src2ReadMask k
                    src2LoadAfterDstStore := st.src2LoadAfterDstStore || st.seenDstStore }
              | none => none
  | .vec (.vstore128 dst src) => do
      guard (!dst.hitsProtectedCtx 16)
      let r ← L.lookupDstRow dst
      let row ← symXmm16Get st.xmms src
      some { st with
        dstMem := st.dstMem.set! r row
        dstWriteRows := st.dstWriteRows.set! r true
        seenDstStore := true }
  | .vec (.vmov dst src) => do
      let row ← symXmm16Get st.xmms src
      some { st with xmms := symXmm16Set st.xmms dst row }
  | .vec (.vzero dst) =>
      let (z, dag) := st.dag.mkConst 0
      some { st with dag, xmms := symXmm16Set st.xmms dst (Row16.replicate z) }
  | .vec (.vbin op dst src) => do
      let bop ← U8BinOp.ofVecBinOp? op
      let a ← symXmm16Get st.xmms dst
      let b ← symXmm16Get st.xmms src
      let (res, dag') := applyBinRow16 st.dag bop a b
      some { st with dag := dag', xmms := symXmm16Set st.xmms dst res }
  | _ => none

def symExecVecU8 (L : LayoutU8) (dead : List VReg) (dag0 : LaneDagU8)
    (dstRows0 : Array (Row16 Nat)) (srcNodes0 src2Nodes0 : Array Nat)
    (vec : List (Inst VReg)) : Option SymVecU8 :=
  let init : SymVecU8 :=
    { dag := dag0
      xmms := Array.replicate 16 none
      splatGprs := []
      dstMem := dstRows0
      srcNodes := srcNodes0
      src2Nodes := src2Nodes0
      dstReadRows := Array.replicate L.dstRows.size false
      dstWriteRows := Array.replicate L.dstRows.size false
      srcReadMask := Array.replicate L.srcCount false
      src2ReadMask := Array.replicate L.src2Count false
      seenDstStore := false
      srcLoadAfterDstStore := false
      src2LoadAfterDstStore := false }
  vec.foldlM (symStepVecU8 L dead) init

/-- **Trusted symbolic equivalence validator for 16-lane `u8` memory SLP**:
returns `some needsGuard` when replacing `slice` with `vec` preserves exact final
memory and all non-`dead` registers on every non-stuck execution of `slice`
(unconditionally if `needsGuard = false`, or whenever `dst` and `src` spans are
byte-disjoint if `needsGuard = true`). -/
def validateU8Slice (L : LayoutU8) (slice vec : List (Inst VReg)) (dead : List VReg) :
    Option Bool := do
  guard L.ok
  guard (!L.dstRows.isEmpty)
  guard (L.dst.safe slice dead)
  guard (L.srcCount == 0 || L.src.safe slice dead)
  guard (L.src2Count == 0 || L.src2.safe slice dead)
  guard (defsInDead slice dead)
  guard (defsInDead vec dead)
  guard (!slice.isEmpty)
  let (_, dstRows0, srcNodes0, src2Nodes0) := initDagU8 L.dstRows.size L.srcCount L.src2Count
  let sc ← symExecScalarU8 L slice
  let vc ← symExecVecU8 L dead sc.dag dstRows0 srcNodes0 src2Nodes0 vec
  -- At least one access to each active region (ensures prefixes are defined)
  let dstUsed := (List.range L.dstRows.size).any fun r =>
    (sc.dstReadMask.getD r (Row16.replicate false)).anyBool ||
    (sc.dstWriteMask.getD r (Row16.replicate false)).anyBool
  guard dstUsed
  let srcUsed := (List.range L.srcCount).any fun k => sc.srcReadMask.getD k false
  guard (L.srcCount == 0 || srcUsed)
  let src2Used := (List.range L.src2Count).any fun k => sc.src2ReadMask.getD k false
  guard (L.src2Count == 0 || src2Used)
  -- `src2` must never be read after a `dst` write (only `src` may use the runtime guard)
  guard (L.src2Count == 0 || (!sc.src2ReadAfterDstWrite && !vc.src2LoadAfterDstStore))
  -- Verify `dst` row permissions and exact 16-byte final values
  let dstOk := (List.range L.dstRows.size).all fun r =>
    let rOk := !vc.dstReadRows.getD r false || (sc.dstReadMask.getD r (Row16.replicate false)).allBool
    let wOk := !vc.dstWriteRows.getD r false || (sc.dstWriteMask.getD r (Row16.replicate false)).allBool
    let mOk :=
      match sc.dstMem[r]?, vc.dstMem[r]? with
      | some sr, some vr => sr == vr
      | _, _ => false
    rOk && wOk && mOk
  guard dstOk
  -- Verify every `src` / `src2` byte read by a vector load was read by the scalar slice
  let srcOk := (List.range L.srcCount).all fun k =>
    !vc.srcReadMask.getD k false || sc.srcReadMask.getD k false
  guard srcOk
  let src2Ok := (List.range L.src2Count).all fun k =>
    !vc.src2ReadMask.getD k false || sc.src2ReadMask.getD k false
  guard src2Ok
  let needsGuard := L.srcCount != 0 && (sc.srcReadAfterDstWrite || vc.srcLoadAfterDstStore)
  some needsGuard

/-! ### Trusted validator for 16-byte horizontal equality (`bytesEq16`) -/

/-- Flatten a `.bin .or` tree in `dag` into its leaf node IDs. -/
def collectOrLeaves (dag : LaneDagU8) : Nat → Nat → List Nat
  | 0, id => [id]
  | fuel + 1, id =>
      match dag[id]? with
      | some (.bin .or a b) => collectOrLeaves dag fuel a ++ collectOrLeaves dag fuel b
      | _ => [id]

/-- Check if `nid` is `xor(src[i], src2[i])` (in either order) for `i < 16` in a `dstRows = #[]`,
`srcCount = 16`, `src2Count = 16` DAG (where `src[i]` has ID `i` and `src2[i]` has ID `16 + i`). -/
def xorPairIdx? (dag : LaneDagU8) (nid : Nat) : Option Nat :=
  match dag[nid]? with
  | some (.bin .xor a b) =>
      if a < 16 && b == 16 + a then some a
      else if b < 16 && a == 16 + b then some b
      else none
  | _ => none

/-- True iff `accId` is an OR-tree whose leaves are exclusively `xor(src[i], src2[i])`
covering all 16 byte indices `0..15`. -/
def isXorOrAll16 (dag : LaneDagU8) (accId : Nat) : Bool :=
  let leaves := collectOrLeaves dag (dag.size + 1) accId
  let idxs := leaves.filterMap (xorPairIdx? dag)
  idxs.length == leaves.length &&
  (List.range 16).all fun i => idxs.contains i

/-- Canonical 5-instruction SSE2 `bytesEq16` replacement sequence. -/
def eq16VecSeq (L : LayoutU8) (tmp res : VReg) (cond : X86.Condition) : List (Inst VReg) :=
  [ .vec (.vload128 .xmm0 (L.src.amode L.srcDisp0)),
    .vec (.vload128 .xmm1 (L.src2.amode L.src2Disp0)),
    .vec (.vbin .pcmpeqb .xmm0 .xmm1),
    .vec (.vpmovmskb tmp .xmm0),
    .fused (row .cmp .w32 .MI) [.r tmp, .i 0xffff] (X86.Op.setccM cond) [res] [] ]

/-- Match a fused zero-comparison instruction (`test acc, acc` or `cmp acc, 0` with `sete`/`setne`).
Returns `(acc, res, cond, needsU8)`. -/
def matchZeroTest? : Inst VReg → Option (VReg × VReg × X86.Condition × Bool)
  | .fused p [.r acc, .i c0] c [res] [] =>
      if c0 == 0 && (c == X86.Op.setccM .eq || c == X86.Op.setccM .ne) then
        let cond := if c == X86.Op.setccM .eq then .eq else .ne
        if p == row .cmp .w8 .MI then some (acc, res, cond, false)
        else if p == row .cmp .w32 .MI8 || p == row .cmp .w32 .MI then some (acc, res, cond, true)
        else none
      else none
  | .fused p [.r acc, .r acc'] c [res] [] =>
      if acc == acc' && (c == X86.Op.setccM .eq || c == X86.Op.setccM .ne) then
        let cond := if c == X86.Op.setccM .eq then .eq else .ne
        if p == row .test .w8 .MR then some (acc, res, cond, false)
        else if p == row .test .w32 .MR then some (acc, res, cond, true)
        else none
      else none
  | _ => none

/-- **Trusted validator for read-only 16-byte equality (`bytesEq16`)**.
Checks that `slice` computes `(src[0..15] == src2[0..15])` (or `!=`) via OR-of-XORs
with zero memory writes and that `vec` is the matching 5-instruction `pcmpeqb`+`pmovmskb` sequence. -/
def validateEq16Slice (L : LayoutU8) (slice vec : List (Inst VReg)) (dead : List VReg) : Bool :=
  if !L.ok || !L.dstRows.isEmpty then false
  else if !L.src.safe slice dead || !L.src2.safe slice dead then false
  else
    match slice.reverse with
    | lastInst :: revBody =>
        match matchZeroTest? lastInst with
        | none => false
        | some (acc, res, cond, needsU8) =>
            let body := revBody.reverse
            if !defsInDead body dead || dead.contains res then false
            else
              match symExecScalarU8 L body with
              | none => false
              | some sc =>
                  if sc.seenDstWrite then false
                  else if !((List.range 16).all fun k => sc.srcReadMask.getD k false) then false
                  else if !((List.range 16).all fun k => sc.src2ReadMask.getD k false) then false
                  else
                    match sc.regs.get? acc with
                    | some (accId, isU8) =>
                        if (needsU8 && !isU8) || !isXorOrAll16 sc.dag accId then false
                        else
                          match vec with
                          | [_, _, _, .vec (.vpmovmskb tmp .xmm0), _] =>
                              dead.contains tmp && tmp != res &&
                              !L.src.uses.contains tmp && !L.src2.uses.contains tmp &&
                              vec == eq16VecSeq L tmp res cond
                          | _ => false
                    | none => false
    | [] => false

/-! ## 4. Untrusted 16-lane `u8` SLP synthesizer & layout inference -/

inductive VNodeU8 where
  | vloadDst (r : Nat)
  | vloadSrc (k : Nat)
  | vloadSrc2 (k : Nat)
  | vzero
  | vones
  | vsplat (b : UInt8)
  | vbin (op : U8BinOp) (a b : Nat)
  deriving DecidableEq, Repr, Inhabited

structure BuildStateU8 where
  vnodes : Array (VNodeU8 × Row16 Nat)
  byExact : List (Row16 Nat × Nat)

def BuildStateU8.addNode (st : BuildStateU8) (vn : VNodeU8) (lanes : Row16 Nat) :
    Nat × BuildStateU8 :=
  let id := st.vnodes.size
  (id, { vnodes := st.vnodes.push (vn, lanes)
         byExact := (lanes, id) :: st.byExact })

def computeShapeHashesU8 (numDst srcCount : Nat) (dag : LaneDagU8) : Array UInt64 :=
  dag.toList.foldl (init := #[]) fun hs nd =>
    let mix (a b : UInt64) : UInt64 := (a * 0x9e3779b97f4a7c15) ^^^ (b + 0x517cc1b727220a95)
    let h := match nd with
      | .row r _ =>
          let tag := if r < numDst then r else if r < numDst + srcCount then numDst else numDst + 1
          mix 1 (UInt64.ofNat tag)
      | .const v => mix 2 v.toUInt64
      | .bin op a b =>
          let ha := hs.getD a 0
          let hb := hs.getD b 0
          let (lo, hi) := if op.isComm && hb < ha then (hb, ha) else (ha, hb)
          mix (mix 3 (UInt64.ofNat op.toNat)) (mix lo hi)
    hs.push h

def allConstU8? (dag : LaneDagU8) (target : Row16 Nat) : Option UInt8 :=
  match dag[target.get ⟨0, by decide⟩]? with
  | some (.const b) =>
      if (List.finRange 16).all fun i => dag[target.get i]? == some (.const b) then some b else none
  | _ => none

def allDstRow? (numDst : Nat) (dag : LaneDagU8) (dstReadMask : Array (Row16 Bool))
    (target : Row16 Nat) : Option Nat :=
  match dag[target.get ⟨0, by decide⟩]? with
  | some (.row r0 ⟨0, _⟩) =>
      if r0 < numDst &&
         (dstReadMask.getD r0 (Row16.replicate false)).allBool &&
         (List.finRange 16).all (fun i => dag[target.get i]? == some (.row r0 i)) then
        some r0
      else none
  | _ => none

def allSrcRow? (numDst srcCount : Nat) (dag : LaneDagU8) (srcReadMask : Array Bool)
    (target : Row16 Nat) : Option Nat :=
  match dag[target.get ⟨0, by decide⟩]? with
  | some (.row r0 ⟨0, _⟩) =>
      if numDst ≤ r0 && r0 + 16 ≤ numDst + srcCount then
        let k0 := r0 - numDst
        if (List.finRange 16).all fun i =>
             dag[target.get i]? == some (.row (r0 + i.val) ⟨0, by decide⟩) &&
             srcReadMask.getD (k0 + i.val) false then
          some k0
        else none
      else none
  | _ => none

def allSrc2Row? (numDst srcCount src2Count : Nat) (dag : LaneDagU8) (src2ReadMask : Array Bool)
    (target : Row16 Nat) : Option Nat :=
  let base2 := numDst + srcCount
  match dag[target.get ⟨0, by decide⟩]? with
  | some (.row r0 ⟨0, _⟩) =>
      if base2 ≤ r0 && r0 + 16 ≤ base2 + src2Count then
        let k0 := r0 - base2
        if (List.finRange 16).all fun i =>
             dag[target.get i]? == some (.row (r0 + i.val) ⟨0, by decide⟩) &&
             src2ReadMask.getD (k0 + i.val) false then
          some k0
        else none
      else none
  | _ => none

def allBinU8? (dag : LaneDagU8) (hs : Array UInt64) (target : Row16 Nat) :
    Option (U8BinOp × Row16 Nat × Row16 Nat) := Id.run do
  match dag[target.get ⟨0, by decide⟩]? with
  | some (.bin op0 a0 b0) =>
      let mut ok := true
      let mut lhsArr : Array Nat := Array.replicate 16 0
      let mut rhsArr : Array Nat := Array.replicate 16 0
      let h0a := hs.getD a0 0
      let h0b := hs.getD b0 0
      for i in List.finRange 16 do
        match dag[target.get i]? with
        | some (.bin op ai bi) =>
            if op != op0 then ok := false
            else if op0.isComm && hs.getD ai 0 == h0b && hs.getD bi 0 == h0a && h0a != h0b then
              lhsArr := lhsArr.set! i.val bi
              rhsArr := rhsArr.set! i.val ai
            else
              lhsArr := lhsArr.set! i.val ai
              rhsArr := rhsArr.set! i.val bi
        | _ => ok := false
      if ok then
        return some (op0, Row16.ofFn fun i => lhsArr.getD i.val 0, Row16.ofFn fun i => rhsArr.getD i.val 0)
      else return none
  | _ => return none

def buildVecU8 (numDst srcCount src2Count : Nat) (dag : LaneDagU8) (hs : Array UInt64)
    (dstReadMask : Array (Row16 Bool)) (srcReadMask src2ReadMask : Array Bool) :
    Nat → Row16 Nat → BuildStateU8 → Option (Nat × BuildStateU8)
  | 0, _, _ => none
  | fuel + 1, target, st =>
      match st.byExact.find? (·.1 == target) with
      | some (_, id) => some (id, st)
      | none =>
      match allDstRow? numDst dag dstReadMask target with
      | some r0 => some (st.addNode (.vloadDst r0) target)
      | none =>
      match allSrcRow? numDst srcCount dag srcReadMask target with
      | some k0 => some (st.addNode (.vloadSrc k0) target)
      | none =>
      match allSrc2Row? numDst srcCount src2Count dag src2ReadMask target with
      | some k0 => some (st.addNode (.vloadSrc2 k0) target)
      | none =>
      match allConstU8? dag target with
      | some 0 => some (st.addNode .vzero target)
      | some 0xff => some (st.addNode .vones target)
      | some c => some (st.addNode (.vsplat c) target)
      | none =>
      match allBinU8? dag hs target with
      | some (op, lhs, rhs) => do
          let (la, st1) ← buildVecU8 numDst srcCount src2Count dag hs dstReadMask srcReadMask src2ReadMask fuel lhs st
          let (lb, st2) ← buildVecU8 numDst srcCount src2Count dag hs dstReadMask srcReadMask src2ReadMask fuel rhs st1
          some (st2.addNode (.vbin op la lb) target)
      | none => none

private def xmmPoolU8 : List X86.XMM :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
   .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14]

private def takeFreeU8 : List X86.XMM → Option (X86.XMM × List X86.XMM)
  | [] => none
  | r :: rs => some (r, rs)

def emitVNodesU8 (L : LayoutU8) (vnodes : Array (VNodeU8 × Row16 Nat))
    (stores : List (Nat × Nat)) (nextFreshVReg : VReg) : Option (List (Inst VReg) × List VReg) := do
  let n := vnodes.size
  let mut lastUse : Array Nat := Array.replicate n 0
  for idx in List.range n do
    match vnodes[idx]? with
    | some (.vbin _ a b, _) =>
        lastUse := lastUse.set! a (max (lastUse.getD a 0) idx)
        lastUse := lastUse.set! b (max (lastUse.getD b 0) idx)
    | _ => pure ()
  for (_, nid) in stores do
    lastUse := lastUse.set! nid (n + 1)
  let mut regOf : Array (Option X86.XMM) := Array.replicate n none
  let mut free : List X86.XMM := xmmPoolU8
  let mut out : Array (Inst VReg) := #[]
  let mut nextTmp : VReg := nextFreshVReg
  let mut usedTmps : List VReg := []
  let freeIfDead (nid : Nat) (keep : X86.XMM) (rOf : Array (Option X86.XMM)) (fl : List X86.XMM)
      (idx : Nat) : List X86.XMM :=
    if lastUse.getD nid 0 == idx then
      match rOf.getD nid none with
      | some rx => if rx != keep && !fl.contains rx then rx :: fl else fl
      | none => fl
    else fl
  for idx in List.range n do
    let some (vn, _) := vnodes[idx]? | none
    match vn with
    | .vloadDst r =>
        let some off := L.dstRows[r]? | none
        let (dst, f') ← takeFreeU8 free
        free := f'
        regOf := regOf.set! idx (some dst)
        out := out.push (.vec (.vload128 dst (L.dstRowAmode off)))
    | .vloadSrc k =>
        let (dst, f') ← takeFreeU8 free
        free := f'
        regOf := regOf.set! idx (some dst)
        out := out.push (.vec (.vload128 dst (L.srcRowAmode k)))
    | .vloadSrc2 k =>
        let (dst, f') ← takeFreeU8 free
        free := f'
        regOf := regOf.set! idx (some dst)
        out := out.push (.vec (.vload128 dst (L.src2RowAmode k)))
    | .vzero =>
        let (dst, f') ← takeFreeU8 free
        free := f'
        regOf := regOf.set! idx (some dst)
        out := out.push (.vec (.vzero dst))
    | .vones =>
        let (dst, f') ← takeFreeU8 free
        free := f'
        regOf := regOf.set! idx (some dst)
        out := out.push (.vec (.vzero dst))
        out := out.push (.vec (.vbin .pcmpeqb dst dst))
    | .vsplat c =>
        let (dst, f') ← takeFreeU8 free
        free := f'
        regOf := regOf.set! idx (some dst)
        let t := nextTmp
        nextTmp := nextTmp + 1
        usedTmps := t :: usedTmps
        out := out.push (.op mov32OI [t] [.i (splat4Word c)])
        out := out.push (.vec (.vmovdFromGpr dst t))
        out := out.push (.vec (.vpshufd dst dst 0))
    | .vbin op a b =>
        let some ra := regOf.getD a none | none
        let some rb := regOf.getD b none | none
        if lastUse.getD a 0 == idx && a != b then
          regOf := regOf.set! idx (some ra)
          out := out.push (.vec (.vbin op.toVecBinOp ra rb))
          free := freeIfDead b ra regOf free idx
        else if op.isComm && lastUse.getD b 0 == idx && a != b then
          regOf := regOf.set! idx (some rb)
          out := out.push (.vec (.vbin op.toVecBinOp rb ra))
          free := freeIfDead a rb regOf free idx
        else if lastUse.getD a 0 == idx && a == b then
          regOf := regOf.set! idx (some ra)
          out := out.push (.vec (.vbin op.toVecBinOp ra ra))
        else
          let (dst, f') ← takeFreeU8 free
          free := f'
          regOf := regOf.set! idx (some dst)
          out := out.push (.vec (.vmov dst ra))
          out := out.push (.vec (.vbin op.toVecBinOp dst rb))
          free := freeIfDead a dst regOf free idx
          free := freeIfDead b dst regOf free idx
  for (r, nid) in stores do
    let some off := L.dstRows[r]? | none
    let some rx := regOf.getD nid none | none
    out := out.push (.vec (.vstore128 (L.dstRowAmode off) rx))
  some (out.toList, usedTmps)

def slpSynthesizeU8 (L : LayoutU8) (slice : List (Inst VReg)) (nextFreshVReg : VReg) :
    Option (List (Inst VReg) × List VReg) := do
  let sc ← symExecScalarU8 L slice
  let (_, dstRows0, _, _) := initDagU8 L.dstRows.size L.srcCount L.src2Count
  let hs := computeShapeHashesU8 L.dstRows.size L.srcCount sc.dag
  let fuel := sc.dag.size * 2 + 32
  let mut bst : BuildStateU8 := { vnodes := #[], byExact := [] }
  let mut stores : List (Nat × Nat) := []
  for r in List.range L.dstRows.size do
    let some cur := sc.dstMem[r]? | none
    let some orig := dstRows0[r]? | none
    if cur != orig then
      guard ((sc.dstWriteMask.getD r (Row16.replicate false)).allBool)
      let (nid, bst') ← buildVecU8 L.dstRows.size L.srcCount L.src2Count sc.dag hs
        sc.dstReadMask sc.srcReadMask sc.src2ReadMask fuel cur bst
      bst := bst'
      stores := stores ++ [(r, nid)]
  guard (!stores.isEmpty)
  emitVNodesU8 L bst.vnodes stores nextFreshVReg

/-! ## 5. Layout inference, guard emission & whole-function rewrite -/

/-- Extract `(amode, isStore)` from a `u8` scalar memory access. -/
def instMem8Kind? : Inst VReg → Option (Amode VReg × Bool)
  | .op o [_] [.m am] => if o == movzx8Row then some (am, false) else none
  | .op o [] [.m am, .r _] => if o == mov8StoreR then some (am, true) else none
  | .op o [] [.m am, .i _] => if o == mov8StoreI then some (am, true) else none
  | _ => none

def isEligibleU8Inst : Inst VReg → Bool
  | .zero _ | .move _ _ => true
  | .op o [_] [.r _] => o == movzx8Row || o == mov32RM || o == mov32MR
  | .op o [_] [.i _] => o == mov32OI || o == mov32MI
  | .op o [_] [.m _] => o == movzx8Row
  | .op o [] [.m _, .r _] => o == mov8StoreR
  | .op o [] [.m _, .i _] => o == mov8StoreI
  | .op o [_] [.r _, .r _] => o.w == .w32 && o.src == .w32 && o.form == .MR && (U8BinOp.ofMnemonic? o.mn).isSome
  | .op o [_] [.r _, .i _] => o.w == .w32 && o.src == .w32 && (o.form == .MI8 || o.form == .MI) && (U8BinOp.ofMnemonic? o.mn).isSome
  | .fused p [.r a, .r b] c [_] [] =>
      ((p == row .cmp .w8 .MR || p == row .cmp .w32 .MR) && c == X86.Op.setccM .eq) ||
      (a == b && (p == row .test .w8 .MR || p == row .test .w32 .MR) &&
        (c == X86.Op.setccM .eq || c == X86.Op.setccM .ne))
  | .fused p [.r _, .i c0] c [_] [] =>
      (p == row .cmp .w8 .MI || p == row .cmp .w32 .MI8 || p == row .cmp .w32 .MI) && c0 == 0 &&
      (c == X86.Op.setccM .eq || c == X86.Op.setccM .ne)
  | _ => false

def findEligibleRunsU8 (body : List (Inst VReg)) : List (Nat × List (Inst VReg)) :=
  let rec go (idx : Nat) (curStart : Nat) (cur : List (Inst VReg))
      (acc : List (Nat × List (Inst VReg))) : List (Inst VReg) → List (Nat × List (Inst VReg))
    | [] => if cur.isEmpty then acc.reverse else ((curStart, cur.reverse) :: acc).reverse
    | i :: rest =>
        if isEligibleU8Inst i then
          let st := if cur.isEmpty then idx else curStart
          go (idx + 1) st (i :: cur) acc rest
        else
          let acc' := if cur.isEmpty then acc else (curStart, cur.reverse) :: acc
          go (idx + 1) (idx + 1) [] acc' rest
  go 0 0 [] [] body

/-- Group sorted byte displacements into contiguous 16-byte rows (`off, off+1, ..., off+15`). -/
def groupByteRows (disps : List Int32) : List Int32 :=
  let rec go : Nat → List Int32 → List Int32
    | 0, _ => []
    | fuel + 1, ds =>
        match ds with
        | [] => []
        | d :: _ =>
            let hasAll := (List.range 16).all fun k =>
              ds.contains (Int32.ofInt (d.toInt + k))
            if hasAll then
              let rest := ds.filter fun x => decide (x.toInt < d.toInt) || decide (d.toInt + 16 ≤ x.toInt)
              d :: go fuel rest
            else
              go fuel (ds.drop 1)
  go (disps.length + 1) disps

def trimRunToMem8 (startIdx : Nat) (run : List (Inst VReg)) : Nat × List (Inst VReg) :=
  let lead := (run.takeWhile fun i => (instMem8Kind? i).isNone).length
  let afterLead := run.drop lead
  let trail := (afterLead.reverse.takeWhile fun i => (instMem8Kind? i).isNone && (matchZeroTest? i).isNone).length
  (startIdx + lead, afterLead.take (afterLead.length - trail))

/-- Infer a `LayoutU8` for a memory-writing 16-lane `u8` slice (1 `dst` + up to 2 read-only `src`s). -/
def inferMemLayoutU8? (slice : List (Inst VReg)) : Option LayoutU8 := do
  let mems := slice.filterMap instMem8Kind?
  let some (firstStore, _) := mems.find? (·.2) | none
  let dst : AddrPrefix := { base := firstStore.base, index := firstStore.index }
  let dstDisps := mems.foldl (init := []) fun acc (am, _) =>
    if am.base == dst.base && am.index == dst.index then insertInt32 am.disp acc else acc
  let dstRows := (groupByteRows dstDisps).toArray
  guard (!dstRows.isEmpty && rowOffsOk dstRows)
  let otherMems := mems.filter fun (am, _) => am.base != dst.base || am.index != dst.index
  if otherMems.isEmpty then
    let L : LayoutU8 := { dst, dstRows, src := dst, srcDisp0 := 0, srcCount := 0,
                          src2 := dst, src2Disp0 := 0, src2Count := 0 }
    guard L.ok
    some L
  else
    guard (otherMems.all fun (_, isSt) => !isSt)
    let some (firstSrc, _) := otherMems.head? | none
    let src : AddrPrefix := { base := firstSrc.base, index := firstSrc.index }
    let srcMems := otherMems.filter fun (am, _) => am.base == src.base && am.index == src.index
    let remMems := otherMems.filter fun (am, _) => am.base != src.base || am.index != src.index
    let srcDisps := srcMems.foldl (init := []) fun acc (am, _) => insertInt32 am.disp acc
    let some dMin := srcDisps.head? | none
    let some dMax := srcDisps.getLast? | none
    let span := dMax.toInt - dMin.toInt
    guard (decide (0 ≤ span))
    let srcCount := span.toNat + 1
    if remMems.isEmpty then
      let L : LayoutU8 := { dst, dstRows, src, srcDisp0 := dMin, srcCount,
                            src2 := src, src2Disp0 := 0, src2Count := 0 }
      guard L.ok
      some L
    else
      let some (firstSrc2, _) := remMems.head? | none
      let src2 : AddrPrefix := { base := firstSrc2.base, index := firstSrc2.index }
      guard (remMems.all fun (am, _) => am.base == src2.base && am.index == src2.index)
      let src2Disps := remMems.foldl (init := []) fun acc (am, _) => insertInt32 am.disp acc
      let some dMin2 := src2Disps.head? | none
      let some dMax2 := src2Disps.getLast? | none
      let span2 := dMax2.toInt - dMin2.toInt
      guard (decide (0 ≤ span2))
      let src2Count := span2.toNat + 1
      let L : LayoutU8 := { dst, dstRows, src, srcDisp0 := dMin, srcCount,
                            src2, src2Disp0 := dMin2, src2Count }
      guard L.ok
      some L

/-- Infer a read-only `LayoutU8` (`dstRows = #[]`, `srcCount = 16`, `src2Count = 16`) for `bytesEq16`. -/
def inferEq16Layout? (slice : List (Inst VReg)) : Option (LayoutU8 × VReg × X86.Condition) := do
  match slice.reverse with
  | lastInst :: _ =>
      let (_, res, cond, _) ← matchZeroTest? lastInst
      let mems := slice.filterMap instMem8Kind?
      guard (mems.all fun (_, isSt) => !isSt)
      let some (firstM, _) := mems.head? | none
      let src : AddrPrefix := { base := firstM.base, index := firstM.index }
      let otherMems := mems.filter fun (am, _) => am.base != src.base || am.index != src.index
      if otherMems.isEmpty then
        -- Same base pointer: expect two disjoint 16-byte rows (e.g. `buf+0` and `buf+16`)
        let disps := mems.foldl (init := []) fun acc (am, _) => insertInt32 am.disp acc
        let rows := groupByteRows disps
        match rows with
        | [d0, d1] =>
            let L : LayoutU8 := { dst := src, dstRows := #[], src, srcDisp0 := d0, srcCount := 16,
                                  src2 := src, src2Disp0 := d1, src2Count := 16 }
            guard L.ok
            some (L, res, cond)
        | _ => none
      else
        let some (first2, _) := otherMems.head? | none
        let src2 : AddrPrefix := { base := first2.base, index := first2.index }
        guard (otherMems.all fun (am, _) => am.base == src2.base && am.index == src2.index)
        let d1s := (mems.filter fun (am, _) => am.base == src.base && am.index == src.index).foldl
          (init := []) fun acc (am, _) => insertInt32 am.disp acc
        let d2s := otherMems.foldl (init := []) fun acc (am, _) => insertInt32 am.disp acc
        let some d0 := d1s.head? | none
        let some d1 := d2s.head? | none
        let L : LayoutU8 := { dst := src, dstRows := #[], src, srcDisp0 := d0, srcCount := 16,
                              src2, src2Disp0 := d1, src2Count := 16 }
        guard L.ok
        some (L, res, cond)
  | _ => none

/-- Plan for rewriting one straight-line `u8` slice inside a block. -/
structure PlanU8 where
  pfx : List (Inst VReg)
  slice : List (Inst VReg)
  vec : List (Inst VReg)
  sfx : List (Inst VReg)
  layout : LayoutU8
  dead : List VReg
  needsGuard : Bool
  isEq16 : Bool

def findBlockPlanU8 (b : Block VReg) (nextFreshVReg : VReg) : Option (PlanU8 × VReg) :=
  let body := b.body.toList
  let runs := findEligibleRunsU8 body
  runs.findSome? fun (rawStart, rawRun) =>
    let (startIdx, run) := trimRunToMem8 rawStart rawRun
    if run.length < 16 then none
    else
      -- Try memory-writing 16-lane SLP first
      let memPlan? : Option (PlanU8 × VReg) := do
        let L ← inferMemLayoutU8? run
        let (vec, usedTmps) ← slpSynthesizeU8 L run nextFreshVReg
        let dead := usedTmps ++ sliceDefs run
        let needsGuard ← validateU8Slice L run vec dead
        let cost := vec.length + if needsGuard then 4 else 0
        guard (cost < run.length)
        let pfx := body.take startIdx
        let sfx := body.drop (startIdx + run.length)
        guard (body == pfx ++ run ++ sfx)
        some ({ pfx, slice := run, vec, sfx, layout := L, dead, needsGuard, isEq16 := false },
              nextFreshVReg + usedTmps.length)
      match memPlan? with
      | some p => some p
      | none => do
          let (L, res, cond) ← inferEq16Layout? run
          let tmp := nextFreshVReg
          let vec := eq16VecSeq L tmp res cond
          let dead := tmp :: (sliceDefs run).filter (· != res)
          guard (validateEq16Slice L run vec dead)
          guard (vec.length < run.length)
          let pfx := body.take startIdx
          let sfx := body.drop (startIdx + run.length)
          guard (body == pfx ++ run ++ sfx)
          some ({ pfx, slice := run, vec, sfx, layout := L, dead, needsGuard := false, isEq16 := true },
                nextFreshVReg + 1)

/-- Non-overlap guard instructions (`t1 := lea dstEnd; t2 := lea srcStart; t3 := t1 - t2`). -/
def guardInstsU8 (L : LayoutU8) (t1 t2 t3 : VReg) : List (Inst VReg) :=
  [ .op leaRow [t1] [.m L.guardDstEndAmode],
    .op leaRow [t2] [.m L.guardSrcStartAmode],
    .op (row .sub .w64 .MR) [t3] [.r t1, .r t2] ]

/-- Non-overlap guard terminator (`cmp t3, dstSpan + srcSpan - 1; jae fast else slow`). -/
def guardTermU8 (L : LayoutU8) (t3 : VReg) (fastLabel slowLabel : Label) : Term VReg :=
  .jcc (row .cmp .w64 .MI) [.r t3, .i (UInt64.ofNat (L.dstSpan + L.srcSpan - 1))] []
    .unsignedGe { target := fastLabel } { target := slowLabel }

def planAvoidsU8 (dead : List VReg) : Block VReg × Option PlanU8 → Bool
  | (b, none) => blockAvoids dead b
  | (b, some sp) =>
      instsAvoid dead sp.pfx &&
      (sp.layout.dstRows.isEmpty || sp.layout.dst.uses.all (fun r => !dead.contains r)) &&
      (sp.layout.srcCount == 0 || sp.layout.src.uses.all (fun r => !dead.contains r)) &&
      (sp.layout.src2Count == 0 || sp.layout.src2.uses.all (fun r => !dead.contains r)) &&
      instsAvoid dead sp.sfx &&
      termAvoids dead b.term

/-- Fast O(n) pre-filter: at least 16 `u8` memory operations in some block. -/
def hasCandidate (f : Func VReg) : Bool :=
  f.blocks.toList.any fun b =>
    let cnt := b.body.toList.foldl (init := 0) fun c i =>
      if (instMem8Kind? i).isSome then c + 1 else c
    16 ≤ cnt

def applyNoGuardU8 (remap : Label → Label) : Block VReg × Option PlanU8 → Block VReg
  | (b, none) => { b with term := mapTerm remap b.term }
  | (b, some sp) =>
      if sp.needsGuard then { b with term := mapTerm remap b.term }
      else { b with body := (sp.pfx ++ sp.vec ++ sp.sfx).toArray,
                    term := mapTerm remap b.term }

/-- Rewrite a single function using certified 16-lane `u8` SSE2 SLP vectorization.
Supports arbitrary unguarded blocks (memory SLP and `bytesEq16`) plus at most one
guarded split block per pass, preserving the exact identity clock map (`Sem.Sim Eq id`). -/
def optFunc (f : Func VReg) : Func VReg :=
  if funcHasVec f || !hasCandidate f then f
  else
    let maxV := maxVRegFunc f
    let t1 : VReg := maxV + 1
    let t2 : VReg := maxV + 2
    let t3 : VReg := maxV + 3
    let (_, revPlans) :=
      f.blocks.toList.foldl (init := (maxV + 4, [])) fun (nxt, acc) b =>
        match findBlockPlanU8 b nxt with
        | some (sp, nxt') => (nxt', (b, some sp) :: acc)
        | none => (nxt, (b, none) :: acc)
    let plans := revPlans.reverse
    if plans.all (fun p => p.2.isNone) then f
    else
      let guardIdx? : Option Nat :=
        plans.findIdx? fun p => match p.2 with | some sp => sp.needsGuard | none => false
      let effPlans := (List.range plans.length).map fun i =>
        match plans[i]? with
        | none => ({ params := [], body := #[], term := .trap }, none)
        | some (b, none) => (b, none)
        | some (b, some sp) =>
            if sp.needsGuard then
              if guardIdx? == some i then (b, some sp) else (b, none)
            else (b, some sp)
      let deadBase := effPlans.flatMap fun p => match p.2 with | some sp => sp.dead | none => []
      let dead := match guardIdx? with | some _ => t1 :: t2 :: t3 :: deadBase | none => deadBase
      if !effPlans.all (planAvoidsU8 dead) then f
      else
        match guardIdx? with
        | none =>
            { f with blocks := (effPlans.map (applyNoGuardU8 id)).toArray }
        | some l0 =>
            let remap := shiftLabel l0
            let newBlocks : List (Block VReg) :=
              (List.range effPlans.length).flatMap fun i =>
                match effPlans[i]? with
                | none => []
                | some (b, some sp) =>
                    if i == l0 && sp.needsGuard then
                      let bGuard : Block VReg :=
                        { params := b.params
                          body := (sp.pfx ++ guardInstsU8 sp.layout t1 t2 t3).toArray
                          term := guardTermU8 sp.layout t3 (l0 + 1) (l0 + 2)
                          cold := b.cold }
                      let bFast : Block VReg :=
                        { params := []
                          body := sp.vec.toArray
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
                      [applyNoGuardU8 remap (b, some sp)]
                | some (b, none) =>
                    [applyNoGuardU8 remap (b, none)]
            { f with blocks := newBlocks.toArray }

def optProgram (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map optFunc).toArray }

end IxCC.Xv.Select.RegSimdU8
