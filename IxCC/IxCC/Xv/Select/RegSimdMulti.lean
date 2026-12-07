import IxCC.Xv.Select.Basic
import IxCC.Xv.Select.RegSimd

/-!
# Multi-base and indexed 128-bit SSE2 SLP vectorization (`Xv.Select.RegSimdMulti`)

Certified post-selection pass on `Xv.Func VReg` extending 128-bit register-resident
4-lane `u32` SLP vectorization (`Xv.Select.RegSimd`) to:

1. **Indexed addressing** `[base + idx * scale + disp]` on both destination and
   optional read-only source arrays.
2. **Two-region layouts**: pairwise-disjoint 16-byte destination rows `D` plus an
   optional read-only contiguous `u32` source word window `S` supporting arbitrary
   overlapping 16-byte `movdqu` loads (e.g. 1D stencils, two-array elementwise
   maps, and read-then-write array initializers).
3. **Zero-guard vs guarded execution**:
   - When `S` is unused or every read of `S` precedes the first write to `D`,
     the slice is replaced in-place with zero runtime overhead.
   - When writes to `D` and reads from `S` are interleaved, a 3-instruction
     `lea`/`lea`/`sub` + `cmp`/`jae` non-overlap guard dispatches at runtime
     to the vectorized fast path or the exact original scalar slice, preserving
     the identity clock map (`Sem.Sim Eq id`) via monotonic block label shifting.

As in `Xv.Select.RegSimd`, every transformation is gated by a small trusted
symbolic equivalence validator (`validateMultiSlice`) so the correctness proof
(`Xv.Select.Proof.RegSimdMulti`) depends only on the validator, never on the
untrusted SLP synthesizer. -/

namespace IxCC.Xv.Select.RegSimdMulti

open IxCC.Lir (VReg Label Word)
open IxCC.Xv.Select.RegSimd

/-! ## 1. Indexed addressing prefixes & two-region layouts -/

/-- Base and optional scaled index shared by a group of memory accesses. -/
structure AddrPrefix where
  base : Option (Base VReg)
  index : Option (VReg × X86.Scale)
  deriving DecidableEq, BEq, Repr, Inhabited

namespace AddrPrefix

def uses (p : AddrPrefix) : List VReg :=
  let bs := match p.base with | some (.r r) => [r] | _ => []
  let ix := match p.index with | some (r, _) => [r] | none => []
  bs ++ ix

/-- Whether every register in `p` is untouched by `slice` and not in `dead`. -/
def safe (p : AddrPrefix) (slice : List (Inst VReg)) (dead : List VReg) : Bool :=
  p.uses.all fun r => !dead.contains r && slice.all fun i => !i.defs.contains r

/-- Build an `Amode` with prefix `p` and signed 32-bit displacement `disp`. -/
def amode (p : AddrPrefix) (disp : Int32) : Amode VReg :=
  { base := p.base, index := p.index, disp }

end AddrPrefix

/-- Two-region layout: pairwise-disjoint 16-byte destination rows under `dst`,
plus an optional read-only contiguous `u32` word window under `src`. -/
structure MultiLayout where
  dst : AddrPrefix
  dstRows : Array Int32
  src : AddrPrefix
  srcDisp0 : Int32
  srcCount : Nat
  deriving DecidableEq, BEq, Repr, Inhabited

namespace MultiLayout

/-- Total byte span of the destination rows from `dstRows[0]` through
`dstRows.back + 16`. -/
def dstSpan (L : MultiLayout) : Nat :=
  match L.dstRows[0]?, L.dstRows[L.dstRows.size - 1]? with
  | some d0, some dLast => (dLast.toInt - d0.toInt).toNat + 16
  | _, _ => 0

/-- Total byte span of the read-only source word window (`4 * srcCount`). -/
def srcSpan (L : MultiLayout) : Nat :=
  4 * L.srcCount

/-- Starting displacement of the destination span (0 if empty). -/
def dstDisp0 (L : MultiLayout) : Int32 :=
  L.dstRows.getD 0 0

/-- Static well-formedness of a two-region layout (disjoint destination rows,
in-range displacements, and guard immediate fitting signed 32 bits). -/
def ok (L : MultiLayout) : Bool :=
  rowOffsOk L.dstRows &&
  decide (0 < L.dstSpan) &&
  decide (L.dstDisp0.toInt + L.dstSpan - 1 ≤ 2147483647) &&
  (L.srcCount == 0 ||
    (decide (4 ≤ L.srcCount) &&
     decide (L.srcCount ≤ 32) &&
     decide (L.srcDisp0.toInt + 4 * L.srcCount ≤ 2147483647) &&
     decide (L.dstSpan + L.srcSpan < 2147483648)))

/-- Check whether `am` addresses lane `lane` of destination row `r`. -/
def lookupDstLane (L : MultiLayout) (am : Amode VReg) : Option (Nat × Fin 4) :=
  if am.base != L.dst.base || am.index != L.dst.index then none
  else
    let rec go : Nat → Option (Nat × Fin 4)
      | 0 => none
      | n + 1 =>
          let r := L.dstRows.size - (n + 1)
          match L.dstRows[r]? with
          | none => go n
          | some off =>
              let d := am.disp.toInt - off.toInt
              if d == 0 then some (r, ⟨0, by decide⟩)
              else if d == 4 then some (r, ⟨1, by decide⟩)
              else if d == 8 then some (r, ⟨2, by decide⟩)
              else if d == 12 then some (r, ⟨3, by decide⟩)
              else go n
    go L.dstRows.size

/-- Check whether `am` addresses the 16-byte start of destination row `r`. -/
def lookupDstRow (L : MultiLayout) (am : Amode VReg) : Option Nat :=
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

/-- Check whether `am` addresses read-only source word `k < L.srcCount`. -/
def lookupSrcWord (L : MultiLayout) (am : Amode VReg) : Option Nat :=
  if L.srcCount == 0 || am.base != L.src.base || am.index != L.src.index then none
  else
    let d := am.disp.toInt - L.srcDisp0.toInt
    if decide (0 ≤ d) && decide (d % 4 == 0) then
      let k := (d / 4).toNat
      if k < L.srcCount then some k else none
    else none

/-- Check whether `am` addresses a 16-byte window `[k .. k+3]` inside the
read-only source region (`k + 4 ≤ L.srcCount`). -/
def lookupSrcRow (L : MultiLayout) (am : Amode VReg) : Option Nat :=
  match L.lookupSrcWord am with
  | some k => if k + 4 ≤ L.srcCount then some k else none
  | none => none

/-- Canonical `Amode` for destination row `r`. -/
def dstRowAmode (L : MultiLayout) (off : Int32) : Amode VReg :=
  L.dst.amode off

/-- Canonical `Amode` for 16-byte read-only source window starting at word `k`. -/
def srcRowAmode (L : MultiLayout) (k : Nat) : Amode VReg :=
  L.src.amode (Int32.ofInt (L.srcDisp0.toInt + 4 * k))

/-- `Amode` for guard `lea t1, [dst + dstDisp0 + dstSpan - 1]`. -/
def guardDstEndAmode (L : MultiLayout) : Amode VReg :=
  L.dst.amode (Int32.ofInt (L.dstDisp0.toInt + L.dstSpan - 1))

/-- `Amode` for guard `lea t2, [src + srcDisp0]`. -/
def guardSrcStartAmode (L : MultiLayout) : Amode VReg :=
  L.src.amode L.srcDisp0

end MultiLayout

/-! ## 2. Trusted symbolic scalar & vector execution -/

/-- Initialize the shared `LaneDag` with destination row leaves `(r, lane)`
for `r < numDst`, followed by source word leaves `(numDst + k, 0)` for
`k < srcCount`. -/
def initMultiDag (numDst srcCount : Nat) : LaneDag × Array (Row4 Nat) × Array Nat :=
  let (dag0, dstRows) := initRowsDag numDst
  let (dag1, srcWords) :=
    (List.range srcCount).foldl (init := (dag0, #[])) fun (dag, sw) k =>
      let (nid, dag') := dag.mkRow (numDst + k) ⟨0, by decide⟩
      (dag', sw.push nid)
  (dag1, dstRows, srcWords)

structure SymScalarMulti where
  dag : LaneDag
  regs : SymRegs
  dstMem : Array (Row4 Nat)
  srcNodes : Array Nat
  dstReadMask : Array (Row4 Bool)
  dstWriteMask : Array (Row4 Bool)
  srcReadMask : Array Bool
  seenDstWrite : Bool
  srcReadAfterDstWrite : Bool

/-- Symbolically read a 32-bit word from either `L.dst` or `L.src`. -/
def symReadMem32 (L : MultiLayout) (st : SymScalarMulti) (am : Amode VReg) :
    Option (Nat × SymScalarMulti) :=
  match L.lookupDstLane am with
  | some (r, lane) => do
      let id ← getRowMem? st.dstMem r lane
      some (id, { st with dstReadMask := markMask st.dstReadMask r lane })
  | none =>
      match L.lookupSrcWord am with
      | some k => do
          let id ← st.srcNodes[k]?
          some (id, { st with
            srcReadMask := st.srcReadMask.set! k true
            srcReadAfterDstWrite := st.srcReadAfterDstWrite || st.seenDstWrite })
      | none => none

/-- Symbolically execute one scalar 32-bit/move/zero instruction against `L`. -/
def symStepScalarMulti (L : MultiLayout) (st : SymScalarMulti) :
    Inst VReg → Option SymScalarMulti
  | .zero dst =>
      let (id, dag) := st.dag.mkConst 0
      some { st with dag, regs := st.regs.set dst id }
  | .move dst src => do
      let id ← st.regs.get? src
      some { st with regs := st.regs.set dst id }
  | .op o [dst] [.r src] =>
      if o == { mn := .mov, w := .w32, form := .RM, src := .w32 } ||
         o == { mn := .mov, w := .w32, form := .MR, src := .w32 } then do
        let id ← st.regs.get? src
        some { st with regs := st.regs.set dst id }
      else none
  | .op o [dst] [.i c] =>
      if o == { mn := .mov, w := .w32, form := .OI, src := .w32 } ||
         o == { mn := .mov, w := .w32, form := .MI, src := .w32 } then
        let (id, dag) := st.dag.mkConst c.toUInt32
        some { st with dag, regs := st.regs.set dst id }
      else none
  | .op o [dst] [.m am] =>
      if o == { mn := .mov, w := .w32, form := .RM, src := .w32 } then do
        let (id, st1) ← symReadMem32 L st am
        some { st1 with regs := st1.regs.set dst id }
      else none
  | .op o [] [.m am, .r src] =>
      if o == { mn := .mov, w := .w32, form := .MR, src := .w32 } then do
        let (r, lane) ← L.lookupDstLane am
        let id ← st.regs.get? src
        some { st with
          dstMem := setRowMem st.dstMem r lane id
          dstWriteMask := markMask st.dstWriteMask r lane
          seenDstWrite := true }
      else none
  | .op o [] [.m am, .i c] =>
      if o == { mn := .mov, w := .w32, form := .MI, src := .w32 } then do
        let (r, lane) ← L.lookupDstLane am
        let (id, dag) := st.dag.mkConst c.toUInt32
        some { st with
          dag
          dstMem := setRowMem st.dstMem r lane id
          dstWriteMask := markMask st.dstWriteMask r lane
          seenDstWrite := true }
      else none
  | .op o [dst] [.r a, .r b] =>
      if o.w == .w32 && o.src == .w32 && o.form == .MR then do
        let bop ← U32BinOp.ofMnemonic? o.mn
        let ia ← st.regs.get? a
        let ib ← st.regs.get? b
        let (id, dag) := st.dag.mkBin bop ia ib
        some { st with dag, regs := st.regs.set dst id }
      else none
  | .op o [dst] [.r a, .m am] =>
      if o.w == .w32 && o.src == .w32 && o.form == .RM then do
        let bop ← U32BinOp.ofMnemonic? o.mn
        let ia ← st.regs.get? a
        let (ib, st1) ← symReadMem32 L st am
        let (id, dag) := st1.dag.mkBin bop ia ib
        some { st1 with dag, regs := st1.regs.set dst id }
      else none
  | .op o [dst] [.r a, .i c] =>
      if o.w == .w32 && o.src == .w32 then
        if o.form == .MI8 || o.form == .MI then
          match U32BinOp.ofMnemonic? o.mn with
          | some bop => do
              let ia ← st.regs.get? a
              let (ic, dag1) := st.dag.mkConst c.toUInt32
              let (id, dag2) := dag1.mkBin bop ia ic
              some { st with dag := dag2, regs := st.regs.set dst id }
          | none =>
              if o.form == .MI then
                match o.mn with
                | .shl => do
                    let ia ← st.regs.get? a
                    let (id, dag) := st.dag.mkShl ia (c.toNat % 32)
                    some { st with dag, regs := st.regs.set dst id }
                | .shr => do
                    let ia ← st.regs.get? a
                    let (id, dag) := st.dag.mkShr ia (c.toNat % 32)
                    some { st with dag, regs := st.regs.set dst id }
                | .ror => do
                    let ia ← st.regs.get? a
                    let (id, dag) := st.dag.mkRor ia (c.toNat % 32)
                    some { st with dag, regs := st.regs.set dst id }
                | .rol => do
                    let ia ← st.regs.get? a
                    let s := c.toNat % 32
                    let (id, dag) := if s == 0 then (ia, st.dag) else st.dag.mkRor ia (32 - s)
                    some { st with dag, regs := st.regs.set dst id }
                | _ => none
              else none
        else none
      else none
  | _ => none

def symExecScalarMulti (L : MultiLayout) (slice : List (Inst VReg)) :
    Option SymScalarMulti :=
  let (dag0, dstRows0, srcNodes0) := initMultiDag L.dstRows.size L.srcCount
  let falses := Array.replicate L.dstRows.size (Row4.mk false false false false)
  let init : SymScalarMulti :=
    { dag := dag0, regs := [], dstMem := dstRows0, srcNodes := srcNodes0
      dstReadMask := falses, dstWriteMask := falses
      srcReadMask := Array.replicate L.srcCount false
      seenDstWrite := false, srcReadAfterDstWrite := false }
  slice.foldlM (symStepScalarMulti L) init

structure SymVecMulti where
  dag : LaneDag
  xmms : Array (Option (Row4 Nat))
  dstMem : Array (Row4 Nat)
  srcNodes : Array Nat
  dstReadRows : Array Bool
  dstWriteRows : Array Bool
  srcReadMask : Array Bool
  seenDstStore : Bool
  srcLoadAfterDstStore : Bool

def symStepVecMulti (L : MultiLayout) (st : SymVecMulti) :
    VecInst VReg → Option SymVecMulti
  | .vload128 dst src =>
      match L.lookupDstRow src with
      | some r => do
          let row ← st.dstMem[r]?
          some { st with
            xmms := symXmmSet st.xmms dst row
            dstReadRows := st.dstReadRows.set! r true }
      | none =>
          match L.lookupSrcRow src with
          | some k => do
              let n0 ← st.srcNodes[k]?
              let n1 ← st.srcNodes[k + 1]?
              let n2 ← st.srcNodes[k + 2]?
              let n3 ← st.srcNodes[k + 3]?
              let srm := (((st.srcReadMask.set! k true).set! (k + 1) true).set! (k + 2) true).set! (k + 3) true
              some { st with
                xmms := symXmmSet st.xmms dst ⟨n0, n1, n2, n3⟩
                srcReadMask := srm
                srcLoadAfterDstStore := st.srcLoadAfterDstStore || st.seenDstStore }
          | none => none
  | .vstore128 dst src => do
      guard (!dst.hitsProtectedCtx 16)
      let r ← L.lookupDstRow dst
      let row ← symXmmGet st.xmms src
      some { st with
        dstMem := st.dstMem.set! r row
        dstWriteRows := st.dstWriteRows.set! r true
        seenDstStore := true }
  | .vmov dst src => do
      let row ← symXmmGet st.xmms src
      some { st with xmms := symXmmSet st.xmms dst row }
  | .vzero dst =>
      let (z, dag) := st.dag.mkConst 0
      some { st with dag, xmms := symXmmSet st.xmms dst ⟨z, z, z, z⟩ }
  | .vbin op dst src => do
      let bop ← U32BinOp.ofVecBinOp? op
      let a ← symXmmGet st.xmms dst
      let b ← symXmmGet st.xmms src
      let (n0, dag) := st.dag.mkBin bop a.l0 b.l0
      let (n1, dag) := dag.mkBin bop a.l1 b.l1
      let (n2, dag) := dag.mkBin bop a.l2 b.l2
      let (n3, dag) := dag.mkBin bop a.l3 b.l3
      some { st with dag, xmms := symXmmSet st.xmms dst ⟨n0, n1, n2, n3⟩ }
  | .vshift op dst imm => do
      let k := imm.toNat
      guard (k < 32)
      let a ← symXmmGet st.xmms dst
      let f := match op with | .pslld => LaneDag.mkShl | .psrld => LaneDag.mkShr
      let (n0, dag) := f st.dag a.l0 k
      let (n1, dag) := f dag a.l1 k
      let (n2, dag) := f dag a.l2 k
      let (n3, dag) := f dag a.l3 k
      some { st with dag, xmms := symXmmSet st.xmms dst ⟨n0, n1, n2, n3⟩ }
  | .vpshufd dst src imm => do
      let a ← symXmmGet st.xmms src
      let m := imm.toNat
      let i0 : Fin 4 := ⟨m % 4, Nat.mod_lt _ (by decide)⟩
      let i1 : Fin 4 := ⟨(m / 4) % 4, Nat.mod_lt _ (by decide)⟩
      let i2 : Fin 4 := ⟨(m / 16) % 4, Nat.mod_lt _ (by decide)⟩
      let i3 : Fin 4 := ⟨(m / 64) % 4, Nat.mod_lt _ (by decide)⟩
      some { st with xmms := symXmmSet st.xmms dst ⟨a.get i0, a.get i1, a.get i2, a.get i3⟩ }
  | _ => none

def symExecVecMulti (L : MultiLayout) (dag0 : LaneDag)
    (dstRows0 : Array (Row4 Nat)) (srcNodes0 : Array Nat) (vec : List (VecInst VReg)) :
    Option SymVecMulti :=
  let init : SymVecMulti :=
    { dag := dag0
      xmms := Array.replicate 16 none
      dstMem := dstRows0
      srcNodes := srcNodes0
      dstReadRows := Array.replicate L.dstRows.size false
      dstWriteRows := Array.replicate L.dstRows.size false
      srcReadMask := Array.replicate L.srcCount false
      seenDstStore := false
      srcLoadAfterDstStore := false }
  vec.foldlM (symStepVecMulti L) init

/-- **Trusted symbolic equivalence validator**: returns `some needsGuard` when
replacing `slice` with `vec.map Inst.vec` preserves exact final memory and all
non-`dead` registers on every non-stuck execution of `slice` (unconditionally if
`needsGuard = false`, or whenever the `dst` and `src` spans are byte-disjoint
if `needsGuard = true`). -/
def validateMultiSlice (L : MultiLayout) (slice : List (Inst VReg))
    (vec : List (VecInst VReg)) (dead : List VReg) : Option Bool := do
  guard (L.ok)
  guard (L.dst.safe slice dead)
  guard (L.srcCount == 0 || L.src.safe slice dead)
  guard (defsInDead slice dead)
  guard (!slice.isEmpty)
  let (_, dstRows0, srcNodes0) := initMultiDag L.dstRows.size L.srcCount
  let sc ← symExecScalarMulti L slice
  let vc ← symExecVecMulti L sc.dag dstRows0 srcNodes0 vec
  -- At least one dst access (ensures L.dst is defined when slice succeeds)
  let dstUsed := (List.range L.dstRows.size).any fun r =>
    let rm := sc.dstReadMask.getD r ⟨false, false, false, false⟩
    let wm := sc.dstWriteMask.getD r ⟨false, false, false, false⟩
    rm.l0 || rm.l1 || rm.l2 || rm.l3 || wm.l0 || wm.l1 || wm.l2 || wm.l3
  guard dstUsed
  -- If srcCount > 0, at least one src read (ensures L.src is defined when slice succeeds)
  let srcUsed := (List.range L.srcCount).any fun k => sc.srcReadMask.getD k false
  guard (L.srcCount == 0 || srcUsed)
  -- Verify dst row permissions and final symbolic values
  let dstOk := (List.range L.dstRows.size).all fun r =>
    let rOk := !vc.dstReadRows.getD r false || (sc.dstReadMask.getD r ⟨false, false, false, false⟩).allBool
    let wOk := !vc.dstWriteRows.getD r false || (sc.dstWriteMask.getD r ⟨false, false, false, false⟩).allBool
    let mOk :=
      match sc.dstMem[r]?, vc.dstMem[r]? with
      | some sr, some vr => sr == vr
      | _, _ => false
    rOk && wOk && mOk
  guard dstOk
  -- Verify every src word covered by a vector load was read by the scalar slice
  let srcOk := (List.range L.srcCount).all fun k =>
    !vc.srcReadMask.getD k false || sc.srcReadMask.getD k false
  guard srcOk
  let needsGuard := L.srcCount != 0 && (sc.srcReadAfterDstWrite || vc.srcLoadAfterDstStore)
  some needsGuard

/-! ## 3. Untrusted multi-base 4-lane SLP synthesizer -/

inductive MVNode where
  | vloadDst (r : Nat)
  | vloadSrc (k : Nat)
  | vzero
  | vbin (op : U32BinOp) (a b : Nat)
  | vshift (op : X86.VecShiftOp) (a : Nat) (k : UInt8)
  | vror (a : Nat) (k : UInt8)
  | vshuf (a : Nat) (imm : UInt8)
  deriving DecidableEq, Repr, Inhabited

structure MBuildState where
  vnodes : Array (MVNode × Row4 Nat)
  byExact : List (Row4 Nat × Nat)
  bySorted : List (Row4 Nat × Nat)

def MBuildState.addNode (st : MBuildState) (vn : MVNode) (lanes : Row4 Nat) : Nat × MBuildState :=
  let id := st.vnodes.size
  let sorted := sort4 lanes
  let bySorted' :=
    match st.bySorted.find? (·.1 == sorted) with
    | some _ => st.bySorted
    | none => (sorted, id) :: st.bySorted
  (id, { vnodes := st.vnodes.push (vn, lanes)
         byExact := (lanes, id) :: st.byExact
         bySorted := bySorted' })

/-- Shape hash distinguishing destination rows (`r < numDst`) from read-only
source leaves (`r ≥ numDst`, all sharing one tag so overlapping stencil lanes
align identically across commutative ops). -/
def computeShapeHashesMulti (numDst : Nat) (dag : LaneDag) : Array UInt64 :=
  dag.toList.foldl (init := #[]) fun hs nd =>
    let mix (a b : UInt64) : UInt64 := (a * 0x9e3779b97f4a7c15) ^^^ (b + 0x517cc1b727220a95)
    let h := match nd with
      | .row r _ => mix 1 (UInt64.ofNat (if r < numDst then r else numDst))
      | .const v => mix 2 v.toUInt64
      | .bin op a b =>
          let ha := hs.getD a 0
          let hb := hs.getD b 0
          let (lo, hi) := if op.isComm && hb < ha then (hb, ha) else (ha, hb)
          mix (mix 3 (UInt64.ofNat op.toNat)) (mix lo hi)
      | .shl a k => mix (mix 4 (UInt64.ofNat k)) (hs.getD a 0)
      | .shr a k => mix (mix 5 (UInt64.ofNat k)) (hs.getD a 0)
      | .ror a k => mix (mix 6 (UInt64.ofNat k)) (hs.getD a 0)
    hs.push h

def buildVecMulti (numDst srcCount : Nat) (dag : LaneDag) (hs : Array UInt64)
    (dstReadMask : Array (Row4 Bool)) (srcReadMask : Array Bool) :
    Nat → Row4 Nat → MBuildState → Option (Nat × MBuildState)
  | 0, _, _ => none
  | fuel + 1, target, st =>
      match st.byExact.find? (·.1 == target) with
      | some (_, id) => some (id, st)
      | none =>
      let skey := sort4 target
      match st.bySorted.find? (·.1 == skey) with
      | some (_, baseId) =>
          match st.vnodes[baseId]? with
          | some (_, baseVec) =>
              match findPermImm? baseVec target with
              | some imm => some (st.addNode (.vshuf baseId imm) target)
              | none => none
          | none => none
      | none =>
      match dag[target.l0]?, dag[target.l1]?, dag[target.l2]?, dag[target.l3]? with
      | some (.row r0 l0), some (.row r1 l1), some (.row r2 l2), some (.row r3 l3) =>
          if r0 < numDst && r0 == r1 && r1 == r2 && r2 == r3 &&
             (dstReadMask.getD r0 ⟨false, false, false, false⟩).allBool then
            let natural : Row4 Nat :=
              let baseIdx := r0 * 4
              ⟨baseIdx, baseIdx + 1, baseIdx + 2, baseIdx + 3⟩
            let (loadId, st1) :=
              match st.byExact.find? (·.1 == natural) with
              | some (_, id) => (id, st)
              | none => st.addNode (.vloadDst r0) natural
            if l0.val == 0 && l1.val == 1 && l2.val == 2 && l3.val == 3 then
              some (loadId, st1)
            else
              let imm := UInt8.ofNat (l0.val + 4 * l1.val + 16 * l2.val + 64 * l3.val)
              some (st1.addNode (.vshuf loadId imm) target)
          else if numDst ≤ r0 && numDst ≤ r1 && numDst ≤ r2 && numDst ≤ r3 then
            let kMin := min (min r0 r1) (min r2 r3) - numDst
            let baseR := numDst + kMin
            if kMin + 4 ≤ srcCount &&
               srcReadMask.getD kMin false && srcReadMask.getD (kMin + 1) false &&
               srcReadMask.getD (kMin + 2) false && srcReadMask.getD (kMin + 3) false &&
               r0 < baseR + 4 && r1 < baseR + 4 && r2 < baseR + 4 && r3 < baseR + 4 then
              let nBase := numDst * 4 + kMin
              let natural : Row4 Nat := ⟨nBase, nBase + 1, nBase + 2, nBase + 3⟩
              let (loadId, st1) :=
                match st.byExact.find? (·.1 == natural) with
                | some (_, id) => (id, st)
                | none => st.addNode (.vloadSrc kMin) natural
              if target == natural then
                some (loadId, st1)
              else
                match findPermImm? natural target with
                | some imm => some (st1.addNode (.vshuf loadId imm) target)
                | none => none
            else none
          else none
      | some (.const 0), some (.const 0), some (.const 0), some (.const 0) =>
          some (st.addNode .vzero target)
      | some (.ror a0 k0), some (.ror a1 k1), some (.ror a2 k2), some (.ror a3 k3) =>
          if k0 == k1 && k1 == k2 && k2 == k3 && 0 < k0 && k0 < 32 then do
            let (aId, st1) ← buildVecMulti numDst srcCount dag hs dstReadMask srcReadMask fuel ⟨a0, a1, a2, a3⟩ st
            some (st1.addNode (.vror aId (UInt8.ofNat k0)) target)
          else none
      | some (.shl a0 k0), some (.shl a1 k1), some (.shl a2 k2), some (.shl a3 k3) =>
          if k0 == k1 && k1 == k2 && k2 == k3 && k0 < 32 then do
            let (aId, st1) ← buildVecMulti numDst srcCount dag hs dstReadMask srcReadMask fuel ⟨a0, a1, a2, a3⟩ st
            some (st1.addNode (.vshift .pslld aId (UInt8.ofNat k0)) target)
          else none
      | some (.shr a0 k0), some (.shr a1 k1), some (.shr a2 k2), some (.shr a3 k3) =>
          if k0 == k1 && k1 == k2 && k2 == k3 && k0 < 32 then do
            let (aId, st1) ← buildVecMulti numDst srcCount dag hs dstReadMask srcReadMask fuel ⟨a0, a1, a2, a3⟩ st
            some (st1.addNode (.vshift .psrld aId (UInt8.ofNat k0)) target)
          else none
      | some (.bin op0 a0 b0), some (.bin op1 a1 b1), some (.bin op2 a2 b2), some (.bin op3 a3 b3) =>
          if op0 == op1 && op1 == op2 && op2 == op3 then
            let ((x0, y0), (x1, y1), (x2, y2), (x3, y3)) :=
              if op0.isComm then
                (alignCommPair hs a0 b0, alignCommPair hs a1 b1,
                 alignCommPair hs a2 b2, alignCommPair hs a3 b3)
              else
                ((a0, b0), (a1, b1), (a2, b2), (a3, b3))
            do
              let (aId, st1) ← buildVecMulti numDst srcCount dag hs dstReadMask srcReadMask fuel ⟨x0, x1, x2, x3⟩ st
              let (bId, st2) ← buildVecMulti numDst srcCount dag hs dstReadMask srcReadMask fuel ⟨y0, y1, y2, y3⟩ st1
              some (st2.addNode (.vbin op0 aId bId) target)
          else none
      | _, _, _, _ => none

def computeLastUsesMulti (vnodes : Array (MVNode × Row4 Nat)) (stores : List (Nat × Nat)) : Array Nat :=
  let init := Array.replicate vnodes.size 0
  let s1 := (List.range vnodes.size).foldl (init := init) fun lu idx =>
    match vnodes[idx]? with
    | none => lu
    | some (vn, _) =>
        match vn with
        | .vloadDst _ | .vloadSrc _ | .vzero => lu
        | .vbin _ a b => (lu.set! a (max (lu.getD a 0) idx)).set! b (max (lu.getD b 0) idx)
        | .vshift _ a _ | .vror a _ | .vshuf a _ => lu.set! a (max (lu.getD a 0) idx)
  stores.foldl (init := s1) fun lu (_, nid) => lu.set! nid vnodes.size

def emitVNodesMulti (L : MultiLayout) (vnodes : Array (MVNode × Row4 Nat))
    (stores : List (Nat × Nat)) : Option (List (VecInst VReg)) := do
  let lastUse := computeLastUsesMulti vnodes stores
  let mut regOf : Array (Option X86.XMM) := Array.replicate vnodes.size none
  let mut free : List X86.XMM := allocXmms
  let mut out : Array (VecInst VReg) := #[]
  for idx in List.range vnodes.size do
    let some (vn, _) := vnodes[idx]? | none
    let takeFree (f : List X86.XMM) : Option (X86.XMM × List X86.XMM) :=
      match f with
      | r :: rs => some (r, rs)
      | [] => none
    let freeIfDead (nid : Nat) (keep : X86.XMM) (ro : Array (Option X86.XMM)) (f : List X86.XMM) :
        List X86.XMM :=
      if lastUse.getD nid 0 == idx then
        match ro.getD nid none with
        | some r => if r != keep && !f.contains r then r :: f else f
        | none => f
      else f
    match vn with
    | .vloadDst r =>
        let some off := L.dstRows[r]? | none
        let (dst, f') ← takeFree free
        free := f'
        regOf := regOf.set! idx (some dst)
        out := out.push (.vload128 dst (L.dstRowAmode off))
    | .vloadSrc k =>
        let (dst, f') ← takeFree free
        free := f'
        regOf := regOf.set! idx (some dst)
        out := out.push (.vload128 dst (L.srcRowAmode k))
    | .vzero =>
        let (dst, f') ← takeFree free
        free := f'
        regOf := regOf.set! idx (some dst)
        out := out.push (.vzero dst)
    | .vshuf a imm =>
        let some ra := regOf.getD a none | none
        let (dst, f') ←
          if lastUse.getD a 0 == idx then some (ra, free)
          else takeFree free
        free := f'
        regOf := regOf.set! idx (some dst)
        out := out.push (.vpshufd dst ra imm)
        free := freeIfDead a dst regOf free
    | .vshift op a k =>
        let some ra := regOf.getD a none | none
        let (dst, f', needMov) ←
          if lastUse.getD a 0 == idx then some (ra, free, false)
          else do let (d, f1) ← takeFree free; some (d, f1, true)
        free := f'
        regOf := regOf.set! idx (some dst)
        if needMov then out := out.push (.vmov dst ra)
        out := out.push (.vshift op dst k)
        free := freeIfDead a dst regOf free
    | .vror a k =>
        let some ra := regOf.getD a none | none
        let (dst, f', needMov) ←
          if lastUse.getD a 0 == idx then some (ra, free, false)
          else do let (d, f1) ← takeFree free; some (d, f1, true)
        free := f'
        regOf := regOf.set! idx (some dst)
        if needMov then out := out.push (.vmov dst ra)
        let kNat := k.toNat
        out := out.push (.vmov .xmm15 dst)
        out := out.push (.vshift .psrld dst k)
        out := out.push (.vshift .pslld .xmm15 (UInt8.ofNat (32 - kNat)))
        out := out.push (.vbin .por dst .xmm15)
        free := freeIfDead a dst regOf free
    | .vbin op a b =>
        let some ra := regOf.getD a none | none
        let some rb := regOf.getD b none | none
        if lastUse.getD a 0 == idx && a != b then
          regOf := regOf.set! idx (some ra)
          out := out.push (.vbin op.toVecBinOp ra rb)
          free := freeIfDead b ra regOf free
        else if op.isComm && lastUse.getD b 0 == idx && a != b then
          regOf := regOf.set! idx (some rb)
          out := out.push (.vbin op.toVecBinOp rb ra)
          free := freeIfDead a rb regOf free
        else if lastUse.getD a 0 == idx && a == b then
          regOf := regOf.set! idx (some ra)
          out := out.push (.vbin op.toVecBinOp ra ra)
        else
          let (dst, f') ← takeFree free
          free := f'
          regOf := regOf.set! idx (some dst)
          out := out.push (.vmov dst ra)
          out := out.push (.vbin op.toVecBinOp dst rb)
          free := freeIfDead a dst regOf free
          free := freeIfDead b dst regOf free
  for (r, nid) in stores do
    let some off := L.dstRows[r]? | none
    let some rx := regOf.getD nid none | none
    out := out.push (.vstore128 (L.dstRowAmode off) rx)
  some out.toList

def slpSynthesizeMulti (L : MultiLayout) (slice : List (Inst VReg)) :
    Option (List (VecInst VReg)) := do
  let sc ← symExecScalarMulti L slice
  let (_, dstRows0, _) := initMultiDag L.dstRows.size L.srcCount
  let hs := computeShapeHashesMulti L.dstRows.size sc.dag
  let fuel := sc.dag.size * 2 + 32
  let mut bst : MBuildState := { vnodes := #[], byExact := [], bySorted := [] }
  let mut stores : List (Nat × Nat) := []
  for r in List.range L.dstRows.size do
    let some cur := sc.dstMem[r]? | none
    let some orig := dstRows0[r]? | none
    if cur != orig then
      guard ((sc.dstWriteMask.getD r ⟨false, false, false, false⟩).allBool)
      let (nid, bst') ← buildVecMulti L.dstRows.size L.srcCount sc.dag hs sc.dstReadMask sc.srcReadMask fuel cur bst
      bst := bst'
      stores := stores ++ [(r, nid)]
  guard (!stores.isEmpty)
  emitVNodesMulti L bst.vnodes stores

/-! ## 4. Layout inference, guard emission & whole-function rewrite -/

/-- Extract `(amode, isStore)` from a 32-bit scalar memory instruction. -/
def instMem32Kind? : Inst VReg → Option (Amode VReg × Bool)
  | .op o [_] [.m am] =>
      if o == { mn := .mov, w := .w32, form := .RM, src := .w32 } then some (am, false) else none
  | .op o [] [.m am, .r _] =>
      if o == { mn := .mov, w := .w32, form := .MR, src := .w32 } then some (am, true) else none
  | .op o [] [.m am, .i _] =>
      if o == { mn := .mov, w := .w32, form := .MI, src := .w32 } then some (am, true) else none
  | .op o [_] [.r _, .m am] =>
      if o.w == .w32 && o.src == .w32 && o.form == .RM && (U32BinOp.ofMnemonic? o.mn).isSome then
        some (am, false)
      else none
  | _ => none

/-- Infer a two-region or indexed `MultiLayout` for `slice`. -/
def inferMultiLayout? (slice : List (Inst VReg)) : Option MultiLayout := do
  let mems := slice.filterMap instMem32Kind?
  -- Destination prefix comes from the first 32-bit store
  let some (firstStore, _) := mems.find? (·.2) | none
  let dst : AddrPrefix := { base := firstStore.base, index := firstStore.index }
  let dstDisps := mems.foldl (init := []) fun acc (am, _) =>
    if am.base == dst.base && am.index == dst.index then insertInt32 am.disp acc else acc
  let dstRows := (groupRows dstDisps).toArray
  guard (rowOffsOk dstRows)
  -- Check for a second (read-only) prefix
  let otherMems := mems.filter fun (am, _) => am.base != dst.base || am.index != dst.index
  if otherMems.isEmpty then
    -- Single-prefix case: only run here when indexed (unindexed handled by RegSimd)
    guard dst.index.isSome
    let L : MultiLayout := { dst, dstRows, src := dst, srcDisp0 := 0, srcCount := 0 }
    guard L.ok
    some L
  else
    -- All non-dst accesses must be read-only under one common `src` prefix
    guard (otherMems.all fun (_, isSt) => !isSt)
    let some (firstSrc, _) := otherMems.head? | none
    let src : AddrPrefix := { base := firstSrc.base, index := firstSrc.index }
    guard (otherMems.all fun (am, _) => am.base == src.base && am.index == src.index)
    let srcDisps := otherMems.foldl (init := []) fun acc (am, _) => insertInt32 am.disp acc
    let some dMin := srcDisps.head? | none
    let some dMax := srcDisps.getLast? | none
    let span := dMax.toInt - dMin.toInt
    guard (decide (0 ≤ span) && decide (span % 4 == 0))
    let srcCount := (span / 4).toNat + 1
    let L : MultiLayout := { dst, dstRows, src, srcDisp0 := dMin, srcCount }
    guard L.ok
    some L

structure MultiPlan where
  pfx : List (Inst VReg)
  slice : List (Inst VReg)
  vec : List (VecInst VReg)
  sfx : List (Inst VReg)
  layout : MultiLayout
  dead : List VReg
  needsGuard : Bool

def findBlockPlanMulti (b : Block VReg) : Option MultiPlan :=
  let body := b.body.toList
  let runs := findEligibleRuns body
  runs.findSome? fun (rawStart, rawRun) => do
    let (startIdx, run) := trimRunToMem32 rawStart rawRun
    guard (8 ≤ run.length)
    let L ← inferMultiLayout? run
    let vec ← slpSynthesizeMulti L run
    let dead := sliceDefs run
    let needsGuard ← validateMultiSlice L run vec dead
    let cost := vec.length + if needsGuard then 4 else 0
    guard (cost < run.length)
    let pfx := body.take startIdx
    let sfx := body.drop (startIdx + run.length)
    guard (body == pfx ++ run ++ sfx)
    some { pfx, slice := run, vec, sfx, layout := L, dead, needsGuard }

/-- Collect the maximum `VReg` occurring anywhere in `f`. -/
def maxVRegList (xs : List VReg) (acc : Nat) : Nat :=
  xs.foldl (fun m v => max m v) acc

def maxVRegFunc (f : Func VReg) : Nat :=
  let m0 := maxVRegList f.params 0
  f.blocks.toList.foldl (init := m0) fun m b =>
    let m1 := maxVRegList b.params m
    let m2 := b.body.toList.foldl (init := m1) fun acc i =>
      maxVRegList i.defs (maxVRegList i.uses acc)
    maxVRegList b.term.uses (maxVRegList b.term.edgeUses m2)

/-- Non-overlap guard instructions (`t1 := lea dstEnd; t2 := lea srcStart; t3 := t1 - t2`). -/
def guardInsts (L : MultiLayout) (t1 t2 t3 : VReg) : List (Inst VReg) :=
  [ .op leaRow [t1] [.m L.guardDstEndAmode],
    .op leaRow [t2] [.m L.guardSrcStartAmode],
    .op (row .sub .w64 .MR) [t3] [.r t1, .r t2] ]

/-- Non-overlap guard terminator (`cmp t3, dstSpan + srcSpan - 1; jae fast else slow`). -/
def guardTerm (L : MultiLayout) (t3 : VReg) (fastLabel slowLabel : Label) : Term VReg :=
  .jcc (row .cmp .w64 .MI) [.r t3, .i (UInt64.ofNat (L.dstSpan + L.srcSpan - 1))] []
    .unsignedGe { target := fastLabel } { target := slowLabel }

/-- Monotonic label shift inserting 3 blocks immediately after `l0`. -/
def shiftLabel (l0 : Label) (t : Label) : Label :=
  if t ≤ l0 then t else t + 3

def mapEdge (g : Label → Label) (e : Edge VReg) : Edge VReg :=
  { e with target := g e.target }

def mapTerm (g : Label → Label) : Term VReg → Term VReg
  | .jmp e => .jmp (mapEdge g e)
  | .jcc p args defs c t f => .jcc p args defs c (mapEdge g t) (mapEdge g f)
  | .ret xs => .ret xs
  | .tail fn xs => .tail fn xs
  | .fail r => .fail r
  | .trap => .trap

def planAvoidsMulti (dead : List VReg) : Block VReg × Option MultiPlan → Bool
  | (b, none) => blockAvoids dead b
  | (b, some sp) =>
      instsAvoid dead sp.pfx &&
      instsAvoid dead (sp.vec.map Inst.vec) &&
      sp.layout.dst.uses.all (fun r => !dead.contains r) &&
      (sp.layout.srcCount == 0 || sp.layout.src.uses.all (fun r => !dead.contains r)) &&
      instsAvoid dead sp.sfx &&
      termAvoids dead b.term

/-- Fast O(n) pre-filter: at least 8 32-bit scalar memory ops in some block. -/
def hasCandidate (f : Func VReg) : Bool :=
  f.blocks.toList.any fun b =>
    let cnt := b.body.toList.foldl (init := 0) fun c i =>
      if (instMem32? i).isSome then c + 1 else c
    8 ≤ cnt

/-- Apply a non-guarded plan in place to a single block. -/
def applyNoGuard (remap : Label → Label) : Block VReg × Option MultiPlan → Block VReg
  | (b, none) => { b with term := mapTerm remap b.term }
  | (b, some sp) =>
      if sp.needsGuard then { b with term := mapTerm remap b.term }
      else { b with body := (sp.pfx ++ sp.vec.map Inst.vec ++ sp.sfx).toArray,
                    term := mapTerm remap b.term }

/-- Rewrite a single function using certified multi-base / indexed 128-bit SLP.
Supports arbitrary unguarded blocks plus at most one guarded split block per
pass, preserving the exact identity clock map (`Sem.Sim Eq id`). -/
def optFunc (f : Func VReg) : Func VReg :=
  if funcHasVec f || !hasCandidate f then f
  else
    let plans := f.blocks.toList.map fun b => (b, findBlockPlanMulti b)
    if plans.all (fun p => p.2.isNone) then f
    else
      -- Pick at most one guarded block (first index with needsGuard = true)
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
      let maxV := maxVRegFunc f
      let t1 : VReg := maxV + 1
      let t2 : VReg := maxV + 2
      let t3 : VReg := maxV + 3
      let deadBase := effPlans.flatMap fun p => match p.2 with | some sp => sp.dead | none => []
      let dead := match guardIdx? with | some _ => t1 :: t2 :: t3 :: deadBase | none => deadBase
      if !effPlans.all (planAvoidsMulti dead) then f
      else
        match guardIdx? with
        | none =>
            { f with blocks := (effPlans.map (applyNoGuard id)).toArray }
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
                          body := (sp.pfx ++ guardInsts sp.layout t1 t2 t3).toArray
                          term := guardTerm sp.layout t3 (l0 + 1) (l0 + 2)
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
                      [applyNoGuard remap (b, some sp)]
                | some (b, none) =>
                    [applyNoGuard remap (b, none)]
            { f with blocks := newBlocks.toArray }

def optProgram (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map optFunc).toArray }

end IxCC.Xv.Select.RegSimdMulti
