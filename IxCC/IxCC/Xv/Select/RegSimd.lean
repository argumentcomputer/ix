import IxCC.Xv.Select.Basic
import IxCC.Xv.Select.IsaTarget

/-!
# Register-resident 128-bit SSE2 SLP vectorization (`Xv.Select.RegSimd`)

A pure, kernel-evaluable post-selection pass on `Xv.Func VReg` that vectorizes
straight-line 4-lane `u32` scalar slices operating on disjoint 16-byte rows
under a common base address into register-resident 128-bit `Inst.vec`
sequences (`movdqu`, `movdqa`, `pxor`, `por`, `pand`, `paddd`, `psubd`,
`pslld`, `psrld`, `pshufd`) over `xmm0..xmm15`.

## Architecture (Certified Translation Validation)
1. **Hash-consed 32-bit lane DAG (`LaneDag`)**: canonicalizes commutative
   32-bit binary operations (`add`, `xor`, `or`, `and`) by operand index order
   and normalizes `(x >>> k) ||| (x <<< (32 - k))` to `ror x k`.
2. **Trusted symbolic equivalence validator (`validateVecSlice`)**:
   symbolically executes both the original scalar slice and the candidate
   `VecInst` sequence into a shared `LaneDag`, checking:
   - static 16-byte row disjointness (`rowOffsOk`),
   - base-register preservation and dead-register containment,
   - full 4-lane read/write permission coverage for every `vload128`/`vstore128`,
   - exact `NodeId` equality of every final `(row, lane)` memory word.
3. **Untrusted general 4-lane SLP synthesizer (`slpSynthesize`)**:
   builds a permutation-deduplicated 4-lane vector DAG with lane-oblivious
   structural shape alignment (`shapeHash`) and `pshufd` cross-lane
   permutations, allocates `xmm0..xmm14` with in-place last-use reuse
   (`xmm15` reserved as rotate scratch), and gates every rewrite on
   `validateVecSlice` and function-wide `blockAvoids`.

Because every rewrite is validated by `validateVecSlice` and `blockAvoids`,
the correctness proof (`Xv.Select.Proof.RegSimd`) depends ONLY on the
validator and needs zero soundness proofs for the untrusted SLP heuristics. -/

namespace IxCC.Xv.Select.RegSimd

open IxCC.Lir (VReg Label Word)

/-! ## 1. Canonical hash-consed 32-bit lane DAG -/

inductive U32BinOp where
  | add | sub | xor | or | and
  deriving DecidableEq, BEq, Repr, Inhabited

namespace U32BinOp

def isComm : U32BinOp → Bool
  | .add | .xor | .or | .and => true
  | .sub => false

def eval : U32BinOp → UInt32 → UInt32 → UInt32
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .xor, a, b => a ^^^ b
  | .or, a, b => a ||| b
  | .and, a, b => a &&& b

def toVecBinOp : U32BinOp → X86.VecBinOp
  | .add => .paddd
  | .sub => .psubd
  | .xor => .pxor
  | .or => .por
  | .and => .pand

def ofVecBinOp? : X86.VecBinOp → Option U32BinOp
  | .paddd => some .add
  | .psubd => some .sub
  | .pxor => some .xor
  | .por => some .or
  | .pand => some .and
  | _ => none

def ofMnemonic? : X86.Mnemonic → Option U32BinOp
  | .add => some .add
  | .sub => some .sub
  | .xor => some .xor
  | .or => some .or
  | .and => some .and
  | _ => none

def toNat : U32BinOp → Nat
  | .add => 0
  | .sub => 1
  | .xor => 2
  | .or => 3
  | .and => 4

end U32BinOp

/-- One node of a hash-consed 32-bit lane expression DAG. -/
inductive LaneNode where
  | row (r : Nat) (lane : Fin 4)
  | const (v : UInt32)
  | bin (op : U32BinOp) (a b : Nat)
  | shl (a : Nat) (k : Nat)
  | shr (a : Nat) (k : Nat)
  | ror (a : Nat) (k : Nat)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Right-rotate a 32-bit word by `k` bits (`k < 32`). -/
def ror32 (x : UInt32) (k : Nat) : UInt32 :=
  let s := k % 32
  if s == 0 then x
  else (x >>> UInt32.ofNat s) ||| (x <<< UInt32.ofNat (32 - s))

/-- Hash-consed array of `LaneNode`s where every child index is strictly smaller
than its parent's index. -/
abbrev LaneDag := Array LaneNode

namespace LaneDag

/-- Intern a node in `dag`, returning its index and updated `dag`. -/
def intern (dag : LaneDag) (nd : LaneNode) : Nat × LaneDag :=
  match dag.findIdx? (· == nd) with
  | some idx => (idx, dag)
  | none => (dag.size, dag.push nd)

def mkRow (dag : LaneDag) (r : Nat) (lane : Fin 4) : Nat × LaneDag :=
  dag.intern (.row r lane)

def mkConst (dag : LaneDag) (v : UInt32) : Nat × LaneDag :=
  dag.intern (.const v)

def mkShl (dag : LaneDag) (a : Nat) (k : Nat) : Nat × LaneDag :=
  let s := k % 32
  if s == 0 then (a, dag) else dag.intern (.shl a s)

def mkShr (dag : LaneDag) (a : Nat) (k : Nat) : Nat × LaneDag :=
  let s := k % 32
  if s == 0 then (a, dag) else dag.intern (.shr a s)

def mkRor (dag : LaneDag) (a : Nat) (k : Nat) : Nat × LaneDag :=
  let s := k % 32
  if s == 0 then (a, dag) else dag.intern (.ror a s)

/-- Canonical binary constructor: commutes operand indices for commutative ops
and normalizes `(x >>> k) ||| (x <<< (32 - k))` to `ror x k`. -/
def mkBin (dag : LaneDag) (op : U32BinOp) (a b : Nat) : Nat × LaneDag :=
  match op with
  | .or =>
      match dag[a]?, dag[b]? with
      | some (.shr x k), some (.shl y j) =>
          if x == y && 0 < k && k < 32 && j == 32 - k then dag.mkRor x k
          else
            let (l, r) := if b < a then (b, a) else (a, b)
            dag.intern (.bin .or l r)
      | some (.shl y j), some (.shr x k) =>
          if x == y && 0 < k && k < 32 && j == 32 - k then dag.mkRor x k
          else
            let (l, r) := if b < a then (b, a) else (a, b)
            dag.intern (.bin .or l r)
      | _, _ =>
          let (l, r) := if b < a then (b, a) else (a, b)
          dag.intern (.bin .or l r)
  | _ =>
      let (l, r) := if op.isComm && b < a then (b, a) else (a, b)
      dag.intern (.bin op l r)

/-- Evaluate one `LaneNode` given already-evaluated values for all smaller IDs. -/
def evalNode (init : Nat → Fin 4 → UInt32) (vals : Array UInt32) : LaneNode → UInt32
  | .row r lane => init r lane
  | .const v => v
  | .bin op a b => op.eval (vals.getD a 0) (vals.getD b 0)
  | .shl a k => (vals.getD a 0) <<< UInt32.ofNat k
  | .shr a k => (vals.getD a 0) >>> UInt32.ofNat k
  | .ror a k => ror32 (vals.getD a 0) k

/-- Evaluate every node in `dag` in a single forward pass. -/
def eval (dag : LaneDag) (init : Nat → Fin 4 → UInt32) : Array UInt32 :=
  dag.foldl (fun vals nd => vals.push (evalNode init vals nd)) #[]

/-- Fuel-bounded constant evaluator for `LaneDag` nodes independent of `init`. -/
def evalConst? (dag : LaneDag) : Nat → Nat → Option UInt32
  | 0, _ => none
  | fuel + 1, id =>
      match dag[id]? with
      | some (.const v) => some v
      | some (.bin op a b) => do
          let va ← dag.evalConst? fuel a
          let vb ← dag.evalConst? fuel b
          some (op.eval va vb)
      | some (.shl a k) => do
          let va ← dag.evalConst? fuel a
          some (va <<< UInt32.ofNat k)
      | some (.shr a k) => do
          let va ← dag.evalConst? fuel a
          some (va >>> UInt32.ofNat k)
      | some (.ror a k) => do
          let va ← dag.evalConst? fuel a
          some (ror32 va k)
      | _ => none

end LaneDag

/-- Recognize the 128-bit `pshufb` shuffle masks implementing packed 4×32-bit
right rotations by 8, 16, or 24 bits. -/
def pshufbRotCount? (m0 m1 m2 m3 : UInt32) : Option Nat :=
  if m0 == 0x00030201 && m1 == 0x04070605 && m2 == 0x080b0a09 && m3 == 0x0c0f0e0d then some 8
  else if m0 == 0x01000302 && m1 == 0x05040706 && m2 == 0x09080b0a && m3 == 0x0d0c0f0e then some 16
  else if m0 == 0x02010003 && m1 == 0x06050407 && m2 == 0x0a09080b && m3 == 0x0e0d0c0f then some 24
  else none

/-! ## 2. Static row layout & addressing helpers -/

/-- Four 32-bit lane values (node IDs or permission bits) for one 16-byte row. -/
structure Row4 (α : Type) where
  l0 : α
  l1 : α
  l2 : α
  l3 : α
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Row4

def get {α : Type} (r : Row4 α) : Fin 4 → α
  | ⟨0, _⟩ => r.l0
  | ⟨1, _⟩ => r.l1
  | ⟨2, _⟩ => r.l2
  | ⟨3, _⟩ => r.l3

def set {α : Type} (r : Row4 α) (lane : Fin 4) (v : α) : Row4 α :=
  match lane with
  | ⟨0, _⟩ => { r with l0 := v }
  | ⟨1, _⟩ => { r with l1 := v }
  | ⟨2, _⟩ => { r with l2 := v }
  | ⟨3, _⟩ => { r with l3 := v }

def allBool (r : Row4 Bool) : Bool :=
  r.l0 && r.l1 && r.l2 && r.l3

def ofFn {α : Type} (f : Fin 4 → α) : Row4 α :=
  ⟨f 0, f 1, f 2, f 3⟩

end Row4

/-- Static pairwise 16-byte disjointness check for sorted `Int32` offsets under
a single common base address (holds modulo `2^64` for every base address). -/
def rowOffsOk (rowOffs : Array Int32) : Bool :=
  decide (0 < rowOffs.size) &&
  (List.range rowOffs.size).all (fun i =>
    match rowOffs[i]? with
    | none => false
    | some oi =>
        decide (oi.toInt + 16 ≤ 2147483647) &&
        match rowOffs[i + 1]? with
        | none => true
        | some oj => decide (oi.toInt + 16 ≤ oj.toInt)) &&
  match rowOffs[0]?, rowOffs[rowOffs.size - 1]? with
  | some o0, some oLast => decide (oLast.toInt - o0.toInt ≤ 2147483647)
  | _, _ => false

/-- Check whether `am` addresses lane `lane` (`0..3`) of some row `r < rowOffs.size`. -/
def lookupLane (base : Option (Base VReg)) (rowOffs : Array Int32) (am : Amode VReg) :
    Option (Nat × Fin 4) :=
  if am.base != base || am.index.isSome then none
  else
    let rec go : Nat → Option (Nat × Fin 4)
      | 0 => none
      | n + 1 =>
          let r := rowOffs.size - (n + 1)
          match rowOffs[r]? with
          | none => go n
          | some off =>
              let d := am.disp.toInt - off.toInt
              if d == 0 then some (r, ⟨0, by decide⟩)
              else if d == 4 then some (r, ⟨1, by decide⟩)
              else if d == 8 then some (r, ⟨2, by decide⟩)
              else if d == 12 then some (r, ⟨3, by decide⟩)
              else go n
    go rowOffs.size

/-- Check whether `am` addresses the 16-byte start of some row `r < rowOffs.size`. -/
def lookupRow (base : Option (Base VReg)) (rowOffs : Array Int32) (am : Amode VReg) :
    Option Nat :=
  if am.base != base || am.index.isSome then none
  else
    let rec go : Nat → Option Nat
      | 0 => none
      | n + 1 =>
          let r := rowOffs.size - (n + 1)
          match rowOffs[r]? with
          | none => go n
          | some off => if am.disp == off then some r else go n
    go rowOffs.size

/-- Construct the canonical `Amode` for row `r`. -/
def rowAmode (base : Option (Base VReg)) (off : Int32) : Amode VReg :=
  { base, index := none, disp := off }

/-! ## 3. Symbolic scalar & vector execution (Trusted Validator Core) -/

/-- Small association-list register environment mapping `VReg` to `LaneDag` IDs. -/
abbrev SymRegs := List (VReg × Nat)

def SymRegs.get? (rs : SymRegs) (v : VReg) : Option Nat :=
  match rs with
  | [] => none
  | (k, id) :: rest => if k == v then some id else SymRegs.get? rest v

def SymRegs.set (rs : SymRegs) (v : VReg) (id : Nat) : SymRegs :=
  (v, id) :: rs

/-- Initial symbolic row memory (`Row4 Nat`) and initial `LaneDag` populated
with `(row r l)` nodes for `r < numRows`, `l ∈ 0..3`. -/
def initRowsDag (numRows : Nat) : LaneDag × Array (Row4 Nat) :=
  (List.range numRows).foldl (init := (#[], #[])) fun (dag, rows) r =>
    let (n0, dag) := dag.mkRow r ⟨0, by decide⟩
    let (n1, dag) := dag.mkRow r ⟨1, by decide⟩
    let (n2, dag) := dag.mkRow r ⟨2, by decide⟩
    let (n3, dag) := dag.mkRow r ⟨3, by decide⟩
    (dag, rows.push ⟨n0, n1, n2, n3⟩)

structure SymScalarState where
  dag : LaneDag
  regs : SymRegs
  mem : Array (Row4 Nat)
  readMask : Array (Row4 Bool)
  writeMask : Array (Row4 Bool)

def markMask (arr : Array (Row4 Bool)) (r : Nat) (lane : Fin 4) : Array (Row4 Bool) :=
  match arr[r]? with
  | none => arr
  | some row => arr.set! r (row.set lane true)

def setRowMem (arr : Array (Row4 Nat)) (r : Nat) (lane : Fin 4) (id : Nat) : Array (Row4 Nat) :=
  match arr[r]? with
  | none => arr
  | some row => arr.set! r (row.set lane id)

def getRowMem? (arr : Array (Row4 Nat)) (r : Nat) (lane : Fin 4) : Option Nat :=
  (arr[r]?).map (·.get lane)

/-- Symbolically execute one scalar 32-bit/move/zero `Inst VReg`. Returns `none`
on any unrecognized instruction, unmapped register, or out-of-region memory access. -/
def symStepScalar (base : Option (Base VReg)) (rowOffs : Array Int32)
    (st : SymScalarState) : Inst VReg → Option SymScalarState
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
        let (r, lane) ← lookupLane base rowOffs am
        let id ← getRowMem? st.mem r lane
        some { st with regs := st.regs.set dst id, readMask := markMask st.readMask r lane }
      else none
  | .op o [] [.m am, .r src] =>
      if o == { mn := .mov, w := .w32, form := .MR, src := .w32 } then do
        let (r, lane) ← lookupLane base rowOffs am
        let id ← st.regs.get? src
        some { st with mem := setRowMem st.mem r lane id, writeMask := markMask st.writeMask r lane }
      else none
  | .op o [] [.m am, .i c] =>
      if o == { mn := .mov, w := .w32, form := .MI, src := .w32 } then do
        let (r, lane) ← lookupLane base rowOffs am
        let (id, dag) := st.dag.mkConst c.toUInt32
        some { st with dag, mem := setRowMem st.mem r lane id, writeMask := markMask st.writeMask r lane }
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
        let (r, lane) ← lookupLane base rowOffs am
        let ib ← getRowMem? st.mem r lane
        let (id, dag) := st.dag.mkBin bop ia ib
        some { st with dag, regs := st.regs.set dst id, readMask := markMask st.readMask r lane }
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

def symExecScalar (base : Option (Base VReg)) (rowOffs : Array Int32)
    (slice : List (Inst VReg)) : Option SymScalarState :=
  let (dag0, rows0) := initRowsDag rowOffs.size
  let falses := Array.replicate rowOffs.size (Row4.mk false false false false)
  let init : SymScalarState := { dag := dag0, regs := [], mem := rows0, readMask := falses, writeMask := falses }
  slice.foldlM (symStepScalar base rowOffs) init

/-- Symbolic state for executing a candidate `List (VecInst VReg)`. -/
structure SymVecState where
  dag : LaneDag
  xmms : Array (Option (Row4 Nat))
  mem : Array (Row4 Nat)
  readRows : Array Bool
  writeRows : Array Bool

def symXmmGet (xmms : Array (Option (Row4 Nat))) (r : X86.XMM) : Option (Row4 Nat) :=
  (xmms[X86.xmmIndex r]?).join

def symXmmSet (xmms : Array (Option (Row4 Nat))) (r : X86.XMM) (v : Row4 Nat) :
    Array (Option (Row4 Nat)) :=
  xmms.set! (X86.xmmIndex r) (some v)

/-- Symbolically execute one `VecInst VReg` into the shared `LaneDag`. -/
def symStepVec (base : Option (Base VReg)) (rowOffs : Array Int32)
    (st : SymVecState) : VecInst VReg → Option SymVecState
  | .vload128 dst src => do
      let r ← lookupRow base rowOffs src
      let row ← st.mem[r]?
      some { st with xmms := symXmmSet st.xmms dst row, readRows := st.readRows.set! r true }
  | .vstore128 dst src => do
      guard (!dst.hitsProtectedCtx 16)
      let r ← lookupRow base rowOffs dst
      let row ← symXmmGet st.xmms src
      some { st with mem := st.mem.set! r row, writeRows := st.writeRows.set! r true }
  | .vmov dst src => do
      let row ← symXmmGet st.xmms src
      some { st with xmms := symXmmSet st.xmms dst row }
  | .vzero dst =>
      let (z, dag) := st.dag.mkConst 0
      some { st with dag, xmms := symXmmSet st.xmms dst ⟨z, z, z, z⟩ }
  | .vbin op dst src =>
      match op with
      | .pcmpeqd => do
          guard (dst == src)
          let _ ← symXmmGet st.xmms dst
          let (ones, dag) := st.dag.mkConst 0xffffffff
          some { st with dag, xmms := symXmmSet st.xmms dst ⟨ones, ones, ones, ones⟩ }
      | .punpckldq => do
          let a ← symXmmGet st.xmms dst
          let b ← symXmmGet st.xmms src
          some { st with xmms := symXmmSet st.xmms dst ⟨a.l0, b.l0, a.l1, b.l1⟩ }
      | .pshufb => do
          let a ← symXmmGet st.xmms dst
          let m ← symXmmGet st.xmms src
          let fuel := st.dag.size + 1
          let m0 ← st.dag.evalConst? fuel m.l0
          let m1 ← st.dag.evalConst? fuel m.l1
          let m2 ← st.dag.evalConst? fuel m.l2
          let m3 ← st.dag.evalConst? fuel m.l3
          let k ← pshufbRotCount? m0 m1 m2 m3
          let (n0, dag) := st.dag.mkRor a.l0 k
          let (n1, dag) := dag.mkRor a.l1 k
          let (n2, dag) := dag.mkRor a.l2 k
          let (n3, dag) := dag.mkRor a.l3 k
          some { st with dag, xmms := symXmmSet st.xmms dst ⟨n0, n1, n2, n3⟩ }
      | _ => do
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

def symExecVec (base : Option (Base VReg)) (rowOffs : Array Int32)
    (dag0 : LaneDag) (rows0 : Array (Row4 Nat)) (vec : List (VecInst VReg)) :
    Option SymVecState :=
  let init : SymVecState :=
    { dag := dag0
      xmms := Array.replicate 16 none
      mem := rows0
      readRows := Array.replicate rowOffs.size false
      writeRows := Array.replicate rowOffs.size false }
  vec.foldlM (symStepVec base rowOffs) init

/-- Whether `base` is untouched by `slice` and disjoint from `dead`. -/
def baseSafe (base : Option (Base VReg)) (slice : List (Inst VReg)) (dead : List VReg) : Bool :=
  match base with
  | some (.r br) => !dead.contains br && slice.all fun i => !i.defs.contains br
  | _ => true

/-- Whether all definitions in `slice` are contained in `dead`. -/
def defsInDead (slice : List (Inst VReg)) (dead : List VReg) : Bool :=
  slice.all fun i => i.defs.all fun d => dead.contains d

/-- **Trusted symbolic equivalence validator**: returns `true` only when
replacing `slice` by `vec.map Inst.vec` preserves exact final memory and all
non-`dead` registers on every non-stuck execution of `slice`. -/
def validateVecSlice (base : Option (Base VReg)) (rowOffs : Array Int32)
    (slice : List (Inst VReg)) (vec : List (VecInst VReg)) (dead : List VReg) : Bool :=
  if !rowOffsOk rowOffs || !baseSafe base slice dead || !defsInDead slice dead then false
  else
    let (dagInit, rowsInit) := initRowsDag rowOffs.size
    match symExecScalar base rowOffs slice with
    | none => false
    | some sc =>
        match symExecVec base rowOffs sc.dag rowsInit vec with
        | none => false
        | some vc =>
            let _ := dagInit
            (List.range rowOffs.size).all fun r =>
              let rOk := !vc.readRows.getD r false || (sc.readMask.getD r ⟨false, false, false, false⟩).allBool
              let wOk := !vc.writeRows.getD r false || (sc.writeMask.getD r ⟨false, false, false, false⟩).allBool
              let mOk :=
                match sc.mem[r]?, vc.mem[r]? with
                | some sr, some vr => sr == vr
                | _, _ => false
              rOk && wOk && mOk

/-! ## 4. Untrusted general 4-lane SLP vectorizer & XMM allocator -/

/-- Lane-oblivious structural hash of every node in `dag`, used to align
commutative operands identically across all 4 lanes. -/
def computeShapeHashes (dag : LaneDag) : Array UInt64 :=
  dag.toList.foldl (init := #[]) fun hs nd =>
    let mix (a b : UInt64) : UInt64 := (a * 0x9e3779b97f4a7c15) ^^^ (b + 0x517cc1b727220a95)
    let h := match nd with
      | .row r _ => mix 1 (UInt64.ofNat r)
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

/-- Sort 4 `Nat`s ascending for permutation-invariant 4-lane CSE keys. -/
def sort4 (r : Row4 Nat) : Row4 Nat :=
  let (a, b) := if r.l0 ≤ r.l1 then (r.l0, r.l1) else (r.l1, r.l0)
  let (c, d) := if r.l2 ≤ r.l3 then (r.l2, r.l3) else (r.l3, r.l2)
  let (a, c) := if a ≤ c then (a, c) else (c, a)
  let (b, d) := if b ≤ d then (b, d) else (d, b)
  let (b, c) := if b ≤ c then (b, c) else (c, b)
  ⟨a, b, c, d⟩

/-- Find a `pshufd` immediate `imm8` permuting `src` to `dst`, if one exists. -/
def findPermImm? (src dst : Row4 Nat) : Option UInt8 :=
  let findLane (target : Nat) : Option Nat :=
    if src.l0 == target then some 0
    else if src.l1 == target then some 1
    else if src.l2 == target then some 2
    else if src.l3 == target then some 3
    else none
  do
    let j0 ← findLane dst.l0
    let j1 ← findLane dst.l1
    let j2 ← findLane dst.l2
    let j3 ← findLane dst.l3
    some (UInt8.ofNat (j0 + 4 * j1 + 16 * j2 + 64 * j3))

/-- Untrusted 4-lane vector DAG operation. -/
inductive VNode where
  | vload (r : Nat)
  | vzero
  | vbin (op : U32BinOp) (a b : Nat)
  | vshift (op : X86.VecShiftOp) (a : Nat) (k : UInt8)
  | vror (a : Nat) (k : UInt8)
  | vshuf (a : Nat) (imm : UInt8)
  deriving DecidableEq, Repr, Inhabited

structure BuildState where
  vnodes : Array (VNode × Row4 Nat)
  byExact : List (Row4 Nat × Nat)
  bySorted : List (Row4 Nat × Nat)

def BuildState.addNode (st : BuildState) (vn : VNode) (lanes : Row4 Nat) : Nat × BuildState :=
  let id := st.vnodes.size
  let sorted := sort4 lanes
  let bySorted' :=
    match st.bySorted.find? (·.1 == sorted) with
    | some _ => st.bySorted
    | none => (sorted, id) :: st.bySorted
  (id, { vnodes := st.vnodes.push (vn, lanes)
         byExact := (lanes, id) :: st.byExact
         bySorted := bySorted' })

/-- Align commutative binary operands across 4 lanes using `shapeHashes`. -/
def alignCommPair (hs : Array UInt64) (a b : Nat) : Nat × Nat :=
  let ha := hs.getD a 0
  let hb := hs.getD b 0
  if hb < ha then (b, a) else (a, b)

/-- Pure lane origin of a `LaneDag` node: `.pure l` if every `.row` leaf it
reaches lies in lane `l`, `.const` if it reaches no `.row`, `.mixed` if it
combines two or more distinct lanes. -/
inductive LaneOrigin where
  | pure (l : Fin 4)
  | const
  | mixed
  deriving DecidableEq, BEq, Inhabited

def LaneOrigin.merge : LaneOrigin → LaneOrigin → LaneOrigin
  | .const, x => x
  | x, .const => x
  | .pure a, .pure b => if a == b then .pure a else .mixed
  | _, _ => .mixed

def computeLaneOrigins (dag : LaneDag) : Array LaneOrigin :=
  dag.toList.foldl (init := #[]) fun ls nd =>
    let o := match nd with
      | .row _ lane => .pure lane
      | .const _ => .const
      | .shl a _ | .shr a _ | .ror a _ => ls.getD a .mixed
      | .bin _ a b => LaneOrigin.merge (ls.getD a .mixed) (ls.getD b .mixed)
    ls.push o

/-- If all 4 lanes of `target` have pure lane origins forming a non-identity
permutation of `(0, 1, 2, 3)`, return the natural `(0, 1, 2, 3)` vector and the
`pshufd` immediate recovering `target`. -/
def canonicalLaneOrder? (origins : Array LaneOrigin) (target : Row4 Nat) :
    Option (Row4 Nat × UInt8) :=
  match origins.getD target.l0 .mixed, origins.getD target.l1 .mixed,
        origins.getD target.l2 .mixed, origins.getD target.l3 .mixed with
  | .pure p0, .pure p1, .pure p2, .pure p3 =>
      if p0.val == 0 && p1.val == 1 && p2.val == 2 && p3.val == 3 then none
      else
        let pick (k : Nat) : Option Nat :=
          if p0.val == k then some target.l0
          else if p1.val == k then some target.l1
          else if p2.val == k then some target.l2
          else if p3.val == k then some target.l3
          else none
        do
          let c0 ← pick 0
          let c1 ← pick 1
          let c2 ← pick 2
          let c3 ← pick 3
          let imm := UInt8.ofNat (p0.val + 4 * p1.val + 16 * p2.val + 64 * p3.val)
          some (⟨c0, c1, c2, c3⟩, imm)
  | _, _, _, _ => none

/-- Direct 4-lane child vectors of `target` (up to 2 children for binary ops). -/
def targetChildren (dag : LaneDag) (hs : Array UInt64) (target : Row4 Nat) : List (Row4 Nat) :=
  match dag[target.l0]?, dag[target.l1]?, dag[target.l2]?, dag[target.l3]? with
  | some (.ror a0 k0), some (.ror a1 k1), some (.ror a2 k2), some (.ror a3 k3) =>
      if k0 == k1 && k1 == k2 && k2 == k3 && 0 < k0 && k0 < 32 then [⟨a0, a1, a2, a3⟩] else []
  | some (.shl a0 k0), some (.shl a1 k1), some (.shl a2 k2), some (.shl a3 k3) =>
      if k0 == k1 && k1 == k2 && k2 == k3 && k0 < 32 then [⟨a0, a1, a2, a3⟩] else []
  | some (.shr a0 k0), some (.shr a1 k1), some (.shr a2 k2), some (.shr a3 k3) =>
      if k0 == k1 && k1 == k2 && k2 == k3 && k0 < 32 then [⟨a0, a1, a2, a3⟩] else []
  | some (.bin op0 a0 b0), some (.bin op1 a1 b1), some (.bin op2 a2 b2), some (.bin op3 a3 b3) =>
      if op0 == op1 && op1 == op2 && op2 == op3 then
        let ((x0, y0), (x1, y1), (x2, y2), (x3, y3)) :=
          if op0.isComm then
            (alignCommPair hs a0 b0, alignCommPair hs a1 b1,
             alignCommPair hs a2 b2, alignCommPair hs a3 b3)
          else
            ((a0, b0), (a1, b1), (a2, b2), (a3, b3))
        [⟨x0, x1, x2, x3⟩, ⟨y0, y1, y2, y3⟩]
      else []
  | _, _, _, _ => []

/-- If any descendant (within depth 4) of `target` is already cached in
`st.bySorted` under a rotated lane order `baseVec ≠ ch`, permute `target` to
align with `baseVec` so all intermediate nodes reuse the cached alignment with
zero redundant `pshufd`s, emitting a single `pshufd` at the top. -/
def findCachedAlignment? (dag : LaneDag) (hs : Array UInt64) (origins : Array LaneOrigin)
    (st : BuildState) (target : Row4 Nat) : Option (Row4 Nat × UInt8) :=
  let alignFrom (ch : Row4 Nat) : Option (Row4 Nat × UInt8) := do
    guard (origins.getD ch.l0 .mixed == .mixed)
    let (_, baseId) ← st.bySorted.find? (·.1 == sort4 ch)
    let (_, baseVec) ← st.vnodes[baseId]?
    guard (baseVec != ch)
    let findIdx (x : Nat) : Option (Fin 4) :=
      if ch.l0 == x then some ⟨0, by decide⟩
      else if ch.l1 == x then some ⟨1, by decide⟩
      else if ch.l2 == x then some ⟨2, by decide⟩
      else if ch.l3 == x then some ⟨3, by decide⟩
      else none
    let j0 ← findIdx baseVec.l0
    let j1 ← findIdx baseVec.l1
    let j2 ← findIdx baseVec.l2
    let j3 ← findIdx baseVec.l3
    let aligned : Row4 Nat := ⟨target.get j0, target.get j1, target.get j2, target.get j3⟩
    guard (aligned != target)
    let permImm ← findPermImm? aligned target
    some (aligned, permImm)
  let rec go : Nat → List (Row4 Nat) → Option (Row4 Nat × UInt8)
    | 0, _ => none
    | _, [] => none
    | d + 1, cur =>
        match cur.findSome? alignFrom with
        | some hit => some hit
        | none => go d (cur.flatMap (targetChildren dag hs))
  go 4 (targetChildren dag hs target)

/-- Bottom-up memoized 4-lane SLP vector DAG builder with `pshufd` reuse and
canonical lane-order alignment. -/
def buildVec (dag : LaneDag) (hs : Array UInt64) (origins : Array LaneOrigin)
    (readMask : Array (Row4 Bool)) :
    Nat → Bool → Row4 Nat → BuildState → Option (Nat × BuildState)
  | 0, _, _, _ => none
  | fuel + 1, allowAlign, target, st =>
      -- 1. Exact cache hit
      match st.byExact.find? (·.1 == target) with
      | some (_, id) => some (id, st)
      | none =>
      -- 2. Permutation cache hit (`pshufd`)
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
      -- 2b. Canonicalize pure lane-aligned vectors to natural `(0, 1, 2, 3)` order
      match canonicalLaneOrder? origins target with
      | some (canon, permImm) => do
          let (baseId, st1) ← buildVec dag hs origins readMask fuel false canon st
          some (st1.addNode (.vshuf baseId permImm) target)
      | none =>
      -- 2c. Align cross-lane vectors once to an already-cached descendant permutation
      match if allowAlign then findCachedAlignment? dag hs origins st target else none with
      | some (aligned, permImm) => do
          let (baseId, st1) ← buildVec dag hs origins readMask fuel false aligned st
          some (st1.addNode (.vshuf baseId permImm) target)
      | none =>
      -- 3. Inspect all 4 lane nodes
      match dag[target.l0]?, dag[target.l1]?, dag[target.l2]?, dag[target.l3]? with
      | some (.row r0 l0), some (.row r1 l1), some (.row r2 l2), some (.row r3 l3) =>
          if r0 == r1 && r1 == r2 && r2 == r3 && (readMask.getD r0 ⟨false, false, false, false⟩).allBool then
            let natural : Row4 Nat :=
              let baseIdx := r0 * 4
              ⟨baseIdx, baseIdx + 1, baseIdx + 2, baseIdx + 3⟩
            let (loadId, st1) :=
              match st.byExact.find? (·.1 == natural) with
              | some (_, id) => (id, st)
              | none => st.addNode (.vload r0) natural
            if l0.val == 0 && l1.val == 1 && l2.val == 2 && l3.val == 3 then
              some (loadId, st1)
            else
              let imm := UInt8.ofNat (l0.val + 4 * l1.val + 16 * l2.val + 64 * l3.val)
              some (st1.addNode (.vshuf loadId imm) target)
          else none
      | some (.const 0), some (.const 0), some (.const 0), some (.const 0) =>
          some (st.addNode .vzero target)
      | some (.ror a0 k0), some (.ror a1 k1), some (.ror a2 k2), some (.ror a3 k3) =>
          if k0 == k1 && k1 == k2 && k2 == k3 && 0 < k0 && k0 < 32 then do
            let (aId, st1) ← buildVec dag hs origins readMask fuel true ⟨a0, a1, a2, a3⟩ st
            some (st1.addNode (.vror aId (UInt8.ofNat k0)) target)
          else none
      | some (.shl a0 k0), some (.shl a1 k1), some (.shl a2 k2), some (.shl a3 k3) =>
          if k0 == k1 && k1 == k2 && k2 == k3 && k0 < 32 then do
            let (aId, st1) ← buildVec dag hs origins readMask fuel true ⟨a0, a1, a2, a3⟩ st
            some (st1.addNode (.vshift .pslld aId (UInt8.ofNat k0)) target)
          else none
      | some (.shr a0 k0), some (.shr a1 k1), some (.shr a2 k2), some (.shr a3 k3) =>
          if k0 == k1 && k1 == k2 && k2 == k3 && k0 < 32 then do
            let (aId, st1) ← buildVec dag hs origins readMask fuel true ⟨a0, a1, a2, a3⟩ st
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
              let (aId, st1) ← buildVec dag hs origins readMask fuel true ⟨x0, x1, x2, x3⟩ st
              let (bId, st2) ← buildVec dag hs origins readMask fuel true ⟨y0, y1, y2, y3⟩ st1
              some (st2.addNode (.vbin op0 aId bId) target)
          else none
      | _, _, _, _ => none

/-- Allocatable XMM registers (`xmm0..xmm14`); `xmm15` is reserved as scratch
for 4-instruction SSE2 rotations. -/
def allocXmms : List X86.XMM :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
   .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14]

/-- Compute the last-use step index of every vector DAG node. Final stores
occupy step `vnodes.size`. -/
def computeLastUses (vnodes : Array (VNode × Row4 Nat)) (stores : List (Nat × Nat)) : Array Nat :=
  let init := Array.replicate vnodes.size 0
  let s1 := (List.range vnodes.size).foldl (init := init) fun lu idx =>
    match vnodes[idx]? with
    | none => lu
    | some (vn, _) =>
        match vn with
        | .vload _ | .vzero => lu
        | .vbin _ a b => (lu.set! a (max (lu.getD a 0) idx)).set! b (max (lu.getD b 0) idx)
        | .vshift _ a _ | .vror a _ | .vshuf a _ => lu.set! a (max (lu.getD a 0) idx)
  stores.foldl (init := s1) fun lu (_, nid) => lu.set! nid vnodes.size

/-- Emit a `List (VecInst VReg)` from the vector DAG using linear allocation
over `xmm0..xmm14` with in-place last-use reuse and `xmm15` rotate scratch. -/
def emitVNodes (base : Option (Base VReg)) (rowOffs : Array Int32)
    (vnodes : Array (VNode × Row4 Nat)) (stores : List (Nat × Nat)) : Option (List (VecInst VReg)) := do
  let lastUse := computeLastUses vnodes stores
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
    | .vload r =>
        let some off := rowOffs[r]? | none
        let (dst, f') ← takeFree free
        free := f'
        regOf := regOf.set! idx (some dst)
        out := out.push (.vload128 dst (rowAmode base off))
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
    let some off := rowOffs[r]? | none
    let some rx := regOf.getD nid none | none
    out := out.push (.vstore128 (rowAmode base off) rx)
  some out.toList

/-- Emit a 15-instruction pure-SSE2 sequence constructing the 4-lane byte-offset
base `[0x00000000, 0x04040404, 0x08080808, 0x0c0c0c0c]` in `dst`, using `xmm15`
as scratch and leaving `xmm15` initialized. -/
def emitLaneBaseOffsets (dst : X86.XMM) : Array (VecInst VReg) :=
  #[.vzero dst,
    .vbin .pcmpeqd dst dst,
    .vshift .psrld dst 31,
    .vshift .pslld dst 2,
    .vmov .xmm15 dst,
    .vshift .pslld .xmm15 8,
    .vbin .por dst .xmm15,
    .vmov .xmm15 dst,
    .vshift .pslld .xmm15 16,
    .vbin .por dst .xmm15,
    .vzero .xmm15,
    .vbin .punpckldq .xmm15 dst,
    .vpshufd dst .xmm15 0x50,
    .vbin .paddd dst dst,
    .vbin .paddd dst .xmm15]

/-- Add the per-lane byte-rotate permutation constant (`k ∈ {8, 16, 24}`) to a
register `dst` holding `[0x00000000, 0x04040404, 0x08080808, 0x0c0c0c0c]`.
Requires `xmm15` to already be initialized. -/
def emitRotMaskAddend (dst : X86.XMM) (k : Nat) : Array (VecInst VReg) :=
  if k == 16 then
    #[.vbin .pcmpeqd .xmm15 .xmm15,
      .vshift .psrld .xmm15 31,
      .vshift .pslld .xmm15 1,
      .vbin .paddd dst .xmm15,
      .vshift .pslld .xmm15 7,
      .vbin .paddd dst .xmm15,
      .vbin .paddd dst .xmm15,
      .vbin .paddd dst .xmm15,
      .vshift .pslld .xmm15 16,
      .vbin .paddd dst .xmm15]
  else if k == 8 then
    #[.vbin .pcmpeqd .xmm15 .xmm15,
      .vshift .psrld .xmm15 31,
      .vbin .paddd dst .xmm15,
      .vshift .pslld .xmm15 9,
      .vbin .paddd dst .xmm15,
      .vshift .pslld .xmm15 7,
      .vbin .paddd dst .xmm15,
      .vbin .paddd dst .xmm15,
      .vbin .paddd dst .xmm15]
  else if k == 24 then
    #[.vbin .pcmpeqd .xmm15 .xmm15,
      .vshift .psrld .xmm15 31,
      .vbin .paddd dst .xmm15,
      .vbin .paddd dst .xmm15,
      .vbin .paddd dst .xmm15,
      .vshift .pslld .xmm15 16,
      .vbin .paddd dst .xmm15,
      .vshift .pslld .xmm15 9,
      .vbin .paddd dst .xmm15]
  else #[]

/-- Emit a `List (VecInst VReg)` from the vector DAG, optionally lowering
byte-aligned 32-bit lane rotates (`k ∈ {8, 16, 24}`) to single-instruction
SSSE3 `pshufb` when `isa.allowsBmi2` holds and hoisted shuffle masks pay off. -/
def emitVNodesWith (isa : IsaTarget) (base : Option (Base VReg)) (rowOffs : Array Int32)
    (vnodes : Array (VNode × Row4 Nat)) (stores : List (Nat × Nat)) : Option (List (VecInst VReg)) := do
  if !isa.allowsBmi2 then
    emitVNodes base rowOffs vnodes stores
  else
    let (c8, c16, c24) := vnodes.toList.foldl (init := (0, 0, 0)) fun (a, b, c) (vn, _) =>
      match vn with
      | .vror _ k =>
          if k.toNat == 8 then (a + 1, b, c)
          else if k.toNat == 16 then (a, b + 1, c)
          else if k.toNat == 24 then (a, b, c + 1)
          else (a, b, c)
      | _ => (a, b, c)
    let wantKs : List Nat :=
      (if 4 ≤ c16 then [16] else []) ++
      (if 4 ≤ c8 then [8] else []) ++
      (if 4 ≤ c24 then [24] else [])
    if wantKs.isEmpty then
      emitVNodes base rowOffs vnodes stores
    else
      let maskPool : List X86.XMM := [.xmm14, .xmm13, .xmm12]
      let maskPairs : List (Nat × X86.XMM) := wantKs.zip maskPool
      let reserved : List X86.XMM := maskPairs.map Prod.snd
      let lookupMask (k : Nat) : Option X86.XMM :=
        (maskPairs.find? (fun p => p.1 == k)).map Prod.snd
      let lastUse := computeLastUses vnodes stores
      let mut regOf : Array (Option X86.XMM) := Array.replicate vnodes.size none
      let mut free : List X86.XMM := allocXmms.filter fun r => !reserved.contains r
      let mut out : Array (VecInst VReg) := #[]
      match maskPairs with
      | [] => pure ()
      | (k0, r0) :: restMasks =>
          out := out ++ emitLaneBaseOffsets r0
          for (_, ri) in restMasks do
            out := out.push (.vmov ri r0)
          out := out ++ emitRotMaskAddend r0 k0
          for (ki, ri) in restMasks do
            out := out ++ emitRotMaskAddend ri ki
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
        | .vload r =>
            let some off := rowOffs[r]? | none
            let (dst, f') ← takeFree free
            free := f'
            regOf := regOf.set! idx (some dst)
            out := out.push (.vload128 dst (rowAmode base off))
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
            match lookupMask k.toNat with
            | some rMask =>
                out := out.push (.vbin .pshufb dst rMask)
            | none =>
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
        let some off := rowOffs[r]? | none
        let some rx := regOf.getD nid none | none
        out := out.push (.vstore128 (rowAmode base off) rx)
      some out.toList

/-- Synthesize a candidate `List (VecInst VReg)` for a scalar `slice` on `(base, rowOffs)`. -/
def slpSynthesize (base : Option (Base VReg)) (rowOffs : Array Int32)
    (slice : List (Inst VReg)) : Option (List (VecInst VReg)) := do
  let sc ← symExecScalar base rowOffs slice
  let (_, initRows) := initRowsDag rowOffs.size
  let hs := computeShapeHashes sc.dag
  let origins := computeLaneOrigins sc.dag
  let fuel := sc.dag.size * 2 + 32
  let mut bst : BuildState := { vnodes := #[], byExact := [], bySorted := [] }
  let mut stores : List (Nat × Nat) := []
  for r in List.range rowOffs.size do
    let some cur := sc.mem[r]? | none
    let some orig := initRows[r]? | none
    if cur != orig then
      guard ((sc.writeMask.getD r ⟨false, false, false, false⟩).allBool)
      let (nid, bst') ← buildVec sc.dag hs origins sc.readMask fuel true cur bst
      bst := bst'
      stores := stores ++ [(r, nid)]
  guard (!stores.isEmpty)
  emitVNodes base rowOffs bst.vnodes stores

/-- ISA-aware candidate synthesizer: on `.v3` (SSSE3+), prefers hoisted `pshufb`
byte-aligned rotates whenever strictly shorter than the baseline SSE2 sequence. -/
def slpSynthesizeWith (isa : IsaTarget) (base : Option (Base VReg)) (rowOffs : Array Int32)
    (slice : List (Inst VReg)) : Option (List (VecInst VReg)) := do
  let sc ← symExecScalar base rowOffs slice
  let (_, initRows) := initRowsDag rowOffs.size
  let hs := computeShapeHashes sc.dag
  let origins := computeLaneOrigins sc.dag
  let fuel := sc.dag.size * 2 + 32
  let mut bst : BuildState := { vnodes := #[], byExact := [], bySorted := [] }
  let mut stores : List (Nat × Nat) := []
  for r in List.range rowOffs.size do
    let some cur := sc.mem[r]? | none
    let some orig := initRows[r]? | none
    if cur != orig then
      guard ((sc.writeMask.getD r ⟨false, false, false, false⟩).allBool)
      let (nid, bst') ← buildVec sc.dag hs origins sc.readMask fuel true cur bst
      bst := bst'
      stores := stores ++ [(r, nid)]
  guard (!stores.isEmpty)
  let baseOpt := emitVNodes base rowOffs bst.vnodes stores
  if !isa.allowsBmi2 then baseOpt
  else
    match emitVNodesWith isa base rowOffs bst.vnodes stores, baseOpt with
    | some v3Vec, some baseVec =>
        if v3Vec.length < baseVec.length then some v3Vec else some baseVec
    | some v3Vec, none => some v3Vec
    | none, baseOpt => baseOpt

/-! ## 5. Candidate discovery & whole-function rewrite -/

/-- Extract the memory `Amode` (if any) of a 32-bit scalar memory op. -/
def instMem32? : Inst VReg → Option (Amode VReg)
  | .op o [_] [.m am] =>
      if o == { mn := .mov, w := .w32, form := .RM, src := .w32 } then some am else none
  | .op o [] [.m am, .r _] =>
      if o == { mn := .mov, w := .w32, form := .MR, src := .w32 } then some am else none
  | .op o [] [.m am, .i _] =>
      if o == { mn := .mov, w := .w32, form := .MI, src := .w32 } then some am else none
  | .op o [_] [.r _, .m am] =>
      if o.w == .w32 && o.src == .w32 && o.form == .RM && (U32BinOp.ofMnemonic? o.mn).isSome then
        some am
      else none
  | _ => none

/-- Quick predicate: could `i` be part of a 32-bit straight-line SLP window? -/
def isScalar32Eligible : Inst VReg → Bool
  | .zero _ | .move _ _ => true
  | .op o [_] [.r _] =>
      o == { mn := .mov, w := .w32, form := .RM, src := .w32 } ||
      o == { mn := .mov, w := .w32, form := .MR, src := .w32 }
  | .op o [_] [.i _] =>
      o == { mn := .mov, w := .w32, form := .OI, src := .w32 } ||
      o == { mn := .mov, w := .w32, form := .MI, src := .w32 }
  | .op o [_] [.m _] => o == { mn := .mov, w := .w32, form := .RM, src := .w32 }
  | .op o [] [.m _, .r _] => o == { mn := .mov, w := .w32, form := .MR, src := .w32 }
  | .op o [] [.m _, .i _] => o == { mn := .mov, w := .w32, form := .MI, src := .w32 }
  | .op o [_] [.r _, .r _] =>
      o.w == .w32 && o.src == .w32 && o.form == .MR && (U32BinOp.ofMnemonic? o.mn).isSome
  | .op o [_] [.r _, .m _] =>
      o.w == .w32 && o.src == .w32 && o.form == .RM && (U32BinOp.ofMnemonic? o.mn).isSome
  | .op o [_] [.r _, .i _] =>
      o.w == .w32 && o.src == .w32 &&
      ((o.form == .MI8 || o.form == .MI) && (U32BinOp.ofMnemonic? o.mn).isSome ||
       o.form == .MI && (o.mn == .shl || o.mn == .shr || o.mn == .ror || o.mn == .rol))
  | _ => false

/-- Insert `x` into a sorted deduplicated `List Int32`. -/
def insertInt32 (x : Int32) : List Int32 → List Int32
  | [] => [x]
  | y :: ys =>
      if x == y then y :: ys
      else if x.toInt < y.toInt then x :: y :: ys
      else y :: insertInt32 x ys

/-- Greedily group sorted `Int32` displacements into pairwise-disjoint 16-byte
rows where all four 32-bit lanes `off, off+4, off+8, off+12` occur. -/
def groupRows (disps : List Int32) : List Int32 :=
  let has (d : Int) : Bool := disps.any (fun x => x.toInt == d)
  let rec go (minNext : Option Int) : List Int32 → List Int32
    | [] => []
    | d :: rest =>
        let okMin := match minNext with | none => true | some m => m ≤ d.toInt
        if okMin && d.toInt + 16 ≤ 2147483647 &&
           has (d.toInt + 4) && has (d.toInt + 8) && has (d.toInt + 12) then
          d :: go (some (d.toInt + 16)) rest
        else
          go minNext rest
  go none disps

/-- Infer `(base, rowOffs)` for a candidate scalar slice. -/
def inferRows? (slice : List (Inst VReg)) : Option (Option (Base VReg) × Array Int32) := do
  let mems := slice.filterMap instMem32?
  let some first := mems.find? (fun m => m.index.isNone) | none
  let base := first.base
  let disps := mems.foldl (init := []) fun acc m =>
    if m.base == base && m.index.isNone then insertInt32 m.disp acc else acc
  let rows := (groupRows disps).toArray
  guard (rowOffsOk rows)
  some (base, rows)

/-- Split `body` into maximal contiguous runs of `isScalar32Eligible` instructions
and pick the longest run with at least 8 instructions that vectorizes and passes
`validateVecSlice`. -/
structure SlicePlan where
  pfx : List (Inst VReg)
  slice : List (Inst VReg)
  vec : List (VecInst VReg)
  sfx : List (Inst VReg)
  base : Option (Base VReg)
  rowOffs : Array Int32
  dead : List VReg

/-- Collect unique defined VRegs of `slice`. -/
def sliceDefs (slice : List (Inst VReg)) : List VReg :=
  slice.foldl (init := []) fun acc i =>
    i.defs.foldl (fun a d => if a.contains d then a else d :: a) acc

/-- Find all contiguous eligible runs `(startIdx, run)` in `is`. -/
def findEligibleRuns (is : List (Inst VReg)) : List (Nat × List (Inst VReg)) :=
  let rec go (idx : Nat) (curStart : Nat) (cur : List (Inst VReg)) :
      List (Inst VReg) → List (Nat × List (Inst VReg))
    | [] => if cur.length ≥ 8 then [(curStart, cur.reverse)] else []
    | i :: rest =>
        if isScalar32Eligible i then
          let st := if cur.isEmpty then idx else curStart
          go (idx + 1) st (i :: cur) rest
        else
          let emitted := if cur.length ≥ 8 then [(curStart, cur.reverse)] else []
          emitted ++ go (idx + 1) (idx + 1) [] rest
  go 0 0 [] is

/-- Trim leading and trailing non-memory instructions from an eligible run so
setup/return moves outside the `[firstMem .. lastMem]` window stay in `pfx`/`sfx`. -/
def trimRunToMem32 (startIdx : Nat) (run : List (Inst VReg)) : Nat × List (Inst VReg) :=
  let leading := run.takeWhile fun i => (instMem32? i).isNone
  let afterLead := run.drop leading.length
  let trailing := afterLead.reverse.takeWhile fun i => (instMem32? i).isNone
  let trimmed := afterLead.take (afterLead.length - trailing.length)
  (startIdx + leading.length, trimmed)

/-- Try to build a validated `SlicePlan` for one block `b`. -/
def findBlockPlan (b : Block VReg) : Option SlicePlan :=
  let body := b.body.toList
  let runs := findEligibleRuns body
  runs.findSome? fun (rawStart, rawRun) => do
    let (startIdx, run) := trimRunToMem32 rawStart rawRun
    guard (8 ≤ run.length)
    let (base, rowOffs) ← inferRows? run
    let vec ← slpSynthesize base rowOffs run
    guard (vec.length < run.length)
    let dead := sliceDefs run
    guard (validateVecSlice base rowOffs run vec dead)
    let pfx := body.take startIdx
    let sfx := body.drop (startIdx + run.length)
    guard (body == pfx ++ run ++ sfx)
    some { pfx, slice := run, vec, sfx, base, rowOffs, dead }

/-- Try to build a validated `SlicePlan` for one block `b`, parameterized by `isa`. -/
def findBlockPlanWith (isa : IsaTarget) (b : Block VReg) : Option SlicePlan :=
  let body := b.body.toList
  let runs := findEligibleRuns body
  runs.findSome? fun (rawStart, rawRun) => do
    let (startIdx, run) := trimRunToMem32 rawStart rawRun
    guard (8 ≤ run.length)
    let (base, rowOffs) ← inferRows? run
    let vec ← slpSynthesizeWith isa base rowOffs run
    guard (vec.length < run.length)
    let dead := sliceDefs run
    guard (validateVecSlice base rowOffs run vec dead)
    let pfx := body.take startIdx
    let sfx := body.drop (startIdx + run.length)
    guard (body == pfx ++ run ++ sfx)
    some { pfx, slice := run, vec, sfx, base, rowOffs, dead }

def instsAvoid (dead : List VReg) (is : List (Inst VReg)) : Bool :=
  is.all fun i => i.uses.all fun u => !dead.contains u

def termAvoids (dead : List VReg) (t : Term VReg) : Bool :=
  (t.uses ++ t.edgeUses).all fun u => !dead.contains u

def blockAvoids (dead : List VReg) (b : Block VReg) : Bool :=
  instsAvoid dead b.body.toList && termAvoids dead b.term

def planAvoids (dead : List VReg) : Block VReg × Option SlicePlan → Bool
  | (b, none) => blockAvoids dead b
  | (b, some sp) =>
      instsAvoid dead sp.pfx &&
      instsAvoid dead (sp.vec.map Inst.vec) &&
      instsAvoid dead sp.sfx &&
      termAvoids dead b.term

def applyPlan : Block VReg × Option SlicePlan → Block VReg
  | (b, none) => b
  | (b, some sp) => { b with body := (sp.pfx ++ sp.vec.map Inst.vec ++ sp.sfx).toArray }

/-- Whether a function already contains any register-resident `.vec` instruction. -/
def funcHasVec (f : Func VReg) : Bool :=
  f.blocks.toList.any fun b => b.body.toList.any fun | .vec _ => true | _ => false

/-- Fast O(n) pre-filter: does any block have at least 8 32-bit scalar memory ops? -/
def hasCandidate (f : Func VReg) : Bool :=
  f.blocks.toList.any fun b =>
    let cnt := b.body.toList.foldl (init := 0) fun c i =>
      if (instMem32? i).isSome then c + 1 else c
    8 ≤ cnt

/-- Apply certified register-resident 128-bit SLP vectorization to a function. -/
def optFunc (f : Func VReg) : Func VReg :=
  if funcHasVec f || !hasCandidate f then f
  else
    let plans := f.blocks.toList.map fun b => (b, findBlockPlan b)
    if plans.all (fun p => p.2.isNone) then f
    else
      let dead := plans.flatMap fun p => match p.2 with | some sp => sp.dead | none => []
      if plans.all (planAvoids dead) then
        { f with blocks := (plans.map applyPlan).toArray }
      else
        f

/-- Apply certified register-resident 128-bit SLP vectorization to a program. -/
def optProgram (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map optFunc).toArray }

/-- ISA-aware certified 128-bit SLP vectorization for a function: on `.v3`
(SSSE3+), lowers byte-aligned 32-bit lane rotates via hoisted `pshufb` masks
when strictly shorter, validated by the same `validateVecSlice` checker. -/
def optFuncWith (isa : IsaTarget) (f : Func VReg) : Func VReg :=
  if funcHasVec f || !hasCandidate f then f
  else
    let plans := f.blocks.toList.map fun b => (b, findBlockPlanWith isa b)
    if plans.all (fun p => p.2.isNone) then f
    else
      let dead := plans.flatMap fun p => match p.2 with | some sp => sp.dead | none => []
      if plans.all (planAvoids dead) then
        { f with blocks := (plans.map applyPlan).toArray }
      else
        f

/-- ISA-aware certified 128-bit SLP vectorization for a program. -/
def optProgramWith (isa : IsaTarget) (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map (optFuncWith isa)).toArray }

end IxCC.Xv.Select.RegSimd
