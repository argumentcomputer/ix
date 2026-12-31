import IxCC.Lir.Opt.Sym
import IxCC.Lir.Opt.Check
import IxCC.Lir.Opt.Licm
import IxCC.Lir.Graph
import IxCC.Lir.WellFormed
import IxCC.Src.NatMap

/-!
# Dominator-tree GVN, algebraic simplification, division strength reduction,
memory forwarding/CSE, intra-block DSE, and DCE (untrusted optimizer)

Implements the core intra-procedural SSA optimization pipeline on `Lir.Func`:
1. **Dominator-tree preorder GVN / CSE + copy & constant propagation**
2. **Algebraic simplification** (width-safe across `w8`–`w64`, constant reassociation,
   `addr` displacement folding, `select`/`test` simplification)
3. **Constant unsigned division / modulo strength reduction** (power-of-2 shifts/masks
   at all widths + Granlund–Montgomery magic multipliers for 64-bit & 32-bit constants)
4. **Dominating branch fact & unsigned interval propagation** (folding redundant
   `br` and non-overflowing `brOvf` terminators)
5. **Intra-segment store-to-load forwarding & load CSE** across byte-disjoint stores
6. **Intra-block dead store elimination (DSE)** matching `SymMem.write`
7. **Fixpoint dead code elimination (DCE)**
8. **Order-preserving unreachable block pruning** (preserving `WellFormed` & clocks)

All passes are **untrusted** and total (no `partial`); every output is verified by
`Lir.Opt.check` + `Lir.Program.wellFormed`.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (VReg Label FunId Width Ext Base Addr Arg Cond BinOp Ovf LimbOp
  Rhs Stmt Edge Term Block Func Word sext dispWord fitsI32)

/-! ## Helpers -/

/-- Build dominator-tree child lists from `F.idoms`. -/
def domTreeChildren (F : Func) : Array (List Label) :=
  let n := F.blocks.size
  let idoms := F.idoms
  let acc := (List.range n).foldl (init := Array.replicate n ([] : List Label)) fun ch b =>
    match idoms[b]? with
    | some (some p) => if p < ch.size then ch.modify p (b :: ·) else ch
    | _ => ch
  acc.map List.reverse

/-- Signed 64-bit value of an immediate word, if it fits in signed 32-bit. -/
private def immAsSmallInt? (k : Word) : Option Int :=
  let i : Int := k.toInt64.toInt
  if fitsI32 i then some i else none

/-- Map `Ovf` to its corresponding wrapping 64-bit `BinOp`. -/
private def ovfBinOp : Ovf → BinOp
  | .addC => .add
  | .subB => .sub
  | .mulOvf => .mul

/-- Emit 64-bit Granlund–Montgomery magic-multiplier quotient sequence for `a / d` into `dst`. -/
private def emitMagicU64 (dst : VReg) (a : Arg) (mc : Magic64) (fresh : VReg) :
    List Stmt × VReg :=
  match mc with
  | .simple m s =>
      if s == 0 then
        let tLo := fresh
        ([.limb tLo dst (.mulWide64 a (.imm m))], fresh + 1)
      else
        let tLo := fresh
        let tHi := fresh + 1
        ([.limb tLo tHi (.mulWide64 a (.imm m)),
          .assign dst (.bin .shr .w64 (.v tHi) (.imm (UInt64.ofNat s)))],
         fresh + 2)
  | .addShift m' s =>
      let tLo := fresh
      let tHi := fresh + 1
      let tSub := fresh + 2
      let tHalf := fresh + 3
      if s ≤ 1 then
        ([.limb tLo tHi (.mulWide64 a (.imm m')),
          .assign tSub (.bin .sub .w64 a (.v tHi)),
          .assign tHalf (.bin .shr .w64 (.v tSub) (.imm 1)),
          .assign dst (.bin .add .w64 (.v tHalf) (.v tHi))],
         fresh + 4)
      else
        let tCore := fresh + 4
        ([.limb tLo tHi (.mulWide64 a (.imm m')),
          .assign tSub (.bin .sub .w64 a (.v tHi)),
          .assign tHalf (.bin .shr .w64 (.v tSub) (.imm 1)),
          .assign tCore (.bin .add .w64 (.v tHalf) (.v tHi)),
          .assign dst (.bin .shr .w64 (.v tCore) (.imm (UInt64.ofNat (s - 1))))],
         fresh + 5)

/-- Emit 32-bit Granlund–Montgomery magic-multiplier quotient sequence for `a / d` into `dst`. -/
private def emitMagicU32 (dst : VReg) (a : Arg) (mc : Magic32) (fresh : VReg) :
    List Stmt × VReg :=
  let tU := fresh
  let tMul := fresh + 1
  match mc with
  | .simple m s =>
      ([.assign tU (.bin .and .w64 a (.imm 0xffffffff)),
        .assign tMul (.bin .mul .w64 (.v tU) (.imm m)),
        .assign dst (.bin .shr .w64 (.v tMul) (.imm (UInt64.ofNat (32 + s))))],
       fresh + 2)
  | .addShift m' s =>
      let tHi := fresh + 2
      let tSub := fresh + 3
      let tHalf := fresh + 4
      if s ≤ 1 then
        ([.assign tU (.bin .and .w64 a (.imm 0xffffffff)),
          .assign tMul (.bin .mul .w64 (.v tU) (.imm m')),
          .assign tHi (.bin .shr .w64 (.v tMul) (.imm 32)),
          .assign tSub (.bin .sub .w64 (.v tU) (.v tHi)),
          .assign tHalf (.bin .shr .w64 (.v tSub) (.imm 1)),
          .assign dst (.bin .add .w64 (.v tHalf) (.v tHi))],
         fresh + 5)
      else
        let tCore := fresh + 5
        ([.assign tU (.bin .and .w64 a (.imm 0xffffffff)),
          .assign tMul (.bin .mul .w64 (.v tU) (.imm m')),
          .assign tHi (.bin .shr .w64 (.v tMul) (.imm 32)),
          .assign tSub (.bin .sub .w64 (.v tU) (.v tHi)),
          .assign tHalf (.bin .shr .w64 (.v tSub) (.imm 1)),
          .assign tCore (.bin .add .w64 (.v tHalf) (.v tHi)),
          .assign dst (.bin .shr .w64 (.v tCore) (.imm (UInt64.ofNat (s - 1))))],
         fresh + 6)

/-- Safe guard ensuring 32-bit magic multiplier won't normalize `mul` to `shl` or identity. -/
private def isSafeMagic32 (mc : Magic32) : Bool :=
  let m := match mc with | .simple m _ => m | .addShift m' _ => m'
  m != 0 && m != 1 && (findPow2 .w64 m).isNone

/-! ## Unsigned 64-bit value-range lattice (`GvnRange`) for value-range GVN -/

/-- Closed unsigned 64-bit interval `[lo, hi]` (`lo ≤ hi`). -/
private structure GvnRange where
  lo : Word
  hi : Word
  deriving DecidableEq, Repr, Inhabited

namespace GvnRange

private def full : GvnRange := ⟨0, 0xFFFFFFFFFFFFFFFF⟩
private def const (k : Word) : GvnRange := ⟨k, k⟩
private def ofWidth (w : Width) : GvnRange := ⟨0, w.mask⟩

private def join (a b : GvnRange) : GvnRange :=
  ⟨min a.lo b.lo, max a.hi b.hi⟩

private def meet (a b : GvnRange) : GvnRange :=
  let lo := max a.lo b.lo
  let hi := min a.hi b.hi
  if lo ≤ hi then ⟨lo, hi⟩ else a

/-- Bit-smear mask `≥ x` of the form `2^k - 1`. -/
private def nextMask64 (x : Word) : Word :=
  let x1 := x ||| (x >>> 1)
  let x2 := x1 ||| (x1 >>> 2)
  let x3 := x2 ||| (x2 >>> 4)
  let x4 := x3 ||| (x3 >>> 8)
  let x5 := x4 ||| (x4 >>> 16)
  x5 ||| (x5 >>> 32)

private def isPow2Minus1 (m : Word) : Bool :=
  (m &&& (m + 1)) == 0

private def argRange (rm : Src.NatMap GvnRange) : Arg → GvnRange
  | .imm k => const k
  | .v x => rm.getD x full

private def ofBin (o : BinOp) (w : Width) (a b : GvnRange) : GvnRange :=
  let m := w.mask
  match o with
  | .and => ⟨0, min (min a.hi b.hi) m⟩
  | .or | .xor => ⟨0, min (nextMask64 (max a.hi b.hi)) m⟩
  | .shr =>
      if b.lo == b.hi then
        let s := b.lo &&& Lir.shiftMask w
        if w == .w64 then ⟨a.lo >>> s, a.hi >>> s⟩
        else ⟨0, (min a.hi m) >>> s⟩
      else ⟨0, min a.hi m⟩
  | .shl =>
      if b.lo == b.hi && w == .w64 then
        let s := (b.lo &&& 63).toNat
        if a.hi.toNat * (1 <<< s) < 2 ^ 64 then
          ⟨a.lo <<< (b.lo &&& 63), a.hi <<< (b.lo &&& 63)⟩
        else full
      else ofWidth w
  | .add =>
      if w == .w64 && a.hi.toNat + b.hi.toNat < 2 ^ 64 then ⟨a.lo + b.lo, a.hi + b.hi⟩
      else ofWidth w
  | .sub =>
      if w == .w64 && a.lo ≥ b.hi then ⟨a.lo - b.hi, a.hi - b.lo⟩
      else ofWidth w
  | .mul =>
      if w == .w64 && a.hi.toNat * b.hi.toNat < 2 ^ 64 then ⟨a.lo * b.lo, a.hi * b.hi⟩
      else ofWidth w
  | .udiv =>
      if w == .w64 && b.lo > 0 then ⟨a.lo / b.hi, a.hi / b.lo⟩
      else if w != .w64 then ofWidth w
      else ⟨0, a.hi⟩
  | .urem =>
      if w == .w64 && b.hi > 0 then ⟨0, min a.hi (b.hi - 1)⟩
      else ofWidth w
  | .sar | .rol | .ror => ofWidth w

private def evalCond (c : Cond) (w : Width) (a b : GvnRange) : Option Bool :=
  if w != .w64 && !(a.hi ≤ w.mask && b.hi ≤ w.mask) then none
  else match c with
  | .eq =>
      if a.lo == a.hi && b.lo == b.hi then some (a.lo == b.lo)
      else if a.hi < b.lo || b.hi < a.lo then some false
      else none
  | .ne =>
      if a.lo == a.hi && b.lo == b.hi then some (a.lo != b.lo)
      else if a.hi < b.lo || b.hi < a.lo then some true
      else none
  | .ult =>
      if a.hi < b.lo then some true
      else if a.lo ≥ b.hi then some false
      else none
  | .ule =>
      if a.hi ≤ b.lo then some true
      else if a.lo > b.hi then some false
      else none
  | .ugt =>
      if b.hi < a.lo then some true
      else if b.lo ≥ a.hi then some false
      else none
  | .uge =>
      if b.hi ≤ a.lo then some true
      else if b.lo > a.hi then some false
      else none
  | .tz => if a.hi == 0 || b.hi == 0 then some true else none
  | .tnz => if a.hi == 0 || b.hi == 0 then some false else none
  | .slt | .sle | .sgt | .sge => none

private def evalOvf (o : Ovf) (a b : GvnRange) : Option Bool :=
  match o with
  | .addC =>
      if a.hi.toNat + b.hi.toNat < 2 ^ 64 then some false
      else if a.lo.toNat + b.lo.toNat ≥ 2 ^ 64 then some true
      else none
  | .subB =>
      if a.lo ≥ b.hi then some false
      else if a.hi < b.lo then some true
      else none
  | .mulOvf =>
      if a.hi.toNat * b.hi.toNat < 2 ^ 64 then some false
      else if a.lo.toNat * b.lo.toNat ≥ 2 ^ 64 then some true
      else none

private def narrowOne (rm : Src.NatMap GvnRange) (c : Cond) (x : VReg) (rv : GvnRange) :
    Src.NatMap GvnRange :=
  let cur := rm.getD x full
  let narrowed :=
    match c with
    | .eq => meet cur rv
    | .ult => if rv.hi > 0 then meet cur ⟨0, rv.hi - 1⟩ else cur
    | .ule => meet cur ⟨0, rv.hi⟩
    | .ugt => if rv.lo < 0xFFFFFFFFFFFFFFFF then meet cur ⟨rv.lo + 1, 0xFFFFFFFFFFFFFFFF⟩ else cur
    | .uge => meet cur ⟨rv.lo, 0xFFFFFFFFFFFFFFFF⟩
    | .ne =>
        if rv.lo == rv.hi then
          if cur.lo == rv.lo && cur.lo < cur.hi then ⟨cur.lo + 1, cur.hi⟩
          else if cur.hi == rv.lo && cur.lo < cur.hi then ⟨cur.lo, cur.hi - 1⟩
          else cur
        else cur
    | _ => cur
  rm.insert x narrowed

private def flipCond : Cond → Option Cond
  | .eq => some .eq | .ne => some .ne
  | .ult => some .ugt | .ule => some .uge
  | .ugt => some .ult | .uge => some .ule
  | _ => none

private def negCond : Cond → Option Cond
  | .eq => some .ne | .ne => some .eq
  | .ult => some .uge | .ule => some .ugt
  | .ugt => some .ule | .uge => some .ult
  | _ => none

private def narrowByFacts (rm : Src.NatMap GvnRange) (pfs : List PFact) : Src.NatMap GvnRange :=
  let exprRange (e : SymExpr) : GvnRange :=
    match e with
    | .imm k => const k
    | .reg r => rm.getD r full
    | _ => full
  pfs.foldl (init := rm) fun m pf =>
    if pf.width != .w64 then m
    else
      let c? := if pf.result then some pf.cond else negCond pf.cond
      match c? with
      | none => m
      | some c =>
          let m1 := match pf.lhs with
            | .reg x => narrowOne m c x (exprRange pf.rhs)
            | _ => m
          match pf.rhs, flipCond c with
          | .reg y, some cf => narrowOne m1 cf y (exprRange pf.lhs)
          | _, _ => m1

end GvnRange

/-! ## Dominator-tree GVN scope and per-segment memory state -/

/-- Dominating scope carried down the dominator tree. -/


private structure GvnScope where
  /-- Copy & constant propagation table. -/
  copyMap : Src.NatMap Arg := .leaf
  /-- Symbolic expression of each dominating register (normalized). -/
  symMap : Src.NatMap SymExpr := .leaf
  /-- Original `Addr` for registers defined by `.addr m` (for disp-folding). -/
  addrMap : Src.NatMap Addr := .leaf
  /-- Pure GVN table: normalized mem-free `SymExpr` → dominating `VReg`. -/
  gvnMap : List (SymExpr × VReg) := []
  /-- Dominating branch facts. -/
  facts : List PFact := []
  /-- Known memory-contents facts `(w, addr, val)` valid on store-free single-pred paths. -/
  memEq : List MemFact := []
  /-- Unsigned 64-bit value-range map per dominating `VReg` (value-range GVN). -/
  rangeMap : Src.NatMap GvnRange := .leaf
  /-- Odd parameter indices of the summarised callees: a call to one with odd arguments there
  gives odd results. -/
  oddSums : Array (Option (List Nat)) := #[]

/-- Per-segment state (reset at block entry and at every `.call`). -/
private structure SegOpt where
  smem : SymMem := []
  snaps : SnapTable := SnapTable.init
  /-- Active stored `(width, caddr, arg)` entries whose slot has not been overwritten. -/
  storeVals : List (Width × Option ConstAddr × Arg) := []
  /-- Load CSE table for this segment: normalized `SymExpr.load` → `VReg`. -/
  loadMap : List (SymExpr × VReg) := []
  /-- Source registers defined in the current straight-line segment. -/
  localDefs : Src.NatSet := .leaf
  /-- Same-segment constant division cache: `(width, lhsExpr, dTrunc) → qReg`. -/
  divCache : List (Width × SymExpr × Word × VReg) := []
  /-- Whether this block has emitted any non-self store or `.call` (invalidates outgoing `memEq`). -/
  hasMemWrite : Bool := false

/-- Maximum `SymExpr` AST nodes stored/inlined per VReg in `GvnScope.symMap`, preventing
exponential $2^N$ tree blowup on chained `.select`/ALU DAGs while still allowing GVN CSE. -/
private def gvnMaxSymSize : Nat := 48

private def capSym (x : VReg) (e : SymExpr) : SymExpr :=
  if e.fitsSize gvnMaxSymSize then e else .reg x

private def symOf (sc : GvnScope) (x : VReg) : SymExpr :=
  match sc.symMap.get? x with
  | some e => if e.fitsSize gvnMaxSymSize then e else .reg x
  | none => .reg x

private def lookupGvn (sc : GvnScope) (e : SymExpr) : Option VReg :=
  (sc.gvnMap.find? fun (se, _) => se == e).map (·.2)

private def lookupLoad (sg : SegOpt) (e : SymExpr) : Option VReg :=
  (sg.loadMap.find? fun (se, _) => se == e).map (·.2)

/-- Materialize a normalized `SymExpr` as a live dominating `Arg` if available. -/
private def symAsArg (sc : GvnScope) (sg : SegOpt) (e : SymExpr) : Option Arg :=
  match e with
  | .reg r => some (substArg sc.copyMap (.v r))
  | .imm k => some (.imm k)
  | _ =>
      match lookupGvn sc e with
      | some r => some (.v r)
      | none => (lookupLoad sg e).map .v

private def lookupDivCache (sg : SegOpt) (w : Width) (ea : SymExpr) (d : Word) : Option VReg :=
  (sg.divCache.find? fun (w', e', d', _) => w' == w && e' == ea && d' == d).map (·.2.2.2)

/-- Map a shift amount `k ∈ {1, 2, 3}` to its x86 SIB scale. -/
private def scaleOfShift? : Word → Option X86.Scale
  | 1 => some .two
  | 2 => some .four
  | 3 => some .eight
  | _ => none

/-- Simplify a binary operation into a single `Rhs` (algebraic identities, constant folding,
power-of-2 shift/mask, 3-address `lea` `*3/*5/*9` & `addr` base/index/disp folding).
Does NOT emit multi-stmt magic division. -/
private def simplifyBinRhs (sc : GvnScope) (sg : SegOpt) (o : BinOp) (w : Width) (a b : Arg) : Rhs :=
  match a, b with
  | .imm va, .imm vb =>
      match o.eval w va vb with
      | some v => .arg (.imm v)
      | none => .bin o w a b
  | _, _ =>
      -- Put constant on the right for commutative operations
      let (a, b) := match binOpIsComm o, a, b with
        | true, .imm _, .v _ => (b, a)
        | _, _, _ => (a, b)
      match o with
      | .add =>
          match w, a, b with
          | .w64, a, .imm 0 => .arg a
          | .w64, .v r, .imm k =>
              match sc.addrMap.get? r, immAsSmallInt? k with
              | some m, some ki =>
                  let d' := m.disp + ki
                  if fitsI32 d' then .addr { m with disp := d' }
                  else .bin .add .w64 a b
              | _, _ => .bin .add .w64 a b
          | .w64, .v r1, .v r2 =>
              -- Fold `(base + disp) + r2` or `r1 + (r2 << k)` into a single 3-address `lea`!
              let foldAddr (ra rb : VReg) : Option Rhs :=
                match sc.addrMap.get? ra with
                | some m =>
                    if m.index.isNone && fitsI32 m.disp then
                      some (.addr { m with index := some (rb, .one) })
                    else none
                | none =>
                    match symOf sc ra with
                    | .bin .shl .w64 rx (.imm sh) =>
                        match scaleOfShift? (sh &&& 63), symAsArg sc sg rx with
                        | some scale, some (.v ri) =>
                            some (.addr { base := some (.v rb), index := some (ri, scale), disp := 0 })
                        | _, _ => none
                    | _ => none
              match foldAddr r1 r2 with
              | some rhs => rhs
              | none => (foldAddr r2 r1).getD (.bin .add .w64 a b)
          | _, _, _ => .bin .add w a b
      | .sub =>
          if a == b then .arg (.imm 0)
          else match w, a, b with
          | .w64, a, .imm 0 => .arg a
          | .w64, .v r, .imm k =>
              match sc.addrMap.get? r, immAsSmallInt? (0 - k) with
              | some m, some negKi =>
                  let d' := m.disp + negKi
                  if fitsI32 d' then .addr { m with disp := d' }
                  else .bin .sub .w64 a b
              | _, _ => .bin .sub .w64 a b
          | _, _, _ => .bin .sub w a b
      | .mul =>
          match a, b with
          | _, .imm 0 => .arg (.imm 0)
          | a, .imm 1 => if w == .w64 then .arg a else .bin .mul w a (.imm 1)
          | .v r, .imm 3 =>
              if w == .w64 then .addr { base := some (.v r), index := some (r, .two), disp := 0 }
              else .bin .mul w a b
          | .v r, .imm 5 =>
              if w == .w64 then .addr { base := some (.v r), index := some (r, .four), disp := 0 }
              else .bin .mul w a b
          | .v r, .imm 9 =>
              if w == .w64 then .addr { base := some (.v r), index := some (r, .eight), disp := 0 }
              else .bin .mul w a b
          | a, .imm k =>
              match findPow2 w k with
              | some sh => .bin .shl w a (.imm (UInt64.ofNat sh))
              | none => .bin .mul w a (.imm k)
          | _, _ => .bin .mul w a b
      | .and =>
          match a, b with
          | _, .imm 0 => .arg (.imm 0)
          | .v r, .imm k =>
              if w == .w64 && (k == w.mask ||
                 ((k == 0xff || k == 0xffff || k == 0xffffffff) &&
                  condFromFactsEx sc.facts .ule .w64 (symOf sc r) (.imm k) == some true)) then
                .arg (.v r)
              else .bin .and w (.v r) (.imm k)
          | a, .imm k => if w == .w64 && k == w.mask then .arg a else .bin .and w a (.imm k)
          | _, _ => if w == .w64 && a == b then .arg a else .bin .and w a b
      | .or =>
          match a, b with
          | .v r, .imm 0 =>
              if w == .w64 || isNarrowMaskedBy (symOf sc r) w.mask ||
                 condFromFactsEx sc.facts .ule .w64 (symOf sc r) (.imm w.mask) == some true ||
                 condFromFactsEx sc.facts .ule .w64 (.reg r) (.imm w.mask) == some true then
                .arg (.v r)
              else .bin .or w (.v r) (.imm 0)
          | a, .imm 0 => if w == .w64 then .arg a else .bin .or w a (.imm 0)
          | _, .imm k => if w.truncate k == w.mask then .arg (.imm w.mask) else .bin .or w a (.imm k)
          | _, _ => if w == .w64 && a == b then .arg a else .bin .or w a b
      | .xor =>
          if a == b then .arg (.imm 0)
          else match a, b with
          | .v r, .imm 0 =>
              if w == .w64 || isNarrowMaskedBy (symOf sc r) w.mask ||
                 condFromFactsEx sc.facts .ule .w64 (symOf sc r) (.imm w.mask) == some true ||
                 condFromFactsEx sc.facts .ule .w64 (.reg r) (.imm w.mask) == some true then
                .arg (.v r)
              else .bin .xor w (.v r) (.imm 0)
          | a, .imm 0 => if w == .w64 then .arg a else .bin .xor w a (.imm 0)
          | _, _ => .bin .xor w a b
      | .shl =>
          match a, b with
          | .imm 0, _ => .arg (.imm 0)
          | a, .imm k =>
              if w == .w64 && (k &&& Lir.shiftMask .w64) == 0 then .arg a
              else .bin .shl w a (.imm (k &&& Lir.shiftMask w))
          | _, _ => .bin .shl w a b
      | .shr =>
          match a, b with
          | .imm 0, _ => .arg (.imm 0)
          | a, .imm k =>
              if w == .w64 && (k &&& Lir.shiftMask .w64) == 0 then .arg a
              else .bin .shr w a (.imm (k &&& Lir.shiftMask w))
          | _, _ => .bin .shr w a b
      | .sar =>
          match a, b with
          | .imm 0, _ => .arg (.imm 0)
          | a, .imm k =>
              if w == .w64 && (k &&& Lir.shiftMask .w64) == 0 then .arg a
              else .bin .sar w a (.imm (k &&& Lir.shiftMask w))
          | _, _ => .bin .sar w a b
      | .rol =>
          match a, b with
          | .imm 0, _ => .arg (.imm 0)
          | a, .imm k =>
              if w == .w64 && (k &&& Lir.shiftMask .w64) == 0 then .arg a
              else .bin .rol w a (.imm (k &&& Lir.shiftMask w))
          | _, _ => .bin .rol w a b
      | .ror =>
          match a, b with
          | .imm 0, _ => .arg (.imm 0)
          | a, .imm k =>
              if w == .w64 && (k &&& Lir.shiftMask .w64) == 0 then .arg a
              else .bin .ror w a (.imm (k &&& Lir.shiftMask w))
          | _, _ => .bin .ror w a b
      | .udiv =>
          match a, b with
          | a, .imm k =>
              let d := w.truncate k
              if d == 1 then (if w == .w64 then .arg a else .bin .and w a (.imm w.mask))
              else match findPow2 w k with
              | some sh => .bin .shr w a (.imm (UInt64.ofNat sh))
              | none => .bin .udiv w a (.imm k)
          | _, _ => .bin .udiv w a b
      | .urem =>
          match a, b with
          | _, .imm k =>
              let d := w.truncate k
              if d == 1 then .arg (.imm 0)
              else match findPow2 w k with
              | some sh => .bin .and w a (.imm (UInt64.ofNat (2 ^ sh - 1)))
              | none => .bin .urem w a (.imm k)
          | _, _ => .bin .urem w a b

private def foldConstIndex (env : Src.NatMap Arg) (m : Addr) : Addr :=
  match m.index with
  | some (x, s) =>
      match env.get? x with
      | some (.imm k) =>
          if k.toNat < 2 ^ 28 then
            let d' := m.disp + Int.ofNat (k.toNat * s.word.toNat)
            if fitsI32 d' then { m with index := none, disp := d' } else m
          else m
      | _ => m
  | none => m

/-- Fold constant index OR small-offset symbolic index `(idx0 + k) * s + disp → idx0 * s + (disp + k * s)`
(eliminates per-lane `shr` / `add` index temps in unrolled and stencil array loops).

The validator must be able to re-establish `x = idx0 + k`: `x` or `idx0` is defined in the
current segment, or `idx0` is an opaque value (a block parameter, say). Otherwise both were
computed in earlier blocks, and a register the target keeps crosses the validator's block
invariants under its name, without its definition: the relation is lost there, and the fold, which
only replaces one live register by another, would get the whole function's local optimisation
rejected. -/
private def foldAddrIndex (sc : GvnScope) (sg : SegOpt) (m0 : Addr) : Addr :=
  let m1 := foldConstIndex sc.copyMap m0
  let m :=
    match m1.base with
    | some (.v x) =>
        match (symOf sc x).normFacts sc.facts with
        | .bin .add .w64 baseExpr (.imm k) =>
            match immAsSmallInt? k, symAsArg sc sg baseExpr with
            | some ki, some (.v r0) =>
                if sg.localDefs.contains x || sg.localDefs.contains r0 || symOf sc r0 == SymExpr.reg r0 then
                  let d' := m1.disp + ki
                  if fitsI32 d' then { m1 with base := some (.v r0), disp := d' } else m1
                else m1
            | _, _ => m1
        | _ => m1
    | _ => m1
  match m.index with
  | some (x, s) =>
      let ex := (symOf sc x).normFacts sc.facts
      match ex with
      | .bin .add .w64 baseIdx (.imm k) =>
          match immAsSmallInt? k, symAsArg sc sg baseIdx with
          | some ki, some (.v idx0) =>
              if -16 ≤ ki && ki ≤ 16 && (sg.localDefs.contains x || sg.localDefs.contains idx0 ||
                    symOf sc idx0 == SymExpr.reg idx0) then
                let d' := m.disp + ki * Int.ofNat s.word.toNat
                if fitsI32 d' then { m with index := some (idx0, s), disp := d' } else m
              else m
          | _, _ => m
      | _ => m
  | none => m

/-- Optimize one statement within a block, updating `(sc, sg, fresh)` and returning emitted stmts. -/
private def optStmt (sc : GvnScope) (sg : SegOpt) (fresh : VReg) (s : Stmt) :
    List Stmt × GvnScope × SegOpt × VReg :=
  match s with
  | .assign x r =>
      let r1 := substRhs sc.copyMap r
      match r1 with
      | .arg a =>
          let e := (argToSym (symOf sc) a).norm
          let sc' := { sc with copyMap := sc.copyMap.insert x a, symMap := sc.symMap.insert x e }
          ([.assign x (.arg a)], sc', sg, fresh)
      | .addr m0 =>
          let m := foldAddrIndex sc sg m0
          let eRaw := (addrToSym (symOf sc) m).norm
          let e := eRaw.normFacts sc.facts
          match symAsArg sc sg e with
          | some aRes =>
              let sc' := { sc with copyMap := sc.copyMap.insert x aRes, symMap := sc.symMap.insert x e }
              ([.assign x (.arg aRes)], sc', sg, fresh)
          | none =>
              match lookupGvn sc eRaw with
              | some prev =>
                  let sc' := { sc with copyMap := sc.copyMap.insert x (.v prev), symMap := sc.symMap.insert x e }
                  ([.assign x (.arg (.v prev))], sc', sg, fresh)
              | none =>
                  let sc' :=
                    { sc with
                      symMap := sc.symMap.insert x e
                      addrMap := sc.addrMap.insert x m
                      gvnMap := (e, x) :: sc.gvnMap }
                  ([.assign x (.addr m)], sc', sg, fresh)
      | .select c w a b t f =>
          let ea := (argToSym (symOf sc) a).norm
          let eb := (argToSym (symOf sc) b).norm
          let et := (argToSym (symOf sc) t).norm
          let ef := (argToSym (symOf sc) f).norm
          let e := (SymExpr.select c w ea eb et ef).norm
          let folded? : Option Arg :=
            if t == f then some t
            else match (condFromFacts sc.facts c w ea eb).orElse (fun _ =>
                GvnRange.evalCond c w (GvnRange.argRange sc.rangeMap a) (GvnRange.argRange sc.rangeMap b)) with
            | some true => some t
            | some false => some f
            | none => match e with | .imm k => some (.imm k) | _ => none
          match folded? with
          | some aRes =>
              let eRes := (argToSym (symOf sc) aRes).norm
              let sc' := { sc with copyMap := sc.copyMap.insert x aRes, symMap := sc.symMap.insert x eRes }
              ([.assign x (.arg aRes)], sc', sg, fresh)
          | none =>
              match lookupGvn sc e with
              | some prev =>
                  let sc' := { sc with copyMap := sc.copyMap.insert x (.v prev), symMap := sc.symMap.insert x e }
                  ([.assign x (.arg (.v prev))], sc', sg, fresh)
              | none =>
                  let (c1, w1, a1, b1) :=
                    match unwrapSelectCond c w ea eb with
                    | some (cs, ws, eas, ebs) =>
                        match symAsArg sc sg eas, symAsArg sc sg ebs with
                        | some as_, some bs => (cs, ws, as_, bs)
                        | _, _ => (c, w, a, b)
                    | none => (c, w, a, b)
                  let rng := GvnRange.join (GvnRange.argRange sc.rangeMap t) (GvnRange.argRange sc.rangeMap f)
                  let sc' := { sc with symMap := sc.symMap.insert x (capSym x e), rangeMap := sc.rangeMap.insert x rng, gvnMap := (e, x) :: sc.gvnMap }
                  ([.assign x (.select c1 w1 a1 b1 t f)], sc', sg, fresh)
      | .test c w a b =>
          let ea := (argToSym (symOf sc) a).norm
          let eb := (argToSym (symOf sc) b).norm
          let e := (SymExpr.test c w ea eb).norm
          let folded? : Option Word :=
            match (condFromFacts sc.facts c w ea eb).orElse (fun _ =>
                GvnRange.evalCond c w (GvnRange.argRange sc.rangeMap a) (GvnRange.argRange sc.rangeMap b)) with
            | some true => some 1
            | some false => some 0
            | none => match e with | .imm k => some k | _ => none
          match folded? with
          | some k =>
              let sc' := { sc with copyMap := sc.copyMap.insert x (.imm k), symMap := sc.symMap.insert x (.imm k) }
              ([.assign x (.arg (.imm k))], sc', sg, fresh)
          | none =>
              match lookupGvn sc e with
              | some prev =>
                  let sc' := { sc with copyMap := sc.copyMap.insert x (.v prev), symMap := sc.symMap.insert x e }
                  ([.assign x (.arg (.v prev))], sc', sg, fresh)
              | none =>
                  let (c1, w1, a1, b1) :=
                    match unwrapSelectCond c w ea eb with
                    | some (cs, ws, eas, ebs) =>
                        match symAsArg sc sg eas, symAsArg sc sg ebs with
                        | some as_, some bs => (cs, ws, as_, bs)
                        | _, _ => (c, w, a, b)
                    | none => (c, w, a, b)
                  let sc' := { sc with symMap := sc.symMap.insert x e, rangeMap := sc.rangeMap.insert x ⟨0, 1⟩, gvnMap := (e, x) :: sc.gvnMap }
                  ([.assign x (.test c1 w1 a1 b1)], sc', sg, fresh)
      | .bsr64 a =>
          let ea := (argToSym (symOf sc) a).norm
          let e := (SymExpr.bsr64 ea).norm
          match e with
          | .imm k =>
              let sc' := { sc with copyMap := sc.copyMap.insert x (.imm k), symMap := sc.symMap.insert x e }
              ([.assign x (.arg (.imm k))], sc', sg, fresh)
          | _ =>
              match lookupGvn sc e with
              | some prev =>
                  let sc' := { sc with copyMap := sc.copyMap.insert x (.v prev), symMap := sc.symMap.insert x e }
                  ([.assign x (.arg (.v prev))], sc', sg, fresh)
              | none =>
                  let sc' := { sc with symMap := sc.symMap.insert x e, rangeMap := sc.rangeMap.insert x ⟨0, 63⟩, gvnMap := (e, x) :: sc.gvnMap }
                  ([.assign x (.bsr64 a)], sc', sg, fresh)
      | .load w ext m0 =>
          let m := foldAddrIndex sc sg m0
          let addr := (addrToSym (symOf sc) m).norm
          let ca := toConstAddr (symOf sc) m
          -- 1. Try store-to-load forwarding from `sg.storeVals`
          let fwd? : Option Rhs :=
            match sg.storeVals.find? (fun (sw, sca, _) => constAddrSame w ca sw sca) with
            | some (_, _, sa) =>
                match w, ext with
                | .w64, _ => some (.arg sa)
                | _, .zero =>
                    match sa with
                    | .imm k => some (.arg (.imm (w.truncate k)))
                    | _ =>
                        let esa := (argToSym (symOf sc) sa).norm
                        if condFromFactsEx sc.facts .ule .w64 esa (.imm w.mask) == some true then
                          some (.arg sa)
                        else
                          some (.bin .and .w64 sa (.imm w.mask))
                | _, .sign =>
                    match sa with
                    | .imm k => some (.arg (.imm (sext w (w.truncate k))))
                    | _ => none
            | none => none
          match fwd? with
          | some (.arg sa) =>
              let e := (argToSym (symOf sc) sa).norm
              let sc' := { sc with copyMap := sc.copyMap.insert x sa, symMap := sc.symMap.insert x e }
              ([.assign x (.arg sa)], sc', sg, fresh)
          | some rhsFwd =>
              let (e, snaps') := SymMem.read sg.smem sg.snaps w ext addr ca
              let e' := e.norm
              let sc1 := if e'.isMemFree then { sc with symMap := sc.symMap.insert x e' } else sc
              let sc' :=
                if ext == .zero && w != .w64 && sc1.facts.length < 24 then
                  { sc1 with facts := { cond := .ule, width := .w64, lhs := .reg x, rhs := .imm w.mask, result := true } :: sc1.facts }
                else sc1
              ([.assign x rhsFwd], sc', { sg with snaps := snaps' }, fresh)
          | none =>
              -- 1b. Try cross-block Load CSE / store-to-load forwarding via dominating `sc.memEq`
              let memHit? : Option Arg :=
                if ext == .zero && memFactSurvivesEx sc.facts sg.smem w addr then
                  match sc.memEq.find? fun mf => mf.width == w && exprEquivFacts sc.facts mf.addr addr with
                  | some mf => symAsArg sc sg mf.val
                  | none => none
                else none
              match memHit? with
              | some prevArg =>
                  let e := (argToSym (symOf sc) prevArg).norm
                  let sc' := { sc with copyMap := sc.copyMap.insert x prevArg, symMap := sc.symMap.insert x e }
                  ([.assign x (.arg prevArg)], sc', sg, fresh)
              | none =>
              -- 2. Try intra-segment Load CSE via `SymMem.read` snapshot canonicalization
              let (e, snaps') := SymMem.read sg.smem sg.snaps w ext addr ca
              let e' := e.norm
              let sg1 := { sg with snaps := snaps' }
              match lookupLoad sg1 e' with
              | some prev =>
                  let sc' := { sc with copyMap := sc.copyMap.insert x (.v prev), symMap := sc.symMap.insert x (symOf sc prev) }
                  ([.assign x (.arg (.v prev))], sc', sg1, fresh)
              | none =>
                  let sg2 := { sg1 with loadMap := (e', x) :: sg1.loadMap }
                  let sc2a :=
                    if ext == .zero && addr.isMemFree && memFactSurvivesEx sc.facts sg1.smem w addr && sc.memEq.length < 64 then
                      { sc with memEq := { width := w, addr, val := .reg x } :: sc.memEq }
                    else sc
                  let sc2b :=
                    if ext == .zero && w != .w64 then
                      { sc2a with rangeMap := sc2a.rangeMap.insert x (GvnRange.ofWidth w) }
                    else sc2a
                  let sc2 :=
                    if ext == .zero && w != .w64 && sc2b.facts.length < 24 then
                      { sc2b with facts := { cond := .ule, width := .w64, lhs := .reg x, rhs := .imm w.mask, result := true } :: sc2b.facts }
                    else sc2b
                  ([.assign x (.load w ext m)], sc2, sg2, fresh)
      | .bin o w a b =>
          let ea := (argToSym (symOf sc) a).norm
          let eb := (argToSym (symOf sc) b).norm
          let eRaw := mkBin o w ea eb
          let e := eRaw.normFacts sc.facts
          -- First check constant result or GVN hit (modulo `normFacts`)!
          match e with
          | .imm k =>
              let sc' := { sc with copyMap := sc.copyMap.insert x (.imm k), symMap := sc.symMap.insert x e }
              ([.assign x (.arg (.imm k))], sc', sg, fresh)
          | _ =>
              match (lookupGvn sc e).orElse (fun _ => lookupGvn sc eRaw) with
              | some prev =>
                  let sc' := { sc with copyMap := sc.copyMap.insert x (.v prev), symMap := sc.symMap.insert x e }
                  ([.assign x (.arg (.v prev))], sc', sg, fresh)
              | none =>
                  let special? : Option Rhs :=
                    -- 0. Symbolic/range/fact-simplified single-op fold (`v & m1 & m2 → v & (m1&m2)`, `(v | 1) >>> s → v >>> s`)
                    let factFold? : Option Rhs :=
                      match symAsArg sc sg e with
                      | some aRes => some (.arg aRes)
                      | none =>
                          match e with
                          | .bin .and .w64 rx (.imm k') =>
                              if (k' == 0xff || k' == 0xffff || k' == 0xffffffff) &&
                                 condFromFactsEx sc.facts .ule .w64 rx (.imm k') == some true then
                                (symAsArg sc sg rx).map .arg
                              else if o == .and && w == .w64 && rx == ea && b == .imm k' then none
                              else (symAsArg sc sg rx).map fun ax => .bin .and .w64 ax (.imm k')
                          | .bin .or w' rx (.imm 0) | .bin .xor w' rx (.imm 0) =>
                              if w' != .w64 &&
                                 condFromFactsEx sc.facts .ule .w64 rx (.imm w'.mask) == some true then
                                (symAsArg sc sg rx).map .arg
                              else none
                          | .bin .shr .w64 rx (.imm s') =>
                              if o == .shr && w == .w64 && rx == ea && b == .imm s' then none
                              else (symAsArg sc sg rx).map fun ax => .bin .shr .w64 ax (.imm s')
                          | _ => none
                    -- 1. Rotate peephole `(x >>> r) ||| (x <<< (w - r))` → `ror`
                    let rot? : Option Rhs :=
                      if o != .ror then
                        match eRaw with
                        | .bin .ror rw rx (.imm rc) =>
                            (symAsArg sc sg rx).map fun ax => .bin .ror rw ax (.imm rc)
                        | _ => none
                      else none
                    -- 2. Tagged retag `(x << 1) | 1` → `lea [x + x + 1]`
                    let retag? : Option Rhs :=
                      if o == .or && w == .w64 then
                        match e with
                        | .bin .add .w64 (.bin .shl .w64 rx (.imm 1)) (.imm 1) =>
                            match symAsArg sc sg rx with
                            | some (.v r) =>
                                some (.addr { base := some (.v r), index := some (r, .one), disp := 1 })
                            | _ => none
                        | _ =>
                            -- 3. `even | 1` → `lea [m + disp + 1]` or `lea [r + 1]`
                            match a, b with
                            | .v r, .imm 1 | .imm 1, .v r =>
                                if parityOf sc.facts (symOf sc r) == .even then
                                  let mBase := match sc.addrMap.get? r with
                                    | some m =>
                                        if fitsI32 (m.disp + 1) then { m with disp := m.disp + 1 }
                                        else { base := some (.v r), index := none, disp := 1 }
                                    | none => { base := some (.v r), index := none, disp := 1 }
                                  some (.addr (foldAddrIndex sc sg mBase))
                                else none
                            | _, _ => none
                      else none
                    factFold?.orElse fun _ => rot?.orElse fun _ => retag?
                  let ra := GvnRange.argRange sc.rangeMap a
                  let rb := GvnRange.argRange sc.rangeMap b
                  let rangeFold? : Option Rhs :=
                    match o, w, b with
                    | .and, .w64, .imm mask =>
                        if ra.hi ≤ mask && GvnRange.isPow2Minus1 mask then some (.arg a) else none
                    | .udiv, .w64, .imm d =>
                        if d > 0 && ra.hi < d then some (.arg (.imm 0)) else none
                    | .urem, .w64, .imm d =>
                        if d > 0 && ra.hi < d then some (.arg a) else none
                    | _, _, _ => none
                  let rSimp := rangeFold?.getD (special?.getD (simplifyBinRhs sc sg o w a b))
                  let sc := { sc with rangeMap := sc.rangeMap.insert x (GvnRange.ofBin o w ra rb) }
                  match rSimp with
                  | .arg aRes =>
                      let sc' := { sc with copyMap := sc.copyMap.insert x aRes, symMap := sc.symMap.insert x e }
                      ([.assign x (.arg aRes)], sc', sg, fresh)
                  | .addr mRes =>
                      let sc' :=
                        { sc with
                          symMap := sc.symMap.insert x e
                          addrMap := sc.addrMap.insert x mRes
                          gvnMap := (e, x) :: sc.gvnMap }
                      ([.assign x (.addr mRes)], sc', sg, fresh)
                  | .bin .udiv .w64 a' (.imm d) =>
                      -- Granlund–Montgomery 64-bit unsigned division strength reduction
                      match magicU64 d with
                      | some mc =>
                          let (stmts, fresh') := emitMagicU64 x a' mc fresh
                          let sc' := { sc with symMap := sc.symMap.insert x e, gvnMap := (e, x) :: sc.gvnMap }
                          let sg' := { sg with divCache := (.w64, ea, d, x) :: sg.divCache }
                          (stmts, sc', sg', fresh')
                      | none =>
                          let sc' := { sc with symMap := sc.symMap.insert x e, gvnMap := (e, x) :: sc.gvnMap }
                          ([.assign x rSimp], sc', sg, fresh)
                  | .bin .urem .w64 a' (.imm d) =>
                      -- Granlund–Montgomery 64-bit unsigned remainder: `a - q * d` (reusing `q` if cached!)
                      match magicU64 d with
                      | some mc =>
                          let (qReg, qStmts, sg1, fresh1) :=
                            match lookupDivCache sg .w64 ea d with
                            | some q => (q, [], sg, fresh)
                            | none =>
                                let q := fresh
                                let (qs, fr) := emitMagicU64 q a' mc (fresh + 1)
                                (q, qs, { sg with divCache := (.w64, ea, d, q) :: sg.divCache }, fr)
                          let tProd := fresh1
                          let remStmts : List Stmt := qStmts ++
                            [Stmt.assign tProd (.bin .mul .w64 (.v qReg) (.imm d)),
                             Stmt.assign x (.bin .sub .w64 a' (.v tProd))]
                          let sc' := { sc with symMap := sc.symMap.insert x e, gvnMap := (e, x) :: sc.gvnMap }
                          (remStmts, sc', sg1, fresh1 + 1)
                      | none =>
                          let sc' := { sc with symMap := sc.symMap.insert x e, gvnMap := (e, x) :: sc.gvnMap }
                          ([.assign x rSimp], sc', sg, fresh)
                  | .bin .udiv .w32 a' (.imm d) =>
                      let dw := X86.Width.w32.truncate d
                      match magicU32 dw with
                      | some mc =>
                          if isSafeMagic32 mc then
                            let (stmts, fresh') := emitMagicU32 x a' mc fresh
                            let sc' := { sc with symMap := sc.symMap.insert x e, gvnMap := (e, x) :: sc.gvnMap }
                            let sg' := { sg with divCache := (.w32, ea, dw, x) :: sg.divCache }
                            (stmts, sc', sg', fresh')
                          else
                            let sc' := { sc with symMap := sc.symMap.insert x e, gvnMap := (e, x) :: sc.gvnMap }
                            ([.assign x rSimp], sc', sg, fresh)
                      | none =>
                          let sc' := { sc with symMap := sc.symMap.insert x e, gvnMap := (e, x) :: sc.gvnMap }
                          ([.assign x rSimp], sc', sg, fresh)
                  | .bin .urem .w32 a' (.imm d) =>
                      let dw := X86.Width.w32.truncate d
                      match magicU32 dw with
                      | some mc =>
                          if isSafeMagic32 mc then
                            let (qReg, qStmts, sg1, fresh1) :=
                              match lookupDivCache sg .w32 ea dw with
                              | some q => (q, [], sg, fresh)
                              | none =>
                                  let q := fresh
                                  let (qs, fr) := emitMagicU32 q a' mc (fresh + 1)
                                  (q, qs, { sg with divCache := (.w32, ea, dw, q) :: sg.divCache }, fr)
                            let tProd := fresh1
                            let remStmts : List Stmt := qStmts ++
                              [Stmt.assign tProd (.bin .mul .w32 (.v qReg) (.imm d)),
                               Stmt.assign x (.bin .sub .w32 a' (.v tProd))]
                            let sc' := { sc with symMap := sc.symMap.insert x e, gvnMap := (e, x) :: sc.gvnMap }
                            (remStmts, sc', sg1, fresh1 + 1)
                          else
                            let sc' := { sc with symMap := sc.symMap.insert x e, gvnMap := (e, x) :: sc.gvnMap }
                            ([.assign x rSimp], sc', sg, fresh)
                      | none =>
                          let sc' := { sc with symMap := sc.symMap.insert x e, gvnMap := (e, x) :: sc.gvnMap }
                          ([.assign x rSimp], sc', sg, fresh)
                  | _ =>
                      let sc1 := { sc with symMap := sc.symMap.insert x e, gvnMap := (e, x) :: sc.gvnMap }
                      let sc' :=
                        if w != .w64 && sc1.facts.length < 24 then
                          { sc1 with facts := { cond := .ule, width := .w64, lhs := .reg x, rhs := .imm w.mask, result := true } :: sc1.facts }
                        else sc1
                      ([.assign x rSimp], sc', sg, fresh)
  | .limb r1 r2 op =>
      let op1 := substLimb sc.copyMap op
      let (e1, e2) := match op1 with
        | .mulWide64 a b =>
            let ea := (argToSym (symOf sc) a).norm; let eb := (argToSym (symOf sc) b).norm
            (mkBin .mul .w64 ea eb, (SymExpr.mulHi ea eb).norm)
        | .divWide64 hi lo d =>
            let ehi := (argToSym (symOf sc) hi).norm
            let elo := (argToSym (symOf sc) lo).norm
            let ed := (argToSym (symOf sc) d).norm
            ((SymExpr.divQ ehi elo ed).norm, (SymExpr.divR ehi elo ed).norm)
        | .addCarry64 a b c =>
            let ea := (argToSym (symOf sc) a).norm
            let eb := (argToSym (symOf sc) b).norm
            let ec := (argToSym (symOf sc) c).norm
            ((SymExpr.addCLo ea eb ec).norm, (SymExpr.addCHi ea eb ec).norm)
        | .subBorrow64 a b c =>
            let ea := (argToSym (symOf sc) a).norm
            let eb := (argToSym (symOf sc) b).norm
            let ec := (argToSym (symOf sc) c).norm
            ((SymExpr.subBLo ea eb ec).norm, (SymExpr.subBHi ea eb ec).norm)
        | .mulAddCarry64 a b acc carry =>
            let ea := (argToSym (symOf sc) a).norm
            let eb := (argToSym (symOf sc) b).norm
            let eacc := (argToSym (symOf sc) acc).norm
            let ecarry := (argToSym (symOf sc) carry).norm
            let pLo := mkBin .mul .w64 ea eb
            let pHi := (SymExpr.mulHi ea eb).norm
            let s1 := (SymExpr.addCLo pLo eacc (.imm 0)).norm
            let c1 := (SymExpr.addCHi pLo eacc (.imm 0)).norm
            if ecarry == SymExpr.imm 0 then
              (s1, mkBin .add .w64 pHi c1)
            else
              let lo := (SymExpr.addCLo s1 ecarry (.imm 0)).norm
              let c2 := (SymExpr.addCHi s1 ecarry (.imm 0)).norm
              (lo, mkBin .add .w64 (mkBin .add .w64 pHi c1) c2)
      -- Check if BOTH outputs are already known (constants or GVN hits)
      let res1? : Option Arg := match e1 with
        | .imm k => some (.imm k)
        | _ => (lookupGvn sc e1).map .v
      let res2? : Option Arg := match e2 with
        | .imm k => some (.imm k)
        | _ => (lookupGvn sc e2).map .v
      match res1?, res2? with
      | some a1, some a2 =>
          let sc' :=
            { sc with
              copyMap := (sc.copyMap.insert r1 a1).insert r2 a2
              symMap := (sc.symMap.insert r1 e1).insert r2 e2 }
          ([.assign r1 (.arg a1), .assign r2 (.arg a2)], sc', sg, fresh)
      | _, _ =>
          let sc' :=
            { sc with
              symMap := (sc.symMap.insert r1 e1).insert r2 e2
              gvnMap := (e2, r2) :: (e1, r1) :: sc.gvnMap }
          ([.limb r1 r2 op1], sc', sg, fresh)
  | .store w m a =>
      let m' := foldAddrIndex sc sg (substAddr sc.copyMap m)
      let a' := substArg sc.copyMap a
      let addr := (addrToSym (symOf sc) m').norm
      let ca := toConstAddr (symOf sc) m'
      let val := (argToSym (symOf sc) a').norm
      if isSelfStore sc.facts sc.memEq sg.smem w addr ca val then
        ([], sc, sg, fresh)
      else
        let smem' := SymMem.write sg.smem w addr ca val
        let storeVals' :=
          let kept := sg.storeVals.filter fun (sw, sca, _) => constAddrDisjoint w ca sw sca
          if ca.isSome then (w, ca, a') :: kept else kept
        let memEq0 := sc.memEq.filter fun mf => symAddrDisjointEx sc.facts mf.width mf.addr w addr
        let memEq' :=
          if ca.isSome && addr.isMemFree && memEq0.length < 64 then
            let valFwd : Option SymExpr :=
              match a' with
              | .imm k => some (.imm (w.truncate k))
              | .v r =>
                  if w == .w64 || condFromFactsEx sc.facts .ule .w64 val (.imm w.mask) == some true ||
                     condFromFactsEx sc.facts .ule .w64 (.reg r) (.imm w.mask) == some true then
                    some (.reg r)
                  else none
            match valFwd with
            | some vf => { width := w, addr, val := vf } :: memEq0
            | none => memEq0
          else memEq0
        ([.store w m' a'], { sc with memEq := memEq' },
         { sg with smem := smem', storeVals := storeVals', hasMemWrite := true }, fresh)
  | .call rs f as =>
      let as' := as.map (substArg sc.copyMap)
      let argOdd (a : Arg) : Bool :=
        condFromFactsEx sc.facts .tnz .w64 (argToSym (symOf sc) a).norm (.imm 1) == some true
      let resOdd : Bool :=
        match sc.oddSums[f]? with
        | some (some idxs) => idxs.all fun i => (as'[i]?).any argOdd
        | _ => false
      let facts := if resOdd then (rs.map (fun r => oddFact (.reg r)) ++ sc.facts).take 64 else sc.facts
      -- Reset per-segment memory state and cross-block `memEq` across `.call`!
      ([.call rs f as'], { sc with memEq := [], facts }, { hasMemWrite := true }, fresh)

/-- Registers whose ONLY uses in `F` are inside `.assign _ (.bin .or .w64 (.v x) (.imm 1))`
or `.assign _ (.bin .or .w64 (.imm 1) (.v x))` (eligible for even-`brOvf .addC` tag cancellation). -/
private def or1OnlyUses (F : Func) : Src.NatSet :=
  let (hasOr1, hasOther) := F.blocks.foldl (init := ((Src.NatMap.leaf : Src.NatSet), (Src.NatMap.leaf : Src.NatSet)))
    fun (o1, oth) blk =>
      let oth := (blk.term.uses ++ blk.term.edgeUses).foldl (fun s x => Src.NatSet.insert s x) oth
      blk.body.foldl (init := (o1, oth)) fun (s1, s2) st =>
        match st with
        | .assign _ (.bin .or .w64 (.v r) (.imm 1))
        | .assign _ (.bin .or .w64 (.imm 1) (.v r)) => (Src.NatSet.insert s1 r, s2)
        | _ => (s1, st.uses.foldl (fun s x => Src.NatSet.insert s x) s2)
  hasOr1.toList.foldl (init := (Src.NatMap.leaf : Src.NatSet)) fun acc (x, _) =>
    if hasOther.contains x then acc else Src.NatSet.insert acc x

/-- The part of a conditional terminator that a GVN `keep` list matches: its condition and
operands, with both edges erased, since labels change as passes prune and insert blocks while
registers keep their names. -/
def termKeepKey? : Term → Option Term
  | .br c w a b _ _ => some (.br c w a b { target := 0 } { target := 0 })
  | .brOvf o x a b _ _ => some (.brOvf o x a b { target := 0 } { target := 0 })
  | _ => none

/-- Whether GVN leaves terminator `t` exactly as written under the `keep` list. -/
def termKept (keep : List Term) (t : Term) : Bool :=
  !keep.isEmpty && match termKeepKey? t with
    | some k => keep.contains k
    | none => false

/-- Optimize one block's body and terminator, returning the updated block, updated `fresh`,
and per-successor `(targetLabel, extraFacts, edgeArgs)` refinements for dominated children.
A terminator listed in `keep` is neither folded nor rewritten: its operands and edge arguments
still name registers the body defines, because GVN turns a redundant definition into a copy
rather than deleting it. -/
private def optBlock (keep : List Term) (or1Set : Src.NatSet) (sc : GvnScope) (fresh : VReg)
    (blk : Block) : Block × GvnScope × List (Label × List PFact × List Arg) × VReg :=
  let (revStmts, sc1, sg1, fresh1) := blk.body.foldl
    (init := ([], sc, ({} : SegOpt), fresh)) fun (acc, scc, sgg, fr) stmt =>
      let (out, scc', sgg', fr') := optStmt scc sgg fr stmt
      let ld' := stmt.defs.foldl (fun s r => s.insert r) sgg'.localDefs
      (out.reverse ++ acc, scc', { sgg' with localDefs := ld' }, fr')
  let body1 := revStmts.reverse
  if termKept keep blk.term then
    match blk.term with
    | .br c w a b t f =>
        let ea := (argToSym (symOf sc1) a).norm
        let eb := (argToSym (symOf sc1) b).norm
        let mkF (res : Bool) : List PFact :=
          if ea.isMemFree && eb.isMemFree then
            [{ cond := c, width := w, lhs := ea, rhs := eb, result := res }]
          else []
        ({ blk with body := body1.toArray }, sc1,
         [(t.target, mkF true, t.args), (f.target, mkF false, f.args)], fresh1)
    | .brOvf o x a b ok ovf =>
        let resSym := ovfToSym o (argToSym (symOf sc1) a).norm (argToSym (symOf sc1) b).norm
        let sc2 := { sc1 with symMap := sc1.symMap.insert x resSym, gvnMap := (resSym, x) :: sc1.gvnMap }
        ({ blk with body := body1.toArray }, sc2,
         [(ok.target, [], ok.args), (ovf.target, [], ovf.args)], fresh1)
    | t => ({ blk with body := body1.toArray, term := t }, sc1, [], fresh1)
  else
  -- Optimize terminator
  let term0 := substTerm sc1.copyMap blk.term
  match term0 with
  | .jump e =>
      ({ blk with body := body1.toArray, term := .jump e }, sc1, [(e.target, [], e.args)], fresh1)
  | .br c w a b t f =>
      let ea := (argToSym (symOf sc1) a).norm
      let eb := (argToSym (symOf sc1) b).norm
      match (condFromFactsEx sc1.facts c w ea eb).orElse (fun _ =>
          GvnRange.evalCond c w (GvnRange.argRange sc1.rangeMap a) (GvnRange.argRange sc1.rangeMap b)) with
      | some true =>
          ({ blk with body := body1.toArray, term := .jump t }, sc1, [(t.target, [], t.args)], fresh1)
      | some false =>
          ({ blk with body := body1.toArray, term := .jump f }, sc1, [(f.target, [], f.args)], fresh1)
      | none =>
          if t == f then
            ({ blk with body := body1.toArray, term := .jump t }, sc1, [(t.target, [], t.args)], fresh1)
          else
            -- Unwrap `br eq/ne (select/test ...)` and odd `(x & 3) == 1 → tz x 2`!
            let (c1, w1, a1, b1, ea1, eb1) :=
              match unwrapSelectCond c w ea eb with
              | some (cs, ws, eas, ebs) =>
                  match symAsArg sc1 sg1 eas, symAsArg sc1 sg1 ebs with
                  | some as_, some bs => (cs, ws, as_, bs, eas.norm, ebs.norm)
                  | _, _ => (c, w, a, b, ea, eb)
              | none => (c, w, a, b, ea, eb)
            let (c2, w2, a2, b2, ea2, eb2) :=
              match unwrapOddBit2 sc1.facts c1 w1 ea1 eb1 with
              | some (co, wo, eao, ebo) =>
                  match symAsArg sc1 sg1 eao, symAsArg sc1 sg1 ebo with
                  | some ao, some bo => (co, wo, ao, bo, eao.norm, ebo.norm)
                  | _, _ => (c1, w1, a1, b1, ea1, eb1)
              | none => (c1, w1, a1, b1, ea1, eb1)
            let mkF (cc : Cond) (ww : Width) (l r : SymExpr) (res : Bool) : List PFact :=
              if l.isMemFree && r.isMemFree then
                [{ cond := cc, width := ww, lhs := l, rhs := r, result := res }]
              else []
            let fsT := mkF c2 w2 ea2 eb2 true ++ (if (c2, w2, ea2, eb2) != (c, w, ea, eb) then mkF c w ea eb true else [])
            let fsF := mkF c2 w2 ea2 eb2 false ++ (if (c2, w2, ea2, eb2) != (c, w, ea, eb) then mkF c w ea eb false else [])
            ({ blk with body := body1.toArray, term := .br c2 w2 a2 b2 t f }, sc1,
             [(t.target, fsT, t.args), (f.target, fsF, f.args)], fresh1)
  | .brOvf o x a b ok ovf =>
      let ea := (argToSym (symOf sc1) a).norm
      let eb := (argToSym (symOf sc1) b).norm
      let resSym := ovfToSym o ea eb
      let emitFolded (edge : Edge) : Block × GvnScope × List (Label × List PFact × List Arg) × VReg :=
        -- Choose best instruction to compute `x` (constant, GVN hit, `addr` disp-fold, or wrapping binop)
        let (xStmt, sc2) : Stmt × GvnScope :=
          match resSym with
          | .imm k =>
              (Stmt.assign x (.arg (.imm k)),
               { sc1 with copyMap := sc1.copyMap.insert x (.imm k), symMap := sc1.symMap.insert x resSym })
          | _ =>
              match lookupGvn sc1 resSym with
              | some prev =>
                  (Stmt.assign x (.arg (.v prev)),
                   { sc1 with copyMap := sc1.copyMap.insert x (.v prev), symMap := sc1.symMap.insert x resSym })
              | none =>
                  let rhs := simplifyBinRhs sc1 sg1 (ovfBinOp o) .w64 a b
                  match rhs with
                  | .arg aRes =>
                      (Stmt.assign x (.arg aRes),
                       { sc1 with copyMap := sc1.copyMap.insert x aRes, symMap := sc1.symMap.insert x resSym })
                  | .addr mRes =>
                      (Stmt.assign x (.addr mRes),
                       { sc1 with symMap := sc1.symMap.insert x resSym, addrMap := sc1.addrMap.insert x mRes,
                                  gvnMap := (resSym, x) :: sc1.gvnMap })
                  | _ =>
                      (Stmt.assign x rhs,
                       { sc1 with symMap := sc1.symMap.insert x resSym, gvnMap := (resSym, x) :: sc1.gvnMap })
        let edge' := substEdge sc2.copyMap edge
        ({ blk with body := (body1 ++ [xStmt]).toArray, term := .jump edge' }, sc2,
         [(edge'.target, [], edge'.args)], fresh1)
      match (ovfFromFacts sc1.facts o ea eb).orElse (fun _ =>
          GvnRange.evalOvf o (GvnRange.argRange sc1.rangeMap a) (GvnRange.argRange sc1.rangeMap b)) with
      | some false => emitFolded ok
      | some true => emitFolded ovf
      | none =>
          if ok == ovf then emitFolded ok
          else
            -- Even-operand tagged `addC` cancellation: `brOvf .addC x (a-1) (b-1)` where `x`
            -- is only used in `x | 1` becomes `brOvf .addC x' a (b-1)` (`x' = x + 1 = x | 1`)!
            let cancel? : Option (Arg × Arg) :=
              if o == .addC && or1Set.contains x &&
                 parityOf sc1.facts ea == .even && parityOf sc1.facts eb == .even then
                let unSub1 (e : SymExpr) : Option Arg :=
                  match e with
                  | .bin .add .w64 base (.imm 0xffffffffffffffff) => symAsArg sc1 sg1 base
                  | _ => none
                match unSub1 ea with
                | some aBase => some (aBase, b)
                | none =>
                    match unSub1 eb with
                    | some bBase => some (a, bBase)
                    | none => none
              else none
            let okFacts : List PFact :=
              match o with
              | .addC =>
                  match ea, eb with
                  | _, .imm k =>
                      if ea.isMemFree then
                        [{ cond := .ule, width := .w64, lhs := ea, rhs := .imm (0xffffffffffffffff - k), result := true }]
                      else []
                  | .imm k, _ =>
                      if eb.isMemFree then
                        [{ cond := .ule, width := .w64, lhs := eb, rhs := .imm (0xffffffffffffffff - k), result := true }]
                      else []
                  | _, _ => []
              | .subB =>
                  if ea.isMemFree && eb.isMemFree then
                    [{ cond := .uge, width := .w64, lhs := ea, rhs := eb, result := true }]
                  else []
              | .mulOvf => []
            match cancel? with
            | some (a', b') =>
                let x' := fresh1
                let taggedSym := mkAdd64 resSym (.imm 1)
                let sc2 :=
                  { sc1 with
                    symMap := (sc1.symMap.insert x resSym).insert x' taggedSym
                    gvnMap := (taggedSym, x') :: sc1.gvnMap }
                ({ blk with body := body1.toArray, term := .brOvf .addC x' a' b' ok ovf }, sc2,
                 [(ok.target, okFacts, ok.args), (ovf.target, [], ovf.args)], fresh1 + 1)
            | none =>
                let sc2 := { sc1 with symMap := sc1.symMap.insert x resSym, gvnMap := (resSym, x) :: sc1.gvnMap }
                ({ blk with body := body1.toArray, term := .brOvf o x a b ok ovf }, sc2,
                 [(ok.target, okFacts, ok.args), (ovf.target, [], ovf.args)], fresh1)
  | t => ({ blk with body := body1.toArray, term := t }, sc1, [], fresh1)

/-- Discover inductive paired counter-sum invariants `(p_i + p_j == S, p_i ≤ S, p_j ≤ S)` at
loop headers where two block parameters are initialized to constants `(ci, cj)` (`ci + cj = S < 2^63`)
on all preheader edges and updated by opposing steps `(-d, +d)` on all back-edges. -/
private def inferBlockSumInvs (F : Func) : Array (List PFact) :=
  let n := F.blocks.size
  if n == 0 then #[]
  else
    -- Collect simple single-def arithmetic steps `v ↦ (base, signedDelta)` for `add`/`sub`/`brOvf addC`.
    let stepOf : Src.NatMap (VReg × Int) :=
      F.blocks.foldl (init := .leaf) fun acc blk =>
        let acc1 := blk.body.foldl (init := acc) fun m st =>
          match st with
          | .assign x (.bin .add .w64 (.v base) (.imm k))
          | .assign x (.bin .add .w64 (.imm k) (.v base)) =>
              if k.toNat < 2 ^ 62 then m.insert x (base, Int.ofNat k.toNat)
              else if (0 - k).toNat < 2 ^ 62 then m.insert x (base, -(Int.ofNat (0 - k).toNat))
              else m
          | .assign x (.bin .sub .w64 (.v base) (.imm k)) =>
              if k.toNat < 2 ^ 62 then m.insert x (base, -(Int.ofNat k.toNat)) else m
          | .limb r1 _ (.addCarry64 (.v base) (.imm k) (.imm 0))
          | .limb r1 _ (.addCarry64 (.imm k) (.v base) (.imm 0)) =>
              if k.toNat < 2 ^ 62 then m.insert r1 (base, Int.ofNat k.toNat) else m
          | _ => m
        match blk.term with
        | .brOvf .addC x (.v base) (.imm k) _ _
        | .brOvf .addC x (.imm k) (.v base) _ _ =>
            if k.toNat < 2 ^ 62 then acc1.insert x (base, Int.ofNat k.toNat) else acc1
        | .brOvf .subB x (.v base) (.imm k) _ _ =>
            if k.toNat < 2 ^ 62 then acc1.insert x (base, -(Int.ofNat k.toNat)) else acc1
        | _ => acc1
    let stepDelta (p : VReg) : Arg → Option Int
      | .v x =>
          match stepOf.get? x with
          | some (base, d) => if base == p then some d else none
          | none => none
      | _ => none
    -- Gather incoming edges per target block `(src, args)`
    let inEdges : Array (List (Label × List Arg)) :=
      (List.range n).foldl (init := Array.replicate n []) fun acc u =>
        match F.blocks[u]? with
        | none => acc
        | some blk =>
            blk.term.edges.foldl (fun a e =>
              if e.target < n then a.set! e.target ((u, e.args) :: a[e.target]!) else a) acc
    (List.range n).toArray.map fun h =>
      match F.blocks[h]? with
      | none => []
      | some hBlk =>
          let ps := hBlk.params
          if ps.length < 2 || ps.length > 8 then []
          else
            let es := inEdges[h]!
            let pre := es.filter fun (u, args) => u < h && args.length == ps.length
            let backs := es.filter fun (u, args) => u ≥ h && args.length == ps.length
            if pre.isEmpty || backs.isEmpty then []
            else
              let pairs := (List.range ps.length).flatMap fun i =>
                ((List.range ps.length).filter (i < ·)).map fun j => (i, j)
              pairs.flatMap fun (i, j) =>
                let pi := ps[i]!
                let pj := ps[j]!
                let preSum? : Option Word :=
                  match pre with
                  | [] => none
                  | (_, a0) :: rest =>
                      match a0[i]?, a0[j]? with
                      | some (.imm ci), some (.imm cj) =>
                          if ci.toNat + cj.toNat < 2 ^ 63 then
                            let s := ci + cj
                            let allOk := rest.all fun (_, ak) =>
                              match ak[i]?, ak[j]? with
                              | some (.imm ci'), some (.imm cj') =>
                                  ci'.toNat + cj'.toNat == s.toNat
                              | _, _ => false
                            if allOk then some s else none
                          else none
                      | _, _ => none
                match preSum? with
                | none => []
                | some sW =>
                    let backsOk := backs.all fun (_, bk) =>
                      match bk[i]?, bk[j]? with
                      | some ai, some aj =>
                          match stepDelta pi ai, stepDelta pj aj with
                          | some di, some dj => di != 0 && di + dj == 0
                          | _, _ => false
                      | _, _ => false
                    if backsOk then
                      let pSum := mkAdd64 (.reg pi) (.reg pj)
                      [ { cond := .eq, width := .w64, lhs := pSum, rhs := .imm sW, result := true },
                        { cond := .ule, width := .w64, lhs := .reg pi, rhs := .imm sW, result := true },
                        { cond := .ule, width := .w64, lhs := .reg pj, rhs := .imm sW, result := true } ]
                    else []

/-- Summary of stores and index-register upper bounds for a call-free natural loop header. -/
private structure LoopStoreInfo where
  stores : List (Width × Addr)
  upper? : Option (VReg × Arg × Bool)
  ivAliases : Src.NatSet
  ivShr1 : Src.NatSet
  narrowDefs : Src.NatSet

/-- For each natural loop header `h` whose loop body has `≤ 24` blocks and no `.call`
statements, collect all `(width, addr)` stores and index-register bound info; `none` otherwise. -/
private def inferLoopStores (F : Func) : Array (Option LoopStoreInfo) :=
  let n := F.blocks.size
  if n ≤ 1 then Array.replicate n none
  else
    let doms := F.dominators
    let preds := F.preds
    let rec bfs : Nat → List Label → Src.NatSet → Src.NatSet
      | 0, _, seen => seen
      | _, [], seen => seen
      | fuel + 1, b :: work, seen =>
          let ps := (preds[b]?.getD []).filter fun p => !seen.contains p
          let seen' := ps.foldl (fun s p => s.insert p) seen
          bfs fuel (ps ++ work) seen'
    (List.range n).toArray.map fun h =>
      let backs := (preds[h]?.getD []).filter fun b => Lir.Func.dominates doms h b
      if h == 0 || backs.isEmpty then none
      else
        let start := backs.filter fun b => b != h
        let init := start.foldl (fun s b => s.insert b) (Src.NatSet.ofList [h])
        let nodeSet := bfs (n * n + 2) start init
        let nodes := nodeSet.toList.map Prod.fst
        if nodes.length > 24 then none
        else
          let hasCall := nodes.any fun b =>
            match F.blocks[b]? with
            | some blk => blk.body.any fun | .call .. => true | _ => false
            | none => false
          if hasCall then none
          else
            let upper? : Option (VReg × Arg × Bool) :=
              (findLoopUpper F preds nodeSet (fun _ => true) h 6).map fun (_, iv, lim, isSt) => (iv, lim, isSt)
            let stores := nodes.flatMap fun b =>
              match F.blocks[b]? with
              | some blk => blk.body.toList.filterMap fun
                  | .store w m _ => some (w, m)
                  | _ => none
              | none => []
            let (ivAliases, ivShr1, narrowDefs) :=
              nodes.foldl (init := (.leaf, .leaf, .leaf)) fun acc b =>
                match F.blocks[b]? with
                | none => acc
                | some blk =>
                    blk.body.foldl (init := acc) fun (al, sh1, nar) st =>
                      match st with
                      | .assign r (.arg (.v x)) =>
                          let al' := match upper? with
                            | some (iv, _, _) => if x == iv || al.contains x then al.insert r else al
                            | none => al
                          (al', sh1, nar)
                      | .assign r (.bin .shr .w64 (.v x) (.imm s)) =>
                          let sh1' := match upper? with
                            | some (iv, _, _) =>
                                if (s &&& 63) == 1 && (x == iv || al.contains x) then sh1.insert r else sh1
                            | none => sh1
                          let nar' := if (s &&& 63).toNat ≥ 6 then nar.insert r else nar
                          (al, sh1', nar')
                      | .assign r (.load w .zero _) =>
                          (al, sh1, if w != .w64 then nar.insert r else nar)
                      | .assign r (.bin _ w _ _) =>
                          let nar' := if w != .w64 then nar.insert r else nar
                          match st with
                          | .assign r (.bin .and .w64 _ (.imm k))
                          | .assign r (.bin .and .w64 (.imm k) _) =>
                              (al, sh1, if k.toNat < 2 ^ 58 then nar'.insert r else nar')
                          | _ => (al, sh1, nar')
                      | _ => (al, sh1, nar)
            some { stores, upper?, ivAliases, ivShr1, narrowDefs }

/-- Filter `memEq` entries that survive across a call-free natural loop header whose body
only performs stores disjoint from those slots (e.g. array header `[arr + 8]` across
element stores `[arr + 24 + idx * s]` when `idx < 2^58` is specifically provable for each
store's index register). -/
private def loopSurvivingMemEq (sc : GvnScope) (headerParities : List PFact)
    (info : LoopStoreInfo) : List MemFact :=
  let lim58 : SymExpr := .imm (UInt64.ofNat (2 ^ 58))
  let idxBound58 (idxReg : VReg) : Bool :=
    info.narrowDefs.contains idxReg ||
    condFromFactsEx sc.facts .ult .w64 (symOf sc idxReg).norm lim58 == some true ||
    match info.upper? with
    | none => false
    | some (ivReg, limArg, isStrict) =>
        let limSym := (argToSym (symOf sc) limArg).norm
        let cmp : Cond := if isStrict then .ule else .ult
        if idxReg == ivReg || info.ivAliases.contains idxReg then
          condFromFacts sc.facts cmp .w64 limSym lim58 == some true
        else if info.ivShr1.contains idxReg then
          let limShr := mkBin .shr .w64 limSym (.imm 1)
          let parityOk := !isStrict ||
            parityOf (headerParities ++ sc.facts) (.reg ivReg) == .odd ||
            parityOf sc.facts limSym == .even
          condFromFacts sc.facts cmp .w64 limSym lim58 == some true ||
          (parityOk && condFromFacts sc.facts cmp .w64 limShr lim58 == some true)
        else false
  let loopFacts : List PFact :=
    match info.upper? with
    | none => headerParities ++ sc.facts
    | some (ivReg, limArg, isStrict) =>
        let limSym := (argToSym (symOf sc) limArg).norm
        let cmp : Cond := if isStrict then .ult else .ule
        let fIv : PFact := { cond := cmp, width := .w64, lhs := .reg ivReg, rhs := limSym, result := true }
        let limShr := mkBin .shr .w64 limSym (.imm 1)
        let parityOk := !isStrict ||
          parityOf (headerParities ++ sc.facts) (.reg ivReg) == .odd ||
          parityOf sc.facts limSym == .even
        let fShrs : List PFact :=
          if parityOk then
            info.ivShr1.toList.map fun (r, _) =>
              { cond := .ult, width := .w64, lhs := .reg r, rhs := limShr, result := true }
          else []
        fIv :: fShrs ++ headerParities ++ sc.facts
  sc.memEq.filter fun mf =>
    info.stores.all fun (sw, sm) =>
      let sa := (addrToSym (symOf sc) sm).norm
      symAddrDisjointEx loopFacts mf.width mf.addr sw sa ||
      let (b1, d1) := splitAddrOff mf.addr
      d1 + mf.width.bytes ≤ 24 && sm.disp ≥ 24 &&
      (match sm.base with
       | some (.v arr) => (symOf sc arr).norm == b1
       | _ => false) &&
      (match sm.index with
       | none => true
       | some (idxReg, _) => idxBound58 idxReg)

/-- Collect all `.store (w, m)` and local `.bin .shr .w64 a 1` definitions along CFG paths
backwards from `ch`'s predecessors up to `dom = idom(ch)`, returning `none` if any path hits
`.call`, entry `0`, an empty predecessor list, or exhausts fuel, or if `ch` has a back-edge. -/
private def collectMergeStores (F : Func) (doms : Array Nat) (predsList : Array (List Label))
    (dom ch : Label) : Option (List (Width × Addr) × List (VReg × Arg)) :=
  let ps := predsList[ch]?.getD []
  if ps.isEmpty || ps.any (fun p => Lir.Func.dominates doms ch p) then none
  else
    let rec bfs : Nat → List Label → Src.NatSet → List (Width × Addr) → List (VReg × Arg) →
        Option (List (Width × Addr) × List (VReg × Arg))
      | 0, _, _, _, _ => none
      | _, [], _, acc, shrs => some (acc, shrs)
      | fuel + 1, u :: work, seen, acc, shrs =>
          if u == dom then bfs fuel work seen acc shrs
          else if seen.contains u then bfs fuel work seen acc shrs
          else if u == 0 then none
          else match F.blocks[u]? with
          | none => none
          | some blk =>
              if blk.body.any (fun | .call .. => true | _ => false) then none
              else
                let ups := predsList[u]?.getD []
                if ups.isEmpty then none
                else
                  let stStores := blk.body.toList.filterMap fun
                    | .store w m _ => some (w, m)
                    | _ => none
                  let stShrs := blk.body.toList.filterMap fun
                    | .assign r (.bin .shr .w64 a (.imm 1)) => some (r, a)
                    | _ => none
                  bfs fuel (ups ++ work) (seen.insert u) (stStores ++ acc) (stShrs ++ shrs)
    bfs 32 ps .leaf [] []

/-- Filter dominating `memEq` facts that survive across a non-loop merge `ch` dominated by `dom`:
keeps every `mf` provably disjoint from all stores along paths from `dom` to `ch`. Resolves
local `shr .w64 a 1` index definitions from blocks between `dom` and `ch`. -/
private def mergeSurvivingMemEq (F : Func) (doms : Array Nat) (predsList : Array (List Label))
    (sc : GvnScope) (dom ch : Label) : List MemFact :=
  if sc.memEq.isEmpty then []
  else match collectMergeStores F doms predsList dom ch with
  | none => []
  | some ([], _) => sc.memEq
  | some (stores, shrDefs) =>
      let localShrs : Src.NatMap SymExpr :=
        shrDefs.foldl (init := .leaf) fun m (r, a) =>
          m.insert r (mkBin .shr .w64 (argToSym (symOf sc) (substArg sc.copyMap a)) (.imm 1))
      let symLookup (x : VReg) : SymExpr :=
        match localShrs.get? x with
        | some e => e
        | none => symOf sc x
      let storeSyms := stores.map fun (sw, sm) =>
        let sm1 := foldConstIndex sc.copyMap (substAddr sc.copyMap sm)
        (sw, (addrToSym symLookup sm1).norm)
      sc.memEq.filter fun mf =>
        storeSyms.all fun (sw, sa) => symAddrDisjointEx sc.facts mf.width mf.addr sw sa

/-- For a multi-predecessor block `ch`, find parameters whose incoming argument is identical across
every predecessor edge (after substituting dominating copies `copyMap`) and strictly dominates `ch`. -/
private def identicalMergeParams (F : Func) (doms : Array Nat) (defMap : Src.NatMap Label)
    (predsList : Array (List Label)) (copyMap : Src.NatMap Arg) (ch : Label) :
    List (VReg × Arg) :=
  match F.blocks[ch]? with
  | none => []
  | some chBlk =>
      if chBlk.params.isEmpty then []
      else
        let ps := (predsList[ch]?.getD []).eraseDups
        let inEdgeArgs : List (List Arg) := ps.flatMap fun p =>
          match F.blocks[p]? with
          | none => []
          | some pBlk => pBlk.term.edges.filterMap fun e => if e.target == ch then some e.args else none
        match inEdgeArgs with
        | [] => []
        | first :: rest =>
            let argDomsCh : Arg → Bool
              | .imm _ => true
              | .v r =>
                  match defMap.get? r with
                  | some db => db != ch && Lir.Func.dominates doms db ch
                  | none => false
            chBlk.params.zipIdx.filterMap fun (param, i) =>
              match first[i]? with
              | none => none
              | some a0raw =>
                  let a0 := substArg copyMap a0raw
                  if !argDomsCh a0 then none
                  else
                    let allSame := rest.all fun ea =>
                      match ea[i]? with
                      | some ai => substArg copyMap ai == a0
                      | none => false
                    if allSame then some (param, a0) else none

/-- Dominator-tree preorder GVN + algebraic simplification + div strength reduction +
branch/brOvf folding + store-to-load forwarding + load CSE. -/
def gvnPassFunc (F : Func) (keep : List Term := []) (sums : Array (Option CallSummary) := #[]) :
    Func :=
  let n := F.blocks.size
  if n == 0 then F
  else
    let doms := F.dominators
    let predsList := F.preds
    let defMap := defBlockMap F
    let children := domTreeChildren F
    let preds := F.predCounts
    let fresh0 := nextFreshVReg F
    let or1Set := or1OnlyUses F
    let oddSums := sums.map (·.map (·.odd))
    let blockParities := inferBlockParities F oddSums
    let blockSumInvs := inferBlockSumInvs F
    let loopStores := inferLoopStores F
    let rec dfs (fuel : Nat) (b : Label) (sc : GvnScope) (bs : Array Block) (fresh : VReg) :
        Array Block × VReg :=
      match fuel with
      | 0 => (bs, fresh)
      | fuel + 1 =>
          match bs[b]? with
          | none => (bs, fresh)
          | some blk =>
              let extraP := (blockSumInvs[b]?.getD []) ++ (blockParities[b]?.getD [])
              let scIn := if extraP.isEmpty then sc else { sc with facts := (extraP ++ sc.facts).take 64 }
              let (blk', sc1, edgeInfos, fresh1) := optBlock keep or1Set scIn fresh blk
              let bs1 := bs.set! b blk'
              let kids := children[b]?.getD []
              kids.foldl (init := (bs1, fresh1)) fun (bsAcc, frAcc) ch =>
                -- Refine scope for single-predecessor dominated child `ch`
                let scChild :=
                  if preds[ch]?.getD 0 == 1 then
                    match edgeInfos.filter (fun (t, _, _) => t == ch) with
                    | [(_, pfs, eArgs)] =>
                        let scF := if pfs.isEmpty then sc1 else { sc1 with facts := (pfs ++ sc1.facts).take 64, rangeMap := GvnRange.narrowByFacts sc1.rangeMap pfs }
                        match bsAcc[ch]? with
                        | some chBlk =>
                            if chBlk.params.length == eArgs.length then
                              (chBlk.params.zip eArgs).foldl (init := scF) fun s (p, a) =>
                                let ea := (argToSym (symOf sc1) a).norm
                                { s with copyMap := s.copyMap.insert p a, symMap := s.symMap.insert p ea }
                            else scF
                        | none => scF
                    | _ => { sc1 with memEq := [] }
                  else
                    let keptMem := match loopStores[ch]?.join with
                      | some info => loopSurvivingMemEq sc1 (blockParities[ch]?.getD []) info
                      | none => mergeSurvivingMemEq F doms predsList sc1 b ch
                    let entryFacts : List PFact :=
                      let ps := predsList[ch]?.getD []
                      let nonBack := ps.filter fun p => !Lir.Func.dominates doms ch p
                      if nonBack == [b] then
                        match edgeInfos.filter (fun (t, _, _) => t == ch) with
                        | [(_, pfs, _)] => pfs
                        | _ => []
                      else []
                    let scM :=
                      { sc1 with
                        memEq := keptMem
                        facts := if entryFacts.isEmpty then sc1.facts else (entryFacts ++ sc1.facts).take 64
                        rangeMap := if entryFacts.isEmpty then sc1.rangeMap else GvnRange.narrowByFacts sc1.rangeMap entryFacts }
                    let identPs := identicalMergeParams F doms defMap predsList sc1.copyMap ch
                    identPs.foldl (init := scM) fun s (p, a) =>
                      let ea := (argToSym (symOf sc1) a).norm
                      { s with copyMap := s.copyMap.insert p a, symMap := s.symMap.insert p ea }
                dfs fuel ch scChild bsAcc frAcc
    let (bsFinal, _) := dfs (n + 1) 0 { oddSums } F.blocks fresh0
    { F with blocks := bsFinal }

/-! ## Intra-block Dead Store Elimination (DSE) -/

/-- Backward DSE over one call-free segment, given symbolic register map `symMap` before
each statement. Mirrors `SymMem.write` / `dropShadowed` / `readAux` exactly. -/
private def dseSegment (sym0 : Src.NatMap SymExpr) (stmts : List Stmt) : List Stmt :=
  -- Forward pass: attach `(stmt, ca?)` where `ca?` is the `ConstAddr` for `.load`/`.store`
  let lookup (m : Src.NatMap SymExpr) (x : VReg) : SymExpr := m.getD x (.reg x)
  let (_, annotatedRev) := stmts.foldl (init := (sym0, ([] : List (Stmt × Option (Width × Option ConstAddr)))))
    fun (m, acc) s =>
      match s with
      | .assign x (.load w _ addr) =>
          let ca := toConstAddr (lookup m) addr
          (m.insert x (.reg x), (s, some (w, ca)) :: acc)
      | .assign x r =>
          let e := match r with
            | .arg a => (argToSym (lookup m) a).norm
            | .bin o w a b => mkBin o w (argToSym (lookup m) a).norm (argToSym (lookup m) b).norm
            | .addr ad => (addrToSym (lookup m) ad).norm
            | _ => .reg x
          (m.insert x (capSym x e), (s, none) :: acc)
      | .limb r1 r2 _ =>
          ((m.insert r1 (.reg r1)).insert r2 (.reg r2), (s, none) :: acc)
      | .store w addr _ =>
          let ca := toConstAddr (lookup m) addr
          (m, (s, some (w, ca)) :: acc)
      | .call .. => (m, (s, none) :: acc)
  -- Backward pass: maintain `overwritten` slots guaranteed overwritten later with no intervening may-alias
  let (_, kept) := annotatedRev.foldl (init := (([] : List (Width × Option ConstAddr)), ([] : List Stmt)))
    fun (over, acc) (s, info?) =>
      match s, info? with
      | .store w _ _, some (_, ca) =>
          if over.any (fun (ow, oca) => constAddrSame w ca ow oca) then
            -- Shadowed dead store! Drop it!
            (over, acc)
          else
            -- Keep store; drop any `over` entries that may-alias this store (cannot commute past it)
            let over1 := over.filter fun (ow, oca) => constAddrDisjoint w ca ow oca
            let over2 := if ca.isSome then (w, ca) :: over1 else over1
            (over2, s :: acc)
      | .assign _ (.load ..), some (wl, cal) =>
          -- A load makes any may-aliasing store live!
          let over1 := over.filter fun (ow, oca) => constAddrDisjoint wl cal ow oca
          (over1, s :: acc)
      | _, _ => (over, s :: acc)
  kept

/-- Run intra-block DSE across all segments of all blocks of `F`. -/
def dseFunc (F : Func) : Func :=
  let optBlk (blk : Block) : Block :=
    let rec go (cur : List Stmt) : List Stmt → List Stmt
      | [] => dseSegment .leaf cur.reverse
      | .call rs f as :: rest =>
          dseSegment .leaf cur.reverse ++ [.call rs f as] ++ go [] rest
      | s :: rest => go (s :: cur) rest
    { blk with body := (go [] blk.body.toList).toArray }
  { F with blocks := F.blocks.map optBlk }

/-! ## Fixpoint Dead Code Elimination (DCE) -/

/-- Single pass of DCE: deletes pure `.assign`/`.limb` statements and block parameters whose
defs are unused across the function (filtering matching incoming edge arguments). -/
private def dceStep (F : Func) : Func × Bool :=
  let used0 : Src.NatSet := F.blocks.foldl (init := (Src.NatMap.leaf : Src.NatSet)) fun u blk =>
    let u1 := blk.term.uses.foldl (fun s x => s.insert x) u
    let u2 := blk.term.edgeUses.foldl (fun s x => s.insert x) u1
    blk.body.foldl (init := u2) fun s st =>
      st.uses.foldl (fun acc x => acc.insert x) s
  let masks : Array (List Bool) := F.blocks.map fun blk =>
    blk.params.map fun p => used0.contains p
  let anyDeadParam : Bool := masks.any fun m => m.any fun keep => !keep
  let filterEdge (e : Edge) : Edge :=
    match masks[e.target]? with
    | some mask =>
        if e.args.length == mask.length then
          { e with args := (e.args.zip mask).filterMap fun (a, k) => if k then some a else none }
        else e
    | none => e
  let (blocks', changed) := (List.range F.blocks.size).foldl (init := (#[], anyDeadParam)) fun (bs, ch) i =>
    let blk := F.blocks[i]!
    let (body', bch) := blk.body.foldl (init := (#[], false)) fun (acc, c) st =>
      match st with
      | .assign x _ =>
          if used0.contains x then (acc.push st, c) else (acc, true)
      | .limb r1 r2 _ =>
          if used0.contains r1 || used0.contains r2 then (acc.push st, c) else (acc, true)
      | .store .. | .call .. => (acc.push st, c)
    let params' :=
      if anyDeadParam then
        let mask := masks[i]!
        (blk.params.zip mask).filterMap fun (p, k) => if k then some p else none
      else blk.params
    let term' :=
      if anyDeadParam then blk.term.setEdges (blk.term.edges.map filterEdge) else blk.term
    (bs.push { blk with params := params', body := body', term := term' }, ch || bch)
  ({ F with blocks := blocks' }, changed)

/-- Fixpoint DCE over `F`. -/
def dceFunc (F : Func) : Func :=
  let totalItems := F.blocks.foldl (fun acc b => acc + b.body.size + b.params.length) 0
  let rec go : Nat → Func → Func
    | 0, cur => cur
    | fuel + 1, cur =>
        let (cur', ch) := dceStep cur
        if !ch then cur' else go fuel cur'
  go (totalItems + 2) F

/-! ## Order-preserving unreachable block pruning -/

/-- Remove unreachable blocks while preserving the relative order of all kept blocks
(so `b1 ≤ b2 ↔ newIdx b1 ≤ newIdx b2` and all back-edge charges stay identical). -/
def pruneUnreachable (F : Func) : Func :=
  let n := F.blocks.size
  if n ≤ 1 then F
  else
    let reach := F.rpoIndex.map Option.isSome
    if reach.all id then F
    else
      let (newIdx, _) := (List.range n).foldl (init := (Array.replicate n 0, 0)) fun (arr, next) b =>
        if reach[b]! then (arr.set! b next, next + 1) else (arr, next)
      let remapEdge (e : Edge) : Edge :=
        { e with target := newIdx[e.target]?.getD e.target }
      let remapTerm (t : Term) : Term :=
        t.setEdges (t.edges.map remapEdge)
      let kept := (List.range n).filterMap fun b =>
        if reach[b]! then
          (F.blocks[b]?).map fun blk => { blk with term := remapTerm blk.term }
        else none
      { F with blocks := kept.toArray }

/-- Compact sparse high virtual registers (such as shifted registers produced by repeated
`IfConv`/`Unroll` steps) into dense unused slots while preserving `F.params` and all low
registers unchanged, returning the compacted function and its renaming map. Prevents exponential
`3^N` growth of `Func.defBound` across repeated structural rewrites. -/
def compactVRegsWithMap (F : Func) : Func × Src.NatMap VReg :=
  let (allDefsRev, maxDef) :=
    let init := F.params.foldl (init := (([] : List VReg), (0 : VReg))) fun (ds, mx) x =>
      (x :: ds, max mx x)
    F.blocks.foldl (init := init) fun acc blk =>
      let acc1 := blk.params.foldl (fun (ds, mx) x => (x :: ds, max mx x)) acc
      let acc2 := blk.body.foldl (init := acc1) fun a st =>
        st.defs.foldl (fun (ds, mx) x => (x :: ds, max mx x)) a
      blk.term.defs.foldl (fun (ds, mx) x => (x :: ds, max mx x)) acc2
  let maxParam := F.params.foldl max 0
  let defCount := allDefsRev.length
  let thresh := max (maxParam + 1) (2 * defCount + 64)
  if maxDef < thresh then (F, .leaf)
  else
    let paramSet := Src.NatSet.ofList F.params
    let keptSet : Src.NatSet := allDefsRev.foldl (init := paramSet) fun s x =>
      if x < thresh then s.insert x else s
    let rec nextFree (fuel : Nat) (used : Src.NatSet) (k : VReg) : VReg :=
      match fuel with
      | 0 => k
      | fuel' + 1 => if used.contains k then nextFree fuel' used (k + 1) else k
    let fuel := defCount + F.params.length + 2
    let (renMap, _, _) := allDefsRev.reverse.foldl
        (init := ((.leaf : Src.NatMap VReg), keptSet, (0 : VReg))) fun (mp, used, cur) x =>
      if x < thresh || paramSet.contains x || (mp.get? x).isSome then (mp, used, cur)
      else
        let fresh := nextFree fuel used cur
        (mp.insert x fresh, used.insert fresh, fresh + 1)
    let mr (x : VReg) : VReg := renMap.getD x x
    let ma : Arg → Arg
      | .v x => .v (mr x)
      | .imm w => .imm w
    let mb : Base → Base
      | .v x => .v (mr x)
      | .ctx => .ctx
    let mm (m : Addr) : Addr :=
      { m with base := m.base.map mb, index := m.index.map fun (x, s) => (mr x, s) }
    let mrhs : Rhs → Rhs
      | .arg a => .arg (ma a)
      | .bin o w a b => .bin o w (ma a) (ma b)
      | .load w e m => .load w e (mm m)
      | .addr m => .addr (mm m)
      | .select c w a b t f => .select c w (ma a) (ma b) (ma t) (ma f)
      | .test c w a b => .test c w (ma a) (ma b)
      | .bsr64 a => .bsr64 (ma a)
    let mlimb : LimbOp → LimbOp
      | .mulWide64 a b => .mulWide64 (ma a) (ma b)
      | .divWide64 hi lo d => .divWide64 (ma hi) (ma lo) (ma d)
      | .addCarry64 a b c => .addCarry64 (ma a) (ma b) (ma c)
      | .subBorrow64 a b c => .subBorrow64 (ma a) (ma b) (ma c)
      | .mulAddCarry64 a b acc c => .mulAddCarry64 (ma a) (ma b) (ma acc) (ma c)
    let mstmt : Stmt → Stmt
      | .assign x r => .assign (mr x) (mrhs r)
      | .limb r1 r2 op => .limb (mr r1) (mr r2) (mlimb op)
      | .store w m a => .store w (mm m) (ma a)
      | .call rs fn as => .call (rs.map mr) fn (as.map ma)
    let medge (e : Edge) : Edge := { e with args := e.args.map ma }
    let mterm : Term → Term
      | .jump e => .jump (medge e)
      | .br c w a b t f => .br c w (ma a) (ma b) (medge t) (medge f)
      | .brOvf o x a b ok ovf => .brOvf o (mr x) (ma a) (ma b) (medge ok) (medge ovf)
      | .ret as => .ret (as.map ma)
      | .tail fn as => .tail fn (as.map ma)
      | .fail r => .fail r
      | .trap => .trap
    ({ F with blocks := F.blocks.map fun blk =>
        { blk with
          params := blk.params.map mr
          body := blk.body.map mstmt
          term := mterm blk.term } }, renMap)

/-- Compact sparse high virtual registers into dense unused slots. -/
def compactVRegs (F : Func) : Func :=
  (compactVRegsWithMap F).1

/-! ## Fused `mulAddCarry64` peephole -/

/-- Count total uses of every virtual register across a function. -/
private def countUses (F : Func) : Src.NatMap Nat :=
  let inc (m : Src.NatMap Nat) (x : VReg) : Src.NatMap Nat :=
    m.insert x (m.getD x 0 + 1)
  F.blocks.foldl (init := .leaf) fun m blk =>
    let m1 := blk.term.uses.foldl inc m
    let m2 := blk.term.edgeUses.foldl inc m1
    blk.body.foldl (init := m2) fun acc st => st.uses.foldl inc acc

private def isAddPair (u v : Arg) (x y : VReg) : Bool :=
  (u == .v x && v == .v y) || (u == .v y && v == .v x)

private def argUsesReg (a : Arg) (x : VReg) : Bool :=
  a == .v x

/-- Fuse canonical `mulWide64 + addCarry64(_, _, 0) + add` (3-stmt half-form) and
`mulWide64 + 2×addCarry64(_, _, 0) + 2×add` (5-stmt full `Nat.LimbOps.mulAddCarry64` form)
into a single `.limb lo hi (.mulAddCarry64 a b acc carry)` statement whenever intermediates are
single-use. Certified directly by `Lir.Opt.check` via `mulAddCarrySym`. -/
def fuseMulAddCarryStmts (uses : Src.NatMap Nat) : List Stmt → List Stmt
  | .limb pLo pHi (.mulWide64 a b) ::
    .limb s1 c1 (.addCarry64 (.v pLo') acc (.imm 0)) ::
    .limb lo c2 (.addCarry64 (.v s1') carry (.imm 0)) ::
    .assign h1 (.bin .add .w64 u1 v1) ::
    .assign hi (.bin .add .w64 u2 v2) :: rest =>
      if pLo' == pLo && s1' == s1 && carry != .imm 0 &&
          isAddPair u1 v1 pHi c1 && isAddPair u2 v2 h1 c2 &&
          pLo != pHi && s1 != c1 && lo != c2 && lo != hi &&
          pLo != s1 && pLo != c1 && pHi != s1 && pHi != c1 &&
          !argUsesReg acc pLo && !argUsesReg acc pHi &&
          !argUsesReg carry pLo && !argUsesReg carry pHi &&
          !argUsesReg carry s1 && !argUsesReg carry c1 &&
          uses.getD pLo 0 == 1 && uses.getD pHi 0 == 1 &&
          uses.getD s1 0 == 1 && uses.getD c1 0 == 1 &&
          uses.getD c2 0 == 1 && uses.getD h1 0 == 1 then
        .limb lo hi (.mulAddCarry64 a b acc carry) :: fuseMulAddCarryStmts uses rest
      else
        .limb pLo pHi (.mulWide64 a b) ::
          fuseMulAddCarryStmts uses
            (.limb s1 c1 (.addCarry64 (.v pLo') acc (.imm 0)) ::
             .limb lo c2 (.addCarry64 (.v s1') carry (.imm 0)) ::
             .assign h1 (.bin .add .w64 u1 v1) ::
             .assign hi (.bin .add .w64 u2 v2) :: rest)
  | .limb pLo pHi (.mulWide64 a b) ::
    .limb lo c1 (.addCarry64 (.v pLo') acc (.imm 0)) ::
    .assign hi (.bin .add .w64 u1 v1) :: rest =>
      if pLo' == pLo && isAddPair u1 v1 pHi c1 &&
          pLo != pHi && lo != c1 && lo != hi &&
          !argUsesReg acc pLo && !argUsesReg acc pHi &&
          uses.getD pLo 0 == 1 && uses.getD pHi 0 == 1 && uses.getD c1 0 == 1 then
        .limb lo hi (.mulAddCarry64 a b acc (.imm 0)) :: fuseMulAddCarryStmts uses rest
      else
        .limb pLo pHi (.mulWide64 a b) ::
          fuseMulAddCarryStmts uses
            (.limb lo c1 (.addCarry64 (.v pLo') acc (.imm 0)) ::
             .assign hi (.bin .add .w64 u1 v1) :: rest)
  | s :: rest => s :: fuseMulAddCarryStmts uses rest
  | [] => []

/-- Run `mulAddCarry64` fusion across all blocks of `F`. -/
def fuseMulAddCarryFunc (F : Func) : Func :=
  let uses := countUses F
  { F with blocks := F.blocks.map fun blk => { blk with body := (fuseMulAddCarryStmts uses blk.body.toList).toArray } }

/-- Backward demanded low-bit mask elimination: drops redundant `x := a & m` (where
`m = 2^n - 1`) when every use of `x` flows exclusively through `.w64` modular operations
(`+`, `-`, `*`, `&`, `|`, `^`) into an outer low-bit mask `k` with `(k &&& m) == k`.
Validated fail-closed by `Check.lean` via `Sym.stripLowMask`. -/
def elimRedundantMasksFunc (F : Func) : Func :=
  let fullMask : Word := 0xffffffffffffffff
  let joinMask (cur : Option Word) (m : Word) : Word :=
    match cur with
    | none => m
    | some c => c ||| m
  let markArg (dm : Src.NatMap Word) (a : Arg) (m : Word) : Src.NatMap Word :=
    match a with
    | .v r => dm.insert r (joinMask (dm.get? r) m)
    | .imm _ => dm
  let markAll (dm : Src.NatMap Word) (vs : List VReg) : Src.NatMap Word :=
    vs.foldl (fun acc r => acc.insert r fullMask) dm
  let isModOp : BinOp → Bool
    | .add | .sub | .mul | .and | .or | .xor => true
    | _ => false
  let stepOnce (dm0 : Src.NatMap Word) : Src.NatMap Word :=
    F.blocks.foldl (init := dm0) fun acc blk =>
      let accT := markAll (markAll acc blk.term.uses) blk.term.edgeUses
      blk.body.toList.reverse.foldl (init := accT) fun dm st =>
        match st with
        | .assign x r =>
            let dx := dm.getD x 0
            match r with
            | .arg a =>
                if dx == 0 then dm else markArg dm a dx
            | .bin .and .w64 (.v a) (.imm k)
            | .bin .and .w64 (.imm k) (.v a) =>
                if (lowMaskExp k).isSome then
                  let need := if dx == 0 then 0 else dx &&& k
                  if need == 0 then dm else markArg dm (.v a) need
                else
                  markAll dm r.uses
            | .bin o .w64 a b =>
                if isModOp o && (dx == 0 || (lowMaskExp dx).isSome) then
                  if dx == 0 then dm else markArg (markArg dm a dx) b dx
                else
                  markAll dm r.uses
            | _ => markAll dm r.uses
        | .limb _ _ _ | .store .. | .call .. => markAll dm st.uses
  let rec fix (fuel : Nat) (dm : Src.NatMap Word) : Src.NatMap Word :=
    match fuel with
    | 0 => dm
    | fuel' + 1 =>
        let dm' := stepOnce dm
        if dm'.toList == dm.toList then dm else fix fuel' dm'
  let demanded := fix 8 .leaf
  let rewriteStmt : Stmt → Stmt
    | .assign x (.bin .and .w64 (.v a) (.imm m)) =>
        if (lowMaskExp m).isSome then
          let dx := demanded.getD x fullMask
          if dx != 0 && (lowMaskExp dx).isSome && (dx &&& m) == dx then
            .assign x (.arg (.v a))
          else .assign x (.bin .and .w64 (.v a) (.imm m))
        else .assign x (.bin .and .w64 (.v a) (.imm m))
    | .assign x (.bin .and .w64 (.imm m) (.v a)) =>
        if (lowMaskExp m).isSome then
          let dx := demanded.getD x fullMask
          if dx != 0 && (lowMaskExp dx).isSome && (dx &&& m) == dx then
            .assign x (.arg (.v a))
          else .assign x (.bin .and .w64 (.imm m) (.v a))
        else .assign x (.bin .and .w64 (.imm m) (.v a))
    | s => s
  { F with blocks := F.blocks.map fun blk => { blk with body := blk.body.map rewriteStmt } }

/-- Blocks belonging to any natural loop of `F`. -/
private def loopMemberBlocks (F : Func) : Src.NatSet :=
  let n := F.blocks.size
  let doms := F.dominators
  let preds := F.preds
  (List.range n).foldl (init := .leaf) fun acc h =>
    if h == 0 then acc
    else
      let backs := (preds[h]?.getD []).filter fun b => Lir.Func.dominates doms h b
      if backs.isEmpty then acc
      else
        let lnodes := naturalLoopNodes n preds h backs
        lnodes.toList.foldl (fun s (b, _) => s.insert b) acc

/-- Mark trivial single-predecessor empty-body forward-jump out-of-bounds / empty-array fallback
arms as `cold := true` strictly outside natural loops (preserving hot-loop fallthrough layout). -/
def markOobArmsCold (F : Func) : Func :=
  let n := F.blocks.size
  if n < 2 then F
  else
    let inLoop := loopMemberBlocks F
    let preds := F.predCounts
    let isTrivialFallback (l : Label) : Bool :=
      !inLoop.contains l &&
      preds[l]?.getD 0 == 1 &&
      match F.blocks[l]? with
      | some b =>
          !b.cold && b.params.isEmpty && b.body.isEmpty &&
          match b.term with
          | .jump e => e.target > l && e.args.all (fun | .imm _ => true | _ => false)
          | _ => false
      | none => false
    let rec reachesMemOp : Nat → Label → Bool
      | 0, _ => false
      | fuel + 1, l =>
          match F.blocks[l]? with
          | none => false
          | some b =>
              if b.body.any (fun | .assign _ (.load ..) | .store .. => true | _ => false) then true
              else match b.term with
              | .jump e => e.target > l && reachesMemOp fuel e.target
              | .br _ _ _ _ t f =>
                  (t.target > l && !(F.blocks[t.target]?.map Block.cold |>.getD true) && reachesMemOp fuel t.target) ||
                  (f.target > l && !(F.blocks[f.target]?.map Block.cold |>.getD true) && reachesMemOp fuel f.target)
              | _ => false
    let coldMarks : Src.NatSet :=
      (List.range n).foldl (init := .leaf) fun acc b =>
        if inLoop.contains b then acc
        else match F.blocks[b]? with
        | none => acc
        | some blk =>
            let cand? : Option (Label × Label) :=
              match blk.term with
              | .br .tnz .w64 (.v _) (.imm 1) t f => some (t.target, f.target)
              | .br .tz .w64 (.v _) (.imm 1) t f => some (f.target, t.target)
              | .br .ult .w64 _ _ t f | .br .ule .w64 _ _ t f => some (f.target, t.target)
              | .br .ugt .w64 _ _ t f | .br .uge .w64 _ _ t f => some (t.target, f.target)
              | _ => none
            match cand? with
            | some (coldArm, hotArm) =>
                if coldArm != hotArm && isTrivialFallback coldArm && reachesMemOp 4 hotArm then
                  acc.insert coldArm
                else acc
            | none => acc
    if coldMarks.toList.isEmpty then F
    else
      { F with blocks := (List.range n).toArray.map fun b =>
          let blk := F.blocks[b]!
          if coldMarks.contains b then { blk with cold := true } else blk }

/-! ## Validated little-endian byte load/store widening (`widenMemOpsFunc`) -/

private structure WideLoadTree where
  epoch : Nat
  base : Option Base
  index : Option (VReg × X86.Scale)
  baseDisp : Int
  mask : Nat
  deriving BEq, Repr

private def resolveWideAddr (addrDef : Src.NatMap Addr) (m : Addr) : Addr :=
  match m.base, m.index with
  | some (.v r), none =>
      match addrDef.get? r with
      | some m0 =>
          let d' := m0.disp + m.disp
          if fitsI32 d' then { m0 with disp := d' } else m
      | none => m
  | _, _ => m

private def recordAddrDef (addrDef : Src.NatMap Addr) : Stmt → Src.NatMap Addr
  | .assign r (.addr m) =>
      let m' := resolveWideAddr addrDef m
      if fitsI32 m'.disp then addrDef.insert r m' else addrDef
  | .assign r (.bin .add .w64 (.v p) (.imm k))
  | .assign r (.bin .add .w64 (.imm k) (.v p)) =>
      match immAsSmallInt? k with
      | some ki =>
          let m' := resolveWideAddr addrDef { base := some (.v p), index := none, disp := ki }
          if fitsI32 m'.disp then addrDef.insert r m' else addrDef
      | none => addrDef
  | .assign r (.bin .sub .w64 (.v p) (.imm k)) =>
      match immAsSmallInt? (0 - k) with
      | some ki =>
          let m' := resolveWideAddr addrDef { base := some (.v p), index := none, disp := ki }
          if fitsI32 m'.disp then addrDef.insert r m' else addrDef
      | none => addrDef
  | .assign r (.arg (.v p)) =>
      match addrDef.get? p with
      | some m0 => addrDef.insert r m0
      | none => addrDef
  | _ => addrDef

/-- Widen little-endian byte-load-shift-or/add trees (`w8×2 → w16`, `w8×4 → w32`, `w8×8 → w64`)
within one call-free straight-line segment, choosing maximal width per tree and never widening
across an intervening store. Dead constituent byte loads/shifts are removed by `dceFunc`. -/
private def widenLoadsSeg (initAddrDef : Src.NatMap Addr) (seg : List Stmt) :
    List Stmt × Src.NatMap Addr :=
  let (addrDef', _, _, cands, superseded) :=
    seg.zipIdx.foldl
      (init := (initAddrDef, (0 : Nat), (Src.NatMap.leaf : Src.NatMap WideLoadTree),
        ([] : List (Nat × VReg × Width × Addr)), (.leaf : Src.NatSet)))
      fun (ad, ep, trees, cands, sup) (st, idx) =>
        let ad' := recordAddrDef ad st
        match st with
        | .store .. => (ad', ep + 1, trees, cands, sup)
        | .assign r (.load .w8 .zero m) =>
            let m' := resolveWideAddr ad' m
            if fitsI32 m'.disp then
              let t : WideLoadTree :=
                { epoch := ep, base := m'.base, index := m'.index, baseDisp := m'.disp, mask := 1 }
              (ad', ep, trees.insert r t, cands, sup)
            else (ad', ep, trees, cands, sup)
        | .assign r (.bin .and w (.v x) (.imm k))
        | .assign r (.bin .and w (.imm k) (.v x)) =>
            if (w == .w64 || w == .w32) && k == 0xff then
              match trees.get? x with
              | some t =>
                  if t.epoch == ep && t.mask == 1 then (ad', ep, trees.insert r t, cands, sup)
                  else (ad', ep, trees, cands, sup)
              | none => (ad', ep, trees, cands, sup)
            else (ad', ep, trees, cands, sup)
        | .assign r (.bin .shl w (.v x) (.imm sh)) =>
            if w == .w64 || w == .w32 then
              let shN := (sh &&& Lir.shiftMask w).toNat
              if shN % 8 == 0 then
                let k := shN / 8
                match trees.get? x with
                | some t =>
                    let bd := t.baseDisp - (k : Int)
                    if t.epoch == ep && t.mask == 1 && k < w.bytes && fitsI32 bd then
                      let t' : WideLoadTree := { t with baseDisp := bd, mask := 1 <<< k }
                      (ad', ep, trees.insert r t', cands, sup)
                    else (ad', ep, trees, cands, sup)
                | none => (ad', ep, trees, cands, sup)
              else (ad', ep, trees, cands, sup)
            else (ad', ep, trees, cands, sup)
        | .assign r (.bin o w (.v a) (.v b)) =>
            if (o == .or || o == .add) && (w == .w64 || w == .w32) then
              match trees.get? a, trees.get? b with
              | some ta, some tb =>
                  if ta.epoch == ep && tb.epoch == ep &&
                     ta.base == tb.base && ta.index == tb.index && ta.baseDisp == tb.baseDisp &&
                     (ta.mask &&& tb.mask) == 0 then
                    let m := ta.mask ||| tb.mask
                    let t' : WideLoadTree := { ta with mask := m }
                    let trees' := trees.insert r t'
                    let wideW? : Option Width :=
                      if m == 0xff && w == .w64 then some .w64
                      else if m == 0xf then some .w32
                      else if m == 0x3 then some .w16
                      else none
                    let sup' := Src.NatSet.insert (Src.NatSet.insert sup a) b
                    match wideW? with
                    | some ww =>
                        let addr : Addr := { base := ta.base, index := ta.index, disp := ta.baseDisp }
                        (ad', ep, trees', (idx, r, ww, addr) :: cands, sup')
                    | none => (ad', ep, trees', cands, sup')
                  else (ad', ep, trees, cands, sup)
              | _, _ => (ad', ep, trees, cands, sup)
            else (ad', ep, trees, cands, sup)
        | _ => (ad', ep, trees, cands, sup)
  let active := cands.filter fun (_, r, _, _) => !superseded.contains r
  if active.isEmpty then (seg, addrDef')
  else
    let replMap : Src.NatMap (VReg × Width × Addr) :=
      active.foldl (init := .leaf) fun m (idx, r, w, a) => m.insert idx (r, w, a)
    let seg' := seg.zipIdx.map fun (st, idx) =>
      match replMap.get? idx with
      | some (r, w, a) => .assign r (.load w .zero a)
      | none => st
    (seg', addrDef')

private structure ByteStoreInfo where
  stmtIdx : Nat
  base : Option Base
  index : Option (VReg × X86.Scale)
  disp : Int
  val : Arg
  deriving Repr

/-- Match a window of `n` consecutive `.store .w8` entries against a single LE wide store of width
`w` (`w.bytes = n`) with either a shared source register `v` (via `valOrigin`) or immediate bytes. -/
private def matchStoreWindow (valOrigin : Src.NatMap (VReg × Nat)) (w : Width)
    (win : List ByteStoreInfo) : Option (Addr × Arg) :=
  match win with
  | [] => none
  | first :: rest =>
      let n := w.bytes
      if win.length != n then none
      else if !(rest.all fun s => s.base == first.base && s.index == first.index) then none
      else
        let minDisp := win.foldl (init := first.disp) fun acc s => if s.disp < acc then s.disp else acc
        if !fitsI32 minDisp then none
        else
          -- Verify exact permutation of offsets `0 .. n - 1`
          let offMask : Option Nat := win.foldl (init := some 0) fun acc s =>
            match acc with
            | none => none
            | some m =>
                let diff := s.disp - minDisp
                if 0 ≤ diff && diff < (n : Int) then
                  let k := diff.toNat
                  if (m &&& (1 <<< k)) == 0 then some (m ||| (1 <<< k)) else none
                else none
          if offMask != some ((1 <<< n) - 1) then none
          else
            let wideAddr : Addr := { base := first.base, index := first.index, disp := minDisp }
            -- Case 1: all immediates
            if win.all (fun s => match s.val with | .imm _ => true | _ => false) then
              let packed : Word := win.foldl (init := 0) fun acc s =>
                match s.val with
                | .imm b =>
                    let k := (s.disp - minDisp).toNat
                    acc ||| ((b &&& 0xff) <<< UInt64.ofNat (8 * k))
                | _ => acc
              some (wideAddr, .imm packed)
            else
              -- Case 2: shared source register `v` (discovered from any lane `k ≥ 1`, or lane `0`)
              let candV? : Option VReg :=
                win.findSome? fun s =>
                  let k := (s.disp - minDisp).toNat
                  match s.val with
                  | .v r =>
                      if k > 0 then
                        match valOrigin.get? r with
                        | some (v, k') => if k' == k then some v else none
                        | none => none
                      else none
                  | _ => none
              match candV? with
              | none => none
              | some v =>
                  let allMatch := win.all fun s =>
                    let k := (s.disp - minDisp).toNat
                    match s.val with
                    | .v r =>
                        if k == 0 then
                          r == v ||
                          match valOrigin.get? r with
                          | some (v', k') => v' == v && k' == 0
                          | none => false
                        else
                          match valOrigin.get? r with
                          | some (v', k') => v' == v && k' == k
                          | none => false
                    | _ => false
                  if allMatch then some (wideAddr, .v v) else none

/-- Widen consecutive LE `.store .w8` sequences (`w8×8 → w64`, `w8×4 → w32`, `w8×2 → w16`)
within one call-free straight-line segment, allowing pure non-memory `.assign` statements between
byte stores and never crossing a `.load` or non-byte `.store`. -/
private def widenStoresSeg (initAddrDef : Src.NatMap Addr) (seg : List Stmt) : List Stmt :=
  -- Collect `valOrigin` and `addrDef`, and split into load-free runs of `.store .w8` indices.
  let (_, valOrigin, runsRev, curRun) :=
    seg.zipIdx.foldl
      (init := (initAddrDef, (Src.NatMap.leaf : Src.NatMap (VReg × Nat)),
        ([] : List (List ByteStoreInfo)), ([] : List ByteStoreInfo)))
      fun (ad, vo, runs, cur) (st, idx) =>
        let ad' := recordAddrDef ad st
        match st with
        | .assign _ (.load ..) =>
            let runs' := if cur.length ≥ 2 then cur.reverse :: runs else runs
            (ad', vo, runs', [])
        | .assign r (.bin .shr w (.v v) (.imm sh)) =>
            let vo' :=
              if w == .w64 || w == .w32 then
                let shN := (sh &&& Lir.shiftMask w).toNat
                if shN % 8 == 0 && shN / 8 < w.bytes then vo.insert r (v, shN / 8) else vo
              else vo
            (ad', vo', runs, cur)
        | .assign r (.bin .and w (.v x) (.imm k))
        | .assign r (.bin .and w (.imm k) (.v x)) =>
            let vo' :=
              if (w == .w64 || w == .w32) && k == 0xff then
                match vo.get? x with
                | some vk => vo.insert r vk
                | none => vo.insert r (x, 0)
              else if w == .w64 && (k == 0xffffffff || k == 0xffff) then
                match vo.get? x with
                | some (v, 0) => vo.insert r (v, 0)
                | none => vo.insert r (x, 0)
                | _ => vo
              else vo
            (ad', vo', runs, cur)
        | .assign r (.arg (.v x)) =>
            let vo' := match vo.get? x with
              | some vk => vo.insert r vk
              | none => vo.insert r (x, 0)
            (ad', vo', runs, cur)
        | .store .w8 m val =>
            let m' := resolveWideAddr ad' m
            if fitsI32 m'.disp then
              let info : ByteStoreInfo :=
                { stmtIdx := idx, base := m'.base, index := m'.index, disp := m'.disp, val := val }
              (ad', vo, runs, info :: cur)
            else
              let runs' := if cur.length ≥ 2 then cur.reverse :: runs else runs
              (ad', vo, runs', [])
        | .store .. =>
            let runs' := if cur.length ≥ 2 then cur.reverse :: runs else runs
            (ad', vo, runs', [])
        | _ => (ad', vo, runs, cur)
  let runs := (if curRun.length ≥ 2 then curRun.reverse :: runsRev else runsRev).reverse
  if runs.isEmpty then seg
  else
    let rec scanRun : Nat → List ByteStoreInfo → Src.NatSet → Src.NatMap Stmt →
        Src.NatSet × Src.NatMap Stmt
      | 0, _, del, rep => (del, rep)
      | _, [], del, rep => (del, rep)
      | fuel + 1, xs, del, rep =>
          let tryW (w : Width) : Option (List ByteStoreInfo × Addr × Arg) :=
            let n := w.bytes
            if xs.length < n then none
            else match matchStoreWindow valOrigin w (xs.take n) with
            | some (addr, val) => some (xs.take n, addr, val)
            | none => none
          match (tryW .w64).orElse (fun _ => (tryW .w32).orElse (fun _ => tryW .w16)) with
          | some (win, addr, val) =>
              let w : Width := if win.length == 8 then .w64 else if win.length == 4 then .w32 else .w16
              match win.reverse with
              | last :: earlier =>
                  let del' := earlier.foldl (fun s info => Src.NatSet.insert s info.stmtIdx) del
                  let rep' := rep.insert last.stmtIdx (.store w addr val)
                  scanRun fuel (xs.drop win.length) del' rep'
              | [] => (del, rep)
          | none =>
              match xs with
              | _ :: rest => scanRun fuel rest del rep
              | [] => (del, rep)
    let (delSet, repMap) := runs.foldl (init := ((.leaf : Src.NatSet), (Src.NatMap.leaf : Src.NatMap Stmt)))
      fun (del, rep) run => scanRun (run.length + 1) run del rep
    if delSet == .leaf && repMap == .leaf then seg
    else
      seg.zipIdx.filterMap fun (st, idx) =>
        if delSet.contains idx then none
        else match repMap.get? idx with
        | some st' => some st'
        | none => some st

/-- Widen little-endian byte loads and byte stores across every call-free segment of `F`. -/
def widenMemOpsFunc (F : Func) : Func :=
  let widenBlock (blk : Block) : Block :=
    let rec go (ad : Src.NatMap Addr) (curRev : List Stmt) (accRev : List Stmt) :
        List Stmt → List Stmt
      | [] =>
          let seg := curRev.reverse
          let (segL, _) := widenLoadsSeg ad seg
          let segS := widenStoresSeg ad segL
          (segS.reverse ++ accRev).reverse
      | (.call rs fn args) :: rest =>
          let seg := curRev.reverse
          let (segL, ad') := widenLoadsSeg ad seg
          let segS := widenStoresSeg ad segL
          go ad' [] (.call rs fn args :: (segS.reverse ++ accRev)) rest
      | st :: rest =>
          go ad (st :: curRev) accRev rest
    { blk with body := (go .leaf [] [] blk.body.toList).toArray }
  { F with blocks := F.blocks.map widenBlock }

/-- Thread empty-array `Array.size` join diamonds (`join(sz): [szRaw := shr .w64 sz, 1;]
br .ult/.uge/.ugt/.ule .w64 i, szRaw/sz -> inBounds | oob`) by redirecting constant-zero
(`sz = 0` or `sz = 1` with `shr 1`) predecessors directly to a fresh hop block `j_empty -> oob`,
inserting an `oob_split` relay when `join` has two distinct successors so no critical edge is
introduced. Leaving the non-empty `Array.size` branch `b1` as the sole predecessor of `join'`
lets `gvnPassFunc` propagate `arr & 1 == 0`, `[arr+8] == t0`, and `i < t0` into `inBounds`,
collapsing all 3 duplicate checks in `Array.getD` / `Array.setIfInBounds`.
Untrusted producer: validated by `checkFuncWithPlan` in `Driver.optimizeFuncWithPlan`. -/
private def threadEmptyArrJoinStep (F : Func) : Option Func :=
  let n := F.blocks.size
  if n ≤ 2 || n ≥ 2400 then none
  else
    let preds := F.preds
    let doms := F.dominators
    let isKnownOddAt (j : Label) : Arg → Bool
      | .imm k => (k &&& 1) == 1
      | .v x =>
          (List.range n).any fun u =>
            if !Lir.Func.dominates doms u j then false
            else match F.blocks[u]? with
            | none => false
            | some b =>
                b.body.any (fun s =>
                  match s with
                  | .assign r (.bin .or .w64 _ (.imm k))
                  | .assign r (.bin .or .w64 (.imm k) _) => r == x && (k &&& 1) == 1
                  | _ => false) ||
                (u != j && match b.term with
                  | .br .tz .w64 (.v r) (.imm 1) _ fE => r == x && Lir.Func.dominates doms fE.target j
                  | .br .tnz .w64 (.v r) (.imm 1) tE _ => r == x && Lir.Func.dominates doms tE.target j
                  | _ => false)
    let usedOutside (skip : Label) (rs : List VReg) : Bool :=
      (List.range n).any fun u =>
        if u == skip then false
        else match F.blocks[u]? with
        | none => false
        | some b =>
            b.body.any (fun s => s.uses.any rs.contains) ||
            b.term.uses.any rs.contains ||
            b.term.edgeUses.any rs.contains
    -- Match candidate join `j`: returns `(j, oobIsTrue, oobEdge, inbEdge, acceptImm1)`.
    let cand? : Option (Label × Bool × Edge × Edge × Bool) :=
      (List.range n).findSome? fun j =>
        if j == 0 then none
        else match F.blocks[j]? with
        | none => none
        | some bj =>
            if bj.cold then none
            else match bj.params with
            | [sz] =>
                let ps := preds[j]?.getD []
                if ps.length < 2 || !ps.all (· < j) then none
                else
                  let matchBr (cmpReg : VReg) (acceptImm1 : Bool) (localRegs : List VReg) :
                      Option (Label × Bool × Edge × Edge × Bool) :=
                    match bj.term with
                    | .br c .w64 a b tE fE =>
                        if !(j < tE.target && j < fE.target) then none
                        else
                          -- Static decision when `cmpReg == 0` (or `cmpReg == 1` with odd `other`):
                          -- `ult _ 0` -> false (`fE`), `uge _ 0` -> true (`tE`),
                          -- `ugt 0 _` -> false (`fE`), `ule 0 _` -> true (`tE`).
                          let oobMatch? : Option (Bool × Arg) :=
                            match c, a, b with
                            | .ult, other, .v r => if r == cmpReg then some (false, other) else none
                            | .uge, other, .v r => if r == cmpReg then some (true, other) else none
                            | .ugt, .v r, other => if r == cmpReg then some (false, other) else none
                            | .ule, .v r, other => if r == cmpReg then some (true, other) else none
                            | _, _, _ => none
                          match oobMatch? with
                          | none => none
                          | some (oobIsTrue, otherArg) =>
                              let accept1 := acceptImm1 || isKnownOddAt j otherArg
                              if usedOutside j localRegs then none
                              else
                                let isEmptyPred (p : Label) : Bool :=
                                  match F.blocks[p]? with
                                  | some bp =>
                                      match bp.term with
                                      | .jump { target := t, args := [.imm k] } =>
                                          t == j && (k == 0 || (accept1 && k == 1))
                                      | _ => false
                                  | none => false
                                let hasEmpty := ps.any isEmptyPred
                                let hasNonEmpty := ps.any fun p => !isEmptyPred p
                                if hasEmpty && hasNonEmpty then
                                  let oobE := if oobIsTrue then tE else fE
                                  let inbE := if oobIsTrue then fE else tE
                                  if oobE.args.any (fun a => a.uses.any localRegs.contains) then none
                                  else some (j, oobIsTrue, oobE, inbE, accept1)
                                else none
                    | _ => none
                  if bj.body.isEmpty then
                    matchBr sz false [sz]
                  else if bj.body.size == 1 then
                    match (bj.body[0]? : Option Stmt) with
                    | some (Stmt.assign szRaw (.bin .shr .w64 (.v sz') (.imm 1))) =>
                        if sz' == sz then matchBr szRaw true [sz, szRaw] else none
                    | _ => none
                  else none
            | _ => none
    match cand? with
    | none => none
    | some (j, oobIsTrue, oobE, inbE, acceptImm1) =>
        let needOobSplit := oobE.target != inbE.target
        let extra := if needOobSplit then 2 else 1
        let shift (l : Label) : Label :=
          if l < j then l else if l == j then j + 1 else l + extra
        let shiftEdge (e : Edge) : Edge := { e with target := shift e.target }
        let shiftTerm (t : Term) : Term := t.setEdges (t.edges.map shiftEdge)
        let oobShifted : Edge := shiftEdge oobE
        let oobCold : Bool := (F.blocks[oobE.target]?.map (·.cold)).getD false
        let jEmptyBlk : Block := { params := [], body := #[], term := .jump oobShifted, cold := false }
        let oobSplitBlk : Block := { params := [], body := #[], term := .jump oobShifted, cold := oobCold }
        let newBlocks : List Block := (List.range n).flatMap fun u =>
          match F.blocks[u]? with
          | none => []
          | some b =>
              if u == j then
                let term' := match b.term with
                  | .br c w a x tE fE =>
                      let tE' := if oobIsTrue && needOobSplit then { target := j + 2, args := [] } else shiftEdge tE
                      let fE' := if !oobIsTrue && needOobSplit then { target := j + 2, args := [] } else shiftEdge fE
                      .br c w a x tE' fE'
                  | t => shiftTerm t
                let join' : Block := { b with term := term' }
                if needOobSplit then [jEmptyBlk, join', oobSplitBlk]
                else [jEmptyBlk, join']
              else
                let term' :=
                  if u < j then
                    match b.term with
                    | .jump { target := t, args := [.imm k] } =>
                        if t == j && (k == 0 || (acceptImm1 && k == 1)) then
                          .jump { target := j, args := [] }
                        else shiftTerm b.term
                    | _ => shiftTerm b.term
                  else shiftTerm b.term
                [{ b with term := term' }]
        some { F with blocks := newBlocks.toArray }

/-- Apply up to `fuel` rounds of empty-array join threading (`threadEmptyArrJoinStep`). -/
def threadEmptyArrJoinFunc (F : Func) : Func :=
  let rec go : Nat → Func → Func
    | 0, cur => cur
    | fuel + 1, cur =>
        match threadEmptyArrJoinStep cur with
        | none => cur
        | some next => go fuel next
  go 8 F

/-- Combined mask-narrowing + empty-array join threading + GVN + DSE + LE load/store widening +
DCE + `mulAddCarry64` fusion + non-loop cold-OOB marking + unreachable-block pruning pass on one
function. Repeats `gvnPassFunc + pruneUnreachable` up to 3 times whenever dead arms were pruned,
so newly exposed single-predecessor blocks immediately receive full fact/copy/memory forwarding. -/
def gvnFunc (F : Func) (keep : List Term := []) (sums : Array (Option CallSummary) := #[]) :
    Func :=
  let F0 := threadEmptyArrJoinFunc (elimRedundantMasksFunc F)
  let rec gvnIter : Nat → Func → Func
    | 0, cur => cur
    | fuel + 1, cur =>
        let g1 := gvnPassFunc cur keep sums
        let g2 := pruneUnreachable g1
        if g2.blocks.size < cur.blocks.size then gvnIter fuel g2 else g2
  let F2 := gvnIter 3 F0
  let F3 := widenMemOpsFunc (dseFunc F2)
  let F4 := dceFunc F3
  markOobArmsCold (fuseMulAddCarryFunc F4)

end IxCC.Lir.Opt
