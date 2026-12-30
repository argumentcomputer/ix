import IxCC.Lir.Opt.Sym
import IxCC.Lir.Opt.Lin
import IxCC.Lir.Graph
import IxCC.Src.NatMap

/-!
# Validated Lir SSA translation validator (`Lir.Opt.check`)

A small, linear-time, kernel-evaluable translation validator for `Lir`
optimizations, split cleanly into:

1. **Trusted validator** (`checkFuncWithPlan`, `checkProgramWithPlan`):
   given a `ProgPlan` (target block map + per-block relational invariants
   `BlockInv`), verifies every reachable block independently by:
   - Splitting block bodies at `.call` statements into local straight-line segments.
   - Symbolically executing each source segment and target segment against a
     shared `SnapTable`, checking every target operation's safety (defined
     operands, readable/writable addresses proven by source execution, nonzero
     divisors/`bsr64`) and final byte-level memory equivalence (`symMemEquiv`).
   - Verifying terminators (including constant/fact/interval branch folding,
     non-overflowing `brOvf` folding, and hoisted `.fail` guards) and edges
     (including preheader / hoisted-guard hops and clock preservation).
2. **Untrusted plan inference** (`inferFuncPlan`, `inferProgPlan`):
   reconstructs `ProgPlan` directly from `(p, q)` using a dominator-guided
   abstract fixpoint so `Lir.Opt.check : Program → Program → Bool` needs no
   external certificate!

Soundness (`IxCC.Lir.Proof.Opt.Sim`) proves `checkProgramWithPlan_sim` for
*any* plan accepted by the trusted validator, so `inferProgPlan` is completely
outside the TCB.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (VReg Label FunId Width Ext Base Addr Arg Cond BinOp Ovf LimbOp
  Rhs Stmt Edge Term Block Func Program Word)

/-! ## Block invariants and verification plans -/

/-- Relational invariant at a block entry (or immediately after a `.call`).
All expressions and facts are memory-free (`isMemFree = true`). -/
structure BlockInv where
  /-- Source registers guaranteed defined in `ρ₁`. -/
  srcDef : List VReg := []
  /-- Target register bindings `(y, e)`: `e` is total/mem-free and `ρ₂[y] = eval e ρ₁`. -/
  tgtOf : List (VReg × SymExpr) := []
  /-- Source register equalities `(x, e)`: `ρ₁[x] = eval e ρ₁`. -/
  srcEq : List (VReg × SymExpr) := []
  /-- Known dominating branch facts over `ρ₁`. -/
  facts : List PFact := []
  /-- Known memory-contents facts `(w, addr, val)` at block entry (all mem-free). -/
  memEq : List MemFact := []
  deriving DecidableEq, Repr, Inhabited

/-- Verification plan for one reachable block of `F`. -/
structure BlockPlan where
  target : Label
  entryInv : BlockInv
  afterCalls : List BlockInv := []
  deriving DecidableEq, Repr, Inhabited

/-- Verification plan for one function `F → G`. `blocks[L]` holds the primary plan for
source block `L`; `extra` holds any additional versioned target blocks for source blocks
duplicated by 2-way preheader / BCE versioning guards. -/
structure FuncPlan where
  blocks : Array (Option BlockPlan)
  extra : List (Label × BlockPlan) := []
  deriving DecidableEq, Repr, Inhabited

/-- Look up the `BlockPlan` for source block `srcL` matching target block `tgtL`. -/
def FuncPlan.findPlan (plan : FuncPlan) (srcL tgtL : Label) : Option BlockPlan :=
  match plan.blocks[srcL]? with
  | some (some bp) =>
      if bp.target == tgtL then some bp
      else (plan.extra.find? fun (s, bp') => s == srcL && bp'.target == tgtL).map Prod.snd
  | _ => (plan.extra.find? fun (s, bp') => s == srcL && bp'.target == tgtL).map Prod.snd

/-! ## Extended fact & memory transfer functions (CompCert CSE-style, validated fail-closed) -/

/-- Extract `(lo, hi)` when `f` directly asserts unsigned 64-bit `lo < hi`. -/
def asUltPair (f : PFact) : Option (SymExpr × SymExpr) :=
  if f.width != .w64 then none
  else match f.cond, f.result with
  | .ult, true | .uge, false => some (f.lhs, f.rhs)
  | .ugt, true | .ule, false => some (f.rhs, f.lhs)
  | _, _ => none

/-- Extract `(lo, hi)` when `f` directly asserts unsigned 64-bit `lo ≤ hi`. -/
def asUlePair (f : PFact) : Option (SymExpr × SymExpr) :=
  if f.width != .w64 then none
  else match f.cond, f.result with
  | .ule, true | .ugt, false => some (f.lhs, f.rhs)
  | .uge, true | .ult, false => some (f.rhs, f.lhs)
  | _, _ => none

/-- Mask upper bound of a narrow-width binary op or zero-extending narrow load (`.w8`/`.w16`/`.w32`). -/
def narrowMask? : SymExpr → Option Word
  | .bin _ bw _ _ => if bw != .w64 then some bw.mask else none
  | .load _ bw .zero _ => if bw != .w64 then some bw.mask else none
  | _ => none

/-- Whether `e` is a narrow-width binary op or zero-extending narrow load whose output is always `≤ k`. -/
def narrowBinLe (e : SymExpr) (k : Word) : Bool :=
  match narrowMask? e with
  | some m => decide (m.toNat ≤ k.toNat)
  | none => false

/-- Decompose an offset-indexed sum `a + b` or `(a + b) + k` into `(a, b, k)`. -/
def splitAdd2 : SymExpr → Option (SymExpr × SymExpr × Word)
  | .bin .add .w64 (.bin .add .w64 a b) (.imm k) => some (a, b, k)
  | .bin .add .w64 _ (.imm _) => none
  | .bin .add .w64 a b => some (a, b, 0)
  | _ => none

/-- Whether `a + b + k` cannot underflow modulo `2^64` (small non-negative `k ≤ 4`, or small
negative offset `neg = 2^64 - k ≤ 4` dominated by `a + b`). -/
def offsetNoUnderflow (facts : List PFact) (a b : SymExpr) (k : Word) : Bool :=
  if k.toNat ≤ 4 then true
  else
    let neg := 2 ^ 64 - k.toNat
    neg ≤ 4 &&
    ((neg == 1 && (parityOf facts a == .odd || parityOf facts b == .odd)) ||
     (let ra := rangeOf facts a; let rb := rangeOf facts b
      ra.lo ≤ ra.hi && rb.lo ≤ rb.hi && neg ≤ ra.lo + rb.lo))

/-- Offset-indexed unsigned transitivity: for `loRaw = a + b + k`, proves `loRaw < hi` (when
`shr1 = false`) or `(loRaw >>> 1) < hi` (when `shr1 = true` and `loRaw` is odd) from `x < lim`,
`off < 2^58`, `lim < 2^58`, and `off + lim + k ≤ hi` (or its tagged-to-raw bound). -/
def ultOffsetCore (facts : List PFact) (loRaw a b : SymExpr) (k : Word) (hi : SymExpr)
    (shr1 : Bool) : Bool :=
  if shr1 && parityOf facts loRaw != .odd then false
  else
    let lim58 : SymExpr := .imm (UInt64.ofNat (2 ^ 58))
    let tryPair (off x : SymExpr) (k' : Word) : Bool :=
      offsetNoUnderflow facts off x k' &&
      condFromFacts facts .ult .w64 off lim58 == some true &&
      facts.any fun f =>
        match asUltPair f with
        | some (x', lim) =>
            x' == x &&
            condFromFacts facts .ult .w64 lim lim58 == some true &&
            let hiLim := mkAdd64 (mkAdd64 off lim) (.imm k')
            if !shr1 then
              condFromFacts facts .ule .w64 hiLim hi == some true
            else
              condFromFacts facts .ule .w64 (mkBin .shr .w64 hiLim (.imm 1)) hi == some true ||
              condFromFacts facts .ule .w64 hiLim (mkAdd64 (mkBin .shl .w64 hi (.imm 1)) (.imm 1)) == some true
        | none => false
    let tryBoth (off x : SymExpr) : Bool :=
      tryPair off x k ||
      tryPair off (mkAdd64 x (.imm 1)) (k - 1) ||
      tryPair off (mkAdd64 x (.imm 2)) (k - 2)
    tryBoth a b || tryBoth b a

/-- Whether `lo < hi` (unsigned 64-bit) follows via 1-hop transitivity, narrow-width bounds,
offset-indexed transitivity, or tagged-to-raw shift monotonicity from `facts`:
- `lo < m ∧ m ≤ hi` or `lo ≤ m ∧ m < hi`
- narrow op/load `lo ≤ m < hi`
- `(x >>> 1) < hi` from `x < m ∧ (odd x ∨ even m) ∧ (m >>> 1) ≤ hi`
- `(x >>> 1) < hi` from `x ≤ m ∧ (m >>> 1) < hi`
- offset-indexed `off + x + k < hi` and `((off + x + k) >>> 1) < hi`
- strip-mined `x < hi - d ⇒ x + c < hi` (`c ≤ d ≤ 16`) -/
def uleSubBound (facts : List PFact) (m hi : SymExpr) (c : Nat) : Bool :=
  match m with
  | .bin .add .w64 h0 (.imm negD) =>
      let d := 2 ^ 64 - negD.toNat
      h0 == hi && c ≤ d && d ≤ 16 &&
      (let rh := rangeOf facts hi; rh.lo ≤ rh.hi && d ≤ rh.lo)
  | _ => false

/-- Extended unsigned `<` transitivity check (see `uleSubBound`). -/
def ultTrans (facts : List PFact) (lo hi : SymExpr) : Bool :=
  (match narrowMask? lo with
   | some m => condFromFacts facts .ult .w64 (.imm m) hi == some true
   | none => false) ||
  facts.any (fun f =>
    match asUltPair f with
    | some (x, m) =>
        (x == lo && (condFromFacts facts .ule .w64 m hi == some true || uleSubBound facts m hi 0)) ||
        (m == hi && condFromFacts facts .ule .w64 lo x == some true) ||
        (match x with
         | .bin .add .w64 a b =>
             (a == lo || b == lo) &&
             (m == hi || condFromFacts facts .ule .w64 m hi == some true) &&
             (condFromFacts facts .uge .w64 x lo == some true ||
              (condFromFacts facts .ult .w64 a (.imm (UInt64.ofNat (2 ^ 58))) == some true &&
               condFromFacts facts .ult .w64 b (.imm (UInt64.ofNat (2 ^ 58))) == some true))
         | _ => false)
    | none =>
        match asUlePair f with
        | some (x, m) =>
            (x == lo && condFromFacts facts .ult .w64 m hi == some true) ||
            (m == hi && condFromFacts facts .ult .w64 lo x == some true) ||
            (match x with
             | .bin .add .w64 a b =>
                 let checkSummand (other : SymExpr) : Bool :=
                   (m == hi || condFromFacts facts .ule .w64 m hi == some true) &&
                   (condFromFacts facts .ugt .w64 other (.imm 0) == some true ||
                    match other with | .imm k => k != 0 | _ => false) &&
                   (condFromFacts facts .uge .w64 x lo == some true ||
                    (condFromFacts facts .ult .w64 a (.imm (UInt64.ofNat (2 ^ 58))) == some true &&
                     condFromFacts facts .ult .w64 b (.imm (UInt64.ofNat (2 ^ 58))) == some true))
                 (a == lo && checkSummand b) || (b == lo && checkSummand a)
             | _ => false)
        | none => false) ||
  (match splitAdd2 lo with
   | some (a, b, k) => ultOffsetCore facts lo a b k hi false
   | none => false) ||
  match lo with
  | .bin .and .w64 x m =>
      condFromFacts facts .ult .w64 m hi == some true ||
      condFromFacts facts .ult .w64 x hi == some true
  | .bin .sub .w64 a b =>
      condFromFacts facts .ule .w64 b a == some true &&
      (condFromFacts facts .ult .w64 a hi == some true ||
       ((condFromFacts facts .ugt .w64 b (.imm 0) == some true ||
         match b with | .imm k => k != 0 | _ => false) &&
        condFromFacts facts .ule .w64 a hi == some true))
  | .bin .shr .w64 x (.imm 1) =>
      (match x with
       | .bin .and .w64 a m =>
           condFromFacts facts .ult .w64 (mkBin .shr .w64 m (.imm 1)) hi == some true ||
           condFromFacts facts .ult .w64 (mkBin .shr .w64 a (.imm 1)) hi == some true
       | _ => false) ||
      (match splitAdd2 x with
       | some (a, b, k) => ultOffsetCore facts x a b k hi true
       | none => false) ||
      facts.any fun f =>
        match asUltPair f with
        | some (x', m) =>
            x' == x &&
            (parityOf facts x == .odd || parityOf facts m == .even) &&
            (condFromFacts facts .ule .w64 (mkBin .shr .w64 m (.imm 1)) hi == some true ||
             condFromFacts facts .ule .w64 m (mkAdd64 (mkBin .shl .w64 hi (.imm 1)) (.imm 1)) == some true)
        | none =>
            match asUlePair f with
            | some (x', m) =>
                x' == x &&
                condFromFacts facts .ult .w64 (mkBin .shr .w64 m (.imm 1)) hi == some true
            | none => false
  | .bin .add .w64 x (.imm kw) =>
      let neg := 2 ^ 64 - kw.toNat
      (1 ≤ neg && neg ≤ 4 &&
       (let rx := rangeOf facts x; rx.lo ≤ rx.hi && neg ≤ rx.lo) &&
       condFromFacts facts .ule .w64 x hi == some true) ||
      (1 ≤ neg && neg < 2 ^ 31 &&
       condFromFacts facts .uge .w64 x (.imm (UInt64.ofNat neg)) == some true &&
       condFromFacts facts .ule .w64 x hi == some true) ||
      (kw.toNat ≤ 8 &&
       facts.any fun f =>
         match asUltPair f with
         | some (x', m) =>
             x' == x &&
             (uleSubBound facts m hi kw.toNat ||
              (condFromFacts facts .ult .w64 m (.imm (UInt64.ofNat (2 ^ 58))) == some true &&
               condFromFacts facts .ule .w64 (mkAdd64 m (.imm kw)) hi == some true))
         | none => false) ||
      let prev := mkAdd64 x (.imm (kw - 2))
      facts.any fun f =>
        match asUltPair f with
        | some (x', m) =>
            x' == prev &&
            condFromFacts facts .ult .w64 m (.imm (UInt64.ofNat (2 ^ 58))) == some true &&
            condFromFacts facts .ult .w64 (mkAdd64 m (.imm 1)) hi == some true
        | none => false
  | .imm a =>
      facts.any fun f =>
        match asUltPair f with
        | some (.imm b, m) =>
            b.toNat ≤ a.toNat && a.toNat - b.toNat ≤ 8 &&
            uleSubBound facts m hi (a.toNat - b.toNat)
        | _ => false
  | _ => false

/-- Check `ultTrans` on `(lo, hi)` first, falling back to `normFacts` only when `facts` is
non-empty and `normFacts` actually simplifies `lo` or `hi`. -/
def ultTransFacts (facts : List PFact) (lo hi : SymExpr) : Bool :=
  ultTrans facts lo hi ||
  (!facts.isEmpty &&
    let loF := lo.normFacts facts; let hiF := hi.normFacts facts
    (loF != lo || hiF != hi) && ultTrans facts loF hiF)

/-- `condFromFacts` plus narrow-width ALU upper bounds and 1-hop unsigned / tagged-to-raw
transitivity (`ultTrans`) for preheader BCE. -/
def condFromFactsExCore (facts : List PFact) (c : Cond) (w : Width) (a b : SymExpr) : Option Bool :=
  match condFromFacts facts c w a b with
  | some r => some r
  | none =>
      if w != .w64 then none
      else
        let a' := a.norm; let b' := b.norm
        match c, b' with
        | .ule, .imm k =>
            if narrowBinLe a' k then some true
            else if !facts.isEmpty && narrowBinLe (a'.normFacts facts) k then some true
            else if ultTransFacts facts b' a' then some false
            else none
        | .ult, _ => if ultTransFacts facts a' b' then some true else none
        | .uge, _ => if ultTransFacts facts a' b' then some false else none
        | .ugt, _ => if ultTransFacts facts b' a' then some true else none
        | .ule, _ => if ultTransFacts facts b' a' then some false else none
        | _, _ => none

/-- Extended fact decision procedure: `condFromFactsExCore`, then the difference-bound walk
(`linCond`) for unsigned 64-bit orders that chain facts through constant offsets. -/
def condFromFactsEx (facts : List PFact) (c : Cond) (w : Width) (a b : SymExpr) : Option Bool :=
  match condFromFactsExCore facts c w a b with
  | some r => some r
  | none => if w == .w64 then linCond facts c a.norm b.norm else none

/-- Structural equivalence closure extending `exprEquiv` with little-endian byte-load widening
leaves (`isWideLoadMatch snap w base e1`). -/
def exprEquivWide : SymExpr → SymExpr → Bool
  | e1, e2 =>
      if exprEquiv e1 e2 then true
      else match e2 with
      | .load snap w .zero base =>
          isWideLoadMatch snap w base e1 ||
          (match e1 with
           | .load s1 w1 .zero a1 => s1 == snap && w1 == w && exprEquivWide a1 base
           | _ => false)
      | .bin o2 w2 a2 b2 =>
          match e1 with
          | .bin o1 w1 a1 b1 =>
              o1 == o2 && w1 == w2 && exprEquivWide a1 a2 && exprEquivWide b1 b2
          | _ => false
      | .select c2 w2 a2 b2 t2 f2 =>
          match e1 with
          | .select c1 w1 a1 b1 t1 f1 =>
              c1 == c2 && w1 == w2 && exprEquivWide a1 a2 && exprEquivWide b1 b2 &&
              exprEquivWide t1 t2 && exprEquivWide f1 f2
          | _ => false
      | .test c2 w2 a2 b2 =>
          match e1 with
          | .test c1 w1 a1 b1 =>
              c1 == c2 && w1 == w2 && exprEquivWide a1 a2 && exprEquivWide b1 b2
          | _ => false
      | .bsr64 a2 => match e1 with | .bsr64 a1 => exprEquivWide a1 a2 | _ => false
      | .mulHi a2 b2 =>
          match e1 with
          | .mulHi a1 b1 => exprEquivWide a1 a2 && exprEquivWide b1 b2
          | _ => false
      | .divQ a2 b2 c2 =>
          match e1 with
          | .divQ a1 b1 c1 => exprEquivWide a1 a2 && exprEquivWide b1 b2 && exprEquivWide c1 c2
          | _ => false
      | .divR a2 b2 c2 =>
          match e1 with
          | .divR a1 b1 c1 => exprEquivWide a1 a2 && exprEquivWide b1 b2 && exprEquivWide c1 c2
          | _ => false
      | .addCLo a2 b2 c2 =>
          match e1 with
          | .addCLo a1 b1 c1 => exprEquivWide a1 a2 && exprEquivWide b1 b2 && exprEquivWide c1 c2
          | _ => false
      | .addCHi a2 b2 c2 =>
          match e1 with
          | .addCHi a1 b1 c1 => exprEquivWide a1 a2 && exprEquivWide b1 b2 && exprEquivWide c1 c2
          | _ => false
      | .subBLo a2 b2 c2 =>
          match e1 with
          | .subBLo a1 b1 c1 => exprEquivWide a1 a2 && exprEquivWide b1 b2 && exprEquivWide c1 c2
          | _ => false
      | .subBHi a2 b2 c2 =>
          match e1 with
          | .subBHi a1 b1 c1 => exprEquivWide a1 a2 && exprEquivWide b1 b2 && exprEquivWide c1 c2
          | _ => false
      | .load s2 w2 ex2 a2 =>
          match e1 with
          | .load s1 w1 ex1 a1 => s1 == s2 && w1 == w2 && ex1 == ex2 && exprEquivWide a1 a2
          | _ => false
      | _ => false

/-- Extended equivalence check: `exprEquivFacts` plus byte-load widening (`exprEquivWide`) and
eliding redundant low-width masks `x & w.mask == x` whenever `x ≤ w.mask` holds under
`condFromFactsEx`. -/
def exprEquivFactsEx (facts : List PFact) (e1 e2 : SymExpr) : Bool :=
  if exprEquivFacts facts e1 e2 || exprEquivWide e1.norm e2.norm then true
  else
    let strip (e : SymExpr) : Option SymExpr :=
      match e.norm with
      | .bin .and .w64 x (.imm k) =>
          if (k == 0xff || k == 0xffff || k == 0xffffffff) &&
             condFromFactsEx facts .ule .w64 x (.imm k) == some true then some x
          else none
      | _ => none
    match strip e1 with
    | some x1 => exprEquivFacts facts x1 e2 ||
        (match strip e2 with | some x2 => exprEquivFacts facts x1 x2 | none => false)
    | none =>
        match strip e2 with
        | some x2 => exprEquivFacts facts e1 x2
        | none => false

/-- Modular interval disjointness for header `[b1 + d1]` (`d1 + w1.bytes ≤ 24`) against a store
at `[b2 + d2]` (`24 ≤ d2`, `d2 + w2.bytes < 2^60`) with a distinct base `base2` (`b2 = base2` or
`b2 = base2 + (x <<< s)` with `s ≤ 3`, `w2.bytes ≤ 2^s`): proves byte-disjointness modulo `2^64`
when `diff := b1 - base2` lies in `[endOff, 2^64 - 24]`. -/
def diffBaseDisjoint (facts : List PFact) (w1 : Width) (b1 : SymExpr) (d1 : Nat)
    (w2 : Width) (b2 : SymExpr) (d2 : Nat) : Bool :=
  if !(d1 + w1.bytes ≤ 24 && 24 ≤ d2 && d2 + w2.bytes < 2 ^ 60) then false
  else
    let hi24 : SymExpr := .imm (UInt64.ofNat (2 ^ 64 - 24))
    let lim58 : SymExpr := .imm (UInt64.ofNat (2 ^ 58))
    let unscaleIdx : SymExpr → SymExpr × Nat
      | .bin .shl .w64 x (.imm s) => (x, (s &&& 63).toNat)
      | e => (e, 0)
    let checkConst (base2 : SymExpr) : Bool :=
      let diff := mkBin .sub .w64 b1 base2
      condFromFactsEx facts .ule .w64 diff hi24 == some true &&
      (condFromFactsEx facts .uge .w64 diff (.imm (UInt64.ofNat (d2 + w2.bytes))) == some true ||
       facts.any fun f =>
         match asUlePair f with
         | some (endOff, diff') =>
             diff' == diff &&
             let (eb, ed) := splitAddrOff endOff
             ed < 2 ^ 60 &&
             let (lim, sh') := unscaleIdx eb
             sh' ≤ 3 && w2.bytes ≤ 2 ^ sh' &&
             let k := if d2 ≤ ed then 0 else (d2 - ed + 2 ^ sh' - 1) / 2 ^ sh'
             k < 2 ^ 58 &&
             condFromFactsEx facts .ult .w64 lim lim58 == some true &&
             (condFromFactsEx facts .ult .w64 (.imm (UInt64.ofNat k)) lim == some true ||
              match lim with
              | .bin .shr .w64 m (.imm 1) =>
                  condFromFactsEx facts .ult .w64 (.imm (UInt64.ofNat (2 * k + 1))) m == some true
              | _ => false)
         | none => false)
    let checkScaled (base2 idx : SymExpr) : Bool :=
      let (x, sh) := unscaleIdx idx
      if !(sh ≤ 3 && w2.bytes ≤ 2 ^ sh) then false
      else
        let diff := mkBin .sub .w64 b1 base2
        condFromFactsEx facts .ule .w64 diff hi24 == some true &&
        facts.any fun f =>
          match asUlePair f with
          | some (endOff, diff') =>
              diff' == diff &&
              match endOff with
              | .imm eW =>
                  d2 ≤ eW.toNat && eW.toNat < 2 ^ 60 &&
                  let limC := (eW.toNat - d2) / 2 ^ sh
                  limC < 2 ^ 58 &&
                  condFromFactsEx facts .ult .w64 x (.imm (UInt64.ofNat limC)) == some true
              | _ =>
                  let (eb, ed) := splitAddrOff endOff
                  ed < 2 ^ 60 &&
                  let (lim, sh') := unscaleIdx eb
                  sh' == sh &&
                  condFromFactsEx facts .ult .w64 lim lim58 == some true &&
                  condFromFactsEx facts .ult .w64 x lim == some true &&
                  let k := if d2 ≤ ed then 0 else (d2 - ed + 2 ^ sh - 1) / 2 ^ sh
                  if k == 0 then true
                  else
                    k ≤ 16 &&
                    (condFromFactsEx facts .ult .w64 (mkAdd64 x (.imm (UInt64.ofNat k))) lim == some true ||
                     match x, lim with
                     | .bin .shr .w64 y (.imm 1), .bin .shr .w64 m (.imm 1) =>
                         (parityOf facts y == .odd || parityOf facts m == .even) &&
                         condFromFactsEx facts .ult .w64 (mkAdd64 y (.imm (UInt64.ofNat (2 * k)))) m == some true
                     | _, _ => false)
          | none => false
    checkConst b2 ||
    match b2 with
    | .bin .add .w64 x y => checkScaled x y || checkScaled y x
    | _ => false

/-- The index `x` of an eight-byte element offset `x <<< 3` or `x * 8` (the normaliser writes
the first). -/
def scaledIdx8 : SymExpr → Option SymExpr
  | .bin .shl .w64 x (.imm s) => if s == 3 then some x else none
  | .bin .mul .w64 x (.imm s) => if s == 8 then some x else none
  | _ => none

/-- The base `D` and element index `x` of `D + x·8` (either operand order). -/
def baseScaled8 : SymExpr → Option (SymExpr × SymExpr)
  | .bin .add .w64 p q =>
      match scaledIdx8 q with
      | some x => some (p, x)
      | none => (scaledIdx8 p).map fun x => (q, x)
  | _ => none

/-- An element access `a2 = b2 + d2` read as `(D, x, dY)`, its bytes at `(D + dY) + 8·x`: `b2 = D + x·8`
with `dY = d2`, or `b2 = D` itself with the constant index `x = (d2 - 24) / 8` and `dY = 24` (an
element at a known index, e.g. a peeled first iteration's store). -/
def ringGapElem (a2 : SymExpr) : Option (SymExpr × SymExpr × Nat) :=
  match baseScaled8 (splitAddrOff a2).1 with
  | some (base, x) => some (base, x, (splitAddrOff a2).2)
  | none =>
      if 24 ≤ (splitAddrOff a2).2 && ((splitAddrOff a2).2 - 24) % 8 == 0 then
        some ((splitAddrOff a2).1, .imm (UInt64.ofNat (((splitAddrOff a2).2 - 24) / 8)), 24)
      else none

/-- Ring-gap disjointness of an access and an element access with **different bases**: `(w1, a1)`
and an element access `(w2, (D + dY) + 8·x)` (`ringGapElem`) are byte-disjoint when, with `Y = D + dY`, the facts give some `L` with
`L <<< 3 ≤ a1 - Y` (one fact, as stated), `w1 ≤ Y - a1`, `x < L` and `L < 2^58`, and `w2 ≤ 8`: on
the 2^64 ring the elements `[Y, Y + 8·L)` then lie between `a1 + w1` and `a1`. A loop that stores
into one array and reads the length word of another keeps that word's value across its stores
under such guards (both differences are computed once, before the loop). -/
def ringGapDisjoint (facts : List PFact) (w1 : Width) (a1 : SymExpr) (w2 : Width) (a2 : SymExpr) : Bool :=
  match ringGapElem a2 with
  | none => false
  | some (base, x, dY) =>
      let y : SymExpr := .bin .add .w64 base (.imm (UInt64.ofNat dY))
      -- the cheap tests first: most programs have no `_ <<< 3 ≤ _` fact, and then nothing else runs
      decide (w2.bytes ≤ 8) &&
      (facts.any fun f =>
        match asUlePair f with
        | some (.bin .shl .w64 l (.imm s), g) =>
            s == 3 && exprEquivFacts facts g (.bin .sub .w64 a1 y) &&
            condFromFactsEx facts .ult .w64 x l == some true &&
            condFromFactsEx facts .ult .w64 l (.imm (UInt64.ofNat (2 ^ 58))) == some true
        | _ => false) &&
      condFromFactsEx facts .ule .w64 (.imm (UInt64.ofNat w1.bytes)) (.bin .sub .w64 y a1) == some true

/-- Extended byte-disjointness check: `symAddrDisjoint`, ring-gap disjointness of different bases
(`ringGapDisjoint`), same-base scaled-index header-vs-element disjointness (`d1 + w1.bytes ≤ 24 ∧ 24 ≤ d2`,
`b2 = b1 + idx`), and different-base modular interval disjointness (`diffBaseDisjoint`). -/
def symAddrDisjointEx (facts : List PFact) (w1 : Width) (a1 : SymExpr) (w2 : Width) (a2 : SymExpr) : Bool :=
  if symAddrDisjoint facts w1 a1 w2 a2 then true
  else if ringGapDisjoint facts w1 a1 w2 a2 then true
  else
    let (b1, d1) := splitAddrOff a1
    let (b2, d2) := splitAddrOff a2
    if d1 + w1.bytes ≤ 24 && 24 ≤ d2 then
      let sameBaseScaled : Bool :=
        let idx? : Option SymExpr := match b2 with
          | .bin .add .w64 x y =>
              if x == b1 then some y else if y == b1 then some x else none
          | _ => none
        match idx? with
        | none => false
        | some idx =>
            let lim58 : SymExpr := .imm (UInt64.ofNat (2 ^ 58))
            let lim61 : SymExpr := .imm (UInt64.ofNat (2 ^ 61))
            (condFromFactsEx facts .ult .w64 idx lim61 == some true) ||
            match idx with
            | .bin .shl .w64 x (.imm s) =>
                (s &&& 63).toNat ≤ 3 && condFromFactsEx facts .ult .w64 x lim58 == some true
            | .bin .mul .w64 x (.imm s) =>
                s.toNat ≤ 8 && condFromFactsEx facts .ult .w64 x lim58 == some true
            | .bin .mul .w64 (.imm s) x =>
                s.toNat ≤ 8 && condFromFactsEx facts .ult .w64 x lim58 == some true
            | _ => false
      sameBaseScaled || diffBaseDisjoint facts w1 b1 d1 w2 b2 d2
    else false

/-- Whether a memory fact `(w, addr)` in `mem₀` survives every write in `sm`. -/
def memFactSurvivesEx (facts : List PFact) (sm : SymMem) (w : Width) (addr : SymExpr) : Bool :=
  sm.all fun wr => symAddrDisjointEx facts w addr wr.width wr.addr

/-- Whether a memory fact `(w, a, v)` is established by a write in `sm` (with no subsequent
may-aliasing store). Supports `.w8`/`.w16`/`.w32`/`.w64` constant-offset store-to-load forwarding
across blocks! -/
def memFactFromWrites (facts : List PFact) (w : Width) (a v : SymExpr) : List MemWrite → Bool
  | [] => false
  | wr :: rest =>
      if wr.width == w && exprEquivFacts facts wr.addr a then
        match forwardVal w .zero wr.val with
        | some fv => exprEquivFactsEx facts fv v
        | none => false
      else if symAddrDisjointEx facts w a wr.width wr.addr then
        memFactFromWrites facts w a v rest
      else false

/-- `e` with every register whose range under `facts` is a single value replaced by that value
(through `.bin` nodes). -/
def SymExpr.pinRegs (facts : List PFact) : SymExpr → SymExpr
  | .reg x =>
      let r := rangeOf facts (.reg x)
      if r.lo == r.hi then .imm (UInt64.ofNat r.lo) else .reg x
  | .bin o w a b => .bin o w (a.pinRegs facts) (b.pinRegs facts)
  | e => e

/-- `exprEquivFactsEx`, or equal once the registers `facts` pin to one value are replaced by it.
`normFacts` folds `x &&& m` to a constant when the facts pin `x`, but leaves a bare `x` alone, so
`((x &&& m) <<< 1) + 1` and `(x <<< 1) + 1` stay apart under facts that make them equal. -/
def exprEquivPinned (facts : List PFact) (e1 e2 : SymExpr) : Bool :=
  exprEquivFactsEx facts e1 e2 ||
    (!facts.isEmpty &&
      exprEquiv ((e1.pinRegs facts).normFacts facts) ((e2.pinRegs facts).normFacts facts))

/-- Final-memory equivalence of two normalized write logs under dominating `facts`: entry by entry,
the same width, fact-equivalent addresses (`exprEquivFacts`) and fact-equivalent stored values
(`exprEquivPinned`), or coalescing `w.bytes` consecutive LE byte stores in `ws1` against a single
wide store in `ws2` (`matchWideStoreBytes`). -/
def writesEquivFacts (facts : List PFact) : List MemWrite → List MemWrite → Bool
  | [], [] => true
  | w1 :: r1, w2 :: r2 =>
      if w1.width == w2.width &&
         exprEquivFacts facts w1.addr w2.addr &&
         exprEquivPinned facts w1.val w2.val then
        writesEquivFacts facts r1 r2
      else
        match matchWideStoreBytes w2.width w2.addr w2.val (w1 :: r1) with
        | some r1' => writesEquivFacts facts r1' r2
        | none => false
  | _, _ => false

/-- Fact plan of one block of a summarised function: the facts over the source registers at
block entry, and after each call of the block in order. -/
structure SumBlock where
  entry : BlockInv
  afterCalls : List BlockInv := []
  deriving DecidableEq, Repr, Inhabited

/-- Call summary of a function `f` of the source program: every activation of `f` whose
parameters at the indices `odd` hold odd words either does not return or returns only odd words.
`blocks[L]` is the fact plan of block `L` under which `checkSummary` validates the claim (`none`
for a block the summary's precondition does not reach). -/
structure CallSummary where
  odd : List Nat
  blocks : Array (Option SumBlock)
  deriving DecidableEq, Repr, Inhabited

/-- Verification plan for a whole program `p → q` (`none` means the function is identical).
`sums[g]` is a call summary of function `g` of `p`, validated by `checkSummary`. -/
structure ProgPlan where
  funcs : Array (Option FuncPlan)
  sums : Array (Option CallSummary) := #[]
  deriving DecidableEq, Repr, Inhabited

/-! ## Splitting a block body into call-free segments -/

/-- A `.call` statement paired with the non-call segment immediately following it. -/
structure CallSplit where
  rs : List VReg
  fn : FunId
  args : List Arg
  after : List Stmt
  deriving DecidableEq, Repr, Inhabited

def splitByCallsAux (acc : List Stmt) : List Stmt → List Stmt × List CallSplit
  | [] => (acc.reverse, [])
  | .call rs f as :: rest =>
      let (seg1, more) := splitByCallsAux [] rest
      (acc.reverse, { rs, fn := f, args := as, after := seg1 } :: more)
  | s :: rest => splitByCallsAux (s :: acc) rest

/-- Split a block body into `(firstSeg, callSplits)`. Every statement in `firstSeg`
and in each `c.after` is a non-call local statement. -/
def splitByCalls (stmts : List Stmt) : List Stmt × List CallSplit :=
  splitByCallsAux [] stmts

/-- Strict upper bound strictly greater than every virtual register defined anywhere in `F`
(always `≥ 1`), used as the base ID for segment-local hash-consed `SymExpr` atoms. -/
def maxRegList (acc : VReg) (xs : List VReg) : VReg :=
  xs.foldl (fun m x => max m (x + 1)) acc

def funcRegBound (F : Func) : VReg :=
  let m0 := maxRegList 1 F.params
  F.blocks.foldl (init := m0) fun acc blk =>
    let acc1 := maxRegList acc blk.params
    let acc2 := blk.body.foldl (init := acc1) fun a s => maxRegList a s.defs
    maxRegList acc2 blk.term.defs

/-- Maximum `SymExpr` AST nodes kept un-interned in `SegState.srcEnv`/`tgtEnv`. -/
def checkMaxSymSize : Nat := 96

/-! ## Segment symbolic state -/

/-- Symbolic state during verification of one straight-line segment. -/
structure SegState where
  /-- Source register expressions over segment-entry `ρ₁⁰` (missing key `x` means `.reg x`). -/
  srcEnv : Src.NatMap SymExpr := .leaf
  /-- Source registers known defined in current `ρ₁`. -/
  srcDef : Src.NatSet := .leaf
  /-- Target register expressions over segment-entry `ρ₁⁰`. -/
  tgtEnv : Src.NatMap SymExpr := .leaf
  /-- Dominating facts over segment-entry `ρ₁⁰` (all mem-free). -/
  facts : List PFact := []
  /-- Known memory-contents facts at segment entry `mem₀` over `ρ₁⁰` (all mem-free). -/
  memEq0 : List MemFact := []
  /-- Normalized write logs for source and target in this segment. -/
  smem1 : SymMem := []
  smem2 : SymMem := []
  /-- Shared append-only snapshot table for this segment. -/
  snaps : SnapTable := SnapTable.init
  /-- Memory accesses and partial ops proven safe by `F`'s execution of `seg₁`. -/
  safeReads : List (Width × SymExpr) := []
  safeWrites : List (Width × SymExpr) := []
  safeDivs : List (Width × SymExpr) := []
  safeBsrs : List SymExpr := []
  safeDivWides : List (SymExpr × SymExpr) := []
  /-- Base fresh VReg strictly above all registers defined in `F` (`0` disables interning). -/
  valOff : VReg := 0
  /-- Append-only hash-consing table for oversized `SymExpr`s (`!e.fitsSize checkMaxSymSize`),
  preventing exponential $2^N$ DAG-to-tree blowup on chained `.select`/ALU blocks. -/
  vals : Array SymExpr := #[]

/-- Intern an oversized `SymExpr` into `st.vals` as atomic `.reg (st.valOff + idx)`. -/
def SegState.internExpr (st : SegState) (e : SymExpr) : SymExpr × SegState :=
  if e.fitsSize checkMaxSymSize || st.valOff == 0 then (e, st)
  else
    match st.vals.findIdx? (· == e) with
    | some idx => (.reg (st.valOff + idx), st)
    | none =>
        let idx := st.vals.size
        (.reg (st.valOff + idx), { st with vals := st.vals.push e })

/-- Intern `e` (if oversized) and bind target register `y` to the resulting compact expression. -/
def SegState.bindTgt (st : SegState) (y : VReg) (e : SymExpr) : SegState :=
  let (e', st') := st.internExpr e
  { st' with tgtEnv := st'.tgtEnv.insert y e' }

/-- Look up a source register in `m`, defaulting to `.reg x`. -/
def srcLookup (m : Src.NatMap SymExpr) (x : VReg) : SymExpr :=
  m.getD x (.reg x)

/-- Look up a target register in `m` (returns `none` if not guaranteed defined). -/
def tgtLookup (m : Src.NatMap SymExpr) (y : VReg) : Option SymExpr :=
  m.get? y

/-- Check if `inv` has only memory-free expressions and facts. -/
def BlockInv.isMemFree (inv : BlockInv) : Bool :=
  inv.tgtOf.all (fun (_, e) => e.isMemFree) &&
  inv.srcEq.all (fun (_, e) => e.isMemFree) &&
  inv.facts.all PFact.isMemFree &&
  inv.memEq.all MemFact.isMemFree

/-- Initialize segment symbolic state from a block-entry `BlockInv`.
Target register expressions, path facts, and memory facts are substituted through `srcEnv`
(derived from `inv.srcEq`) so source and target symbolic expressions share canonical names
(essential for loop-invariant block parameters and constant/copy-propagated entries). -/
def SegState.ofInv (inv : BlockInv) : SegState :=
  let srcEnv := Src.NatMap.ofList (inv.srcEq.map fun (x, e) => (x, e.norm))
  let sub := srcLookup srcEnv
  { srcEnv
    srcDef := Src.NatSet.ofList inv.srcDef
    tgtEnv := Src.NatMap.ofList (inv.tgtOf.map fun (y, e) => (y, (e.subst sub).norm))
    facts := inv.facts.map fun f =>
      { f with lhs := f.lhs.subst sub, rhs := f.rhs.subst sub }
    memEq0 := inv.memEq.map fun mf =>
      { mf with addr := (mf.addr.subst sub).norm, val := (mf.val.subst sub).norm } }

/-! ## Stepping source statements -/

def stepSrcRhs (st : SegState) : Rhs → SymExpr × SegState
  | .arg a => ((argToSym (srcLookup st.srcEnv) a).norm, st)
  | .bin o w a b =>
      let ea := (argToSym (srcLookup st.srcEnv) a).norm
      let eb := (argToSym (srcLookup st.srcEnv) b).norm
      let e := mkBin o w ea eb
      let safeDivs := if o == .udiv || o == .urem then (w, eb) :: st.safeDivs else st.safeDivs
      (e, { st with safeDivs })
  | .load w ext m =>
      let addr := ((addrToSym (srcLookup st.srcEnv) m).norm).normFacts st.facts
      let ca := toConstAddr (srcLookup st.srcEnv) m
      let memHit? : Option SymExpr :=
        if ext == .zero && memFactSurvivesEx st.facts st.smem1 w addr then
          (st.memEq0.find? fun mf => mf.width == w && exprEquivFacts st.facts mf.addr addr).map
            fun mf => mf.val.norm
        else none
      match memHit? with
      | some vExpr =>
          (vExpr, { st with safeReads := (w, addr) :: st.safeReads })
      | none =>
          let (e, snaps') := SymMem.read st.smem1 st.snaps w ext addr ca
          (e.norm, { st with snaps := snaps', safeReads := (w, addr) :: st.safeReads })
  | .addr m => ((addrToSym (srcLookup st.srcEnv) m).norm, st)
  | .select c w a b t f =>
      let e := SymExpr.norm (.select c w
        (argToSym (srcLookup st.srcEnv) a) (argToSym (srcLookup st.srcEnv) b)
        (argToSym (srcLookup st.srcEnv) t) (argToSym (srcLookup st.srcEnv) f))
      (e, st)
  | .test c w a b =>
      let e := SymExpr.norm (.test c w
        (argToSym (srcLookup st.srcEnv) a) (argToSym (srcLookup st.srcEnv) b))
      (e, st)
  | .bsr64 a =>
      let ea := (argToSym (srcLookup st.srcEnv) a).norm
      ((SymExpr.bsr64 ea).norm, { st with safeBsrs := ea :: st.safeBsrs })

/-- Canonical symbolic `(lo, hi)` of `mulAddCarry64 a b acc carry`, matching both the 3-stmt
`mulWide64 + addCarry64(_, _, 0) + add` idiom (when `ecarry == .imm 0`) and the 5-stmt
`mulWide64 + 2×addCarry64(_, _, 0) + 2×add` idiom (`Nat.LimbOps.mulAddCarry64`). -/
def mulAddCarrySym (ea eb eacc ecarry : SymExpr) : SymExpr × SymExpr :=
  let pLo := mkBin .mul .w64 ea eb
  let pHi := (SymExpr.mulHi ea eb).norm
  let s1 := (SymExpr.addCLo pLo eacc (.imm 0)).norm
  let c1 := (SymExpr.addCHi pLo eacc (.imm 0)).norm
  if ecarry == .imm 0 then
    (s1, mkBin .add .w64 pHi c1)
  else
    let lo := (SymExpr.addCLo s1 ecarry (.imm 0)).norm
    let c2 := (SymExpr.addCHi s1 ecarry (.imm 0)).norm
    (lo, mkBin .add .w64 (mkBin .add .w64 pHi c1) c2)

def stepSrcLimb (st : SegState) : LimbOp → SymExpr × SymExpr × SegState
  | .mulWide64 a b =>
      let ea := (argToSym (srcLookup st.srcEnv) a).norm
      let eb := (argToSym (srcLookup st.srcEnv) b).norm
      (mkBin .mul .w64 ea eb, (SymExpr.mulHi ea eb).norm, st)
  | .divWide64 hi lo d =>
      let ehi := (argToSym (srcLookup st.srcEnv) hi).norm
      let elo := (argToSym (srcLookup st.srcEnv) lo).norm
      let ed := (argToSym (srcLookup st.srcEnv) d).norm
      ((SymExpr.divQ ehi elo ed).norm, (SymExpr.divR ehi elo ed).norm,
       { st with safeDivWides := (ehi, ed) :: st.safeDivWides })
  | .addCarry64 a b c =>
      let ea := (argToSym (srcLookup st.srcEnv) a).norm
      let eb := (argToSym (srcLookup st.srcEnv) b).norm
      let ec := (argToSym (srcLookup st.srcEnv) c).norm
      ((SymExpr.addCLo ea eb ec).norm, (SymExpr.addCHi ea eb ec).norm, st)
  | .subBorrow64 a b c =>
      let ea := (argToSym (srcLookup st.srcEnv) a).norm
      let eb := (argToSym (srcLookup st.srcEnv) b).norm
      let ec := (argToSym (srcLookup st.srcEnv) c).norm
      ((SymExpr.subBLo ea eb ec).norm, (SymExpr.subBHi ea eb ec).norm, st)
  | .mulAddCarry64 a b acc carry =>
      let ea := (argToSym (srcLookup st.srcEnv) a).norm
      let eb := (argToSym (srcLookup st.srcEnv) b).norm
      let eacc := (argToSym (srcLookup st.srcEnv) acc).norm
      let ecarry := (argToSym (srcLookup st.srcEnv) carry).norm
      let (lo, hi) := mulAddCarrySym ea eb eacc ecarry
      (lo, hi, st)

/-- Symbolically step one non-call source statement. -/
def stepSrcStmt (st : SegState) : Stmt → SegState
  | .assign x r =>
      let (e, st1) := stepSrcRhs st r
      let (e', st2) := st1.internExpr e
      { st2 with srcEnv := st2.srcEnv.insert x e', srcDef := st2.srcDef.insert x }
  | .limb r1 r2 op =>
      let (e1, e2, st1) := stepSrcLimb st op
      let (e1', st2) := st1.internExpr e1
      let (e2', st3) := st2.internExpr e2
      { st3 with
        srcEnv := (st3.srcEnv.insert r1 e1').insert r2 e2'
        srcDef := (st3.srcDef.insert r1).insert r2 }
  | .store w m a =>
      let addr := (addrToSym (srcLookup st.srcEnv) m).norm
      let ca := toConstAddr (srcLookup st.srcEnv) m
      let val := ((argToSym (srcLookup st.srcEnv) a).norm).normFacts st.facts
      let smem1' :=
        if isSelfStore st.facts st.memEq0 st.smem1 w addr ca val then st.smem1
        else SymMem.write st.smem1 w addr ca val
      { st with
        smem1 := smem1'
        safeWrites := (w, addr) :: st.safeWrites }
  | .call .. => st

def stepSrcList (st : SegState) : List Stmt → SegState
  | [] => st
  | s :: rest => stepSrcList (stepSrcStmt st s) rest

/-! ## Stepping target statements (with full safety checks) -/

def evalTgtArg (tgtEnv : Src.NatMap SymExpr) : Arg → Option SymExpr
  | .v y => tgtEnv.get? y
  | .imm w => some (.imm w)

def evalTgtArgs (tgtEnv : Src.NatMap SymExpr) : List Arg → Option (List SymExpr)
  | [] => some []
  | a :: rest => do
      let e ← evalTgtArg tgtEnv a
      let es ← evalTgtArgs tgtEnv rest
      some (e :: es)

def evalTgtAddr (tgtEnv : Src.NatMap SymExpr) (m : Addr) : Option (SymExpr × Option ConstAddr) := do
  let baseExpr ← match m.base with
    | none => some (.imm 0)
    | some .ctx => some .ctx
    | some (.v y) => tgtEnv.get? y
  let idxExpr ← match m.index with
    | none => some (.imm 0)
    | some (y, s) => do
        let ey ← tgtEnv.get? y
        some (mkBin .mul .w64 ey (.imm s.word))
  let sum1 := mkBin .add .w64 baseExpr idxExpr
  let addr := (mkBin .add .w64 sum1 (.imm (dispWord m.disp))).norm
  let ca : Option ConstAddr :=
    if m.index.isSome || !decide (-2147483648 ≤ m.disp ∧ m.disp < 2147483648) then none
    else
      let mb := match m.base with
        | none => MemBase.zero
        | some .ctx => MemBase.ctx
        | some (.v _) => MemBase.expr baseExpr.norm
      some ⟨mb, m.disp⟩
  some (addr, ca)

/-- Whether divisor `eb` at width `w` is guaranteed nonzero. -/
def isSafeDiv (st : SegState) (w : Width) (eb : SymExpr) : Bool :=
  (match eb with | .imm k => w.truncate k != 0 | _ => false) ||
  st.safeDivs.any (fun (w', d') => w' == w && exprEquiv d' eb) ||
  (w == .w64 && decide (0 < (rangeOf st.facts eb).lo))

/-- Whether `bsr64` operand `ea` is guaranteed nonzero. -/
def isSafeBsr (st : SegState) (ea : SymExpr) : Bool :=
  (match ea with | .imm k => k != 0 | _ => false) ||
  st.safeBsrs.any (fun a' => exprEquiv a' ea) ||
  decide (0 < (rangeOf st.facts ea).lo)

/-- Whether `divWide64 hi lo d` is guaranteed safe (`d ≠ 0 ∧ hi < d`). -/
def isSafeDivWide (st : SegState) (ehi ed : SymExpr) : Bool :=
  (match ehi, ed with
   | .imm hi, .imm d => d.toNat != 0 && decide (hi.toNat < d.toNat)
   | _, _ => false) ||
  st.safeDivWides.any (fun (hi', d') => exprEquiv hi' ehi && exprEquiv d' ed)

/-- Whether all `w.bytes` byte offsets `addr + 0, ..., addr + (w.bytes - 1)` are present as `.w8`
entries in `safeList` (allowing widened loads/stores to inherit safety from constituent byte ops). -/
def allByteOffsetsSafe (safeList : List (Width × SymExpr)) (facts : List PFact)
    (w : Width) (addr : SymExpr) : Bool :=
  w != .w8 &&
  (List.range w.bytes).all fun k =>
    let ak := mkAdd64 addr (.imm (UInt64.ofNat k))
    safeList.any (fun (w', a') => w' == .w8 && exprEquiv a' ak) ||
    (!facts.isEmpty &&
      let akF := ak.normFacts facts
      safeList.any (fun (w', a') => w' == .w8 && exprEquiv (a'.normFacts facts) akF))

/-- Whether a target load at `(w, addr)` is guaranteed readable (executed by `F` in this segment,
or all `w.bytes` constituent byte loads were executed by `F`). -/
def isSafeLoad (st : SegState) (w : Width) (addr : SymExpr) : Bool :=
  st.safeReads.any (fun (w', a') => w' == w && exprEquiv a' addr) ||
  (!st.facts.isEmpty &&
    let addrF := addr.normFacts st.facts
    st.safeReads.any (fun (w', a') => w' == w && exprEquiv (a'.normFacts st.facts) addrF)) ||
  allByteOffsetsSafe st.safeReads st.facts w addr ||
  (st.facts.any PFact.isDef &&
    st.safeReads.any (fun (w', a') => w' == w && exprEquivFacts st.facts a' addr))

/-- Whether a target store at `(w, addr)` is guaranteed writable (executed by `F` in this segment,
or all `w.bytes` constituent byte stores were executed by `F`). -/
def isSafeStore (st : SegState) (w : Width) (addr : SymExpr) : Bool :=
  st.safeWrites.any (fun (w', a') => w' == w && exprEquiv a' addr) ||
  (!st.facts.isEmpty &&
    let addrF := addr.normFacts st.facts
    st.safeWrites.any (fun (w', a') => w' == w && exprEquiv (a'.normFacts st.facts) addrF)) ||
  allByteOffsetsSafe st.safeWrites st.facts w addr ||
  (st.facts.any PFact.isDef &&
    st.safeWrites.any (fun (w', a') => w' == w && exprEquivFacts st.facts a' addr))

/-- Symbolically step one non-call target statement, checking full safety.
Returns `none` if any safety check fails. -/
def stepTgtStmt (st : SegState) : Stmt → Option SegState
  | .assign y r =>
      match r with
      | .arg a => do
          let ea ← evalTgtArg st.tgtEnv a
          some (st.bindTgt y ea.norm)
      | .bin o w a b => do
          let ea ← evalTgtArg st.tgtEnv a
          let eb ← evalTgtArg st.tgtEnv b
          let ea' := ea.norm; let eb' := eb.norm
          if (o == .udiv || o == .urem) && !isSafeDiv st w eb' then none
          else some (st.bindTgt y (mkBin o w ea' eb'))
      | .load w ext m => do
          let (addr0, ca) ← evalTgtAddr st.tgtEnv m
          let addr := addr0.normFacts st.facts
          if !isSafeLoad st w addr then none
          else
            let memHit? : Option SymExpr :=
              if ext == .zero && memFactSurvivesEx st.facts st.smem2 w addr then
                (st.memEq0.find? fun mf => mf.width == w && exprEquivFacts st.facts mf.addr addr).map
                  fun mf => mf.val.norm
              else none
            match memHit? with
            | some vExpr => some (st.bindTgt y vExpr)
            | none =>
                let (e, snaps') := SymMem.read st.smem2 st.snaps w ext addr ca
                some ({ st with snaps := snaps' }.bindTgt y e.norm)
      | .addr m => do
          let (addr, _) ← evalTgtAddr st.tgtEnv m
          some (st.bindTgt y addr)
      | .select c w a b t f => do
          let ea ← evalTgtArg st.tgtEnv a
          let eb ← evalTgtArg st.tgtEnv b
          let et ← evalTgtArg st.tgtEnv t
          let ef ← evalTgtArg st.tgtEnv f
          some (st.bindTgt y (SymExpr.norm (.select c w ea eb et ef)))
      | .test c w a b => do
          let ea ← evalTgtArg st.tgtEnv a
          let eb ← evalTgtArg st.tgtEnv b
          some (st.bindTgt y (SymExpr.norm (.test c w ea eb)))
      | .bsr64 a => do
          let ea ← evalTgtArg st.tgtEnv a
          let ea' := ea.norm
          if !isSafeBsr st ea' then none
          else some (st.bindTgt y (SymExpr.bsr64 ea').norm)
  | .limb r1 r2 op =>
      match op with
      | .mulWide64 a b => do
          let ea ← evalTgtArg st.tgtEnv a
          let eb ← evalTgtArg st.tgtEnv b
          let ea' := ea.norm; let eb' := eb.norm
          some ((st.bindTgt r1 (mkBin .mul .w64 ea' eb')).bindTgt r2 (SymExpr.mulHi ea' eb').norm)
      | .divWide64 hi lo d => do
          let ehi ← evalTgtArg st.tgtEnv hi
          let elo ← evalTgtArg st.tgtEnv lo
          let ed ← evalTgtArg st.tgtEnv d
          let ehi' := ehi.norm; let elo' := elo.norm; let ed' := ed.norm
          if !isSafeDivWide st ehi' ed' then none
          else some ((st.bindTgt r1 (SymExpr.divQ ehi' elo' ed').norm).bindTgt r2 (SymExpr.divR ehi' elo' ed').norm)
      | .addCarry64 a b c => do
          let ea ← evalTgtArg st.tgtEnv a
          let eb ← evalTgtArg st.tgtEnv b
          let ec ← evalTgtArg st.tgtEnv c
          let ea' := ea.norm; let eb' := eb.norm; let ec' := ec.norm
          some ((st.bindTgt r1 (SymExpr.addCLo ea' eb' ec').norm).bindTgt r2 (SymExpr.addCHi ea' eb' ec').norm)
      | .subBorrow64 a b c => do
          let ea ← evalTgtArg st.tgtEnv a
          let eb ← evalTgtArg st.tgtEnv b
          let ec ← evalTgtArg st.tgtEnv c
          let ea' := ea.norm; let eb' := eb.norm; let ec' := ec.norm
          some ((st.bindTgt r1 (SymExpr.subBLo ea' eb' ec').norm).bindTgt r2 (SymExpr.subBHi ea' eb' ec').norm)
      | .mulAddCarry64 a b acc carry => do
          let ea ← evalTgtArg st.tgtEnv a
          let eb ← evalTgtArg st.tgtEnv b
          let eacc ← evalTgtArg st.tgtEnv acc
          let ecarry ← evalTgtArg st.tgtEnv carry
          let (lo, hi) := mulAddCarrySym ea.norm eb.norm eacc.norm ecarry.norm
          some ((st.bindTgt r1 lo).bindTgt r2 hi)
  | .store w m a => do
      let (addr, ca) ← evalTgtAddr st.tgtEnv m
      let val ← evalTgtArg st.tgtEnv a
      let valN := val.norm.normFacts st.facts
      if !isSafeStore st w addr then none
      else
        let smem2' :=
          if isSelfStore st.facts st.memEq0 st.smem2 w addr ca valN then st.smem2
          else SymMem.write st.smem2 w addr ca valN
        some { st with smem2 := smem2' }
  | .call .. => none

def stepTgtList (st : SegState) : List Stmt → Option SegState
  | [] => some st
  | s :: rest => do
      let st' ← stepTgtStmt st s
      stepTgtList st' rest

/-- Symbolically step one pure total statement in a target preheader block (no calls,
no stores, no loads, no partial divisions/bsr). -/
def stepTotalTgtStmt (tgtEnv : Src.NatMap SymExpr) : Stmt → Option (Src.NatMap SymExpr)
  | .assign y r =>
      match r with
      | .arg a => do
          let ea ← evalTgtArg tgtEnv a
          some (tgtEnv.insert y ea.norm)
      | .bin o w a b => do
          let ea ← evalTgtArg tgtEnv a
          let eb ← evalTgtArg tgtEnv b
          let ea' := ea.norm; let eb' := eb.norm
          let ok := binOpIsTotal o || match eb' with | .imm k => w.truncate k != 0 | _ => false
          if !ok then none
          else some (tgtEnv.insert y (mkBin o w ea' eb'))
      | .addr m => do
          let (addr, _) ← evalTgtAddr tgtEnv m
          some (tgtEnv.insert y addr)
      | .select c w a b t f => do
          let ea ← evalTgtArg tgtEnv a
          let eb ← evalTgtArg tgtEnv b
          let et ← evalTgtArg tgtEnv t
          let ef ← evalTgtArg tgtEnv f
          some (tgtEnv.insert y (SymExpr.norm (.select c w ea eb et ef)))
      | .test c w a b => do
          let ea ← evalTgtArg tgtEnv a
          let eb ← evalTgtArg tgtEnv b
          some (tgtEnv.insert y (SymExpr.norm (.test c w ea eb)))
      | .bsr64 a => do
          let ea ← evalTgtArg tgtEnv a
          match ea.norm with
          | .imm k => if k != 0 then some (tgtEnv.insert y (.imm (UInt64.ofNat k.toNat.log2))) else none
          | _ => none
      | .load .. => none
  | .limb r1 r2 op =>
      match op with
      | .mulWide64 a b => do
          let ea ← evalTgtArg tgtEnv a
          let eb ← evalTgtArg tgtEnv b
          let ea' := ea.norm; let eb' := eb.norm
          some ((tgtEnv.insert r1 (mkBin .mul .w64 ea' eb')).insert r2 (SymExpr.mulHi ea' eb').norm)
      | .addCarry64 a b c => do
          let ea ← evalTgtArg tgtEnv a
          let eb ← evalTgtArg tgtEnv b
          let ec ← evalTgtArg tgtEnv c
          let ea' := ea.norm; let eb' := eb.norm; let ec' := ec.norm
          some ((tgtEnv.insert r1 (SymExpr.addCLo ea' eb' ec').norm).insert r2 (SymExpr.addCHi ea' eb' ec').norm)
      | .subBorrow64 a b c => do
          let ea ← evalTgtArg tgtEnv a
          let eb ← evalTgtArg tgtEnv b
          let ec ← evalTgtArg tgtEnv c
          let ea' := ea.norm; let eb' := eb.norm; let ec' := ec.norm
          some ((tgtEnv.insert r1 (SymExpr.subBLo ea' eb' ec').norm).insert r2 (SymExpr.subBHi ea' eb' ec').norm)
      | .mulAddCarry64 a b acc carry => do
          let ea ← evalTgtArg tgtEnv a
          let eb ← evalTgtArg tgtEnv b
          let eacc ← evalTgtArg tgtEnv acc
          let ecarry ← evalTgtArg tgtEnv carry
          let (lo, hi) := mulAddCarrySym ea.norm eb.norm eacc.norm ecarry.norm
          some ((tgtEnv.insert r1 lo).insert r2 hi)
      | .divWide64 .. => none
  | .store .. | .call .. => none

def stepTotalTgtList (tgtEnv : Src.NatMap SymExpr) : List Stmt → Option (Src.NatMap SymExpr)
  | [] => some tgtEnv
  | s :: rest => do
      let tgtEnv' ← stepTotalTgtStmt tgtEnv s
      stepTotalTgtList tgtEnv' rest

/-- Equation facts `.reg (off + i) = e` for the memory-free hash-consed values `es`, the first
numbered `i`. -/
def valFactsAux (off : VReg) : Nat → List SymExpr → List PFact
  | _, [] => []
  | i, e :: es =>
      if e.isMemFree then
        { cond := .eq, width := .w64, lhs := .reg (off + i), rhs := e, result := true } ::
          valFactsAux off (i + 1) es
      else valFactsAux off (i + 1) es

/-- `st` with the definitions of its memory-free hash-consed values (`SegState.internExpr`) added
to its facts: register-definition facts (`PFact.defOf?`) through which the memory, terminator and
edge checks can see an oversized value that the symbolic state names by a fresh register. -/
def SegState.withValFacts (st : SegState) : SegState :=
  if st.vals.isEmpty then st
  else { st with facts := st.facts ++ valFactsAux st.valOff 0 st.vals.toList }

/-- Verify one straight-line segment `(seg1, seg2)` starting from `inv`, checking safety
and exact final memory equivalence. `valOff` is a strict upper bound on registers defined in `F`
for segment-local hash-consing of oversized `SymExpr`s. Returns the post-segment `SegState` on success. -/
def checkSeg (valOff : VReg) (inv : BlockInv) (seg1 seg2 : List Stmt) : Option SegState := do
  let st0 := { SegState.ofInv inv with valOff }
  let st1 := stepSrcList st0 seg1
  let st2 ← stepTgtList st1 seg2
  let st3 := st2.withValFacts
  if symMemEquiv st3.smem1 st3.smem2 || writesEquivFacts st3.facts st3.smem1 st3.smem2 then some st3
  else none

/-! ## Checking arguments, calls, entailment, edges, and terminators -/

/-- Check that source argument `a1` and target argument `a2` evaluate to the same word. -/
def checkArgEquiv (st : SegState) (a1 a2 : Arg) : Bool :=
  match evalTgtArg st.tgtEnv a2 with
  | none => false
  | some e2 => exprEquivFactsEx st.facts (argToSym (srcLookup st.srcEnv) a1) e2

/-- Check pairwise equivalence of argument lists. -/
def checkArgsEquiv (st : SegState) : List Arg → List Arg → Bool
  | [], [] => true
  | a1 :: r1, a2 :: r2 => checkArgEquiv st a1 a2 && checkArgsEquiv st r1 r2
  | _, _ => false

/-- Parallel binding of `params` to `vals` into a `NatMap`. -/
def bindNatMap (m : Src.NatMap SymExpr) : List VReg → List SymExpr → Src.NatMap SymExpr
  | [], _ => m
  | _, [] => m
  | x :: xs, e :: es => bindNatMap (m.insert x e) xs es

/-- Insert a list of registers into a `NatSet`. -/
def insertDefs (s : Src.NatSet) : List VReg → Src.NatSet
  | [] => s
  | x :: xs => insertDefs (s.insert x) xs

/-- Check that a post-edge state `(srcEnv1, srcDef1, tgtEnv1, allFacts, smem, memEq0)` entails `tgtInv`. -/
def checkEntails (srcEnv1 : Src.NatMap SymExpr) (srcDef1 : Src.NatSet)
    (tgtEnv1 : Src.NatMap SymExpr) (allFacts : List PFact)
    (smem : SymMem) (memEq0 : List MemFact) (tgtInv : BlockInv) : Bool :=
  tgtInv.isMemFree &&
  tgtInv.srcDef.all srcDef1.contains &&
  tgtInv.tgtOf.all (fun (y, expr) =>
    expr.isTotal &&
    expr.vars.all srcDef1.contains &&
    match tgtEnv1.get? y with
    | none => false
    | some ty => exprEquivFactsEx allFacts (expr.subst (srcLookup srcEnv1)) ty) &&
  tgtInv.srcEq.all (fun (x, expr) =>
    expr.isTotal &&
    srcDef1.contains x &&
    expr.vars.all srcDef1.contains &&
    exprEquivFactsEx allFacts (srcLookup srcEnv1 x) (expr.subst (srcLookup srcEnv1))) &&
  tgtInv.facts.all (fun f =>
    f.lhs.isTotal && f.rhs.isTotal &&
    f.lhs.vars.all srcDef1.contains && f.rhs.vars.all srcDef1.contains &&
    let lhs' := f.lhs.subst (srcLookup srcEnv1)
    let rhs' := f.rhs.subst (srcLookup srcEnv1)
    (condFromFactsEx allFacts f.cond f.width lhs' rhs' == some f.result ||
      (f.cond == .eq && f.width == .w64 && f.result && exprEquivFactsEx allFacts lhs' rhs'))) &&
  tgtInv.memEq.all (fun mf =>
    mf.addr.isTotal && mf.val.isTotal &&
    mf.addr.vars.all srcDef1.contains && mf.val.vars.all srcDef1.contains &&
    let a1 := (mf.addr.subst (srcLookup srcEnv1)).norm
    let v1 := (mf.val.subst (srcLookup srcEnv1)).norm
    (memFactSurvivesEx allFacts smem mf.width a1 &&
      ((memEq0.any fun m0 =>
        m0.width == mf.width && exprEquivFacts allFacts m0.addr a1 && exprEquivFactsEx allFacts m0.val v1) ||
       (v1 == .load 0 mf.width .zero a1))) ||
    memFactFromWrites allFacts mf.width a1 v1 smem)

/-- Whether a list of virtual registers contains no duplicates. -/
def noDupVRegs : List VReg → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDupVRegs xs

/-- The fact "`e` is odd": `tnz e 1`. -/
def oddFact (e : SymExpr) : PFact :=
  { cond := .tnz, width := .w64, lhs := e, rhs := .imm 1, result := true }

/-- Whether the source argument `a` is odd under the facts of `st`. -/
def argOddIn (st : SegState) (a : Arg) : Bool :=
  condFromFactsEx st.facts .tnz .w64 (argToSym (srcLookup st.srcEnv) a).norm (.imm 1) == some true

/-- Whether `sums` summarises `g` and every source argument of `as` at an index of the summary is
odd under the facts of `st`. -/
def summaryArgsOdd (sums : Array (Option CallSummary)) (st : SegState) (g : FunId)
    (as : List Arg) : Bool :=
  match sums[g]? with
  | some (some s) =>
      s.odd.all fun i =>
        match as[i]? with
        | some a => argOddIn st a
        | none => false
  | _ => false

/-- Whether `f` is the fact "result register `x` is odd" for some `x ∈ rs`. -/
def isOddResultFact (rs : List VReg) (f : PFact) : Bool :=
  match f.lhs with
  | .reg x => rs.contains x && f == oddFact (.reg x)
  | _ => false

/-- Check that `postInv` is a sound invariant immediately after `.call rs1 g args1` / `.call rs2 g args2`
(where `g` returns `vals` and may clobber all memory, and `rs1`/`rs2` may be renamed copies of the
same return values). Every entry of `postInv` must be memory-free, `postInv.memEq` must be empty,
every non-return register/fact must be total and provable from pre-call `st`, and every `(y, .reg x)`
paired in `rs1.zip rs2` holds equal call results. A fact "result `x ∈ rs1` is odd" is also accepted
when `sums` summarises `g` and the summary's arguments of `args1` are odd under `st`. -/
def checkAfterCall (sums : Array (Option CallSummary)) (st : SegState) (g : FunId)
    (args1 : List Arg) (rs1 rs2 : List VReg) (postInv : BlockInv) : Bool :=
  rs1.length == rs2.length &&
  noDupVRegs rs1 &&
  noDupVRegs rs2 &&
  postInv.isMemFree &&
  postInv.memEq.isEmpty &&
  postInv.srcDef.all (fun x => rs1.contains x || st.srcDef.contains x) &&
  postInv.tgtOf.all (fun (y, expr) =>
    let isRetPair := match expr with | .reg x => (rs1.zip rs2).contains (x, y) | _ => false
    if isRetPair then true
    else
      !rs2.contains y &&
      expr.isTotal &&
      expr.vars.all (fun v => !rs1.contains v && st.srcDef.contains v) &&
      match st.tgtEnv.get? y with
      | none => false
      | some ty => exprEquivFactsEx st.facts (expr.subst (srcLookup st.srcEnv)) ty) &&
  postInv.srcEq.all (fun (x, expr) =>
    !rs1.contains x &&
    expr.isTotal &&
    st.srcDef.contains x &&
    expr.vars.all (fun v => !rs1.contains v && st.srcDef.contains v) &&
    exprEquivFactsEx st.facts (srcLookup st.srcEnv x) (expr.subst (srcLookup st.srcEnv))) &&
  postInv.facts.all (fun f =>
    (f.lhs.isTotal && f.rhs.isTotal &&
      f.vars.all (fun v => !rs1.contains v && st.srcDef.contains v) &&
      let lhs' := f.lhs.subst (srcLookup st.srcEnv)
      let rhs' := f.rhs.subst (srcLookup st.srcEnv)
      condFromFactsEx st.facts f.cond f.width lhs' rhs' == some f.result) ||
    (isOddResultFact rs1 f && summaryArgsOdd sums st g args1))

/-- Whether edge `e` jumps with no args to an immediate `.fail r` block (no params, empty body). -/
def isFailEdge (G : Func) (e : Edge) : Bool :=
  e.args.isEmpty &&
  match G.blocks[e.target]? with
  | some b =>
      b.params.isEmpty && b.body.isEmpty &&
      match b.term with | .fail _ => true | _ => false
  | none => false

/-- Check that source edge `e` (from `L`) is matched by target edge `e'` (from `curL'`),
possibly traversing pure total preheader blocks, hoisted `.fail` guards, and 2-way versioning
guards (up to `fuel` hops). `needCharge` tracks whether a back-edge charge is still required. -/
def checkEdge (F G : Func) (plan : FuncPlan) (srcEnv : Src.NatMap SymExpr) (srcDef : Src.NatSet)
    (tgtEnv : Src.NatMap SymExpr) (allFacts : List PFact)
    (smem : SymMem) (memEq0 : List MemFact)
    (curL' : Label) (needCharge : Bool) (e e' : Edge) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    match F.blocks[e.target]? with
    | none => false
    | some fTgt =>
        let edgeCharged := decide (e'.target ≤ curL')
        match plan.findPlan e.target e'.target with
        | some bp =>
            match G.blocks[bp.target]?, evalTgtArgs tgtEnv e'.args with
            | some gTgt, some tArgs =>
                (!needCharge || edgeCharged) &&
                e.args.length == fTgt.params.length &&
                e'.args.length == gTgt.params.length &&
                let sArgs := e.args.map (fun a => (argToSym (srcLookup srcEnv) a).norm)
                let srcEnv1 := bindNatMap srcEnv fTgt.params sArgs
                let srcDef1 := insertDefs srcDef fTgt.params
                let tgtEnv1 := bindNatMap tgtEnv gTgt.params tArgs
                checkEntails srcEnv1 srcDef1 tgtEnv1 allFacts smem memEq0 bp.entryInv
            | _, _ => false
        | none =>
            -- Hop through a pure total preheader / hoisted-guard / 2-way versioning block `ph = e'.target`
            match G.blocks[e'.target]?, evalTgtArgs tgtEnv e'.args with
            | some phBlk, some tArgs =>
                if e'.args.length != phBlk.params.length then false
                else
                  let tgtEnvPh0 := bindNatMap tgtEnv phBlk.params tArgs
                  match stepTotalTgtList tgtEnvPh0 phBlk.body.toList with
                  | none => false
                  | some tgtEnvPh =>
                      let need' := needCharge && !edgeCharged
                      match phBlk.term with
                      | .jump e'' =>
                          checkEdge F G plan srcEnv srcDef tgtEnvPh allFacts smem memEq0 e'.target need' e e'' fuel
                      | .br gc gw ga gb gt gf =>
                          match evalTgtArg tgtEnvPh ga, evalTgtArg tgtEnvPh gb with
                          | some ea, some eb =>
                              let ea' := ea.norm; let eb' := eb.norm
                              if isFailEdge G gf then
                                let extra := if ea'.isMemFree && eb'.isMemFree
                                  then ({ cond := gc, width := gw, lhs := ea', rhs := eb', result := true } : PFact) :: allFacts
                                  else allFacts
                                checkEdge F G plan srcEnv srcDef tgtEnvPh extra smem memEq0 e'.target need' e gt fuel
                              else if isFailEdge G gt then
                                let extra := if ea'.isMemFree && eb'.isMemFree
                                  then ({ cond := gc, width := gw, lhs := ea', rhs := eb', result := false } : PFact) :: allFacts
                                  else allFacts
                                checkEdge F G plan srcEnv srcDef tgtEnvPh extra smem memEq0 e'.target need' e gf fuel
                              else
                                -- 2-way preheader versioning guard: both arms must validly reach `e.target`!
                                let fsT := ({ cond := gc, width := gw, lhs := ea', rhs := eb', result := true } : PFact) :: allFacts
                                let fsF := ({ cond := gc, width := gw, lhs := ea', rhs := eb', result := false } : PFact) :: allFacts
                                checkEdge F G plan srcEnv srcDef tgtEnvPh fsT smem memEq0 e'.target need' e gt fuel &&
                                checkEdge F G plan srcEnv srcDef tgtEnvPh fsF smem memEq0 e'.target need' e gf fuel
                          | _, _ => false
                      | _ => false
            | _, _ => false

/-- Maximum preheader/guard hop depth allowed on an edge. -/
def maxEdgeHops : Nat := 16

/-- Direct equivalence check between two branch conditions modulo `facts` (same, negated, or swapped). -/
def checkCondRelationDirect (facts : List PFact) (c1 : Cond) (w1 : Width) (a1 b1 : SymExpr)
    (c2 : Cond) (w2 : Width) (a2 b2 : SymExpr) : Option Bool :=
  if w1 != w2 then none
  else if exprEquivFacts facts a1 a2 && exprEquivFacts facts b1 b2 then
    if c1 == c2 then some false
    else if c1 == condNegate c2 then some true
    else none
  else if exprEquivFacts facts a1 b2 && exprEquivFacts facts b1 a2 then
    if c1 == condSwap c2 then some false
    else if c1 == condNegate (condSwap c2) then some true
    else none
  else none

/-- Check whether two branch conditions `(c1, w1, a1, b1)` and `(c2, w2, a2, b2)` are
equivalent under `facts` (returning `some false` if identical, `some true` if negated),
covering `select`/`test` unwrapping and odd `(x & 3) == 1 ↔ tz x 2`. -/
def checkCondRelation (facts : List PFact) (c1 : Cond) (w1 : Width) (a1 b1 : SymExpr)
    (c2 : Cond) (w2 : Width) (a2 b2 : SymExpr) : Option Bool :=
  let tryStep (c1' : Cond) (w1' : Width) (a1' b1' : SymExpr) : Option Bool :=
    match checkCondRelationDirect facts c1' w1' a1' b1' c2 w2 a2 b2 with
    | some neg => some neg
    | none =>
        match unwrapOddBit2 facts c1' w1' a1' b1' with
        | some (co, wo, ao, bo) => checkCondRelationDirect facts co wo ao bo c2 w2 a2 b2
        | none => none
  match tryStep c1 w1 a1 b1 with
  | some neg => some neg
  | none =>
      match unwrapSelectCond c1 w1 a1 b1 with
      | some (cs, ws, as_, bs) => tryStep cs ws as_ bs
      | none => none

/-- Check whether two `brOvf` operations have identical overflow behaviour under `facts`
(either equivalent operands, or even-operand tagged `addC`: `(ea1 + 1) + eb1` vs `ea1 + eb1`). -/
def checkOvfCondEquiv (facts : List PFact) (o1 : Ovf) (ea1 eb1 : SymExpr)
    (o2 : Ovf) (ea2 eb2 : SymExpr) : Bool :=
  o1 == o2 &&
  ((exprEquivFacts facts ea1 ea2 && exprEquivFacts facts eb1 eb2) ||
   (o1 == .addC && parityOf facts ea1 == .even && parityOf facts eb1 == .even &&
    ((exprEquivFacts facts (mkAdd64 ea1 (.imm 1)) ea2 && exprEquivFacts facts eb1 eb2) ||
     (exprEquivFacts facts ea1 ea2 && exprEquivFacts facts (mkAdd64 eb1 (.imm 1)) eb2))))

/-- Helper: add a branch fact (normalized; may reference loaded values in `snaps`,
which `buildEdgeInv` rewrites back to memory-free source registers at block entry). -/
def addFact (facts : List PFact) (c : Cond) (w : Width) (a b : SymExpr) (res : Bool) : List PFact :=
  { cond := c, width := w, lhs := a.norm, rhs := b.norm, result := res } :: facts

/-- Step one target edge `eCur` into a pure total block, returning its label, updated clock-charge
flag, post-body symbolic env, and terminator. -/
def stepBrSplitTarget (G : Func) (curL : Label) (charged : Bool)
    (tgtEnv : Src.NatMap SymExpr) (eCur : Edge) :
    Option (Label × Bool × Src.NatMap SymExpr × Term) :=
  match G.blocks[eCur.target]?, evalTgtArgs tgtEnv eCur.args with
  | some gArm, some tArgs =>
      if eCur.args.length != gArm.params.length then none
      else
        let tgtEnv0 := bindNatMap tgtEnv gArm.params tArgs
        match stepTotalTgtList tgtEnv0 gArm.body.toList with
        | none => none
        | some tgtEnvArm =>
            some (eCur.target, charged || decide (eCur.target ≤ curL), tgtEnvArm, gArm.term)
  | _, _ => none

/-- Validate one arm `e2` of a 2-way versioning branch by stepping through a pure total relay
block (optionally via one `.jump` hop) to a matching `.br c3` terminator. -/
def checkBrSplitRelay (F G : Func) (plan : FuncPlan) (L L' : Label)
    (st : SegState) (fsArm : List PFact)
    (c1 : Cond) (w1 : Width) (ea1 eb1 : SymExpr) (t1 f1 e2 : Edge) : Bool :=
  let smem := st.smem1
  let resolved? :=
    match stepBrSplitTarget G L' false st.tgtEnv e2 with
    | some (l1, ch1, env1, .jump e3) => stepBrSplitTarget G l1 ch1 env1 e3
    | other => other
  match resolved? with
  | some (lArm, edgeCharged, tgtEnvArm, .br c3 w3 a3 b3 t3 f3) =>
      match evalTgtArg tgtEnvArm a3, evalTgtArg tgtEnvArm b3 with
      | some ea3, some eb3 =>
          match checkCondRelation fsArm c1 w1 ea1 eb1 c3 w3 ea3 eb3 with
          | some false =>
              let fsT := addFact (addFact fsArm c1 w1 ea1 eb1 true) c3 w3 ea3 eb3 true
              let fsF := addFact (addFact fsArm c1 w1 ea1 eb1 false) c3 w3 ea3 eb3 false
              checkEdge F G plan st.srcEnv st.srcDef tgtEnvArm fsT smem st.memEq0 lArm
                (decide (t1.target ≤ L) && !edgeCharged) t1 t3 maxEdgeHops &&
              checkEdge F G plan st.srcEnv st.srcDef tgtEnvArm fsF smem st.memEq0 lArm
                (decide (f1.target ≤ L) && !edgeCharged) f1 f3 maxEdgeHops
          | some true =>
              let fsT := addFact (addFact fsArm c1 w1 ea1 eb1 true) c3 w3 ea3 eb3 false
              let fsF := addFact (addFact fsArm c1 w1 ea1 eb1 false) c3 w3 ea3 eb3 true
              checkEdge F G plan st.srcEnv st.srcDef tgtEnvArm fsT smem st.memEq0 lArm
                (decide (t1.target ≤ L) && !edgeCharged) t1 f3 maxEdgeHops &&
              checkEdge F G plan st.srcEnv st.srcDef tgtEnvArm fsF smem st.memEq0 lArm
                (decide (f1.target ≤ L) && !edgeCharged) f1 t3 maxEdgeHops
          | none => false
      | _, _ => false
  | _ => false

/-- Validate one arm `e2` of a 2-way versioning branch `br c2 w2 a2 b2 t2 f2` against source
branch `br c1 w1 a1 b1 t1 f1` under `fsArm` (containing `c2`'s outcome): either `c1` folds
statically under `fsArm`, or `e2` enters a pure total relay block (optionally via one `.jump` hop)
whose terminator matches `c1`. -/
def checkBrSplitArm (F G : Func) (plan : FuncPlan) (L L' : Label)
    (st : SegState) (fsArm : List PFact)
    (c1 : Cond) (w1 : Width) (ea1 eb1 : SymExpr) (t1 f1 e2 : Edge) : Bool :=
  let smem := st.smem1
  match condFromFactsEx fsArm c1 w1 ea1 eb1 with
  | some true =>
      checkEdge F G plan st.srcEnv st.srcDef st.tgtEnv fsArm smem st.memEq0 L' (decide (t1.target ≤ L)) t1 e2 maxEdgeHops ||
      checkBrSplitRelay F G plan L L' st fsArm c1 w1 ea1 eb1 t1 f1 e2
  | some false =>
      checkEdge F G plan st.srcEnv st.srcDef st.tgtEnv fsArm smem st.memEq0 L' (decide (f1.target ≤ L)) f1 e2 maxEdgeHops ||
      checkBrSplitRelay F G plan L L' st fsArm c1 w1 ea1 eb1 t1 f1 e2
  | none =>
      checkBrSplitRelay F G plan L L' st fsArm c1 w1 ea1 eb1 t1 f1 e2

/-- A source self tail call `tail fn as1` against a target jump `e2` into an image of the entry
block: `e2` is charged like the call, and the entry invariant of `e2`'s plan for source block `0`
follows from a source environment that holds only `F.params`, bound to `as1` (the environment a
tail call enters with). -/
def checkTailSelf (F G : Func) (plan : FuncPlan) (L' : Label) (st : SegState)
    (as1 : List Arg) (e2 : Edge) : Bool :=
  match plan.findPlan 0 e2.target with
  | some bp =>
      match G.blocks[bp.target]?, evalTgtArgs st.tgtEnv e2.args with
      | some gTgt, some tArgs =>
          decide (e2.target ≤ L') &&
          e2.args.length == gTgt.params.length &&
          let sArgs := as1.map (fun a => (argToSym (srcLookup st.srcEnv) a).norm)
          checkEntails (bindNatMap .leaf F.params sArgs) (insertDefs .leaf F.params)
            (bindNatMap st.tgtEnv gTgt.params tArgs) st.facts st.smem1 st.memEq0 bp.entryInv
      | _, _ => false
  | none => false

/-- Verify terminator correspondence at the end of block `(L, L')`; `self` is the index of the
function being checked, which admits a self tail call against a jump (`checkTailSelf`). -/
def checkTerm (F G : Func) (plan : FuncPlan) (L L' : Label) (st : SegState)
    (t1 t2 : Term) (self : Option FunId := none) : Bool :=
  let smem := st.smem1
  match t1, t2 with
  | .ret as1, .ret as2 => checkArgsEquiv st as1 as2
  | .tail g1 as1, .tail g2 as2 => g1 == g2 && checkArgsEquiv st as1 as2
  | .tail g as1, .jump e2 => self == some g && checkTailSelf F G plan L' st as1 e2
  | .fail r1, .fail r2 => r1 == r2
  | .trap, .trap => true
  | .jump e1, .jump e2 =>
      checkEdge F G plan st.srcEnv st.srcDef st.tgtEnv st.facts smem st.memEq0 L' (decide (e1.target ≤ L)) e1 e2 maxEdgeHops
  | .jump e1, .br gc gw ga gb gt gf =>
      -- Hoisted invariant `.fail` guard OR 2-way versioning guard inside an existing preheader block!
      match evalTgtArg st.tgtEnv ga, evalTgtArg st.tgtEnv gb with
      | some ea, some eb =>
          if isFailEdge G gf then
            let fs := addFact st.facts gc gw ea eb true
            checkEdge F G plan st.srcEnv st.srcDef st.tgtEnv fs smem st.memEq0 L' (decide (e1.target ≤ L)) e1 gt maxEdgeHops
          else if isFailEdge G gt then
            let fs := addFact st.facts gc gw ea eb false
            checkEdge F G plan st.srcEnv st.srcDef st.tgtEnv fs smem st.memEq0 L' (decide (e1.target ≤ L)) e1 gf maxEdgeHops
          else
            let fsT := addFact st.facts gc gw ea eb true
            let fsF := addFact st.facts gc gw ea eb false
            checkEdge F G plan st.srcEnv st.srcDef st.tgtEnv fsT smem st.memEq0 L' (decide (e1.target ≤ L)) e1 gt maxEdgeHops &&
            checkEdge F G plan st.srcEnv st.srcDef st.tgtEnv fsF smem st.memEq0 L' (decide (e1.target ≤ L)) e1 gf maxEdgeHops
      | _, _ => false
  | .br c1 w1 a1 b1 t1 f1, .br c2 w2 a2 b2 t2 f2 =>
      match evalTgtArg st.tgtEnv a2, evalTgtArg st.tgtEnv b2 with
      | some ea2, some eb2 =>
          let ea1 := (argToSym (srcLookup st.srcEnv) a1).norm
          let eb1 := (argToSym (srcLookup st.srcEnv) b1).norm
          match checkCondRelation st.facts c1 w1 ea1 eb1 c2 w2 ea2 eb2 with
          | some false =>
              let fsT := addFact (addFact st.facts c1 w1 ea1 eb1 true) c2 w2 ea2 eb2 true
              let fsF := addFact (addFact st.facts c1 w1 ea1 eb1 false) c2 w2 ea2 eb2 false
              checkEdge F G plan st.srcEnv st.srcDef st.tgtEnv fsT smem st.memEq0 L' (decide (t1.target ≤ L)) t1 t2 maxEdgeHops &&
              checkEdge F G plan st.srcEnv st.srcDef st.tgtEnv fsF smem st.memEq0 L' (decide (f1.target ≤ L)) f1 f2 maxEdgeHops
          | some true =>
              let fsT := addFact (addFact st.facts c1 w1 ea1 eb1 true) c2 w2 ea2 eb2 false
              let fsF := addFact (addFact st.facts c1 w1 ea1 eb1 false) c2 w2 ea2 eb2 true
              checkEdge F G plan st.srcEnv st.srcDef st.tgtEnv fsT smem st.memEq0 L' (decide (t1.target ≤ L)) t1 f2 maxEdgeHops &&
              checkEdge F G plan st.srcEnv st.srcDef st.tgtEnv fsF smem st.memEq0 L' (decide (f1.target ≤ L)) f1 t2 maxEdgeHops
          | none =>
              -- 2-way BCE / loop versioning guard inserted right before `br c1`!
              let fsT := addFact st.facts c2 w2 ea2 eb2 true
              let fsF := addFact st.facts c2 w2 ea2 eb2 false
              checkBrSplitArm F G plan L L' st fsT c1 w1 ea1 eb1 t1 f1 t2 &&
              checkBrSplitArm F G plan L L' st fsF c1 w1 ea1 eb1 t1 f1 f2
      | _, _ => false
  | .br c1 w1 a1 b1 t1 f1, .jump e2 =>
      let ea1 := (argToSym (srcLookup st.srcEnv) a1).norm
      let eb1 := (argToSym (srcLookup st.srcEnv) b1).norm
      match condFromFactsEx st.facts c1 w1 ea1 eb1 with
      | some true =>
          checkEdge F G plan st.srcEnv st.srcDef st.tgtEnv st.facts smem st.memEq0 L' (decide (t1.target ≤ L)) t1 e2 maxEdgeHops
      | some false =>
          checkEdge F G plan st.srcEnv st.srcDef st.tgtEnv st.facts smem st.memEq0 L' (decide (f1.target ≤ L)) f1 e2 maxEdgeHops
      | none =>
          if t1 == f1 then
            checkEdge F G plan st.srcEnv st.srcDef st.tgtEnv st.facts smem st.memEq0 L' (decide (t1.target ≤ L)) t1 e2 maxEdgeHops
          else false
  | .brOvf o1 x1 a1 b1 ok1 ovf1, .brOvf o2 x2 a2 b2 ok2 ovf2 =>
      match evalTgtArg st.tgtEnv a2, evalTgtArg st.tgtEnv b2 with
      | some ea2, some eb2 =>
          let ea1 := (argToSym (srcLookup st.srcEnv) a1).norm
          let eb1 := (argToSym (srcLookup st.srcEnv) b1).norm
          checkOvfCondEquiv st.facts o1 ea1 eb1 o2 ea2 eb2 &&
          let r1 := ovfToSym o1 ea1 eb1
          let r2 := ovfToSym o2 ea2.norm eb2.norm
          let srcEnv' := st.srcEnv.insert x1 r1
          let srcDef' := st.srcDef.insert x1
          let tgtEnv' := st.tgtEnv.insert x2 r2
          checkEdge F G plan srcEnv' srcDef' tgtEnv' st.facts smem st.memEq0 L' (decide (ok1.target ≤ L)) ok1 ok2 maxEdgeHops &&
          checkEdge F G plan srcEnv' srcDef' tgtEnv' st.facts smem st.memEq0 L' (decide (ovf1.target ≤ L)) ovf1 ovf2 maxEdgeHops
      | _, _ => false
  | .brOvf o1 x1 a1 b1 ok1 ovf1, .jump e2 =>
      let ea1 := (argToSym (srcLookup st.srcEnv) a1).norm
      let eb1 := (argToSym (srcLookup st.srcEnv) b1).norm
      let r1 := ovfToSym o1 ea1 eb1
      let srcEnv' := st.srcEnv.insert x1 r1
      let srcDef' := st.srcDef.insert x1
      match ovfFromFacts st.facts o1 ea1 eb1 with
      | some false =>
          checkEdge F G plan srcEnv' srcDef' st.tgtEnv st.facts smem st.memEq0 L' (decide (ok1.target ≤ L)) ok1 e2 maxEdgeHops
      | some true =>
          checkEdge F G plan srcEnv' srcDef' st.tgtEnv st.facts smem st.memEq0 L' (decide (ovf1.target ≤ L)) ovf1 e2 maxEdgeHops
      | none =>
          if ok1 == ovf1 then
            checkEdge F G plan srcEnv' srcDef' st.tgtEnv st.facts smem st.memEq0 L' (decide (ok1.target ≤ L)) ok1 e2 maxEdgeHops
          else false
  | _, _ => false

/-- Verify a block's call chain and final terminator starting from segment 0's `st`,
using a precomputed `valOff = funcRegBound F`. -/
def checkCallsAndTermAt (valOff : VReg) (F G : Func) (plan : FuncPlan) (sums : Array (Option CallSummary))
    (self : Option FunId) (L L' : Label) (t1 t2 : Term)
    (st : SegState) : List CallSplit → List CallSplit → List BlockInv → Bool
  | [], [], [] => checkTerm F G plan L L' st t1 t2 self
  | c1 :: rest1, c2 :: rest2, inv :: invs =>
      c1.fn == c2.fn &&
      c1.rs.length == c2.rs.length &&
      checkArgsEquiv st c1.args c2.args &&
      checkAfterCall sums st c1.fn c1.args c1.rs c2.rs inv &&
      match checkSeg valOff inv c1.after c2.after with
      | none => false
      | some st' => checkCallsAndTermAt valOff F G plan sums self L L' t1 t2 st' rest1 rest2 invs
  | _, _, _ => false

/-- Verify a block's call chain and final terminator starting from segment 0's `st`. -/
def checkCallsAndTerm (F G : Func) (plan : FuncPlan) (sums : Array (Option CallSummary))
    (self : Option FunId) (L L' : Label) (t1 t2 : Term)
    (st : SegState) : List CallSplit → List CallSplit → List BlockInv → Bool
  | [], [], [] => checkTerm F G plan L L' st t1 t2 self
  | c1 :: rest1, c2 :: rest2, inv :: invs =>
      c1.fn == c2.fn &&
      c1.rs.length == c2.rs.length &&
      checkArgsEquiv st c1.args c2.args &&
      checkAfterCall sums st c1.fn c1.args c1.rs c2.rs inv &&
      match checkSeg (funcRegBound F) inv c1.after c2.after with
      | none => false
      | some st' => checkCallsAndTerm F G plan sums self L L' t1 t2 st' rest1 rest2 invs
  | _, _, _ => false

theorem checkCallsAndTermAt_eq (F G : Func) (plan : FuncPlan) (sums : Array (Option CallSummary))
    (self : Option FunId) (L L' : Label) (t1 t2 : Term) :
    ∀ (st : SegState) (cs1 cs2 : List CallSplit) (invs : List BlockInv),
      checkCallsAndTermAt (funcRegBound F) F G plan sums self L L' t1 t2 st cs1 cs2 invs =
        checkCallsAndTerm F G plan sums self L L' t1 t2 st cs1 cs2 invs
  | _, [], [], [] => rfl
  | st, c1 :: r1, c2 :: r2, inv :: invs => by
      simp only [checkCallsAndTermAt, checkCallsAndTerm]
      cases checkSeg (funcRegBound F) inv c1.after c2.after with
      | none => rfl
      | some st' => simp only [checkCallsAndTermAt_eq F G plan sums self L L' t1 t2 st' r1 r2 invs]
  | _, [], [], _ :: _ | _, [], _ :: _, _ | _, _ :: _, [], _ | _, _ :: _, _ :: _, [] => rfl

/-- Verify one planned block `L` of `F` against `bp.target` of `G`, using a precomputed
`valOff = funcRegBound F`. -/
def checkBlockAt (valOff : VReg) (F G : Func) (plan : FuncPlan) (L : Label) (bp : BlockPlan)
    (sums : Array (Option CallSummary) := #[]) (self : Option FunId := none) : Bool :=
  match F.blocks[L]?, G.blocks[bp.target]? with
  | some b1, some b2 =>
      bp.entryInv.isMemFree &&
      let (seg1, calls1) := splitByCalls b1.body.toList
      let (seg2, calls2) := splitByCalls b2.body.toList
      match checkSeg valOff bp.entryInv seg1 seg2 with
      | none => false
      | some st =>
          checkCallsAndTermAt valOff F G plan sums self L bp.target b1.term b2.term st calls1 calls2 bp.afterCalls
  | _, _ => false

/-- Verify one planned block `L` of `F` against `bp.target` of `G`, with the call summaries
`sums` of the source program. -/
def checkBlock (F G : Func) (plan : FuncPlan) (L : Label) (bp : BlockPlan)
    (sums : Array (Option CallSummary) := #[]) (self : Option FunId := none) : Bool :=
  match F.blocks[L]?, G.blocks[bp.target]? with
  | some b1, some b2 =>
      bp.entryInv.isMemFree &&
      let (seg1, calls1) := splitByCalls b1.body.toList
      let (seg2, calls2) := splitByCalls b2.body.toList
      match checkSeg (funcRegBound F) bp.entryInv seg1 seg2 with
      | none => false
      | some st =>
          checkCallsAndTerm F G plan sums self L bp.target b1.term b2.term st calls1 calls2 bp.afterCalls
  | _, _ => false

theorem checkBlockAt_eq (F G : Func) (plan : FuncPlan) (L : Label) (bp : BlockPlan)
    (sums : Array (Option CallSummary) := #[]) (self : Option FunId := none) :
    checkBlockAt (funcRegBound F) F G plan L bp sums self =
      checkBlock F G plan L bp sums self := by
  unfold checkBlockAt checkBlock
  cases F.blocks[L]? with
  | none => rfl
  | some b1 =>
      cases G.blocks[bp.target]? with
      | none => rfl
      | some b2 =>
          dsimp only
          cases checkSeg (funcRegBound F) bp.entryInv (splitByCalls b1.body.toList).1 (splitByCalls b2.body.toList).1 with
          | none => rfl
          | some st =>
              simp only [checkCallsAndTermAt_eq]

/-- Check that `entryInv` is valid for any function entry state `bindParams {} F.params vals`. -/
def checkEntryInv (params : List VReg) (inv : BlockInv) : Bool :=
  inv.isMemFree &&
  inv.srcEq.isEmpty &&
  inv.facts.isEmpty &&
  inv.memEq.isEmpty &&
  inv.srcDef.all params.contains &&
  inv.tgtOf.all (fun (y, e) => e == .reg y && params.contains y)

/-- Trusted validator for a single function pair `(F, G)` given `plan`, with the call summaries
`sums` of the source program (sound for summaries that `checkSummaries` accepts). -/
def checkFuncWithPlan (F G : Func) (plan : FuncPlan) (sums : Array (Option CallSummary) := #[])
    (self : Option FunId := none) : Bool :=
  let valOff := funcRegBound F
  G.params == F.params &&
  G.results == F.results &&
  G.conv == F.conv &&
  plan.blocks.size == F.blocks.size &&
  (match F.blocks[0]?, G.blocks[0]?, plan.blocks[0]? with
   | some fb0, some gb0, some (some bp0) =>
       fb0.params.isEmpty && gb0.params.isEmpty &&
       bp0.target == 0 && checkEntryInv F.params bp0.entryInv
   | _, _, _ => false) &&
  ((List.range F.blocks.size).all fun L =>
    match plan.blocks[L]? with
    | some (some bp) => checkBlockAt valOff F G plan L bp sums self
    | some none => true
    | none => false) &&
  plan.extra.all fun (L, bp) => checkBlockAt valOff F G plan L bp sums self

private theorem check_natMap_get?_parts {α : Type} (m : Src.NatMap α) (k : Nat) :
    m.get? k =
      let (v, z, o) := m.parts
      if k == 0 then v
      else if k % 2 == 0 then z.get? (k / 2)
      else o.get? (k / 2) := by
  cases m with
  | leaf =>
      simp only [Src.NatMap.get?, Src.NatMap.parts]
      split
      · rfl
      · split <;> rfl
  | node v z o => exact Src.NatMap.get?_node_eq v z o k

private theorem check_natMap_get?_setF {α : Type} :
    ∀ (fuel : Nat) (m : Src.NatMap α) (k : Nat) (x : Option α) (k' : Nat),
      k < fuel → (Src.NatMap.setF fuel m k x).get? k' = if k' = k then x else m.get? k'
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, m, k, x, k', hlt => by
      rw [Src.NatMap.setF_succ_eq]
      rcases hparts : m.parts with ⟨v, z, o⟩
      dsimp only
      by_cases hk : k = 0
      · subst hk
        simp only [BEq.rfl, ↓reduceIte, Src.NatMap.get?_node_eq]
        by_cases hk' : k' = 0
        · subst hk'; simp
        · have hk'b : (k' == 0) = false := beq_false_of_ne hk'
          rw [check_natMap_get?_parts m k', hparts]
          simp [hk', hk'b]
      · have hkb : (k == 0) = false := beq_false_of_ne hk
        have hhalf : k / 2 < fuel := by omega
        by_cases he : k % 2 = 0
        · have heb : (k % 2 == 0) = true := beq_iff_eq.mpr he
          simp only [hkb, Bool.false_eq_true, ↓reduceIte, heb, Src.NatMap.get?_node_eq]
          by_cases hk' : k' = 0
          · subst hk'
            have hne : (0 : Nat) ≠ k := fun h => hk h.symm
            rw [check_natMap_get?_parts m 0, hparts]
            simp [hne]
          · have hk'b : (k' == 0) = false := beq_false_of_ne hk'
            simp only [hk'b, Bool.false_eq_true, ↓reduceIte]
            by_cases he' : k' % 2 = 0
            · have he'b : (k' % 2 == 0) = true := beq_iff_eq.mpr he'
              simp only [he'b, ↓reduceIte]
              rw [check_natMap_get?_setF fuel z (k / 2) x (k' / 2) hhalf]
              have heq : (k' / 2 = k / 2) ↔ (k' = k) := by omega
              rw [check_natMap_get?_parts m k', hparts]
              simp only [hk'b, Bool.false_eq_true, ↓reduceIte, he'b]
              by_cases hkk : k' = k
              · simp [hkk]
              · simp [hkk, mt heq.mp hkk]
            · have he'b : (k' % 2 == 0) = false := beq_false_of_ne he'
              have hne : k' ≠ k := by omega
              rw [check_natMap_get?_parts m k', hparts]
              simp [hne, hk'b, he'b]
        · have heb : (k % 2 == 0) = false := beq_false_of_ne he
          simp only [hkb, Bool.false_eq_true, ↓reduceIte, heb, Src.NatMap.get?_node_eq]
          by_cases hk' : k' = 0
          · subst hk'
            have hne : (0 : Nat) ≠ k := fun h => hk h.symm
            rw [check_natMap_get?_parts m 0, hparts]
            simp [hne]
          · have hk'b : (k' == 0) = false := beq_false_of_ne hk'
            simp only [hk'b, Bool.false_eq_true, ↓reduceIte]
            by_cases he' : k' % 2 = 0
            · have he'b : (k' % 2 == 0) = true := beq_iff_eq.mpr he'
              have hne : k' ≠ k := by omega
              rw [check_natMap_get?_parts m k', hparts]
              simp [hne, hk'b, he'b]
            · have he'b : (k' % 2 == 0) = false := beq_false_of_ne he'
              simp only [he'b, Bool.false_eq_true, ↓reduceIte]
              rw [check_natMap_get?_setF fuel o (k / 2) x (k' / 2) hhalf]
              have heq : (k' / 2 = k / 2) ↔ (k' = k) := by omega
              rw [check_natMap_get?_parts m k', hparts]
              simp only [hk'b, Bool.false_eq_true, ↓reduceIte, he'b]
              by_cases hkk : k' = k
              · simp [hkk]
              · simp [hkk, mt heq.mp hkk]

private theorem check_natMap_get?_insert {α : Type} (m : Src.NatMap α) (k : Nat) (x : α) (k' : Nat) :
    (m.insert k x).get? k' = if k' = k then some x else m.get? k' :=
  check_natMap_get?_setF (k + 1) m k (some x) k' (Nat.lt_succ_self k)

/-- Index `plan.extra` by source label in a `Src.NatMap` so repeated `findPlan` lookups on
functions with many cloned/versioned extra blocks avoid $O(|\text{extra}|)$ linear scans. -/
private def indexPlanExtra : List (Label × BlockPlan) → Src.NatMap (List BlockPlan)
  | [] => .leaf
  | (s, bp) :: rest =>
      let m := indexPlanExtra rest
      m.insert s (bp :: m.getD s [])

private theorem indexPlanExtra_find? :
    ∀ (extra : List (Label × BlockPlan)) (srcL tgtL : Label),
      ((indexPlanExtra extra).getD srcL []).find? (fun bp' => bp'.target == tgtL) =
        (extra.find? fun (s, bp') => s == srcL && bp'.target == tgtL).map Prod.snd
  | [], _, _ => rfl
  | (s, bp) :: rest, srcL, tgtL => by
      simp only [indexPlanExtra, Src.NatMap.getD, check_natMap_get?_insert]
      by_cases hs : srcL = s
      · subst hs
        simp only [↓reduceIte, Option.getD_some, BEq.rfl, Bool.true_and, List.find?]
        cases h : (bp.target == tgtL)
        · exact indexPlanExtra_find? rest srcL tgtL
        · rfl
      · have hs' : (s == srcL) = false := beq_false_of_ne (fun h => hs h.symm)
        simp only [hs, ↓reduceIte, hs', Bool.false_and, List.find?]
        exact indexPlanExtra_find? rest srcL tgtL

private def findPlanIndexed (plan : FuncPlan) (extraIdx : Src.NatMap (List BlockPlan))
    (srcL tgtL : Label) : Option BlockPlan :=
  match plan.blocks[srcL]? with
  | some (some bp) =>
      if bp.target == tgtL then some bp
      else (extraIdx.getD srcL []).find? fun bp' => bp'.target == tgtL
  | _ => (extraIdx.getD srcL []).find? fun bp' => bp'.target == tgtL

private theorem findPlanIndexed_eq (plan : FuncPlan) (srcL tgtL : Label) :
    findPlanIndexed plan (indexPlanExtra plan.extra) srcL tgtL = plan.findPlan srcL tgtL := by
  unfold findPlanIndexed FuncPlan.findPlan
  cases plan.blocks[srcL]? with
  | none => exact indexPlanExtra_find? plan.extra srcL tgtL
  | some obp =>
      cases obp with
      | none => exact indexPlanExtra_find? plan.extra srcL tgtL
      | some bp =>
          dsimp only
          split
          · rfl
          · exact indexPlanExtra_find? plan.extra srcL tgtL

private def checkEdgeP (F G : Func) (findP : Label → Label → Option BlockPlan)
    (srcEnv : Src.NatMap SymExpr) (srcDef : Src.NatSet)
    (tgtEnv : Src.NatMap SymExpr) (allFacts : List PFact)
    (smem : SymMem) (memEq0 : List MemFact)
    (curL' : Label) (needCharge : Bool) (e e' : Edge) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    match F.blocks[e.target]? with
    | none => false
    | some fTgt =>
        let edgeCharged := decide (e'.target ≤ curL')
        match findP e.target e'.target with
        | some bp =>
            match G.blocks[bp.target]?, evalTgtArgs tgtEnv e'.args with
            | some gTgt, some tArgs =>
                (!needCharge || edgeCharged) &&
                e.args.length == fTgt.params.length &&
                e'.args.length == gTgt.params.length &&
                let sArgs := e.args.map (fun a => (argToSym (srcLookup srcEnv) a).norm)
                let srcEnv1 := bindNatMap srcEnv fTgt.params sArgs
                let srcDef1 := insertDefs srcDef fTgt.params
                let tgtEnv1 := bindNatMap tgtEnv gTgt.params tArgs
                checkEntails srcEnv1 srcDef1 tgtEnv1 allFacts smem memEq0 bp.entryInv
            | _, _ => false
        | none =>
            match G.blocks[e'.target]?, evalTgtArgs tgtEnv e'.args with
            | some phBlk, some tArgs =>
                if e'.args.length != phBlk.params.length then false
                else
                  let tgtEnvPh0 := bindNatMap tgtEnv phBlk.params tArgs
                  match stepTotalTgtList tgtEnvPh0 phBlk.body.toList with
                  | none => false
                  | some tgtEnvPh =>
                      let need' := needCharge && !edgeCharged
                      match phBlk.term with
                      | .jump e'' =>
                          checkEdgeP F G findP srcEnv srcDef tgtEnvPh allFacts smem memEq0 e'.target need' e e'' fuel
                      | .br gc gw ga gb gt gf =>
                          match evalTgtArg tgtEnvPh ga, evalTgtArg tgtEnvPh gb with
                          | some ea, some eb =>
                              let ea' := ea.norm; let eb' := eb.norm
                              if isFailEdge G gf then
                                let extra := if ea'.isMemFree && eb'.isMemFree
                                  then ({ cond := gc, width := gw, lhs := ea', rhs := eb', result := true } : PFact) :: allFacts
                                  else allFacts
                                checkEdgeP F G findP srcEnv srcDef tgtEnvPh extra smem memEq0 e'.target need' e gt fuel
                              else if isFailEdge G gt then
                                let extra := if ea'.isMemFree && eb'.isMemFree
                                  then ({ cond := gc, width := gw, lhs := ea', rhs := eb', result := false } : PFact) :: allFacts
                                  else allFacts
                                checkEdgeP F G findP srcEnv srcDef tgtEnvPh extra smem memEq0 e'.target need' e gf fuel
                              else
                                let fsT := ({ cond := gc, width := gw, lhs := ea', rhs := eb', result := true } : PFact) :: allFacts
                                let fsF := ({ cond := gc, width := gw, lhs := ea', rhs := eb', result := false } : PFact) :: allFacts
                                checkEdgeP F G findP srcEnv srcDef tgtEnvPh fsT smem memEq0 e'.target need' e gt fuel &&
                                checkEdgeP F G findP srcEnv srcDef tgtEnvPh fsF smem memEq0 e'.target need' e gf fuel
                          | _, _ => false
                      | _ => false
            | _, _ => false

private theorem checkEdgeP_eq (F G : Func) (plan : FuncPlan)
    (findP : Label → Label → Option BlockPlan)
    (hfp : ∀ s t, findP s t = plan.findPlan s t) :
    ∀ (fuel : Nat) (srcEnv : Src.NatMap SymExpr) (srcDef : Src.NatSet)
      (tgtEnv : Src.NatMap SymExpr) (allFacts : List PFact)
      (smem : SymMem) (memEq0 : List MemFact)
      (curL' : Label) (needCharge : Bool) (e e' : Edge),
      checkEdgeP F G findP srcEnv srcDef tgtEnv allFacts smem memEq0 curL' needCharge e e' fuel =
        checkEdge F G plan srcEnv srcDef tgtEnv allFacts smem memEq0 curL' needCharge e e' fuel
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, srcEnv, srcDef, tgtEnv, allFacts, smem, memEq0, curL', needCharge, e, e' => by
      unfold checkEdgeP checkEdge
      cases F.blocks[e.target]? with
      | none => rfl
      | some fTgt =>
          dsimp only
          rw [hfp e.target e'.target]
          cases plan.findPlan e.target e'.target with
          | some bp => rfl
          | none =>
              cases G.blocks[e'.target]? with
              | none => rfl
              | some phBlk =>
                  cases evalTgtArgs tgtEnv e'.args with
                  | none => rfl
                  | some tArgs =>
                      dsimp only
                      split
                      · rfl
                      · cases stepTotalTgtList (bindNatMap tgtEnv phBlk.params tArgs) phBlk.body.toList with
                        | none => rfl
                        | some tgtEnvPh =>
                            dsimp only
                            cases phBlk.term with
                            | jump e'' => exact checkEdgeP_eq F G plan findP hfp fuel ..
                            | br gc gw ga gb gt gf =>
                                dsimp only
                                cases evalTgtArg tgtEnvPh ga with
                                | none => rfl
                                | some ea =>
                                    cases evalTgtArg tgtEnvPh gb with
                                    | none => rfl
                                    | some eb =>
                                        dsimp only
                                        split
                                        · exact checkEdgeP_eq F G plan findP hfp fuel ..
                                        · split
                                          · exact checkEdgeP_eq F G plan findP hfp fuel ..
                                          · rw [checkEdgeP_eq F G plan findP hfp fuel,
                                                checkEdgeP_eq F G plan findP hfp fuel]
                            | _ => rfl

private def checkBrSplitRelayP (F G : Func) (findP : Label → Label → Option BlockPlan) (L L' : Label)
    (st : SegState) (fsArm : List PFact)
    (c1 : Cond) (w1 : Width) (ea1 eb1 : SymExpr) (t1 f1 e2 : Edge) : Bool :=
  let smem := st.smem1
  let resolved? :=
    match stepBrSplitTarget G L' false st.tgtEnv e2 with
    | some (l1, ch1, env1, .jump e3) => stepBrSplitTarget G l1 ch1 env1 e3
    | other => other
  match resolved? with
  | some (lArm, edgeCharged, tgtEnvArm, .br c3 w3 a3 b3 t3 f3) =>
      match evalTgtArg tgtEnvArm a3, evalTgtArg tgtEnvArm b3 with
      | some ea3, some eb3 =>
          match checkCondRelation fsArm c1 w1 ea1 eb1 c3 w3 ea3 eb3 with
          | some false =>
              let fsT := addFact (addFact fsArm c1 w1 ea1 eb1 true) c3 w3 ea3 eb3 true
              let fsF := addFact (addFact fsArm c1 w1 ea1 eb1 false) c3 w3 ea3 eb3 false
              checkEdgeP F G findP st.srcEnv st.srcDef tgtEnvArm fsT smem st.memEq0 lArm
                (decide (t1.target ≤ L) && !edgeCharged) t1 t3 maxEdgeHops &&
              checkEdgeP F G findP st.srcEnv st.srcDef tgtEnvArm fsF smem st.memEq0 lArm
                (decide (f1.target ≤ L) && !edgeCharged) f1 f3 maxEdgeHops
          | some true =>
              let fsT := addFact (addFact fsArm c1 w1 ea1 eb1 true) c3 w3 ea3 eb3 false
              let fsF := addFact (addFact fsArm c1 w1 ea1 eb1 false) c3 w3 ea3 eb3 true
              checkEdgeP F G findP st.srcEnv st.srcDef tgtEnvArm fsT smem st.memEq0 lArm
                (decide (t1.target ≤ L) && !edgeCharged) t1 f3 maxEdgeHops &&
              checkEdgeP F G findP st.srcEnv st.srcDef tgtEnvArm fsF smem st.memEq0 lArm
                (decide (f1.target ≤ L) && !edgeCharged) f1 t3 maxEdgeHops
          | none => false
      | _, _ => false
  | _ => false

private theorem checkBrSplitRelayP_eq (F G : Func) (plan : FuncPlan)
    (findP : Label → Label → Option BlockPlan) (hfp : ∀ s t, findP s t = plan.findPlan s t)
    (L L' : Label) (st : SegState) (fsArm : List PFact)
    (c1 : Cond) (w1 : Width) (ea1 eb1 : SymExpr) (t1 f1 e2 : Edge) :
    checkBrSplitRelayP F G findP L L' st fsArm c1 w1 ea1 eb1 t1 f1 e2 =
      checkBrSplitRelay F G plan L L' st fsArm c1 w1 ea1 eb1 t1 f1 e2 := by
  unfold checkBrSplitRelayP checkBrSplitRelay
  dsimp only
  cases match stepBrSplitTarget G L' false st.tgtEnv e2 with
    | some (l1, ch1, env1, .jump e3) => stepBrSplitTarget G l1 ch1 env1 e3
    | other => other with
  | none => rfl
  | some val =>
      rcases val with ⟨lArm, edgeCharged, tgtEnvArm, tm⟩
      cases tm with
      | br c3 w3 a3 b3 t3 f3 =>
          dsimp only
          cases evalTgtArg tgtEnvArm a3 with
          | none => rfl
          | some ea3 =>
              cases evalTgtArg tgtEnvArm b3 with
              | none => rfl
              | some eb3 =>
                  dsimp only
                  cases checkCondRelation fsArm c1 w1 ea1 eb1 c3 w3 ea3 eb3 with
                  | none => rfl
                  | some b =>
                      cases b <;>
                        simp only [checkEdgeP_eq F G plan findP hfp]
      | _ => rfl

private def checkBrSplitArmP (F G : Func) (findP : Label → Label → Option BlockPlan) (L L' : Label)
    (st : SegState) (fsArm : List PFact)
    (c1 : Cond) (w1 : Width) (ea1 eb1 : SymExpr) (t1 f1 e2 : Edge) : Bool :=
  let smem := st.smem1
  match condFromFactsEx fsArm c1 w1 ea1 eb1 with
  | some true =>
      checkEdgeP F G findP st.srcEnv st.srcDef st.tgtEnv fsArm smem st.memEq0 L' (decide (t1.target ≤ L)) t1 e2 maxEdgeHops ||
      checkBrSplitRelayP F G findP L L' st fsArm c1 w1 ea1 eb1 t1 f1 e2
  | some false =>
      checkEdgeP F G findP st.srcEnv st.srcDef st.tgtEnv fsArm smem st.memEq0 L' (decide (f1.target ≤ L)) f1 e2 maxEdgeHops ||
      checkBrSplitRelayP F G findP L L' st fsArm c1 w1 ea1 eb1 t1 f1 e2
  | none =>
      checkBrSplitRelayP F G findP L L' st fsArm c1 w1 ea1 eb1 t1 f1 e2

private theorem checkBrSplitArmP_eq (F G : Func) (plan : FuncPlan)
    (findP : Label → Label → Option BlockPlan) (hfp : ∀ s t, findP s t = plan.findPlan s t)
    (L L' : Label) (st : SegState) (fsArm : List PFact)
    (c1 : Cond) (w1 : Width) (ea1 eb1 : SymExpr) (t1 f1 e2 : Edge) :
    checkBrSplitArmP F G findP L L' st fsArm c1 w1 ea1 eb1 t1 f1 e2 =
      checkBrSplitArm F G plan L L' st fsArm c1 w1 ea1 eb1 t1 f1 e2 := by
  unfold checkBrSplitArmP checkBrSplitArm
  dsimp only
  cases condFromFactsEx fsArm c1 w1 ea1 eb1 with
  | none => exact checkBrSplitRelayP_eq F G plan findP hfp ..
  | some b =>
      cases b <;>
        simp only [checkEdgeP_eq F G plan findP hfp, checkBrSplitRelayP_eq F G plan findP hfp]

private def checkTailSelfP (F G : Func) (findP : Label → Label → Option BlockPlan) (L' : Label)
    (st : SegState) (as1 : List Arg) (e2 : Edge) : Bool :=
  match findP 0 e2.target with
  | some bp =>
      match G.blocks[bp.target]?, evalTgtArgs st.tgtEnv e2.args with
      | some gTgt, some tArgs =>
          decide (e2.target ≤ L') &&
          e2.args.length == gTgt.params.length &&
          let sArgs := as1.map (fun a => (argToSym (srcLookup st.srcEnv) a).norm)
          checkEntails (bindNatMap .leaf F.params sArgs) (insertDefs .leaf F.params)
            (bindNatMap st.tgtEnv gTgt.params tArgs) st.facts st.smem1 st.memEq0 bp.entryInv
      | _, _ => false
  | none => false

private theorem checkTailSelfP_eq (F G : Func) (plan : FuncPlan)
    (findP : Label → Label → Option BlockPlan) (hfp : ∀ s t, findP s t = plan.findPlan s t)
    (L' : Label) (st : SegState) (as1 : List Arg) (e2 : Edge) :
    checkTailSelfP F G findP L' st as1 e2 = checkTailSelf F G plan L' st as1 e2 := by
  unfold checkTailSelfP checkTailSelf
  rw [hfp 0 e2.target]

private def checkTermP (F G : Func) (findP : Label → Label → Option BlockPlan) (L L' : Label)
    (st : SegState) (t1 t2 : Term) (self : Option FunId := none) : Bool :=
  let smem := st.smem1
  match t1, t2 with
  | .ret as1, .ret as2 => checkArgsEquiv st as1 as2
  | .tail g1 as1, .tail g2 as2 => g1 == g2 && checkArgsEquiv st as1 as2
  | .tail g as1, .jump e2 => self == some g && checkTailSelfP F G findP L' st as1 e2
  | .fail r1, .fail r2 => r1 == r2
  | .trap, .trap => true
  | .jump e1, .jump e2 =>
      checkEdgeP F G findP st.srcEnv st.srcDef st.tgtEnv st.facts smem st.memEq0 L' (decide (e1.target ≤ L)) e1 e2 maxEdgeHops
  | .jump e1, .br gc gw ga gb gt gf =>
      match evalTgtArg st.tgtEnv ga, evalTgtArg st.tgtEnv gb with
      | some ea, some eb =>
          if isFailEdge G gf then
            let fs := addFact st.facts gc gw ea eb true
            checkEdgeP F G findP st.srcEnv st.srcDef st.tgtEnv fs smem st.memEq0 L' (decide (e1.target ≤ L)) e1 gt maxEdgeHops
          else if isFailEdge G gt then
            let fs := addFact st.facts gc gw ea eb false
            checkEdgeP F G findP st.srcEnv st.srcDef st.tgtEnv fs smem st.memEq0 L' (decide (e1.target ≤ L)) e1 gf maxEdgeHops
          else
            let fsT := addFact st.facts gc gw ea eb true
            let fsF := addFact st.facts gc gw ea eb false
            checkEdgeP F G findP st.srcEnv st.srcDef st.tgtEnv fsT smem st.memEq0 L' (decide (e1.target ≤ L)) e1 gt maxEdgeHops &&
            checkEdgeP F G findP st.srcEnv st.srcDef st.tgtEnv fsF smem st.memEq0 L' (decide (e1.target ≤ L)) e1 gf maxEdgeHops
      | _, _ => false
  | .br c1 w1 a1 b1 t1 f1, .br c2 w2 a2 b2 t2 f2 =>
      match evalTgtArg st.tgtEnv a2, evalTgtArg st.tgtEnv b2 with
      | some ea2, some eb2 =>
          let ea1 := (argToSym (srcLookup st.srcEnv) a1).norm
          let eb1 := (argToSym (srcLookup st.srcEnv) b1).norm
          match checkCondRelation st.facts c1 w1 ea1 eb1 c2 w2 ea2 eb2 with
          | some false =>
              let fsT := addFact (addFact st.facts c1 w1 ea1 eb1 true) c2 w2 ea2 eb2 true
              let fsF := addFact (addFact st.facts c1 w1 ea1 eb1 false) c2 w2 ea2 eb2 false
              checkEdgeP F G findP st.srcEnv st.srcDef st.tgtEnv fsT smem st.memEq0 L' (decide (t1.target ≤ L)) t1 t2 maxEdgeHops &&
              checkEdgeP F G findP st.srcEnv st.srcDef st.tgtEnv fsF smem st.memEq0 L' (decide (f1.target ≤ L)) f1 f2 maxEdgeHops
          | some true =>
              let fsT := addFact (addFact st.facts c1 w1 ea1 eb1 true) c2 w2 ea2 eb2 false
              let fsF := addFact (addFact st.facts c1 w1 ea1 eb1 false) c2 w2 ea2 eb2 true
              checkEdgeP F G findP st.srcEnv st.srcDef st.tgtEnv fsT smem st.memEq0 L' (decide (t1.target ≤ L)) t1 f2 maxEdgeHops &&
              checkEdgeP F G findP st.srcEnv st.srcDef st.tgtEnv fsF smem st.memEq0 L' (decide (f1.target ≤ L)) f1 t2 maxEdgeHops
          | none =>
              let fsT := addFact st.facts c2 w2 ea2 eb2 true
              let fsF := addFact st.facts c2 w2 ea2 eb2 false
              checkBrSplitArmP F G findP L L' st fsT c1 w1 ea1 eb1 t1 f1 t2 &&
              checkBrSplitArmP F G findP L L' st fsF c1 w1 ea1 eb1 t1 f1 f2
      | _, _ => false
  | .br c1 w1 a1 b1 t1 f1, .jump e2 =>
      let ea1 := (argToSym (srcLookup st.srcEnv) a1).norm
      let eb1 := (argToSym (srcLookup st.srcEnv) b1).norm
      match condFromFactsEx st.facts c1 w1 ea1 eb1 with
      | some true =>
          checkEdgeP F G findP st.srcEnv st.srcDef st.tgtEnv st.facts smem st.memEq0 L' (decide (t1.target ≤ L)) t1 e2 maxEdgeHops
      | some false =>
          checkEdgeP F G findP st.srcEnv st.srcDef st.tgtEnv st.facts smem st.memEq0 L' (decide (f1.target ≤ L)) f1 e2 maxEdgeHops
      | none =>
          if t1 == f1 then
            checkEdgeP F G findP st.srcEnv st.srcDef st.tgtEnv st.facts smem st.memEq0 L' (decide (t1.target ≤ L)) t1 e2 maxEdgeHops
          else false
  | .brOvf o1 x1 a1 b1 ok1 ovf1, .brOvf o2 x2 a2 b2 ok2 ovf2 =>
      match evalTgtArg st.tgtEnv a2, evalTgtArg st.tgtEnv b2 with
      | some ea2, some eb2 =>
          let ea1 := (argToSym (srcLookup st.srcEnv) a1).norm
          let eb1 := (argToSym (srcLookup st.srcEnv) b1).norm
          checkOvfCondEquiv st.facts o1 ea1 eb1 o2 ea2 eb2 &&
          let r1 := ovfToSym o1 ea1 eb1
          let r2 := ovfToSym o2 ea2.norm eb2.norm
          let srcEnv' := st.srcEnv.insert x1 r1
          let srcDef' := st.srcDef.insert x1
          let tgtEnv' := st.tgtEnv.insert x2 r2
          checkEdgeP F G findP srcEnv' srcDef' tgtEnv' st.facts smem st.memEq0 L' (decide (ok1.target ≤ L)) ok1 ok2 maxEdgeHops &&
          checkEdgeP F G findP srcEnv' srcDef' tgtEnv' st.facts smem st.memEq0 L' (decide (ovf1.target ≤ L)) ovf1 ovf2 maxEdgeHops
      | _, _ => false
  | .brOvf o1 x1 a1 b1 ok1 ovf1, .jump e2 =>
      let ea1 := (argToSym (srcLookup st.srcEnv) a1).norm
      let eb1 := (argToSym (srcLookup st.srcEnv) b1).norm
      let r1 := ovfToSym o1 ea1 eb1
      let srcEnv' := st.srcEnv.insert x1 r1
      let srcDef' := st.srcDef.insert x1
      match ovfFromFacts st.facts o1 ea1 eb1 with
      | some false =>
          checkEdgeP F G findP srcEnv' srcDef' st.tgtEnv st.facts smem st.memEq0 L' (decide (ok1.target ≤ L)) ok1 e2 maxEdgeHops
      | some true =>
          checkEdgeP F G findP srcEnv' srcDef' st.tgtEnv st.facts smem st.memEq0 L' (decide (ovf1.target ≤ L)) ovf1 e2 maxEdgeHops
      | none =>
          if ok1 == ovf1 then
            checkEdgeP F G findP srcEnv' srcDef' st.tgtEnv st.facts smem st.memEq0 L' (decide (ok1.target ≤ L)) ok1 e2 maxEdgeHops
          else false
  | _, _ => false

private theorem checkTermP_eq (F G : Func) (plan : FuncPlan)
    (findP : Label → Label → Option BlockPlan) (hfp : ∀ s t, findP s t = plan.findPlan s t)
    (L L' : Label) (st : SegState) (t1 t2 : Term) (self : Option FunId) :
    checkTermP F G findP L L' st t1 t2 self = checkTerm F G plan L L' st t1 t2 self := by
  unfold checkTermP checkTerm
  cases t1 <;> cases t2 <;> dsimp only <;> try rfl
  · exact checkEdgeP_eq F G plan findP hfp ..
  · cases evalTgtArg st.tgtEnv _ with
    | none => rfl
    | some ea =>
        cases evalTgtArg st.tgtEnv _ with
        | none => rfl
        | some eb =>
            dsimp only
            split
            · exact checkEdgeP_eq F G plan findP hfp ..
            · split
              · exact checkEdgeP_eq F G plan findP hfp ..
              · simp only [checkEdgeP_eq F G plan findP hfp]
  · cases condFromFactsEx st.facts _ _ _ _ with
    | none => simp only [checkEdgeP_eq F G plan findP hfp]
    | some b => cases b <;> exact checkEdgeP_eq F G plan findP hfp ..
  · cases evalTgtArg st.tgtEnv _ with
    | none => rfl
    | some ea2 =>
        cases evalTgtArg st.tgtEnv _ with
        | none => rfl
        | some eb2 =>
            dsimp only
            cases checkCondRelation st.facts _ _ _ _ _ _ ea2 eb2 with
            | none => simp only [checkBrSplitArmP_eq F G plan findP hfp]
            | some b => cases b <;> simp only [checkEdgeP_eq F G plan findP hfp]
  · cases ovfFromFacts st.facts _ _ _ with
    | none => simp only [checkEdgeP_eq F G plan findP hfp]
    | some b => cases b <;> exact checkEdgeP_eq F G plan findP hfp ..
  · cases evalTgtArg st.tgtEnv _ with
    | none => rfl
    | some ea2 =>
        cases evalTgtArg st.tgtEnv _ with
        | none => rfl
        | some eb2 =>
            dsimp only
            simp only [checkEdgeP_eq F G plan findP hfp]
  · simp only [checkTailSelfP_eq F G plan findP hfp]

private def checkCallsAndTermP (valOff : VReg) (F G : Func)
    (findP : Label → Label → Option BlockPlan) (sums : Array (Option CallSummary))
    (self : Option FunId) (L L' : Label) (t1 t2 : Term)
    (st : SegState) : List CallSplit → List CallSplit → List BlockInv → Bool
  | [], [], [] => checkTermP F G findP L L' st t1 t2 self
  | c1 :: rest1, c2 :: rest2, inv :: invs =>
      c1.fn == c2.fn &&
      c1.rs.length == c2.rs.length &&
      checkArgsEquiv st c1.args c2.args &&
      checkAfterCall sums st c1.fn c1.args c1.rs c2.rs inv &&
      match checkSeg valOff inv c1.after c2.after with
      | none => false
      | some st' => checkCallsAndTermP valOff F G findP sums self L L' t1 t2 st' rest1 rest2 invs
  | _, _, _ => false

private theorem checkCallsAndTermP_eq (valOff : VReg) (F G : Func) (plan : FuncPlan)
    (findP : Label → Label → Option BlockPlan) (hfp : ∀ s t, findP s t = plan.findPlan s t)
    (sums : Array (Option CallSummary)) (self : Option FunId) (L L' : Label) (t1 t2 : Term) :
    ∀ (st : SegState) (cs1 cs2 : List CallSplit) (invs : List BlockInv),
      checkCallsAndTermP valOff F G findP sums self L L' t1 t2 st cs1 cs2 invs =
        checkCallsAndTermAt valOff F G plan sums self L L' t1 t2 st cs1 cs2 invs
  | st, [], [], [] => checkTermP_eq F G plan findP hfp L L' st t1 t2 self
  | st, c1 :: r1, c2 :: r2, inv :: invs => by
      simp only [checkCallsAndTermP, checkCallsAndTermAt]
      cases checkSeg valOff inv c1.after c2.after with
      | none => rfl
      | some st' =>
          simp only [checkCallsAndTermP_eq valOff F G plan findP hfp sums self L L' t1 t2 st' r1 r2 invs]
  | _, [], [], _ :: _ | _, [], _ :: _, _ | _, _ :: _, [], _ | _, _ :: _, _ :: _, [] => rfl

private def checkBlockP (valOff : VReg) (F G : Func)
    (findP : Label → Label → Option BlockPlan) (L : Label) (bp : BlockPlan)
    (sums : Array (Option CallSummary) := #[]) (self : Option FunId := none) : Bool :=
  match F.blocks[L]?, G.blocks[bp.target]? with
  | some b1, some b2 =>
      bp.entryInv.isMemFree &&
      let (seg1, calls1) := splitByCalls b1.body.toList
      let (seg2, calls2) := splitByCalls b2.body.toList
      match checkSeg valOff bp.entryInv seg1 seg2 with
      | none => false
      | some st =>
          checkCallsAndTermP valOff F G findP sums self L bp.target b1.term b2.term st calls1 calls2 bp.afterCalls
  | _, _ => false

private theorem checkBlockP_eq (valOff : VReg) (F G : Func) (plan : FuncPlan)
    (findP : Label → Label → Option BlockPlan) (hfp : ∀ s t, findP s t = plan.findPlan s t)
    (L : Label) (bp : BlockPlan) (sums : Array (Option CallSummary)) (self : Option FunId) :
    checkBlockP valOff F G findP L bp sums self =
      checkBlockAt valOff F G plan L bp sums self := by
  unfold checkBlockP checkBlockAt
  cases F.blocks[L]? with
  | none => rfl
  | some b1 =>
      cases G.blocks[bp.target]? with
      | none => rfl
      | some b2 =>
          dsimp only
          cases checkSeg valOff bp.entryInv (splitByCalls b1.body.toList).1 (splitByCalls b2.body.toList).1 with
          | none => rfl
          | some st =>
              simp only [checkCallsAndTermP_eq valOff F G plan findP hfp]

/-- Fast `@[csimp]` twin of `checkFuncWithPlan`: indexes `plan.extra` by source label once
so edge lookups stay $O(\log B)$ instead of $O(|\text{plan.extra}|)$ on functions with many
cloned/versioned blocks. -/
def checkFuncWithPlanFast (F G : Func) (plan : FuncPlan)
    (sums : Array (Option CallSummary) := #[]) (self : Option FunId := none) : Bool :=
  if plan.extra.isEmpty then checkFuncWithPlan F G plan sums self
  else
    let valOff := funcRegBound F
    let extraIdx := indexPlanExtra plan.extra
    let findP := findPlanIndexed plan extraIdx
    G.params == F.params &&
    G.results == F.results &&
    G.conv == F.conv &&
    plan.blocks.size == F.blocks.size &&
    (match F.blocks[0]?, G.blocks[0]?, plan.blocks[0]? with
     | some fb0, some gb0, some (some bp0) =>
         fb0.params.isEmpty && gb0.params.isEmpty &&
         bp0.target == 0 && checkEntryInv F.params bp0.entryInv
     | _, _, _ => false) &&
    ((List.range F.blocks.size).all fun L =>
      match plan.blocks[L]? with
      | some (some bp) => checkBlockP valOff F G findP L bp sums self
      | some none => true
      | none => false) &&
    plan.extra.all fun (L, bp) => checkBlockP valOff F G findP L bp sums self

@[csimp] theorem checkFuncWithPlan_eq_fast : @checkFuncWithPlan = @checkFuncWithPlanFast := by
  funext F G plan sums self
  unfold checkFuncWithPlanFast
  split
  · rfl
  · unfold checkFuncWithPlan
    dsimp only
    have hfp : ∀ s t, findPlanIndexed plan (indexPlanExtra plan.extra) s t = plan.findPlan s t :=
      findPlanIndexed_eq plan
    have hb : ∀ L bp,
        checkBlockP (funcRegBound F) F G (findPlanIndexed plan (indexPlanExtra plan.extra)) L bp sums self =
          checkBlockAt (funcRegBound F) F G plan L bp sums self :=
      fun L bp => checkBlockP_eq (funcRegBound F) F G plan _ hfp L bp sums self
    simp only [hb]

/-! ## Call summaries (a unary check over the source program) -/

/-- Whether `inv` can be an entry of a summary fact plan: memory-free, with no target bindings
and no memory facts. -/
def BlockInv.isSumShape (inv : BlockInv) : Bool :=
  inv.isMemFree && inv.tgtOf.isEmpty && inv.memEq.isEmpty

/-- The source half of `checkSeg`: the symbolic state after the source segment `seg` from `inv`. -/
def srcSeg (valOff : VReg) (inv : BlockInv) (seg : List Stmt) : SegState :=
  (stepSrcList { SegState.ofInv inv with valOff } seg).withValFacts

/-- Check that the source edge `e`, taken from the symbolic source state `(srcEnv, srcDef)` under
`facts`, enters a block of `F` whose fact plan in `blocks` it entails. -/
def checkSumEdge (F : Func) (blocks : Array (Option SumBlock)) (srcEnv : Src.NatMap SymExpr)
    (srcDef : Src.NatSet) (facts : List PFact) (smem : SymMem) (memEq0 : List MemFact)
    (e : Edge) : Bool :=
  match F.blocks[e.target]?, blocks[e.target]? with
  | some fTgt, some (some sb) =>
      e.args.length == fTgt.params.length &&
      checkEntails
        (bindNatMap srcEnv fTgt.params (e.args.map fun a => (argToSym (srcLookup srcEnv) a).norm))
        (insertDefs srcDef fTgt.params) .leaf facts smem memEq0 sb.entry
  | _, _ => false

/-- Check terminator `t` of a summarised function from the symbolic state `st`: returned values
are odd, a tail call goes to a summarised function with odd summary arguments, and every edge
the facts do not rule out entails the fact plan of its target. -/
def checkSumTerm (sums : Array (Option CallSummary)) (F : Func) (blocks : Array (Option SumBlock))
    (st : SegState) : Term → Bool
  | .ret as => as.all (argOddIn st)
  | .tail g as => summaryArgsOdd sums st g as
  | .fail _ => true
  | .trap => true
  | .jump e => checkSumEdge F blocks st.srcEnv st.srcDef st.facts st.smem1 st.memEq0 e
  | .br c w a b tE fE =>
      let ea := (argToSym (srcLookup st.srcEnv) a).norm
      let eb := (argToSym (srcLookup st.srcEnv) b).norm
      match condFromFactsEx st.facts c w ea eb with
      | some true => checkSumEdge F blocks st.srcEnv st.srcDef st.facts st.smem1 st.memEq0 tE
      | some false => checkSumEdge F blocks st.srcEnv st.srcDef st.facts st.smem1 st.memEq0 fE
      | none =>
          checkSumEdge F blocks st.srcEnv st.srcDef (addFact st.facts c w ea eb true) st.smem1
            st.memEq0 tE &&
          checkSumEdge F blocks st.srcEnv st.srcDef (addFact st.facts c w ea eb false) st.smem1
            st.memEq0 fE
  | .brOvf o x a b ok ovf =>
      let ea := (argToSym (srcLookup st.srcEnv) a).norm
      let eb := (argToSym (srcLookup st.srcEnv) b).norm
      let srcEnv' := st.srcEnv.insert x (ovfToSym o ea eb)
      let srcDef' := st.srcDef.insert x
      match ovfFromFacts st.facts o ea eb with
      | some false => checkSumEdge F blocks srcEnv' srcDef' st.facts st.smem1 st.memEq0 ok
      | some true => checkSumEdge F blocks srcEnv' srcDef' st.facts st.smem1 st.memEq0 ovf
      | none =>
          checkSumEdge F blocks srcEnv' srcDef' st.facts st.smem1 st.memEq0 ok &&
          checkSumEdge F blocks srcEnv' srcDef' st.facts st.smem1 st.memEq0 ovf

/-- Check the call chain and terminator of a block of a summarised function from segment 0's
`st`, using a precomputed `valOff = funcRegBound F`. -/
def checkSumCallsAt (valOff : VReg) (sums : Array (Option CallSummary)) (F : Func) (blocks : Array (Option SumBlock))
    (t : Term) (st : SegState) : List CallSplit → List BlockInv → Bool
  | [], [] => checkSumTerm sums F blocks st t
  | c :: rest, inv :: invs =>
      inv.isSumShape &&
      checkAfterCall sums st c.fn c.args c.rs c.rs inv &&
      checkSumCallsAt valOff sums F blocks t (srcSeg valOff inv c.after) rest invs
  | _, _ => false

/-- Check the call chain and terminator of a block of a summarised function from segment 0's
`st`, with `invs` the planned facts after each call. -/
def checkSumCalls (sums : Array (Option CallSummary)) (F : Func) (blocks : Array (Option SumBlock))
    (t : Term) (st : SegState) : List CallSplit → List BlockInv → Bool
  | [], [] => checkSumTerm sums F blocks st t
  | c :: rest, inv :: invs =>
      inv.isSumShape &&
      checkAfterCall sums st c.fn c.args c.rs c.rs inv &&
      checkSumCalls sums F blocks t (srcSeg (funcRegBound F) inv c.after) rest invs
  | _, _ => false

theorem checkSumCallsAt_eq (sums : Array (Option CallSummary)) (F : Func) (blocks : Array (Option SumBlock))
    (t : Term) :
    ∀ (st : SegState) (cs : List CallSplit) (invs : List BlockInv),
      checkSumCallsAt (funcRegBound F) sums F blocks t st cs invs =
        checkSumCalls sums F blocks t st cs invs
  | _, [], [] => rfl
  | st, c :: rest, inv :: invs => by
      simp only [checkSumCallsAt, checkSumCalls, checkSumCallsAt_eq sums F blocks t _ rest invs]
  | _, [], _ :: _ | _, _ :: _, [] => rfl

/-- Check block `L` of a summarised function `F` against its fact plan `sb`, using a precomputed
`valOff = funcRegBound F`. -/
def checkSumBlockAt (valOff : VReg) (sums : Array (Option CallSummary)) (F : Func) (blocks : Array (Option SumBlock))
    (L : Label) (sb : SumBlock) : Bool :=
  match F.blocks[L]? with
  | some b =>
      sb.entry.isSumShape &&
      let (seg0, calls) := splitByCalls b.body.toList
      checkSumCallsAt valOff sums F blocks b.term (srcSeg valOff sb.entry seg0) calls sb.afterCalls
  | none => false

/-- Check block `L` of a summarised function `F` against its fact plan `sb`. -/
def checkSumBlock (sums : Array (Option CallSummary)) (F : Func) (blocks : Array (Option SumBlock))
    (L : Label) (sb : SumBlock) : Bool :=
  match F.blocks[L]? with
  | some b =>
      sb.entry.isSumShape &&
      let (seg0, calls) := splitByCalls b.body.toList
      checkSumCalls sums F blocks b.term (srcSeg (funcRegBound F) sb.entry seg0) calls sb.afterCalls
  | none => false

theorem checkSumBlockAt_eq (sums : Array (Option CallSummary)) (F : Func) (blocks : Array (Option SumBlock))
    (L : Label) (sb : SumBlock) :
    checkSumBlockAt (funcRegBound F) sums F blocks L sb =
      checkSumBlock sums F blocks L sb := by
  unfold checkSumBlockAt checkSumBlock
  cases F.blocks[L]? with
  | none => rfl
  | some b =>
      dsimp only
      simp only [checkSumCallsAt_eq]

/-- Whether no block parameter, statement or terminator of `F` defines a parameter of `F`: a
frame of `F` then keeps its parameters' entry values for its whole life. -/
def paramsKept (F : Func) : Bool :=
  F.blocks.all fun b => b.defs.all fun x => !F.params.contains x

/-- Whether the entry fact plan `inv` follows from "the parameters at the indices `odd` are odd". -/
def sumEntryOk (params : List VReg) (odd : List Nat) (inv : BlockInv) : Bool :=
  inv.srcEq.isEmpty &&
  inv.srcDef.all params.contains &&
  inv.facts.all fun f =>
    odd.any fun i =>
      match params[i]? with
      | some x => f == oddFact (.reg x)
      | none => false

/-- Trusted check of the call summary `sums[fi]` of function `fi` of `p`, assuming the summaries
of `sums` at the calls and tail calls of `fi` (`checkSummaries` checks all of them together). -/
def checkSummary (p : Program) (sums : Array (Option CallSummary)) (fi : FunId) : Bool :=
  match p.funcs[fi]?, sums[fi]? with
  | some F, some (some s) =>
      let valOff := funcRegBound F
      noDupVRegs F.params &&
      paramsKept F &&
      (match F.blocks[0]?, s.blocks[0]? with
       | some _, some (some sb0) => sumEntryOk F.params s.odd sb0.entry
       | _, _ => false) &&
      (List.range F.blocks.size).all fun L =>
        match s.blocks[L]? with
        | some (some sb) => checkSumBlockAt valOff sums F s.blocks L sb
        | _ => true
  | _, _ => false

/-- Trusted check of every call summary of `sums` against `p`. -/
def checkSummaries (p : Program) (sums : Array (Option CallSummary)) : Bool :=
  (List.range sums.size).all fun g =>
    match sums[g]? with
    | some (some _) => checkSummary p sums g
    | _ => true

/-- Trusted validator for a whole program pair `(p, q)` given `plan`. -/
def checkProgramWithPlan (p q : Program) (plan : ProgPlan) : Bool :=
  q.main == p.main &&
  q.funcs.size == p.funcs.size &&
  plan.funcs.size == p.funcs.size &&
  checkSummaries p plan.sums &&
  (List.range p.funcs.size).all fun fi =>
    match p.funcs[fi]?, q.funcs[fi]?, plan.funcs[fi]? with
    | some F, some G, some none => F == G
    | some F, some G, some (some fplan) => checkFuncWithPlan F G fplan plan.sums (some fi)
    | _, _, _ => false

/-! ## Untrusted plan inference (outside the TCB) -/

/-- Whether block `L` of `F` has any back-edge predecessor (`p ≥ L` with `L ∈ succs p`). -/
private def hasBackPred (F : Func) (L : Label) : Bool :=
  (List.range F.blocks.size).any fun p =>
    decide (L ≤ p) && (match F.blocks[p]? with | some b => b.term.succs.contains L | none => false)

/-- Follow pure preheader / hoisted-guard blocks in `G` from `start` until reaching a block
with a back-edge predecessor (or stop if not a pure preheader). -/
private def skipPreheader (G : Func) (needBack : Bool) : Nat → Label → Label
  | 0, l => l
  | fuel + 1, l =>
      if !needBack || hasBackPred G l then l
      else match G.blocks[l]? with
      | some b =>
          if b.body.any (fun | .store .. | .call .. => true | _ => false) then l
          else match b.term with
          | .jump e => if e.target > l then skipPreheader G needBack fuel e.target else l
          | .br _ _ _ _ t f =>
              if isFailEdge G f && t.target > l then skipPreheader G needBack fuel t.target
              else if isFailEdge G t && f.target > l then skipPreheader G needBack fuel f.target
              else l
          | _ => l
      | none => l

/-! ### Pure hashing, trie unions, and $O(B + E)$ dominators for untrusted plan inference -/

private def hMixC (a b : UInt64) : UInt64 :=
  ((a ^^^ b) + 0x9e3779b97f4a7c15) * 0xbf58476d1ce4e5b9

private def hashWidthC : Width → UInt64
  | .w8 => 1 | .w16 => 2 | .w32 => 3 | .w64 => 4

private def hashExtC : Ext → UInt64
  | .zero => 1 | .sign => 2

private def hashBinOpC : BinOp → UInt64
  | .add => 1 | .sub => 2 | .and => 3 | .or => 4 | .xor => 5 | .mul => 6
  | .shl => 7 | .shr => 8 | .sar => 9 | .rol => 10 | .ror => 11 | .udiv => 12 | .urem => 13

private def hashCondC : Cond → UInt64
  | .eq => 1 | .ne => 2 | .ult => 3 | .ule => 4 | .ugt => 5 | .uge => 6
  | .slt => 7 | .sle => 8 | .sgt => 9 | .sge => 10 | .tz => 11 | .tnz => 12

private def hashSymC : SymExpr → UInt64
  | .reg x => hMixC 1 (UInt64.ofNat x)
  | .imm w => hMixC 2 w
  | .ctx => 0x243f6a8885a308d3
  | .bin o w a b =>
      hMixC (hMixC (hMixC 3 (hashBinOpC o ||| (hashWidthC w <<< 8))) (hashSymC a)) (hashSymC b)
  | .select c w a b t f =>
      hMixC (hMixC (hMixC (hMixC (hMixC 4 (hashCondC c ||| (hashWidthC w <<< 8)))
        (hashSymC a)) (hashSymC b)) (hashSymC t)) (hashSymC f)
  | .test c w a b =>
      hMixC (hMixC (hMixC 5 (hashCondC c ||| (hashWidthC w <<< 8))) (hashSymC a)) (hashSymC b)
  | .bsr64 a => hMixC 6 (hashSymC a)
  | .mulHi a b => hMixC (hMixC 7 (hashSymC a)) (hashSymC b)
  | .divQ hi lo d => hMixC (hMixC (hMixC 8 (hashSymC hi)) (hashSymC lo)) (hashSymC d)
  | .divR hi lo d => hMixC (hMixC (hMixC 9 (hashSymC hi)) (hashSymC lo)) (hashSymC d)
  | .addCLo a b c => hMixC (hMixC (hMixC 10 (hashSymC a)) (hashSymC b)) (hashSymC c)
  | .addCHi a b c => hMixC (hMixC (hMixC 11 (hashSymC a)) (hashSymC b)) (hashSymC c)
  | .subBLo a b c => hMixC (hMixC (hMixC 12 (hashSymC a)) (hashSymC b)) (hashSymC c)
  | .subBHi a b c => hMixC (hMixC (hMixC 13 (hashSymC a)) (hashSymC b)) (hashSymC c)
  | .load snap w e addr =>
      hMixC (hMixC (hMixC 14 (UInt64.ofNat snap)) (hashWidthC w ||| (hashExtC e <<< 8))) (hashSymC addr)

private def symBucketC (e : SymExpr) : Nat :=
  let h := hashSymC e
  ((h ^^^ (h >>> 32)) &&& 0xffff).toNat

private def symPairBucketC (a b : SymExpr) : Nat :=
  let h := hMixC (hashSymC a) (hashSymC b)
  ((h ^^^ (h >>> 32)) &&& 0xffff).toNat

private def factBucketC (f : PFact) : Nat :=
  let tag := hashCondC f.cond ||| (hashWidthC f.width <<< 8) ||| (if f.result then 0x10000 else 0)
  let h := hMixC (hMixC tag (hashSymC f.lhs)) (hashSymC f.rhs)
  ((h ^^^ (h >>> 32)) &&& 0xffff).toNat

/-- Hashed lookup table preserving the exact first-match order of `pairs`. -/
private def mkSymLookup (pairs : List (SymExpr × VReg)) : Src.NatMap (List (SymExpr × VReg)) :=
  pairs.reverse.foldl (init := .leaf) fun m (e, r) =>
    let k := symBucketC e
    m.insert k ((e, r) :: m.getD k [])

private def lookupSym (m : Src.NatMap (List (SymExpr × VReg))) (e : SymExpr) : Option VReg :=
  match m.get? (symBucketC e) with
  | some xs => (xs.find? fun (se, _) => se == e).map (·.2)
  | none => none

private def mkSymSet (es : List SymExpr) : Src.NatMap (List SymExpr) :=
  es.foldl (init := .leaf) fun m e =>
    let k := symBucketC e
    let bkt := m.getD k []
    if bkt.contains e then m else m.insert k (e :: bkt)

private def hasSym (m : Src.NatMap (List SymExpr)) (e : SymExpr) : Bool :=
  match m.get? (symBucketC e) with
  | some xs => xs.contains e
  | none => false

private def mkFactSet (fs : List PFact) : Src.NatMap (List PFact) :=
  fs.foldl (init := .leaf) fun m f =>
    let k := factBucketC f
    let bkt := m.getD k []
    if bkt.contains f then m else m.insert k (f :: bkt)

private def hasFact (m : Src.NatMap (List PFact)) (f : PFact) : Bool :=
  match m.get? (factBucketC f) with
  | some xs => xs.contains f
  | none => false

/-- Group `xs` by `VReg` key preserving original order (head = first entry). -/
private def mkMultiMap (xs : List (VReg × SymExpr)) : Src.NatMap (List SymExpr) :=
  xs.reverse.foldl (init := .leaf) fun m (x, e) =>
    m.insert x (e :: m.getD x [])

/-- Lockstep trie union `dst ∪ (src \ defs)`, reporting whether `dst` grew with zero allocations
when unchanged. -/
private def natSetUnionDiff : Src.NatSet → Src.NatSet → Src.NatSet → Src.NatSet × Bool
  | _, .leaf, dst => (dst, false)
  | defs, .node sv sz so, dst =>
      let (dv, dz, do_) := defs.parts
      let (tv, tz, to_) := dst.parts
      let (v', chV) := match sv, dv, tv with
        | some (), none, none => (some (), true)
        | _, _, _ => (tv, false)
      let (z', chZ) := natSetUnionDiff dz sz tz
      let (o', chO) := natSetUnionDiff do_ so to_
      if !chV && !chZ && !chO then (dst, false)
      else (.node v' z' o', true)

/-- Lockstep trie union `dst ∪ src`. -/
private def natSetUnion (src dst : Src.NatSet) : Src.NatSet :=
  (natSetUnionDiff .leaf src dst).1

/-- $O(1)$-best-case check whether a `Src.NatSet` holds no keys (without materializing `.toList`). -/
private def natSetIsEmpty : Src.NatSet → Bool
  | .leaf => true
  | .node (some ()) _ _ => false
  | .node none z o => natSetIsEmpty z && natSetIsEmpty o

/-- Fast $O(B + E)$ dominator structure (Cooper–Harvey–Kennedy + Euler `tin`/`tout`, zero
bignum bitsets) used exclusively by untrusted plan inference. -/
private structure FastDom where
  n : Nat
  rpo : Array Label
  rpoIdx : Array (Option Nat)
  preds : Array (List Label)
  idoms : Array (Option Label)
  children : Array (List Label)
  tin : Array Nat
  tout : Array Nat

private def FastDom.compute (F : Func) : FastDom :=
  let n := F.blocks.size
  if n == 0 then
    { n := 0, rpo := #[], rpoIdx := #[], preds := #[], idoms := #[], children := #[],
      tin := #[], tout := #[] }
  else
    let rpo := F.rpo
    let rpoIdx : Array (Option Nat) :=
      (List.range rpo.size).foldl (init := Array.replicate n none) fun acc i =>
        let b := rpo[i]!
        if b < n then acc.set! b (some i) else acc
    let preds := F.preds
    let rec intersect (fuel : Nat) (idoms : Array (Option Label)) (b1 b2 : Label) : Label :=
      match fuel with
      | 0 => 0
      | fuel' + 1 =>
          if b1 == b2 then b1
          else
            let i1 := (rpoIdx[b1]!).getD 0
            let i2 := (rpoIdx[b2]!).getD 0
            if i1 > i2 then
              match idoms[b1]! with
              | some p => if p == b1 then b1 else intersect fuel' idoms p b2
              | none => b2
            else
              match idoms[b2]! with
              | some p => if p == b2 then b2 else intersect fuel' idoms b1 p
              | none => b1
    let pass (idoms : Array (Option Label)) : Array (Option Label) × Bool :=
      rpo.foldl (init := (idoms, false)) fun (cur, ch) b =>
        if b == 0 then (cur, ch)
        else
          let newIdom? : Option Label :=
            (preds[b]!).foldl (init := none) fun acc p =>
              if p < n && (cur[p]!).isSome then
                match acc with
                | none => some p
                | some d => some (intersect (2 * n + 2) cur d p)
              else acc
          match newIdom? with
          | none => (cur, ch)
          | some d =>
              if cur[b]! == some d then (cur, ch)
              else (cur.set! b (some d), true)
    let rec fix (fuel : Nat) (idoms : Array (Option Label)) : Array (Option Label) :=
      match fuel with
      | 0 => idoms
      | fuel' + 1 =>
          let (next, ch) := pass idoms
          if !ch then next else fix fuel' next
    let idoms0 := (Array.replicate n (none : Option Label)).set! 0 (some 0)
    let idoms := (fix (n * n + 2) idoms0).set! 0 none
    let children := ((List.range n).foldl (init := Array.replicate n ([] : List Label)) fun ch b =>
      match idoms[b]? with
      | some (some p) => if p < ch.size then ch.modify p (b :: ·) else ch
      | _ => ch).map List.reverse
    let rec dfs (fuel : Nat) (stack : List (Sum Label Label)) (clk : Nat)
        (tin tout : Array Nat) : Array Nat × Array Nat :=
      match fuel, stack with
      | 0, _ | _, [] => (tin, tout)
      | fuel' + 1, .inl b :: rest =>
          let tin' := tin.set! b clk
          let kids := (children[b]!).map Sum.inl
          dfs fuel' (kids ++ (.inr b :: rest)) (clk + 1) tin' tout
      | fuel' + 1, .inr b :: rest =>
          dfs fuel' rest (clk + 1) tin (tout.set! b clk)
    let (tin, tout) := dfs (2 * n + 2) [.inl 0] 1 (Array.replicate n 0) (Array.replicate n 0)
    { n, rpo, rpoIdx, preds, idoms, children, tin, tout }

private def FastDom.dominates (di : FastDom) (d b : Label) : Bool :=
  if h1 : d < di.tin.size then
    if h2 : b < di.tin.size then
      let td := di.tin[d]
      td > 0 && td ≤ di.tin[b] && di.tout[b]! ≤ di.tout[d]!
    else false
  else false

private def FastDom.loopHeaderSet (di : FastDom) : Src.NatSet :=
  (List.range di.n).foldl (init := .leaf) fun s b =>
    if (di.preds[b]?.getD []).any (fun p => di.dominates b p) then s.insert b else s

/-- Loop-nesting depth (number of dominating blocks in `hdrs`) for every block, in one $O(B)$
dominator-tree DFS. -/
private def FastDom.loopDepths (di : FastDom) (hdrs : Src.NatSet) : Array Nat :=
  if di.n == 0 then #[]
  else
    let rec go : Nat → List (Label × Nat) → Array Nat → Array Nat
      | 0, _, acc => acc
      | _, [], acc => acc
      | fuel + 1, (b, d) :: rest, acc =>
          let d' := if hdrs.contains b then d + 1 else d
          let acc' := if b < acc.size then acc.set! b d' else acc
          let kids := (di.children[b]?.getD []).map (·, d')
          go fuel (kids ++ rest) acc'
    go (di.n + 2) [(0, 0)] (Array.replicate di.n 0)

/-- Intersect two `BlockInv`s conservatively at a control-flow merge point, retaining target
bindings and facts over the common `srcDef` that hold in both incoming invariants modulo their
respective `srcEq` equalities. -/
private def meetInv (a b : BlockInv) : BlockInv :=
  if a == b && a.srcEq.isEmpty && a.facts.length ≤ 64 then a
  else
  let bDef := Src.NatSet.ofList b.srcDef
  let srcDef := a.srcDef.filter bDef.contains
  let defSet := Src.NatSet.ofList srcDef
  let regSubMap (eqs : List (VReg × SymExpr)) : Src.NatMap SymExpr :=
    Src.NatMap.ofList (eqs.filterMap fun (x, e) =>
      match e.norm with
      | .reg z => some (x, .reg z)
      | _ => none)
  let subAMap := regSubMap a.srcEq
  let subBMap := regSubMap b.srcEq
  let hasSubA := !(subAMap == .leaf)
  let hasSubB := !(subBMap == .leaf)
  let subA : VReg → SymExpr := srcLookup subAMap
  let subB : VReg → SymExpr := srcLookup subBMap
  let normFact (sub : VReg → SymExpr) (f : PFact) : PFact :=
    { f with lhs := (f.lhs.subst sub).norm, rhs := (f.rhs.subst sub).norm }
  let normFactPure (f : PFact) : PFact :=
    { f with lhs := f.lhs.norm, rhs := f.rhs.norm }
  let factsA := a.facts.map (if hasSubA then normFact subA else normFactPure)
  let factsB := b.facts.map (if hasSubB then normFact subB else normFactPure)
  let srcEq : List (VReg × SymExpr) :=
    if a.srcEq.isEmpty && b.srcEq.isEmpty then []
    else
      let aSrcEqMulti := mkMultiMap a.srcEq
      let bSrcEqMulti := mkMultiMap b.srcEq
      let srcEqFromA := a.srcEq.filter fun (x, e) =>
        let bVals := bSrcEqMulti.getD x []
        bVals.contains e ||
        (defSet.contains x && e.isTotal && e.isMemFree && !e.vars.contains x && e.vars.all defSet.contains &&
          ((subB x).norm == (if hasSubB then (e.subst subB).norm else e.norm) ||
           match bVals with
           | eb :: _ => (if hasSubB then (e.subst subB).norm else e.norm) == (if hasSubB then (eb.subst subB).norm else eb.norm)
           | [] => false))
      let srcEqFromASet := Src.NatSet.ofList (srcEqFromA.map (·.1))
      let srcEqFromB := b.srcEq.filter fun (x, eb) =>
        !srcEqFromASet.contains x &&
        defSet.contains x && eb.isTotal && eb.isMemFree && !eb.vars.contains x && eb.vars.all defSet.contains &&
        ((subA x).norm == (if hasSubA then (eb.subst subA).norm else eb.norm) ||
         match aSrcEqMulti.getD x [] with
         | ea :: _ => (if hasSubA then (eb.subst subA).norm else eb.norm) == (if hasSubA then (ea.subst subA).norm else ea.norm)
         | [] => false)
      let srcEqRaw := srcEqFromA ++ srcEqFromB
      let srcEqRawMulti := mkMultiMap srcEqRaw
      let srcEq1 := srcEqRaw.filter fun (x, e) =>
        match e with
        | .reg z => !(z < x && (srcEqRawMulti.getD z []).contains (.reg x))
        | _ => true
      let srcEq2 :=
        if srcEq1.length ≤ 1 then srcEq1
        else
          let m := Src.NatMap.ofList (srcEq1.map fun (x, e) => (x, e.norm))
          srcEq1.map fun (x, e) =>
            let e' := (e.subst (srcLookup m)).norm
            if e'.fitsSize 16 && e'.isTotal && e'.isMemFree && !e'.vars.contains x && e'.vars.all defSet.contains then (x, e') else (x, e)
      -- Two registers both sides state equal, each through its own equation, lose both equations when
      -- the sides state them differently (an outer value in one, a loop-header parameter in the
      -- other). Their equality still holds on both sides: keep it as an alias to the smallest such
      -- register that keeps no equation, so the name survives into later invariants.
      let valOf (eqMulti : Src.NatMap (List SymExpr)) (hasSub : Bool) (sub : VReg → SymExpr) (v : VReg) : SymExpr :=
        match eqMulti.getD v [] with
        | e :: _ => if hasSub then (e.subst sub).norm else e.norm
        | [] => if hasSub then (sub v).norm else .reg v
      let srcEqKeySet := Src.NatSet.ofList (srcEq2.map (·.1))
      let bare := srcDef.filter fun v => !srcEqKeySet.contains v
      let vals := bare.map fun v => (v, valOf aSrcEqMulti hasSubA subA v, valOf bSrcEqMulti hasSubB subB v)
      let minRepMap : Src.NatMap (List (SymExpr × SymExpr × VReg)) :=
        vals.foldl (init := .leaf) fun m (z, az, bz) =>
          let k := symPairBucketC az bz
          let rec ins : List (SymExpr × SymExpr × VReg) → List (SymExpr × SymExpr × VReg)
            | [] => [(az, bz, z)]
            | (a', b', z') :: rest =>
                if a' == az && b' == bz then (a', b', min z z') :: rest
                else (a', b', z') :: ins rest
          m.insert k (ins (m.getD k []))
      let aliases := vals.filterMap fun (x, ax, bx) =>
        if ax == .reg x && bx == .reg x then none
        else
          match (minRepMap.getD (symPairBucketC ax bx) []).find? fun (az, bz, _) => az == ax && bz == bx with
          | some (_, _, z) => if z < x then some (x, SymExpr.reg z) else none
          | none => none
      if aliases.isEmpty then srcEq2
      else
        let aliasedSet := Src.NatSet.ofList (aliases.map (·.1))
        srcEq2 ++ aliases.filter fun (_, e) => match e with
          | .reg z => !aliasedSet.contains z
          | _ => true
  let aTgtMulti := mkMultiMap a.tgtOf
  let bTgtMulti := mkMultiMap b.tgtOf
  let tgtFromA := a.tgtOf.filter fun (y, e) =>
    let bVals := bTgtMulti.getD y []
    bVals.contains e ||
    (e.isTotal && e.isMemFree && e.vars.all defSet.contains &&
      match bVals with
      | eb :: _ => (if hasSubB then (e.subst subB).norm else e.norm) == (if hasSubB then (eb.subst subB).norm else eb.norm)
      | [] => false)
  let tgtFromASet := Src.NatSet.ofList (tgtFromA.map (·.1))
  let tgtFromB := b.tgtOf.filter fun (y, eb) =>
    !tgtFromASet.contains y &&
    eb.isTotal && eb.isMemFree && eb.vars.all defSet.contains &&
    match aTgtMulti.getD y [] with
    | ea :: _ => (if hasSubA then (eb.subst subA).norm else eb.norm) == (if hasSubA then (ea.subst subA).norm else ea.norm)
    | [] => false
  let tgtOf := tgtFromA ++ tgtFromB
  let facts : List PFact :=
    if a.facts.isEmpty && b.facts.isEmpty then []
    else
      let valSub (eqs : List (VReg × SymExpr)) : VReg → SymExpr :=
        if eqs.isEmpty then SymExpr.reg
        else srcLookup (Src.NatMap.ofList (eqs.filterMap fun (x, e) =>
          match e.norm with
          | .reg z => some (x, .reg z)
          | .imm k => some (x, .imm k)
          | _ => none))
      let vsubA := valSub a.srcEq
      let vsubB := valSub b.srcEq
      let collectFactVars (fs : List PFact) : Src.NatSet :=
        fs.foldl (init := .leaf) fun s f =>
          insertDefs (insertDefs s f.lhs.vars) f.rhs.vars
      let aFactVars := collectFactVars a.facts
      let bFactVars := collectFactVars b.facts
      let factImpliedBy (otherFacts : List PFact) (otherVars : Src.NatSet) (vsub : VReg → SymExpr) (f : PFact) : Bool :=
        match f.cond, f.width, f.lhs, f.rhs, f.result with
        | .ule, .w64, .reg x, .imm hi, true =>
            let vx := vsub x
            match vx with
            | .imm k => decide (k.toNat ≤ hi.toNat)
            | .reg r =>
                if !otherVars.contains r then decide (2 ^ 64 - 1 ≤ hi.toNat)
                else
                  let rx := rangeOf otherFacts vx
                  rx.lo ≤ rx.hi && rx.hi ≤ hi.toNat
            | _ =>
                let rx := rangeOf otherFacts vx
                rx.lo ≤ rx.hi && rx.hi ≤ hi.toNat
        | _, _, _, _, _ => false
      let validFact (f : PFact) : Bool :=
        f.lhs.isTotal && f.rhs.isTotal && f.lhs.isMemFree && f.rhs.isMemFree &&
        f.lhs.vars.all defSet.contains && f.rhs.vars.all defSet.contains
      let bFactSet := mkFactSet b.facts
      let factsASet := mkFactSet factsA
      let factsBSet := mkFactSet factsB
      let factsFromA := a.facts.filter fun f =>
        hasFact bFactSet f ||
        (validFact f && (hasFact factsBSet (if hasSubB then normFact subB f else normFactPure f) || factImpliedBy b.facts bFactVars vsubB f))
      let factsFromASet := mkFactSet factsFromA
      let factsFromB := b.facts.filter fun f =>
        !hasFact factsFromASet f && validFact f &&
        (hasFact factsASet (if hasSubA then normFact subA f else normFactPure f) || factImpliedBy a.facts aFactVars vsubA f)
      (factsFromA ++ factsFromB).take 64
  let memEq := if a.memEq.isEmpty || b.memEq.isEmpty then [] else a.memEq.filter (fun m => b.memEq.contains m)
  { srcDef, tgtOf, srcEq, facts, memEq }

/-- O(L) deduplication keeping the last occurrence in original order (exact twin of `dedupList`). -/
private def dedupVRegs (xs : List VReg) : List VReg :=
  (xs.foldr (init := ((.leaf : Src.NatSet), ([] : List VReg))) fun x (seen, acc) =>
    if seen.contains x then (seen, acc) else (Src.NatSet.insert seen x, x :: acc)).2

/-- O(L) bucketed deduplication for `List PFact` keeping the last occurrence in original order. -/
private def dedupFacts (xs : List PFact) : List PFact :=
  (xs.foldr (init := ((.leaf : Src.NatMap (List PFact)), ([] : List PFact))) fun f (seen, acc) =>
    let k := factBucketC f
    let cur := seen.getD k []
    if cur.contains f then (seen, acc) else (seen.insert k (f :: cur), f :: acc)).2

/-- O(L) bucketed deduplication for `List MemFact` keeping the last occurrence in original order. -/
private def dedupMemFacts (xs : List MemFact) : List MemFact :=
  (xs.foldr (init := ((.leaf : Src.NatMap (List MemFact)), ([] : List MemFact))) fun m (seen, acc) =>
    let k := symPairBucketC m.addr m.val
    let cur := seen.getD k []
    if cur.contains m then (seen, acc) else (seen.insert k (m :: cur), m :: acc)).2

/-- Precomputed $O(|facts|)$ lookup index for `buildEdgeInv` and `buildAfterCallInv`:
eliminates repeated $O(|defList| \times |facts|)$ linear scans for `PFact.defOf?` and
`parityOf facts (.reg r)`. -/
private structure FactIdx where
  defByReg : Src.NatMap SymExpr := .leaf
  defByRhs : Src.NatMap (List (SymExpr × VReg)) := .leaf
  regParity : Src.NatMap Parity := .leaf
  deriving Inhabited

private def addAndRegOdd : SymExpr → Src.NatMap Parity → Src.NatMap Parity
  | .reg r, m => m.insert r .odd
  | .bin .and .w64 a b, m => addAndRegOdd b (addAndRegOdd a m)
  | _, m => m

private def addFactRegParities (f : PFact) (m : Src.NatMap Parity) : Src.NatMap Parity :=
  match (if f.result then f.cond else condNegate f.cond) with
  | .eq | .tz | .tnz =>
      let fromSide (side : SymExpr) (c : Cond) (k : Word) (m0 : Src.NatMap Parity) : Src.NatMap Parity :=
        let pDirect := parityFromCondImm f.width c k f.result
        match side with
        | .reg r => if pDirect != .unknown then m0.insert r pDirect else m0
        | .bin .and .w64 (.reg r) (.imm mask) =>
            if f.width == .w64 && (mask &&& 1 == 1) && (if f.result then c else condNegate c) == .eq then
              m0.insert r (if k &&& 1 == 0 then .even else .odd)
            else m0
        | .bin .and .w64 _ (.imm _) => m0
        | .bin .and .w64 _ _ =>
            if f.width == .w64 && k == 1 && (if f.result then c else condNegate c) == .tnz then
              addAndRegOdd side m0
            else m0
        | _ => m0
      match f.lhs, f.rhs with
      | l, .imm k => fromSide l f.cond k m
      | .imm k, r => fromSide r (condSwap f.cond) k m
      | _, _ => m
  | _ => m

private def buildFactIdx (facts : List PFact) : FactIdx :=
  if facts.isEmpty then {}
  else
    let (defByReg, defByRhs, regParity) :=
      facts.foldr
        (init := ((.leaf : Src.NatMap SymExpr), (.leaf : Src.NatMap (List (SymExpr × VReg))), (.leaf : Src.NatMap Parity)))
        fun f (byReg, byRhs, rPar) =>
          let rPar' := addFactRegParities f rPar
          match f.lhs with
          | .reg r =>
              match f.defOf? r with
              | some rhs =>
                  let rn := rhs.norm
                  let k := symBucketC rn
                  (byReg.insert r rhs, byRhs.insert k ((rn, r) :: byRhs.getD k []), rPar')
              | none => (byReg, byRhs, rPar')
          | _ => (byReg, byRhs, rPar')
    { defByReg, defByRhs, regParity }

private def fastParityOf (fidx : FactIdx) (facts : List PFact) : SymExpr → Parity
  | .reg r => fidx.regParity.getD r .unknown
  | e => parityOf facts e

/-- Compute the set of source registers guaranteed defined on entry to each loop-header block `L`
using precomputed `FastDom` (walking the immediate-dominator ancestor chain in $O(\text{depth})$
instead of bignum `F.dominators` and $O(B)$ scans). -/
private def entryDomDefsWith (F : Func) (domF : FastDom) (loopHdrsF : Src.NatSet) :
    Array (Option Src.NatSet) :=
  let n := F.blocks.size
  if natSetIsEmpty loopHdrsF then Array.replicate n none
  else
    let blockDefs : Array (List VReg) := F.blocks.map fun blk =>
      let stmtDefs := blk.body.toList.flatMap (·.defs)
      let termDefs := match blk.term with | .brOvf _ x .. => [x] | _ => []
      blk.params ++ stmtDefs ++ termDefs
    let rec walkAnc : Nat → Label → Src.NatSet → Src.NatSet
      | 0, _, acc => acc
      | fuel + 1, cur, acc =>
          match domF.idoms[cur]? with
          | some (some d) =>
              let acc' := (blockDefs[d]?.getD []).foldl (fun s x => Src.NatSet.insert s x) acc
              walkAnc fuel d acc'
          | _ => acc
    (List.range n).toArray.map fun L =>
      if !loopHdrsF.contains L then none
      else
        let init := Src.NatSet.ofList (F.params ++ (F.blocks[L]?.map (·.params)).getD [])
        some (walkAnc n L init)

/-- Compute the set of source registers guaranteed defined on entry to each loop-header block `L`
(i.e. `F.params`, `F.blocks[L].params`, and all registers defined in strict dominators of `L`). -/
private def entryDomDefs (F : Func) : Array (Option Src.NatSet) :=
  let domF := FastDom.compute F
  entryDomDefsWith F domF domF.loopHeaderSet

/-- Worklist-driven backward liveness dataflow on `F` using precomputed `rpo` and `preds` and
lockstep trie unions (`natSetUnionDiff`). -/
private def computeLiveInWith (F : Func) (rpo : Array Label) (preds : Array (List Label)) :
    Array Src.NatSet :=
  let n := F.blocks.size
  if n == 0 then #[]
  else
    let revOrder := rpo.toList.reverse
    let blkGenKill : Array (Src.NatSet × Src.NatSet) := (List.range n).toArray.map fun b =>
      match F.blocks[b]? with
      | none => (.leaf, .leaf)
      | some blk =>
          let defs : Src.NatSet := blk.params.foldl (fun s x => Src.NatSet.insert s x)
            (blk.body.foldl (fun s st => st.defs.foldl (fun s' x => Src.NatSet.insert s' x) s)
              (blk.term.defs.foldl (fun s x => Src.NatSet.insert s x) .leaf))
          let s0 : Src.NatSet := (blk.term.uses ++ blk.term.edgeUses).foldl (fun s x => Src.NatSet.insert s x) .leaf
          let s1 : Src.NatSet := blk.term.defs.foldl (fun s x => Src.NatMap.erase s x) s0
          let s2 : Src.NatSet := blk.body.foldr (init := s1) fun st acc =>
            let acc1 := st.defs.foldl (fun s x => Src.NatMap.erase s x) acc
            st.uses.foldl (fun s x => Src.NatSet.insert s x) acc1
          let s3 : Src.NatSet := blk.params.foldl (fun s x => Src.NatMap.erase s x) s2
          (s3, defs)
    let initLive : Array Src.NatSet := blkGenKill.map Prod.fst
    let initDirty : Array Bool := Array.replicate n true
    let pass (liveIn : Array Src.NatSet) (dirty : Array Bool) :
        Array Src.NatSet × Array Bool × Bool :=
      revOrder.foldl (init := (liveIn, Array.replicate n false, false)) fun (cur, dNext, ch) b =>
        if !(dirty[b]?.getD false || dNext[b]?.getD false) then (cur, dNext, ch)
        else
          let dNext0 := if b < dNext.size then dNext.set! b false else dNext
          match F.blocks[b]? with
          | none => (cur, dNext0, ch)
          | some blk =>
              let defs := blkGenKill[b]!.2
              let old := cur[b]!
              let (next, added) := blk.term.edges.foldl (init := (old, false)) fun (acc, c) e =>
                match cur[e.target]? with
                | none => (acc, c)
                | some succLive =>
                    let (acc', grew) := natSetUnionDiff defs succLive acc
                    (acc', c || grew)
              if added then
                let dNext1 := (preds[b]?.getD []).foldl (init := dNext0) fun dn p =>
                  if p < dn.size then dn.set! p true else dn
                (cur.set! b next, dNext1, true)
              else (cur, dNext0, ch)
    let rec fix : Nat → Array Src.NatSet → Array Bool → Array Src.NatSet
      | 0, cur, _ => cur
      | fuel + 1, cur, dirty =>
          let (cur', dNext, ch) := pass cur dirty
          if !ch then cur' else fix fuel cur' dNext
    fix (n + 2) initLive initDirty

/-- Backward liveness dataflow on `F`: returns `liveIn[b]` (registers live on entry to `b`,
excluding `b.params` which are defined at entry). 100% untrusted, total, structural fuel. -/
def computeLiveIn (F : Func) : Array Src.NatSet :=
  computeLiveInWith F F.rpo F.preds
/-- Variables live immediately after a `.call` whose remainder is `after`, `restCalls`, and `term`. -/
private def liveAfterCallSeg (liveOut : Src.NatSet) (term : Term)
    (after : List Stmt) (restCalls : List CallSplit) : Src.NatSet :=
  let s0 : Src.NatSet := (term.uses ++ term.edgeUses).foldl (fun s x => Src.NatSet.insert s x)
    (term.defs.foldl (fun s x => Src.NatMap.erase s x) liveOut)
  let walkSeg (stmts : List Stmt) (acc : Src.NatSet) : Src.NatSet :=
    stmts.foldr (init := acc) fun st s =>
      let s1 := st.defs.foldl (fun a x => Src.NatMap.erase a x) s
      st.uses.foldl (fun a x => Src.NatSet.insert a x) s1
  let s1 := restCalls.foldr (init := s0) fun c acc =>
    let a1 := walkSeg c.after acc
    let a2 := c.rs.foldl (fun s x => Src.NatMap.erase s x) a1
    (c.args.flatMap Arg.uses).foldl (fun s x => Src.NatSet.insert s x) a2
  walkSeg after s1

/-- Collect variables from `e` up to bounded AST depth `fuel` (preventing exponential blowup
on DAG-shared `.select` / ALU expression trees). -/
private def addVarsBounded : Nat → Src.NatSet → SymExpr → Src.NatSet
  | 0, s, _ => s
  | fuel + 1, s, e =>
      match e with
      | .reg x => s.insert x
      | .imm _ | .ctx => s
      | .bin _ _ a b | .mulHi a b => addVarsBounded fuel (addVarsBounded fuel s a) b
      | .test _ _ a b => addVarsBounded fuel (addVarsBounded fuel s a) b
      | .select _ _ a b t f =>
          addVarsBounded fuel (addVarsBounded fuel (addVarsBounded fuel (addVarsBounded fuel s a) b) t) f
      | .bsr64 a | .load _ _ _ a => addVarsBounded fuel s a
      | .divQ a b c | .divR a b c | .addCLo a b c | .addCHi a b c
      | .subBLo a b c | .subBHi a b c =>
          addVarsBounded fuel (addVarsBounded fuel (addVarsBounded fuel s a) b) c

/-- Collect variables referenced by `facts` and `memEq0` (must remain in `srcDef` even if unused
directly in the successor block). -/
private def factMemVarSet (facts : List PFact) (memEq0 : List MemFact) : Src.NatSet :=
  let s1 : Src.NatSet := facts.foldl (init := .leaf) fun s f =>
    addVarsBounded 6 (addVarsBounded 6 s f.lhs) f.rhs
  memEq0.foldl (init := s1) fun s mf =>
    addVarsBounded 6 (addVarsBounded 6 s mf.addr) mf.val

/-- Build a clean `BlockInv` from a post-edge symbolic state `(srcEnv, srcDef, tgtEnv, facts)`
for target block `L` (whose own `fTgt.params` were just bound), restricted to registers
dominating `L`'s entry (`domDef`) and live at `(L, L')` (plus variables referenced by carried
`facts`/`memEq0`) so dead temporaries do not bloat invariants on large functions. -/
private def buildEdgeInv (F : Func) (backPredsF : Src.NatSet) (domDefs : Array (Option Src.NatSet)) (hoistedTgt : Src.NatSet) (L : Label)
    (liveInFAt : Src.NatSet) (liveInGAt : Src.NatSet)
    (srcEnv : Src.NatMap SymExpr) (srcDef : Src.NatSet)
    (tgtEnv : Src.NatMap SymExpr) (facts : List PFact)
    (smem : SymMem) (memEq0 : List MemFact)
    (eArgsF : List Arg) (eArgsG : List Arg) (gParams : List VReg) : BlockInv :=
  let fParams := (F.blocks[L]?.map (·.params)).getD []
  let sArgs := eArgsF.map (fun a => (argToSym (srcLookup srcEnv) a).norm)
  let tArgs := eArgsG.filterMap (evalTgtArg tgtEnv)
  let srcEnv1 := bindNatMap srcEnv fParams sArgs
  let srcDefRaw := insertDefs srcDef fParams
  let liveF := insertDefs liveInFAt fParams
  let liveG := insertDefs liveInGAt gParams
  let tgtEnv1 := if tArgs.length == gParams.length then bindNatMap tgtEnv gParams tArgs else tgtEnv
  let fmVars0 := factMemVarSet facts memEq0
  let fmVars1 := smem.foldl (init := fmVars0) fun s wr =>
    addVarsBounded 6 (addVarsBounded 6 s wr.addr) wr.val
  let fmVars2 := tgtEnv1.toList.foldl (init := fmVars1) fun s (y, ty) =>
    if liveG.contains y then addVarsBounded 4 s ty else s
  let storeValNorms : List SymExpr :=
    if smem.isEmpty then [] else smem.map fun wr => wr.val
  let srcDefRawList : List VReg := srcDefRaw.toList.map Prod.fst
  let keepNonDom0 : Src.NatSet := memEq0.foldl (init := fmVars2) fun s mf =>
    addVarsBounded 4 (addVarsBounded 4 s mf.addr) mf.val
  let (extraVars, keepNonDom) := srcDefRawList.foldl (init := (fmVars2, keepNonDom0)) fun (ev, knd) x =>
    let sx := srcLookup srcEnv1 x
    let (ev1, knd1) := match sx with
      | .load 0 w .zero aExpr =>
          if memFactSurvivesEx facts smem w aExpr.norm then
            (addVarsBounded 6 (Src.NatSet.insert ev x) aExpr, Src.NatSet.insert knd x)
          else (ev, knd)
      | _ => (ev, knd)
    let ev2 := if !storeValNorms.isEmpty && storeValNorms.contains sx then Src.NatSet.insert ev1 x else ev1
    (ev2, knd1)
  let keepSrc (x : VReg) : Bool := liveF.contains x || liveG.contains x || extraVars.contains x
  let domDef? := domDefs[L]?.join
  let defListRaw : List VReg :=
    match domDef? with
    | some domDef => srcDefRawList.filter fun x => (domDef.contains x && keepSrc x) || keepNonDom.contains x
    | none => srcDefRawList.filter keepSrc
  let fidx := buildFactIdx facts
  let fParamSet := Src.NatSet.ofList fParams
  -- Order dominating non-params first, then dominating params, then non-dominating kept regs
  -- so `findSrcReg` always picks a canonical dominating register before any peeled-iter load!
  let isDom (x : VReg) : Bool := match domDef? with | some d => d.contains x | none => true
  let nonParams := (defListRaw.filter fun x => isDom x && !fParamSet.contains x).mergeSort (· ≤ ·)
  let onlyParams := (defListRaw.filter fun x => isDom x && fParamSet.contains x).mergeSort (· ≤ ·)
  let extraNonDom := (defListRaw.filter fun x => !isDom x).mergeSort (· ≤ ·)
  let defList : List VReg := nonParams ++ onlyParams ++ extraNonDom
  let srcDef1 := Src.NatSet.ofList defList
  -- Map normalized symbolic expression (including loaded values!) back to a canonical source register `x ∈ srcDef1`
  -- Precompute normalized symbolic expression for every `x ∈ defList` once ($O(V)$).
  let srcNormPairs : List (VReg × SymExpr) :=
    defList.map fun x => (x, (srcLookup srcEnv1 x).norm)
  let srcNormMap : Src.NatMap SymExpr := Src.NatMap.ofList srcNormPairs
  let srcNorm (x : VReg) : SymExpr :=
    match srcNormMap.get? x with
    | some e => e
    | none => (srcLookup srcEnv1 x).norm
  -- Map normalized symbolic expression (including loaded values!) back to a canonical source register `x ∈ srcDef1`
  let exprToSrcMap : Src.NatMap (List (SymExpr × VReg)) :=
    mkSymLookup (srcNormPairs.map fun (x, e) => (e, x))
  -- A target register renamed by a loop clone may hold a source register's value only up to
  -- `normFacts` (a mask the facts make redundant on one side); match it through the fact-normal form.
  let needNf := tgtEnv1.toList.any fun (y, _) => liveG.contains y && !srcDef1.contains y
  let exprToSrcNfMap : Src.NatMap (List (SymExpr × VReg)) :=
    if needNf then
      mkSymLookup (srcNormPairs.map fun (x, e) =>
        (match e with | .reg _ | .imm _ | .ctx => e | _ => e.normFacts facts, x))
    else .leaf
  let nfSrcReg (ty : SymExpr) : Option VReg :=
    if !needNf then none
    else
      let tn := ty.norm
      let tnf := match tn with | .reg _ | .imm _ | .ctx => tn | _ => tn.normFacts facts
      lookupSym exprToSrcNfMap tnf
  -- A register that still holds its own entry value (`srcEnv1[z] = .reg z`) is the canonical name
  -- of `.reg z`: prefer it to any alias `x` with `srcEnv1[x] = .reg z` (an invariant loop-header
  -- parameter, say).
  let isSelf (z : VReg) : Bool := srcDef1.contains z && srcNorm z == .reg z
  let findSrcReg (e : SymExpr) : Option VReg :=
    match e with
    | .reg z => if isSelf z then some z else lookupSym exprToSrcMap e
    | _ => lookupSym exprToSrcMap e
  let isFixed (x : VReg) : Bool :=
    srcDef1.contains x && (srcLookup srcEnv1 x) == .reg x &&
    findSrcReg (.reg x) == some x
  -- Helper: rewrite a symbolic expression (over old ρ₁⁰) into one over post-edge ρ₁
  let rec rewriteExpr : Nat → SymExpr → Option SymExpr
    | 0, _ => none
    | fuel + 1, e =>
        match e with
        | .imm w => some (.imm w)
        | .ctx => some .ctx
        | _ =>
          if e.isMemFree && e.vars.all isFixed then some e
          else match findSrcReg e with
          | some x => some (.reg x)
          | none =>
              match e with
              | .bin o w a b =>
                  if binOpIsTotal o || (match b with | .imm k => w.truncate k != 0 | _ => false) then do
                    let a' ← rewriteExpr fuel a
                    let b' ← rewriteExpr fuel b
                    some (mkBin o w a' b')
                  else none
              | .select c w a b t f => do
                  let a' ← rewriteExpr fuel a; let b' ← rewriteExpr fuel b
                  let t' ← rewriteExpr fuel t; let f' ← rewriteExpr fuel f
                  some (SymExpr.norm (.select c w a' b' t' f'))
              | .test c w a b => do
                  let a' ← rewriteExpr fuel a; let b' ← rewriteExpr fuel b
                  some (SymExpr.norm (.test c w a' b'))
              | .mulHi a b => do
                  let a' ← rewriteExpr fuel a; let b' ← rewriteExpr fuel b
                  some (SymExpr.norm (.mulHi a' b'))
              | .addCLo a b c => do
                  let a' ← rewriteExpr fuel a; let b' ← rewriteExpr fuel b; let c' ← rewriteExpr fuel c
                  some (SymExpr.norm (.addCLo a' b' c'))
              | .addCHi a b c => do
                  let a' ← rewriteExpr fuel a; let b' ← rewriteExpr fuel b; let c' ← rewriteExpr fuel c
                  some (SymExpr.norm (.addCHi a' b' c'))
              | .subBLo a b c => do
                  let a' ← rewriteExpr fuel a; let b' ← rewriteExpr fuel b; let c' ← rewriteExpr fuel c
                  some (SymExpr.norm (.subBLo a' b' c'))
              | .subBHi a b c => do
                  let a' ← rewriteExpr fuel a; let b' ← rewriteExpr fuel b; let c' ← rewriteExpr fuel c
                  some (SymExpr.norm (.subBHi a' b' c'))
              | _ => none
  -- Build `tgtOf`: precompute non-fixed even candidates once when any `y ∉ srcDef1` exists.
  let evenNonFixed : List (VReg × SymExpr) :=
    if !needNf then []
    else defList.filterMap fun x =>
      let rawX := srcLookup srcEnv1 x
      if !isFixed x && fastParityOf fidx facts rawX == .even then some (x, mkAdd64 rawX (.imm 1)) else none
  let paramPairs : List (VReg × VReg) :=
    if gParams.length == fParams.length then gParams.zip fParams else []
  let tgtOf := tgtEnv1.toList.filterMap fun (y, ty) =>
    if !liveG.contains y then none
    else
      let hoisted? : Option (VReg × SymExpr) :=
        if hoistedTgt.contains y && ty.isTotal && ty.isMemFree then
          if ty.vars.all isFixed then some (y, ty)
          else match rewriteExpr 6 ty with
            | some e => if e.isTotal && e.isMemFree && e.vars.all srcDef1.contains then some (y, e) else none
            | none => none
        else none
      if let some p := hoisted? then some p
      else if srcDef1.contains y && (srcLookup srcEnv1 y == ty || exprEquivFactsEx facts (srcLookup srcEnv1 y) ty) then
      some (y, SymExpr.reg y)
    else
      let paired? : Option SymExpr :=
        match paramPairs.find? (fun (gp, _) => gp == y) with
        | some (_, fp) =>
            if srcDef1.contains fp && exprEquivFactsEx facts (srcLookup srcEnv1 fp) ty then
              some (SymExpr.reg fp)
            else none
        | none =>
            if gParams.contains y then
              (fParams.find? fun fp =>
                srcDef1.contains fp && exprEquivFactsEx facts (srcLookup srcEnv1 fp) ty).map SymExpr.reg
            else none
      match paired? with
      | some e => some (y, e)
      | none =>
      let tagCancel? : Option VReg :=
        if srcDef1.contains y || evenNonFixed.isEmpty then none
        else (evenNonFixed.find? fun (_, sx1) => exprEquivFacts facts sx1 ty).map (·.1)
      match tagCancel? with
      | some x => some (y, mkAdd64 (.reg x) (.imm 1))
      | none =>
          let matchedReg? : Option VReg :=
            if domDef?.isNone then findSrcReg ty.norm else none
          match matchedReg?.orElse (fun _ => if srcDef1.contains y then none else nfSrcReg ty) with
          | some x => some (y, SymExpr.reg x)
          | none =>
              if ty.isTotal && ty.isMemFree && ty.vars.all isFixed then
                some (y, ty)
              else
                match rewriteExpr 6 ty with
                | some e => if e.isTotal && e.isMemFree && e.vars.all srcDef1.contains then some (y, e) else none
                | none => none
  -- Build `srcEq`: capture constants, copies, and invariant block params using a strict
  -- total order (live target regs before eliminated regs, then `nonParams` < `onlyParams`,
  -- then ascending VReg) so `srcEq` is 1-step flat, acyclic, and prefers surviving target regs!
  let ltOrder (a b : VReg) : Bool :=
    match (tgtEnv1.get? a).isSome, (tgtEnv1.get? b).isSome with
    | true, false => true
    | false, true => false
    | _, _ =>
        match fParamSet.contains a, fParamSet.contains b with
        | false, true => true
        | true, false => false
        | _, _ => a < b
  let orderedDefs := defList.mergeSort ltOrder
  let orderedNormMap : Src.NatMap (List (SymExpr × VReg)) :=
    mkSymLookup (orderedDefs.map fun x => (srcNorm x, x))
  let findRep (e : SymExpr) (x : VReg) : Option VReg :=
    if isSelf x && e == .reg x then none
    else match e with
      | .reg z =>
          if z != x && isSelf z then some z
          else match orderedNormMap.get? (symBucketC e) with
            | some xs => (xs.find? fun (se, x0) => se == e && ltOrder x0 x).map (·.2)
            | none => none
      | _ =>
          match orderedNormMap.get? (symBucketC e) with
          | some xs => (xs.find? fun (se, x0) => se == e && ltOrder x0 x).map (·.2)
          | none => none
  let tgtRegOfLive : List (SymExpr × VReg) :=
    defList.filterMap fun y =>
      if liveG.contains y && (tgtEnv1.get? y).isSome then some (srcNorm y, y) else none
  let tgtRegOfOther : List (SymExpr × VReg) :=
    defList.filterMap fun y =>
      if !liveG.contains y && (tgtEnv1.get? y).isSome then some (srcNorm y, y) else none
  let tgtRegMap : Src.NatMap (List (SymExpr × VReg)) :=
    mkSymLookup (tgtRegOfLive ++ tgtRegOfOther)
  let findTgtReg (e : SymExpr) : Option VReg := lookupSym tgtRegMap e
  let rec symSmall : Nat → SymExpr → Option Nat
    | 0, _ => none
    | b + 1, .imm _ | b + 1, .reg _ | b + 1, .ctx => some b
    | b + 1, .bin _ _ x y => symSmall b x >>= fun r => symSmall r y
    | b + 1, .test _ _ x y => symSmall b x >>= fun r => symSmall r y
    | b + 1, .select _ _ x y t f =>
        symSmall b x >>= fun r1 => symSmall r1 y >>= fun r2 => symSmall r2 t >>= fun r3 => symSmall r3 f
    | b + 1, .mulHi x y => symSmall b x >>= fun r => symSmall r y
    | _, _ => none
  let rec rewriteToTgt : Nat → SymExpr → Option SymExpr
    | 0, _ => none
    | fuel + 1, e =>
        match e with
        | .imm w => some (.imm w)
        | .ctx => some .ctx
        | _ =>
            match findTgtReg e with
            | some y => some (.reg y)
            | none =>
                match e with
                | .bin o w a b =>
                    if binOpIsTotal o || (match b with | .imm k => w.truncate k != 0 | _ => false) then do
                      let a' ← rewriteToTgt fuel a
                      let b' ← rewriteToTgt fuel b
                      some (mkBin o w a' b')
                    else none
                | .test c w a b => do
                    let a' ← rewriteToTgt fuel a
                    let b' ← rewriteToTgt fuel b
                    some (SymExpr.norm (.test c w a' b'))
                | .select c w a b t f => do
                    let a' ← rewriteToTgt fuel a
                    let b' ← rewriteToTgt fuel b
                    let t' ← rewriteToTgt fuel t
                    let f' ← rewriteToTgt fuel f
                    some (SymExpr.norm (.select c w a' b' t' f'))
                | _ => none
  let rewriteElim (x : VReg) (sx : SymExpr) : Option (VReg × SymExpr) :=
    if (tgtEnv1.get? x).isSome || (symSmall 16 sx).isNone then none
    else
      let tryOne (cand : SymExpr) : Option (VReg × SymExpr) :=
        match rewriteToTgt 4 cand with
        | some e' =>
            let en := e'.norm
            if (symSmall 10 en).isSome && en.isMemFree && en.isTotal &&
               en.vars.all (fun y => y != x && (tgtEnv1.get? y).isSome && srcDef1.contains y) &&
               exprEquivFactsEx facts sx (en.subst (srcLookup srcEnv1)) then
              some (x, en)
            else none
        | none => none
      (tryOne sx).orElse fun _ => tryOne (sx.normFacts facts)
  let findBaseRep (e : SymExpr) (x : VReg) : Option VReg :=
    match orderedNormMap.get? (symBucketC e) with
    | some xs => (xs.find? fun (se, x0) => se == e && x0 != x).map (·.2)
    | none => none
  let rewriteSmallBase (base : SymExpr) (x : VReg) : Option SymExpr :=
    match findBaseRep base x with
    | some x0 => some (.reg x0)
    | none =>
        match rewriteExpr 4 base with
        | some b' =>
            let bn := b'.norm
            if (symSmall 8 bn).isSome && bn.isTotal && bn.isMemFree &&
               !bn.vars.contains x && bn.vars.all srcDef1.contains then some bn
            else none
        | none => none
  let findDefFactRep (e : SymExpr) (x : VReg) : Option VReg :=
    match fidx.defByRhs.get? (symBucketC e) with
    | none => none
    | some xs =>
        xs.findSome? fun (rn, r) =>
          if rn == e && ltOrder r x && srcDef1.contains r &&
             exprEquivFactsEx facts e (srcLookup srcEnv1 r) then some r
          else none
  let findRepFacts (e : SymExpr) (x : VReg) : Option VReg :=
    match findRep e x with
    | some x0 => some x0
    | none =>
        if facts.isEmpty then none
        else
          match findDefFactRep e x with
          | some x0 => some x0
          | none =>
              let ef := e.normFacts facts
              if ef == e then none
              else match findRep ef x with
                | some x0 =>
                    if exprEquivFactsEx facts e (srcLookup srcEnv1 x0) then some x0 else none
                | none => findDefFactRep ef x
  let srcEq0 := defList.filterMap fun x =>
    let sx := srcNorm x
    match sx with
    | .imm k => some (x, SymExpr.imm k)
    | _ =>
        match findRepFacts sx x with
        | some x0 => some (x, SymExpr.reg x0)
        | none =>
            match sx with
            | .bin .add .w64 (.bin .shl .w64 base (.imm 1)) (.imm 1) =>
                match rewriteSmallBase base x with
                | some b' => some (x, SymExpr.bin .add .w64 (.bin .shl .w64 b' (.imm 1)) (.imm 1))
                | none =>
                    match findRep (.bin .shl .w64 base (.imm 1)) x with
                    | some x0 => some (x, SymExpr.bin .add .w64 (.reg x0) (.imm 1))
                    | none => rewriteElim x sx
            | .bin .add .w64 base (.imm k) =>
                match rewriteSmallBase base x with
                | some b' => some (x, SymExpr.bin .add .w64 b' (.imm k))
                | none => rewriteElim x sx
            | .bin .shl .w64 base (.imm k) =>
                match rewriteSmallBase base x with
                | some b' => some (x, SymExpr.bin .shl .w64 b' (.imm k))
                | none => rewriteElim x sx
            | .bin .shr .w64 base (.imm k) =>
                match rewriteSmallBase base x with
                | some b' => some (x, SymExpr.bin .shr .w64 b' (.imm k))
                | none =>
                    (rewriteElim x sx).orElse fun _ =>
                      match base with
                      | .select .. =>
                          match rewriteExpr 6 base with
                          | some b' =>
                              let bn := b'.norm
                              if bn.fitsSize 28 && bn.isTotal && bn.isMemFree &&
                                 bn.vars.all (fun v => ltOrder v x && srcDef1.contains v) &&
                                 exprEquivFactsEx facts sx ((SymExpr.bin .shr .w64 bn (.imm k)).subst (srcLookup srcEnv1)) then
                                some (x, SymExpr.bin .shr .w64 bn (.imm k))
                              else none
                          | none => none
                      | _ => none
            | .bin .or .w64 base (.imm k) =>
                match rewriteSmallBase base x with
                | some b' => some (x, SymExpr.bin .or .w64 b' (.imm k))
                | none => rewriteElim x sx
            | .bin .and .w64 base (.imm k) =>
                match rewriteSmallBase base x with
                | some b' => some (x, SymExpr.bin .and .w64 b' (.imm k))
                | none => rewriteElim x sx
            | .bin .sub .w64 a b =>
                match rewriteSmallBase a x, rewriteSmallBase b x with
                | some a', some b' => some (x, SymExpr.bin .sub .w64 a' b')
                | _, _ => rewriteElim x sx
            | .select c w a b t f =>
                (rewriteElim x sx).orElse fun _ =>
                  match rewriteExpr 4 a, rewriteExpr 4 b, rewriteExpr 4 t, rewriteExpr 4 f with
                  | some a', some b', some t', some f' =>
                      let en := SymExpr.norm (.select c w a' b' t' f')
                      if en.isMemFree && en.isTotal && en.vars.all (fun v => ltOrder v x && srcDef1.contains v) &&
                         exprEquivFactsEx facts sx (en.subst (srcLookup srcEnv1)) then
                        some (x, en)
                      else none
                  | _, _, _, _ => none
            | _ => rewriteElim x sx
  -- Never keep both directions of a register alias (`x ↦ z` and `z ↦ x`).
  let srcEq0Multi := mkMultiMap srcEq0
  let srcEq0 := srcEq0.filter fun (x, e) =>
    match e with
    | .reg z => !(z < x && (srcEq0Multi.getD z []).contains (.reg x))
    | _ => true
  let tgtHeldSet : Src.NatMap (List SymExpr) :=
    mkSymSet (tgtEnv1.toList.filterMap fun (y, ty) => if liveG.contains y then some ty.norm else none)
  let srcEqOrdSet := Src.NatSet.ofList (srcEq0.map (·.1))
  let (srcEq0Rev, _) := orderedDefs.foldl (init := (srcEq0.reverse, srcEqOrdSet)) fun (accRev, accSet) x =>
    let sx := srcNorm x
    let isCandShape : Bool := match sx with
      | .select .. => true
      | .bin o .. => binOpIsTotal o
      | _ => false
    if !isCandShape || accSet.contains x || (tgtEnv1.get? x).isSome || hasSym tgtHeldSet sx ||
        fastParityOf fidx facts sx != .unknown then (accRev, accSet)
    else
      let leafOk (v : VReg) : Bool := v != x && srcDef1.contains v && !accSet.contains v
      let cand? : Option SymExpr :=
        match sx with
        | .select c w a b t f =>
            match rewriteExpr 4 a, rewriteExpr 4 b, rewriteExpr 4 t, rewriteExpr 4 f with
            | some a', some b', some t', some f' => some (SymExpr.norm (.select c w a' b' t' f'))
            | _, _, _, _ => none
        | .bin o w a b =>
            if binOpIsTotal o then
              match rewriteExpr 4 a, rewriteExpr 4 b with
              | some a', some b' => some (mkBin o w a' b')
              | _, _ => none
            else none
        | _ => none
      match cand? with
      | some en =>
          if en.isMemFree && en.isTotal && (symSmall 24 en).isSome && en.vars.all leafOk &&
             exprEquivFactsEx facts sx (en.subst (srcLookup srcEnv1)) then
            ((x, en) :: accRev, accSet.insert x)
          else (accRev, accSet)
      | none => (accRev, accSet)
  let srcEq0 := srcEq0Rev.reverse
  let flatStep (xs : List (VReg × SymExpr)) : List (VReg × SymExpr) :=
    if xs.length ≤ 1 then xs
    else
      let m := Src.NatMap.ofList (xs.map fun (x, e) => (x, e.norm))
      xs.map fun (x, e) =>
        let e' := (e.subst (srcLookup m)).norm
        if ((symSmall 16 e').isSome || (e matches .reg _) && (symSmall 96 e').isSome) &&
            e'.isTotal && e'.isMemFree && !e'.vars.contains x then (x, e')
        else (x, e)
  let srcEq :=
    let s1 := flatStep srcEq0
    if s1 == srcEq0 then s1
    else
      let s2 := flatStep s1
      if s2 == s1 then s2 else flatStep s2
  let srcEqUsedVars : Src.NatSet :=
    srcEq.foldl (init := .leaf) fun s (_, e) => e.vars.foldl (fun a v => a.insert v) s
  let srcEq := srcEq.filter fun (x, _) =>
    srcEqOrdSet.contains x || !srcEqUsedVars.contains x
  let srcEqKeySet := Src.NatSet.ofList (srcEq.map (·.1))
  let keptDefFacts : List PFact :=
    defList.filterMap fun x =>
      let sx := srcNorm x
      if srcEqKeySet.contains x || ((tgtEnv1.get? x).isNone && !hasSym tgtHeldSet sx) then none
      else
        let effExpr : SymExpr := match sx with
          | .reg r => (fidx.defByReg.get? r).getD sx
          | _ => sx
        let cand? : Option SymExpr :=
          match effExpr with
          | .select c w a b t f =>
              match rewriteExpr 8 a, rewriteExpr 8 b, rewriteExpr 8 t, rewriteExpr 8 f with
              | some a', some b', some t', some f' => some (SymExpr.norm (.select c w a' b' t' f'))
              | _, _, _, _ => none
          | .bin o w a b =>
              if binOpIsTotal o then
                match rewriteExpr 8 a, rewriteExpr 8 b with
                | some a', some b' => some (mkBin o w a' b')
                | _, _ => none
              else none
          | _ => none
        match cand? with
        | some en =>
            let f : PFact := { cond := .eq, width := .w64, lhs := .reg x, rhs := en, result := true }
            if f.isDef && en.isMemFree && en.isTotal && (symSmall 24 en).isSome &&
               en.vars.all (fun v => v != x && srcDef1.contains v) &&
               (condFromFactsEx facts .eq .w64 sx (en.subst (srcLookup srcEnv1)) == some true ||
                exprEquivFactsEx facts sx (en.subst (srcLookup srcEnv1))) then
              some f
            else none
        | none => none
  -- Build `facts`: rewrite each fact into post-edge registers and keep only total facts
  -- entailed by `condFromFacts facts`, plus inductive LSB parity facts for `defList`.
  let isTrivialFact (f : PFact) : Bool :=
    condFromFacts [] f.cond f.width f.lhs f.rhs == some f.result
  let carriedFacts := facts.filterMap fun f =>
    let lFixed := f.lhs.isMemFree && f.lhs.vars.all isFixed
    let rFixed := f.rhs.isMemFree && f.rhs.vars.all isFixed
    if lFixed && rFixed then
      let ln := f.lhs.norm; let rn := f.rhs.norm
      let cand : PFact := { f with lhs := ln, rhs := rn }
      if !isTrivialFact cand && ln.isTotal && rn.isTotal then
        if ln == f.lhs && rn == f.rhs && condStatic f.cond f.width ln rn == none &&
            facts.findSome? (fun pf => factMatches pf f.cond f.width ln rn) == some f.result then
          some cand
        else if condFromFactsEx facts f.cond f.width ln rn == some f.result then
          some cand
        else none
      else none
    else
      match rewriteExpr 8 f.lhs, rewriteExpr 8 f.rhs with
      | some l', some r' =>
          let ln := l'.norm; let rn := r'.norm
          let cand : PFact := { f with lhs := ln, rhs := rn }
          if !isTrivialFact cand &&
             ln.isMemFree && rn.isMemFree && ln.isTotal && rn.isTotal &&
             ln.vars.all srcDef1.contains && rn.vars.all srcDef1.contains &&
             condFromFactsEx facts f.cond f.width (ln.subst (srcLookup srcEnv1)) (rn.subst (srcLookup srcEnv1)) == some f.result then
            some cand
          else none
      | _, _ => none
  let parityFacts := defList.filterMap fun x =>
    let sx := srcNorm x
    let cand? : Option PFact := match fastParityOf fidx facts sx with
      | .odd => some { cond := .tnz, width := .w64, lhs := .reg x, rhs := .imm 1, result := true }
      | .even => some { cond := .tz, width := .w64, lhs := .reg x, rhs := .imm 1, result := true }
      | .unknown => none
    match cand? with
    | some f => if condFromFacts facts f.cond f.width sx (.imm 1) == some true then some f else none
    | none => none
  -- Past the carried-fact budget only the width bound of a narrow value is still stated.
  let narrowOnly := carriedFacts.length ≥ 48
  let isNarrowVal (sx : SymExpr) : Bool :=
    match sx with
    | .load _ w .zero _ => w != .w64
    | .bin _ bw _ _ => bw != .w64
    | _ => false
  let hasBackL := backPredsF.contains L
  let rec collectRangeFacts : Nat → List VReg → List PFact → List PFact
    | 0, _, acc => acc.reverse
    | _, [], acc => acc.reverse
    | rem, x :: xs, acc =>
        let sx := srcNorm x
        let fs : List PFact := match sx with
          | .reg _ | .load _ .w16 .sign .. | .load _ .w8 .sign .. | .load _ .w32 .sign .. => []
          | _ =>
            if narrowOnly && !isNarrowVal sx then [] else
            let r := rangeOf facts sx
            let hiNat := match sx with
              | .bin _ bw _ _ => if bw != .w64 then min r.hi bw.mask.toNat else r.hi
              | _ => r.hi
            if hiNat < r.lo then []
            else
              let hiF :=
                if hiNat < 2 ^ 63 then
                  let hiW := UInt64.ofNat hiNat
                  if condFromFactsExCore facts .ule .w64 sx (.imm hiW) == some true then
                    [{ cond := .ule, width := .w64, lhs := .reg x, rhs := .imm hiW, result := true }]
                  else []
                else []
              let loCands : List Nat :=
                if narrowOnly then []
                else if hasBackL && fParamSet.contains x then
                  ([min r.lo 3, min r.lo 2, min r.lo 1].filter (· > 0)).eraseDups
                else if r.lo > 0 then [r.lo]
                else []
              let loF := loCands.filterMap fun loNat =>
                let loW := UInt64.ofNat loNat
                if condFromFactsExCore facts .uge .w64 sx (.imm loW) == some true then
                  some { cond := .uge, width := .w64, lhs := .reg x, rhs := .imm loW, result := true }
                else none
              hiF ++ loF
        let kept := fs.take rem
        collectRangeFacts (rem - kept.length) xs (kept.reverse ++ acc)
  let rangeFacts := collectRangeFacts 48 defList []
  let sumFacts : List PFact :=
    if fParams.length < 2 || fParams.length > 8 then []
    else
      let paramPairs := fParams.flatMap fun pi =>
        (fParams.filter fun pj => pi < pj).map fun pj => (pi, pj)
      paramPairs.flatMap fun (pi, pj) =>
        let si := (srcLookup srcEnv1 pi).norm
        let sj := (srcLookup srcEnv1 pj).norm
        let sumE := mkAdd64 si sj
        let sumK? : Option Word := match sumE with
          | .imm k => if k.toNat < 2 ^ 63 then some k else none
          | _ =>
              facts.findSome? fun f =>
                if f.width == .w64 && f.cond == .eq && f.result then
                  match f.lhs, f.rhs with
                  | l, .imm k => if l == sumE && k.toNat < 2 ^ 63 then some k else none
                  | .imm k, r => if r == sumE && k.toNat < 2 ^ 63 then some k else none
                  | _, _ => none
                else none
        match sumK? with
        | none => []
        | some sW =>
            if condFromFacts facts .ule .w64 si (.imm sW) == some true &&
               condFromFacts facts .ule .w64 sj (.imm sW) == some true &&
               condFromFacts facts .eq .w64 sumE (.imm sW) == some true then
              let pSum := mkAdd64 (.reg pi) (.reg pj)
              [ { cond := .eq, width := .w64, lhs := pSum, rhs := .imm sW, result := true },
                { cond := .ule, width := .w64, lhs := .reg pi, rhs := .imm sW, result := true },
                { cond := .ule, width := .w64, lhs := .reg pj, rhs := .imm sW, result := true } ]
            else []
  -- The newest carried facts (the branch conditions just taken, `addFact` prepends) go first: the
  -- list is cut at 64 and a block's own guard is the fact its body is most likely to need.
  let newFacts :=
    (dedupFacts (carriedFacts.take 4 ++ parityFacts ++ sumFacts ++ keptDefFacts ++ carriedFacts.drop 4 ++
      rangeFacts)).take 64
  let newMemEq : List MemFact :=
    let carriedMem := memEq0.filterMap fun m0 =>
      match rewriteExpr 4 m0.addr, rewriteExpr 4 m0.val with
      | some a', some v' =>
          let an := a'.norm; let vn := v'.norm
          if an.isMemFree && vn.isMemFree && an.isTotal && vn.isTotal &&
             an.vars.all srcDef1.contains && vn.vars.all srcDef1.contains then
            let a1 := (an.subst (srcLookup srcEnv1)).norm
            let v1 := (vn.subst (srcLookup srcEnv1)).norm
            if memFactSurvivesEx facts smem m0.width a1 &&
               exprEquivFacts facts m0.addr a1 && exprEquivFactsEx facts m0.val v1 then
              some { width := m0.width, addr := an, val := vn }
            else none
          else none
      | _, _ => none
    let loadedMem := defList.filterMap fun x =>
      match (srcLookup srcEnv1 x).norm with
      | .load 0 w .zero aExpr =>
          match rewriteExpr 4 aExpr with
          | some a' =>
              let an := a'.norm
              if an.isMemFree && an.isTotal && an.vars.all srcDef1.contains &&
                 (an.subst (srcLookup srcEnv1)).norm == aExpr.norm &&
                 memFactSurvivesEx facts smem w aExpr.norm then
                some { width := w, addr := an, val := .reg x }
              else none
          | none => none
      | _ => none
    let storedMem := smem.filterMap fun wr =>
      match forwardVal wr.width .zero wr.val with
      | none => none
      | some fv =>
          let vCand :=
            if wr.width != .w64 && condFromFactsEx facts .ule .w64 wr.val (.imm wr.width.mask) == some true then
              wr.val
            else fv
          let vRewrite := (findSrcReg vCand.norm).map SymExpr.reg |>.orElse fun _ => rewriteExpr 4 vCand
          match rewriteExpr 4 wr.addr, vRewrite with
          | some a', some v' =>
              let an := a'.norm; let vn := v'.norm
              if an.isMemFree && vn.isMemFree && an.isTotal && vn.isTotal &&
                 an.vars.all srcDef1.contains && vn.vars.all srcDef1.contains then
                let a1 := (an.subst (srcLookup srcEnv1)).norm
                let v1 := (vn.subst (srcLookup srcEnv1)).norm
                if memFactFromWrites facts wr.width a1 v1 smem then
                  some { width := wr.width, addr := an, val := vn }
                else none
              else none
          | _, _ => none
    (dedupMemFacts (storedMem ++ carriedMem ++ loadedMem)).take 32
  { srcDef := defList, tgtOf, srcEq, facts := newFacts, memEq := newMemEq }

/-- Build a post-call `BlockInv` right after `.call rs1 g as1` / `.call rs2 g as2` from `st`,
pruned to registers live after the call (plus variables referenced by carried `facts`). When
`sums` summarises `g` and the summary's arguments of `as1` are odd under `st`, the results `rs1`
are stated odd. -/
private def buildAfterCallInv (sums : Array (Option CallSummary)) (st : SegState)
    (hoistedTgt : Src.NatSet) (g : FunId) (as1 : List Arg) (rs1 rs2 : List VReg)
    (liveF liveG : Src.NatSet) : BlockInv :=
  let fmVars0 := factMemVarSet st.facts []
  let fmVars := st.tgtEnv.toList.foldl (init := fmVars0) fun s (y, ty) =>
    if !rs2.contains y && liveG.contains y then addVarsBounded 4 s ty else s
  let keepSrc (x : VReg) : Bool := liveF.contains x || liveG.contains x || fmVars.contains x
  let stDefList : List VReg := (st.srcDef.toList.map Prod.fst).filter keepSrc
  let srcDef := dedupVRegs (rs1 ++ stDefList)
  let fidx := buildFactIdx st.facts
  let retTgt := (rs1.zip rs2).map fun (r1, r2) => (r2, SymExpr.reg r1)
  let defList := (stDefList.filter fun x => !rs1.contains x).mergeSort (· ≤ ·)
  let srcDefKeep := Src.NatSet.ofList defList
  let srcNormPairs : List (VReg × SymExpr) :=
    defList.map fun x => (x, (srcLookup st.srcEnv x).norm)
  let srcNormMap : Src.NatMap SymExpr := Src.NatMap.ofList srcNormPairs
  let srcNorm (x : VReg) : SymExpr :=
    match srcNormMap.get? x with
    | some e => e
    | none => (srcLookup st.srcEnv x).norm
  let exprToSrcMap : Src.NatMap (List (SymExpr × VReg)) :=
    mkSymLookup (srcNormPairs.map fun (x, e) => (e, x))
  let isSelf (z : VReg) : Bool := srcDefKeep.contains z && srcNorm z == .reg z
  let findSrcReg (e : SymExpr) : Option VReg :=
    match e with
    | .reg z => if isSelf z then some z else lookupSym exprToSrcMap e
    | _ => lookupSym exprToSrcMap e
  let isFixed (x : VReg) : Bool :=
    srcDefKeep.contains x && (srcLookup st.srcEnv x) == .reg x &&
    findSrcReg (.reg x) == some x
  let rec rewriteExpr : Nat → SymExpr → Option SymExpr
    | 0, _ => none
    | fuel + 1, e =>
        match e with
        | .imm w => some (.imm w)
        | .ctx => some .ctx
        | _ =>
          if e.isMemFree && e.vars.all isFixed then some e
          else match findSrcReg e with
          | some x => some (.reg x)
          | none =>
              match e with
              | .bin o w a b =>
                  if binOpIsTotal o || (match b with | .imm k => w.truncate k != 0 | _ => false) then do
                    let a' ← rewriteExpr fuel a; let b' ← rewriteExpr fuel b
                    some (mkBin o w a' b')
                  else none
              | .select c w a b t f => do
                  let a' ← rewriteExpr fuel a; let b' ← rewriteExpr fuel b
                  let t' ← rewriteExpr fuel t; let f' ← rewriteExpr fuel f
                  some (SymExpr.norm (.select c w a' b' t' f'))
              | .test c w a b => do
                  let a' ← rewriteExpr fuel a; let b' ← rewriteExpr fuel b
                  some (SymExpr.norm (.test c w a' b'))
              | .mulHi a b => do
                  let a' ← rewriteExpr fuel a; let b' ← rewriteExpr fuel b
                  some (SymExpr.norm (.mulHi a' b'))
              | _ => none
  let keptTgt := st.tgtEnv.toList.filterMap fun (y, ty) =>
    if rs2.contains y || !liveG.contains y then none
    else
      let hoisted? : Option (VReg × SymExpr) :=
        if hoistedTgt.contains y && ty.isTotal && ty.isMemFree then
          match rewriteExpr 6 ty with
          | some e => if e.isTotal && e.isMemFree && e.vars.all (fun v => !rs1.contains v && srcDefKeep.contains v)
                      then some (y, e) else none
          | none => none
        else none
      if let some p := hoisted? then some p
      else if srcDefKeep.contains y && (srcLookup st.srcEnv y == ty || exprEquivFactsEx st.facts (srcLookup st.srcEnv y) ty) then
      some (y, SymExpr.reg y)
    else
      match rewriteExpr 6 ty with
      | some e => if e.isTotal && e.isMemFree && e.vars.all (fun v => !rs1.contains v && srcDefKeep.contains v)
                  then some (y, e) else none
      | none => none
  let ltOrder (a b : VReg) : Bool :=
    match (st.tgtEnv.get? a).isSome, (st.tgtEnv.get? b).isSome with
    | true, false => true
    | false, true => false
    | _, _ => a < b
  let orderedDefs := defList.mergeSort ltOrder
  let orderedNormMap : Src.NatMap (List (SymExpr × VReg)) :=
    mkSymLookup (orderedDefs.map fun x => (srcNorm x, x))
  let findRep (e : SymExpr) (x : VReg) : Option VReg :=
    if isSelf x && e == .reg x then none
    else match e with
      | .reg z =>
          if z != x && isSelf z then some z
          else match orderedNormMap.get? (symBucketC e) with
            | some xs => (xs.find? fun (se, x0) => se == e && ltOrder x0 x).map (·.2)
            | none => none
      | _ =>
          match orderedNormMap.get? (symBucketC e) with
          | some xs => (xs.find? fun (se, x0) => se == e && ltOrder x0 x).map (·.2)
          | none => none
  let tgtRegMap : Src.NatMap (List (SymExpr × VReg)) :=
    mkSymLookup (defList.filterMap fun y =>
      if (st.tgtEnv.get? y).isSome then some (srcNorm y, y) else none)
  let findTgtReg (e : SymExpr) : Option VReg := lookupSym tgtRegMap e
  let rec symSmall : Nat → SymExpr → Option Nat
    | 0, _ => none
    | b + 1, .imm _ | b + 1, .reg _ | b + 1, .ctx => some b
    | b + 1, .bin _ _ x y => symSmall b x >>= fun r => symSmall r y
    | b + 1, .test _ _ x y => symSmall b x >>= fun r => symSmall r y
    | b + 1, .select _ _ x y t f =>
        symSmall b x >>= fun r1 => symSmall r1 y >>= fun r2 => symSmall r2 t >>= fun r3 => symSmall r3 f
    | b + 1, .mulHi x y => symSmall b x >>= fun r => symSmall r y
    | _, _ => none
  let rec rewriteToTgt : Nat → SymExpr → Option SymExpr
    | 0, _ => none
    | fuel + 1, e =>
        match e with
        | .imm w => some (.imm w)
        | .ctx => some .ctx
        | _ =>
            match findTgtReg e with
            | some y => some (.reg y)
            | none =>
                match e with
                | .bin o w a b =>
                    if binOpIsTotal o || (match b with | .imm k => w.truncate k != 0 | _ => false) then do
                      let a' ← rewriteToTgt fuel a
                      let b' ← rewriteToTgt fuel b
                      some (mkBin o w a' b')
                    else none
                | .test c w a b => do
                    let a' ← rewriteToTgt fuel a
                    let b' ← rewriteToTgt fuel b
                    some (SymExpr.norm (.test c w a' b'))
                | .select c w a b t f => do
                    let a' ← rewriteToTgt fuel a
                    let b' ← rewriteToTgt fuel b
                    let t' ← rewriteToTgt fuel t
                    let f' ← rewriteToTgt fuel f
                    some (SymExpr.norm (.select c w a' b' t' f'))
                | _ => none
  let rewriteElim (x : VReg) (sx : SymExpr) : Option (VReg × SymExpr) :=
    if (st.tgtEnv.get? x).isSome || (symSmall 16 sx).isNone then none
    else
      let tryOne (cand : SymExpr) : Option (VReg × SymExpr) :=
        match rewriteToTgt 4 cand with
        | some e' =>
            let en := e'.norm
            if (symSmall 10 en).isSome && en.isMemFree && en.isTotal &&
               en.vars.all (fun y => y != x && !rs1.contains y && (st.tgtEnv.get? y).isSome && srcDefKeep.contains y) &&
               exprEquivFactsEx st.facts sx (en.subst (srcLookup st.srcEnv)) then
              some (x, en)
            else none
        | none => none
      (tryOne sx).orElse fun _ => tryOne (sx.normFacts st.facts)
  let findBaseRep (e : SymExpr) (x : VReg) : Option VReg :=
    match orderedNormMap.get? (symBucketC e) with
    | some xs => (xs.find? fun (se, x0) => se == e && x0 != x).map (·.2)
    | none => none
  let rewriteSmallBase (base : SymExpr) (x : VReg) : Option SymExpr :=
    match findBaseRep base x with
    | some x0 => some (.reg x0)
    | none =>
        match rewriteExpr 4 base with
        | some b' =>
            let bn := b'.norm
            if (symSmall 8 bn).isSome && bn.isTotal && bn.isMemFree &&
               !bn.vars.contains x && bn.vars.all (fun v => !rs1.contains v && srcDefKeep.contains v) then some bn
            else none
        | none => none
  let findDefFactRep (e : SymExpr) (x : VReg) : Option VReg :=
    match fidx.defByRhs.get? (symBucketC e) with
    | none => none
    | some xs =>
        xs.findSome? fun (rn, r) =>
          if rn == e && ltOrder r x && srcDefKeep.contains r &&
             exprEquivFactsEx st.facts e (srcLookup st.srcEnv r) then some r
          else none
  let findRepFacts (e : SymExpr) (x : VReg) : Option VReg :=
    match findRep e x with
    | some x0 => some x0
    | none =>
        if st.facts.isEmpty then none
        else
          match findDefFactRep e x with
          | some x0 => some x0
          | none =>
              let ef := e.normFacts st.facts
              if ef == e then none
              else match findRep ef x with
                | some x0 =>
                    if exprEquivFactsEx st.facts e (srcLookup st.srcEnv x0) then some x0 else none
                | none => findDefFactRep ef x
  let srcEq0 := defList.filterMap fun x =>
    let sx := srcNorm x
    match sx with
    | .imm k => some (x, SymExpr.imm k)
    | _ =>
        match findRepFacts sx x with
        | some x0 => some (x, SymExpr.reg x0)
        | none =>
            match sx with
            | .bin .add .w64 (.bin .shl .w64 base (.imm 1)) (.imm 1) =>
                match rewriteSmallBase base x with
                | some b' => some (x, SymExpr.bin .add .w64 (.bin .shl .w64 b' (.imm 1)) (.imm 1))
                | none =>
                    match findRep (.bin .shl .w64 base (.imm 1)) x with
                    | some x0 => some (x, SymExpr.bin .add .w64 (.reg x0) (.imm 1))
                    | none => rewriteElim x sx
            | .bin .add .w64 base (.imm k) =>
                match rewriteSmallBase base x with
                | some b' => some (x, SymExpr.bin .add .w64 b' (.imm k))
                | none => rewriteElim x sx
            | .bin .shl .w64 base (.imm k) =>
                match rewriteSmallBase base x with
                | some b' => some (x, SymExpr.bin .shl .w64 b' (.imm k))
                | none => rewriteElim x sx
            | .bin .shr .w64 base (.imm k) =>
                match rewriteSmallBase base x with
                | some b' => some (x, SymExpr.bin .shr .w64 b' (.imm k))
                | none => rewriteElim x sx
            | .bin .or .w64 base (.imm k) =>
                match rewriteSmallBase base x with
                | some b' => some (x, SymExpr.bin .or .w64 b' (.imm k))
                | none => rewriteElim x sx
            | .bin .and .w64 base (.imm k) =>
                match rewriteSmallBase base x with
                | some b' => some (x, SymExpr.bin .and .w64 b' (.imm k))
                | none => rewriteElim x sx
            | .select c w a b t f =>
                match rewriteExpr 4 a, rewriteExpr 4 b, rewriteExpr 4 t, rewriteExpr 4 f with
                | some a', some b', some t', some f' =>
                    let en := SymExpr.norm (.select c w a' b' t' f')
                    if en.isMemFree && en.isTotal && en.vars.all (fun v => ltOrder v x && !rs1.contains v && srcDefKeep.contains v) &&
                       exprEquivFactsEx st.facts sx (en.subst (srcLookup st.srcEnv)) then
                      some (x, en)
                    else rewriteElim x sx
                | _, _, _, _ => rewriteElim x sx
            | _ => rewriteElim x sx
  let srcEq0Multi := mkMultiMap srcEq0
  let srcEq0 := srcEq0.filter fun (x, e) =>
    match e with
    | .reg z => !(z < x && (srcEq0Multi.getD z []).contains (.reg x))
    | _ => true
  let flatStep (xs : List (VReg × SymExpr)) : List (VReg × SymExpr) :=
    if xs.length ≤ 1 then xs
    else
      let m := Src.NatMap.ofList (xs.map fun (x, e) => (x, e.norm))
      xs.map fun (x, e) =>
        let e' := (e.subst (srcLookup m)).norm
        if (symSmall 16 e').isSome && e'.isTotal && e'.isMemFree && !e'.vars.contains x then (x, e') else (x, e)
  let srcEq :=
    let s1 := flatStep srcEq0
    if s1 == srcEq0 then s1
    else
      let s2 := flatStep s1
      if s2 == s1 then s2 else flatStep s2
  let srcEqKeySet := Src.NatSet.ofList (srcEq.map (·.1))
  let tgtHeldSet : Src.NatMap (List SymExpr) :=
    mkSymSet (st.tgtEnv.toList.filterMap fun (y, ty) => if !rs2.contains y && liveG.contains y then some ty.norm else none)
  let keptDefFacts : List PFact :=
    defList.filterMap fun x =>
      let sx := srcNorm x
      if srcEqKeySet.contains x || ((st.tgtEnv.get? x).isNone && !hasSym tgtHeldSet sx) then none
      else
        let effExpr : SymExpr := match sx with
          | .reg r => (fidx.defByReg.get? r).getD sx
          | _ => sx
        let cand? : Option SymExpr :=
          match effExpr with
          | .select c w a b t f =>
              match rewriteExpr 8 a, rewriteExpr 8 b, rewriteExpr 8 t, rewriteExpr 8 f with
              | some a', some b', some t', some f' => some (SymExpr.norm (.select c w a' b' t' f'))
              | _, _, _, _ => none
          | .bin o w a b =>
              if binOpIsTotal o then
                match rewriteExpr 8 a, rewriteExpr 8 b with
                | some a', some b' => some (mkBin o w a' b')
                | _, _ => none
              else none
          | _ => none
        match cand? with
        | some en =>
            let f : PFact := { cond := .eq, width := .w64, lhs := .reg x, rhs := en, result := true }
            if f.isDef && en.isMemFree && en.isTotal && (symSmall 24 en).isSome &&
               en.vars.all (fun v => v != x && !rs1.contains v && srcDefKeep.contains v) &&
               condFromFactsEx st.facts .eq .w64 sx (en.subst (srcLookup st.srcEnv)) == some true then
              some f
            else none
        | none => none
  let isTrivialFact (f : PFact) : Bool :=
    condFromFacts [] f.cond f.width f.lhs f.rhs == some f.result
  let carriedFacts := st.facts.filterMap fun f =>
    let lFixed := f.lhs.isMemFree && f.lhs.vars.all isFixed
    let rFixed := f.rhs.isMemFree && f.rhs.vars.all isFixed
    if lFixed && rFixed then
      let ln := f.lhs.norm; let rn := f.rhs.norm
      let cand : PFact := { f with lhs := ln, rhs := rn }
      if !isTrivialFact cand && ln.isTotal && rn.isTotal then
        if ln == f.lhs && rn == f.rhs && condStatic f.cond f.width ln rn == none &&
            st.facts.findSome? (fun pf => factMatches pf f.cond f.width ln rn) == some f.result then
          some cand
        else if condFromFactsEx st.facts f.cond f.width ln rn == some f.result then
          some cand
        else none
      else none
    else
      match rewriteExpr 8 f.lhs, rewriteExpr 8 f.rhs with
      | some l', some r' =>
          let ln := l'.norm; let rn := r'.norm
          let cand : PFact := { f with lhs := ln, rhs := rn }
          if !isTrivialFact cand &&
             ln.isMemFree && rn.isMemFree && ln.isTotal && rn.isTotal &&
             ln.vars.all (fun v => !rs1.contains v && srcDefKeep.contains v) &&
             rn.vars.all (fun v => !rs1.contains v && srcDefKeep.contains v) &&
             condFromFactsEx st.facts f.cond f.width (ln.subst (srcLookup st.srcEnv)) (rn.subst (srcLookup st.srcEnv)) == some f.result then
            some cand
          else none
      | _, _ => none
  let parityFacts := defList.filterMap fun x =>
    let sx := srcNorm x
    let cand? : Option PFact := match fastParityOf fidx st.facts sx with
      | .odd => some { cond := .tnz, width := .w64, lhs := .reg x, rhs := .imm 1, result := true }
      | .even => some { cond := .tz, width := .w64, lhs := .reg x, rhs := .imm 1, result := true }
      | .unknown => none
    match cand? with
    | some f => if condFromFacts st.facts f.cond f.width sx (.imm 1) == some true then some f else none
    | none => none
  let rec collectRangeFacts : Nat → List VReg → List PFact → List PFact
    | 0, _, acc => acc.reverse
    | _, [], acc => acc.reverse
    | rem, x :: xs, acc =>
        let sx := srcNorm x
        let fs : List PFact := match sx with
          | .reg _ | .load _ .w16 .sign .. | .load _ .w8 .sign .. | .load _ .w32 .sign .. => []
          | _ =>
            let r := rangeOf st.facts sx
            let hiNat := match sx with
              | .bin _ bw _ _ => if bw != .w64 then min r.hi bw.mask.toNat else r.hi
              | _ => r.hi
            if hiNat < r.lo then []
            else
              let hiF :=
                if hiNat < 2 ^ 63 then
                  let hiW := UInt64.ofNat hiNat
                  if condFromFactsEx st.facts .ule .w64 sx (.imm hiW) == some true then
                    [{ cond := .ule, width := .w64, lhs := .reg x, rhs := .imm hiW, result := true }]
                  else []
                else []
              let loF :=
                if r.lo > 0 then
                  let loW := UInt64.ofNat r.lo
                  if condFromFactsEx st.facts .uge .w64 sx (.imm loW) == some true then
                    [{ cond := .uge, width := .w64, lhs := .reg x, rhs := .imm loW, result := true }]
                  else []
                else []
              hiF ++ loF
        let kept := fs.take rem
        collectRangeFacts (rem - kept.length) xs (kept.reverse ++ acc)
  let rangeFacts :=
    if carriedFacts.length ≥ 48 then []
    else collectRangeFacts 48 defList []
  let resFacts : List PFact :=
    if summaryArgsOdd sums st g as1 then rs1.map fun x => oddFact (.reg x) else []
  let facts := (dedupFacts (resFacts ++ parityFacts ++ keptDefFacts ++ carriedFacts ++ rangeFacts)).take 64
  { srcDef, tgtOf := retTgt ++ keptTgt, srcEq, facts }

/-- Advance along a single outgoing edge `(e1, e2)` during untrusted plan inference,
propagating `(targetLabel, edgeInv)` across any pure preheader / hoisted-guard / 2-way versioning hops. -/
private def inferEdgeTarget (F G : Func) (backPredsF loopHdrsF loopHdrsG : Src.NatSet) (domDefs : Array (Option Src.NatSet))
    (hoistedTgt : Src.NatSet) (liveInF liveInG : Array Src.NatSet)
    (srcEnv : Src.NatMap SymExpr) (srcDef : Src.NatSet)
    (tgtEnv : Src.NatMap SymExpr) (facts : List PFact)
    (smem : SymMem) (memEq0 : List MemFact) (e1 e2 : Edge) (inHop : Bool := false) :
    Nat → List (Label × BlockInv)
  | 0 => []
  | fuel + 1 =>
      let isBackTrampoline (fn : Func) (l : Label) : Bool :=
        match fn.blocks[l]? with
        | some b =>
            b.params.isEmpty && b.body.isEmpty &&
            match b.term with | .jump e'' => e''.target < l && !loopHdrsG.contains e''.target | _ => false
        | none => false
      let srcJumpsBack (l : Label) : Bool :=
        match F.blocks[l]? with
        | some b =>
            match b.term with | .jump e'' => e''.target < l | _ => false
        | none => false
      let isGuardOrHop (fn : Func) (l : Label) : Bool :=
        match fn.blocks[l]? with
        | some b =>
            b.params.isEmpty &&
            !b.body.any (fun | .store .. | .call .. => true | _ => false) &&
            match b.term with
            | .jump _ => b.body.isEmpty
            | .br .. => b.body.size ≤ 2
            | _ => false
        | none => false
      let isParamTarget (fn : Func) (l : Label) : Bool :=
        match fn.blocks[l]? with
        | some b => !b.params.isEmpty
        | none => false
      let isEntryDisjGuard (fTgt b : Block) : Bool :=
        b.params.isEmpty &&
        match b.term with
        | .br .uge .w64 (.v _) (.imm k) t f =>
            t.target > e2.target && f.target > e2.target &&
            k.toNat ≥ 24 && k.toNat < 2 ^ 31 &&
            b.body.size == 1 &&
            (match b.body[0]? with | some (Stmt.assign _ (.bin .sub .w64 (.v _) (.v _))) => true | _ => false) &&
            !(match fTgt.term with | .br .uge .w64 _ (.imm _) _ _ => true | _ => false)
        | .br .ule .w64 (.v _) (.imm k) t f =>
            t.target > e2.target && f.target > e2.target &&
            k == UInt64.ofNat (2 ^ 64 - 24) && b.body.isEmpty &&
            !(match fTgt.term with | .br .ule .w64 _ (.imm _) _ _ => true | _ => false)
        | _ => false
      let needBack := loopHdrsF.contains e1.target
      -- The target block is the source header's own image when it makes the same test on the
      -- same values (the source parameters bound to the edge's arguments): it is not a guard in
      -- front of the header, so the entry edge pairs the two directly.
      let isHeaderImage : Bool :=
        match F.blocks[e1.target]?, G.blocks[e2.target]?, evalTgtArgs tgtEnv e2.args with
        | some fb, some gb, some tArgs =>
            fb.body.isEmpty && gb.body.isEmpty && tArgs.length == gb.params.length &&
            match fb.term, gb.term with
            | .br c1 w1 a1 b1 _ _, .br c2 w2 a2 b2 _ _ =>
                let sEnv := bindNatMap srcEnv fb.params
                  (e1.args.map fun a => (argToSym (srcLookup srcEnv) a).norm)
                let tEnv := bindNatMap tgtEnv gb.params tArgs
                c1 == c2 && w1 == w2 &&
                match evalTgtArg tEnv a2, evalTgtArg tEnv b2 with
                | some ea, some eb =>
                    (argToSym (srcLookup sEnv) a1).norm == ea.norm &&
                    (argToSym (srcLookup sEnv) b1).norm == eb.norm
                | _, _ => false
            | _, _ => false
        | _, _, _ => false
      let tryHop : Bool :=
        if loopHdrsG.contains e2.target then false
        else if !needBack then
          -- Hop through appended empty 1-succ exit-split trampolines (`e''.target < e2.target`),
          -- pure 0-param versioning guard hops (`br .tz .w64 (.v _) 1`, entry disjointness guards,
          -- or parameterized merge guards), and empty forward jump relays reached inside a guard hop.
          if isBackTrampoline G e2.target && !srcJumpsBack e1.target then true
          else match F.blocks[e1.target]?, G.blocks[e2.target]? with
          | some fTgt, some b =>
              if isEntryDisjGuard fTgt b then true
              else if inHop && b.cold && b.params.isEmpty && b.body.isEmpty &&
                  (match b.term with | .jump e'' => e''.target > e2.target && !loopHdrsG.contains e''.target | _ => false) then true
              else
                b.params.isEmpty && b.body.isEmpty &&
                match b.term with
                | .br c w (.v _) (.imm 1) t f =>
                    t.target > e2.target && f.target > e2.target &&
                    ((e2.target != e1.target && (inHop || !fTgt.params.isEmpty) &&
                        (isBackTrampoline G t.target || isBackTrampoline G f.target)) ||
                      (c == .tz && w == .w64 &&
                        !(match fTgt.term with | .br .tz .w64 _ (.imm 1) _ _ => true | _ => false)))
                | .br _ _ _ _ t f =>
                    e2.target != e1.target && (inHop || !fTgt.params.isEmpty) &&
                    t.target > e2.target && f.target > e2.target &&
                    (isBackTrampoline G t.target || isBackTrampoline G f.target)
                | _ => false
          | _, _ => false
        else if isHeaderImage then false
        else match G.blocks[e2.target]? with
        | some b =>
            !b.body.any (fun | .store .. | .call .. => true | _ => false) &&
            match b.term with
            | .jump e'' =>
                (e''.target > e2.target &&
                  !(match G.blocks[e''.target]? with
                    | some nb => !loopHdrsG.contains e''.target &&
                        nb.body.any (fun | .assign _ (.load ..) | .store .. | .call .. => true | _ => false)
                    | none => false)) ||
                (b.params.isEmpty && b.body.isEmpty && loopHdrsG.contains e''.target)
            | .br _ _ _ _ t f =>
                (isFailEdge G f && t.target > e2.target) ||
                (isFailEdge G t && f.target > e2.target) ||
                (t.target > e2.target && f.target > e2.target &&
                  isGuardOrHop G t.target && isGuardOrHop G f.target) ||
                (b.params.isEmpty &&
                  ((t.target > e2.target && (isGuardOrHop G t.target || isParamTarget G t.target)) ||
                    loopHdrsG.contains t.target) &&
                  ((f.target > e2.target && (isGuardOrHop G f.target || isParamTarget G f.target)) ||
                    loopHdrsG.contains f.target))
            | _ => false
        | none => false
      if !tryHop then
        match G.blocks[e2.target]? with
        | some gTgt =>
            let lF := liveInF[e1.target]?.getD .leaf
            let lG := liveInG[e2.target]?.getD .leaf
            [(e2.target, buildEdgeInv F backPredsF domDefs hoistedTgt e1.target lF lG srcEnv srcDef tgtEnv facts smem memEq0 e1.args e2.args gTgt.params)]
        | none => []
      else
        match G.blocks[e2.target]?, evalTgtArgs tgtEnv e2.args with
        | some phBlk, some tArgs =>
            if e2.args.length != phBlk.params.length then []
            else
              let tgtEnvPh0 := bindNatMap tgtEnv phBlk.params tArgs
              match stepTotalTgtList tgtEnvPh0 phBlk.body.toList with
              | none => []
              | some tgtEnvPh =>
                  match phBlk.term with
                  | .jump e'' => inferEdgeTarget F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG srcEnv srcDef tgtEnvPh facts smem memEq0 e1 e'' inHop fuel
                  | .br gc gw ga gb gt gf =>
                      match evalTgtArg tgtEnvPh ga, evalTgtArg tgtEnvPh gb with
                      | some ea, some eb =>
                          if isFailEdge G gf then
                            let fs := addFact facts gc gw ea eb true
                            inferEdgeTarget F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG srcEnv srcDef tgtEnvPh fs smem memEq0 e1 gt true fuel
                          else if isFailEdge G gt then
                            let fs := addFact facts gc gw ea eb false
                            inferEdgeTarget F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG srcEnv srcDef tgtEnvPh fs smem memEq0 e1 gf true fuel
                          else
                            let fsT := addFact facts gc gw ea eb true
                            let fsF := addFact facts gc gw ea eb false
                            inferEdgeTarget F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG srcEnv srcDef tgtEnvPh fsT smem memEq0 e1 gt true fuel ++
                            inferEdgeTarget F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG srcEnv srcDef tgtEnvPh fsF smem memEq0 e1 gf true fuel
                      | _, _ => []
                  | _ => []
        | _, _ => []

/-- Compute outgoing `(srcTarget, tgtTarget, edgeInv)` pairs for block `(L, L')` given
post-segment state `st`. -/
private def inferTermEdges (F G : Func) (backPredsF loopHdrsF loopHdrsG : Src.NatSet) (domDefs : Array (Option Src.NatSet))
    (hoistedTgt : Src.NatSet) (liveInF liveInG : Array Src.NatSet) (st : SegState) (t1 t2 : Term) :
    List (Label × Label × BlockInv) :=
  let smem := st.smem1
  let go (srcEnv : Src.NatMap SymExpr) (srcDef : Src.NatSet) (tgtEnv : Src.NatMap SymExpr)
      (facts : List PFact) (e1 e2 : Edge) (inHop : Bool := false) : List (Label × Label × BlockInv) :=
    (inferEdgeTarget F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG srcEnv srcDef tgtEnv facts smem st.memEq0 e1 e2 inHop maxEdgeHops).map
      fun (tgt', inv) => (e1.target, tgt', inv)
  let inferSplitArm (fsArm : List PFact) (c1 : Cond) (w1 : Width) (ea1 eb1 : SymExpr)
      (t1 f1 e2 : Edge) : List (Label × Label × BlockInv) :=
    let relayRes : List (Label × Label × BlockInv) :=
      let resolved? :=
        match stepBrSplitTarget G 0 false st.tgtEnv e2 with
        | some (l1, ch1, env1, .jump e3) => stepBrSplitTarget G l1 ch1 env1 e3
        | other => other
      match resolved? with
      | some (_, _, tgtEnvArm, .br c3 w3 a3 b3 t3 f3) =>
          match evalTgtArg tgtEnvArm a3, evalTgtArg tgtEnvArm b3 with
          | some ea3, some eb3 =>
              match checkCondRelation fsArm c1 w1 ea1 eb1 c3 w3 ea3 eb3 with
              | some false =>
                  let fsT := addFact (addFact fsArm c1 w1 ea1 eb1 true) c3 w3 ea3 eb3 true
                  let fsF := addFact (addFact fsArm c1 w1 ea1 eb1 false) c3 w3 ea3 eb3 false
                  go st.srcEnv st.srcDef tgtEnvArm fsT t1 t3 ++
                  go st.srcEnv st.srcDef tgtEnvArm fsF f1 f3
              | some true =>
                  let fsT := addFact (addFact fsArm c1 w1 ea1 eb1 true) c3 w3 ea3 eb3 false
                  let fsF := addFact (addFact fsArm c1 w1 ea1 eb1 false) c3 w3 ea3 eb3 true
                  go st.srcEnv st.srcDef tgtEnvArm fsT t1 f3 ++
                  go st.srcEnv st.srcDef tgtEnvArm fsF f1 t3
              | none => []
          | _, _ => []
      | _ => []
    if !relayRes.isEmpty then relayRes
    else match condFromFactsEx fsArm c1 w1 ea1 eb1 with
      | some true => go st.srcEnv st.srcDef st.tgtEnv fsArm t1 e2
      | some false => go st.srcEnv st.srcDef st.tgtEnv fsArm f1 e2
      | none => []
  match t1, t2 with
  | .jump e1, .jump e2 => go st.srcEnv st.srcDef st.tgtEnv st.facts e1 e2
  | .jump e1, .br gc gw ga gb gt gf =>
      match evalTgtArg st.tgtEnv ga, evalTgtArg st.tgtEnv gb with
      | some ea, some eb =>
          if isFailEdge G gf then go st.srcEnv st.srcDef st.tgtEnv (addFact st.facts gc gw ea eb true) e1 gt true
          else if isFailEdge G gt then go st.srcEnv st.srcDef st.tgtEnv (addFact st.facts gc gw ea eb false) e1 gf true
          else
            go st.srcEnv st.srcDef st.tgtEnv (addFact st.facts gc gw ea eb true) e1 gt true ++
            go st.srcEnv st.srcDef st.tgtEnv (addFact st.facts gc gw ea eb false) e1 gf true
      | _, _ => []
  | .br c1 w1 a1 b1 t1 f1, .br c2 w2 a2 b2 t2 f2 =>
      match evalTgtArg st.tgtEnv a2, evalTgtArg st.tgtEnv b2 with
      | some ea2, some eb2 =>
          let ea1 := (argToSym (srcLookup st.srcEnv) a1).norm
          let eb1 := (argToSym (srcLookup st.srcEnv) b1).norm
          match checkCondRelation st.facts c1 w1 ea1 eb1 c2 w2 ea2 eb2 with
          | some false =>
              let fsT := addFact (addFact st.facts c1 w1 ea1 eb1 true) c2 w2 ea2 eb2 true
              let fsF := addFact (addFact st.facts c1 w1 ea1 eb1 false) c2 w2 ea2 eb2 false
              go st.srcEnv st.srcDef st.tgtEnv fsT t1 t2 ++
              go st.srcEnv st.srcDef st.tgtEnv fsF f1 f2
          | some true =>
              let fsT := addFact (addFact st.facts c1 w1 ea1 eb1 true) c2 w2 ea2 eb2 false
              let fsF := addFact (addFact st.facts c1 w1 ea1 eb1 false) c2 w2 ea2 eb2 true
              go st.srcEnv st.srcDef st.tgtEnv fsT t1 f2 ++
              go st.srcEnv st.srcDef st.tgtEnv fsF f1 t2
          | none =>
              let fsT := addFact st.facts c2 w2 ea2 eb2 true
              let fsF := addFact st.facts c2 w2 ea2 eb2 false
              inferSplitArm fsT c1 w1 ea1 eb1 t1 f1 t2 ++
              inferSplitArm fsF c1 w1 ea1 eb1 t1 f1 f2
      | _, _ => []
  | .br c1 w1 a1 b1 t1 f1, .jump e2 =>
      let ea1 := (argToSym (srcLookup st.srcEnv) a1).norm
      let eb1 := (argToSym (srcLookup st.srcEnv) b1).norm
      match condFromFactsEx st.facts c1 w1 ea1 eb1 with
      | some true => go st.srcEnv st.srcDef st.tgtEnv st.facts t1 e2
      | some false => go st.srcEnv st.srcDef st.tgtEnv st.facts f1 e2
      | none => if t1 == f1 then go st.srcEnv st.srcDef st.tgtEnv st.facts t1 e2 else []
  | .brOvf o1 x1 a1 b1 ok1 ovf1, .brOvf o2 x2 a2 b2 ok2 ovf2 =>
      match evalTgtArg st.tgtEnv a2, evalTgtArg st.tgtEnv b2 with
      | some ea2, some eb2 =>
          let ea1 := (argToSym (srcLookup st.srcEnv) a1).norm
          let eb1 := (argToSym (srcLookup st.srcEnv) b1).norm
          let srcEnv' := st.srcEnv.insert x1 (ovfToSym o1 ea1 eb1)
          let srcDef' := st.srcDef.insert x1
          let tgtEnv' := st.tgtEnv.insert x2 (ovfToSym o2 ea2.norm eb2.norm)
          go srcEnv' srcDef' tgtEnv' st.facts ok1 ok2 ++
          go srcEnv' srcDef' tgtEnv' st.facts ovf1 ovf2
      | _, _ => []
  | .brOvf o1 x1 a1 b1 ok1 ovf1, .jump e2 =>
      let ea1 := (argToSym (srcLookup st.srcEnv) a1).norm
      let eb1 := (argToSym (srcLookup st.srcEnv) b1).norm
      let srcEnv' := st.srcEnv.insert x1 (ovfToSym o1 ea1 eb1)
      let srcDef' := st.srcDef.insert x1
      match ovfFromFacts st.facts o1 ea1 eb1 with
      | some false => go srcEnv' srcDef' st.tgtEnv st.facts ok1 e2
      | some true => go srcEnv' srcDef' st.tgtEnv st.facts ovf1 e2
      | none => if ok1 == ovf1 then go srcEnv' srcDef' st.tgtEnv st.facts ok1 e2 else []
  | .tail _ as1, .jump e2 =>
      let sArgs := as1.map (fun a => (argToSym (srcLookup st.srcEnv) a).norm)
      go (bindNatMap .leaf F.params sArgs) (insertDefs .leaf F.params) st.tgtEnv st.facts
        { target := 0, args := [] } e2
  | _, _ => []

/-- Run one block's segments and calls to infer `afterCalls` and the final `SegState`. -/
private def inferBlockCalls (sums : Array (Option CallSummary)) (valOff : VReg) (hoistedTgt : Src.NatSet) (inv : BlockInv) (liveOutF liveOutG : Src.NatSet)
    (t1 t2 : Term) (seg1 seg2 : List Stmt)
    (calls1 calls2 : List CallSplit) : Option (List BlockInv × SegState) :=
  let rec go (st : SegState) (acc : List BlockInv) :
      List CallSplit → List CallSplit → Option (List BlockInv × SegState)
    | [], [] => some (acc.reverse, st)
    | c1 :: r1, c2 :: r2 =>
        let liveF := liveAfterCallSeg liveOutF t1 c1.after r1
        let liveG := liveAfterCallSeg liveOutG t2 c2.after r2
        let postInv := buildAfterCallInv sums st hoistedTgt c1.fn c1.args c1.rs c2.rs liveF liveG
        let st1 := stepSrcList { SegState.ofInv postInv with valOff } c1.after
        match stepTgtList st1 c2.after with
        | some st2 => go st2.withValFacts (postInv :: acc) r1 r2
        | none => none
    | _, _ => none
  let st1 := stepSrcList { SegState.ofInv inv with valOff } seg1
  match stepTgtList st1 seg2 with
  | some st2 => go st2.withValFacts [] calls1 calls2
  | none => none

/-- Pass budget of `inferFuncPlan`'s fixpoint (it stops at the first pass that changes nothing).
Functions with several versioned/peeled copies of a loop nest need more than a dozen passes for the
loop-header invariants to weaken to their fixpoint; a plan cut off earlier carries stale
first-iteration equalities and the checker rejects the whole function. -/
def inferPlanMaxPasses : Nat := 48

/-- Untrusted fixpoint inference of `FuncPlan` directly from `(F, G)`.
Starts from entry `(0, 0)` with `entryInv = F.params`, iterates over RPO blocks until
every `(srcL, tgtL)` block invariant reaches a fixpoint (supporting multi-version target
blocks via `FuncPlan.extra`). `domDefsOf F` gives, per source loop header, the only source
registers an inferred invariant there may keep (`none`: no filter); see `inferFuncPlan` and
`inferFuncPlanAllDefs`. -/
private def inferFuncPlanCore (domDefsOf? : Option (Func → Array (Option Src.NatSet))) (F G : Func)
    (passes : Nat := 12) (sticky : Bool := false) (sums : Array (Option CallSummary) := #[]) :
    FuncPlan :=
  let n := F.blocks.size
  if n == 0 || G.blocks.size == 0 then { blocks := Array.replicate n none }
  else
    let entryInv : BlockInv :=
      { srcDef := F.params
        tgtOf := F.params.map fun x => (x, .reg x)
        srcEq := []
        facts := [] }
    let initPlans : Array (List BlockPlan) :=
      (Array.replicate n []).set! 0 [{ target := 0, entryInv, afterCalls := [] }]
    let valOff := funcRegBound F
    let domF := FastDom.compute F
    let predsF := domF.preds
    let backPredsF : Src.NatSet :=
      (List.range F.blocks.size).foldl (init := .leaf) fun s b =>
        if (predsF[b]?.getD []).any (fun p => decide (b ≤ p)) then s.insert b else s
    let loopHdrsF : Src.NatSet := domF.loopHeaderSet
    let domDefs : Array (Option Src.NatSet) :=
      match domDefsOf? with
      | none => entryDomDefsWith F domF loopHdrsF
      | some f => f F
    let domG := FastDom.compute G
    let loopHdrsG : Src.NatSet := domG.loopHeaderSet
    let liveInF := computeLiveInWith F domF.rpo predsF
    let liveInG := computeLiveInWith G domG.rpo domG.preds
    let hoistedTgt : Src.NatSet :=
      if natSetIsEmpty loopHdrsF then .leaf
      else
        let depthsF := domF.loopDepths loopHdrsF
        let depthF : Src.NatMap Nat :=
          (List.range F.blocks.size).foldl (init := .leaf) fun m b =>
            let d := depthsF[b]?.getD 0
            if d == 0 then m
            else match F.blocks[b]? with
              | none => m
              | some blk => blk.body.foldl (init := m) fun acc st =>
                  match st with | .assign r _ => acc.insert r d | _ => acc
        if depthF == .leaf then .leaf
        else
          let depthsG := domG.loopDepths loopHdrsG
          (List.range G.blocks.size).foldl (init := .leaf) fun acc b =>
            let dG := depthsG[b]?.getD 0
            match G.blocks[b]? with
            | none => acc
            | some blk => blk.body.foldl (init := acc) fun a st =>
                match st with
                | .assign r _ =>
                    match depthF.get? r with
                    | some dF => if dG < dF then Src.NatSet.insert a r else a
                    | none => a
                | _ => a
    let unionSuccLive (liveIn : Array Src.NatSet) (t : Term) : Src.NatSet :=
      t.edges.foldl (init := .leaf) fun acc e =>
        match liveIn[e.target]? with
        | none => acc
        | some s => natSetUnion s acc
    let splitF : Array (List Stmt × List CallSplit) :=
      F.blocks.map fun blk => splitByCalls blk.body.toList
    let splitG : Array (List Stmt × List CallSplit) :=
      G.blocks.map fun blk => splitByCalls blk.body.toList
    let liveOutFArr : Array Src.NatSet :=
      F.blocks.map fun blk => unionSuccLive liveInF blk.term
    let liveOutGArr : Array Src.NatSet :=
      G.blocks.map fun blk => unionSuccLive liveInG blk.term
    let order := domF.rpo.toList
    let rpoPosArr : Array Nat :=
      order.zipIdx.foldl (init := Array.replicate n 0) fun arr (b, idx) =>
        if b < arr.size then arr.set! b idx else arr
    let rec upsertEdge (xs : List ((Label × Label × Nat) × BlockInv)) (k : Label × Label × Nat) (v : BlockInv) :
        List ((Label × Label × Nat) × BlockInv) :=
      match xs with
      | [] => [(k, v)]
      | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: upsertEdge rest k v
    let meetEdges : List ((Label × Label × Nat) × BlockInv) → BlockInv
      | [] => { srcDef := [], tgtOf := [], srcEq := [], facts := [] }
      | (_, inv) :: rest => rest.foldl (fun acc (_, i) => meetInv acc i) inv
    let widenInv (prev cur : BlockInv) : BlockInv :=
      let fs := cur.facts.filter fun f =>
        match f.cond, f.width, f.lhs, f.rhs, f.result with
        | .ule, .w64, .reg _, .imm _, true => prev.facts.contains f
        | _, _, _, _, _ => true
      { cur with facts := fs }
    let rec upsertInBucket (xs : List (Label × List ((Label × Label × Nat) × BlockInv)))
        (tgt' : Label) (k : Label × Label × Nat) (v : BlockInv) :
        List (Label × List ((Label × Label × Nat) × BlockInv)) × List ((Label × Label × Nat) × BlockInv) :=
      match xs with
      | [] => ([(tgt', [(k, v)])], [(k, v)])
      | (t, es) :: rest =>
          if t == tgt' then
            let es' := upsertEdge es k v
            ((t, es') :: rest, es')
          else
            let (rest', es') := upsertInBucket rest tgt' k v
            ((t, es) :: rest', es')
    let rec upsertPlan (ps : List BlockPlan) (tgt' : Label) (inv : BlockInv) : List BlockPlan × Bool :=
      match ps with
      | [] => ([{ target := tgt', entryInv := inv, afterCalls := [] }], true)
      | p :: rest =>
          if p.target == tgt' then
            if p.entryInv == inv then (p :: rest, false)
            else ({ p with entryInv := inv } :: rest, true)
          else
            let (rest', ch) := upsertPlan rest tgt' inv
            (p :: rest', ch)
    let rec setAfterCalls (ps : List BlockPlan) (tgt' : Label) (ac : List BlockInv) : List BlockPlan × Bool :=
      match ps with
      | [] => ([], false)
      | p :: rest =>
          if p.target == tgt' then
            if p.afterCalls == ac then (p :: rest, false)
            else ({ p with afterCalls := ac } :: rest, true)
          else
            let (rest', ch) := setAfterCalls rest tgt' ac
            (p :: rest', ch)
    let rec upsertOut (xs : List (Label × List (Label × Label))) (tgt' : Label)
        (outs : List (Label × Label)) : List (Label × List (Label × Label)) :=
      match xs with
      | [] => [(tgt', outs)]
      | (t, os) :: rest => if t == tgt' then (t, outs) :: rest else (t, os) :: upsertOut rest tgt' outs
    let initInEdges : Array (List (Label × List ((Label × Label × Nat) × BlockInv))) := Array.replicate n []
    let initOutEdges : Array (List (Label × List (Label × Label))) := Array.replicate n []
    let pass (stk widen : Bool) (dirty : Src.NatSet) (plans : Array (List BlockPlan))
        (inEdges : Array (List (Label × List ((Label × Label × Nat) × BlockInv))))
        (outEdges : Array (List (Label × List (Label × Label)))) :
        Array (List BlockPlan) × Array (List (Label × List ((Label × Label × Nat) × BlockInv))) ×
          Array (List (Label × List (Label × Label))) × Src.NatSet × Bool :=
      let (cur, edges, outsMap, _, nextDirty, changed) :=
        order.zipIdx.foldl (init := (plans, inEdges, outEdges, dirty, (.leaf : Src.NatSet), false))
          fun (cur, edges, outsMap, todo, nextDirty, changed) (L, posL) =>
            if !todo.contains L then (cur, edges, outsMap, todo, nextDirty, changed)
            else match F.blocks[L]? with
            | none => (cur, edges, outsMap, todo, nextDirty, changed)
            | some b1 =>
                let (seg1, calls1) := splitF[L]!
                let liveOutF := liveOutFArr[L]!
                let bps := cur[L]?.getD []
                bps.foldl (init := (cur, edges, outsMap, todo, nextDirty, changed)) fun (curA, edgesA, outsA, todoA, ndA, chA) bp =>
                  match G.blocks[bp.target]? with
                  | none => (curA, edgesA, outsA, todoA, ndA, chA)
                  | some b2 =>
                      let (seg2, calls2) := splitG[bp.target]!
                      let liveOutG := liveOutGArr[bp.target]!
                      match inferBlockCalls sums valOff hoistedTgt bp.entryInv liveOutF liveOutG b1.term b2.term seg1 seg2 calls1 calls2 with
                      | none =>
                          let outsA' := outsA.set! L (upsertOut outsA[L]! bp.target [])
                          (curA, edgesA, outsA', todoA, ndA, chA)
                      | some (afterCalls, stFinal) =>
                          let (ps1, chAc) := setAfterCalls curA[L]! bp.target afterCalls
                          let cur1 := if chAc then curA.set! L ps1 else curA
                          let ch1 := chA || chAc
                          let outs := (inferTermEdges F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG stFinal b1.term b2.term).zipIdx
                          if stk && outs.isEmpty && !b1.term.edges.isEmpty && !bp.entryInv.memEq.isEmpty then
                            let (psL, _) := upsertPlan cur1[L]! bp.target { bp.entryInv with memEq := [] }
                            (cur1.set! L psL, edgesA, outsA, todoA, Src.NatSet.insert ndA L, true)
                          else
                          let outPairs := outs.map fun ((tgt, tgt', _), _) => (tgt, tgt')
                          let outsA1 := outsA.set! L (upsertOut outsA[L]! bp.target outPairs)
                          let (cur2, edges2, todo2, nd2, ch2) :=
                            outs.foldl (init := (cur1, edgesA, todoA, ndA, ch1)) fun (c, es, td, nd, ch) ((tgt, tgt', edgeInv), eIdx) =>
                              if tgt < c.size then
                                let posT := rpoPosArr[tgt]?.getD 0
                                let bucket0 := ((es[tgt]!).find? (·.1 == tgt')).map (·.2)
                                let oldEdge? : Option BlockInv :=
                                  match bucket0 with
                                  | some ents => (ents.find? (·.1 == (L, bp.target, eIdx))).map (·.2)
                                  | none => none
                                if !stk && !widen && oldEdge? == some edgeInv &&
                                   ((c[tgt]!).any (·.target == tgt')) then
                                  (c, es, td, nd, ch)
                                else
                                  let restart : Bool :=
                                    !widen && loopHdrsF.contains tgt && posL < posT &&
                                    match oldEdge? with
                                    | some old => old != edgeInv
                                    | none => false
                                  let staleSrcs : List Label :=
                                    if !restart then [] else
                                      ((bucket0.getD []).filter fun ((s, _, _), _) => posT ≤ rpoPosArr[s]?.getD 0).map (·.1.1)
                                  let es := if staleSrcs.isEmpty then es else
                                    es.set! tgt ((es[tgt]!).map fun (t, ents) =>
                                      if t == tgt' then (t, ents.filter fun ((s, _, _), _) => !staleSrcs.contains s)
                                      else (t, ents))
                                  let td := staleSrcs.foldl (fun s x => Src.NatSet.insert s x) td
                                  let (buckets', esTgt) := upsertInBucket es[tgt]! tgt' (L, bp.target, eIdx) edgeInv
                                  let es' := es.set! tgt buckets'
                                  let merged0 := meetEdges esTgt
                                  let merged1 := if !stk then merged0 else
                                    match (c[tgt]!).find? (·.target == tgt') with
                                    | some p0 => meetInv p0.entryInv merged0
                                    | none => merged0
                                  let merged := if !widen then merged1 else
                                    match (c[tgt]!).find? (·.target == tgt') with
                                    | some p0 => widenInv p0.entryInv merged1
                                    | none => merged1
                                  let (psTgt, chP) := upsertPlan c[tgt]! tgt' merged
                                  if chP then
                                    let (td', nd') :=
                                      if posT > posL then (Src.NatSet.insert td tgt, nd)
                                      else (td, Src.NatSet.insert nd tgt)
                                    (c.set! tgt psTgt, es', td', nd', true)
                                  else (c, es', td, nd, ch)
                              else (c, es, td, nd, ch)
                          (cur2, edges2, outsA1, todo2, nd2, ch2)
      (cur, edges, outsMap, nextDirty, changed)
    let allPlanned (bs : Array (List BlockPlan)) : Src.NatSet :=
      order.foldl (init := .leaf) fun s L =>
        if !(bs[L]?.getD []).isEmpty then s.insert L else s
    let maxBudget := min (8 * n + 8) passes
    let rec fix : Nat → Bool → Src.NatSet → Array (List BlockPlan) →
        Array (List (Label × List ((Label × Label × Nat) × BlockInv))) →
        Array (List (Label × List (Label × Label))) →
        Array (List BlockPlan) × Array (List (Label × List (Label × Label))) ×
          Option (Array (List (Label × List ((Label × Label × Nat) × BlockInv))))
      | 0, _, _, bs, es, os => (bs, os, some es)
      | fuel + 1, prevWiden, dirty, bs, es, os =>
          let widen := fuel + 1 + 4 ≤ maxBudget
          let stk := sticky && widen
          let dirtyIn := if widen && !prevWiden then allPlanned bs else dirty
          let (bs', es', os', nextDirty, ch) := pass stk widen dirtyIn bs es os
          if !ch && natSetIsEmpty nextDirty then (bs', os', none)
          else fix fuel widen nextDirty bs' es' os'
    let rec settle : Nat → Src.NatSet → Array (List BlockPlan) →
        Array (List (Label × List ((Label × Label × Nat) × BlockInv))) →
        Array (List (Label × List (Label × Label))) →
        Array (List BlockPlan) × Array (List (Label × List (Label × Label)))
      | 0, _, bs, _, os => (bs, os)
      | fuel + 1, dirty, bs, es, os =>
          let (bs', es', os', nextDirty, ch) := pass true true dirty bs es os
          if !ch && natSetIsEmpty nextDirty then (bs', os') else settle fuel nextDirty bs' es' os'
    let mkPlan (bs : Array (List BlockPlan)) : FuncPlan :=
      { blocks := bs.map List.head?
        extra := (List.range n).flatMap fun L =>
          match bs[L]? with
          | some (_ :: more) => more.map (L, ·)
          | _ => [] }
    let toPlan (bs : Array (List BlockPlan)) (os : Array (List (Label × List (Label × Label)))) :
        FuncPlan :=
      let rec bfs : Nat → List (Label × Label) → Src.NatMap (List Label) → Src.NatMap (List Label)
        | 0, _, vis => vis
        | _, [], vis => vis
        | fuel + 1, (L, tgt') :: work, vis =>
            let cur := vis.getD L []
            if cur.contains tgt' then bfs fuel work vis
            else
              let vis' := vis.insert L (tgt' :: cur)
              let next := ((os[L]?.getD []).find? (·.1 == tgt')).map (·.2) |>.getD []
              bfs fuel (next ++ work) vis'
      let totalPlans := bs.foldl (fun acc ps => acc + ps.length) 0
      let totalOuts := os.foldl (fun a xs => a + xs.foldl (fun b (_, l) => b + l.length) 0) 0
      let reach := bfs (totalOuts + totalPlans + 8) [(0, 0)] .leaf
      let bs' : Array (List BlockPlan) := (List.range n).toArray.map fun L =>
        let kept := reach.getD L []
        (bs[L]?.getD []).filter fun bp => kept.contains bp.target
      let keptPlans := bs'.foldl (fun acc ps => acc + ps.length) 0
      let raw := mkPlan bs
      if keptPlans == totalPlans then raw
      else if checkFuncWithPlan F G raw sums then raw
      else mkPlan bs'
    let (finalPlans, finalOuts, cut?) :=
      fix maxBudget false (Src.NatSet.insert .leaf 0) initPlans initInEdges initOutEdges
    let plan := toPlan finalPlans finalOuts
    match cut? with
    | none => plan
    | some es =>
        if checkFuncWithPlan F G plan sums then plan
        else
          let (sPlans, sOuts) := settle maxBudget (allPlanned finalPlans) finalPlans es finalOuts
          toPlan sPlans sOuts

def inferFuncPlanWith (domDefsOf : Func → Array (Option Src.NatSet)) (F G : Func)
    (passes : Nat := 12) (sticky : Bool := false) (sums : Array (Option CallSummary) := #[]) :
    FuncPlan :=
  inferFuncPlanCore (some domDefsOf) F G passes sticky sums

/-- `inferFuncPlanWith` keeping, at a source loop header, only the registers defined in its
strict dominators (`entryDomDefs`). The inference the pipeline and `check` use; after a call, the
plan may use the call summaries `sums` of the source program. -/
def inferFuncPlan (F G : Func) (sums : Array (Option CallSummary) := #[]) : FuncPlan :=
  inferFuncPlanCore none F G inferPlanMaxPasses (sums := sums)

/-- `inferFuncPlanWith` with no filter at loop headers: an invariant keeps every source register
defined on all incoming edges of its `(source, target)` pair (the meet over those edges decides).
Needed where a target loop's invariant mentions a register the source loop defined in the
previous iteration (`Lir.Opt.GuardPeel`). Untrusted like `inferFuncPlan`. -/
def inferFuncPlanAllDefs (F G : Func) (passes : Nat := 12) : FuncPlan :=
  inferFuncPlanCore (some fun F => Array.replicate F.blocks.size none) F G passes (sticky := true)
/-! ## Call summary inference (untrusted)

`progSums p` infers call summaries for the functions of `p` whose entry block dispatches on the
oddness of some of their parameters, and keeps a table only when `checkSummaries` accepts it. -/

/-- The leaves of the chain of 64-bit `and`s that `defs` gives `t`, at most `fuel` deep. -/
def andChainLeaves (defs : Src.NatMap (VReg × VReg)) : Nat → VReg → List VReg
  | 0, t => [t]
  | fuel + 1, t =>
      match defs.get? t with
      | some (a, b) => andChainLeaves defs fuel a ++ andChainLeaves defs fuel b
      | none => [t]

/-- The indices of the parameters of `F` whose oddness its entry block dispatches on: block 0
ends in `br tnz t 1`, where `t` is a chain of 64-bit `and`s of parameters defined in block 0. -/
def oddDispatchIdxs (F : Func) : Option (List Nat) :=
  match F.blocks[0]? with
  | none => none
  | some b =>
      match b.term with
      | .br .tnz .w64 (.v t) (.imm 1) _ _ =>
          let defs : Src.NatMap (VReg × VReg) := b.body.foldl (init := .leaf) fun m s =>
            match s with
            | .assign x (.bin .and .w64 (.v a) (.v c)) => m.insert x (a, c)
            | _ => m
          let leaves := andChainLeaves defs (b.body.size + 1) t
          let idxs := leaves.filterMap fun r => (F.params.zipIdx.find? (·.1 == r)).map (·.2)
          if idxs.isEmpty || idxs.length != leaves.length then none
          else some (dedupVRegs idxs)
      | _ => none

/-- The functions of `p` with an odd-entry dispatch, with their dispatched parameter indices. -/
def sumCandidates (p : Program) : List (FunId × List Nat) :=
  (List.range p.funcs.size).filterMap fun fi =>
    match p.funcs[fi]? with
    | some F => (oddDispatchIdxs F).map (fi, ·)
    | none => none

/-- The fact plan "the registers `S` are odd". -/
def oddInv (S : List VReg) : BlockInv :=
  { srcDef := S, facts := S.map fun x => oddFact (.reg x) }

/-- The registers among `cands` that `facts` prove odd, read through `env`. -/
def oddRegsUnder (env : Src.NatMap SymExpr) (facts : List PFact) (cands : List VReg) :
    List VReg :=
  cands.filter fun x =>
    condFromFactsEx facts .tnz .w64 ((SymExpr.reg x).subst (srcLookup env)) (.imm 1) == some true

/-- The odd set that edge `e`, taken from `(srcEnv, srcDef)` under `facts`, gives its target:
the target's parameters and live-in registers that the facts prove odd. -/
private def sumEdgeOdd (F : Func) (liveIn : Array Src.NatSet) (srcEnv : Src.NatMap SymExpr)
    (srcDef : Src.NatSet) (facts : List PFact) (e : Edge) : List (Label × List VReg) :=
  match F.blocks[e.target]? with
  | some fTgt =>
      if e.args.length == fTgt.params.length then
        let env1 := bindNatMap srcEnv fTgt.params
          (e.args.map fun a => (argToSym (srcLookup srcEnv) a).norm)
        let live := liveIn[e.target]?.getD .leaf
        let kept := (srcDef.toList.map Prod.fst).filter fun x =>
          live.contains x && !fTgt.params.contains x
        [(e.target, (oddRegsUnder env1 facts (fTgt.params ++ kept)).mergeSort (· ≤ ·))]
      else []
  | none => []

/-- The odd sets the edges of terminator `t` give their targets from `st`, each tagged with the
edge's slot; as in `checkSumTerm`, an edge the facts rule out gives none. -/
private def sumTermEdges (F : Func) (liveIn : Array Src.NatSet) (st : SegState) (t : Term) :
    List (Nat × Label × List VReg) :=
  let slot (k : Nat) (l : List (Label × List VReg)) : List (Nat × Label × List VReg) :=
    l.map fun (T, S) => (k, T, S)
  match t with
  | .jump e => slot 0 (sumEdgeOdd F liveIn st.srcEnv st.srcDef st.facts e)
  | .br c w a b tE fE =>
      let ea := (argToSym (srcLookup st.srcEnv) a).norm
      let eb := (argToSym (srcLookup st.srcEnv) b).norm
      match condFromFactsEx st.facts c w ea eb with
      | some true => slot 0 (sumEdgeOdd F liveIn st.srcEnv st.srcDef st.facts tE)
      | some false => slot 1 (sumEdgeOdd F liveIn st.srcEnv st.srcDef st.facts fE)
      | none =>
          slot 0 (sumEdgeOdd F liveIn st.srcEnv st.srcDef (addFact st.facts c w ea eb true) tE) ++
          slot 1 (sumEdgeOdd F liveIn st.srcEnv st.srcDef (addFact st.facts c w ea eb false) fE)
  | .brOvf o x a b ok ovf =>
      let ea := (argToSym (srcLookup st.srcEnv) a).norm
      let eb := (argToSym (srcLookup st.srcEnv) b).norm
      let srcEnv' := st.srcEnv.insert x (ovfToSym o ea eb)
      let srcDef' := st.srcDef.insert x
      match ovfFromFacts st.facts o ea eb with
      | some false => slot 0 (sumEdgeOdd F liveIn srcEnv' srcDef' st.facts ok)
      | some true => slot 1 (sumEdgeOdd F liveIn srcEnv' srcDef' st.facts ovf)
      | none =>
          slot 0 (sumEdgeOdd F liveIn srcEnv' srcDef' st.facts ok) ++
          slot 1 (sumEdgeOdd F liveIn srcEnv' srcDef' st.facts ovf)
  | _ => []

/-- Run block `b` of `F` from the odd set `S` at its entry, as `checkSumBlock` does: the odd sets
after each call (the live registers kept odd, and the results when the callee's summary
arguments are odd), and the odd sets its edges give their targets. -/
private def sumBlockFlow (valOff : VReg) (sums : Array (Option CallSummary)) (F : Func)
    (liveIn : Array Src.NatSet) (b : Block) (S : List VReg) :
    List (List VReg) × List (Nat × Label × List VReg) :=
  let liveOut : Src.NatSet := b.term.edges.foldl (init := .leaf) fun acc e =>
    match liveIn[e.target]? with
    | none => acc
    | some s => s.toList.foldl (fun a (x, _) => a.insert x) acc
  let rec go (st : SegState) (acc : List (List VReg)) :
      List CallSplit → List (List VReg) × SegState
    | [] => (acc.reverse, st)
    | c :: rest =>
        let live := liveAfterCallSeg liveOut b.term c.after rest
        let kept := oddRegsUnder st.srcEnv st.facts
          ((st.srcDef.toList.map Prod.fst).filter fun x => live.contains x && !c.rs.contains x)
        let res := if summaryArgsOdd sums st c.fn c.args then c.rs else []
        let S' := (dedupVRegs (res ++ kept)).mergeSort (· ≤ ·)
        go (srcSeg valOff (oddInv S') c.after) (S' :: acc) rest
  let (seg0, calls) := splitByCalls b.body.toList
  let (afters, st) := go (srcSeg valOff (oddInv S) seg0) [] calls
  (afters, sumTermEdges F liveIn st b.term)

/-- `xs` with `v` stored under key `k`. -/
private def upsertKey {κ α : Type} [BEq κ] : List (κ × α) → κ → α → List (κ × α)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v => if k' == k then (k, v) :: rest else (k', v') :: upsertKey rest k v

/-- The fact plans of a summary of `F` on the parameter indices `odd`, under the summaries
`sums` at its calls: a forward pass over the blocks the summary's precondition reaches, where a
block's entry states odd the registers every incoming edge proves odd, repeated until nothing
changes or the passes run out. -/
def inferSumBlocks (sums : Array (Option CallSummary)) (F : Func) (odd : List Nat) :
    Array (Option SumBlock) :=
  let n := F.blocks.size
  if n == 0 then #[]
  else
    let valOff := funcRegBound F
    let liveIn := computeLiveIn F
    let order := F.rpo.toList
    let S0 : List VReg := (dedupVRegs (odd.filterMap fun i => F.params[i]?)).mergeSort (· ≤ ·)
    let meetAll (base : Option (List VReg)) (cs : List ((Label × Nat) × List VReg)) :
        Option (List VReg) :=
      cs.foldl (init := base) fun acc (_, S) =>
        match acc with
        | none => some S
        | some A => some (A.filter S.contains)
    let pass (ents : Array (Option (List VReg)))
        (contrib : Array (List ((Label × Nat) × List VReg))) :
        Array (Option (List VReg)) × Array (List ((Label × Nat) × List VReg)) × Bool :=
      order.foldl (init := (ents, contrib, false)) fun (es, cs, ch) L =>
        match es[L]?, F.blocks[L]? with
        | some (some S), some b =>
            (sumBlockFlow valOff sums F liveIn b S).2.foldl (init := (es, cs, ch))
              fun (es, cs, ch) (k, T, ST) =>
                if T < n then
                  let csT := upsertKey (cs[T]?.getD []) (L, k) ST
                  let merged := meetAll (if T == 0 then some S0 else none) csT
                  let cs' := cs.set! T csT
                  if es[T]? == some merged then (es, cs', ch) else (es.set! T merged, cs', true)
                else (es, cs, ch)
        | _, _ => (es, cs, ch)
    let rec fix : Nat → Array (Option (List VReg)) → Array (List ((Label × Nat) × List VReg)) →
        Array (Option (List VReg))
      | 0, es, _ => es
      | fuel + 1, es, cs =>
          let (es', cs', ch) := pass es cs
          if ch then fix fuel es' cs' else es'
    let ents := fix (2 * n + 4) ((Array.replicate n none).set! 0 (some S0)) (Array.replicate n [])
    (List.range n).toArray.map fun L =>
      match ents[L]?, F.blocks[L]? with
      | some (some S), some b =>
          some { entry := oddInv S, afterCalls := (sumBlockFlow valOff sums F liveIn b S).1.map oddInv }
      | _, _ => none

/-- Summaries of the candidates `cands` of `p`, each with fact plans inferred under all of them. -/
def inferSumTable (p : Program) (cands : List (FunId × List Nat)) : Array (Option CallSummary) :=
  let base : Array (Option CallSummary) :=
    cands.foldl (init := Array.replicate p.funcs.size none) fun t (fi, odd) =>
      t.set! fi (some { odd, blocks := #[] })
  cands.foldl (init := base) fun t (fi, odd) =>
    match p.funcs[fi]? with
    | some F => t.set! fi (some { odd, blocks := inferSumBlocks base F odd })
    | none => t

/-- Greatest fixpoint of the summaries of `cands`: the first table `checkSummaries` accepts,
dropping the candidates whose summary fails and inferring again; `#[]` when no candidate is left
or `fuel` runs out. -/
def sumsFix (p : Program) : List (FunId × List Nat) → Nat → Array (Option CallSummary)
  | _, 0 => #[]
  | [], _ + 1 => #[]
  | c :: cs, fuel + 1 =>
      let s := inferSumTable p (c :: cs)
      if checkSummaries p s then s
      else sumsFix p ((c :: cs).filter fun (fi, _) => checkSummary p s fi) fuel

/-- The call summaries of `p` that a check of a replacement in `p` may use: `sumsFix` over the
functions with an odd-entry dispatch, `#[]` when there is none. -/
def progSums (p : Program) : Array (Option CallSummary) :=
  let cands := sumCandidates p
  sumsFix p cands (cands.length + 1)

theorem checkSummaries_sumsFix (p : Program) :
    ∀ (cands : List (FunId × List Nat)) (fuel : Nat),
      checkSummaries p (sumsFix p cands fuel) = true
  | _, 0 => rfl
  | [], _ + 1 => rfl
  | c :: cs, fuel + 1 => by
      simp only [sumsFix]
      split
      · assumption
      · exact checkSummaries_sumsFix p _ fuel

/-- `checkSummaries` accepts `progSums p`. -/
theorem checkSummaries_progSums (p : Program) : checkSummaries p (progSums p) = true :=
  checkSummaries_sumsFix p _ _

theorem sumsFix_withMain (p : Program) (g : FunId) :
    ∀ (cands : List (FunId × List Nat)) (fuel : Nat),
      sumsFix { p with main := g } cands fuel = sumsFix p cands fuel
  | _, 0 => rfl
  | [], _ + 1 => rfl
  | c :: cs, fuel + 1 => by
      have hi : inferSumTable { p with main := g } (c :: cs) = inferSumTable p (c :: cs) := rfl
      have hs : ∀ s, checkSummaries { p with main := g } s = checkSummaries p s := fun _ => rfl
      have h1 : ∀ s fi, checkSummary { p with main := g } s fi = checkSummary p s fi :=
        fun _ _ => rfl
      simp only [sumsFix, hi, hs, h1, sumsFix_withMain p g _ fuel]

/-- `progSums` reads only the functions of the program. -/
theorem progSums_withMain (p : Program) (g : FunId) :
    progSums { p with main := g } = progSums p := by
  have hc : sumCandidates { p with main := g } = sumCandidates p := rfl
  simp only [progSums, hc, sumsFix_withMain]

/-- Infer a `ProgPlan` for `(p, q)` (skipping unchanged functions in O(1)), under the call
summaries `progSums p`. -/
def inferProgPlan (p q : Program) : ProgPlan :=
  let sums := progSums p
  { funcs := (List.range p.funcs.size).toArray.map fun fi =>
      match p.funcs[fi]?, q.funcs[fi]? with
      | some F, some G => if F == G then none else some (inferFuncPlan F G sums)
      | _, _ => none
    sums }

/-- **The formally validated Lir optimization checker.**
Accepts `(p, q)` only when the trusted validator `checkProgramWithPlan` accepts the
inferred relational proof plan. -/
def check (p q : Program) : Bool :=
  checkProgramWithPlan p q (inferProgPlan p q)

end IxCC.Lir.Opt
