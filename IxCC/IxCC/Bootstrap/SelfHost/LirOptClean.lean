import IxCC.Lir.Syntax
import IxCC.Lir.Graph
import IxCC.Lir.SplitEdges
import IxCC.Lir.WellFormed
import IxCC.Lir.Gc
import IxCC.Lir.Opt.DivMagic
import IxCC.Lir.Opt.Inline
import IxCC.Lir.Opt.Unroll
import IxCC.Lir.Opt.IfConv
import IxCC.Lir.Opt.SinkLoad
import IxCC.Lir.Opt.SlowExit
import IxCC.Lir.Opt.TailLoop
import IxCC.Src.NatMap

/-!
# Self-Hosted Clean Validated LIR SSA Optimizer Core (`IxCC.Bootstrap.SelfHost.LirOptClean`)

Zero-`sparseCases`, zero-`SymExpr.match_on_same_ctor`, zero-`Task.spawn`, zero-`Repr`/`Std.Format`
mirror of the `SymExpr`-dependent `IxCC.Lir.Opt` modules (`Sym`, `Lin`, `Check`, `Licm`, `Gvn`,
`TagUnswitch`, `GuardPeel`, `DynLoopVersion`, and the single-threaded `Driver` schedule), reusing
the already-clean `IxCC.Lir.Opt.{DivMagic, MergeJump, Inline, Unroll, IfConv, SinkLoad, SlowExit,
TailLoop}` and `IxCC.Lir.{SplitEdges, WellFormed, Graph, Gc}` modules directly.

Key invariants for clean self-hosted IxCC compilation (0 undefined symbols, bounded ANF/Defun
budgets, and clean `ShapeBox`/`ArrConsume`):
- `set_option backward.match.sparseCases false` prevents Lean 4.37 from emitting higher-order
  `*_sparseCasesOn_*` continuation dispatchers that blow up `Anf.Defun`.
- Manual single-discriminant `SymExpr.beq` / `SymExpr.cmp` and nested single-discriminant matches
  eliminate `SymExpr.match_on_same_ctor` and oversized multi-discriminant `match_N` decision trees.
- Monomorphic `Array.replicate 0 none` sentinels (`noCallSums`, `noSumBlocks`, `noOddSums`) prevent
  polymorphic `#[]` (`arrEmpty 0`) from unifying with `BigNat.Limbs` (`.packed .w64`) in `ShapeBox`.
- Large producer functions are factored into bounded helpers so every global stays well below
  `IxCC.Anf.maxGlobalNodes` (`16,384`) and compiles rapidly through `Anf.Shrink`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace IxCC.Bootstrap.SelfHost.LirOptClean

/-! ## First-order collection helpers (zero closure constructors in `Anf.Defun`) -/

def allInSet (s : IxCC.Src.NatSet) : List Nat → Bool
  | [] => true
  | x :: xs => s.contains x && allInSet s xs

def filterInSet (s : IxCC.Src.NatSet) : List Nat → List Nat
  | [] => []
  | x :: xs => if s.contains x then x :: filterInSet s xs else filterInSet s xs

def filterNotInSet (s : IxCC.Src.NatSet) : List Nat → List Nat
  | [] => []
  | x :: xs => if s.contains x then filterNotInSet s xs else x :: filterNotInSet s xs

def natSetInsertList (s : IxCC.Src.NatSet) : List Nat → IxCC.Src.NatSet
  | [] => s
  | x :: xs => natSetInsertList (s.insert x) xs

def listMapFst {α β : Type} : List (α × β) → List α
  | [] => []
  | (a, _) :: xs => a :: listMapFst xs

def listMapSnd {α β : Type} : List (α × β) → List β
  | [] => []
  | (_, b) :: xs => b :: listMapSnd xs

def listMapArgV : List IxCC.Lir.VReg → List IxCC.Lir.Arg
  | [] => []
  | x :: xs => .v x :: listMapArgV xs

def listMapEdgeTarget : List IxCC.Lir.Edge → List IxCC.Lir.Label
  | [] => []
  | e :: xs => e.target :: listMapEdgeTarget xs

def listMapEdgeArgs : List IxCC.Lir.Edge → List (List IxCC.Lir.Arg)
  | [] => []
  | e :: xs => e.args :: listMapEdgeArgs xs

def assocHasNat {β : Type} (k : Nat) : List (Nat × β) → Bool
  | [] => false
  | (k', _) :: xs => k' == k || assocHasNat k xs

def assocFindNat {β : Type} (k : Nat) : List (Nat × β) → Option (Nat × β)
  | [] => none
  | (k', v) :: xs => if k' == k then some (k', v) else assocFindNat k xs

def getBlocksList (F : IxCC.Lir.Func) : List IxCC.Lir.Label → List IxCC.Lir.Block
  | [] => []
  | b :: bs =>
      match F.blocks[b]? with
      | some blk => blk :: getBlocksList F bs
      | none => getBlocksList F bs

def stmtListHasCall : List IxCC.Lir.Stmt → Bool
  | [] => false
  | .call .. :: _ => true
  | _ :: xs => stmtListHasCall xs

def stmtListHasStore : List IxCC.Lir.Stmt → Bool
  | [] => false
  | .store .. :: _ => true
  | _ :: xs => stmtListHasStore xs

def bodyHasCall (bs : Array IxCC.Lir.Stmt) : Bool := stmtListHasCall bs.toList
def bodyHasStore (bs : Array IxCC.Lir.Stmt) : Bool := stmtListHasStore bs.toList

/-! ### Clean 1-arg pair equality returning `Nat` (`1` = equal, `0` = unequal)
Returning `Nat` instead of `Bool`/`.enum` guarantees `PtrEq.discoverPtrEqCandsCtorBounded`
never explores exponential join-point paths through structural LIR equality, while also
evicting `IxCC.Lir.instDecidableEq{Term,Stmt,Rhs,Block,Func,Program}`. -/

def isNatMapLeaf {α : Type} : IxCC.Src.NatMap α → Bool
  | .leaf => true
  | _ => false

def eqNatsN : List Nat × List Nat → Nat
  | ([], []) => 1
  | (x :: xs, y :: ys) => if x == y then eqNatsN (xs, ys) else 0
  | _ => 0

def eqArgN (p : IxCC.Lir.Arg × IxCC.Lir.Arg) : Nat :=
  match p.1 with
  | .v x => match p.2 with | .v y => if x == y then 1 else 0 | _ => 0
  | .imm a => match p.2 with | .imm b => if a == b then 1 else 0 | _ => 0

def eqArgsN : List IxCC.Lir.Arg × List IxCC.Lir.Arg → Nat
  | ([], []) => 1
  | (a :: as, b :: bs) => if eqArgN (a, b) == 1 then eqArgsN (as, bs) else 0
  | _ => 0

def eqBaseN (p : IxCC.Lir.Base × IxCC.Lir.Base) : Nat :=
  match p.1 with
  | .v x => match p.2 with | .v y => if x == y then 1 else 0 | _ => 0
  | .ctx => match p.2 with | .ctx => 1 | _ => 0

def eqOptBaseN (p : Option IxCC.Lir.Base × Option IxCC.Lir.Base) : Nat :=
  match p.1 with
  | none => match p.2 with | none => 1 | _ => 0
  | some a => match p.2 with | some b => eqBaseN (a, b) | _ => 0

def eqOptIdxN (p : Option (IxCC.Lir.VReg × IxCC.X86.Scale) × Option (IxCC.Lir.VReg × IxCC.X86.Scale)) : Nat :=
  match p.1 with
  | none => match p.2 with | none => 1 | _ => 0
  | some (x1, s1) => match p.2 with | some (x2, s2) => if x1 == x2 && s1 == s2 then 1 else 0 | _ => 0

def eqAddrN (p : IxCC.Lir.Addr × IxCC.Lir.Addr) : Nat :=
  if p.1.disp != p.2.disp then 0
  else if eqOptBaseN (p.1.base, p.2.base) == 0 then 0
  else eqOptIdxN (p.1.index, p.2.index)

def eqLimbOpN (p : IxCC.Lir.LimbOp × IxCC.Lir.LimbOp) : Nat :=
  match p.1 with
  | .mulWide64 a1 b1 =>
      match p.2 with
      | .mulWide64 a2 b2 => if eqArgN (a1, a2) == 1 then eqArgN (b1, b2) else 0
      | _ => 0
  | .divWide64 h1 l1 d1 =>
      match p.2 with
      | .divWide64 h2 l2 d2 =>
          if eqArgN (h1, h2) == 1 && eqArgN (l1, l2) == 1 then eqArgN (d1, d2) else 0
      | _ => 0
  | .addCarry64 a1 b1 c1 =>
      match p.2 with
      | .addCarry64 a2 b2 c2 =>
          if eqArgN (a1, a2) == 1 && eqArgN (b1, b2) == 1 then eqArgN (c1, c2) else 0
      | _ => 0
  | .subBorrow64 a1 b1 c1 =>
      match p.2 with
      | .subBorrow64 a2 b2 c2 =>
          if eqArgN (a1, a2) == 1 && eqArgN (b1, b2) == 1 then eqArgN (c1, c2) else 0
      | _ => 0
  | .mulAddCarry64 a1 b1 ac1 c1 =>
      match p.2 with
      | .mulAddCarry64 a2 b2 ac2 c2 =>
          if eqArgN (a1, a2) == 1 && eqArgN (b1, b2) == 1 && eqArgN (ac1, ac2) == 1 then eqArgN (c1, c2) else 0
      | _ => 0

def eqRhsN (p : IxCC.Lir.Rhs × IxCC.Lir.Rhs) : Nat :=
  match p.1 with
  | .arg a1 => match p.2 with | .arg a2 => eqArgN (a1, a2) | _ => 0
  | .bin o1 w1 a1 b1 =>
      match p.2 with
      | .bin o2 w2 a2 b2 =>
          if o1 == o2 && w1 == w2 && eqArgN (a1, a2) == 1 then eqArgN (b1, b2) else 0
      | _ => 0
  | .load w1 e1 m1 =>
      match p.2 with
      | .load w2 e2 m2 => if w1 == w2 && e1 == e2 then eqAddrN (m1, m2) else 0
      | _ => 0
  | .addr m1 => match p.2 with | .addr m2 => eqAddrN (m1, m2) | _ => 0
  | .select c1 w1 a1 b1 t1 f1 =>
      match p.2 with
      | .select c2 w2 a2 b2 t2 f2 =>
          if c1 == c2 && w1 == w2 && eqArgN (a1, a2) == 1 && eqArgN (b1, b2) == 1 &&
             eqArgN (t1, t2) == 1 then eqArgN (f1, f2) else 0
      | _ => 0
  | .test c1 w1 a1 b1 =>
      match p.2 with
      | .test c2 w2 a2 b2 =>
          if c1 == c2 && w1 == w2 && eqArgN (a1, a2) == 1 then eqArgN (b1, b2) else 0
      | _ => 0
  | .bsr64 a1 => match p.2 with | .bsr64 a2 => eqArgN (a1, a2) | _ => 0

def eqStmtN (p : IxCC.Lir.Stmt × IxCC.Lir.Stmt) : Nat :=
  match p.1 with
  | .assign x1 r1 =>
      match p.2 with | .assign x2 r2 => if x1 == x2 then eqRhsN (r1, r2) else 0 | _ => 0
  | .limb r1 a1 op1 =>
      match p.2 with | .limb r2 a2 op2 => if r1 == r2 && a1 == a2 then eqLimbOpN (op1, op2) else 0 | _ => 0
  | .store w1 m1 a1 =>
      match p.2 with
      | .store w2 m2 a2 => if w1 == w2 && eqAddrN (m1, m2) == 1 then eqArgN (a1, a2) else 0
      | _ => 0
  | .call rs1 f1 as1 =>
      match p.2 with
      | .call rs2 f2 as2 => if f1 == f2 && eqNatsN (rs1, rs2) == 1 then eqArgsN (as1, as2) else 0
      | _ => 0

def eqStmtListN : List IxCC.Lir.Stmt × List IxCC.Lir.Stmt → Nat
  | ([], []) => 1
  | (a :: as, b :: bs) => if eqStmtN (a, b) == 1 then eqStmtListN (as, bs) else 0
  | _ => 0

def eqEdgeN (p : IxCC.Lir.Edge × IxCC.Lir.Edge) : Nat :=
  if p.1.target == p.2.target then eqArgsN (p.1.args, p.2.args) else 0

def eqTermN (p : IxCC.Lir.Term × IxCC.Lir.Term) : Nat :=
  match p.1 with
  | .jump e1 => match p.2 with | .jump e2 => eqEdgeN (e1, e2) | _ => 0
  | .br c1 w1 a1 b1 t1 f1 =>
      match p.2 with
      | .br c2 w2 a2 b2 t2 f2 =>
          if c1 == c2 && w1 == w2 && eqArgN (a1, a2) == 1 && eqArgN (b1, b2) == 1 &&
             eqEdgeN (t1, t2) == 1 then eqEdgeN (f1, f2) else 0
      | _ => 0
  | .brOvf o1 x1 a1 b1 ok1 ov1 =>
      match p.2 with
      | .brOvf o2 x2 a2 b2 ok2 ov2 =>
          if o1 == o2 && x1 == x2 && eqArgN (a1, a2) == 1 && eqArgN (b1, b2) == 1 &&
             eqEdgeN (ok1, ok2) == 1 then eqEdgeN (ov1, ov2) else 0
      | _ => 0
  | .ret as1 => match p.2 with | .ret as2 => eqArgsN (as1, as2) | _ => 0
  | .tail f1 as1 => match p.2 with | .tail f2 as2 => if f1 == f2 then eqArgsN (as1, as2) else 0 | _ => 0
  | .fail r1 => match p.2 with | .fail r2 => if r1 == r2 then 1 else 0 | _ => 0
  | .trap => match p.2 with | .trap => 1 | _ => 0

def eqOptTermN (p : Option IxCC.Lir.Term × Option IxCC.Lir.Term) : Nat :=
  match p.1 with
  | none => match p.2 with | none => 1 | _ => 0
  | some t1 => match p.2 with | some t2 => eqTermN (t1, t2) | _ => 0

def termListContainsN : List IxCC.Lir.Term × IxCC.Lir.Term → Nat
  | ([], _) => 0
  | (x :: xs, t) => if eqTermN (x, t) == 1 then 1 else termListContainsN (xs, t)

def eqConvN (p : IxCC.Lir.Conv × IxCC.Lir.Conv) : Nat :=
  match p.1 with
  | .internal => match p.2 with | .internal => 1 | _ => 0
  | .sysvExport s1 => match p.2 with | .sysvExport s2 => if s1 == s2 then 1 else 0 | _ => 0

def eqBlockN (p : IxCC.Lir.Block × IxCC.Lir.Block) : Nat :=
  if p.1.cold != p.2.cold || p.1.body.size != p.2.body.size then 0
  else if eqNatsN (p.1.params, p.2.params) == 0 then 0
  else if eqTermN (p.1.term, p.2.term) == 0 then 0
  else eqStmtListN (p.1.body.toList, p.2.body.toList)

def eqBlockListN : List IxCC.Lir.Block × List IxCC.Lir.Block → Nat
  | ([], []) => 1
  | (a :: as, b :: bs) => if eqBlockN (a, b) == 1 then eqBlockListN (as, bs) else 0
  | _ => 0

def eqFuncN (p : IxCC.Lir.Func × IxCC.Lir.Func) : Nat :=
  if p.1.results != p.2.results || p.1.blocks.size != p.2.blocks.size || p.1.name != p.2.name then 0
  else if eqConvN (p.1.conv, p.2.conv) == 0 then 0
  else if eqNatsN (p.1.params, p.2.params) == 0 then 0
  else eqBlockListN (p.1.blocks.toList, p.2.blocks.toList)

def eqOptFuncN (p : Option IxCC.Lir.Func × Option IxCC.Lir.Func) : Nat :=
  match p.1 with
  | none => match p.2 with | none => 1 | _ => 0
  | some f1 => match p.2 with | some f2 => eqFuncN (f1, f2) | _ => 0

def eqFuncListN : List IxCC.Lir.Func × List IxCC.Lir.Func → Nat
  | ([], []) => 1
  | (a :: as, b :: bs) => if eqFuncN (a, b) == 1 then eqFuncListN (as, bs) else 0
  | _ => 0

def eqProgramN (p : IxCC.Lir.Program × IxCC.Lir.Program) : Nat :=
  if p.1.main != p.2.main || p.1.funcs.size != p.2.funcs.size then 0
  else eqFuncListN (p.1.funcs.toList, p.2.funcs.toList)

private def mergeNatFuel : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
      if x ≤ y then x :: mergeNatFuel fuel xs (y :: ys)
      else y :: mergeNatFuel fuel (x :: xs) ys

private def splitNat : List Nat → List Nat × List Nat
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
      let (a, b) := splitNat rest
      (x :: a, y :: b)

private def sortNatFuel : Nat → List Nat → List Nat
  | 0, xs => xs
  | _, [] => []
  | _, [x] => [x]
  | fuel + 1, xs =>
      let (a, b) := splitNat xs
      let sa := sortNatFuel fuel a
      let sb := sortNatFuel fuel b
      mergeNatFuel (sa.length + sb.length + 1) sa sb

def sortNat (xs : List Nat) : List Nat :=
  sortNatFuel (xs.length + 1) xs

private def arrMapHeadAux {α : Type} : List (List α) → List (Option α)
  | [] => []
  | x :: xs => x.head? :: arrMapHeadAux xs

def arrMapHead {α : Type} (a : Array (List α)) : Array (Option α) :=
  Array.mk (arrMapHeadAux a.toList)

def arrMapFst {α β : Type} (a : Array (α × β)) : Array α :=
  Array.mk (listMapFst a.toList)

def arrMapSnd {α β : Type} (a : Array (α × β)) : Array β :=
  Array.mk (listMapSnd a.toList)

def applyShifts (ss : List (IxCC.Lir.Label × Nat)) (l : IxCC.Lir.Label) : IxCC.Lir.Label :=
  match ss with
  | [] => l
  | (cut, delta) :: rest => applyShifts rest (if l ≥ cut then l + delta else l)

def applyShiftsList (ss : List (IxCC.Lir.Label × Nat)) : List IxCC.Lir.Label → List IxCC.Lir.Label
  | [] => []
  | l :: rest => applyShifts ss l :: applyShiftsList ss rest

def findWordReg : List (IxCC.Lir.Word × IxCC.Lir.VReg) → IxCC.Lir.Word → Option IxCC.Lir.VReg
  | [], _ => none
  | (w, r) :: rest, k => if w == k then some r else findWordReg rest k

def listContainsNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => y == x || listContainsNat x ys

private def dedupNatGo (seen : List Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if listContainsNat x seen then dedupNatGo seen xs else x :: dedupNatGo (x :: seen) xs

def dedupNatFirst (xs : List Nat) : List Nat := dedupNatGo [] xs

def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => if listContainsNat x xs then dedupNat xs else x :: dedupNat xs

private def upsertLabelKey : List ((IxCC.Lir.Label × Nat) × List IxCC.Lir.VReg) →
    (IxCC.Lir.Label × Nat) → List IxCC.Lir.VReg →
    List ((IxCC.Lir.Label × Nat) × List IxCC.Lir.VReg)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
      if k'.1 == k.1 && k'.2 == k.2 then (k, v) :: rest else (k', v') :: upsertLabelKey rest k v

private def mjNoDupRegs : List IxCC.Lir.VReg → Bool
  | [] => true
  | x :: xs => !listContainsNat x xs && mjNoDupRegs xs

private def mjLookupSub (sub : List (IxCC.Lir.VReg × IxCC.Lir.Arg)) (x : IxCC.Lir.VReg) : Option IxCC.Lir.Arg :=
  match sub with
  | [] => none
  | (p, a) :: rest => if p == x then some a else mjLookupSub rest x

private def mjSubstArg (sub : List (IxCC.Lir.VReg × IxCC.Lir.Arg)) : IxCC.Lir.Arg → IxCC.Lir.Arg
  | .imm w => .imm w
  | .v x => match mjLookupSub sub x with | some a => a | none => .v x

private def mjSubstArgList (sub : List (IxCC.Lir.VReg × IxCC.Lir.Arg)) : List IxCC.Lir.Arg → List IxCC.Lir.Arg
  | [] => []
  | a :: rest => mjSubstArg sub a :: mjSubstArgList sub rest

private def mjSubstAddr? (sub : List (IxCC.Lir.VReg × IxCC.Lir.Arg)) (m : IxCC.Lir.Addr) : Option IxCC.Lir.Addr :=
  let baseOpt : Option (Option IxCC.Lir.Base) :=
    match m.base with
    | none => some none
    | some .ctx => some (some .ctx)
    | some (.v x) =>
        match mjLookupSub sub x with
        | none => some (some (.v x))
        | some (.v y) => some (some (.v y))
        | some (.imm _) => none
  match baseOpt with
  | none => none
  | some base' =>
      let idxOpt : Option (Option (IxCC.Lir.VReg × IxCC.X86.Scale)) :=
        match m.index with
        | none => some none
        | some (x, s) =>
            match mjLookupSub sub x with
            | none => some (some (x, s))
            | some (.v y) => some (some (y, s))
            | some (.imm _) => none
      match idxOpt with
      | none => none
      | some idx' => some { m with base := base', index := idx' }

private def mjSubstStoreStmt? (sub : List (IxCC.Lir.VReg × IxCC.Lir.Arg)) : IxCC.Lir.Stmt → Option IxCC.Lir.Stmt
  | .store w m a =>
      match mjSubstAddr? sub m with
      | none => none
      | some m' => some (.store w m' (mjSubstArg sub a))
  | _ => none

private def mjSubstStmts? (sub : List (IxCC.Lir.VReg × IxCC.Lir.Arg)) : List IxCC.Lir.Stmt → Option (List IxCC.Lir.Stmt)
  | [] => some []
  | s :: rest =>
      match mjSubstStoreStmt? sub s with
      | none => none
      | some s' =>
          match mjSubstStmts? sub rest with
          | none => none
          | some rest' => some (s' :: rest')

private def mjSubstEdge (sub : List (IxCC.Lir.VReg × IxCC.Lir.Arg)) (e : IxCC.Lir.Edge) : IxCC.Lir.Edge :=
  { e with args := mjSubstArgList sub e.args }

private def mjSubstTerm? (sub : List (IxCC.Lir.VReg × IxCC.Lir.Arg)) : IxCC.Lir.Term → Option IxCC.Lir.Term
  | .jump e => some (.jump (mjSubstEdge sub e))
  | .br c w a b t f =>
      some (.br c w (mjSubstArg sub a) (mjSubstArg sub b) (mjSubstEdge sub t) (mjSubstEdge sub f))
  | .ret as => some (.ret (mjSubstArgList sub as))
  | .tail g as => some (.tail g (mjSubstArgList sub as))
  | .fail r => some (.fail r)
  | .trap => some .trap
  | .brOvf .. => none

private def listDisjointNat (ps : List IxCC.Lir.VReg) : List IxCC.Lir.VReg → Bool
  | [] => true
  | x :: xs => !listContainsNat x ps && listDisjointNat ps xs

private def stmtsDisjointNat (ps : List IxCC.Lir.VReg) : List IxCC.Lir.Stmt → Bool
  | [] => true
  | s :: rest => listDisjointNat ps s.uses && stmtsDisjointNat ps rest

private def blkDisjointNat (ps : List IxCC.Lir.VReg) (blk : IxCC.Lir.Block) : Bool :=
  stmtsDisjointNat ps blk.body.toList &&
  listDisjointNat ps blk.term.uses &&
  listDisjointNat ps blk.term.edgeUses

private def paramsLocalToClean (F : IxCC.Lir.Func) (b : IxCC.Lir.Label) (ps : List IxCC.Lir.VReg) : Bool :=
  if ps.isEmpty then true
  else
    let n := F.blocks.size
    let rec go : Nat → Nat → Bool
      | 0, _ => true
      | rem + 1, u =>
          if u ≥ n then true
          else if u == b then go rem (u + 1)
          else match F.blocks[u]? with
          | none => go rem (u + 1)
          | some blk => blkDisjointNat ps blk && go rem (u + 1)
    go n 0

private def paramsUnusedClean (F : IxCC.Lir.Func) (ps : List IxCC.Lir.VReg) : Bool :=
  if ps.isEmpty then true
  else
    let n := F.blocks.size
    let rec go : Nat → Nat → Bool
      | 0, _ => true
      | rem + 1, u =>
          if u ≥ n then true
          else match F.blocks[u]? with
          | none => go rem (u + 1)
          | some blk => blkDisjointNat ps blk && go rem (u + 1)
    go n 0

private def edgesNoTarget (b : IxCC.Lir.Label) : List IxCC.Lir.Edge → Bool
  | [] => true
  | e :: rest => e.target != b && edgesNoTarget b rest

private def isSolePredClean (F : IxCC.Lir.Func) (a b : IxCC.Lir.Label) : Bool :=
  let n := F.blocks.size
  let rec go : Nat → Nat → Bool
    | 0, _ => true
    | rem + 1, u =>
        if u ≥ n then true
        else if u == a then go rem (u + 1)
        else match F.blocks[u]? with
        | none => go rem (u + 1)
        | some blk => edgesNoTarget b blk.term.edges && go rem (u + 1)
  go n 0

private def edgesSameBackDir (a b : IxCC.Lir.Label) : List IxCC.Lir.Edge → Bool
  | [] => true
  | e :: rest => (decide (e.target ≤ a) == decide (e.target ≤ b)) && edgesSameBackDir a b rest

private def edgesStrictForward (b : IxCC.Lir.Label) : List IxCC.Lir.Edge → Bool
  | [] => true
  | e :: rest => decide (b < e.target) && edgesStrictForward b rest

private def argsAnyImm : List IxCC.Lir.Arg → Bool
  | [] => false
  | .imm _ :: _ => true
  | .v _ :: rest => argsAnyImm rest

def mergeJumpModeClean (F : IxCC.Lir.Func) (a b : IxCC.Lir.Label) : Option Bool :=
  if !(a < b) then none
  else match F.blocks[a]? with
  | none => none
  | some blkA =>
      match F.blocks[b]? with
      | none => none
      | some blkB =>
          match blkA.term with
          | .jump { target := b', args := jArgs } =>
              if b' == b && edgesSameBackDir a b blkB.term.edges then
                if jArgs.length == blkB.params.length && paramsUnusedClean F blkB.params && isSolePredClean F a b then
                  some true
                else if jArgs.length == blkB.params.length &&
                        mjNoDupRegs blkB.params &&
                        paramsLocalToClean F b blkB.params &&
                        (mjSubstStmts? (blkB.params.zip jArgs) blkB.body.toList).isSome &&
                        (mjSubstTerm? (blkB.params.zip jArgs) blkB.term).isSome then
                  some false
                else none
              else none
          | _ => none

private def deadTrapBlockClean : IxCC.Lir.Block :=
  { params := [], body := #[], term := .trap, cold := true }

def buildMergedJumpFuncClean (F : IxCC.Lir.Func) (a b : IxCC.Lir.Label) (clearB : Bool) : IxCC.Lir.Func :=
  match F.blocks[a]? with
  | none => F
  | some blkA =>
      match F.blocks[b]? with
      | none => F
      | some blkB =>
          let merged : IxCC.Lir.Block :=
            if clearB then
              { blkA with body := blkA.body ++ blkB.body, term := blkB.term }
            else
              match blkA.term with
              | .jump { args := jArgs, .. } =>
                  let sub := blkB.params.zip jArgs
                  match mjSubstStmts? sub blkB.body.toList with
                  | none => blkA
                  | some body' =>
                      match mjSubstTerm? sub blkB.term with
                      | none => blkA
                      | some term' =>
                          { blkA with body := blkA.body ++ body'.toArray, term := term' }
              | _ => blkA
          let bs1 := F.blocks.set! a merged
          let bs2 := if clearB then bs1.set! b deadTrapBlockClean else bs1
          { F with blocks := bs2 }

def mergeJumpSiteClean (p : IxCC.Lir.Program) (fi : IxCC.Lir.FunId) (a b : IxCC.Lir.Label) : Option IxCC.Lir.Program :=
  match p.funcs[fi]? with
  | none => none
  | some F =>
      match mergeJumpModeClean F a b with
      | none => none
      | some clearB =>
          some { p with funcs := p.funcs.set! fi (buildMergedJumpFuncClean F a b clearB) }

/-! ## Fast `O(V + E)` Cooper–Harvey–Kennedy Dominators & Euler Tour (`FastDom`) -/

private def fdSetNatAt (arr : Array Nat) (idx val : Nat) : Array Nat :=
  if h : idx < arr.size then arr.set idx val h else arr

private def fdGetNatAt (arr : Array Nat) (idx defaultVal : Nat) : Nat :=
  if h : idx < arr.size then arr[idx] else defaultVal

private def fdSetBoolAt (arr : Array Bool) (idx : Nat) (val : Bool) : Array Bool :=
  if h : idx < arr.size then arr.set idx val h else arr

private def fdCountEdgesBlocks (blocks : Array IxCC.Lir.Block) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, b, acc =>
      match blocks[b]? with
      | some blk => fdCountEdgesBlocks blocks rem (b + 1) (acc + blk.term.edges.length)
      | none => acc

private def fdPostorderDfs (blocks : Array IxCC.Lir.Block) (n : Nat) :
    Nat → List (IxCC.Lir.Label × List IxCC.Lir.Label) → Array Bool → Array IxCC.Lir.Label →
    Array IxCC.Lir.Label
  | 0, _, _, post => post
  | _, [], _, post => post
  | fuel + 1, (b, []) :: rest, visited, post =>
      fdPostorderDfs blocks n fuel rest visited (post.push b)
  | fuel + 1, (b, s :: ss) :: rest, visited, post =>
      if s < n then
        if hv : s < visited.size then
          if !visited[s] then
            let succs := match blocks[s]? with | some blk => blk.term.succs | none => []
            fdPostorderDfs blocks n fuel ((s, succs) :: (b, ss) :: rest) (visited.set s true hv) post
          else
            fdPostorderDfs blocks n fuel ((b, ss) :: rest) visited post
        else fdPostorderDfs blocks n fuel ((b, ss) :: rest) visited post
      else fdPostorderDfs blocks n fuel ((b, ss) :: rest) visited post

private def fdReachablePushSuccs (n : Nat) (work : List IxCC.Lir.Label)
    (visited : Array Bool) (cnt : Nat) :
    List IxCC.Lir.Label → List IxCC.Lir.Label × Array Bool × Nat
  | [] => (work, visited, cnt)
  | s :: ss =>
      if s < n then
        if hv : s < visited.size then
          if !visited[s] then
            fdReachablePushSuccs n (s :: work) (visited.set s true hv) (cnt + 1) ss
          else
            fdReachablePushSuccs n work visited cnt ss
        else fdReachablePushSuccs n work visited cnt ss
      else fdReachablePushSuccs n work visited cnt ss

private def fdReachableDfs (blocks : Array IxCC.Lir.Block) (n : Nat) :
    Nat → List IxCC.Lir.Label → Array Bool → Nat → Array Bool × Nat
  | 0, _, visited, cnt => (visited, cnt)
  | _, [], visited, cnt => (visited, cnt)
  | fuel + 1, b :: work, visited, cnt =>
      let succs := match blocks[b]? with | some blk => blk.term.succs | none => []
      let (work', visited', cnt') := fdReachablePushSuccs n work visited cnt succs
      fdReachableDfs blocks n fuel work' visited' cnt'

/-- `O(V + E)` reachability from entry block `0`, returning `(visited, reachCount)`. -/
def fastReachable (f : IxCC.Lir.Func) : Array Bool × Nat :=
  let n := f.blocks.size
  if n == 0 then (Array.replicate 0 false, 0)
  else
    let visited0 := fdSetBoolAt (Array.replicate n false) 0 true
    fdReachableDfs f.blocks n (n + 1) [0] visited0 1

private def fdBuildRpoAndIdx (post : Array IxCC.Lir.Label) (m : Nat) :
    Nat → Nat → Array IxCC.Lir.Label → Array Nat → Array IxCC.Lir.Label × Array Nat
  | 0, _, order, rpoIdx => (order, rpoIdx)
  | rem + 1, i, order, rpoIdx =>
      let pIdx := m - 1 - i
      match post[pIdx]? with
      | some b =>
          fdBuildRpoAndIdx post m rem (i + 1) (order.push b) (fdSetNatAt rpoIdx b i)
      | none => (order, rpoIdx)

private def fdPushRpoPredsSuccs (rpoIdx : Array Nat) (uRpo : Nat)
    (rpoPreds : Array (List Nat)) : List IxCC.Lir.Label → Array (List Nat)
  | [] => rpoPreds
  | v :: rest =>
      let rpoPreds' :=
        if hv : v < rpoIdx.size then
          let vRpo := rpoIdx[v]
          if hr : vRpo < rpoPreds.size then
            rpoPreds.set vRpo (uRpo :: rpoPreds[vRpo]) hr
          else rpoPreds
        else rpoPreds
      fdPushRpoPredsSuccs rpoIdx uRpo rpoPreds' rest

private def fdBuildRpoPreds (blocks : Array IxCC.Lir.Block) (order : Array IxCC.Lir.Label)
    (rpoIdx : Array Nat) : Nat → Nat → Array (List Nat) → Array (List Nat)
  | 0, _, rpoPreds => rpoPreds
  | rem + 1, uRpo, rpoPreds =>
      match order[uRpo]? with
      | some u =>
          match blocks[u]? with
          | some blk =>
              let rpoPreds' := fdPushRpoPredsSuccs rpoIdx uRpo rpoPreds blk.term.succs
              fdBuildRpoPreds blocks order rpoIdx rem (uRpo + 1) rpoPreds'
          | none => fdBuildRpoPreds blocks order rpoIdx rem (uRpo + 1) rpoPreds
      | none => rpoPreds

private def fdChkIntersect (idomRpo : Array Nat) : Nat → Nat → Nat → Nat
  | 0, f1, _ => f1
  | fuel + 1, f1, f2 =>
      if f1 == f2 then f1
      else if f1 > f2 then
        fdChkIntersect idomRpo fuel (fdGetNatAt idomRpo f1 0) f2
      else
        fdChkIntersect idomRpo fuel f1 (fdGetNatAt idomRpo f2 0)

private def fdChkMeetPreds (idomRpo : Array Nat) (m v acc : Nat) : List Nat → Nat
  | [] => acc
  | p :: rest =>
      if p == v then
        fdChkMeetPreds idomRpo m v acc rest
      else
        let pIdom := fdGetNatAt idomRpo p m
        if pIdom == m then
          fdChkMeetPreds idomRpo m v acc rest
        else if acc == m then
          fdChkMeetPreds idomRpo m v p rest
        else
          let acc' := fdChkIntersect idomRpo (2 * m) acc p
          fdChkMeetPreds idomRpo m v acc' rest

private def fdChkPass (rpoPreds : Array (List Nat)) (m : Nat) :
    Nat → Nat → Array Nat → Bool → Array Nat × Bool
  | 0, _, idomRpo, changed => (idomRpo, changed)
  | rem + 1, v, idomRpo, changed =>
      match rpoPreds[v]? with
      | some ps =>
          let newIdom := fdChkMeetPreds idomRpo m v m ps
          let curIdom := fdGetNatAt idomRpo v m
          if newIdom != curIdom then
            fdChkPass rpoPreds m rem (v + 1) (fdSetNatAt idomRpo v newIdom) true
          else
            fdChkPass rpoPreds m rem (v + 1) idomRpo changed
      | none => (idomRpo, changed)

private def fdChkFix (rpoPreds : Array (List Nat)) (m : Nat) :
    Nat → Array Nat → Option (Array Nat)
  | 0, _ => none
  | fuel + 1, idomRpo =>
      let (idom', changed) := fdChkPass rpoPreds m (m - 1) 1 idomRpo false
      if !changed then some idom'
      else fdChkFix rpoPreds m fuel idom'

private def fdPushChildAt (children : Array (List Nat)) (p v : Nat) : Array (List Nat) :=
  if hp : p < children.size then children.set p (v :: children[p]) hp else children

private def fdBuildDomChildren (idomRpo : Array Nat) :
    Nat → Nat → Array (List Nat) → Array (List Nat)
  | 0, _, children => children
  | rem + 1, v, children =>
      match idomRpo[v]? with
      | some p =>
          fdBuildDomChildren idomRpo rem (v + 1) (fdPushChildAt children p v)
      | none => children

private def fdEulerTourDfs (children : Array (List Nat)) :
    Nat → List (Nat × List Nat) → Nat → Array Nat → Array Nat → Nat × Array Nat × Array Nat
  | 0, _, timer, tin, tout => (timer, tin, tout)
  | _, [], timer, tin, tout => (timer, tin, tout)
  | fuel + 1, (u, []) :: rest, timer, tin, tout =>
      fdEulerTourDfs children fuel rest timer tin (fdSetNatAt tout u (timer - 1))
  | fuel + 1, (u, c :: cs) :: rest, timer, tin, tout =>
      let nextTimer := timer + 1
      let tin' := fdSetNatAt tin c timer
      let cKids := match children[c]? with | some ks => ks | none => []
      fdEulerTourDfs children fuel ((c, cKids) :: (u, cs) :: rest) nextTimer tin' tout

private def fdVerifyPredAncestors (tinRpo toutRpo : Array Nat) (pIn pOut : Nat) : List Nat → Bool
  | [] => true
  | uRpo :: rest =>
      match tinRpo[uRpo]?, toutRpo[uRpo]? with
      | some uIn, some uOut =>
          if pIn ≤ uIn && uOut ≤ pOut then
            fdVerifyPredAncestors tinRpo toutRpo pIn pOut rest
          else false
      | _, _ => false

private def fdVerifyDomOne (idomRpo : Array Nat) (rpoPreds : Array (List Nat))
    (tinRpo toutRpo : Array Nat) (v : Nat) : Bool :=
  match idomRpo[v]? with
  | some p =>
      if p < v then
        match tinRpo[p]?, toutRpo[p]?, rpoPreds[v]? with
        | some pIn, some pOut, some ps => fdVerifyPredAncestors tinRpo toutRpo pIn pOut ps
        | _, _, _ => false
      else false
  | none => false

private def fdVerifyDomSound (idomRpo : Array Nat) (rpoPreds : Array (List Nat))
    (tinRpo toutRpo : Array Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, v =>
      if fdVerifyDomOne idomRpo rpoPreds tinRpo toutRpo v then
        fdVerifyDomSound idomRpo rpoPreds tinRpo toutRpo rem (v + 1)
      else false

private def fdMapToBlocks (order idomRpo tinRpo toutRpo : Array Nat) :
    Nat → Nat → Array Nat → Array Nat → Array Nat → Array Nat × Array Nat × Array Nat
  | 0, _, idom, tin, tout => (idom, tin, tout)
  | rem + 1, i, idom, tin, tout =>
      match order[i]? with
      | some b =>
          let pBlk := if i == 0 then 0 else fdGetNatAt order (fdGetNatAt idomRpo i 0) 0
          let tIn := fdGetNatAt tinRpo i 0
          let tOut := fdGetNatAt toutRpo i 0
          fdMapToBlocks order idomRpo tinRpo toutRpo rem (i + 1)
            (fdSetNatAt idom b pBlk) (fdSetNatAt tin b tIn) (fdSetNatAt tout b tOut)
      | none => (idom, tin, tout)

/-- `O(V + E)` Cooper–Harvey–Kennedy dominator tree with Euler-tour `(tin, tout)` intervals
for `O(1)` dominance queries and independent `O(V + E)` soundness verification (`sound`).
Matches `IxCC.Lir.Func.dominators` / `dominates` / `idoms` 100% identically for all
reachable, unreachable, and out-of-range block labels with zero Big-Nat bitmasks. -/
structure FastDom where
  n          : Nat
  reachCount : Nat
  idom       : Array Nat
  tin        : Array Nat
  tout       : Array Nat
  sound      : Bool

private def FastDom.unsound (n : Nat) : FastDom :=
  { n, reachCount := 0, idom := Array.replicate n n, tin := Array.replicate n 0,
    tout := Array.replicate n 0, sound := false }

def FastDom.ofFunc (f : IxCC.Lir.Func) : FastDom :=
  let n := f.blocks.size
  if n == 0 then
    { n := 0, reachCount := 0
      idom := Array.replicate 0 0, tin := Array.replicate 0 0, tout := Array.replicate 0 0
      sound := true }
  else
    match f.blocks[0]? with
    | none => FastDom.unsound n
    | some blk0 =>
        let eCnt := fdCountEdgesBlocks f.blocks n 0 0
        let visited0 := fdSetBoolAt (Array.replicate n false) 0 true
        let post := fdPostorderDfs f.blocks n (2 * n + eCnt + 1) [(0, blk0.term.succs)] visited0
          (Array.mkEmpty n)
        let m := post.size
        if m == 0 || m > n then FastDom.unsound n
        else
          let (order, rpoIdx) :=
            fdBuildRpoAndIdx post m m 0 (Array.mkEmpty m) (Array.replicate n m)
          if order[0]? != some 0 then FastDom.unsound n
          else if m == 1 then
            { n, reachCount := 1
              idom := fdSetNatAt (Array.replicate n n) 0 0
              tin := Array.replicate n 0
              tout := Array.replicate n 0
              sound := true }
          else
            let rpoPreds := fdBuildRpoPreds f.blocks order rpoIdx m 0 (Array.replicate m [])
            let idom0 := fdSetNatAt (Array.replicate m m) 0 0
            match fdChkFix rpoPreds m (m * m + 2) idom0 with
            | none => FastDom.unsound n
            | some idomRpo =>
                let children := fdBuildDomChildren idomRpo (m - 1) 1 (Array.replicate m [])
                let tin0 := fdSetNatAt (Array.replicate m 0) 0 0
                let tout0 := Array.replicate m 0
                let rootKids := match children[0]? with | some ks => ks | none => []
                let (timer, tinRpo, toutRpo) :=
                  fdEulerTourDfs children (2 * m + 1) [(0, rootKids)] 1 tin0 tout0
                if timer != m then FastDom.unsound n
                else if !fdVerifyDomSound idomRpo rpoPreds tinRpo toutRpo (m - 1) 1 then
                  FastDom.unsound n
                else
                  let (idom, tin, tout) :=
                    fdMapToBlocks order idomRpo tinRpo toutRpo m 0
                      (Array.replicate n n) (Array.replicate n 0) (Array.replicate n 0)
                  { n, reachCount := m, idom, tin, tout, sound := true }

/-- `O(1)` dominance query matching `IxCC.Lir.Func.dominates` 100% identically for all
reachable, unreachable, and out-of-range block labels (failing closed if `!d.sound`). -/
def FastDom.dominates (d : FastDom) (a b : IxCC.Lir.Label) : Bool :=
  if !d.sound || a ≥ d.n || b ≥ d.n then false
  else if fdGetNatAt d.idom a d.n ≥ d.n || fdGetNatAt d.idom b d.n ≥ d.n then false
  else
    let aIn := fdGetNatAt d.tin a 0
    let bIn := fdGetNatAt d.tin b 0
    let aOut := fdGetNatAt d.tout a 0
    let bOut := fdGetNatAt d.tout b 0
    aIn ≤ bIn && bOut ≤ aOut

private def fdIdomsLoop (idom : Array Nat) (n : Nat) :
    Nat → Nat → Array (Option IxCC.Lir.Label) → Array (Option IxCC.Lir.Label)
  | 0, _, acc => acc
  | rem + 1, b, acc =>
      let v : Option IxCC.Lir.Label :=
        if b == 0 then none
        else
          let p := fdGetNatAt idom b n
          if p < n then some p else none
      fdIdomsLoop idom n rem (b + 1) (acc.push v)

/-- `O(V)` immediate dominators matching `IxCC.Lir.Func.idoms` 100% identically
(`none` for entry `0` and unreachable blocks). -/
def FastDom.idoms (d : FastDom) : Array (Option IxCC.Lir.Label) :=
  if !d.sound then Array.replicate d.n none
  else fdIdomsLoop d.idom d.n d.n 0 (Array.mkEmpty d.n)

private def fdDomTreeChildrenRev (idom : Array Nat) (n : Nat) :
    Nat → Array (List IxCC.Lir.Label) → Array (List IxCC.Lir.Label)
  | 0, ch => ch
  | b + 1, ch =>
      if b == 0 then ch
      else
        let p := fdGetNatAt idom b n
        let ch' := if p < n then fdPushChildAt ch p b else ch
        fdDomTreeChildrenRev idom n b ch'

/-- `O(V)` dominator-tree child lists in ascending block-id order. -/
def FastDom.domTreeChildren (d : FastDom) : Array (List IxCC.Lir.Label) :=
  if !d.sound then Array.replicate d.n []
  else fdDomTreeChildrenRev d.idom d.n d.n (Array.replicate d.n [])

/-! ## Zero-closure pure-Bool LIR WellFormed checker (mirrors `IxCC.Lir.WellFormed` exactly) -/

private def wfCheckAddrs : List IxCC.Lir.Addr → Bool
  | [] => true
  | m :: rest => IxCC.Lir.fitsI32 m.disp && wfCheckAddrs rest

private def wfCheckEdges (f : IxCC.Lir.Func) (preds : Array Nat) (multi : Bool) : List IxCC.Lir.Edge → Bool
  | [] => true
  | e :: rest =>
      match f.blocks[e.target]? with
      | none => false
      | some target =>
          e.target != 0 &&
          e.args.length == target.params.length &&
          !(multi && preds[e.target]! ≥ 2) &&
          wfCheckEdges f preds multi rest

private def wfCheckStmts (p : IxCC.Lir.Program) : List IxCC.Lir.Stmt → Bool
  | [] => true
  | stmt :: rest =>
      if !wfCheckAddrs stmt.addrs then false
      else
        let ok := match stmt with
          | .store w m _ => !m.hitsProtectedCtx w.bytes
          | .call rs g as =>
              match p.funcs[g]? with
              | none => false
              | some callee => as.length == callee.params.length && rs.length == callee.results
          | _ => true
        ok && wfCheckStmts p rest

private def wfCheckTerm (p : IxCC.Lir.Program) (f : IxCC.Lir.Func) : IxCC.Lir.Term → Bool
  | .ret as => as.length == f.results
  | .tail g as =>
      match p.funcs[g]? with
      | none => false
      | some callee => as.length == callee.params.length && callee.results == f.results
  | _ => true

def checkFuncShapeClean (p : IxCC.Lir.Program) (f : IxCC.Lir.Func) : Bool :=
  let n := f.blocks.size
  if n == 0 then false
  else if !f.blocks[0]!.params.isEmpty then false
  else
    let preds := f.predCounts
    let rec go : Nat → Nat → Bool
      | 0, _ => true
      | rem + 1, b =>
          if b ≥ n then true
          else
            let blk := f.blocks[b]!
            let edges := blk.term.edges
            if !wfCheckEdges f preds (edges.length ≥ 2) edges then false
            else if !wfCheckStmts p blk.body.toList then false
            else if !wfCheckTerm p f blk.term then false
            else go rem (b + 1)
    go n 0

private def wfTopList (m : Nat) : List IxCC.Lir.VReg → Nat
  | [] => m
  | x :: xs => wfTopList (max m (x + 1)) xs

private def wfDefBoundStmts (m : Nat) : List IxCC.Lir.Stmt → Nat
  | [] => m
  | s :: rest => wfDefBoundStmts (wfTopList m s.defs) rest

private def wfDefBoundBlks (m : Nat) : List IxCC.Lir.Block → Nat
  | [] => m
  | blk :: rest =>
      let m1 := wfTopList m blk.params
      let m2 := wfDefBoundStmts m1 blk.body.toList
      wfDefBoundBlks (wfTopList m2 blk.term.defs) rest

def defBoundClean (f : IxCC.Lir.Func) : Nat :=
  wfDefBoundBlks (wfTopList 0 f.params) f.blocks.toList

private def wfDefOne (sentinel : Nat) (defBlk defPos : Array Nat) (x : IxCC.Lir.VReg)
    (b pos : Nat) : Option (Array Nat × Array Nat) :=
  if hx : x < defBlk.size then
    if defBlk[x] != sentinel then none
    else some (defBlk.set x b hx, fdSetNatAt defPos x pos)
  else none

private def wfDefList (sentinel : Nat) (defBlk defPos : Array Nat) (b pos : Nat) :
    List IxCC.Lir.VReg → Option (Array Nat × Array Nat)
  | [] => some (defBlk, defPos)
  | x :: xs =>
      match wfDefOne sentinel defBlk defPos x b pos with
      | none => none
      | some (db', dp') => wfDefList sentinel db' dp' b pos xs

private def wfDefStmts (sentinel : Nat) (defBlk defPos : Array Nat) (b i : Nat) :
    List IxCC.Lir.Stmt → Option (Array Nat × Array Nat)
  | [] => some (defBlk, defPos)
  | s :: rest =>
      match wfDefList sentinel defBlk defPos b (2 * i + 2) s.defs with
      | none => none
      | some (db', dp') => wfDefStmts sentinel db' dp' b (i + 1) rest

private def wfDefBlocks (f : IxCC.Lir.Func) (n sentinel : Nat) :
    Nat → Nat → Array Nat → Array Nat → Option (Array Nat × Array Nat)
  | 0, _, defBlk, defPos => some (defBlk, defPos)
  | rem + 1, b, defBlk, defPos =>
      if b ≥ n then some (defBlk, defPos)
      else
        let blk := f.blocks[b]!
        match wfDefList sentinel defBlk defPos b 0 blk.params with
        | none => none
        | some (db1, dp1) =>
            match wfDefStmts sentinel db1 dp1 b 0 blk.body.toList with
            | none => none
            | some (db2, dp2) =>
                match wfDefList sentinel db2 dp2 b (2 * blk.body.size + 2) blk.term.defs with
                | none => none
                | some (db3, dp3) => wfDefBlocks f n sentinel rem (b + 1) db3 dp3

private def wfCheckUse (n : Nat) (defBlk defPos tin tout : Array Nat)
    (b tbIn tbOut pos : Nat) (x : IxCC.Lir.VReg) : Bool :=
  let db := fdGetNatAt defBlk x n
  if db ≥ n then false
  else if db == b then fdGetNatAt defPos x pos < pos
  else
    match tin[db]?, tout[db]? with
    | some dIn, some dOut => dIn ≤ tbIn && tbOut ≤ dOut
    | _, _ => false

private def wfCheckUseList (n : Nat) (defBlk defPos tin tout : Array Nat)
    (b tbIn tbOut pos : Nat) : List IxCC.Lir.VReg → Bool
  | [] => true
  | x :: xs =>
      wfCheckUse n defBlk defPos tin tout b tbIn tbOut pos x &&
      wfCheckUseList n defBlk defPos tin tout b tbIn tbOut pos xs

private def wfCheckUseStmts (n : Nat) (defBlk defPos tin tout : Array Nat)
    (b tbIn tbOut i : Nat) : List IxCC.Lir.Stmt → Bool
  | [] => true
  | s :: rest =>
      wfCheckUseList n defBlk defPos tin tout b tbIn tbOut (2 * i + 1) s.uses &&
      wfCheckUseStmts n defBlk defPos tin tout b tbIn tbOut (i + 1) rest

private def wfCheckUseBlocks (f : IxCC.Lir.Func) (n : Nat)
    (defBlk defPos tin tout : Array Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, b =>
      if b ≥ n then true
      else
        let blk := f.blocks[b]!
        let tbIn := fdGetNatAt tin b 0
        let tbOut := fdGetNatAt tout b 0
        if !wfCheckUseStmts n defBlk defPos tin tout b tbIn tbOut 0 blk.body.toList then false
        else if !wfCheckUseList n defBlk defPos tin tout b tbIn tbOut (2 * blk.body.size + 1) blk.term.uses then false
        else if !wfCheckUseList n defBlk defPos tin tout b tbIn tbOut (2 * blk.body.size + 3) blk.term.edgeUses then false
        else wfCheckUseBlocks f n defBlk defPos tin tout rem (b + 1)

def checkFuncSsaClean (f : IxCC.Lir.Func) : Bool :=
  let n := f.blocks.size
  let dom := FastDom.ofFunc f
  if dom.reachCount != n || !dom.sound then false
  else
    let bound := defBoundClean f
    let sentinel := n + 1
    let defBlk0 := Array.replicate bound sentinel
    let defPos0 := Array.replicate bound 0
    match wfDefList sentinel defBlk0 defPos0 0 0 f.params with
    | none => false
    | some (db1, dp1) =>
        match wfDefBlocks f n sentinel n 0 db1 dp1 with
        | none => false
        | some (defBlk, defPos) => wfCheckUseBlocks f n defBlk defPos dom.tin dom.tout n 0

def checkFuncWfClean (p : IxCC.Lir.Program) (fi : IxCC.Lir.FunId) : Bool :=
  match p.funcs[fi]? with
  | none => false
  | some F => checkFuncShapeClean p F && checkFuncSsaClean F

def checkProgramClean (p : IxCC.Lir.Program) : Bool :=
  if !(p.main < p.funcs.size) then false
  else
    let n := p.funcs.size
    let rec go : Nat → Nat → Bool
      | 0, _ => true
      | rem + 1, fi =>
          if fi ≥ n then true
          else
            let f := p.funcs[fi]!
            checkFuncShapeClean p f && checkFuncSsaClean f && go rem (fi + 1)
    go n 0

private def mjRecordUse (paramSet : IxCC.Src.NatSet) (b n : Nat)
    (m : IxCC.Src.NatMap Nat) (x : IxCC.Lir.VReg) : IxCC.Src.NatMap Nat :=
  if !paramSet.contains x then m
  else
    let tag := b + 1
    match m.get? x with
    | none => m.insert x tag
    | some prev => if prev == tag then m else m.insert x (n + 1)

private def mjRecordUsesList (paramSet : IxCC.Src.NatSet) (b n : Nat)
    (m : IxCC.Src.NatMap Nat) : List IxCC.Lir.VReg → IxCC.Src.NatMap Nat
  | [] => m
  | x :: xs => mjRecordUsesList paramSet b n (mjRecordUse paramSet b n m x) xs

private def mjRecordStmts (paramSet : IxCC.Src.NatSet) (b n : Nat)
    (m : IxCC.Src.NatMap Nat) : List IxCC.Lir.Stmt → IxCC.Src.NatMap Nat
  | [] => m
  | s :: rest => mjRecordStmts paramSet b n (mjRecordUsesList paramSet b n m s.uses) rest

private def mjBuildParamUseSiteLoop (F : IxCC.Lir.Func) (paramSet : IxCC.Src.NatSet) (n : Nat) :
    Nat → Nat → IxCC.Src.NatMap Nat → IxCC.Src.NatMap Nat
  | 0, _, m => m
  | rem + 1, b, m =>
      match F.blocks[b]? with
      | none => m
      | some blk =>
          let m1 := mjRecordStmts paramSet b n m blk.body.toList
          let m2 := mjRecordUsesList paramSet b n m1 blk.term.uses
          let m3 := mjRecordUsesList paramSet b n m2 blk.term.edgeUses
          mjBuildParamUseSiteLoop F paramSet n rem (b + 1) m3

private def mjBuildParamUseSite (F : IxCC.Lir.Func) : IxCC.Src.NatMap Nat :=
  let n := F.blocks.size
  let paramSet : IxCC.Src.NatSet := F.blocks.foldl (init := .leaf) fun s blk =>
    natSetInsertList s blk.params
  if isNatMapLeaf paramSet then .leaf
  else mjBuildParamUseSiteLoop F paramSet n n 0 .leaf

private def mjParamsUnusedFast (useSite : IxCC.Src.NatMap Nat) : List IxCC.Lir.VReg → Bool
  | [] => true
  | x :: xs => (useSite.get? x).isNone && mjParamsUnusedFast useSite xs

private def mjParamsLocalFast (useSite : IxCC.Src.NatMap Nat) (b : IxCC.Lir.Label) :
    List IxCC.Lir.VReg → Bool
  | [] => true
  | x :: xs =>
      let ok := match useSite.get? x with
        | none => true
        | some tag => tag == b + 1
      ok && mjParamsLocalFast useSite b xs

private def mergeJumpModeFast (F : IxCC.Lir.Func) (predCounts : Array Nat)
    (useSite : IxCC.Src.NatMap Nat) (a b : IxCC.Lir.Label) : Option Bool :=
  if !(a < b) then none
  else match F.blocks[a]? with
  | none => none
  | some blkA =>
      match F.blocks[b]? with
      | none => none
      | some blkB =>
          match blkA.term with
          | .jump { target := b', args := jArgs } =>
              if b' == b && edgesSameBackDir a b blkB.term.edges then
                if jArgs.length == blkB.params.length &&
                   mjParamsUnusedFast useSite blkB.params &&
                   fdGetNatAt predCounts b 0 == 1 then
                  some true
                else if jArgs.length == blkB.params.length &&
                        mjNoDupRegs blkB.params &&
                        mjParamsLocalFast useSite b blkB.params &&
                        (mjSubstStmts? (blkB.params.zip jArgs) blkB.body.toList).isSome &&
                        (mjSubstTerm? (blkB.params.zip jArgs) blkB.term).isSome then
                  some false
                else none
              else none
          | _ => none

private def mjFindSiteLoop1 (F : IxCC.Lir.Func) (predCounts : Array Nat)
    (useSite : IxCC.Src.NatMap Nat) (n : Nat) :
    Nat → Nat → Option (IxCC.Lir.Label × IxCC.Lir.Label)
  | 0, _ => none
  | rem + 1, a =>
      if a ≥ n then none
      else
        let hit : Option (IxCC.Lir.Label × IxCC.Lir.Label) :=
          match F.blocks[a]? with
          | none => none
          | some blkA =>
              if blkA.cold then none
              else match blkA.term with
              | .jump { target := b, args := jArgs } =>
                  match F.blocks[b]? with
                  | none => none
                  | some blkB =>
                      if blkA.body.size + blkB.body.size ≤ 64 then
                        match mergeJumpModeFast F predCounts useSite a b with
                        | some true => some (a, b)
                        | some false =>
                            if blkB.body.size ≤ 16 && blkB.term.edges.length ≤ 1 then some (a, b)
                            else if blkB.body.isEmpty && !blkB.params.isEmpty &&
                                    argsAnyImm jArgs &&
                                    edgesStrictForward b blkB.term.edges &&
                                    mjParamsLocalFast useSite b blkB.params then
                              match blkB.term with
                              | .br _ _ _ _ _ _ => some (a, b)
                              | _ => none
                            else none
                        | none => none
                      else none
              | _ => none
        match hit with
        | some r => some r
        | none => mjFindSiteLoop1 F predCounts useSite n rem (a + 1)

def findMergeJumpSiteClean (F : IxCC.Lir.Func) : Option (IxCC.Lir.Label × IxCC.Lir.Label) :=
  let n := F.blocks.size
  if n ≤ 1 then none
  else
    let predCounts := F.predCounts
    let useSite := mjBuildParamUseSite F
    mjFindSiteLoop1 F predCounts useSite n n 0


section Sym
def dispWordClean (d : Int) : IxCC.Lir.Word :=
  if d ≥ 0 then UInt64.ofNat d.toNat
  else 0 - UInt64.ofNat (-d).toNat

open IxCC
open IxCC.Lir.Opt (isPow2 checkMagicSimple checkMagicAddShift checkMagic32 checkMagic32AddShift findPow2 Magic64 Magic32 magicU64 magicU32)

open IxCC.Lir (VReg Width Ext Base Addr Arg Cond BinOp Ovf LimbOp Rhs Word Env
  sext sarWord rolWord rorWord shiftMask loadWord)

/-! ## Condition helpers -/

/-- Logical negation of a Lir condition: `(condNegate c).holds w a b = !(c.holds w a b)`. -/
def condNegate : Cond → Cond
  | .eq => .ne
  | .ne => .eq
  | .ult => .uge
  | .ule => .ugt
  | .ugt => .ule
  | .uge => .ult
  | .slt => .sge
  | .sle => .sgt
  | .sgt => .sle
  | .sge => .slt
  | .tz => .tnz
  | .tnz => .tz

/-- Operand-swapped condition: `(condSwap c).holds w b a = c.holds w a b`. -/
def condSwap : Cond → Cond
  | .eq => .eq
  | .ne => .ne
  | .ult => .ugt
  | .ule => .uge
  | .ugt => .ult
  | .uge => .ule
  | .slt => .sgt
  | .sle => .sge
  | .sgt => .slt
  | .sge => .sle
  | .tz => .tz
  | .tnz => .tnz

/-- Reflexive evaluation of `c.holds w a a`, when constant for all `a`. -/
def condReflVal : Cond → Option Bool
  | .eq | .ule | .uge | .sle | .sge => some true
  | .ne | .ult | .ugt | .slt | .sgt => some false
  | .tz | .tnz => none

/-- Whether `o` is commutative on its two word operands. -/
def binOpIsComm : BinOp → Bool
  | .add | .mul | .and | .or | .xor => true
  | _ => false

/-- Whether `o` is total (never returns `none` on any pair of words). -/
def binOpIsTotal : BinOp → Bool
  | .udiv | .urem => false
  | _ => true

/-! ## Symbolic expressions -/

/-- Pure symbolic expressions over segment-entry source registers (`reg x`),
the pinned context register (`ctx`), constants (`imm w`), arithmetic/bit/limb
operations, and segment memory snapshots (`load snapId`). -/
inductive SymExpr where
  | reg (x : VReg)
  | imm (w : Word)
  | ctx
  | bin (o : BinOp) (w : Width) (a b : SymExpr)
  | select (c : Cond) (w : Width) (a b t f : SymExpr)
  | test (c : Cond) (w : Width) (a b : SymExpr)
  | bsr64 (a : SymExpr)
  | mulHi (a b : SymExpr)
  | divQ (hi lo d : SymExpr)
  | divR (hi lo d : SymExpr)
  | addCLo (a b c : SymExpr)
  | addCHi (a b c : SymExpr)
  | subBLo (a b c : SymExpr)
  | subBHi (a b c : SymExpr)
  | load (snap : Nat) (w : Width) (e : Ext) (addr : SymExpr)
  deriving Inhabited

def SymExpr.beq (e1 e2 : SymExpr) : Bool :=
  match e1 with
  | .reg x1 => match e2 with | .reg x2 => x1 == x2 | _ => false
  | .imm w1 => match e2 with | .imm w2 => w1 == w2 | _ => false
  | .ctx => match e2 with | .ctx => true | _ => false
  | .bin o1 w1 a1 b1 => match e2 with | .bin o2 w2 a2 b2 => o1 == o2 && w1 == w2 && a1.beq a2 && b1.beq b2 | _ => false
  | .select c1 w1 a1 b1 t1 f1 => match e2 with | .select c2 w2 a2 b2 t2 f2 => c1 == c2 && w1 == w2 && a1.beq a2 && b1.beq b2 && t1.beq t2 && f1.beq f2 | _ => false
  | .test c1 w1 a1 b1 => match e2 with | .test c2 w2 a2 b2 => c1 == c2 && w1 == w2 && a1.beq a2 && b1.beq b2 | _ => false
  | .bsr64 a1 => match e2 with | .bsr64 a2 => a1.beq a2 | _ => false
  | .mulHi a1 b1 => match e2 with | .mulHi a2 b2 => a1.beq a2 && b1.beq b2 | _ => false
  | .divQ h1 l1 d1 => match e2 with | .divQ h2 l2 d2 => h1.beq h2 && l1.beq l2 && d1.beq d2 | _ => false
  | .divR h1 l1 d1 => match e2 with | .divR h2 l2 d2 => h1.beq h2 && l1.beq l2 && d1.beq d2 | _ => false
  | .addCLo a1 b1 c1 => match e2 with | .addCLo a2 b2 c2 => a1.beq a2 && b1.beq b2 && c1.beq c2 | _ => false
  | .addCHi a1 b1 c1 => match e2 with | .addCHi a2 b2 c2 => a1.beq a2 && b1.beq b2 && c1.beq c2 | _ => false
  | .subBLo a1 b1 c1 => match e2 with | .subBLo a2 b2 c2 => a1.beq a2 && b1.beq b2 && c1.beq c2 | _ => false
  | .subBHi a1 b1 c1 => match e2 with | .subBHi a2 b2 c2 => a1.beq a2 && b1.beq b2 && c1.beq c2 | _ => false
  | .load s1 w1 e1 a1 => match e2 with | .load s2 w2 e2 a2 => s1 == s2 && w1 == w2 && e1 == e2 && a1.beq a2 | _ => false

instance : BEq SymExpr := ⟨SymExpr.beq⟩


/-- Memory snapshots indexed by snapshot id (`0` is segment entry `mem₀`). -/
abbrev MemSnaps := Nat → X86.Memory

/-- Whether a `SymExpr` contains no memory loads (valid across block boundaries). -/
def SymExpr.isMemFree : SymExpr → Bool
  | .reg _ | .imm _ | .ctx => true
  | .bin _ _ a b | .test _ _ a b | .mulHi a b => a.isMemFree && b.isMemFree
  | .select _ _ a b t f => a.isMemFree && b.isMemFree && t.isMemFree && f.isMemFree
  | .bsr64 a => a.isMemFree
  | .divQ a b c | .divR a b c | .addCLo a b c | .addCHi a b c
  | .subBLo a b c | .subBHi a b c => a.isMemFree && b.isMemFree && c.isMemFree
  | .load .. => false

/-- Whether a `SymExpr` is guaranteed to succeed (`some _`) whenever all of its
referenced registers are defined in `ρ` (no loads, no partial divisions/bsr). -/
def SymExpr.isTotal : SymExpr → Bool
  | .reg _ | .imm _ | .ctx => true
  | .bin o w a b =>
      a.isTotal && b.isTotal &&
      (binOpIsTotal o || match b with | .imm k => w.truncate k != 0 | _ => false)
  | .select _ _ a b t f => a.isTotal && b.isTotal && t.isTotal && f.isTotal
  | .test _ _ a b => a.isTotal && b.isTotal
  | .bsr64 a => match a with | .imm k => k != 0 | _ => false
  | .mulHi a b => a.isTotal && b.isTotal
  | .addCLo a b c | .addCHi a b c | .subBLo a b c | .subBHi a b c =>
      a.isTotal && b.isTotal && c.isTotal
  | .divQ .. | .divR .. | .load .. => false

/-- All source registers referenced by a `SymExpr`. -/
def SymExpr.vars : SymExpr → List VReg
  | .reg x => [x]
  | .imm _ | .ctx => []
  | .bin _ _ a b | .test _ _ a b | .mulHi a b => a.vars ++ b.vars
  | .select _ _ a b t f => a.vars ++ b.vars ++ t.vars ++ f.vars
  | .bsr64 a | .load _ _ _ a => a.vars
  | .divQ a b c | .divR a b c | .addCLo a b c | .addCHi a b c
  | .subBLo a b c | .subBHi a b c => a.vars ++ b.vars ++ c.vars

/-- Bounded-budget AST size check: returns `some rem` iff `e` has at most `budget` nodes.
Never visits more than `budget` nodes, preventing exponential traversal on DAG-shared trees. -/
def SymExpr.sizeLe : Nat → SymExpr → Option Nat
  | 0, _ => none
  | b + 1, .reg _ | b + 1, .imm _ | b + 1, .ctx => some b
  | b + 1, .bin _ _ x y | b + 1, .test _ _ x y | b + 1, .mulHi x y =>
      match sizeLe b x with | some b1 => sizeLe b1 y | none => none
  | b + 1, .select _ _ a c t f =>
      match sizeLe b a with
      | none => none
      | some b1 => match sizeLe b1 c with
        | none => none
        | some b2 => match sizeLe b2 t with
          | none => none
          | some b3 => sizeLe b3 f
  | b + 1, .bsr64 a | b + 1, .load _ _ _ a => sizeLe b a
  | b + 1, .divQ x y z | b + 1, .divR x y z
  | b + 1, .addCLo x y z | b + 1, .addCHi x y z
  | b + 1, .subBLo x y z | b + 1, .subBHi x y z =>
      match sizeLe b x with
      | none => none
      | some b1 => match sizeLe b1 y with
        | none => none
        | some b2 => sizeLe b2 z

/-- Whether `e` fits within `cap` AST nodes (linear in `cap`). -/
def SymExpr.fitsSize (cap : Nat) (e : SymExpr) : Bool :=
  (SymExpr.sizeLe cap e).isSome

/-- Substitute source registers via `f` (used across edges and calls). -/
def SymExpr.subst (f : VReg → SymExpr) : SymExpr → SymExpr
  | .reg x => f x
  | .imm w => .imm w
  | .ctx => .ctx
  | .bin o w a b => .bin o w (a.subst f) (b.subst f)
  | .select c w a b t e => .select c w (a.subst f) (b.subst f) (t.subst f) (e.subst f)
  | .test c w a b => .test c w (a.subst f) (b.subst f)
  | .bsr64 a => .bsr64 (a.subst f)
  | .mulHi a b => .mulHi (a.subst f) (b.subst f)
  | .divQ a b c => .divQ (a.subst f) (b.subst f) (c.subst f)
  | .divR a b c => .divR (a.subst f) (b.subst f) (c.subst f)
  | .addCLo a b c => .addCLo (a.subst f) (b.subst f) (c.subst f)
  | .addCHi a b c => .addCHi (a.subst f) (b.subst f) (c.subst f)
  | .subBLo a b c => .subBLo (a.subst f) (b.subst f) (c.subst f)
  | .subBHi a b c => .subBHi (a.subst f) (b.subst f) (c.subst f)
  | .load s w e a => .load s w e (a.subst f)

/-- First-order substitution through `env : Src.NatMap SymExpr` (zero closure constructors). -/
def SymExpr.substEnv (env : Src.NatMap SymExpr) : SymExpr → SymExpr
  | .reg x => env.getD x (.reg x)
  | .imm w => .imm w
  | .ctx => .ctx
  | .bin o w a b => .bin o w (a.substEnv env) (b.substEnv env)
  | .select c w a b t e => .select c w (a.substEnv env) (b.substEnv env) (t.substEnv env) (e.substEnv env)
  | .test c w a b => .test c w (a.substEnv env) (b.substEnv env)
  | .bsr64 a => .bsr64 (a.substEnv env)
  | .mulHi a b => .mulHi (a.substEnv env) (b.substEnv env)
  | .divQ a b c => .divQ (a.substEnv env) (b.substEnv env) (c.substEnv env)
  | .divR a b c => .divR (a.substEnv env) (b.substEnv env) (c.substEnv env)
  | .addCLo a b c => .addCLo (a.substEnv env) (b.substEnv env) (c.substEnv env)
  | .addCHi a b c => .addCHi (a.substEnv env) (b.substEnv env) (c.substEnv env)
  | .subBLo a b c => .subBLo (a.substEnv env) (b.substEnv env) (c.substEnv env)
  | .subBHi a b c => .subBHi (a.substEnv env) (b.substEnv env) (c.substEnv env)
  | .load s w e a => .load s w e (a.substEnv env)

def findSymVReg : List (SymExpr × VReg) → SymExpr → Option VReg
  | [], _ => none
  | (se, r) :: rest, e => if se == e then some r else findSymVReg rest e

/-! ## Ordering & canonical normalization -/

private def tagOf : SymExpr → Nat
  | .reg _ => 0 | .ctx => 1 | .bin .. => 2 | .select .. => 3
  | .test .. => 4 | .bsr64 _ => 5 | .mulHi .. => 6 | .divQ .. => 7
  | .divR .. => 8 | .addCLo .. => 9 | .addCHi .. => 10 | .subBLo .. => 11
  | .subBHi .. => 12 | .load .. => 13 | .imm _ => 14

private def widthTag : Width → Nat
  | .w8 => 0 | .w16 => 1 | .w32 => 2 | .w64 => 3

private def extTag : Ext → Nat
  | .zero => 0 | .sign => 1

private def binOpTag : BinOp → Nat
  | .add => 0 | .sub => 1 | .and => 2 | .or => 3 | .xor => 4 | .mul => 5
  | .shl => 6 | .shr => 7 | .sar => 8 | .rol => 9 | .ror => 10 | .udiv => 11 | .urem => 12

private def condTag : Cond → Nat
  | .eq => 0 | .ne => 1 | .ult => 2 | .ule => 3 | .ugt => 4 | .uge => 5
  | .slt => 6 | .sle => 7 | .sgt => 8 | .sge => 9 | .tz => 10 | .tnz => 11

private def lexCmp (o1 o2 : Ordering) : Ordering :=
  match o1 with
  | .eq => o2
  | o => o

/-- Deterministic total ordering on `SymExpr` placing `.imm` last (so commutative
normalization places constants on the right). 1-arg pair signature keeps `PtrEq` arity-2/3
discovery from scanning this large total-order comparator. -/
def SymExpr.cmpPair : SymExpr × SymExpr → Ordering
  | (e1, e2) =>
      let t1 := tagOf e1
      let t2 := tagOf e2
      if t1 != t2 then compare t1 t2
      else match e1 with
      | .reg x => match e2 with | .reg y => compare x y | _ => .eq
      | .imm x => match e2 with | .imm y => compare x.toNat y.toNat | _ => .eq
      | .ctx => .eq
      | .bin o1 w1 a1 b1 =>
          match e2 with
          | .bin o2 w2 a2 b2 =>
              lexCmp (compare (binOpTag o1) (binOpTag o2)) <|
              lexCmp (compare (widthTag w1) (widthTag w2)) <|
              lexCmp (cmpPair (a1, a2)) (cmpPair (b1, b2))
          | _ => .eq
      | .select c1 w1 a1 b1 t1 f1 =>
          match e2 with
          | .select c2 w2 a2 b2 t2 f2 =>
              lexCmp (compare (condTag c1) (condTag c2)) <|
              lexCmp (compare (widthTag w1) (widthTag w2)) <|
              lexCmp (cmpPair (a1, a2)) <| lexCmp (cmpPair (b1, b2)) <| lexCmp (cmpPair (t1, t2)) (cmpPair (f1, f2))
          | _ => .eq
      | .test c1 w1 a1 b1 =>
          match e2 with
          | .test c2 w2 a2 b2 =>
              lexCmp (compare (condTag c1) (condTag c2)) <|
              lexCmp (compare (widthTag w1) (widthTag w2)) <|
              lexCmp (cmpPair (a1, a2)) (cmpPair (b1, b2))
          | _ => .eq
      | .bsr64 a1 => match e2 with | .bsr64 a2 => cmpPair (a1, a2) | _ => .eq
      | .mulHi a1 b1 => match e2 with | .mulHi a2 b2 => lexCmp (cmpPair (a1, a2)) (cmpPair (b1, b2)) | _ => .eq
      | .divQ a1 b1 c1 => match e2 with | .divQ a2 b2 c2 => lexCmp (cmpPair (a1, a2)) (lexCmp (cmpPair (b1, b2)) (cmpPair (c1, c2))) | _ => .eq
      | .divR a1 b1 c1 => match e2 with | .divR a2 b2 c2 => lexCmp (cmpPair (a1, a2)) (lexCmp (cmpPair (b1, b2)) (cmpPair (c1, c2))) | _ => .eq
      | .addCLo a1 b1 c1 => match e2 with | .addCLo a2 b2 c2 => lexCmp (cmpPair (a1, a2)) (lexCmp (cmpPair (b1, b2)) (cmpPair (c1, c2))) | _ => .eq
      | .addCHi a1 b1 c1 => match e2 with | .addCHi a2 b2 c2 => lexCmp (cmpPair (a1, a2)) (lexCmp (cmpPair (b1, b2)) (cmpPair (c1, c2))) | _ => .eq
      | .subBLo a1 b1 c1 => match e2 with | .subBLo a2 b2 c2 => lexCmp (cmpPair (a1, a2)) (lexCmp (cmpPair (b1, b2)) (cmpPair (c1, c2))) | _ => .eq
      | .subBHi a1 b1 c1 => match e2 with | .subBHi a2 b2 c2 => lexCmp (cmpPair (a1, a2)) (lexCmp (cmpPair (b1, b2)) (cmpPair (c1, c2))) | _ => .eq
      | .load s1 w1 e1 a1 =>
          match e2 with
          | .load s2 w2 e2 a2 =>
              lexCmp (compare s1 s2) <| lexCmp (compare (widthTag w1) (widthTag w2)) <|
              lexCmp (compare (extTag e1) (extTag e2)) (cmpPair (a1, a2))
          | _ => .eq

/-- Static evaluation of `c w a b` on normalized expressions. -/
def condStatic (c : Cond) (w : Width) (a b : SymExpr) : Option Bool :=
  match a, b with
  | .imm va, .imm vb => some (c.holds w va vb)
  | _, _ => if a == b then condReflVal c else none

/-- Match `x + (x << k)` or `(x << k) + x` for `k ∈ {1, 2, 3}` and canonicalize to
`x * 3`, `x * 5`, `x * 9` (aligning `lea [x + x*scale]` with `mul`). -/
private def asShl64Imm (e : SymExpr) : Option (SymExpr × Word) :=
  match e with
  | .bin .shl .w64 y (.imm k) => some (y, k)
  | _ => none

def matchAddShlSelf (a b : SymExpr) : Option SymExpr :=
  match asShl64Imm b with
  | some (y, k) =>
      if a == y then
        if k == 1 then some (.bin .mul .w64 a (.imm 3))
        else if k == 2 then some (.bin .mul .w64 a (.imm 5))
        else if k == 3 then some (.bin .mul .w64 a (.imm 9))
        else none
      else none
  | none =>
      match asShl64Imm a with
      | some (y, k) =>
          if b == y then
            if k == 1 then some (.bin .mul .w64 b (.imm 3))
            else if k == 2 then some (.bin .mul .w64 b (.imm 5))
            else if k == 3 then some (.bin .mul .w64 b (.imm 9))
            else none
          else none
      | none => none

/-- Non-recursive helper combining two 64-bit addends: `x + x → x << 1`,
`x + (x << k) → x * (1 + 2^k)` (`k ∈ {1, 2, 3}`), else commutatively ordered `+`. -/
def mkAdd64Core (a b : SymExpr) : SymExpr :=
  if a == b then .bin .shl .w64 a (.imm 1)
  else match matchAddShlSelf a b with
  | some r => r
  | none =>
      if SymExpr.cmpPair (b, a) == .lt then .bin .add .w64 b a
      else .bin .add .w64 a b

/-- Non-recursive helper for 64-bit addition canonicalization (constant folding/pulling,
identity elimination, `x + x → x << 1`, and `lea` scale `*3/*5/*9` normalization). -/
private def splitAdd64Imm (e : SymExpr) : Option (SymExpr × Word) :=
  match e with
  | .bin o w x y =>
      match o with
      | .add => (match w with | .w64 => (match y with | .imm c => some (x, c) | _ => none) | _ => none)
      | _ => none
  | _ => none

def mkAdd64 (a b : SymExpr) : SymExpr :=
  match a with
  | .imm va =>
      if va == 0 then b
      else match b with
      | .imm vb => .imm (va + vb)
      | _ =>
          match splitAdd64Imm b with
          | some (y, c2) =>
              let c := va + c2
              if c == 0 then y else .bin .add .w64 y (.imm c)
          | none => mkAdd64Core a b
  | _ =>
      match b with
      | .imm vb =>
          if vb == 0 then a
          else match splitAdd64Imm a with
          | some (x, c1) =>
              let c := c1 + vb
              if c == 0 then x else .bin .add .w64 x (.imm c)
          | none => mkAdd64Core a b
      | _ =>
          match splitAdd64Imm a with
          | some (x, c1) =>
              match splitAdd64Imm b with
              | some (y, c2) =>
                  let core := mkAdd64Core x y
                  let c := c1 + c2
                  if c == 0 then core else .bin .add .w64 core (.imm c)
              | none => .bin .add .w64 (mkAdd64Core x b) (.imm c1)
          | none =>
              match splitAdd64Imm b with
              | some (y, c2) => .bin .add .w64 (mkAdd64Core a y) (.imm c2)
              | none => mkAdd64Core a b

/-- Match a single-width or masked-32-bit `(x >>> r1) ||| (x <<< r2)` rotate-right pair
in `(shr, shl)` order, returning `(rotWidth, x, r1)` when `0 < r1 < rotWidth.bits` and
`r1 + r2 = rotWidth.bits`. -/
private def asMask32 (e : SymExpr) : Option SymExpr :=
  match e with
  | .bin .and .w64 x (.imm m) => if m == 0xffffffff then some x else none
  | _ => none

private def asShrImm (e : SymExpr) : Option (Width × SymExpr × Word) :=
  match e with
  | .bin .shr w x (.imm c) => some (w, x, c)
  | _ => none

private def asShlImm (e : SymExpr) : Option (Width × SymExpr × Word) :=
  match e with
  | .bin .shl w x (.imm c) => some (w, x, c)
  | _ => none

def matchRotateShrShl (w : Width) (s1 s2 : SymExpr) : Option (Width × SymExpr × Word) :=
  match asShrImm s1 with
  | none => none
  | some (w1, x1, c1) =>
      match asShlImm s2 with
      | some (w2, x2, c2) =>
          if w1 == w && w2 == w && x1 == x2 then
            let r1 := (c1 &&& shiftMask w).toNat
            let r2 := (c2 &&& shiftMask w).toNat
            if 0 < r1 && r1 < w.bits && r1 + r2 == w.bits then some (w, x1, UInt64.ofNat r1) else none
          else if w == .w64 && w1 == .w32 && w2 == .w32 && x1 == x2 then
            let r1 := (c1 &&& shiftMask .w32).toNat
            let r2 := (c2 &&& shiftMask .w32).toNat
            if 0 < r1 && r1 < 32 && r1 + r2 == 32 then some (.w32, x1, UInt64.ofNat r1) else none
          else none
      | none =>
          if w == .w64 && w1 == .w64 then
            match asMask32 x1, asMask32 s2 with
            | some x1', some s2' =>
                match asShlImm s2' with
                | some (.w64, x2, c2) =>
                    if x2 == x1' || x2 == .bin .and .w64 x1' (.imm 0xffffffff) then
                      let r1 := (c1 &&& 63).toNat
                      let r2 := (c2 &&& 63).toNat
                      if 0 < r1 && r1 < 32 && r1 + r2 == 32 then some (.w32, x1', UInt64.ofNat r1) else none
                    else none
                | _ => none
            | _, _ => none
          else none

def matchRotateOr (w : Width) (a b : SymExpr) : Option (Width × SymExpr × Word) :=
  match matchRotateShrShl w a b with
  | some res => some res
  | none => matchRotateShrShl w b a

def matchRotateMasked32Pair (s1 s2 : SymExpr) : Option (SymExpr × Word) :=
  match asShrImm s1, asShlImm s2 with
  | some (.w64, x1, c1), some (.w64, x2, c2) =>
      match asMask32 x1 with
      | some x1' =>
          if x2 == x1' || x2 == .bin .and .w64 x1' (.imm 0xffffffff) then
            let r1 := (c1 &&& 63).toNat
            let r2 := (c2 &&& 63).toNat
            if 0 < r1 && r1 < 32 && r1 + r2 == 32 then some (x1', UInt64.ofNat r1) else none
          else none
      | none => none
  | _, _ => none

/-- Match `(((x & 0xffffffff) >>> r1) ||| (x <<< r2)) & 0xffffffff` in either order. -/
def matchRotateMasked32 (e : SymExpr) : Option (SymExpr × Word) :=
  match e with
  | .bin .or .w64 a b =>
      match matchRotateMasked32Pair a b with
      | some res => some res
      | none => matchRotateMasked32Pair b a
  | _ => none

/-- If `k = 2^n - 1` for some `1 ≤ n ≤ 64`, return `some n`, else `none`. -/
def lowMaskExp (k : Word) : Option Nat :=
  let m := k.toNat + 1
  let n := m.log2
  if 1 ≤ n && n ≤ 64 && m == 2 ^ n then some n else none

/-- Strip redundant inner `& m` low-bit masks under an outer low-bit mask `k = 2^n - 1`
across `.w64` modular operations (`+`, `-`, `*`, `&`, `|`, `^`), preserving `(e &&& k)`
identically for all 64-bit words. Non-mutually-recursive (uses `mkAdd64` and `SymExpr.cmp`). -/
def stripLowMask (k : Word) (e : SymExpr) : SymExpr :=
  match e with
  | .bin o w a b =>
      if w != .w64 then e
      else match o with
      | .and =>
          match b with
          | .imm m =>
              if (k &&& m) == k then stripLowMask k a
              else .bin .and .w64 (stripLowMask k a) (.imm m)
          | _ =>
              match a with
              | .imm m =>
                  if (k &&& m) == k then stripLowMask k b
                  else .bin .and .w64 (stripLowMask k b) (.imm m)
              | _ =>
                  let a' := stripLowMask k a; let b' := stripLowMask k b
                  if SymExpr.cmpPair (b', a') == .lt then .bin .and .w64 b' a' else .bin .and .w64 a' b'
      | .add => mkAdd64 (stripLowMask k a) (stripLowMask k b)
      | .sub =>
          match b with
          | .imm c =>
              if c == 0 then stripLowMask k a
              else mkAdd64 (stripLowMask k a) (.imm (0 - c))
          | _ => .bin .sub .w64 (stripLowMask k a) (stripLowMask k b)
      | .mul =>
          let a' := stripLowMask k a; let b' := stripLowMask k b
          if SymExpr.cmpPair (b', a') == .lt then .bin .mul .w64 b' a' else .bin .mul .w64 a' b'
      | .or =>
          let a' := stripLowMask k a; let b' := stripLowMask k b
          if SymExpr.cmpPair (b', a') == .lt then .bin .or .w64 b' a' else .bin .or .w64 a' b'
      | .xor =>
          let a' := stripLowMask k a; let b' := stripLowMask k b
          if SymExpr.cmpPair (b', a') == .lt then .bin .xor .w64 b' a' else .bin .xor .w64 a' b'
      | _ => e
  | _ => e

/-- Whether `a` is a zero-extending narrow load or narrow-width binary op whose output bits are
unconditionally contained in 64-bit mask `k` (so `a &&& k = a`). -/
def isNarrowMaskedBy (a : SymExpr) (k : Word) : Bool :=
  match a with
  | .load _ bw .zero _ | .bin _ bw _ _ => bw != .w64 && (bw.mask &&& k) == bw.mask
  | _ => false

/-- Fold `(x ||| m) &&& k` to `k` when every bit of `k` is set in `m` (as left behind when an
outer low-bit mask meets an inner tag `||| 1`). -/
def foldOrCover (e : SymExpr) : SymExpr :=
  match e with
  | .bin o w lhs rhs =>
      if o == .and && w == .w64 then
        match rhs with
        | .imm k =>
            match lhs with
            | .bin o2 w2 _ r2 =>
                if o2 == .or && w2 == .w64 then
                  match r2 with
                  | .imm m => if (m &&& k) == k then .imm k else e
                  | _ => e
                else e
            | _ => e
        | _ => e
      else e
  | _ => e

/-- Single-step normalizer for `.bin o w a b` on already ordered, normalized operands `a, b`. -/
private def asImm? : SymExpr → Option Word
  | .imm k => some k
  | _ => none

private def mkBinAnd (w : Width) (a b : SymExpr) : SymExpr :=
  match b with
  | .imm k =>
      if k == 0 then .imm 0
      else
        foldOrCover <|
        if w == .w64 && (k == w.mask || isNarrowMaskedBy a k) then a
        else if w == .w64 && k == 0xffffffff then
          match matchRotateMasked32 a with
          | some (x, r) => .bin .ror .w32 x (.imm r)
          | none => .bin .and .w64 (stripLowMask k a) (.imm k)
        else if w == .w64 && (lowMaskExp k).isSome then
          .bin .and .w64 (stripLowMask k a) (.imm k)
        else if w == .w64 then
          match a with
          | .bin o2 w2 x r2 =>
              if o2 == .and && w2 == .w64 then
                match r2 with
                | .imm m =>
                    let km := m &&& k
                    if km == 0 then .imm 0
                    else if km == 0xffffffff then
                      match matchRotateMasked32 x with
                      | some (rx, r) => .bin .ror .w32 rx (.imm r)
                      | none => .bin .and .w64 (stripLowMask km x) (.imm km)
                    else if (lowMaskExp km).isSome then
                      .bin .and .w64 (stripLowMask km x) (.imm km)
                    else .bin .and .w64 x (.imm km)
                | _ => .bin .and w a (.imm k)
              else .bin .and w a (.imm k)
          | _ => .bin .and w a (.imm k)
        else .bin .and w a (.imm k)
  | _ => if w == .w64 && a == b then a else .bin .and w a b

private def mkBinOr (w : Width) (a b : SymExpr) : SymExpr :=
  match b with
  | .imm k =>
      if k == 0 then (if w == .w64 then a else .bin .or w a (.imm 0))
      else if w.truncate k == w.mask then .imm w.mask
      else if w == .w64 && k == 1 then
        match a with
        | .bin o2 w2 _ r2 =>
            if o2 == .shl && w2 == .w64 then
              match r2 with
              | .imm s => if (s &&& 63) != 0 then mkAdd64 a (.imm 1) else .bin .or w a (.imm k)
              | _ => .bin .or w a (.imm k)
            else .bin .or w a (.imm k)
        | _ => .bin .or w a (.imm k)
      else .bin .or w a (.imm k)
  | _ =>
      if w == .w64 && a == b then a
      else match matchRotateOr w a b with
      | some (rw, x, r) => .bin .ror rw x (.imm r)
      | none => .bin .or w a b

private def mkBinShift (o : BinOp) (w : Width) (a b : SymExpr) : SymExpr :=
  if a == .imm 0 then .imm 0
  else match b with
  | .imm k =>
      let s := k &&& shiftMask w
      if w == .w64 && s == 0 then a
      else match o with
      | .shl =>
          if w == .w64 then
            match a with
            | .bin o2 w2 x r2 =>
                if o2 == .add && w2 == .w64 then
                  match r2 with
                  | .imm c =>
                      if s.toNat ≤ 3 then mkAdd64 (.bin .shl .w64 x (.imm s)) (.imm (c <<< s))
                      else .bin .shl .w64 a (.imm s)
                  | _ => .bin .shl w a (.imm s)
                else .bin .shl w a (.imm s)
            | _ => .bin .shl w a (.imm s)
          else .bin .shl w a (.imm s)
      | .shr =>
          if w == .w64 then
            match a with
            | .bin o2 w2 x r2 =>
                if o2 == .or && w2 == .w64 then
                  match r2 with
                  | .imm m =>
                      if m.toNat < 2 ^ s.toNat then .bin .shr .w64 x (.imm s)
                      else .bin .shr .w64 a (.imm s)
                  | _ => .bin .shr w a (.imm s)
                else .bin .shr w a (.imm s)
            | _ => .bin .shr w a (.imm s)
          else .bin .shr w a (.imm s)
      | _ => .bin o w a (.imm s)
  | _ => .bin o w a b

private def mkBinOrderedNonConst (o : BinOp) (w : Width) (a b : SymExpr) : SymExpr :=
  match o with
  | .add =>
      if w == .w64 then mkAdd64 a b
      else if a == b then .bin .shl w a (.imm 1)
      else .bin .add w a b
  | .sub =>
      if a == b then .imm 0
      else if w == .w64 then
        match b with
        | .imm k => if k == 0 then a else mkAdd64 a (.imm (0 - k))
        | _ => .bin .sub w a b
      else .bin .sub w a b
  | .mul =>
      match b with
      | .imm k =>
          if k == 0 then .imm 0
          else if k == 1 then (if w == .w64 then a else .bin .mul w a (.imm 1))
          else match findPow2 w k with
          | some sh => .bin .shl w a (.imm (UInt64.ofNat sh))
          | none => .bin .mul w a (.imm k)
      | _ => .bin .mul w a b
  | .and => mkBinAnd w a b
  | .or => mkBinOr w a b
  | .xor =>
      if a == b then .imm 0
      else if w == .w64 then
        match b with
        | .imm k => if k == 0 then a else .bin .xor w a b
        | _ => .bin .xor w a b
      else .bin .xor w a b
  | .shl | .shr | .sar | .rol | .ror => mkBinShift o w a b
  | .udiv =>
      match b with
      | .imm k =>
          let d := w.truncate k
          if d == 1 then (if w == .w64 then a else .bin .and w a (.imm w.mask))
          else match findPow2 w k with
          | some sh => .bin .shr w a (.imm (UInt64.ofNat sh))
          | none => .bin .udiv w a (.imm k)
      | _ => .bin .udiv w a b
  | .urem =>
      match b with
      | .imm k =>
          let d := w.truncate k
          if d == 1 then .imm 0
          else match findPow2 w k with
          | some sh => .bin .and w a (.imm (UInt64.ofNat (2 ^ sh - 1)))
          | none => .bin .urem w a (.imm k)
      | _ => .bin .urem w a b

def mkBinOrdered (o : BinOp) (w : Width) (a b : SymExpr) : SymExpr :=
  match asImm? a with
  | some va =>
      match asImm? b with
      | some vb =>
          match o.eval w va vb with
          | some v => .imm v
          | none => .bin o w a b
      | none => mkBinOrderedNonConst o w a b
  | none => mkBinOrderedNonConst o w a b

/-- Smart constructor / single-step normalizer for `.bin o w a b` on already
normalized operands `a, b`. Every rewrite preserves `eval` whenever the input
does not get stuck. -/
def mkBin (o : BinOp) (w : Width) (a b : SymExpr) : SymExpr :=
  if binOpIsComm o && SymExpr.cmpPair (b, a) == .lt then mkBinOrdered o w b a
  else mkBinOrdered o w a b

/-- Bottom-up canonical normalizer for `SymExpr`. -/
def SymExpr.norm : SymExpr → SymExpr
  | .reg x => .reg x
  | .imm w => .imm w
  | .ctx => .ctx
  | .bin o w a b => mkBin o w a.norm b.norm
  | .select c w a b t f =>
      let a' := a.norm; let b' := b.norm; let t' := t.norm; let f' := f.norm
      let (c', a', b') := if SymExpr.cmpPair (b', a') == .lt then (condSwap c, b', a') else (c, a', b')
      if t' == f' then t'
      else match condStatic c' w a' b' with
      | some true => t'
      | some false => f'
      | none => .select c' w a' b' t' f'
  | .test c w a b =>
      let a' := a.norm; let b' := b.norm
      let (c', a', b') := if SymExpr.cmpPair (b', a') == .lt then (condSwap c, b', a') else (c, a', b')
      match condStatic c' w a' b' with
      | some true => .imm 1
      | some false => .imm 0
      | none => .test c' w a' b'
  | .bsr64 a =>
      match a.norm with
      | .imm va => if va == 0 then .bsr64 (.imm va) else .imm (UInt64.ofNat va.toNat.log2)
      | a' => .bsr64 a'
  | .mulHi a b =>
      let a' := a.norm; let b' := b.norm
      let (a', b') := if SymExpr.cmpPair (b', a') == .lt then (b', a') else (a', b')
      match asImm? b' with
      | some vb =>
          if vb == 0 || vb == 1 then .imm 0
          else match asImm? a' with
          | some va => .imm (UInt64.ofNat ((va.toNat * vb.toNat) / 2 ^ 64))
          | none => .mulHi a' b'
      | none => .mulHi a' b'
  | .divQ hi lo d =>
      let hi' := hi.norm; let lo' := lo.norm; let d' := d.norm
      match asImm? hi', asImm? lo', asImm? d' with
      | some vhi, some vlo, some vd =>
          if vd.toNat == 0 || vd.toNat ≤ vhi.toNat then .divQ hi' lo' d'
          else .imm (UInt64.ofNat ((vhi.toNat * 2 ^ 64 + vlo.toNat) / vd.toNat))
      | _, _, _ => .divQ hi' lo' d'
  | .divR hi lo d =>
      let hi' := hi.norm; let lo' := lo.norm; let d' := d.norm
      match asImm? hi', asImm? lo', asImm? d' with
      | some vhi, some vlo, some vd =>
          if vd.toNat == 0 || vd.toNat ≤ vhi.toNat then .divR hi' lo' d'
          else .imm (UInt64.ofNat ((vhi.toNat * 2 ^ 64 + vlo.toNat) % vd.toNat))
      | _, _, _ => .divR hi' lo' d'
  | .addCLo a b c =>
      let a' := a.norm; let b' := b.norm; let c' := c.norm
      match asImm? a', asImm? b', asImm? c' with
      | some va, some vb, some vc =>
          let cin : Nat := if vc == 0 then 0 else 1
          .imm (va + vb + UInt64.ofNat cin)
      | _, _, _ => .addCLo a' b' c'
  | .addCHi a b c =>
      let a' := a.norm; let b' := b.norm; let c' := c.norm
      match asImm? a', asImm? b', asImm? c' with
      | some va, some vb, some vc =>
          let cin : Nat := if vc == 0 then 0 else 1
          .imm (if 2 ^ 64 ≤ va.toNat + vb.toNat + cin then 1 else 0)
      | _, _, _ => .addCHi a' b' c'
  | .subBLo a b c =>
      let a' := a.norm; let b' := b.norm; let c' := c.norm
      match asImm? a', asImm? b', asImm? c' with
      | some va, some vb, some vc =>
          let bin : Nat := if vc == 0 then 0 else 1
          .imm (va - vb - UInt64.ofNat bin)
      | _, _, _ => .subBLo a' b' c'
  | .subBHi a b c =>
      let a' := a.norm; let b' := b.norm; let c' := c.norm
      match asImm? a', asImm? b', asImm? c' with
      | some va, some vb, some vc =>
          let bin : Nat := if vc == 0 then 0 else 1
          .imm (if va.toNat < vb.toNat + bin then 1 else 0)
      | _, _, _ => .subBHi a' b' c'
  | .load snap w e addr => .load snap w e addr.norm

/-- Build the `SymExpr` for a `Lir.Addr` given an environment lookup `lookup`. -/
def addrToSym (lookup : VReg → SymExpr) (m : Addr) : SymExpr :=
  let baseExpr : SymExpr := match m.base with
    | none => .imm 0
    | some (.v x) => lookup x
    | some .ctx => .ctx
  let idxExpr : SymExpr := match m.index with
    | none => .imm 0
    | some (x, s) => mkBin .mul .w64 (lookup x) (.imm s.word)
  let sum1 := mkBin .add .w64 baseExpr idxExpr
  mkBin .add .w64 sum1 (.imm (dispWordClean m.disp))

/-- First-order `addrToSym` directly on `env : Src.NatMap SymExpr`. -/
def addrToSymEnv (env : Src.NatMap SymExpr) (m : Addr) : SymExpr :=
  let baseExpr : SymExpr := match m.base with
    | none => .imm 0
    | some (.v x) => env.getD x (.reg x)
    | some .ctx => .ctx
  let idxExpr : SymExpr := match m.index with
    | none => .imm 0
    | some (x, s) => mkBin .mul .w64 (env.getD x (.reg x)) (.imm s.word)
  let sum1 := mkBin .add .w64 baseExpr idxExpr
  mkBin .add .w64 sum1 (.imm (dispWordClean m.disp))

/-- First-order `argToSym` directly on `env : Src.NatMap SymExpr`. -/
def argToSymEnv (env : Src.NatMap SymExpr) : Arg → SymExpr
  | .v x => env.getD x (.reg x)
  | .imm w => .imm w

/-- Build the `SymExpr` for an `Arg`. -/
def argToSym (lookup : VReg → SymExpr) : Arg → SymExpr
  | .v x => lookup x
  | .imm w => .imm w

/-- Build the `SymExpr` for an `Ovf` primary result. -/
def ovfToSym (o : Ovf) (a b : SymExpr) : SymExpr :=
  match o with
  | .addC => mkBin .add .w64 a b
  | .subB => mkBin .sub .w64 a b
  | .mulOvf => mkBin .mul .w64 a b

/-- Extract `mulHi` operands matching `a` and constant `m`, accounting for commutative ordering. -/
def matchMulHiConst (a : SymExpr) : SymExpr → Option Word
  | .mulHi x y =>
      match y with
      | .imm m => if x == a then some m else none
      | _ =>
          match x with
          | .imm m => if y == a then some m else none
          | _ => none
  | _ => none

/-- Match the 64-bit add-shift inner expression `((a - hi) >>> 1) + hi` (after `mkBin`
commutative ordering on `+`). Returns `(a, m')` if `hi = mulHi(a, m')`. -/
def matchAddShiftCore (a : SymExpr) (e : SymExpr) : Option Word :=
  let check (t hi : SymExpr) : Option Word :=
    match matchMulHiConst a hi with
    | none => none
    | some m' =>
        match t with
        | .bin o w lhs rhs =>
            if o == .shr && w == .w64 && rhs == .imm 1 then
              match lhs with
              | .bin o2 w2 a1 hi1 =>
                  if o2 == .sub && w2 == .w64 && a1 == a && hi1 == hi then some m' else none
              | _ => none
            else none
        | _ => none
  match e with
  | .bin o w lhs rhs =>
      if o == .add && w == .w64 then
        match check lhs rhs with
        | some m' => some m'
        | none => check rhs lhs
      else none
  | _ => none

private def asMul64Const (e : SymExpr) : Option (SymExpr × Word) :=
  match e with
  | .bin o w a b =>
      if o == .mul && w == .w64 then
        match b with
        | .imm m => some (a, m)
        | _ => match a with | .imm m => some (b, m) | _ => none
      else none
  | _ => none

private def asSub64 (e : SymExpr) : Option (SymExpr × SymExpr) :=
  match e with
  | .bin o w a b => if o == .sub && w == .w64 then some (a, b) else none
  | _ => none

private def asAdd64 (e : SymExpr) : Option (SymExpr × SymExpr) :=
  match e with
  | .bin o w a b => if o == .add && w == .w64 then some (a, b) else none
  | _ => none

private def asShr64Imm (e : SymExpr) : Option (SymExpr × Word) :=
  match e with
  | .bin o w a b =>
      if o == .shr && w == .w64 then
        match b with | .imm sh => some (a, sh) | _ => none
      else none
  | _ => none

def matchMagic32Simple (a : SymExpr) (d : Word) (e : SymExpr) : Bool :=
  let a32 := mkBin .and .w64 a (.imm 0xffffffff)
  match asShr64Imm e with
  | none => false
  | some (lhs, sh) =>
      match asMul64Const lhs with
      | some (u, m) => (u == a32) && (32 ≤ sh.toNat) && checkMagic32 d m (sh.toNat - 32)
      | none => false

def matchMagic32AddShift (a : SymExpr) (d : Word) (e : SymExpr) : Bool :=
  let u := mkBin .and .w64 a (.imm 0xffffffff)
  let matchHi (hi : SymExpr) : Option Word :=
    match asShr64Imm hi with
    | some (lhs, sh) =>
        if sh == 32 then
          match asMul64Const lhs with
          | some (u', m') => if u' == u then some m' else none
          | none => none
        else none
    | none => none
  let matchCore (core : SymExpr) : Option Word :=
    let check (t hi : SymExpr) : Option Word :=
      match matchHi hi with
      | none => none
      | some m' =>
          match asShr64Imm t with
          | some (subE, sh) =>
              if sh == 1 then
                match asSub64 subE with
                | some (u1, hi1) => if u1 == u && hi1 == hi then some m' else none
                | none => none
              else none
          | none => none
    match asAdd64 core with
    | some (lhs, rhs) =>
        match check lhs rhs with
        | some m' => some m'
        | none => check rhs lhs
    | none => none
  match asShr64Imm e with
  | some (core, sh) =>
      match matchCore core with
      | some m' => checkMagic32AddShift d m' (sh.toNat + 1)
      | none => false
  | none =>
      match matchCore e with
      | some m' => checkMagic32AddShift d m' 1
      | none => false

def checkDivMagicExpr (w : Width) (a : SymExpr) (d : Word) (e2 : SymExpr) : Bool :=
  if e2 == mkBin .udiv w a (.imm d) then true
  else match w with
  | .w64 =>
      let case1 : Bool := match asShr64Imm e2 with
        | some (hi, sh) =>
            match matchMulHiConst a hi with
            | some m => checkMagicSimple d m sh.toNat
            | none => false
        | none =>
            match matchMulHiConst a e2 with
            | some m => checkMagicSimple d m 0
            | none => false
      if case1 then true
      else
        match asShr64Imm e2 with
        | some (core, sh) =>
            match matchAddShiftCore a core with
            | some m' => checkMagicAddShift d m' (sh.toNat + 1)
            | none => false
        | none =>
            match matchAddShiftCore a e2 with
            | some m' => checkMagicAddShift d m' 1
            | none => false
  | .w32 =>
      let dw := X86.Width.w32.truncate d
      matchMagic32Simple a dw e2 || matchMagic32AddShift a dw e2
  | _ => false

def checkRemMagicExpr (w : Width) (a : SymExpr) (d : Word) (e2 : SymExpr) : Bool :=
  let dw := w.truncate d
  if dw == 0 then false
  else
    let isMulD (p : SymExpr) : Option SymExpr :=
      match p with
      | .bin o w' x y =>
          if w' != w then none
          else match o with
          | .mul =>
              match y with
              | .imm d' => if w.truncate d' == dw then some x else none
              | _ => match x with | .imm d' => if w.truncate d' == dw then some y else none | _ => none
          | .shl =>
              match y with
              | .imm sh => if isPow2 w d sh.toNat then some x else none
              | _ => none
          | _ => none
      | _ => none
    match e2 with
    | .bin o w' a' prod =>
        if o == .sub && w' == w && a' == a then
          match isMulD prod with
          | some q => checkDivMagicExpr w a d q
          | none => false
        else false
    | _ => false

def exprEquivAux (e1 e2 : SymExpr) : Bool :=
  match e1 with
  | .reg x => match e2 with | .reg y => x == y | _ => false
  | .imm k1 => match e2 with | .imm k2 => k1 == k2 | _ => false
  | .ctx => match e2 with | .ctx => true | _ => false
  | .bin o1 w1 a1 b1 =>
      let leafDiv : Bool :=
        match b1 with
        | .imm d =>
            match o1 with
            | .udiv => checkDivMagicExpr w1 a1 d e2
            | .urem => checkRemMagicExpr w1 a1 d e2
            | _ => false
        | _ => false
      if leafDiv then true
      else match e2 with
      | .bin o2 w2 a2 b2 => o1 == o2 && w1 == w2 && exprEquivAux a1 a2 && exprEquivAux b1 b2
      | _ => false
  | .select c1 w1 a1 b1 t1 f1 =>
      match e2 with
      | .select c2 w2 a2 b2 t2 f2 =>
          c1 == c2 && w1 == w2 && exprEquivAux a1 a2 && exprEquivAux b1 b2 &&
          exprEquivAux t1 t2 && exprEquivAux f1 f2
      | _ => false
  | .test c1 w1 a1 b1 =>
      match e2 with
      | .test c2 w2 a2 b2 => c1 == c2 && w1 == w2 && exprEquivAux a1 a2 && exprEquivAux b1 b2
      | _ => false
  | .bsr64 a1 => match e2 with | .bsr64 a2 => exprEquivAux a1 a2 | _ => false
  | .mulHi a1 b1 => match e2 with | .mulHi a2 b2 => exprEquivAux a1 a2 && exprEquivAux b1 b2 | _ => false
  | .divQ a1 b1 c1 => match e2 with | .divQ a2 b2 c2 => exprEquivAux a1 a2 && exprEquivAux b1 b2 && exprEquivAux c1 c2 | _ => false
  | .divR a1 b1 c1 => match e2 with | .divR a2 b2 c2 => exprEquivAux a1 a2 && exprEquivAux b1 b2 && exprEquivAux c1 c2 | _ => false
  | .addCLo a1 b1 c1 => match e2 with | .addCLo a2 b2 c2 => exprEquivAux a1 a2 && exprEquivAux b1 b2 && exprEquivAux c1 c2 | _ => false
  | .addCHi a1 b1 c1 => match e2 with | .addCHi a2 b2 c2 => exprEquivAux a1 a2 && exprEquivAux b1 b2 && exprEquivAux c1 c2 | _ => false
  | .subBLo a1 b1 c1 => match e2 with | .subBLo a2 b2 c2 => exprEquivAux a1 a2 && exprEquivAux b1 b2 && exprEquivAux c1 c2 | _ => false
  | .subBHi a1 b1 c1 => match e2 with | .subBHi a2 b2 c2 => exprEquivAux a1 a2 && exprEquivAux b1 b2 && exprEquivAux c1 c2 | _ => false
  | .load s1 w1 ex1 a1 => match e2 with | .load s2 w2 ex2 a2 => s1 == s2 && w1 == w2 && ex1 == ex2 && exprEquivAux a1 a2 | _ => false

/-- Check semantic equivalence of two normalized `SymExpr`s (`e1` from source, `e2` from target).
Soundness: if `exprEquiv e1 e2 = true` and `e1.eval ρ ctx snaps = some v`,
then `e2.eval ρ ctx snaps = some v`. -/
def exprEquiv (e1 e2 : SymExpr) : Bool :=
  let n1 := e1.norm
  let n2 := e2.norm
  if n1 == n2 then true else exprEquivAux n1 n2

/-! ## Branch facts and unsigned 64-bit interval bounds -/

/-- A known boolean outcome of `c.holds w a b` on pure normalized `SymExpr`s. -/
structure PFact where
  cond : Cond
  width : Width
  lhs : SymExpr
  rhs : SymExpr
  result : Bool
  deriving BEq, Inhabited

def PFact.isMemFree (f : PFact) : Bool := f.lhs.isMemFree && f.rhs.isMemFree

def PFact.vars (f : PFact) : List VReg := f.lhs.vars ++ f.rhs.vars

def PFact.subst (s : VReg → SymExpr) (f : PFact) : PFact :=
  { f with lhs := (f.lhs.subst s).norm, rhs := (f.rhs.subst s).norm }

/-! ## Exact LSB parity domain (`Parity`, `parityOf`) -/

/-- Exact least-significant-bit parity (`v &&& 1`) of a 64-bit word. -/
inductive Parity where
  | unknown
  | even
  | odd
  deriving BEq, Inhabited

def Parity.xor : Parity → Parity → Parity
  | .even, p | p, .even => p
  | .odd, .odd => .even
  | _, _ => .unknown

def Parity.mul : Parity → Parity → Parity
  | .even, _ | _, .even => .even
  | .odd, .odd => .odd
  | _, _ => .unknown

def Parity.or : Parity → Parity → Parity
  | .odd, _ | _, .odd => .odd
  | .even, .even => .even
  | _, _ => .unknown

def Parity.and : Parity → Parity → Parity
  | .even, _ | _, .even => .even
  | .odd, .odd => .odd
  | _, _ => .unknown

def Parity.join : Parity → Parity → Parity
  | .even, .even => .even
  | .odd, .odd => .odd
  | _, _ => .unknown

def Parity.meet : Parity → Parity → Parity
  | .unknown, p | p, .unknown => p
  | .even, .even => .even
  | .odd, .odd => .odd
  | _, _ => .unknown

/-- Parity of `v` implied by `c.holds w v k = res`. -/
def parityFromCondImm (w : Width) (c : Cond) (k : Word) (res : Bool) : Parity :=
  let c' := if res then c else condNegate c
  let kt := w.truncate k
  match c' with
  | .tz => if kt &&& 1 == 1 then .even else .unknown
  | .tnz => if kt == 1 then .odd else .unknown
  | .eq => if kt &&& 1 == 0 then .even else .odd
  | _ => .unknown

/-- Whether `e0` appears as an operand anywhere inside a tree of 64-bit bitwise-ANDs. -/
def andContains (e0 : SymExpr) : SymExpr → Bool
  | .bin .and .w64 x y => x == e0 || y == e0 || andContains e0 x || andContains e0 y
  | _ => false

/-- Parity of `e0` implied by a single dominating `PFact` (including
combined fixnum checks `tnz (a &&& b &&& ...) 1 = true` and `(x &&& m) == k` with odd `m`). -/
private def parityFromSide (e0 : SymExpr) (fw : Width) (fres : Bool)
    (side : SymExpr) (c : Cond) (k : Word) : Parity :=
  let pDirect := parityFromCondImm fw c k fres
  if pDirect != .unknown && side == e0 then pDirect
  else match side with
  | .bin o w x y =>
      if o == .and && w == .w64 then
        match y with
        | .imm m =>
            if fw == .w64 && (m &&& 1 == 1) && (if fres then c else condNegate c) == .eq && x == e0 then
              if k &&& 1 == 0 then .even else .odd
            else .unknown
        | _ =>
            if fw == .w64 && k == 1 && (if fres then c else condNegate c) == .tnz && andContains e0 side then
              .odd
            else .unknown
      else .unknown
  | _ => .unknown

def parityFromFact (e0 : SymExpr) (f : PFact) : Parity :=
  match (if f.result then f.cond else condNegate f.cond) with
  | .eq | .tz | .tnz =>
      match f.rhs with
      | .imm k => parityFromSide e0 f.width f.result f.lhs f.cond k
      | _ =>
          match f.lhs with
          | .imm k => parityFromSide e0 f.width f.result f.rhs (condSwap f.cond) k
          | _ => .unknown
  | _ => .unknown

/-- Scan `facts` for the first fact that implies a known LSB parity for `e`. -/
def parityFromFacts (e : SymExpr) : List PFact → Parity
  | [] => .unknown
  | f :: rest =>
      let p := parityFromFact e f
      if p != .unknown then p else parityFromFacts e rest

/-- Depth-bounded sound LSB parity for `e` from its structure and dominating `facts`. -/
def parityOfFuel : Nat → List PFact → SymExpr → Parity
  | 0, facts, e => parityFromFacts e facts
  | fuel + 1, facts, e =>
      let base : Parity := match e with
        | .imm w => if w &&& 1 == 0 then .even else .odd
        | .bin .add .w64 a b | .bin .sub .w64 a b | .bin .xor .w64 a b =>
            let pa := parityOfFuel fuel facts a
            if pa == .unknown then .unknown else pa.xor (parityOfFuel fuel facts b)
        | .bin .mul .w64 a b =>
            match b with
            | .imm w => if w &&& 1 == 0 then .even else parityOfFuel fuel facts a
            | _ =>
                let pa := parityOfFuel fuel facts a
                if pa == .even then .even else pa.mul (parityOfFuel fuel facts b)
        | .bin .or .w64 a b =>
            match b with
            | .imm w => if w &&& 1 == 1 then .odd else parityOfFuel fuel facts a
            | _ =>
                let pa := parityOfFuel fuel facts a
                if pa == .odd then .odd else pa.or (parityOfFuel fuel facts b)
        | .bin .and .w64 a b =>
            match b with
            | .imm w => if w &&& 1 == 0 then .even else parityOfFuel fuel facts a
            | _ =>
                let pa := parityOfFuel fuel facts a
                if pa == .even then .even else pa.and (parityOfFuel fuel facts b)
        | .bin .shl .w64 a (.imm k) =>
            if (k &&& 63) != 0 then .even else parityOfFuel fuel facts a
        | .select _ _ _ _ t f =>
            let pt := parityOfFuel fuel facts t
            if pt == .unknown then .unknown else pt.join (parityOfFuel fuel facts f)
        | _ => .unknown
      if base != .unknown then base else parityFromFacts e facts

/-- Compute a sound LSB parity for `e` from its structure and dominating `facts`. -/
def parityOf (facts : List PFact) (e : SymExpr) : Parity :=
  parityOfFuel 8 facts e

/-! ## Condition unwrapping (`select`/`test` and odd `(x & 3) == 1`) -/

/-- Unwrap `eq/ne (select sc sw sa sb kt kf) k` or `eq/ne (test sc sw sa sb) k` into
an equivalent direct comparison `(sc', sw, sa, sb)`. -/
def unwrapSelectCond (c : Cond) (w : Width) (a b : SymExpr) :
    Option (Cond × Width × SymExpr × SymExpr) :=
  if w != .w64 || (c != .eq && c != .ne) then none
  else
    let check (e : SymExpr) (k : Word) : Option (Cond × Width × SymExpr × SymExpr) :=
      match e with
      | .select sc sw sa sb et ef =>
          match asImm? et with
          | some kt =>
              match asImm? ef with
              | some kf =>
                  if kt == k && kf != k then
                    some (if c == .eq then sc else condNegate sc, sw, sa, sb)
                  else if kf == k && kt != k then
                    some (if c == .eq then condNegate sc else sc, sw, sa, sb)
                  else none
              | none => none
          | none => none
      | .test sc sw sa sb =>
          if k == 1 then
            some (if c == .eq then sc else condNegate sc, sw, sa, sb)
          else if k == 0 then
            some (if c == .eq then condNegate sc else sc, sw, sa, sb)
          else none
      | _ => none
    match b with
    | .imm k => check a k
    | _ =>
        match a with
        | .imm k => check b k
        | _ => none

/-- For provably odd `x`, rewrite `(x &&& 3) == 1` / `!= 3` to `tz x 2` and
`(x &&& 3) != 1` / `== 3` to `tnz x 2`. -/
def unwrapOddBit2 (facts : List PFact) (c : Cond) (w : Width) (a b : SymExpr) :
    Option (Cond × Width × SymExpr × SymExpr) :=
  if w != .w64 || (c != .eq && c != .ne) then none
  else
    let check (e : SymExpr) (k : Word) : Option (Cond × Width × SymExpr × SymExpr) :=
      match e with
      | .bin .and .w64 x (.imm 3) =>
          if (k == 1 || k == 3) && parityOf facts x == .odd then
            let isTz := (c == .eq && k == 1) || (c == .ne && k == 3)
            some (if isTz then .tz else .tnz, .w64, x, .imm 2)
          else none
      | _ => none
    match b with
    | .imm k => check a k
    | _ =>
        match a with
        | .imm k => check b k
        | _ => none

/-! ## Unsigned 64-bit interval bounds -/

/-- Unsigned 64-bit inclusive range `[lo, hi]` with `lo ≤ hi < 2^64` (empty if `hi < lo`). -/
structure URange where
  lo : Nat := 0
  hi : Nat := 2 ^ 64 - 1
  deriving BEq, Inhabited

def URange.inter (a b : URange) : URange := ⟨max a.lo b.lo, min a.hi b.hi⟩

/-- Narrow a range of `x` given `c.holds .w64 x k = res` (including endpoint tightening for `.ne`). -/
def URange.refineRight (r : URange) (c : Cond) (k : Word) (res : Bool) : URange :=
  let c' := if res then c else condNegate c
  let kn := k.toNat
  match c' with
  | .eq => r.inter ⟨kn, kn⟩
  | .ne =>
      if r.lo == kn && kn + 1 < 2 ^ 64 then r.inter ⟨kn + 1, 2 ^ 64 - 1⟩
      else if r.hi == kn && kn > 0 then r.inter ⟨0, kn - 1⟩
      else r
  | .ult => if kn == 0 then ⟨1, 0⟩ else r.inter ⟨0, kn - 1⟩
  | .ule => r.inter ⟨0, kn⟩
  | .ugt => if kn + 1 ≥ 2 ^ 64 then ⟨1, 0⟩ else r.inter ⟨kn + 1, 2 ^ 64 - 1⟩
  | .uge => r.inter ⟨kn, 2 ^ 64 - 1⟩
  | _ => r

/-- Narrow a range of `x` given a non-immediate comparison `c.holds .w64 x y = res`. -/
def URange.refineNonImm (r : URange) (c : Cond) (res : Bool) : URange :=
  let c' := if res then c else condNegate c
  match c' with
  | .ult => r.inter ⟨0, 2 ^ 64 - 2⟩
  | .ugt => r.inter ⟨1, 2 ^ 64 - 1⟩
  | _ => r

/-- Narrow range endpoints `[lo, hi]` to agree with known LSB parity `p`. -/
def URange.refineParity (r : URange) (p : Parity) : URange :=
  if r.hi < r.lo then r
  else match p with
  | .unknown => r
  | .even =>
      let lo' := if r.lo % 2 == 1 then r.lo + 1 else r.lo
      let hi' := if r.hi % 2 == 1 then r.hi - 1 else r.hi
      ⟨lo', hi'⟩
  | .odd =>
      if r.hi == 0 then ⟨1, 0⟩
      else
        let lo' := if r.lo % 2 == 0 then r.lo + 1 else r.lo
        let hi' := if r.hi % 2 == 0 then r.hi - 1 else r.hi
        ⟨lo', hi'⟩

/-- Whether unsigned 64-bit interval reasoning applies to condition `c`. -/
def condUsesRanges : Cond → Bool
  | .eq | .ne | .ult | .ule | .ugt | .uge => true
  | _ => false

/-- Refine range `acc` for expression `e` against a single `w64` fact `f` (including shifted
equality/inequality facts `(e + c) == k` / `(e + c) != k`, which are unconditionally equivalent
to `e == k - c` / `e != k - c` in `UInt64`). -/
def refineRangeFact (e : SymExpr) (acc : URange) (f : PFact) : URange :=
  if !condUsesRanges f.cond then acc
  else match f.lhs, f.rhs with
  | l, .imm k =>
      if l == e then acc.refineRight f.cond k f.result
      else match l with
      | .bin .add .w64 l0 (.imm c) =>
          if (f.cond == .eq || f.cond == .ne) && l0 == e then acc.refineRight f.cond (k - c) f.result
          else acc
      | _ => acc
  | .imm k, r =>
      if r == e then acc.refineRight (condSwap f.cond) k f.result
      else match r with
      | .bin .add .w64 r0 (.imm c) =>
          if (f.cond == .eq || f.cond == .ne) && r0 == e then acc.refineRight (condSwap f.cond) (k - c) f.result
          else acc
      | _ => acc
  | l, r =>
      if f.cond == .ult || f.cond == .ule || f.cond == .ugt || f.cond == .uge then
        let a1 := if l == e then acc.refineNonImm f.cond f.result else acc
        if r == e then a1.refineNonImm (condSwap f.cond) f.result else a1
      else acc

/-- Single pass refining `r0` for expression `e` against all w64 facts and parity `p`. -/
def refineRangeOnce (facts : List PFact) (e : SymExpr) (p : Parity) (r0 : URange) : URange :=
  if p == .unknown then
    facts.foldl (init := r0) fun acc f =>
      if f.width == .w64 then refineRangeFact e acc f else acc
  else
    facts.foldl (init := r0.refineParity p) fun acc f =>
      if f.width == .w64 then
        let acc' := refineRangeFact e acc f
        if acc' == acc then acc else acc'.refineParity p
      else acc

/-- Iterate `refineRangeOnce` up to `n` times to reach a fixpoint across chained `!=` / parity
facts. A pass that leaves the range unchanged ends the iteration: every later pass would see the
same input and return it again. -/
def refineRangeN : Nat → List PFact → SymExpr → Parity → URange → URange
  | 0, _, _, _, r => r
  | n + 1, facts, e, p, r =>
      let r' := refineRangeOnce facts e p r
      if r' == r then r else refineRangeN n facts e p r'

/-- Non-recursive 1-level range lookup for `e` directly from `facts` and parity
(used by `refineSumFact` without mutual recursion with `rangeOf`). -/
def directRangeOf (facts : List PFact) : SymExpr → URange
  | .imm w => ⟨w.toNat, w.toNat⟩
  | e => refineRangeN 4 facts e (parityOf facts e) {}

/-- Narrow `acc` for `e` using a 64-bit equality fact `(a + b) == k` when neither operand
can wrap (`acc.hi + ro.hi < 2^64`), giving `e ∈ [k - ro.hi, k - ro.lo]`. -/
def refineSumFact (facts : List PFact) (e : SymExpr) (acc : URange) (f : PFact) : URange :=
  if f.width != .w64 || f.cond != .eq || !f.result then acc
  else
    let tryPair (lhs : SymExpr) (k : Word) : URange :=
      match lhs with
      | .bin .add .w64 a b =>
          let other? : Option SymExpr :=
            if a == e then some b else if b == e then some a else none
          match other? with
          | none => acc
          | some other =>
              let ro := directRangeOf facts other
              if acc.hi < acc.lo || ro.hi < ro.lo then acc
              else if acc.hi + ro.hi < 2 ^ 64 then
                let kn := k.toNat
                if kn < ro.lo then ⟨1, 0⟩
                else
                  let lo' := if ro.hi ≤ kn then kn - ro.hi else 0
                  let hi' := kn - ro.lo
                  acc.inter ⟨lo', hi'⟩
              else acc
      | _ => acc
    match f.lhs, f.rhs with
    | l, .imm k => tryPair l k
    | .imm k, r => tryPair r k
    | _, _ => acc

/-- Refine `r0` against all paired-sum equality facts `(a + b) == k` in `facts`,
followed by parity tightening. -/
def refineSumFacts (facts : List PFact) (e : SymExpr) (p : Parity) (r0 : URange) : URange :=
  if p == .unknown then
    facts.foldl (init := r0) fun acc f => refineSumFact facts e acc f
  else
    let r1 := facts.foldl (init := r0) fun acc f =>
      let acc' := refineSumFact facts e acc f
      if acc' == acc then acc else acc'.refineParity p
    r1.refineParity p

/-- Minimal bitmask `2^k - 1` covering all values `≤ hi` (`0` if `hi = 0`, `2^64 - 1` if `hi ≥ 2^63`). -/
def hiBitsMask (hi : Nat) : Word :=
  if hi == 0 then 0
  else if hi ≥ 2 ^ 63 then 0xffffffffffffffff
  else UInt64.ofNat (2 ^ (hi.log2 + 1) - 1)

/-- Fast structural unsigned 64-bit interval `[lo, hi]` for `e` with depth bound `fuel`.
Refines `.reg` leaves with 1 fact pass, avoiding `refineRangeN 6` / `refineSumFacts` at every
internal AST node (prevents exponential blowup on DAG-shared XOR/OR/AND/ADD trees). -/
def rangeOfCore : Nat → List PFact → SymExpr → URange
  | 0, _, _ => {}
  | fuel + 1, facts, e =>
      match e with
      | .imm w => ⟨w.toNat, w.toNat⟩
      | .reg x =>
          let p := parityOfFuel 2 facts (.reg x)
          refineSumFacts facts (.reg x) p (refineRangeN 2 facts (.reg x) p {})
      | .load _ w .zero _ => ⟨0, w.mask.toNat⟩
      | .bin .ror .w32 _ _ | .bin .rol .w32 _ _ => ⟨0, 0xffffffff⟩
      | .bin .add .w64 a b =>
          let ra := rangeOfCore fuel facts a
          let rb := rangeOfCore fuel facts b
          if ra.hi + rb.hi < 2 ^ 64 then ⟨ra.lo + rb.lo, ra.hi + rb.hi⟩
          else
            match b with
            | .imm k =>
                let neg := 2 ^ 64 - k.toNat
                if neg ≤ ra.lo && ra.hi < 2 ^ 64 then ⟨ra.lo - neg, ra.hi - neg⟩
                else {}
            | _ => {}
      | .bin .sub .w64 a b =>
          let ra := rangeOfCore fuel facts a
          let rb := rangeOfCore fuel facts b
          if rb.hi ≤ ra.lo then ⟨ra.lo - rb.hi, ra.hi - rb.lo⟩ else {}
      | .bin .mul .w64 a b =>
          let ra := rangeOfCore fuel facts a
          let rb := rangeOfCore fuel facts b
          if ra.hi * rb.hi < 2 ^ 64 then ⟨ra.lo * rb.lo, ra.hi * rb.hi⟩ else {}
      | .bin .shl .w64 a (.imm k) =>
          let s := (k &&& 63).toNat
          let ra := rangeOfCore fuel facts a
          if ra.hi * 2 ^ s < 2 ^ 64 then ⟨ra.lo * 2 ^ s, ra.hi * 2 ^ s⟩ else {}
      | .bin .shr .w64 a (.imm k) =>
          let s := (k &&& 63).toNat
          let ra := rangeOfCore fuel facts a
          ⟨ra.lo / 2 ^ s, ra.hi / 2 ^ s⟩
      | .bin .and .w64 a b =>
          let ra := rangeOfCore fuel facts a
          let rb := rangeOfCore fuel facts b
          ⟨0, min ra.hi rb.hi⟩
      | .bin .or .w64 a b =>
          let ra := rangeOfCore fuel facts a
          let rb := rangeOfCore fuel facts b
          ⟨max ra.lo rb.lo, (hiBitsMask (max ra.hi rb.hi)).toNat⟩
      | .bin .xor .w64 a b =>
          let ra := rangeOfCore fuel facts a
          let rb := rangeOfCore fuel facts b
          ⟨0, (hiBitsMask (max ra.hi rb.hi)).toNat⟩
      | .select _ _ _ _ t f =>
          let rt := rangeOfCore fuel facts t
          let rf := rangeOfCore fuel facts f
          ⟨min rt.lo rf.lo, max rt.hi rf.hi⟩
      | _ => {}

/-- Compute a sound unsigned 64-bit interval `[lo, hi]` for `e` from `facts`. -/
def rangeOf (facts : List PFact) : SymExpr → URange
  | .imm w => ⟨w.toNat, w.toNat⟩
  | e =>
      let base := rangeOfCore 4 facts e
      let p := parityOf facts e
      refineSumFacts facts e p (refineRangeN 6 facts e p base)

/-! ## Fact-aware algebraic normalization (`normFacts`, `exprEquivFacts`) -/

/-- Check whether `c.holds w a b` is directly implied by a single fact `f`. -/
def factMatches (f : PFact) (c : Cond) (w : Width) (a b : SymExpr) : Option Bool :=
  if f.width != w then none
  else
    let direct : Option Bool :=
      if f.cond == c then some f.result
      else if f.cond == condNegate c then some (!f.result)
      else none
    match direct with
    | some r =>
        if f.lhs == a && f.rhs == b then some r
        else
          let swapped : Option Bool :=
            if f.cond == condSwap c then some f.result
            else if f.cond == condNegate (condSwap c) then some (!f.result)
            else none
          match swapped with
          | some rs => if f.lhs == b && f.rhs == a then some rs else none
          | none => none
    | none =>
        let swapped : Option Bool :=
          if f.cond == condSwap c then some f.result
          else if f.cond == condNegate (condSwap c) then some (!f.result)
          else none
        match swapped with
        | some rs => if f.lhs == b && f.rhs == a then some rs else none
        | none => none

/-- Decide a 64-bit unsigned comparison from intervals `ra, rb`. -/
def condFromRanges (c : Cond) (ra rb : URange) : Option Bool :=
  if ra.hi < ra.lo || rb.hi < rb.lo then none
  else match c with
  | .ult => if ra.hi < rb.lo then some true else if rb.hi ≤ ra.lo then some false else none
  | .ule => if ra.hi ≤ rb.lo then some true else if rb.hi < ra.lo then some false else none
  | .ugt => if rb.hi < ra.lo then some true else if ra.hi ≤ rb.lo then some false else none
  | .uge => if rb.hi ≤ ra.lo then some true else if ra.hi < rb.lo then some false else none
  | .eq =>
      if ra.lo == ra.hi && rb.lo == rb.hi && ra.lo == rb.lo then some true
      else if ra.hi < rb.lo || rb.hi < ra.lo then some false
      else none
  | .ne =>
      if ra.hi < rb.lo || rb.hi < ra.lo then some true
      else if ra.lo == ra.hi && rb.lo == rb.hi && ra.lo == rb.lo then some false
      else none
  | _ => none

/-- Refine an upper bound `hi0` for `e` using 1-step `e < m` / `e ≤ m` facts where
`directRangeOf facts m` provides an upper bound. -/
def transHiOfCore (facts : List PFact) (e : SymExpr) (hi0 : Nat) : Nat :=
  facts.foldl (init := hi0) fun acc f =>
    if f.width != .w64 then acc
    else
      let chk (strict : Bool) (m : SymExpr) : Nat :=
        let rm := directRangeOf facts m
        if rm.lo ≤ rm.hi then
          if strict then
            if rm.hi > 0 then min acc (rm.hi - 1) else acc
          else min acc rm.hi
        else acc
      match f.cond, f.result with
      | .ult, true => if f.lhs == e then chk true f.rhs else acc
      | .ule, true => if f.lhs == e then chk false f.rhs else acc
      | .ugt, true => if f.rhs == e then chk true f.lhs else acc
      | .uge, true => if f.rhs == e then chk false f.lhs else acc
      | .uge, false => if f.lhs == e then chk true f.rhs else acc
      | .ugt, false => if f.lhs == e then chk false f.rhs else acc
      | .ule, false => if f.rhs == e then chk true f.lhs else acc
      | .ult, false => if f.rhs == e then chk false f.lhs else acc
      | _, _ => acc

/-- Depth-bounded fact-aware normalizer: performs `SymExpr.norm` plus parity/range-justified
rewrites (`even ||| 1 → even + 1`, range-proven redundant bitmask
narrowing/elimination, untag-of-tag `(2*u+1)>>>1 → u`, `(even+1)>>>s → even>>>s`,
and fact/range-decided `.select` and `.test` folding) up to depth `fuel`
(preventing exponential blowup on DAG-shared expressions). -/
private def asShl1OfShr1 (e : SymExpr) : Option SymExpr :=
  match asShl64Imm e with
  | some (inner, k1) =>
      if k1 == 1 then
        match asShr64Imm inner with
        | some (x, k2) => if k2 == 1 then some x else none
        | none => none
      else none
  | none => none

private def normFactsBinRes (facts : List PFact) (res : SymExpr) : SymExpr :=
  match res with
  | .bin o w x y =>
      if w != .w64 then res
      else match o with
      | .add =>
          match y with
          | .imm k =>
              if k == 1 then
                match asShl1OfShr1 x with
                | some u => if parityOf facts u == .odd then u else res
                | none => res
              else res
          | _ => res
      | .shl =>
          match asShl1OfShr1 res with
          | some u => if parityOf facts u == .even then u else res
          | none => res
      | .or =>
          match y with
          | .imm k => if k == 1 && parityOf facts x == .even then mkAdd64 x (.imm 1) else res
          | _ => res
      | .and =>
          match y with
          | .imm k =>
              if k == 1 then
                match parityOf facts x with
                | .odd => .imm 1
                | .even => .imm 0
                | .unknown => res
              else
                let rx := rangeOfCore 3 facts x
                let k' := if rx.lo ≤ rx.hi then k &&& hiBitsMask rx.hi else k
                if k' == 0 then .imm 0
                else if k' == 1 then
                  match parityOf facts x with
                  | .odd => .imm 1
                  | .even => .imm 0
                  | .unknown => mkBin .and .w64 x (.imm 1)
                else if rx.lo ≤ rx.hi && k' == hiBitsMask rx.hi then x
                else if k' != k then mkBin .and .w64 x (.imm k')
                else res
          | _ => res
      | .shr =>
          match y with
          | .imm c =>
              let s := (c &&& 63).toNat
              if s == 0 then res
              else
                let rx := rangeOfCore 3 facts x
                if rx.lo ≤ rx.hi && rx.hi < 2 ^ s then .imm 0
                else match asAdd64 x with
                | some (lhs, .imm k) =>
                    match (if k == 1 then asShl64Imm lhs else none) with
                    | some (u, 1) =>
                        if s == 1 then
                          let ru := rangeOfCore 3 facts u
                          if ru.lo ≤ ru.hi && ru.hi < 2 ^ 63 then u else res
                        else mkBin .shr .w64 (.bin .shl .w64 u (.imm 1)) (.imm c)
                    | _ =>
                        if k == 1 && parityOf facts lhs == .even then mkBin .shr .w64 lhs (.imm c)
                        else if s == 1 && k.toNat ≤ 16 && k.toNat % 2 == 0 then
                          let ry := rangeOfCore 3 facts lhs
                          let hy := transHiOfCore facts lhs ry.hi
                          if hy + k.toNat < 2 ^ 64 then
                            mkAdd64 (mkBin .shr .w64 lhs (.imm 1)) (.imm (k >>> 1))
                          else res
                        else if s == 1 && k == UInt64.ofNat (2 ^ 64 - 2) then
                          let ry := rangeOfCore 3 facts lhs
                          if ry.lo ≤ ry.hi && 2 ≤ ry.lo then
                            mkAdd64 (mkBin .shr .w64 lhs (.imm 1)) (.imm (UInt64.ofNat (2 ^ 64 - 1)))
                          else res
                        else res
                | _ => res
          | _ => res
      | .udiv =>
          match y with
          | .imm d =>
              let rx := rangeOfCore 3 facts x
              if d != 0 && rx.lo ≤ rx.hi && rx.hi < d.toNat then .imm 0 else res
          | _ => res
      | .urem =>
          match y with
          | .imm d =>
              let rx := rangeOfCore 3 facts x
              if d != 0 && rx.lo ≤ rx.hi && rx.hi < d.toNat then x else res
          | _ => res
      | _ => res
  | _ => res

def SymExpr.normFactsFuel : Nat → List PFact → SymExpr → SymExpr
  | 0, _, e => e
  | fuel + 1, facts, e =>
      match e with
      | .reg x => .reg x
      | .imm w => .imm w
      | .ctx => .ctx
      | .bin o w a b =>
          let a' := a.normFactsFuel fuel facts
          let b' := b.normFactsFuel fuel facts
          normFactsBinRes facts (mkBin o w a' b')
      | .select c w a b t f =>
          let a' := a.normFactsFuel fuel facts
          let b' := b.normFactsFuel fuel facts
          let decided : Option Bool :=
            match facts.findSome? (fun pf => factMatches pf c w a' b') with
            | some r => some r
            | none =>
                if w == .w64 && condUsesRanges c then
                  condFromRanges c (rangeOfCore 2 facts a') (rangeOfCore 2 facts b')
                else none
          match decided with
          | some true => t.normFactsFuel fuel facts
          | some false => f.normFactsFuel fuel facts
          | none => SymExpr.norm (.select c w a' b' (t.normFactsFuel fuel facts) (f.normFactsFuel fuel facts))
      | .test c w a b =>
          let a' := a.normFactsFuel fuel facts
          let b' := b.normFactsFuel fuel facts
          let decided : Option Bool :=
            match facts.findSome? (fun pf => factMatches pf c w a' b') with
            | some r => some r
            | none =>
                if w == .w64 && condUsesRanges c then
                  condFromRanges c (rangeOfCore 2 facts a') (rangeOfCore 2 facts b')
                else none
          match decided with
          | some true => .imm 1
          | some false => .imm 0
          | none => SymExpr.norm (.test c w a' b')
      | .bsr64 a => SymExpr.norm (.bsr64 (a.normFactsFuel fuel facts))
      | .mulHi .. | .divQ .. | .divR .. | .addCLo .. | .addCHi .. | .subBLo .. | .subBHi .. => e
      | .load s w e a => .load s w e (a.normFactsFuel fuel facts)

/-- Fact-aware normalizer bounded to depth 6 (O(1) when `facts` is empty). -/
def SymExpr.normFacts (facts : List PFact) (e : SymExpr) : SymExpr :=
  e.normFactsFuel 6 facts

/-- The right-hand side `e` of `f` when `f` is a register definition `x = e`: a 64-bit `eq`
fact with result `true`, left-hand side `.reg x`, and a right-hand side that is neither a
register nor a constant. Such a fact lets a register keep its name in the symbolic state (it is
not substituted by its definition) while equivalence checks can still see through it. -/
def PFact.defOf? (x : VReg) (f : PFact) : Option SymExpr :=
  if f.cond == .eq && f.width == .w64 && f.result && f.lhs == .reg x then
    match f.rhs with
    | .reg _ | .imm _ | .ctx => none
    | e => some e
  else none

/-- Whether `f` is a register definition (`PFact.defOf?`). -/
def PFact.isDef (f : PFact) : Bool :=
  match f.lhs with
  | .reg x => (f.defOf? x).isSome
  | _ => false

/-- Replace registers defined by a register-definition fact (`PFact.defOf?`) with their
right-hand sides, through `.bin`, `.select`, `.test` nodes and load addresses, up to depth `fuel`. -/
def SymExpr.expandDefsFuel : Nat → List PFact → SymExpr → SymExpr
  | 0, _, e => e
  | fuel + 1, facts, e =>
      match e with
      | .reg x =>
          match facts.findSome? (PFact.defOf? x) with
          | some d => d.expandDefsFuel fuel facts
          | none => .reg x
      | .bin o w a b => .bin o w (a.expandDefsFuel fuel facts) (b.expandDefsFuel fuel facts)
      | .select c w a b t f =>
          .select c w (a.expandDefsFuel fuel facts) (b.expandDefsFuel fuel facts)
            (t.expandDefsFuel fuel facts) (f.expandDefsFuel fuel facts)
      | .test c w a b => .test c w (a.expandDefsFuel fuel facts) (b.expandDefsFuel fuel facts)
      | .load s w x a => .load s w x (a.expandDefsFuel fuel facts)
      | _ => e

/-- `expandDefsFuel` at depth 8. -/
def SymExpr.expandDefs (facts : List PFact) (e : SymExpr) : SymExpr :=
  e.expandDefsFuel 8 facts

/-- Fact-aware semantic equivalence check between two `SymExpr`s. The last resort expands
registers defined by register-definition facts (`PFact.defOf?`) on both sides. -/
def exprEquivFacts (facts : List PFact) (e1 e2 : SymExpr) : Bool :=
  if exprEquiv e1 e2 then true
  else if facts.isEmpty then false
  else exprEquiv (e1.normFacts facts) (e2.normFacts facts) ||
    (facts.any PFact.isDef &&
      exprEquiv ((e1.expandDefs facts).normFacts facts) ((e2.expandDefs facts).normFacts facts))

/-- Whether `ult.64 lo hi` is implied by a tagged/untagged bounds check in `facts`:
- untagged `lo < ((hi <<< 1) + 1) >>> 1` or `lo < (hi <<< 1) >>> 1`,
- tagged `x < (hi <<< 1) + 1` with `lo = x >>> 1` and `odd x`,
- constant `2*k + 1 < (hi <<< 1) + 1` with `lo = .imm k` and `k < 2^63`.
All cases hold unconditionally modulo 2^64 with zero overflow assumption on `hi`! -/
def taggedUltFromFacts (facts : List PFact) (lo hi : SymExpr) : Bool :=
  if facts.isEmpty then false
  else
  let shlHi := mkBin .shl .w64 hi (.imm 1)
  let tagHi := mkAdd64 shlHi (.imm 1)
  let untagTagHi := mkBin .shr .w64 tagHi (.imm 1)
  let untagShlHi := mkBin .shr .w64 shlHi (.imm 1)
  facts.any (fun f =>
    factMatches f .ult .w64 lo untagTagHi == some true ||
    factMatches f .ult .w64 lo untagShlHi == some true) ||
  match lo with
  | .bin .shr .w64 x (.imm 1) =>
      parityOf facts x == .odd &&
      facts.any (fun f => factMatches f .ult .w64 x tagHi == some true)
  | .imm k =>
      decide (k.toNat < 2 ^ 63) &&
      let tagK : SymExpr := .imm (UInt64.ofNat (2 * k.toNat + 1))
      let tagHiOr := mkBin .or .w64 shlHi (.imm 1)
      (decide (2 * k.toNat + 1 < (rangeOf facts tagHi).lo) ||
       decide (2 * k.toNat + 1 < (rangeOf facts tagHiOr).lo) ||
       facts.any (fun f => factMatches f .ult .w64 tagK tagHi == some true))
  | _ => false

/-- Core decision procedure for `c.holds w a' b'` (on already-normalized `a', b'`). -/
def condFromFactsCore (facts : List PFact) (c : Cond) (w : Width) (a' b' : SymExpr) : Option Bool :=
  match condStatic c w a' b' with
  | some r => some r
  | none =>
    match facts.findSome? (fun f => factMatches f c w a' b') with
    | some r => some r
    | none =>
      let fromParity : Option Bool :=
        if c == .tz || c == .tnz then
          let x? : Option SymExpr :=
            if b' == .imm 1 then some a' else if a' == .imm 1 then some b' else none
          match x? with
          | some x =>
              match parityOf facts x with
              | .even => some (c == .tz)
              | .odd => some (c == .tnz)
              | .unknown => none
          | none => none
        else none
      match fromParity with
      | some r => some r
      | none =>
          if w == .w64 && condUsesRanges c then
            match condFromRanges c (rangeOf facts a') (rangeOf facts b') with
            | some r => some r
            | none =>
                match c with
                | .ult => if taggedUltFromFacts facts a' b' then some true else none
                | .uge => if taggedUltFromFacts facts a' b' then some false else none
                | .ugt => if taggedUltFromFacts facts b' a' then some true else none
                | .ule => if taggedUltFromFacts facts b' a' then some false else none
                | _ => none
          else none

/-- Decide `c.holds w a b` from static identities, direct facts, parity, interval bounds,
`normFacts` algebraic/range simplification, and `select`/`test` unwrapping. -/
def condFromFacts (facts : List PFact) (c : Cond) (w : Width) (a b : SymExpr) : Option Bool :=
  let a' := a.norm; let b' := b.norm
  match condFromFactsCore facts c w a' b' with
  | some r => some r
  | none =>
      let res2 :=
        if facts.isEmpty then none
        else
          let af := a'.normFacts facts; let bf := b'.normFacts facts
          if af == a' && bf == b' then none else condFromFactsCore facts c w af bf
      match res2 with
      | some r => some r
      | none =>
          match unwrapSelectCond c w a' b' with
          | some (c1, w1, a1, b1) => condFromFactsCore facts c1 w1 a1.norm b1.norm
          | none => none

def transHiOf (facts : List PFact) (e : SymExpr) (hi0 : Nat) : Nat :=
  let base := match e with
    | .bin .add .w64 x (.imm k) =>
        let hx := transHiOfCore facts x (rangeOf facts x).hi
        if k == UInt64.ofNat (2 ^ 64 - 1) && parityOf facts x == .odd then
          min hi0 (hx - 1)
        else if hx + k.toNat < 2 ^ 64 then
          min hi0 (hx + k.toNat)
        else hi0
    | _ => hi0
  transHiOfCore facts e base

/-- Decide whether `o.eval a b` is guaranteed not to overflow (`some false`) from `facts`. -/
def ovfFromFacts (facts : List PFact) (o : Ovf) (a b : SymExpr) : Option Bool :=
  let a' := a.norm; let b' := b.norm
  match a', b' with
  | .imm va, .imm vb => some (o.eval va vb).2
  | _, _ =>
    let ra := rangeOf facts a'
    let rb := rangeOf facts b'
    if ra.hi < ra.lo || rb.hi < rb.lo then none
    else match o with
    | .addC =>
        let ha := transHiOf facts a' ra.hi
        let hb := transHiOf facts b' rb.hi
        if ha + hb < 2 ^ 64 then some false else none
    | .subB => if rb.hi ≤ ra.lo then some false else none
    | .mulOvf =>
        let ha := transHiOf facts a' ra.hi
        let hb := transHiOf facts b' rb.hi
        if ha * hb < 2 ^ 64 then some false else none

/-! ## Intra-segment symbolic memory (store-to-load forwarding, load CSE, DSE) -/

/-- Structured base-plus-constant-displacement address form for sound non-aliasing. -/
inductive MemBase where
  | zero
  | ctx
  | expr (e : SymExpr)
  deriving BEq, Inhabited

/-- Structured address when `index = none` and `disp` fits signed 32-bit; `none` otherwise. -/
structure ConstAddr where
  base : MemBase
  disp : Int
  deriving BEq, Inhabited

/-- Extract a `ConstAddr` from a `Lir.Addr` when `index = none` and `disp` fits signed 32-bit. -/
def toConstAddr (lookup : VReg → SymExpr) (m : Addr) : Option ConstAddr :=
  if m.index.isSome || !decide (-2147483648 ≤ m.disp ∧ m.disp < 2147483648) then none
  else
    let b := match m.base with
      | none => .zero
      | some .ctx => .ctx
      | some (.v x) => .expr (lookup x).norm
    some ⟨b, m.disp⟩

def toConstAddrEnv (env : Src.NatMap SymExpr) (m : Addr) : Option ConstAddr :=
  if m.index.isSome || !decide (-2147483648 ≤ m.disp ∧ m.disp < 2147483648) then none
  else
    let b := match m.base with
      | none => .zero
      | some .ctx => .ctx
      | some (.v x) => .expr (env.getD x (.reg x)).norm
    some ⟨b, m.disp⟩

/-- Two `ConstAddr` accesses are **must-alias** when they have the exact same base,
displacement, and width. -/
def constAddrSame (w1 : Width) (a1 : Option ConstAddr) (w2 : Width) (a2 : Option ConstAddr) : Bool :=
  w1 == w2 && a1.isSome && a1 == a2

/-- Two accesses are **must-disjoint** (guaranteed byte-disjoint modulo 2^64 for all
runtime base words!) when both have `ConstAddr` with identical base, i32 displacements,
and non-overlapping intervals `[d1, d1 + w1.bytes)` and `[d2, d2 + w2.bytes)`. -/
def constAddrDisjoint (w1 : Width) (a1 : Option ConstAddr) (w2 : Width) (a2 : Option ConstAddr) : Bool :=
  match a1, a2 with
  | some c1, some c2 =>
      c1.base == c2.base &&
      decide (-2147483648 ≤ c1.disp ∧ c1.disp < 2147483648) &&
      decide (-2147483648 ≤ c2.disp ∧ c2.disp < 2147483648) &&
      decide (c1.disp + (w1.bytes : Int) ≤ c2.disp ∨ c2.disp + (w2.bytes : Int) ≤ c1.disp)
  | _, _ => false

/-- One symbolic write entry in the segment write log (newest first). -/
structure MemWrite where
  width : Width
  addr : SymExpr
  caddr : Option ConstAddr
  val : SymExpr
  deriving BEq, Inhabited

/-- Segment memory state: normalized write list (newest first). -/
abbrev SymMem := List MemWrite

/-- Drop the first exact-shadowed write `(w, ca)` from `ws`, stopping at any may-aliasing
write (cannot commute past a may-alias). -/
def dropShadowed (w : Width) (ca : Option ConstAddr) : List MemWrite → List MemWrite
  | [] => []
  | wr :: rest =>
      if constAddrSame w ca wr.width wr.caddr then rest
      else if constAddrDisjoint w ca wr.width wr.caddr then wr :: dropShadowed w ca rest
      else wr :: rest

/-- Record a store `(w, addr, ca, val)` into `sm`, absorbing any shadowed dead store. -/
def SymMem.write (sm : SymMem) (w : Width) (addr : SymExpr) (ca : Option ConstAddr)
    (val : SymExpr) : SymMem :=
  let entry : MemWrite := { width := w, addr := addr.norm, caddr := ca, val := val.norm }
  entry :: dropShadowed w ca sm

/-- Truncate/extend a stored expression `v` to match a load of width `w` and extension `e`.
Zero-extension at `w64` is identity; narrower zero-extension masks with `w.mask`.
Sign-extension is only forwarded when `v` is an immediate constant (or `w = .w64`). -/
def forwardVal (w : Width) (e : Ext) (v : SymExpr) : Option SymExpr :=
  match w, e with
  | .w64, _ => some v
  | _, .zero => some (mkBin .and .w64 v (.imm w.mask))
  | _, .sign =>
      match v with
      | .imm k => some (.imm (sext w (w.truncate k)))
      | _ => none

/-- Walk the segment write log to either forward a stored value (`Sum.inl expr`) or
return the minimal relevant write suffix (`Sum.inr ws`) after skipping all trailing
must-disjoint stores. -/
def SymMem.readAux (w : Width) (e : Ext) (ca : Option ConstAddr) :
    List MemWrite → Sum SymExpr (List MemWrite)
  | [] => .inr []
  | wr :: rest =>
      if constAddrSame w ca wr.width wr.caddr then
        match forwardVal w e wr.val with
        | some v => .inl v
        | none => .inr (wr :: rest)
      else if constAddrDisjoint w ca wr.width wr.caddr then
        readAux w e ca rest
      else
        .inr (wr :: rest)

/-- Check whether byte store value `vByte` writes byte lane `k` (`0 ≤ k < 8`) of wide value
`vWide` (matching `vByte.toUInt8 = (vWide >>> (8 * k)).toUInt8`). -/
def byteValMatches (vByte vWide : SymExpr) (k : Nat) : Bool :=
  let b := match vByte.norm with
    | .bin .and .w64 x (.imm 0xff) => x
    | .bin .and .w32 x (.imm 0xff) => x
    | e => e
  let vw := vWide.norm
  match b, vw with
  | .imm bc, .imm wc => bc.toUInt8 == (wc >>> UInt64.ofNat (8 * k)).toUInt8
  | _, _ =>
      if k == 0 then
        exprEquiv b vw ||
        match b with
        | .bin .and .w64 x (.imm 0xffffffff) => exprEquiv x vw
        | .bin .and .w64 x (.imm 0xffff) => exprEquiv x vw
        | _ => false
      else
        match b with
        | .bin .shr .w64 x (.imm sh) =>
            (sh &&& 63).toNat == 8 * k && exprEquiv x vw
        | .bin .shr .w32 x (.imm sh) =>
            k < 4 && (sh &&& 31).toNat == 8 * k && exprEquiv x vw
        | _ => false

/-- Find an unclaimed byte lane `k < n` whose address and value match byte write `wr`. -/
def findWideStoreLane (addrWide valWide : SymExpr) (n mask : Nat) (wr : MemWrite) :
    Nat → Option Nat
  | 0 => none
  | j + 1 =>
      let k := n - (j + 1)
      if (mask &&& (1 <<< k)) == 0 &&
         exprEquiv wr.addr (mkAdd64 addrWide (.imm (UInt64.ofNat k))) &&
         byteValMatches wr.val valWide k then
        some k
      else findWideStoreLane addrWide valWide n mask wr j

/-- Collect the bitmask of distinct LE byte lanes written by `pfx` for `(addrWide, valWide)`. -/
def matchWideStoreGo (addrWide valWide : SymExpr) (n : Nat) (mask : Nat) :
    List MemWrite → Option Nat
  | [] => some mask
  | wr :: rest =>
      if wr.width != .w8 then none
      else match findWideStoreLane addrWide valWide n mask wr n with
      | some k => matchWideStoreGo addrWide valWide n (mask ||| (1 <<< k)) rest
      | none => none

/-- Match `w.bytes` consecutive newest `.w8` writes in `ws` (in any byte-lane permutation)
covering every offset `0 .. w.bytes - 1` of a single wide store `(w, addrWide, valWide)`,
returning the remaining write tail. -/
def matchWideStoreBytes (w : Width) (addrWide valWide : SymExpr) (ws : List MemWrite) :
    Option (List MemWrite) :=
  if w == .w8 then none
  else
    let n := w.bytes
    let pfx := ws.take n
    if pfx.length != n then none
    else match matchWideStoreGo addrWide valWide n 0 pfx with
      | some m => if m == (1 <<< n) - 1 then some (ws.drop n) else none
      | none => none

/-- Check that two normalized write lists `ws1` and `ws2` produce identical byte memory
(matching entry-by-entry with equivalent width, address, and value, or coalescing `w.bytes`
consecutive LE byte writes in `ws1` against a single wide write in `ws2`). -/
def writesEquiv : List MemWrite → List MemWrite → Bool
  | [], [] => true
  | w1 :: r1, w2 :: r2 =>
      if w1.width == w2.width && exprEquiv w1.addr w2.addr && exprEquiv w1.val w2.val then
        writesEquiv r1 r2
      else
        match matchWideStoreBytes w2.width w2.addr w2.val (w1 :: r1) with
        | some r1' => writesEquiv r1' r2
        | none => false
  | _, _ => false

/-- Append-only snapshot table for a single straight-line segment. Entry `0` is always `[]`
(the segment-entry memory `mem₀`). -/
abbrev SnapTable := Array (List MemWrite)

def SnapTable.init : SnapTable := #[[]]

/-- Intern a normalized write suffix `ws` into `st`, reusing any equivalent existing entry. -/
def SnapTable.intern (st : SnapTable) (ws : List MemWrite) : Nat × SnapTable :=
  let rec find (i : Nat) : Option Nat :=
    match i with
    | 0 => none
    | i + 1 =>
        let idx := st.size - (i + 1)
        match st[idx]? with
        | some existing => if writesEquiv existing ws then some idx else find i
        | none => find i
  match find st.size with
  | some id => (id, st)
  | none => (st.size, st.push ws)

/-- Extract a candidate wide value `vWide` from a normalized byte-store expression `(v >>> 8*k)`
(with optional `& 0xff` mask). -/
def extractWideVal? (wr : MemWrite) : Option SymExpr :=
  let b := match wr.val with
    | .bin .and .w64 x (.imm 0xff) => x
    | .bin .and .w32 x (.imm 0xff) => x
    | e => e
  match b with
  | .bin .shr .w64 x (.imm _) => some x
  | .bin .shr .w32 x (.imm _) => some x
  | _ => none

/-- If `ws` starts with `w.bytes` consecutive LE `.w8` writes at `addr + 0 .. addr + (w.bytes - 1)`
of a single wide value `vWide`, forward `forwardVal w .zero vWide` directly for a `.zero`-extended
wide load. -/
def forwardWideBytes (w : Width) (e : Ext) (addr : SymExpr) (ws : List MemWrite) : Option SymExpr :=
  if w == .w8 || e != .zero then none
  else
    let pfx := ws.take w.bytes
    if pfx.length != w.bytes then none
    else match pfx.findSome? extractWideVal? with
    | none => none
    | some vWide =>
        match matchWideStoreBytes w addr vWide ws with
        | some _ => forwardVal w .zero vWide
        | none => none

/-- Evaluate a load `(w, e, addr, ca)` in segment memory `sm` against snapshot table `st`,
performing store-to-load forwarding (including coalesced byte-store forwarding) and load-CSE
snapshot canonicalization. -/
def SymMem.read (sm : SymMem) (st : SnapTable) (w : Width) (e : Ext) (addr : SymExpr)
    (ca : Option ConstAddr) : SymExpr × SnapTable :=
  match SymMem.readAux w e ca sm with
  | .inl v => (v, st)
  | .inr ws =>
      match forwardWideBytes w e addr.norm ws with
      | some v => (v, st)
      | none =>
          let (id, st') := st.intern ws
          (.load id w e addr.norm, st')

/-- Check that two segment memory states produce identical final memory. -/
def symMemEquiv (sm1 sm2 : SymMem) : Bool :=
  writesEquiv sm1 sm2

/-- A known memory-contents fact at block entry: `loadWord mem width .zero addr = some val`,
with both `addr` and `val` memory-free and total. -/
structure MemFact where
  width : Width
  addr : SymExpr
  val : SymExpr
  deriving BEq, Inhabited

def MemFact.isMemFree (m : MemFact) : Bool :=
  m.addr.isMemFree && m.val.isMemFree

/-- Decompose a normalized 64-bit address expression into `(base, disp)` when it has the form
`base + disp` (with `0 ≤ disp < 2^31`) or bare `base` (`disp = 0`). -/
def splitAddrOff : SymExpr → SymExpr × Nat
  | .bin .add .w64 b (.imm d) =>
      if d.toNat < 2 ^ 31 then (b, d.toNat) else (.bin .add .w64 b (.imm d), 0)
  | e => (e, 0)

/-- Whether access `(w1, a1)` is provably byte-disjoint modulo 2^64 from store `(w2, a2)` under
dominating `facts`: either both share the same base with disjoint constant displacements in
`[0, 2^31)`, or `(w1, a1)` is a header field `[base + d1, base + d1 + w1) ⊆ [base, base + 24)`
and `(w2, a2)` is a bounded indexed element store `[base + idx + d2, ...)` with `24 ≤ d2 < 2^31`
and `d2 + hi(idx) + w2 < 2^64`. -/
def symAddrDisjoint (facts : List PFact) (w1 : Width) (a1 : SymExpr) (w2 : Width) (a2 : SymExpr) : Bool :=
  let (b1, d1) := splitAddrOff a1
  let (b2, d2) := splitAddrOff a2
  if b1 == b2 then
    decide (d1 + w1.bytes ≤ d2 ∨ d2 + w2.bytes ≤ d1)
  else if d1 + w1.bytes ≤ 24 && 24 ≤ d2 then
    let idx? : Option SymExpr := match b2 with
      | .bin .add .w64 x y =>
          if x == b1 then some y else if y == b1 then some x else none
      | _ => none
    match idx? with
    | none => false
    | some idx =>
        let r := rangeOfCore 3 facts idx
        decide (r.lo ≤ r.hi ∧ d2 + r.hi + w2.bytes < 2 ^ 64)
  else false

/-- Whether a memory-contents fact `(w, addr)` in segment-entry memory `mem₀` survives every
write in `sm` (all writes are provably byte-disjoint from `(w, addr)`). -/
def memFactSurvives (facts : List PFact) (sm : SymMem) (w : Width) (addr : SymExpr) : Bool :=
  sm.all fun wr => symAddrDisjoint facts w addr wr.width wr.addr

/-- Whether storing `(w, addr, ca, val)` onto write log `sm` is a provable no-op self-store
because either `val` was directly loaded from `(w, .zero, addr)` in segment-entry memory `mem₀`
or `memEq0` records `(w, addr, val)` in `mem₀`, and every prior write in `sm` is byte-disjoint
from `(w, ca)`. -/
def isSelfStore (facts : List PFact) (memEq0 : List MemFact) (sm : SymMem)
    (w : Width) (addr : SymExpr) (ca : Option ConstAddr) (val : SymExpr) : Bool :=
  sm.all (fun wr => constAddrDisjoint w ca wr.width wr.caddr) &&
  ((match val with
    | .load 0 w' .zero a' => w' == w && exprEquivFacts facts a' addr
    | _ => false) ||
   memEq0.any (fun mf =>
     mf.width == w && exprEquivFacts facts mf.addr addr && exprEquivFacts facts mf.val val))

/-- Strip an optional redundant `& 0xff` mask around a zero-extending byte load. -/
def stripByteMask : SymExpr → SymExpr
  | .bin .and .w64 x (.imm 0xff) => x
  | .bin .and .w32 x (.imm 0xff) => x
  | e => e

/-- Match a single shifted LE byte load at lane `k < maxBytes` relative to `(snap, base)`. -/
def matchWideLoadLane (snap : Nat) (base : SymExpr) (maxBytes : Nat) (e : SymExpr) : Option Nat :=
  match e with
  | .bin .shl w inner (.imm sh) =>
      if !(w == .w64 || (w == .w32 && maxBytes ≤ 4)) then none
      else
        let shN := (sh &&& shiftMask w).toNat
        if shN % 8 != 0 then none
        else
          let k := shN / 8
          if !(k < maxBytes && k < w.bytes) then none
          else match stripByteMask inner with
          | .load s .w8 .zero a =>
              if s == snap && exprEquiv a (mkAdd64 base (.imm (UInt64.ofNat k))) then some k
              else none
          | _ => none
  | _ =>
      match stripByteMask e with
      | .load s .w8 .zero a =>
          if s == snap && 0 < maxBytes && exprEquiv a base then some 0 else none
      | _ => none

/-- Recursively collect the bitmask of disjoint byte lanes (`0 .. maxBytes - 1`) combined by
any tree of `.or`/`.add` over LE shifted byte loads from `(snap, base)`. -/
def collectWideLoadMask (snap : Nat) (base : SymExpr) (maxBytes : Nat) : SymExpr → Option Nat
  | .bin o w a b =>
      if (o == .or || o == .add) && (w == .w64 || (w == .w32 && maxBytes ≤ 4)) then
        match collectWideLoadMask snap base maxBytes a, collectWideLoadMask snap base maxBytes b with
        | some m1, some m2 =>
            if (m1 &&& m2) == 0 then some (m1 ||| m2) else none
        | _, _ => none
      else
        (matchWideLoadLane snap base maxBytes (.bin o w a b)).map (1 <<< ·)
  | e =>
      (matchWideLoadLane snap base maxBytes e).map (1 <<< ·)

/-- Check whether `e` is a byte-load-shift-or/add tree reconstructing the exact `w.bytes`
little-endian bytes of `.load snap w .zero base` (`w ∈ {.w16, .w32, .w64}`). -/
def isWideLoadMatch (snap : Nat) (w : Width) (base e : SymExpr) : Bool :=
  w != .w8 && collectWideLoadMask snap base w.bytes e.norm == some ((1 <<< w.bytes) - 1)


end Sym

section Lin
open IxCC

open IxCC.Lir (Cond Width Word)

/-- The difference constraint `u ≤ v + c` between the unsigned values of `u` and `v`. -/
structure LinEdge where
  u : SymExpr
  v : SymExpr
  c : Int
  deriving Inhabited

/-- The constraints a 64-bit order or equality fact asserts. -/
def linFactEdges (f : PFact) : List LinEdge :=
  if f.width != .w64 then []
  else match f.cond, f.result with
  | .ult, true | .uge, false => [⟨f.lhs, f.rhs, -1⟩]
  | .ugt, true | .ule, false => [⟨f.rhs, f.lhs, -1⟩]
  | .ule, true | .ugt, false => [⟨f.lhs, f.rhs, 0⟩]
  | .uge, true | .ult, false => [⟨f.rhs, f.lhs, 0⟩]
  | .eq, true | .ne, false => [⟨f.lhs, f.rhs, 0⟩, ⟨f.rhs, f.lhs, 0⟩]
  | _, _ => []

/-- `e`'s interval from `facts`, as constraints against the constant `0`. -/
def linRangeEdges (facts : List PFact) (e : SymExpr) : List LinEdge :=
  let r := rangeOf facts e
  if r.lo ≤ r.hi then [⟨e, .imm 0, r.hi⟩, ⟨.imm 0, e, -(r.lo : Int)⟩] else []

/-- For `e = x + k`: the exact offset between `e` and `x` when the addition never wraps, or
always wraps exactly once, over `x`'s interval. -/
def linOffsetEdges (facts : List PFact) (e : SymExpr) : List LinEdge :=
  match e with
  | .bin .add .w64 x (.imm k) =>
      let rx := rangeOf facts x
      if rx.hi + k.toNat < 2 ^ 64 then
        [⟨e, x, (k.toNat : Int)⟩, ⟨x, e, -(k.toNat : Int)⟩]
      else if 2 ^ 64 ≤ rx.lo + k.toNat then
        [⟨e, x, (k.toNat : Int) - 2 ^ 64⟩, ⟨x, e, 2 ^ 64 - (k.toNat : Int)⟩]
      else []
  | _ => []

/-- The constraints that hold whenever node `e` evaluates: its interval, and for `e = x + k`
the offset to `x` and `x`'s interval. -/
def linNodeEdges (facts : List PFact) (e : SymExpr) : List LinEdge :=
  linRangeEdges facts e ++ linOffsetEdges facts e ++
    match e with
    | .bin .add .w64 x (.imm _) => linRangeEdges facts x
    | _ => []

/-- Facts the walk reads (the first 64-bit ones). -/
def linMaxFacts : Nat := 24

/-- Rounds of the walk (paths of at most this many constraints). -/
def linRounds : Nat := 4

/-- The 64-bit facts of `facts` that the walk reads. -/
def linFacts (facts : List PFact) : List PFact :=
  (facts.filter fun f => f.width == .w64).take linMaxFacts

/-- All constraints for a query on `a` and `b`: the facts', and those of every fact side and of
`a` and `b` themselves. -/
def linEdges (facts : List PFact) (a b : SymExpr) : List LinEdge :=
  let fs := linFacts facts
  fs.flatMap linFactEdges ++
    (a :: b :: fs.flatMap fun f => [f.lhs, f.rhs]).flatMap (linNodeEdges facts)

/-- The bound recorded for node `n` (the first entry wins). -/
def linGet (n : SymExpr) : List (SymExpr × Int) → Option Int
  | [] => none
  | (m, d) :: rest => if m == n then some d else linGet n rest

/-- Relax one constraint: `src ≤ u + d` and `u ≤ v + c` give `src ≤ v + (d + c)`. -/
def linRelax (dist : List (SymExpr × Int)) (e : LinEdge) : List (SymExpr × Int) :=
  match linGet e.u dist with
  | none => dist
  | some d =>
      match linGet e.v dist with
      | some d' => if d' ≤ d + e.c then dist else (e.v, d + e.c) :: dist
      | none => (e.v, d + e.c) :: dist

/-- `n` rounds of relaxing every constraint. -/
def linWalk : Nat → List LinEdge → List (SymExpr × Int) → List (SymExpr × Int)
  | 0, _, dist => dist
  | n + 1, es, dist => linWalk n es (es.foldl linRelax dist)

/-- The least `d` the walk finds with `a ≤ b + d`. -/
def linBound (facts : List PFact) (a b : SymExpr) : Option Int :=
  linGet b (linWalk linRounds (linEdges facts a b) [(a, 0)])

/-- Whether the walk shows `x ≤ y + k`. -/
def linLe (facts : List PFact) (x y : SymExpr) (k : Int) : Bool :=
  match linBound facts x y with
  | some d => decide (d ≤ k)
  | none => false

/-- `e` with one trailing `+ k` removed. -/
def linBase : SymExpr → SymExpr
  | .bin .add .w64 x (.imm _) => x
  | e => e

/-- Cheap filter: both sides (or their offset bases) occur in a 64-bit fact, or are constants. -/
def linRelevant (facts : List PFact) (a b : SymExpr) : Bool :=
  let fs := linFacts facts
  let occurs (e : SymExpr) : Bool :=
    match e with
    | .imm _ => true
    | _ =>
        let be := linBase e
        fs.any fun f => linBase f.lhs == be || linBase f.rhs == be
  !fs.isEmpty && occurs a && occurs b

/-- Decide the unsigned 64-bit `c.holds .w64 a b` by the difference-bound walk. -/
def linCond (facts : List PFact) (c : Cond) (a b : SymExpr) : Option Bool :=
  if !(c == .ult || c == .ule || c == .ugt || c == .uge) || !linRelevant facts a b then none
  else match c with
  | .ult =>
      if linLe facts a b (-1) then some true else if linLe facts b a 0 then some false else none
  | .ule =>
      if linLe facts a b 0 then some true else if linLe facts b a (-1) then some false else none
  | .ugt =>
      if linLe facts b a (-1) then some true else if linLe facts a b 0 then some false else none
  | .uge =>
      if linLe facts b a 0 then some true else if linLe facts a b (-1) then some false else none
  | _ => none


end Lin

section Check
open IxCC
open IxCC.Lir.Opt (isPow2 checkMagicSimple checkMagicAddShift checkMagic32 checkMagic32AddShift)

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
  deriving BEq, Inhabited

/-- Verification plan for one reachable block of `F`. -/
structure BlockPlan where
  target : Label
  entryInv : BlockInv
  afterCalls : List BlockInv := []
  deriving BEq, Inhabited

/-- Verification plan for one function `F → G`. `blocks[L]` holds the primary plan for
source block `L`; `extra` holds any additional versioned target blocks for source blocks
duplicated by 2-way preheader / BCE versioning guards. -/
structure FuncPlan where
  blocks : Array (Option BlockPlan)
  extra : List (Label × BlockPlan) := []
  deriving BEq, Inhabited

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
def splitAdd2 (e : SymExpr) : Option (SymExpr × SymExpr × Word) :=
  match e with
  | .bin o w x y =>
      if o == .add && w == .w64 then
        match y with
        | .imm k =>
            match x with
            | .bin o2 w2 a b => if o2 == .add && w2 == .w64 then some (a, b, k) else none
            | _ => none
        | _ => some (x, y, 0)
      else none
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
private def ultOffsetScanFacts (facts : List PFact) (hi off x lim58 : SymExpr)
    (k' : Word) (shr1 : Bool) : List PFact → Bool
  | [] => false
  | f :: rest =>
      let ok := match asUltPair f with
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
      ok || ultOffsetScanFacts facts hi off x lim58 k' shr1 rest

private def ultOffsetTryPair (facts : List PFact) (hi lim58 off x : SymExpr)
    (k' : Word) (shr1 : Bool) : Bool :=
  offsetNoUnderflow facts off x k' &&
  condFromFacts facts .ult .w64 off lim58 == some true &&
  ultOffsetScanFacts facts hi off x lim58 k' shr1 facts

private def ultOffsetTryBoth (facts : List PFact) (hi lim58 off x : SymExpr)
    (k : Word) (shr1 : Bool) : Bool :=
  ultOffsetTryPair facts hi lim58 off x k shr1 ||
  ultOffsetTryPair facts hi lim58 off (mkAdd64 x (.imm 1)) (k - 1) shr1 ||
  ultOffsetTryPair facts hi lim58 off (mkAdd64 x (.imm 2)) (k - 2) shr1

def ultOffsetCore (facts : List PFact) (loRaw a b : SymExpr) (k : Word) (hi : SymExpr)
    (shr1 : Bool) : Bool :=
  if shr1 && parityOf facts loRaw != .odd then false
  else
    let lim58 : SymExpr := .imm (UInt64.ofNat (2 ^ 58))
    ultOffsetTryBoth facts hi lim58 a b k shr1 || ultOffsetTryBoth facts hi lim58 b a k shr1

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
private def dbdUnscaleIdx : SymExpr → SymExpr × Nat
  | .bin .shl .w64 x (.imm s) => (x, (s &&& 63).toNat)
  | e => (e, 0)

private def dbdScanConst (facts : List PFact) (w2 : Width) (d2 : Nat)
    (lim58 diff : SymExpr) : List PFact → Bool
  | [] => false
  | f :: rest =>
      let ok := match asUlePair f with
        | some (endOff, diff') =>
            diff' == diff &&
            let (eb, ed) := splitAddrOff endOff
            ed < 2 ^ 60 &&
            let (lim, sh') := dbdUnscaleIdx eb
            sh' ≤ 3 && w2.bytes ≤ 2 ^ sh' &&
            let k := if d2 ≤ ed then 0 else (d2 - ed + 2 ^ sh' - 1) / 2 ^ sh'
            k < 2 ^ 58 &&
            condFromFactsEx facts .ult .w64 lim lim58 == some true &&
            (condFromFactsEx facts .ult .w64 (.imm (UInt64.ofNat k)) lim == some true ||
             match lim with
             | .bin .shr .w64 m (.imm 1) =>
                 condFromFactsEx facts .ult .w64 (.imm (UInt64.ofNat (2 * k + 1))) m == some true
             | _ => false)
        | none => false
      ok || dbdScanConst facts w2 d2 lim58 diff rest

private def dbdCheckConst (facts : List PFact) (b1 : SymExpr) (w2 : Width) (d2 : Nat)
    (hi24 lim58 base2 : SymExpr) : Bool :=
  let diff := mkBin .sub .w64 b1 base2
  condFromFactsEx facts .ule .w64 diff hi24 == some true &&
  (condFromFactsEx facts .uge .w64 diff (.imm (UInt64.ofNat (d2 + w2.bytes))) == some true ||
   dbdScanConst facts w2 d2 lim58 diff facts)

private def dbdScanScaled (facts : List PFact) (d2 sh : Nat)
    (lim58 diff x : SymExpr) : List PFact → Bool
  | [] => false
  | f :: rest =>
      let ok := match asUlePair f with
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
                let (lim, sh') := dbdUnscaleIdx eb
                sh' == sh &&
                condFromFactsEx facts .ult .w64 lim lim58 == some true &&
                condFromFactsEx facts .ult .w64 x lim == some true &&
                let k := if d2 ≤ ed then 0 else (d2 - ed + 2 ^ sh - 1) / 2 ^ sh
                if k == 0 then true
                else
                  k ≤ 16 &&
                  (condFromFactsEx facts .ult .w64 (mkAdd64 x (.imm (UInt64.ofNat k))) lim == some true ||
                   match x with
                   | .bin ox wx y sx =>
                       if ox == .shr && wx == .w64 && sx == .imm 1 then
                         match lim with
                         | .bin om wm m sm =>
                             om == .shr && wm == .w64 && sm == .imm 1 &&
                             (parityOf facts y == .odd || parityOf facts m == .even) &&
                             condFromFactsEx facts .ult .w64 (mkAdd64 y (.imm (UInt64.ofNat (2 * k)))) m == some true
                         | _ => false
                       else false
                   | _ => false)
        | none => false
      ok || dbdScanScaled facts d2 sh lim58 diff x rest

private def dbdCheckScaled (facts : List PFact) (b1 : SymExpr) (w2 : Width) (d2 : Nat)
    (hi24 lim58 base2 idx : SymExpr) : Bool :=
  let (x, sh) := dbdUnscaleIdx idx
  if !(sh ≤ 3 && w2.bytes ≤ 2 ^ sh) then false
  else
    let diff := mkBin .sub .w64 b1 base2
    condFromFactsEx facts .ule .w64 diff hi24 == some true &&
    dbdScanScaled facts d2 sh lim58 diff x facts

def diffBaseDisjoint (facts : List PFact) (w1 : Width) (b1 : SymExpr) (d1 : Nat)
    (w2 : Width) (b2 : SymExpr) (d2 : Nat) : Bool :=
  if !(d1 + w1.bytes ≤ 24 && 24 ≤ d2 && d2 + w2.bytes < 2 ^ 60) then false
  else
    let hi24 : SymExpr := .imm (UInt64.ofNat (2 ^ 64 - 24))
    let lim58 : SymExpr := .imm (UInt64.ofNat (2 ^ 58))
    dbdCheckConst facts b1 w2 d2 hi24 lim58 b2 ||
    match b2 with
    | .bin .add .w64 x y =>
        dbdCheckScaled facts b1 w2 d2 hi24 lim58 x y ||
        dbdCheckScaled facts b1 w2 d2 hi24 lim58 y x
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
        | some (lhs, g) =>
            match lhs with
            | .bin o w l rhs =>
                o == .shl && w == .w64 && rhs == .imm 3 &&
                exprEquivFacts facts g (.bin .sub .w64 a1 y) &&
                condFromFactsEx facts .ult .w64 x l == some true &&
                condFromFactsEx facts .ult .w64 l (.imm (UInt64.ofNat (2 ^ 58))) == some true
            | _ => false
        | none => false) &&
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
            | .bin o w a b =>
                if w != .w64 then false
                else if o == .shl then
                  match b with
                  | .imm s => (s &&& 63).toNat ≤ 3 && condFromFactsEx facts .ult .w64 a lim58 == some true
                  | _ => false
                else if o == .mul then
                  match b with
                  | .imm s => s.toNat ≤ 8 && condFromFactsEx facts .ult .w64 a lim58 == some true
                  | _ =>
                      match a with
                      | .imm s => s.toNat ≤ 8 && condFromFactsEx facts .ult .w64 b lim58 == some true
                      | _ => false
                else false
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
  deriving BEq, Inhabited

/-- Call summary of a function `f` of the source program: every activation of `f` whose
parameters at the indices `odd` hold odd words either does not return or returns only odd words.
`blocks[L]` is the fact plan of block `L` under which `checkSummary` validates the claim (`none`
for a block the summary's precondition does not reach). -/
structure CallSummary where
  odd : List Nat
  blocks : Array (Option SumBlock)
  deriving BEq, Inhabited

/-- Verification plan for a whole program `p → q` (`none` means the function is identical).
`sums[g]` is a call summary of function `g` of `p`, validated by `checkSummary`. -/
def noCallSums : Array (Option CallSummary) := Array.replicate 0 none
def noSumBlocks : Array (Option SumBlock) := Array.replicate 0 none

structure ProgPlan where
  funcs : Array (Option FuncPlan)
  sums : Array (Option CallSummary) := noCallSums
  deriving BEq, Inhabited

/-! ## Splitting a block body into call-free segments -/

/-- A `.call` statement paired with the non-call segment immediately following it. -/
structure CallSplit where
  rs : List VReg
  fn : FunId
  args : List Arg
  after : List Stmt
  deriving BEq, Inhabited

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
  { srcEnv
    srcDef := Src.NatSet.ofList inv.srcDef
    tgtEnv := Src.NatMap.ofList (inv.tgtOf.map fun (y, e) => (y, (e.substEnv srcEnv).norm))
    facts := inv.facts.map fun f =>
      { f with lhs := f.lhs.substEnv srcEnv, rhs := f.rhs.substEnv srcEnv }
    memEq0 := inv.memEq.map fun mf =>
      { mf with addr := (mf.addr.substEnv srcEnv).norm, val := (mf.val.substEnv srcEnv).norm } }

/-! ## Stepping source statements -/

def stepSrcRhs (st : SegState) : Rhs → SymExpr × SegState
  | .arg a => ((argToSymEnv st.srcEnv a).norm, st)
  | .bin o w a b =>
      let ea := (argToSymEnv st.srcEnv a).norm
      let eb := (argToSymEnv st.srcEnv b).norm
      let e := mkBin o w ea eb
      let safeDivs := if o == .udiv || o == .urem then (w, eb) :: st.safeDivs else st.safeDivs
      (e, { st with safeDivs })
  | .load w ext m =>
      let addr := ((addrToSymEnv st.srcEnv m).norm).normFacts st.facts
      let ca := toConstAddrEnv st.srcEnv m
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
  | .addr m => ((addrToSymEnv st.srcEnv m).norm, st)
  | .select c w a b t f =>
      let e := SymExpr.norm (.select c w
        (argToSymEnv st.srcEnv a) (argToSymEnv st.srcEnv b)
        (argToSymEnv st.srcEnv t) (argToSymEnv st.srcEnv f))
      (e, st)
  | .test c w a b =>
      let e := SymExpr.norm (.test c w
        (argToSymEnv st.srcEnv a) (argToSymEnv st.srcEnv b))
      (e, st)
  | .bsr64 a =>
      let ea := (argToSymEnv st.srcEnv a).norm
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
      let ea := (argToSymEnv st.srcEnv a).norm
      let eb := (argToSymEnv st.srcEnv b).norm
      (mkBin .mul .w64 ea eb, (SymExpr.mulHi ea eb).norm, st)
  | .divWide64 hi lo d =>
      let ehi := (argToSymEnv st.srcEnv hi).norm
      let elo := (argToSymEnv st.srcEnv lo).norm
      let ed := (argToSymEnv st.srcEnv d).norm
      ((SymExpr.divQ ehi elo ed).norm, (SymExpr.divR ehi elo ed).norm,
       { st with safeDivWides := (ehi, ed) :: st.safeDivWides })
  | .addCarry64 a b c =>
      let ea := (argToSymEnv st.srcEnv a).norm
      let eb := (argToSymEnv st.srcEnv b).norm
      let ec := (argToSymEnv st.srcEnv c).norm
      ((SymExpr.addCLo ea eb ec).norm, (SymExpr.addCHi ea eb ec).norm, st)
  | .subBorrow64 a b c =>
      let ea := (argToSymEnv st.srcEnv a).norm
      let eb := (argToSymEnv st.srcEnv b).norm
      let ec := (argToSymEnv st.srcEnv c).norm
      ((SymExpr.subBLo ea eb ec).norm, (SymExpr.subBHi ea eb ec).norm, st)
  | .mulAddCarry64 a b acc carry =>
      let ea := (argToSymEnv st.srcEnv a).norm
      let eb := (argToSymEnv st.srcEnv b).norm
      let eacc := (argToSymEnv st.srcEnv acc).norm
      let ecarry := (argToSymEnv st.srcEnv carry).norm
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
      let addr := (addrToSymEnv st.srcEnv m).norm
      let ca := toConstAddrEnv st.srcEnv m
      let val := ((argToSymEnv st.srcEnv a).norm).normFacts st.facts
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
  | a :: rest =>
      match evalTgtArg tgtEnv a with
      | none => none
      | some e =>
          match evalTgtArgs tgtEnv rest with
          | none => none
          | some es => some (e :: es)

def evalTgtAddr (tgtEnv : Src.NatMap SymExpr) (m : Addr) : Option (SymExpr × Option ConstAddr) :=
  let baseExpr? : Option SymExpr := match m.base with
    | none => some (.imm 0)
    | some .ctx => some .ctx
    | some (.v y) => tgtEnv.get? y
  match baseExpr? with
  | none => none
  | some baseExpr =>
      let idxExpr? : Option SymExpr := match m.index with
        | none => some (.imm 0)
        | some (y, s) =>
            match tgtEnv.get? y with
            | none => none
            | some ey => some (mkBin .mul .w64 ey (.imm s.word))
      match idxExpr? with
      | none => none
      | some idxExpr =>
          let sum1 := mkBin .add .w64 baseExpr idxExpr
          let addr := (mkBin .add .w64 sum1 (.imm (dispWordClean m.disp))).norm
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
      | .arg a =>
          match evalTgtArg st.tgtEnv a with
          | some ea => some (st.bindTgt y ea.norm)
          | none => none
      | .bin o w a b =>
          match evalTgtArg st.tgtEnv a with
          | none => none
          | some ea =>
              match evalTgtArg st.tgtEnv b with
              | none => none
              | some eb =>
                  let ea' := ea.norm; let eb' := eb.norm
                  if (o == .udiv || o == .urem) && !isSafeDiv st w eb' then none
                  else some (st.bindTgt y (mkBin o w ea' eb'))
      | .load w ext m =>
          match evalTgtAddr st.tgtEnv m with
          | none => none
          | some (addr0, ca) =>
              let addr := addr0.normFacts st.facts
              if !isSafeLoad st w addr then none
              else
                let memHit? : Option SymExpr :=
                  if ext == .zero && memFactSurvivesEx st.facts st.smem2 w addr then
                    match st.memEq0.find? fun mf => mf.width == w && exprEquivFacts st.facts mf.addr addr with
                    | some mf => some mf.val.norm
                    | none => none
                  else none
                match memHit? with
                | some vExpr => some (st.bindTgt y vExpr)
                | none =>
                    let (e, snaps') := SymMem.read st.smem2 st.snaps w ext addr ca
                    some ({ st with snaps := snaps' }.bindTgt y e.norm)
      | .addr m =>
          match evalTgtAddr st.tgtEnv m with
          | some (addr, _) => some (st.bindTgt y addr)
          | none => none
      | .select c w a b t f =>
          match evalTgtArg st.tgtEnv a with
          | none => none
          | some ea => match evalTgtArg st.tgtEnv b with
            | none => none
            | some eb => match evalTgtArg st.tgtEnv t with
              | none => none
              | some et => match evalTgtArg st.tgtEnv f with
                | none => none
                | some ef => some (st.bindTgt y (SymExpr.norm (.select c w ea eb et ef)))
      | .test c w a b =>
          match evalTgtArg st.tgtEnv a with
          | none => none
          | some ea => match evalTgtArg st.tgtEnv b with
            | none => none
            | some eb => some (st.bindTgt y (SymExpr.norm (.test c w ea eb)))
      | .bsr64 a =>
          match evalTgtArg st.tgtEnv a with
          | some ea =>
              let ea' := ea.norm
              if !isSafeBsr st ea' then none
              else some (st.bindTgt y (SymExpr.bsr64 ea').norm)
          | none => none
  | .limb r1 r2 op =>
      match op with
      | .mulWide64 a b =>
          match evalTgtArg st.tgtEnv a with
          | none => none
          | some ea => match evalTgtArg st.tgtEnv b with
            | none => none
            | some eb =>
                let ea' := ea.norm; let eb' := eb.norm
                some ((st.bindTgt r1 (mkBin .mul .w64 ea' eb')).bindTgt r2 (SymExpr.mulHi ea' eb').norm)
      | .divWide64 hi lo d =>
          match evalTgtArg st.tgtEnv hi with
          | none => none
          | some ehi => match evalTgtArg st.tgtEnv lo with
            | none => none
            | some elo => match evalTgtArg st.tgtEnv d with
              | none => none
              | some ed =>
                  let ehi' := ehi.norm; let elo' := elo.norm; let ed' := ed.norm
                  if !isSafeDivWide st ehi' ed' then none
                  else some ((st.bindTgt r1 (SymExpr.divQ ehi' elo' ed').norm).bindTgt r2 (SymExpr.divR ehi' elo' ed').norm)
      | .addCarry64 a b c =>
          match evalTgtArg st.tgtEnv a with
          | none => none
          | some ea => match evalTgtArg st.tgtEnv b with
            | none => none
            | some eb => match evalTgtArg st.tgtEnv c with
              | none => none
              | some ec =>
                  let ea' := ea.norm; let eb' := eb.norm; let ec' := ec.norm
                  some ((st.bindTgt r1 (SymExpr.addCLo ea' eb' ec').norm).bindTgt r2 (SymExpr.addCHi ea' eb' ec').norm)
      | .subBorrow64 a b c =>
          match evalTgtArg st.tgtEnv a with
          | none => none
          | some ea => match evalTgtArg st.tgtEnv b with
            | none => none
            | some eb => match evalTgtArg st.tgtEnv c with
              | none => none
              | some ec =>
                  let ea' := ea.norm; let eb' := eb.norm; let ec' := ec.norm
                  some ((st.bindTgt r1 (SymExpr.subBLo ea' eb' ec').norm).bindTgt r2 (SymExpr.subBHi ea' eb' ec').norm)
      | .mulAddCarry64 a b acc carry =>
          match evalTgtArg st.tgtEnv a with
          | none => none
          | some ea => match evalTgtArg st.tgtEnv b with
            | none => none
            | some eb => match evalTgtArg st.tgtEnv acc with
              | none => none
              | some eacc => match evalTgtArg st.tgtEnv carry with
                | none => none
                | some ecarry =>
                    let (lo, hi) := mulAddCarrySym ea.norm eb.norm eacc.norm ecarry.norm
                    some ((st.bindTgt r1 lo).bindTgt r2 hi)
  | .store w m a =>
      match evalTgtAddr st.tgtEnv m with
      | none => none
      | some (addr, ca) => match evalTgtArg st.tgtEnv a with
        | none => none
        | some val =>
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
  | s :: rest =>
      match stepTgtStmt st s with
      | some st' => stepTgtList st' rest
      | none => none

/-- Symbolically step one pure total statement in a target preheader block (no calls,
no stores, no loads, no partial divisions/bsr). -/
def stepTotalTgtStmt (tgtEnv : Src.NatMap SymExpr) : Stmt → Option (Src.NatMap SymExpr)
  | .assign y r =>
      match r with
      | .arg a =>
          match evalTgtArg tgtEnv a with
          | some ea => some (tgtEnv.insert y ea.norm)
          | none => none
      | .bin o w a b =>
          match evalTgtArg tgtEnv a with
          | none => none
          | some ea => match evalTgtArg tgtEnv b with
            | none => none
            | some eb =>
                let ea' := ea.norm; let eb' := eb.norm
                let ok := binOpIsTotal o || match eb' with | .imm k => w.truncate k != 0 | _ => false
                if !ok then none
                else some (tgtEnv.insert y (mkBin o w ea' eb'))
      | .addr m =>
          match evalTgtAddr tgtEnv m with
          | some (addr, _) => some (tgtEnv.insert y addr)
          | none => none
      | .select c w a b t f =>
          match evalTgtArg tgtEnv a with
          | none => none
          | some ea => match evalTgtArg tgtEnv b with
            | none => none
            | some eb => match evalTgtArg tgtEnv t with
              | none => none
              | some et => match evalTgtArg tgtEnv f with
                | none => none
                | some ef => some (tgtEnv.insert y (SymExpr.norm (.select c w ea eb et ef)))
      | .test c w a b =>
          match evalTgtArg tgtEnv a with
          | none => none
          | some ea => match evalTgtArg tgtEnv b with
            | none => none
            | some eb => some (tgtEnv.insert y (SymExpr.norm (.test c w ea eb)))
      | .bsr64 a =>
          match evalTgtArg tgtEnv a with
          | some ea =>
              match ea.norm with
              | .imm k => if k != 0 then some (tgtEnv.insert y (.imm (UInt64.ofNat k.toNat.log2))) else none
              | _ => none
          | none => none
      | .load .. => none
  | .limb r1 r2 op =>
      match op with
      | .mulWide64 a b =>
          match evalTgtArg tgtEnv a with
          | none => none
          | some ea => match evalTgtArg tgtEnv b with
            | none => none
            | some eb =>
                let ea' := ea.norm; let eb' := eb.norm
                some ((tgtEnv.insert r1 (mkBin .mul .w64 ea' eb')).insert r2 (SymExpr.mulHi ea' eb').norm)
      | .addCarry64 a b c =>
          match evalTgtArg tgtEnv a with
          | none => none
          | some ea => match evalTgtArg tgtEnv b with
            | none => none
            | some eb => match evalTgtArg tgtEnv c with
              | none => none
              | some ec =>
                  let ea' := ea.norm; let eb' := eb.norm; let ec' := ec.norm
                  some ((tgtEnv.insert r1 (SymExpr.addCLo ea' eb' ec').norm).insert r2 (SymExpr.addCHi ea' eb' ec').norm)
      | .subBorrow64 a b c =>
          match evalTgtArg tgtEnv a with
          | none => none
          | some ea => match evalTgtArg tgtEnv b with
            | none => none
            | some eb => match evalTgtArg tgtEnv c with
              | none => none
              | some ec =>
                  let ea' := ea.norm; let eb' := eb.norm; let ec' := ec.norm
                  some ((tgtEnv.insert r1 (SymExpr.subBLo ea' eb' ec').norm).insert r2 (SymExpr.subBHi ea' eb' ec').norm)
      | .mulAddCarry64 a b acc carry =>
          match evalTgtArg tgtEnv a with
          | none => none
          | some ea => match evalTgtArg tgtEnv b with
            | none => none
            | some eb => match evalTgtArg tgtEnv acc with
              | none => none
              | some eacc => match evalTgtArg tgtEnv carry with
                | none => none
                | some ecarry =>
                    let (lo, hi) := mulAddCarrySym ea.norm eb.norm eacc.norm ecarry.norm
                    some ((tgtEnv.insert r1 lo).insert r2 hi)
      | .divWide64 .. => none
  | .store .. | .call .. => none

def stepTotalTgtList (tgtEnv : Src.NatMap SymExpr) : List Stmt → Option (Src.NatMap SymExpr)
  | [] => some tgtEnv
  | s :: rest =>
      match stepTotalTgtStmt tgtEnv s with
      | some tgtEnv' => stepTotalTgtList tgtEnv' rest
      | none => none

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
def checkSeg (valOff : VReg) (inv : BlockInv) (seg1 seg2 : List Stmt) : Option SegState :=
  let st0 := { SegState.ofInv inv with valOff }
  let st1 := stepSrcList st0 seg1
  match stepTgtList st1 seg2 with
  | none => none
  | some st2 =>
      let st3 := st2.withValFacts
      if symMemEquiv st3.smem1 st3.smem2 || writesEquivFacts st3.facts st3.smem1 st3.smem2 then some st3
      else none

/-! ## Checking arguments, calls, entailment, edges, and terminators -/

/-- Check that source argument `a1` and target argument `a2` evaluate to the same word. -/
def checkArgEquiv (st : SegState) (a1 a2 : Arg) : Bool :=
  match evalTgtArg st.tgtEnv a2 with
  | none => false
  | some e2 => exprEquivFactsEx st.facts (argToSymEnv st.srcEnv a1) e2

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
    allInSet srcDef1 expr.vars &&
    match tgtEnv1.get? y with
    | none => false
    | some ty => exprEquivFactsEx allFacts (expr.substEnv srcEnv1) ty) &&
  tgtInv.srcEq.all (fun (x, expr) =>
    expr.isTotal &&
    srcDef1.contains x &&
    allInSet srcDef1 expr.vars &&
    exprEquivFactsEx allFacts (srcLookup srcEnv1 x) (expr.substEnv srcEnv1)) &&
  tgtInv.facts.all (fun f =>
    f.lhs.isTotal && f.rhs.isTotal &&
    allInSet srcDef1 f.lhs.vars && allInSet srcDef1 f.rhs.vars &&
    let lhs' := f.lhs.substEnv srcEnv1
    let rhs' := f.rhs.substEnv srcEnv1
    (condFromFactsEx allFacts f.cond f.width lhs' rhs' == some f.result ||
      (f.cond == .eq && f.width == .w64 && f.result && exprEquivFactsEx allFacts lhs' rhs'))) &&
  tgtInv.memEq.all (fun mf =>
    mf.addr.isTotal && mf.val.isTotal &&
    allInSet srcDef1 mf.addr.vars && allInSet srcDef1 mf.val.vars &&
    let a1 := (mf.addr.substEnv srcEnv1).norm
    let v1 := (mf.val.substEnv srcEnv1).norm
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
  condFromFactsEx st.facts .tnz .w64 (argToSymEnv st.srcEnv a).norm (.imm 1) == some true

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
      | some ty => exprEquivFactsEx st.facts (expr.substEnv st.srcEnv) ty) &&
  postInv.srcEq.all (fun (x, expr) =>
    !rs1.contains x &&
    expr.isTotal &&
    st.srcDef.contains x &&
    expr.vars.all (fun v => !rs1.contains v && st.srcDef.contains v) &&
    exprEquivFactsEx st.facts (srcLookup st.srcEnv x) (expr.substEnv st.srcEnv)) &&
  postInv.facts.all (fun f =>
    (f.lhs.isTotal && f.rhs.isTotal &&
      f.vars.all (fun v => !rs1.contains v && st.srcDef.contains v) &&
      let lhs' := f.lhs.substEnv st.srcEnv
      let rhs' := f.rhs.substEnv st.srcEnv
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
                let sArgs := e.args.map (fun a => (argToSymEnv srcEnv a).norm)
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
          let sArgs := as1.map (fun a => (argToSymEnv st.srcEnv a).norm)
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
          let ea1 := (argToSymEnv st.srcEnv a1).norm
          let eb1 := (argToSymEnv st.srcEnv b1).norm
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
      let ea1 := (argToSymEnv st.srcEnv a1).norm
      let eb1 := (argToSymEnv st.srcEnv b1).norm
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
          let ea1 := (argToSymEnv st.srcEnv a1).norm
          let eb1 := (argToSymEnv st.srcEnv b1).norm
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
      let ea1 := (argToSymEnv st.srcEnv a1).norm
      let eb1 := (argToSymEnv st.srcEnv b1).norm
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


/-- Verify one planned block `L` of `F` against `bp.target` of `G`, using a precomputed
`valOff = funcRegBound F`. -/
def checkBlockAt (valOff : VReg) (F G : Func) (plan : FuncPlan) (L : Label) (bp : BlockPlan)
    (sums : Array (Option CallSummary) := noCallSums) (self : Option FunId := none) : Bool :=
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
    (sums : Array (Option CallSummary) := noCallSums) (self : Option FunId := none) : Bool :=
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
def checkFuncWithPlan (F G : Func) (plan : FuncPlan) (sums : Array (Option CallSummary) := noCallSums)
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
        (bindNatMap srcEnv fTgt.params (e.args.map fun a => (argToSymEnv srcEnv a).norm))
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
      let ea := (argToSymEnv st.srcEnv a).norm
      let eb := (argToSymEnv st.srcEnv b).norm
      match condFromFactsEx st.facts c w ea eb with
      | some true => checkSumEdge F blocks st.srcEnv st.srcDef st.facts st.smem1 st.memEq0 tE
      | some false => checkSumEdge F blocks st.srcEnv st.srcDef st.facts st.smem1 st.memEq0 fE
      | none =>
          checkSumEdge F blocks st.srcEnv st.srcDef (addFact st.facts c w ea eb true) st.smem1
            st.memEq0 tE &&
          checkSumEdge F blocks st.srcEnv st.srcDef (addFact st.facts c w ea eb false) st.smem1
            st.memEq0 fE
  | .brOvf o x a b ok ovf =>
      let ea := (argToSymEnv st.srcEnv a).norm
      let eb := (argToSymEnv st.srcEnv b).norm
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
    | some F, some G, some none => eqFuncN (F, G) == 1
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

/-- Intersect two `BlockInv`s conservatively at a control-flow merge point, retaining target
bindings and facts over the common `srcDef` that hold in both incoming invariants modulo their
respective `srcEq` equalities. -/
private def meetRegSubPairs : List (VReg × SymExpr) → List (VReg × SymExpr)
  | [] => []
  | (x, e) :: rest =>
      match e.norm with
      | .reg z => (x, .reg z) :: meetRegSubPairs rest
      | _ => meetRegSubPairs rest

private def meetValSubPairs : List (VReg × SymExpr) → List (VReg × SymExpr)
  | [] => []
  | (x, e) :: rest =>
      match e.norm with
      | .reg z => (x, .reg z) :: meetValSubPairs rest
      | .imm k => (x, .imm k) :: meetValSubPairs rest
      | _ => meetValSubPairs rest

private def meetNormFact (sub : Src.NatMap SymExpr) (f : PFact) : PFact :=
  { f with lhs := (f.lhs.substEnv sub).norm, rhs := (f.rhs.substEnv sub).norm }

private def meetNormFacts (sub : Src.NatMap SymExpr) : List PFact → List PFact
  | [] => []
  | f :: rest => meetNormFact sub f :: meetNormFacts sub rest

private def meetValOf (eqs : List (VReg × SymExpr)) (sub : Src.NatMap SymExpr) (v : VReg) : SymExpr :=
  match assocFindNat v eqs with
  | some (_, e) => (e.substEnv sub).norm
  | none => (srcLookup sub v).norm

private def meetFactImpliedBy (otherFacts : List PFact) (vsub : Src.NatMap SymExpr) (f : PFact) : Bool :=
  match f.cond with
  | .ule =>
      if f.width == .w64 && f.result then
        match f.lhs with
        | .reg x =>
            match f.rhs with
            | .imm hi =>
                let rx := rangeOf otherFacts (srcLookup vsub x)
                rx.lo ≤ rx.hi && rx.hi ≤ hi.toNat
            | _ => false
        | _ => false
      else false
  | _ => false

private def meetValidFact (defSet : Src.NatSet) (f : PFact) : Bool :=
  f.lhs.isTotal && f.rhs.isTotal && f.lhs.isMemFree && f.rhs.isMemFree &&
  allInSet defSet f.lhs.vars && allInSet defSet f.rhs.vars

private def meetFindMinRep (x : VReg) (ax bx : SymExpr) (cur : Option VReg) :
    List (VReg × SymExpr × SymExpr) → Option VReg
  | [] => cur
  | (z, az, bz) :: rest =>
      let cur' :=
        if z < x && az == ax && bz == bx then
          match cur with
          | none => some z
          | some c => some (min c z)
        else cur
      meetFindMinRep x ax bx cur' rest

private def meetBuildAliases (allVals : List (VReg × SymExpr × SymExpr)) :
    List (VReg × SymExpr × SymExpr) → List (VReg × SymExpr)
  | [] => []
  | (x, ax, bx) :: rest =>
      if ax == .reg x && bx == .reg x then meetBuildAliases allVals rest
      else match meetFindMinRep x ax bx none allVals with
      | some z => (x, SymExpr.reg z) :: meetBuildAliases allVals rest
      | none => meetBuildAliases allVals rest

private def meetInv (a b : BlockInv) : BlockInv :=
  let bDef := Src.NatSet.ofList b.srcDef
  let srcDef := filterInSet bDef a.srcDef
  let defSet := Src.NatSet.ofList srcDef
  let subA := Src.NatMap.ofList (meetRegSubPairs a.srcEq)
  let subB := Src.NatMap.ofList (meetRegSubPairs b.srcEq)
  let factsA := meetNormFacts subA a.facts
  let factsB := meetNormFacts subB b.facts
  let srcEqFromA := a.srcEq.filter fun (x, e) =>
    b.srcEq.contains (x, e) ||
    (defSet.contains x && e.isTotal && e.isMemFree && !listContainsNat x e.vars && allInSet defSet e.vars &&
      ((srcLookup subB x).norm == (e.substEnv subB).norm ||
       match assocFindNat x b.srcEq with
       | some (_, eb) => (e.substEnv subB).norm == (eb.substEnv subB).norm
       | none => false))
  let srcEqFromB := b.srcEq.filter fun (x, eb) =>
    !(assocHasNat x srcEqFromA) &&
    defSet.contains x && eb.isTotal && eb.isMemFree && !listContainsNat x eb.vars && allInSet defSet eb.vars &&
    ((srcLookup subA x).norm == (eb.substEnv subA).norm ||
     match assocFindNat x a.srcEq with
     | some (_, ea) => (eb.substEnv subA).norm == (ea.substEnv subA).norm
     | none => false)
  let srcEqRaw := srcEqFromA ++ srcEqFromB
  let srcEq1 := srcEqRaw.filter fun (x, e) =>
    match e with
    | .reg z => !(z < x && srcEqRaw.contains (z, .reg x))
    | _ => true
  let srcEq :=
    if srcEq1.length ≤ 1 then srcEq1
    else
      let m := Src.NatMap.ofList (srcEq1.map fun (x, e) => (x, e.norm))
      srcEq1.map fun (x, e) =>
        let e' := (e.substEnv m).norm
        if e'.fitsSize 16 && e'.isTotal && e'.isMemFree && !listContainsNat x e'.vars && allInSet defSet e'.vars then (x, e') else (x, e)
  let bare := srcDef.filter fun v => !(assocHasNat v srcEq)
  let vals := bare.map fun v => (v, meetValOf a.srcEq subA v, meetValOf b.srcEq subB v)
  let aliases := meetBuildAliases vals vals
  let srcEq :=
    if aliases.isEmpty then srcEq
    else
      let aliased := listMapFst aliases
      srcEq ++ aliases.filter fun (_, e) => match e with
        | .reg z => !listContainsNat z aliased
        | _ => true
  let tgtFromA := a.tgtOf.filter fun (y, e) =>
    b.tgtOf.contains (y, e) ||
    (e.isTotal && e.isMemFree && allInSet defSet e.vars &&
      match assocFindNat y b.tgtOf with
      | some (_, eb) => (e.substEnv subB).norm == (eb.substEnv subB).norm
      | none => false)
  let tgtFromB := b.tgtOf.filter fun (y, eb) =>
    !(assocHasNat y tgtFromA) &&
    eb.isTotal && eb.isMemFree && allInSet defSet eb.vars &&
    match assocFindNat y a.tgtOf with
    | some (_, ea) => (eb.substEnv subA).norm == (ea.substEnv subA).norm
    | none => false
  let tgtOf := tgtFromA ++ tgtFromB
  let vsubA := Src.NatMap.ofList (meetValSubPairs a.srcEq)
  let vsubB := Src.NatMap.ofList (meetValSubPairs b.srcEq)
  let factsFromA := a.facts.filter fun f =>
    b.facts.contains f ||
    (meetValidFact defSet f && (factsB.contains (meetNormFact subB f) || meetFactImpliedBy b.facts vsubB f))
  let factsFromB := b.facts.filter fun f =>
    !factsFromA.contains f && meetValidFact defSet f &&
    (factsA.contains (meetNormFact subA f) || meetFactImpliedBy a.facts vsubA f)
  let facts := (factsFromA ++ factsFromB).take 64
  let memEq := a.memEq.filter (fun m => b.memEq.contains m)
  { srcDef, tgtOf, srcEq, facts, memEq }

/-- Extract all registers defined in `F` strictly before or at each block (used as a
fast filter when building `BlockInv`s). -/
private def listContainsPFact (x : PFact) : List PFact → Bool
  | [] => false
  | y :: ys => y == x || listContainsPFact x ys

private def dedupPFacts : List PFact → List PFact
  | [] => []
  | x :: xs => if listContainsPFact x xs then dedupPFacts xs else x :: dedupPFacts xs

private def listContainsMemFact (x : MemFact) : List MemFact → Bool
  | [] => false
  | y :: ys => y == x || listContainsMemFact x ys

private def dedupMemFacts : List MemFact → List MemFact
  | [] => []
  | x :: xs => if listContainsMemFact x xs then dedupMemFacts xs else x :: dedupMemFacts xs

private def entryDomDefsWalk (idom : Array Nat) (blockDefs : Array (List VReg)) (n : Nat) :
    Nat → Nat → Src.NatSet → Src.NatSet
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
      if cur == 0 || cur ≥ n then acc
      else
        let p := fdGetNatAt idom cur n
        if p ≥ n || p == cur then acc
        else
          let acc' := (blockDefs[p]?.getD []).foldl (fun s x => Src.NatSet.insert s x) acc
          entryDomDefsWalk idom blockDefs n fuel p acc'

/-- Compute the set of source registers guaranteed defined on entry to each loop-header block `L`
(i.e. `F.params`, `F.blocks[L].params`, and all registers defined in strict dominators of `L`).
Returns `none` for non-loop-header blocks so dead-arm pruning (where a folded branch makes a
sibling arm dominate a merge block) preserves registers defined along all reachable incoming edges
(which `joinInv` intersects at multi-predecessor merges). -/
private def entryDomDefs (F : Func) : Array (Option Src.NatSet) :=
  let n := F.blocks.size
  let doms := FastDom.ofFunc F
  let preds := F.preds
  let blockDefs : Array (List VReg) := F.blocks.map fun blk =>
    let stmtDefs := blk.body.toList.flatMap (·.defs)
    let termDefs := match blk.term with | .brOvf _ x .. => [x] | _ => []
    blk.params ++ stmtDefs ++ termDefs
  (List.range n).toArray.map fun L =>
    let isLoopHdr := (preds[L]?.getD []).any fun pr => doms.dominates L pr
    if !isLoopHdr then none
    else
      let init := Src.NatSet.ofList (F.params ++ (F.blocks[L]?.map (·.params)).getD [])
      some (entryDomDefsWalk doms.idom blockDefs n n L init)

/-- Backward liveness dataflow on `F`: returns `liveIn[b]` (registers live on entry to `b`,
excluding `b.params` which are defined at entry). 100% untrusted, total, structural fuel. -/
def computeLiveIn (F : Func) : Array Src.NatSet :=
  let n := F.blocks.size
  if n == 0 then #[]
  else
    let revOrder := F.rpo.toList.reverse
    let blkGenKill : Array (List VReg × Src.NatSet) := (List.range n).toArray.map fun b =>
      match F.blocks[b]? with
      | none => ([], .leaf)
      | some blk =>
          let defs : Src.NatSet := blk.params.foldl (fun s x => Src.NatSet.insert s x)
            (blk.body.foldl (fun s st => st.defs.foldl (fun s' x => Src.NatSet.insert s' x) s)
              (blk.term.defs.foldl (fun s x => Src.NatSet.insert s x) .leaf))
          let s0 : Src.NatSet := (blk.term.uses ++ blk.term.edgeUses).foldl (fun s x => Src.NatSet.insert s x) .leaf
          let s1 : Src.NatSet := blk.term.defs.foldl (fun s x => Src.NatMap.erase s x) s0
          let s2 : Src.NatSet := blk.body.foldr (init := s1) fun st acc =>
            let acc1 := st.defs.foldl (fun s x => Src.NatMap.erase s x) acc
            natSetInsertList acc1 st.uses
          let s3 : Src.NatSet := blk.params.foldl (fun s x => Src.NatMap.erase s x) s2
          ((listMapFst s3.toList), defs)
    let pass (liveIn : Array Src.NatSet) : Array Src.NatSet × Bool :=
      revOrder.foldl (init := (liveIn, false)) fun (cur, ch) b =>
        match F.blocks[b]? with
        | none => (cur, ch)
        | some blk =>
            let (genList, defs) := blkGenKill[b]!
            let old := cur[b]!
            let (next, added) := blk.term.edges.foldl (init := (old, false)) fun (acc, c) e =>
              match cur[e.target]? with
              | none => (acc, c)
              | some succLive =>
                  succLive.toList.foldl (init := (acc, c)) fun (a, c') (x, _) =>
                    if !defs.contains x && !a.contains x then (a.insert x, true) else (a, c')
            let (next2, added2) := genList.foldl (init := (next, added)) fun (a, c') x =>
              if !a.contains x then (a.insert x, true) else (a, c')
            if added2 then (cur.set! b next2, true) else (cur, ch)
    let rec fix : Nat → Array Src.NatSet → Array Src.NatSet
      | 0, cur => cur
      | fuel + 1, cur =>
          let (cur', ch) := pass cur
          if !ch then cur' else fix fuel cur'
    fix (n + 2) (Array.replicate n .leaf)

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
private def isSelfEdge (srcDef1 : Src.NatSet) (srcEnv1 : Src.NatMap SymExpr) (z : VReg) : Bool :=
  srcDef1.contains z && (srcLookup srcEnv1 z).norm == .reg z

private def findSrcRegEdge (srcDef1 : Src.NatSet) (srcEnv1 : Src.NatMap SymExpr)
    (exprToSrc : List (SymExpr × VReg)) (e : SymExpr) : Option VReg :=
  match e with
  | .reg z => if isSelfEdge srcDef1 srcEnv1 z then some z else findSymVReg exprToSrc e
  | _ => findSymVReg exprToSrc e

private def isFixedEdge (srcDef1 : Src.NatSet) (srcEnv1 : Src.NatMap SymExpr)
    (exprToSrc : List (SymExpr × VReg)) (x : VReg) : Bool :=
  srcDef1.contains x && (srcLookup srcEnv1 x) == .reg x &&
  findSrcRegEdge srcDef1 srcEnv1 exprToSrc (.reg x) == some x

private def allFixedEdge (srcDef1 : Src.NatSet) (srcEnv1 : Src.NatMap SymExpr)
    (exprToSrc : List (SymExpr × VReg)) : List VReg → Bool
  | [] => true
  | x :: xs => isFixedEdge srcDef1 srcEnv1 exprToSrc x && allFixedEdge srcDef1 srcEnv1 exprToSrc xs

private def rewriteExprEdge (srcDef1 : Src.NatSet) (srcEnv1 : Src.NatMap SymExpr)
    (exprToSrc : List (SymExpr × VReg)) : Nat → SymExpr → Option SymExpr
  | 0, _ => none
  | fuel + 1, e =>
      match e with
      | .imm w => some (.imm w)
      | .ctx => some .ctx
      | _ =>
        if e.isMemFree && allFixedEdge srcDef1 srcEnv1 exprToSrc e.vars then some e
        else match findSrcRegEdge srcDef1 srcEnv1 exprToSrc e with
        | some x => some (.reg x)
        | none =>
            match e with
            | .bin o w a b =>
                if binOpIsTotal o || (match b with | .imm k => w.truncate k != 0 | _ => false) then
                  match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel a with
                  | none => none
                  | some a' => match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel b with
                    | none => none
                    | some b' => some (mkBin o w a' b')
                else none
            | .select c w a b t f =>
                match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel a with
                | none => none
                | some a' => match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel b with
                  | none => none
                  | some b' => match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel t with
                    | none => none
                    | some t' => match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel f with
                      | none => none
                      | some f' => some (SymExpr.norm (.select c w a' b' t' f'))
            | .test c w a b =>
                match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel a with
                | none => none
                | some a' => match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel b with
                  | none => none
                  | some b' => some (SymExpr.norm (.test c w a' b'))
            | .mulHi a b =>
                match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel a with
                | none => none
                | some a' => match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel b with
                  | none => none
                  | some b' => some (SymExpr.norm (.mulHi a' b'))
            | .addCLo a b c =>
                match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel a with
                | none => none
                | some a' => match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel b with
                  | none => none
                  | some b' => match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel c with
                    | none => none
                    | some c' => some (SymExpr.norm (.addCLo a' b' c'))
            | .addCHi a b c =>
                match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel a with
                | none => none
                | some a' => match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel b with
                  | none => none
                  | some b' => match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel c with
                    | none => none
                    | some c' => some (SymExpr.norm (.addCHi a' b' c'))
            | .subBLo a b c =>
                match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel a with
                | none => none
                | some a' => match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel b with
                  | none => none
                  | some b' => match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel c with
                    | none => none
                    | some c' => some (SymExpr.norm (.subBLo a' b' c'))
            | .subBHi a b c =>
                match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel a with
                | none => none
                | some a' => match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel b with
                  | none => none
                  | some b' => match rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel c with
                    | none => none
                    | some c' => some (SymExpr.norm (.subBHi a' b' c'))
            | _ => none

private def buildEdgeFactsMem (backPredsF : Src.NatSet) (L : Label)
    (fParams defList : List VReg) (fParamSet srcDef1 : Src.NatSet)
    (srcEnv1 : Src.NatMap SymExpr) (exprToSrc : List (SymExpr × VReg))
    (facts : List PFact) (smem : SymMem) (memEq0 : List MemFact)
    (keptDefFacts : List PFact) :
    List PFact × List MemFact :=
  let findSrcReg := findSrcRegEdge srcDef1 srcEnv1 exprToSrc
  let rewriteExpr := rewriteExprEdge srcDef1 srcEnv1 exprToSrc
  -- Build `facts`: rewrite each fact into post-edge registers and keep only total facts
  -- entailed by `condFromFacts facts`, plus inductive LSB parity facts for `defList`.
  let isTrivialFact (f : PFact) : Bool :=
    condFromFacts [] f.cond f.width f.lhs f.rhs == some f.result
  let carriedFacts := facts.filterMap fun f =>
    match rewriteExpr 8 f.lhs, rewriteExpr 8 f.rhs with
    | some l', some r' =>
        let ln := l'.norm; let rn := r'.norm
        let cand : PFact := { f with lhs := ln, rhs := rn }
        if !isTrivialFact cand &&
           ln.isMemFree && rn.isMemFree && ln.isTotal && rn.isTotal &&
           allInSet srcDef1 ln.vars && allInSet srcDef1 rn.vars &&
           condFromFactsEx facts f.cond f.width (ln.substEnv srcEnv1) (rn.substEnv srcEnv1) == some f.result then
          some cand
        else none
    | _, _ => none
  let parityFacts := defList.filterMap fun x =>
    let sx := (srcLookup srcEnv1 x).norm
    let cand? : Option PFact := match parityOf facts sx with
      | .odd => some { cond := .tnz, width := .w64, lhs := .reg x, rhs := .imm 1, result := true }
      | .even => some { cond := .tz, width := .w64, lhs := .reg x, rhs := .imm 1, result := true }
      | .unknown => none
    match cand? with
    | some f => if condFromFacts facts f.cond f.width sx (.imm 1) == some true then some f else none
    | none => none
  -- Past the carried-fact budget only the width bound of a narrow value (a zero-extended narrow
  -- load or a narrow operation) is still stated: a later block's checker needs it to see
  -- `x & w.mask` as `x`, and nothing downstream can re-derive it once `x` is an opaque register.
  let narrowOnly := carriedFacts.length ≥ 48
  let isNarrowVal (sx : SymExpr) : Bool :=
    match sx with
    | .load _ w .zero _ => w != .w64
    | .bin _ bw _ _ => bw != .w64
    | _ => false
  let hasBackL := backPredsF.contains L
  let rangeFacts :=
      (defList.flatMap fun x =>
        let sx := (srcLookup srcEnv1 x).norm
        match sx with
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
                dedupNatFirst ([min r.lo 3, min r.lo 2, min r.lo 1].filter (· > 0))
              else if r.lo > 0 then [r.lo]
              else []
            let loF := loCands.filterMap fun loNat =>
              let loW := UInt64.ofNat loNat
              if condFromFactsExCore facts .uge .w64 sx (.imm loW) == some true then
                some { cond := .uge, width := .w64, lhs := .reg x, rhs := .imm loW, result := true }
              else none
            hiF ++ loF).take 48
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
                  match f.rhs with
                  | .imm k => if f.lhs == sumE && k.toNat < 2 ^ 63 then some k else none
                  | _ =>
                      match f.lhs with
                      | .imm k => if f.rhs == sumE && k.toNat < 2 ^ 63 then some k else none
                      | _ => none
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
    (dedupPFacts (carriedFacts.take 4 ++ parityFacts ++ sumFacts ++ keptDefFacts ++ carriedFacts.drop 4 ++
      rangeFacts)).take 64
  let newMemEq : List MemFact :=
    let carriedMem := memEq0.filterMap fun m0 =>
      match rewriteExpr 4 m0.addr, rewriteExpr 4 m0.val with
      | some a', some v' =>
          let an := a'.norm; let vn := v'.norm
          if an.isMemFree && vn.isMemFree && an.isTotal && vn.isTotal &&
             allInSet srcDef1 an.vars && allInSet srcDef1 vn.vars then
            let a1 := (an.substEnv srcEnv1).norm
            let v1 := (vn.substEnv srcEnv1).norm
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
              if an.isMemFree && an.isTotal && allInSet srcDef1 an.vars &&
                 (an.substEnv srcEnv1).norm == aExpr.norm &&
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
          let vRewrite := match findSrcReg vCand.norm with | some r => some (SymExpr.reg r) | none => rewriteExpr 4 vCand
          match rewriteExpr 4 wr.addr, vRewrite with
          | some a', some v' =>
              let an := a'.norm; let vn := v'.norm
              if an.isMemFree && vn.isMemFree && an.isTotal && vn.isTotal &&
                 allInSet srcDef1 an.vars && allInSet srcDef1 vn.vars then
                let a1 := (an.substEnv srcEnv1).norm
                let v1 := (vn.substEnv srcEnv1).norm
                if memFactFromWrites facts wr.width a1 v1 smem then
                  some { width := wr.width, addr := an, val := vn }
                else none
              else none
          | _, _ => none
    (dedupMemFacts (storedMem ++ carriedMem ++ loadedMem)).take 32
  (newFacts, newMemEq)

private def buildEdgeInv (F : Func) (backPredsF : Src.NatSet) (domDefs : Array (Option Src.NatSet)) (hoistedTgt : Src.NatSet) (L : Label)
    (liveInFAt : Src.NatSet) (liveInGAt : Src.NatSet)
    (srcEnv : Src.NatMap SymExpr) (srcDef : Src.NatSet)
    (tgtEnv : Src.NatMap SymExpr) (facts : List PFact)
    (smem : SymMem) (memEq0 : List MemFact)
    (eArgsF : List Arg) (eArgsG : List Arg) (gParams : List VReg) : BlockInv :=
  let fParams := (F.blocks[L]?.map (·.params)).getD []
  let sArgs := eArgsF.map (fun a => (argToSymEnv srcEnv a).norm)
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
  let extraVars := (listMapFst srcDefRaw.toList).foldl (init := fmVars2) fun s x =>
    let sx := srcLookup srcEnv1 x
    let s1 := match sx with
      | .load 0 w .zero aExpr =>
          if memFactSurvivesEx facts smem w aExpr.norm then
            addVarsBounded 6 (Src.NatSet.insert s x) aExpr
          else s
      | _ => s
    if !storeValNorms.isEmpty && storeValNorms.contains sx then Src.NatSet.insert s1 x else s1
  let keepSrc (x : VReg) : Bool := liveF.contains x || liveG.contains x || extraVars.contains x
  let keepNonDom : Src.NatSet :=
    let s0 := memEq0.foldl (init := fmVars2) fun s mf =>
      addVarsBounded 4 (addVarsBounded 4 s mf.addr) mf.val
    (listMapFst srcDefRaw.toList).foldl (init := s0) fun s x =>
      match srcLookup srcEnv1 x with
      | .load 0 w .zero aExpr =>
          if memFactSurvivesEx facts smem w aExpr.norm then Src.NatSet.insert s x else s
      | _ => s
  let domDef? := domDefs[L]?.join
  let defListRaw : List VReg :=
    match domDef? with
    | some domDef => (listMapFst srcDefRaw.toList).filter fun x => (domDef.contains x && keepSrc x) || keepNonDom.contains x
    | none => (listMapFst srcDefRaw.toList).filter keepSrc
  let fParamSet := Src.NatSet.ofList fParams
  -- Order dominating non-params first, then dominating params, then non-dominating kept regs
  -- so `findSrcReg` always picks a canonical dominating register before any peeled-iter load!
  let isDom (x : VReg) : Bool := match domDef? with | some d => d.contains x | none => true
  let nonParams := sortNat (defListRaw.filter fun x => isDom x && !fParamSet.contains x)
  let onlyParams := sortNat (defListRaw.filter fun x => isDom x && fParamSet.contains x)
  let extraNonDom := sortNat (defListRaw.filter fun x => !isDom x)
  let defList : List VReg := nonParams ++ onlyParams ++ extraNonDom
  let srcDef1 := Src.NatSet.ofList defList
  -- Map normalized symbolic expression (including loaded values!) back to a canonical source register `x ∈ srcDef1`
  let exprToSrc : List (SymExpr × VReg) :=
    defList.map fun x => ((srcLookup srcEnv1 x).norm, x)
  -- A target register renamed by a loop clone may hold a source register's value only up to
  -- `normFacts` (a mask the facts make redundant on one side); match it through the fact-normal form.
  let needNf := tgtEnv1.toList.any fun (y, _) => liveG.contains y && !srcDef1.contains y
  let exprToSrcNf : List (SymExpr × VReg) :=
    if needNf then defList.map fun x => (((srcLookup srcEnv1 x).norm).normFacts facts, x) else []
  let nfSrcReg (ty : SymExpr) : Option VReg :=
    if exprToSrcNf.isEmpty then none
    else
      let tn := ty.norm.normFacts facts
      (exprToSrcNf.find? fun (se, _) => se == tn).map (·.2)
  -- A register that still holds its own entry value (`srcEnv1[z] = .reg z`) is the canonical name
  -- of `.reg z`: prefer it to any alias `x` with `srcEnv1[x] = .reg z` (an invariant loop-header
  -- parameter, say). Otherwise the name chosen inside a loop body (the alias, by ascending order)
  -- differs from the one chosen on the preheader edge (`z`), the loop-header meet drops both the
  -- alias equality and every target binding expressed through `z` (a hoisted `z - 1`, say), and
  -- the plan for the loop body cannot express the target's hoisted values.
  let isSelf (z : VReg) : Bool := isSelfEdge srcDef1 srcEnv1 z
  let findSrcReg (e : SymExpr) : Option VReg := findSrcRegEdge srcDef1 srcEnv1 exprToSrc e
  let isFixed (x : VReg) : Bool := isFixedEdge srcDef1 srcEnv1 exprToSrc x
  let rewriteExpr (fuel : Nat) (e : SymExpr) : Option SymExpr := rewriteExprEdge srcDef1 srcEnv1 exprToSrc fuel e
  -- Build `tgtOf`: for every target register `(y, ty)` in `tgtEnv1`:
  -- 1. prefer `(y, .reg y)` if `y ∈ srcDef1` and `srcEnv1[y] == ty` (even for loaded/partial values!),
  -- 2. if `y ∉ srcDef1` and `ty == srcEnv1[x] + 1` for a non-fixed even `x ∈ defList`
  --    (from even-operand `brOvf .addC` tag cancellation), map `(y, x + 1)`,
  -- 3. else if `ty` is total, memory-free, and refers only to fixed dominating registers, keep `ty`,
  -- 4. else rewrite `ty` into post-edge source registers (mapping loaded subexpressions via `exprToSrc`!).
  -- Pair target block params with matching source block params (handles cloned/versioned loops
  -- whose params were freshly renamed and initialized to constants on the preheader edge).
  let paramPairs : List (VReg × VReg) :=
    if gParams.length == fParams.length then gParams.zip fParams else []
  let tgtOf := tgtEnv1.toList.filterMap fun (y, ty) =>
    if !liveG.contains y then none
    else
      let hoisted? : Option (VReg × SymExpr) :=
        if hoistedTgt.contains y && ty.isTotal && ty.isMemFree then
          if ty.vars.all isFixed then some (y, ty)
          else match rewriteExpr 6 ty with
            | some e => if e.isTotal && e.isMemFree && allInSet srcDef1 e.vars then some (y, e) else none
            | none => none
        else none
      if let some p := hoisted? then some p
      else if srcDef1.contains y && exprEquivFactsEx facts (srcLookup srcEnv1 y) ty then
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
        if srcDef1.contains y then none
        else defList.find? fun x =>
          !isFixed x &&
          parityOf facts (srcLookup srcEnv1 x) == .even &&
          exprEquivFacts facts (mkAdd64 (srcLookup srcEnv1 x) (.imm 1)) ty
      match tagCancel? with
      | some x => some (y, mkAdd64 (.reg x) (.imm 1))
      | none =>
          let matchedReg? : Option VReg :=
            if (domDefs[L]?.join).isNone then findSrcReg ty.norm else none
          match match matchedReg? with | some x => some x | none => if srcDef1.contains y then none else nfSrcReg ty with
          | some x => some (y, SymExpr.reg x)
          | none =>
              if ty.isTotal && ty.isMemFree && ty.vars.all isFixed then
                some (y, ty)
              else
                match rewriteExpr 6 ty with
                | some e => if e.isTotal && e.isMemFree && allInSet srcDef1 e.vars then some (y, e) else none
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
  let orderedDefs :=
    let rec part4 : List VReg → List VReg × List VReg × List VReg × List VReg
      | [] => ([], [], [], [])
      | v :: vs =>
          let (b0, b1, b2, b3) := part4 vs
          if (tgtEnv1.get? v).isSome then
            if fParamSet.contains v then (b0, v :: b1, b2, b3) else (v :: b0, b1, b2, b3)
          else
            if fParamSet.contains v then (b0, b1, b2, v :: b3) else (b0, b1, v :: b2, b3)
    let (b0, b1, b2, b3) := part4 defList
    sortNat b0 ++ sortNat b1 ++ sortNat b2 ++ sortNat b3
  let findRep (e : SymExpr) (x : VReg) : Option VReg :=
    -- a self-holding register is its own representative, and the representative of its aliases
    if isSelf x && e == .reg x then none
    else match e with
      | .reg z => if z != x && isSelf z then some z
          else orderedDefs.find? fun x0 => ltOrder x0 x && (srcLookup srcEnv1 x0).norm == e
      | _ => orderedDefs.find? fun x0 => ltOrder x0 x && (srcLookup srcEnv1 x0).norm == e
  let tgtRegOfLive : List (SymExpr × VReg) :=
    defList.filterMap fun y =>
      if liveG.contains y && (tgtEnv1.get? y).isSome then some ((srcLookup srcEnv1 y).norm, y) else none
  let tgtRegOfOther : List (SymExpr × VReg) :=
    defList.filterMap fun y =>
      if !liveG.contains y && (tgtEnv1.get? y).isSome then some ((srcLookup srcEnv1 y).norm, y) else none
  let tgtRegOf : List (SymExpr × VReg) := tgtRegOfLive ++ tgtRegOfOther
  let findTgtReg (e : SymExpr) : Option VReg := findSymVReg tgtRegOf e
  let rec symSmall : Nat → SymExpr → Option Nat
    | 0, _ => none
    | b + 1, .imm _ | b + 1, .reg _ | b + 1, .ctx => some b
    | b + 1, .bin _ _ x y => match symSmall b x with | some r => symSmall r y | none => none
    | b + 1, .test _ _ x y => match symSmall b x with | some r => symSmall r y | none => none
    | b + 1, .select _ _ x y t f =>
        match symSmall b x with
        | none => none
        | some r1 => match symSmall r1 y with
          | none => none
          | some r2 => match symSmall r2 t with
            | none => none
            | some r3 => symSmall r3 f
    | b + 1, .mulHi x y => match symSmall b x with | some r => symSmall r y | none => none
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
                    if binOpIsTotal o || (match b with | .imm k => w.truncate k != 0 | _ => false) then
                      match rewriteToTgt fuel a with
                      | none => none
                      | some a' => match rewriteToTgt fuel b with
                        | none => none
                        | some b' => some (mkBin o w a' b')
                    else none
                | .test c w a b =>
                    match rewriteToTgt fuel a with
                    | none => none
                    | some a' => match rewriteToTgt fuel b with
                      | none => none
                      | some b' => some (SymExpr.norm (.test c w a' b'))
                | .select c w a b t f =>
                    match rewriteToTgt fuel a with
                    | none => none
                    | some a' => match rewriteToTgt fuel b with
                      | none => none
                      | some b' => match rewriteToTgt fuel t with
                        | none => none
                        | some t' => match rewriteToTgt fuel f with
                          | none => none
                          | some f' => some (SymExpr.norm (.select c w a' b' t' f'))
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
               exprEquivFactsEx facts sx (en.substEnv srcEnv1) then
              some (x, en)
            else none
        | none => none
      match tryOne sx with | some r => some r | none => tryOne (sx.normFacts facts)
  let findBaseRep (e : SymExpr) (x : VReg) : Option VReg :=
    orderedDefs.find? fun x0 => x0 != x && (srcLookup srcEnv1 x0).norm == e
  let rewriteSmallBase (base : SymExpr) (x : VReg) : Option SymExpr :=
    match findBaseRep base x with
    | some x0 => some (.reg x0)
    | none =>
        match rewriteExpr 4 base with
        | some b' =>
            let bn := b'.norm
            if (symSmall 8 bn).isSome && bn.isTotal && bn.isMemFree &&
               !bn.vars.contains x && allInSet srcDef1 bn.vars then some bn
            else none
        | none => none
  let findDefFactRep (e : SymExpr) (x : VReg) : Option VReg :=
    facts.findSome? fun f =>
      match f.lhs with
      | .reg r =>
          if ltOrder r x && srcDef1.contains r then
            match f.defOf? r with
            | some rhs =>
                if rhs.norm == e && exprEquivFactsEx facts e (srcLookup srcEnv1 r) then some r
                else none
            | none => none
          else none
      | _ => none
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
    let sx := (srcLookup srcEnv1 x).norm
    match sx with
    | .imm k => some (x, SymExpr.imm k)
    | _ =>
        match findRepFacts sx x with
        | some x0 => some (x, SymExpr.reg x0)
        | none =>
            match sx with
            | .bin o w a b =>
                if w != .w64 then rewriteElim x sx
                else match o with
                | .add =>
                    match b with
                    | .imm k =>
                        let tagCase? : Option (VReg × SymExpr) :=
                          if k != 1 then none
                          else match a with
                          | .bin oa wa base ba =>
                              if oa == .shl && wa == .w64 && ba == .imm 1 then
                                match rewriteSmallBase base x with
                                | some b' => some (x, SymExpr.bin .add .w64 (.bin .shl .w64 b' (.imm 1)) (.imm 1))
                                | none =>
                                    match findRep (.bin .shl .w64 base (.imm 1)) x with
                                    | some x0 => some (x, SymExpr.bin .add .w64 (.reg x0) (.imm 1))
                                    | none => none
                              else none
                          | _ => none
                        match tagCase? with
                        | some r => some r
                        | none =>
                            match rewriteSmallBase a x with
                            | some b' => some (x, SymExpr.bin .add .w64 b' (.imm k))
                            | none => rewriteElim x sx
                    | _ => rewriteElim x sx
                | .shl =>
                    match b with
                    | .imm k =>
                        match rewriteSmallBase a x with
                        | some b' => some (x, SymExpr.bin .shl .w64 b' (.imm k))
                        | none => rewriteElim x sx
                    | _ => rewriteElim x sx
                | .shr =>
                    match b with
                    | .imm k =>
                        match rewriteSmallBase a x with
                        | some b' => some (x, SymExpr.bin .shr .w64 b' (.imm k))
                        | none =>
                            match rewriteElim x sx with
                            | some r => some r
                            | none =>
                              match a with
                              | .select .. =>
                                  match rewriteExpr 6 a with
                                  | some b' =>
                                      let bn := b'.norm
                                      if bn.fitsSize 28 && bn.isTotal && bn.isMemFree &&
                                         bn.vars.all (fun v => ltOrder v x && srcDef1.contains v) &&
                                         exprEquivFactsEx facts sx ((SymExpr.bin .shr .w64 bn (.imm k)).substEnv srcEnv1) then
                                        some (x, SymExpr.bin .shr .w64 bn (.imm k))
                                      else none
                                  | none => none
                              | _ => none
                    | _ => rewriteElim x sx
                | .or =>
                    match b with
                    | .imm k =>
                        match rewriteSmallBase a x with
                        | some b' => some (x, SymExpr.bin .or .w64 b' (.imm k))
                        | none => rewriteElim x sx
                    | _ => rewriteElim x sx
                | .and =>
                    match b with
                    | .imm k =>
                        match rewriteSmallBase a x with
                        | some b' => some (x, SymExpr.bin .and .w64 b' (.imm k))
                        | none => rewriteElim x sx
                    | _ => rewriteElim x sx
                | .sub =>
                    match rewriteSmallBase a x, rewriteSmallBase b x with
                    | some a', some b' => some (x, SymExpr.bin .sub .w64 a' b')
                    | _, _ => rewriteElim x sx
                | _ => rewriteElim x sx
            | .select c w a b t f =>
                match rewriteElim x sx with
                | some r => some r
                | none =>
                  match rewriteExpr 4 a, rewriteExpr 4 b, rewriteExpr 4 t, rewriteExpr 4 f with
                  | some a', some b', some t', some f' =>
                      let en := SymExpr.norm (.select c w a' b' t' f')
                      if en.isMemFree && en.isTotal && en.vars.all (fun v => ltOrder v x && srcDef1.contains v) &&
                         exprEquivFactsEx facts sx (en.substEnv srcEnv1) then
                        some (x, en)
                      else none
                  | _, _, _, _ => none
            | _ => rewriteElim x sx
  -- Never keep both directions of a register alias (`x ↦ z` and `z ↦ x`): a 2-cycle makes
  -- `SegState.ofInv` swap the two names, so facts stated over one name stop matching the other.
  let srcEq0 := srcEq0.filter fun (x, e) =>
    match e with
    | .reg z => !(z < x && srcEq0.contains (z, .reg x))
    | _ => true
  -- Second chance for computed registers the ordered pass skipped because an operand follows
  -- them in `ltOrder`: an equation over registers that have no equation of their own cannot
  -- close a cycle, so it is added (and later ones may not refer to it). A register of known
  -- parity is skipped: the parity and range facts the edge carries are keyed by its name. So is
  -- a register whose value the target holds (under its own name or a live target register): the
  -- equation is for values the target eliminated. Given one, the register is expanded in every
  -- later invariant, so the target bindings, equations and facts the following edges state over
  -- its name (`findSrcReg`, `isFixed`) stop matching and the checker rejects the plan.
  let tgtHeld : List SymExpr :=
    tgtEnv1.toList.filterMap fun (y, ty) => if liveG.contains y then some ty.norm else none
  let srcEqOrd := srcEq0
  let srcEq0 := orderedDefs.foldl (init := srcEq0) fun acc x =>
    let sx := (srcLookup srcEnv1 x).norm
    if assocHasNat x acc || (tgtEnv1.get? x).isSome || tgtHeld.contains sx ||
        parityOf facts sx != .unknown then acc
    else
      let leafOk (v : VReg) : Bool := v != x && srcDef1.contains v && !(assocHasNat v acc)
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
             exprEquivFactsEx facts sx (en.substEnv srcEnv1) then
            acc ++ [(x, en)]
          else acc
      | none => acc
  -- `SegState.ofInv` substitutes `srcEq` one step, so an alias `x ↦ .reg z` left beside an
  -- equation for `z` names one value two ways (`.reg z` through `x`, the expansion through `z`).
  -- Aliases are therefore flattened up to a larger size than computed equations.
  let flatStep (xs : List (VReg × SymExpr)) : List (VReg × SymExpr) :=
    if xs.length ≤ 1 then xs
    else
      let m := Src.NatMap.ofList (xs.map fun (x, e) => (x, e.norm))
      xs.map fun (x, e) =>
        let e' := (e.substEnv m).norm
        if ((symSmall 16 e').isSome || (e matches .reg _) && (symSmall 96 e').isSome) &&
            e'.isTotal && e'.isMemFree && !e'.vars.contains x then (x, e')
        else (x, e)
  let srcEq :=
    let s1 := flatStep srcEq0
    if s1 == srcEq0 then s1
    else
      let s2 := flatStep s1
      if s2 == s1 then s2 else flatStep s2
  -- A second-chance equation that flattening could not inline into an equation referring to it
  -- would leave that equation stated over a register `SegState.ofInv` does not expand.
  let srcEq := srcEq.filter fun (x, _) =>
    assocHasNat x srcEqOrd || !(srcEq.any fun (_, e) => e.vars.contains x)
  -- A register whose value the target holds (under its own name or a live target register) gets
  -- no `srcEq` (see the second chance), so its definition would be lost at this edge. State it as
  -- a register-definition fact instead (`PFact.defOf?`): the register keeps its name in every later
  -- invariant, and the checker's equivalence tests expand it when names alone do not match. A
  -- value interned in this block (`SegState.withValFacts`) is matched through its definition.
  let keptDefFacts : List PFact :=
    defList.filterMap fun x =>
      let sx := (srcLookup srcEnv1 x).norm
      if assocHasNat x srcEq || ((tgtEnv1.get? x).isNone && !tgtHeld.contains sx) then none
      else
        let cand? : Option SymExpr :=
          match (match sx with
            | .reg r => (facts.findSome? (PFact.defOf? r)).getD sx
            | _ => sx) with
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
               (condFromFactsEx facts .eq .w64 sx (en.substEnv srcEnv1) == some true ||
                exprEquivFactsEx facts sx (en.substEnv srcEnv1)) then
              some f
            else none
        | none => none
  let (newFacts, newMemEq) := buildEdgeFactsMem backPredsF L fParams defList fParamSet srcDef1 srcEnv1 exprToSrc facts smem memEq0 keptDefFacts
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
  let stDefList : List VReg := (listMapFst st.srcDef.toList).filter keepSrc
  let srcDef := dedupNat (rs1 ++ stDefList)
  let retTgt := (rs1.zip rs2).map fun (r1, r2) => (r2, SymExpr.reg r1)
  let defList := sortNat (stDefList.filter fun x => !rs1.contains x)
  let srcDefKeep := Src.NatSet.ofList defList
  let exprToSrc : List (SymExpr × VReg) :=
    defList.map fun x => ((srcLookup st.srcEnv x).norm, x)
  let isSelf (z : VReg) : Bool := srcDefKeep.contains z && (srcLookup st.srcEnv z).norm == .reg z
  let findSrcReg (e : SymExpr) : Option VReg :=
    match e with
    | .reg z => if isSelf z then some z else (exprToSrc.find? fun (se, _) => se == e).map (·.2)
    | _ => (exprToSrc.find? fun (se, _) => se == e).map (·.2)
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
                  if binOpIsTotal o || (match b with | .imm k => w.truncate k != 0 | _ => false) then
                    match rewriteExpr fuel a with
                    | none => none
                    | some a' => match rewriteExpr fuel b with
                      | none => none
                      | some b' => some (mkBin o w a' b')
                  else none
              | .select c w a b t f =>
                  match rewriteExpr fuel a with
                  | none => none
                  | some a' => match rewriteExpr fuel b with
                    | none => none
                    | some b' => match rewriteExpr fuel t with
                      | none => none
                      | some t' => match rewriteExpr fuel f with
                        | none => none
                        | some f' => some (SymExpr.norm (.select c w a' b' t' f'))
              | .test c w a b =>
                  match rewriteExpr fuel a with
                  | none => none
                  | some a' => match rewriteExpr fuel b with
                    | none => none
                    | some b' => some (SymExpr.norm (.test c w a' b'))
              | .mulHi a b =>
                  match rewriteExpr fuel a with
                  | none => none
                  | some a' => match rewriteExpr fuel b with
                    | none => none
                    | some b' => some (SymExpr.norm (.mulHi a' b'))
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
      else if srcDefKeep.contains y && exprEquivFactsEx st.facts (srcLookup st.srcEnv y) ty then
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
  let orderedDefs :=
    let rec part2 : List VReg → List VReg × List VReg
      | [] => ([], [])
      | v :: vs =>
          let (b0, b1) := part2 vs
          if (st.tgtEnv.get? v).isSome then (v :: b0, b1) else (b0, v :: b1)
    let (b0, b1) := part2 defList
    sortNat b0 ++ sortNat b1
  let findRep (e : SymExpr) (x : VReg) : Option VReg :=
    if isSelf x && e == .reg x then none
    else match e with
      | .reg z => if z != x && isSelf z then some z
          else orderedDefs.find? fun x0 => ltOrder x0 x && (srcLookup st.srcEnv x0).norm == e
      | _ => orderedDefs.find? fun x0 => ltOrder x0 x && (srcLookup st.srcEnv x0).norm == e
  let tgtRegOf : List (SymExpr × VReg) :=
    defList.filterMap fun y =>
      if (st.tgtEnv.get? y).isSome then some ((srcLookup st.srcEnv y).norm, y) else none
  let findTgtReg (e : SymExpr) : Option VReg := findSymVReg tgtRegOf e
  let rec symSmall : Nat → SymExpr → Option Nat
    | 0, _ => none
    | b + 1, .imm _ | b + 1, .reg _ | b + 1, .ctx => some b
    | b + 1, .bin _ _ x y => match symSmall b x with | some r => symSmall r y | none => none
    | b + 1, .test _ _ x y => match symSmall b x with | some r => symSmall r y | none => none
    | b + 1, .select _ _ x y t f =>
        match symSmall b x with
        | none => none
        | some r1 => match symSmall r1 y with
          | none => none
          | some r2 => match symSmall r2 t with
            | none => none
            | some r3 => symSmall r3 f
    | b + 1, .mulHi x y => match symSmall b x with | some r => symSmall r y | none => none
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
                    if binOpIsTotal o || (match b with | .imm k => w.truncate k != 0 | _ => false) then
                      match rewriteToTgt fuel a with
                      | none => none
                      | some a' => match rewriteToTgt fuel b with
                        | none => none
                        | some b' => some (mkBin o w a' b')
                    else none
                | .test c w a b =>
                    match rewriteToTgt fuel a with
                    | none => none
                    | some a' => match rewriteToTgt fuel b with
                      | none => none
                      | some b' => some (SymExpr.norm (.test c w a' b'))
                | .select c w a b t f =>
                    match rewriteToTgt fuel a with
                    | none => none
                    | some a' => match rewriteToTgt fuel b with
                      | none => none
                      | some b' => match rewriteToTgt fuel t with
                        | none => none
                        | some t' => match rewriteToTgt fuel f with
                          | none => none
                          | some f' => some (SymExpr.norm (.select c w a' b' t' f'))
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
               exprEquivFactsEx st.facts sx (en.substEnv st.srcEnv) then
              some (x, en)
            else none
        | none => none
      match tryOne sx with | some r => some r | none => tryOne (sx.normFacts st.facts)
  let findBaseRep (e : SymExpr) (x : VReg) : Option VReg :=
    orderedDefs.find? fun x0 => x0 != x && (srcLookup st.srcEnv x0).norm == e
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
    st.facts.findSome? fun f =>
      match f.lhs with
      | .reg r =>
          if ltOrder r x && srcDefKeep.contains r then
            match f.defOf? r with
            | some rhs =>
                if rhs.norm == e && exprEquivFactsEx st.facts e (srcLookup st.srcEnv r) then some r
                else none
            | none => none
          else none
      | _ => none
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
    let sx := (srcLookup st.srcEnv x).norm
    match sx with
    | .imm k => some (x, SymExpr.imm k)
    | _ =>
        match findRepFacts sx x with
        | some x0 => some (x, SymExpr.reg x0)
        | none =>
            match sx with
            | .bin o w a b =>
                if w != .w64 then rewriteElim x sx
                else match o with
                | .add =>
                    match b with
                    | .imm k =>
                        let tagCase? : Option (VReg × SymExpr) :=
                          if k != 1 then none
                          else match a with
                          | .bin oa wa base ba =>
                              if oa == .shl && wa == .w64 && ba == .imm 1 then
                                match rewriteSmallBase base x with
                                | some b' => some (x, SymExpr.bin .add .w64 (.bin .shl .w64 b' (.imm 1)) (.imm 1))
                                | none =>
                                    match findRep (.bin .shl .w64 base (.imm 1)) x with
                                    | some x0 => some (x, SymExpr.bin .add .w64 (.reg x0) (.imm 1))
                                    | none => none
                              else none
                          | _ => none
                        match tagCase? with
                        | some r => some r
                        | none =>
                            match rewriteSmallBase a x with
                            | some b' => some (x, SymExpr.bin .add .w64 b' (.imm k))
                            | none => rewriteElim x sx
                    | _ => rewriteElim x sx
                | .shl =>
                    match b with
                    | .imm k =>
                        match rewriteSmallBase a x with
                        | some b' => some (x, SymExpr.bin .shl .w64 b' (.imm k))
                        | none => rewriteElim x sx
                    | _ => rewriteElim x sx
                | .shr =>
                    match b with
                    | .imm k =>
                        match rewriteSmallBase a x with
                        | some b' => some (x, SymExpr.bin .shr .w64 b' (.imm k))
                        | none => rewriteElim x sx
                    | _ => rewriteElim x sx
                | .or =>
                    match b with
                    | .imm k =>
                        match rewriteSmallBase a x with
                        | some b' => some (x, SymExpr.bin .or .w64 b' (.imm k))
                        | none => rewriteElim x sx
                    | _ => rewriteElim x sx
                | .and =>
                    match b with
                    | .imm k =>
                        match rewriteSmallBase a x with
                        | some b' => some (x, SymExpr.bin .and .w64 b' (.imm k))
                        | none => rewriteElim x sx
                    | _ => rewriteElim x sx
                | _ => rewriteElim x sx
            | .select c w a b t f =>
                match rewriteExpr 4 a, rewriteExpr 4 b, rewriteExpr 4 t, rewriteExpr 4 f with
                | some a', some b', some t', some f' =>
                    let en := SymExpr.norm (.select c w a' b' t' f')
                    if en.isMemFree && en.isTotal && en.vars.all (fun v => ltOrder v x && !rs1.contains v && srcDefKeep.contains v) &&
                       exprEquivFactsEx st.facts sx (en.substEnv st.srcEnv) then
                      some (x, en)
                    else rewriteElim x sx
                | _, _, _, _ => rewriteElim x sx
            | _ => rewriteElim x sx
  -- Never keep both directions of a register alias (`x ↦ z` and `z ↦ x`): a 2-cycle makes
  -- `SegState.ofInv` swap the two names, so facts stated over one name stop matching the other.
  let srcEq0 := srcEq0.filter fun (x, e) =>
    match e with
    | .reg z => !(z < x && srcEq0.contains (z, .reg x))
    | _ => true
  let flatStep (xs : List (VReg × SymExpr)) : List (VReg × SymExpr) :=
    if xs.length ≤ 1 then xs
    else
      let m := Src.NatMap.ofList (xs.map fun (x, e) => (x, e.norm))
      xs.map fun (x, e) =>
        let e' := (e.substEnv m).norm
        if (symSmall 16 e').isSome && e'.isTotal && e'.isMemFree && !e'.vars.contains x then (x, e') else (x, e)
  let srcEq :=
    let s1 := flatStep srcEq0
    if s1 == srcEq0 then s1
    else
      let s2 := flatStep s1
      if s2 == s1 then s2 else flatStep s2
  let tgtHeld : List SymExpr :=
    st.tgtEnv.toList.filterMap fun (y, ty) => if !rs2.contains y && liveG.contains y then some ty.norm else none
  let keptDefFacts : List PFact :=
    defList.filterMap fun x =>
      let sx := (srcLookup st.srcEnv x).norm
      if assocHasNat x srcEq || ((st.tgtEnv.get? x).isNone && !tgtHeld.contains sx) then none
      else
        let cand? : Option SymExpr :=
          match (match sx with
            | .reg r => (st.facts.findSome? (PFact.defOf? r)).getD sx
            | _ => sx) with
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
               condFromFactsEx st.facts .eq .w64 sx (en.substEnv st.srcEnv) == some true then
              some f
            else none
        | none => none
  let isTrivialFact (f : PFact) : Bool :=
    condFromFacts [] f.cond f.width f.lhs f.rhs == some f.result
  let carriedFacts := st.facts.filterMap fun f =>
    match rewriteExpr 8 f.lhs, rewriteExpr 8 f.rhs with
    | some l', some r' =>
        let ln := l'.norm; let rn := r'.norm
        let cand : PFact := { f with lhs := ln, rhs := rn }
        if !isTrivialFact cand &&
           ln.isMemFree && rn.isMemFree && ln.isTotal && rn.isTotal &&
           ln.vars.all (fun v => !rs1.contains v && srcDefKeep.contains v) &&
           rn.vars.all (fun v => !rs1.contains v && srcDefKeep.contains v) &&
           condFromFactsEx st.facts f.cond f.width (ln.substEnv st.srcEnv) (rn.substEnv st.srcEnv) == some f.result then
          some cand
        else none
    | _, _ => none
  let parityFacts := defList.filterMap fun x =>
    let sx := (srcLookup st.srcEnv x).norm
    let cand? : Option PFact := match parityOf st.facts sx with
      | .odd => some { cond := .tnz, width := .w64, lhs := .reg x, rhs := .imm 1, result := true }
      | .even => some { cond := .tz, width := .w64, lhs := .reg x, rhs := .imm 1, result := true }
      | .unknown => none
    match cand? with
    | some f => if condFromFacts st.facts f.cond f.width sx (.imm 1) == some true then some f else none
    | none => none
  let rangeFacts :=
    if carriedFacts.length ≥ 48 then []
    else
      (defList.flatMap fun x =>
        let sx := (srcLookup st.srcEnv x).norm
        match sx with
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
            hiF ++ loF).take 48
  let resFacts : List PFact :=
    if summaryArgsOdd sums st g as1 then rs1.map fun x => oddFact (.reg x) else []
  let facts := (dedupPFacts (resFacts ++ parityFacts ++ keptDefFacts ++ carriedFacts ++ rangeFacts)).take 64
  { srcDef, tgtOf := retTgt ++ keptTgt, srcEq, facts }

/-- Advance along a single outgoing edge `(e1, e2)` during untrusted plan inference,
propagating `(targetLabel, edgeInv)` across any pure preheader / hoisted-guard / 2-way versioning hops. -/
private def ietIsBackTrampoline (loopHdrsG : Src.NatSet) (fn : Func) (l : Label) : Bool :=
  match fn.blocks[l]? with
  | some b =>
      b.params.isEmpty && b.body.isEmpty &&
      match b.term with | .jump e'' => e''.target < l && !loopHdrsG.contains e''.target | _ => false
  | none => false

private def ietSrcJumpsBack (F : Func) (l : Label) : Bool :=
  match F.blocks[l]? with
  | some b => match b.term with | .jump e'' => e''.target < l | _ => false
  | none => false

private def ietIsGuardOrHop (fn : Func) (l : Label) : Bool :=
  match fn.blocks[l]? with
  | some b =>
      b.params.isEmpty &&
      !bodyHasStore b.body && !bodyHasCall b.body &&
      match b.term with
      | .jump _ => b.body.isEmpty
      | .br .. => b.body.size ≤ 2
      | _ => false
  | none => false

private def ietIsParamTarget (fn : Func) (l : Label) : Bool :=
  match fn.blocks[l]? with
  | some b => !b.params.isEmpty
  | none => false

private def ietIsEntryDisjGuard (e2Tgt : Label) (fTgt b : Block) : Bool :=
  b.params.isEmpty &&
  match b.term with
  | .br .uge .w64 (.v _) (.imm k) t f =>
      t.target > e2Tgt && f.target > e2Tgt &&
      k.toNat ≥ 24 && k.toNat < 2 ^ 31 &&
      b.body.size == 1 &&
      (match b.body[0]? with | some (Stmt.assign _ (.bin .sub .w64 (.v _) (.v _))) => true | _ => false) &&
      !(match fTgt.term with | .br .uge .w64 _ (.imm _) _ _ => true | _ => false)
  | .br .ule .w64 (.v _) (.imm k) t f =>
      t.target > e2Tgt && f.target > e2Tgt &&
      k == UInt64.ofNat (2 ^ 64 - 24) && b.body.isEmpty &&
      !(match fTgt.term with | .br .ule .w64 _ (.imm _) _ _ => true | _ => false)
  | _ => false

private def inferEdgeTarget (F G : Func) (backPredsF loopHdrsF loopHdrsG : Src.NatSet) (domDefs : Array (Option Src.NatSet))
    (hoistedTgt : Src.NatSet) (liveInF liveInG : Array Src.NatSet)
    (srcEnv : Src.NatMap SymExpr) (srcDef : Src.NatSet)
    (tgtEnv : Src.NatMap SymExpr) (facts : List PFact)
    (smem : SymMem) (memEq0 : List MemFact) (e1 e2 : Edge) (inHop : Bool := false) :
    Nat → List (Label × BlockInv)
  | 0 => []
  | fuel + 1 =>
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
                  (e1.args.map fun a => (argToSymEnv srcEnv a).norm)
                let tEnv := bindNatMap tgtEnv gb.params tArgs
                c1 == c2 && w1 == w2 &&
                match evalTgtArg tEnv a2, evalTgtArg tEnv b2 with
                | some ea, some eb =>
                    (argToSymEnv sEnv a1).norm == ea.norm &&
                    (argToSymEnv sEnv b1).norm == eb.norm
                | _, _ => false
            | _, _ => false
        | _, _, _ => false
      let tryHop : Bool :=
        if loopHdrsG.contains e2.target then false
        else if !needBack then
          -- Hop through appended empty 1-succ exit-split trampolines (`e''.target < e2.target`),
          -- pure 0-param versioning guard hops (`br .tz .w64 (.v _) 1`, entry disjointness guards,
          -- or parameterized merge guards), and empty forward jump relays reached inside a guard hop.
          if ietIsBackTrampoline loopHdrsG G e2.target && !ietSrcJumpsBack F e1.target then true
          else match F.blocks[e1.target]?, G.blocks[e2.target]? with
          | some fTgt, some b =>
              if ietIsEntryDisjGuard e2.target fTgt b then true
              else if inHop && b.cold && b.params.isEmpty && b.body.isEmpty &&
                  (match b.term with | .jump e'' => e''.target > e2.target && !loopHdrsG.contains e''.target | _ => false) then true
              else
                b.params.isEmpty && b.body.isEmpty &&
                match b.term with
                | .br c w (.v _) (.imm 1) t f =>
                    t.target > e2.target && f.target > e2.target &&
                    ((e2.target != e1.target && (inHop || !fTgt.params.isEmpty) &&
                        (ietIsBackTrampoline loopHdrsG G t.target || ietIsBackTrampoline loopHdrsG G f.target)) ||
                      (c == .tz && w == .w64 &&
                        !(match fTgt.term with | .br .tz .w64 _ (.imm 1) _ _ => true | _ => false)))
                | .br _ _ _ _ t f =>
                    e2.target != e1.target && (inHop || !fTgt.params.isEmpty) &&
                    t.target > e2.target && f.target > e2.target &&
                    (ietIsBackTrampoline loopHdrsG G t.target || ietIsBackTrampoline loopHdrsG G f.target)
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
                  ietIsGuardOrHop G t.target && ietIsGuardOrHop G f.target) ||
                (b.params.isEmpty &&
                  ((t.target > e2.target && (ietIsGuardOrHop G t.target || ietIsParamTarget G t.target)) ||
                    loopHdrsG.contains t.target) &&
                  ((f.target > e2.target && (ietIsGuardOrHop G f.target || ietIsParamTarget G f.target)) ||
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
private def tagEdgeInvs (srcTgt : Label) : List (Label × BlockInv) → List (Label × Label × BlockInv)
  | [] => []
  | (tgt', inv) :: rest => (srcTgt, tgt', inv) :: tagEdgeInvs srcTgt rest

private def inferEdgeGo (F G : Func) (backPredsF loopHdrsF loopHdrsG : Src.NatSet)
    (domDefs : Array (Option Src.NatSet)) (hoistedTgt : Src.NatSet)
    (liveInF liveInG : Array Src.NatSet) (smem : SymMem) (memEq0 : List MemFact)
    (srcEnv : Src.NatMap SymExpr) (srcDef : Src.NatSet) (tgtEnv : Src.NatMap SymExpr)
    (facts : List PFact) (e1 e2 : Edge) (inHop : Bool := false) : List (Label × Label × BlockInv) :=
  tagEdgeInvs e1.target
    (inferEdgeTarget F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG
      srcEnv srcDef tgtEnv facts smem memEq0 e1 e2 inHop maxEdgeHops)

private def inferSplitArmTop (F G : Func) (backPredsF loopHdrsF loopHdrsG : Src.NatSet)
    (domDefs : Array (Option Src.NatSet)) (hoistedTgt : Src.NatSet)
    (liveInF liveInG : Array Src.NatSet) (st : SegState)
    (fsArm : List PFact) (c1 : Cond) (w1 : Width) (ea1 eb1 : SymExpr)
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
                inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef tgtEnvArm fsT t1 t3 ++
                inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef tgtEnvArm fsF f1 f3
            | some true =>
                let fsT := addFact (addFact fsArm c1 w1 ea1 eb1 true) c3 w3 ea3 eb3 false
                let fsF := addFact (addFact fsArm c1 w1 ea1 eb1 false) c3 w3 ea3 eb3 true
                inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef tgtEnvArm fsT t1 f3 ++
                inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef tgtEnvArm fsF f1 t3
            | none => []
        | _, _ => []
    | _ => []
  if !relayRes.isEmpty then relayRes
  else match condFromFactsEx fsArm c1 w1 ea1 eb1 with
    | some true => inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef st.tgtEnv fsArm t1 e2
    | some false => inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef st.tgtEnv fsArm f1 e2
    | none => []

private def inferTermEdges (F G : Func) (backPredsF loopHdrsF loopHdrsG : Src.NatSet) (domDefs : Array (Option Src.NatSet))
    (hoistedTgt : Src.NatSet) (liveInF liveInG : Array Src.NatSet) (st : SegState) (t1 t2 : Term) :
    List (Label × Label × BlockInv) :=
  match t1, t2 with
  | .jump e1, .jump e2 => inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef st.tgtEnv st.facts e1 e2
  | .jump e1, .br gc gw ga gb gt gf =>
      match evalTgtArg st.tgtEnv ga, evalTgtArg st.tgtEnv gb with
      | some ea, some eb =>
          if isFailEdge G gf then inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef st.tgtEnv (addFact st.facts gc gw ea eb true) e1 gt true
          else if isFailEdge G gt then inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef st.tgtEnv (addFact st.facts gc gw ea eb false) e1 gf true
          else
            inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef st.tgtEnv (addFact st.facts gc gw ea eb true) e1 gt true ++
            inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef st.tgtEnv (addFact st.facts gc gw ea eb false) e1 gf true
      | _, _ => []
  | .br c1 w1 a1 b1 t1 f1, .br c2 w2 a2 b2 t2 f2 =>
      match evalTgtArg st.tgtEnv a2, evalTgtArg st.tgtEnv b2 with
      | some ea2, some eb2 =>
          let ea1 := (argToSymEnv st.srcEnv a1).norm
          let eb1 := (argToSymEnv st.srcEnv b1).norm
          match checkCondRelation st.facts c1 w1 ea1 eb1 c2 w2 ea2 eb2 with
          | some false =>
              let fsT := addFact (addFact st.facts c1 w1 ea1 eb1 true) c2 w2 ea2 eb2 true
              let fsF := addFact (addFact st.facts c1 w1 ea1 eb1 false) c2 w2 ea2 eb2 false
              inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef st.tgtEnv fsT t1 t2 ++
              inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef st.tgtEnv fsF f1 f2
          | some true =>
              let fsT := addFact (addFact st.facts c1 w1 ea1 eb1 true) c2 w2 ea2 eb2 false
              let fsF := addFact (addFact st.facts c1 w1 ea1 eb1 false) c2 w2 ea2 eb2 true
              inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef st.tgtEnv fsT t1 f2 ++
              inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef st.tgtEnv fsF f1 t2
          | none =>
              let fsT := addFact st.facts c2 w2 ea2 eb2 true
              let fsF := addFact st.facts c2 w2 ea2 eb2 false
              inferSplitArmTop F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st fsT c1 w1 ea1 eb1 t1 f1 t2 ++
              inferSplitArmTop F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st fsF c1 w1 ea1 eb1 t1 f1 f2
      | _, _ => []
  | .br c1 w1 a1 b1 t1 f1, .jump e2 =>
      let ea1 := (argToSymEnv st.srcEnv a1).norm
      let eb1 := (argToSymEnv st.srcEnv b1).norm
      match condFromFactsEx st.facts c1 w1 ea1 eb1 with
      | some true => inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef st.tgtEnv st.facts t1 e2
      | some false => inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef st.tgtEnv st.facts f1 e2
      | none => if t1 == f1 then inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 st.srcEnv st.srcDef st.tgtEnv st.facts t1 e2 else []
  | .brOvf o1 x1 a1 b1 ok1 ovf1, .brOvf o2 x2 a2 b2 ok2 ovf2 =>
      match evalTgtArg st.tgtEnv a2, evalTgtArg st.tgtEnv b2 with
      | some ea2, some eb2 =>
          let ea1 := (argToSymEnv st.srcEnv a1).norm
          let eb1 := (argToSymEnv st.srcEnv b1).norm
          let srcEnv' := st.srcEnv.insert x1 (ovfToSym o1 ea1 eb1)
          let srcDef' := st.srcDef.insert x1
          let tgtEnv' := st.tgtEnv.insert x2 (ovfToSym o2 ea2.norm eb2.norm)
          inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 srcEnv' srcDef' tgtEnv' st.facts ok1 ok2 ++
          inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 srcEnv' srcDef' tgtEnv' st.facts ovf1 ovf2
      | _, _ => []
  | .brOvf o1 x1 a1 b1 ok1 ovf1, .jump e2 =>
      let ea1 := (argToSymEnv st.srcEnv a1).norm
      let eb1 := (argToSymEnv st.srcEnv b1).norm
      let srcEnv' := st.srcEnv.insert x1 (ovfToSym o1 ea1 eb1)
      let srcDef' := st.srcDef.insert x1
      match ovfFromFacts st.facts o1 ea1 eb1 with
      | some false => inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 srcEnv' srcDef' st.tgtEnv st.facts ok1 e2
      | some true => inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 srcEnv' srcDef' st.tgtEnv st.facts ovf1 e2
      | none => if ok1 == ovf1 then inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0 srcEnv' srcDef' st.tgtEnv st.facts ok1 e2 else []
  | .tail _ as1, .jump e2 =>
      let sArgs := as1.map (fun a => (argToSymEnv st.srcEnv a).norm)
      inferEdgeGo F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG st.smem1 st.memEq0
        (bindNatMap .leaf F.params sArgs) (insertDefs .leaf F.params) st.tgtEnv st.facts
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
private def inferPlanHoistedTgt (F G : Func) (domsF domsG : FastDom)
    (loopHdrsF loopHdrsG : Src.NatSet) : Src.NatSet :=
  let hdrsFList := (listMapFst loopHdrsF.toList)
  let hdrsGList := (listMapFst loopHdrsG.toList)
  if hdrsFList.isEmpty then .leaf
  else
    let depthF : Src.NatMap Nat :=
      (List.range F.blocks.size).foldl (init := .leaf) fun m b =>
        let d := hdrsFList.countP fun h => domsF.dominates h b
        if d == 0 then m
        else match F.blocks[b]? with
          | none => m
          | some blk => blk.body.foldl (init := m) fun acc st =>
              match st with | .assign r _ => acc.insert r d | _ => acc
    if depthF == .leaf then .leaf
    else
      (List.range G.blocks.size).foldl (init := .leaf) fun acc b =>
        let dG := hdrsGList.countP fun h => domsG.dominates h b
        match G.blocks[b]? with
        | none => acc
        | some blk => blk.body.foldl (init := acc) fun a st =>
            match st with
            | .assign r _ =>
                match depthF.get? r with
                | some dF => if dG < dF then Src.NatSet.insert a r else a
                | none => a
            | _ => a

private def inferPlanUpsertEdge (xs : List ((Label × Label × Nat) × BlockInv)) (k : Label × Label × Nat) (v : BlockInv) :
    List ((Label × Label × Nat) × BlockInv) :=
  match xs with
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: inferPlanUpsertEdge rest k v

private def inferPlanMeetEdges : List ((Label × Label × Nat) × BlockInv) → BlockInv
  | [] => { srcDef := [], tgtOf := [], srcEq := [], facts := [] }
  | (_, inv) :: rest => rest.foldl (fun acc (_, i) => meetInv acc i) inv

private def inferPlanWidenInv (prev cur : BlockInv) : BlockInv :=
  let fs := cur.facts.filter fun f =>
    if f.cond == .ule && f.width == .w64 && f.result then
      match f.lhs with
      | .reg _ =>
          match f.rhs with
          | .imm _ => prev.facts.contains f
          | _ => true
      | _ => true
    else true
  { cur with facts := fs }

private def inferPlanUpsertInBucket (xs : List (Label × List ((Label × Label × Nat) × BlockInv)))
    (tgt' : Label) (k : Label × Label × Nat) (v : BlockInv) :
    List (Label × List ((Label × Label × Nat) × BlockInv)) × List ((Label × Label × Nat) × BlockInv) :=
  match xs with
  | [] => ([(tgt', [(k, v)])], [(k, v)])
  | (t, es) :: rest =>
      if t == tgt' then
        let es' := inferPlanUpsertEdge es k v
        ((t, es') :: rest, es')
      else
        let (rest', es') := inferPlanUpsertInBucket rest tgt' k v
        ((t, es) :: rest', es')

private def inferPlanUpsertPlan (ps : List BlockPlan) (tgt' : Label) (inv : BlockInv) : List BlockPlan × Bool :=
  match ps with
  | [] => ([{ target := tgt', entryInv := inv, afterCalls := [] }], true)
  | p :: rest =>
      if p.target == tgt' then
        if p.entryInv == inv then (p :: rest, false)
        else ({ p with entryInv := inv } :: rest, true)
      else
        let (rest', ch) := inferPlanUpsertPlan rest tgt' inv
        (p :: rest', ch)

private def inferPlanSetAfterCalls (ps : List BlockPlan) (tgt' : Label) (ac : List BlockInv) : List BlockPlan × Bool :=
  match ps with
  | [] => ([], false)
  | p :: rest =>
      if p.target == tgt' then
        if p.afterCalls == ac then (p :: rest, false)
        else ({ p with afterCalls := ac } :: rest, true)
      else
        let (rest', ch) := inferPlanSetAfterCalls rest tgt' ac
        (p :: rest', ch)

private def inferPlanUpsertOut (xs : List (Label × List (Label × Label))) (tgt' : Label)
    (outs : List (Label × Label)) : List (Label × List (Label × Label)) :=
  match xs with
  | [] => [(tgt', outs)]
  | (t, os) :: rest => if t == tgt' then (t, outs) :: rest else (t, os) :: inferPlanUpsertOut rest tgt' outs

private def inferPlanUnionSuccLive (liveIn : Array Src.NatSet) (t : Term) : Src.NatSet :=
  t.edges.foldl (init := .leaf) fun acc e =>
    match liveIn[e.target]? with
    | none => acc
    | some s => s.toList.foldl (fun a (x, _) => a.insert x) acc

private def inferPlanMkPlan (n : Nat) (bs : Array (List BlockPlan)) : FuncPlan :=
  { blocks := arrMapHead bs
    extra := (List.range n).flatMap fun L =>
      match bs[L]? with
      | some (_ :: more) => more.map (L, ·)
      | _ => [] }

private def inferPlanToPlan (F G : Func) (sums : Array (Option CallSummary)) (n : Nat)
    (bs : Array (List BlockPlan)) (os : Array (List (Label × List (Label × Label)))) :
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
  let totalPlans := bs.toList.foldl (fun acc ps => acc + ps.length) 0
  let totalOuts := os.toList.foldl (fun a xs => a + xs.foldl (fun b (_, l) => b + l.length) 0) 0
  let reach := bfs (totalOuts + totalPlans + 8) [(0, 0)] .leaf
  let bs' : Array (List BlockPlan) := (List.range n).toArray.map fun L =>
    let kept := reach.getD L []
    (bs[L]?.getD []).filter fun bp => kept.contains bp.target
  let keptPlans := bs'.toList.foldl (fun acc ps => acc + ps.length) 0
  let raw := inferPlanMkPlan n bs
  if keptPlans == totalPlans then raw
  else if checkFuncWithPlan F G raw sums then raw
  else inferPlanMkPlan n bs'

private def findBucketEnts (tgt' : Label) :
    List (Label × List ((Label × Label × Nat) × BlockInv)) → Option (List ((Label × Label × Nat) × BlockInv))
  | [] => none
  | (t, ents) :: rest => if t == tgt' then some ents else findBucketEnts tgt' rest

private def findEdgeEntryInv (k : Label × Label × Nat) :
    List ((Label × Label × Nat) × BlockInv) → Option BlockInv
  | [] => none
  | (k', inv) :: rest => if k' == k then some inv else findEdgeEntryInv k rest

private def findBlockPlanByTarget (tgt' : Label) : List BlockPlan → Option BlockPlan
  | [] => none
  | p :: rest => if p.target == tgt' then some p else findBlockPlanByTarget tgt' rest

private def collectStaleSrcs (rpoPos : Src.NatMap Nat) (posT : Nat) :
    List ((Label × Label × Nat) × BlockInv) → List Label
  | [] => []
  | ((s, _, _), _) :: rest =>
      if posT ≤ rpoPos.getD s 0 then s :: collectStaleSrcs rpoPos posT rest
      else collectStaleSrcs rpoPos posT rest

private def dropStaleEnts (staleSrcs : List Label) :
    List ((Label × Label × Nat) × BlockInv) → List ((Label × Label × Nat) × BlockInv)
  | [] => []
  | e@((s, _, _), _) :: rest =>
      if listContainsNat s staleSrcs then dropStaleEnts staleSrcs rest
      else e :: dropStaleEnts staleSrcs rest

private def dropStaleInBucket (tgt' : Label) (staleSrcs : List Label) :
    List (Label × List ((Label × Label × Nat) × BlockInv)) →
    List (Label × List ((Label × Label × Nat) × BlockInv))
  | [] => []
  | (t, ents) :: rest =>
      (if t == tgt' then (t, dropStaleEnts staleSrcs ents) else (t, ents)) ::
        dropStaleInBucket tgt' staleSrcs rest

private def outPairsOf : List (Label × Label × BlockInv) → List (Label × Label)
  | [] => []
  | (tgt, tgt', _) :: rest => (tgt, tgt') :: outPairsOf rest

private def inferPlanLoopOuts (loopHdrsF : Src.NatSet) (rpoPos : Src.NatMap Nat)
    (stk widen : Bool) (L posL bpTarget : Label) :
    Nat → List (Label × Label × BlockInv) →
    Array (List BlockPlan) →
    Array (List (Label × List ((Label × Label × Nat) × BlockInv))) →
    Src.NatSet → Src.NatSet → Bool →
    Array (List BlockPlan) × Array (List (Label × List ((Label × Label × Nat) × BlockInv))) ×
      Src.NatSet × Src.NatSet × Bool
  | _, [], c, es, td, nd, ch => (c, es, td, nd, ch)
  | eIdx, (tgt, tgt', edgeInv) :: rest, c, es, td, nd, ch =>
      if tgt < c.size then
        let posT := rpoPos.getD tgt 0
        let bucket0 := findBucketEnts tgt' es[tgt]!
        let restart : Bool :=
          !widen && loopHdrsF.contains tgt && posL < posT &&
          match bucket0 with
          | some ents =>
              match findEdgeEntryInv (L, bpTarget, eIdx) ents with
              | some old => old != edgeInv
              | none => false
          | none => false
        let staleSrcs : List Label :=
          if !restart then [] else collectStaleSrcs rpoPos posT (bucket0.getD [])
        let es1 := if staleSrcs.isEmpty then es else
          es.set! tgt (dropStaleInBucket tgt' staleSrcs es[tgt]!)
        let td1 := natSetInsertList td staleSrcs
        let (buckets', esTgt) := inferPlanUpsertInBucket es1[tgt]! tgt' (L, bpTarget, eIdx) edgeInv
        let es' := es1.set! tgt buckets'
        let merged0 := inferPlanMeetEdges esTgt
        let merged1 := if !stk then merged0 else
          match findBlockPlanByTarget tgt' c[tgt]! with
          | some p0 => meetInv p0.entryInv merged0
          | none => merged0
        let merged := if !widen then merged1 else
          match findBlockPlanByTarget tgt' c[tgt]! with
          | some p0 => inferPlanWidenInv p0.entryInv merged1
          | none => merged1
        let (psTgt, chP) := inferPlanUpsertPlan c[tgt]! tgt' merged
        if chP then
          let (td', nd') :=
            if rpoPos.getD tgt 0 > posL then (Src.NatSet.insert td1 tgt, nd)
            else (td1, Src.NatSet.insert nd tgt)
          inferPlanLoopOuts loopHdrsF rpoPos stk widen L posL bpTarget (eIdx + 1) rest
            (c.set! tgt psTgt) es' td' nd' true
        else
          inferPlanLoopOuts loopHdrsF rpoPos stk widen L posL bpTarget (eIdx + 1) rest
            c es' td1 nd ch
      else
        inferPlanLoopOuts loopHdrsF rpoPos stk widen L posL bpTarget (eIdx + 1) rest
          c es td nd ch

private def inferPlanLoopBps (F G : Func) (sums : Array (Option CallSummary)) (valOff : VReg)
    (backPredsF loopHdrsF loopHdrsG : Src.NatSet) (domDefs : Array (Option Src.NatSet))
    (hoistedTgt : Src.NatSet) (liveInF liveInG : Array Src.NatSet)
    (rpoPos : Src.NatMap Nat) (stk widen : Bool) (L posL : Label) (b1 : Block) :
    List BlockPlan →
    Array (List BlockPlan) →
    Array (List (Label × List ((Label × Label × Nat) × BlockInv))) →
    Array (List (Label × List (Label × Label))) →
    Src.NatSet → Src.NatSet → Bool →
    Array (List BlockPlan) × Array (List (Label × List ((Label × Label × Nat) × BlockInv))) ×
      Array (List (Label × List (Label × Label))) × Src.NatSet × Src.NatSet × Bool
  | [], curA, edgesA, outsA, todoA, ndA, chA => (curA, edgesA, outsA, todoA, ndA, chA)
  | bp :: rest, curA, edgesA, outsA, todoA, ndA, chA =>
      match G.blocks[bp.target]? with
      | none =>
          inferPlanLoopBps F G sums valOff backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt
            liveInF liveInG rpoPos stk widen L posL b1 rest curA edgesA outsA todoA ndA chA
      | some b2 =>
          let (seg1, calls1) := splitByCalls b1.body.toList
          let (seg2, calls2) := splitByCalls b2.body.toList
          let liveOutF := inferPlanUnionSuccLive liveInF b1.term
          let liveOutG := inferPlanUnionSuccLive liveInG b2.term
          match inferBlockCalls sums valOff hoistedTgt bp.entryInv liveOutF liveOutG b1.term b2.term seg1 seg2 calls1 calls2 with
          | none =>
              let outsA' := outsA.set! L (inferPlanUpsertOut outsA[L]! bp.target [])
              inferPlanLoopBps F G sums valOff backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt
                liveInF liveInG rpoPos stk widen L posL b1 rest curA edgesA outsA' todoA ndA chA
          | some (afterCalls, stFinal) =>
              let (ps1, chAc) := inferPlanSetAfterCalls curA[L]! bp.target afterCalls
              let cur1 := if chAc then curA.set! L ps1 else curA
              let ch1 := chA || chAc
              let outsRaw := inferTermEdges F G backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG stFinal b1.term b2.term
              if stk && outsRaw.isEmpty && !b1.term.edges.isEmpty && !bp.entryInv.memEq.isEmpty then
                let (psL, _) := inferPlanUpsertPlan cur1[L]! bp.target { bp.entryInv with memEq := [] }
                inferPlanLoopBps F G sums valOff backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt
                  liveInF liveInG rpoPos stk widen L posL b1 rest
                  (cur1.set! L psL) edgesA outsA todoA (Src.NatSet.insert ndA L) true
              else
                let outsA1 := outsA.set! L (inferPlanUpsertOut outsA[L]! bp.target (outPairsOf outsRaw))
                let (cur2, edges2, todo2, nd2, ch2) :=
                  inferPlanLoopOuts loopHdrsF rpoPos stk widen L posL bp.target 0 outsRaw cur1 edgesA todoA ndA ch1
                inferPlanLoopBps F G sums valOff backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt
                  liveInF liveInG rpoPos stk widen L posL b1 rest cur2 edges2 outsA1 todo2 nd2 ch2

private def inferPlanLoopOrder (F G : Func) (sums : Array (Option CallSummary)) (valOff : VReg)
    (backPredsF loopHdrsF loopHdrsG : Src.NatSet) (domDefs : Array (Option Src.NatSet))
    (hoistedTgt : Src.NatSet) (liveInF liveInG : Array Src.NatSet)
    (rpoPos : Src.NatMap Nat) (stk widen : Bool) :
    Nat → List Label →
    Array (List BlockPlan) →
    Array (List (Label × List ((Label × Label × Nat) × BlockInv))) →
    Array (List (Label × List (Label × Label))) →
    Src.NatSet → Src.NatSet → Bool →
    Array (List BlockPlan) × Array (List (Label × List ((Label × Label × Nat) × BlockInv))) ×
      Array (List (Label × List (Label × Label))) × Src.NatSet × Bool
  | _, [], cur, edges, outsMap, _, nextDirty, changed => (cur, edges, outsMap, nextDirty, changed)
  | posL, L :: rest, cur, edges, outsMap, todo, nextDirty, changed =>
      if !todo.contains L then
        inferPlanLoopOrder F G sums valOff backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt
          liveInF liveInG rpoPos stk widen (posL + 1) rest cur edges outsMap todo nextDirty changed
      else match F.blocks[L]? with
      | none =>
          inferPlanLoopOrder F G sums valOff backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt
            liveInF liveInG rpoPos stk widen (posL + 1) rest cur edges outsMap todo nextDirty changed
      | some b1 =>
          let (cur', edges', outsMap', todo', nd', ch') :=
            inferPlanLoopBps F G sums valOff backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt
              liveInF liveInG rpoPos stk widen L posL b1 (cur[L]?.getD [])
              cur edges outsMap todo nextDirty changed
          inferPlanLoopOrder F G sums valOff backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt
            liveInF liveInG rpoPos stk widen (posL + 1) rest cur' edges' outsMap' todo' nd' ch'

private def inferPlanPass (F G : Func) (sums : Array (Option CallSummary)) (valOff : VReg)
    (backPredsF loopHdrsF loopHdrsG : Src.NatSet) (domDefs : Array (Option Src.NatSet))
    (hoistedTgt : Src.NatSet) (liveInF liveInG : Array Src.NatSet)
    (order : List Label) (rpoPos : Src.NatMap Nat)
    (stk widen : Bool) (dirty : Src.NatSet) (plans : Array (List BlockPlan))
    (inEdges : Array (List (Label × List ((Label × Label × Nat) × BlockInv))))
    (outEdges : Array (List (Label × List (Label × Label)))) :
    Array (List BlockPlan) × Array (List (Label × List ((Label × Label × Nat) × BlockInv))) ×
      Array (List (Label × List (Label × Label))) × Src.NatSet × Bool :=
  inferPlanLoopOrder F G sums valOff backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt
    liveInF liveInG rpoPos stk widen 0 order plans inEdges outEdges dirty .leaf false

def inferFuncPlanWith (domDefsOf : Func → Array (Option Src.NatSet)) (F G : Func)
    (passes : Nat := 12) (sticky : Bool := false) (sums : Array (Option CallSummary) := noCallSums) :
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
    let domDefs := domDefsOf F
    let domsF := FastDom.ofFunc F
    let predsF := F.preds
    let backPredsF : Src.NatSet :=
      (List.range F.blocks.size).foldl (init := .leaf) fun s b =>
        if (predsF[b]?.getD []).any (fun p => decide (b ≤ p)) then s.insert b else s
    let loopHdrsF : Src.NatSet :=
      (List.range F.blocks.size).foldl (init := .leaf) fun s b =>
        if (predsF[b]?.getD []).any (fun p => domsF.dominates b p) then s.insert b else s
    let domsG := FastDom.ofFunc G
    let predsG := G.preds
    let loopHdrsG : Src.NatSet :=
      (List.range G.blocks.size).foldl (init := .leaf) fun s b =>
        if (predsG[b]?.getD []).any (fun p => domsG.dominates b p) then s.insert b else s
    let liveInF := computeLiveIn F
    let liveInG := computeLiveIn G
    let hoistedTgt := inferPlanHoistedTgt F G domsF domsG loopHdrsF loopHdrsG
    let order := F.rpo.toList
    let rpoPos : Src.NatMap Nat :=
      order.zipIdx.foldl (init := .leaf) fun m (b, idx) => m.insert b idx
    let initInEdges : Array (List (Label × List ((Label × Label × Nat) × BlockInv))) := Array.replicate n []
    let initOutEdges : Array (List (Label × List (Label × Label))) := Array.replicate n []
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
          let (bs', es', os', nextDirty, ch) :=
            inferPlanPass F G sums valOff backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG order rpoPos stk widen dirtyIn bs es os
          if !ch && nextDirty.toList.isEmpty then (bs', os', none)
          else fix fuel widen nextDirty bs' es' os'
    let rec settle : Nat → Src.NatSet → Array (List BlockPlan) →
        Array (List (Label × List ((Label × Label × Nat) × BlockInv))) →
        Array (List (Label × List (Label × Label))) →
        Array (List BlockPlan) × Array (List (Label × List (Label × Label)))
      | 0, _, bs, _, os => (bs, os)
      | fuel + 1, dirty, bs, es, os =>
          let (bs', es', os', nextDirty, ch) :=
            inferPlanPass F G sums valOff backPredsF loopHdrsF loopHdrsG domDefs hoistedTgt liveInF liveInG order rpoPos true true dirty bs es os
          if !ch && nextDirty.toList.isEmpty then (bs', os') else settle fuel nextDirty bs' es' os'
    let (finalPlans, finalOuts, cut?) :=
      fix maxBudget false (Src.NatSet.insert .leaf 0) initPlans initInEdges initOutEdges
    let plan := inferPlanToPlan F G sums n finalPlans finalOuts
    match cut? with
    | none => plan
    | some es =>
        if checkFuncWithPlan F G plan sums then plan
        else
          let (sPlans, sOuts) := settle maxBudget (allPlanned finalPlans) finalPlans es finalOuts
          inferPlanToPlan F G sums n sPlans sOuts

def inferFuncPlan (F G : Func) (sums : Array (Option CallSummary) := noCallSums) : FuncPlan :=
  inferFuncPlanWith entryDomDefs F G inferPlanMaxPasses (sums := sums)

/-- `inferFuncPlanWith` with no filter at loop headers: an invariant keeps every source register
defined on all incoming edges of its `(source, target)` pair (the meet over those edges decides).
Needed where a target loop's invariant mentions a register the source loop defined in the
previous iteration (`Lir.Opt.GuardPeel`). Untrusted like `inferFuncPlan`. -/
def inferFuncPlanAllDefs (F G : Func) (passes : Nat := 12) : FuncPlan :=
  inferFuncPlanWith (fun F => Array.replicate F.blocks.size none) F G passes (sticky := true)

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
          let idxs := leaves.filterMap fun r => (assocFindNat r F.params.zipIdx).map (·.2)
          if idxs.isEmpty || idxs.length != leaves.length then none
          else some (dedupNat idxs)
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
    condFromFactsEx facts .tnz .w64 ((SymExpr.reg x).substEnv env) (.imm 1) == some true

/-- The odd set that edge `e`, taken from `(srcEnv, srcDef)` under `facts`, gives its target:
the target's parameters and live-in registers that the facts prove odd. -/
private def sumEdgeOdd (F : Func) (liveIn : Array Src.NatSet) (srcEnv : Src.NatMap SymExpr)
    (srcDef : Src.NatSet) (facts : List PFact) (e : Edge) : List (Label × List VReg) :=
  match F.blocks[e.target]? with
  | some fTgt =>
      if e.args.length == fTgt.params.length then
        let env1 := bindNatMap srcEnv fTgt.params
          (e.args.map fun a => (argToSymEnv srcEnv a).norm)
        let live := liveIn[e.target]?.getD .leaf
        let kept := (listMapFst srcDef.toList).filter fun x =>
          live.contains x && !fTgt.params.contains x
        [(e.target, sortNat (oddRegsUnder env1 facts (fTgt.params ++ kept)))]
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
      let ea := (argToSymEnv st.srcEnv a).norm
      let eb := (argToSymEnv st.srcEnv b).norm
      match condFromFactsEx st.facts c w ea eb with
      | some true => slot 0 (sumEdgeOdd F liveIn st.srcEnv st.srcDef st.facts tE)
      | some false => slot 1 (sumEdgeOdd F liveIn st.srcEnv st.srcDef st.facts fE)
      | none =>
          slot 0 (sumEdgeOdd F liveIn st.srcEnv st.srcDef (addFact st.facts c w ea eb true) tE) ++
          slot 1 (sumEdgeOdd F liveIn st.srcEnv st.srcDef (addFact st.facts c w ea eb false) fE)
  | .brOvf o x a b ok ovf =>
      let ea := (argToSymEnv st.srcEnv a).norm
      let eb := (argToSymEnv st.srcEnv b).norm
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
          ((listMapFst st.srcDef.toList).filter fun x => live.contains x && !c.rs.contains x)
        let res := if summaryArgsOdd sums st c.fn c.args then c.rs else []
        let S' := sortNat (dedupNat (res ++ kept))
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
  if n == 0 then noSumBlocks
  else
    let valOff := funcRegBound F
    let liveIn := computeLiveIn F
    let order := F.rpo.toList
    let S0 : List VReg := sortNat (dedupNat (odd.filterMap fun i => F.params[i]?))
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
                  let csT := upsertLabelKey (cs[T]?.getD []) (L, k) ST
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
      t.set! fi (some { odd, blocks := noSumBlocks })
  cands.foldl (init := base) fun t (fi, odd) =>
    match p.funcs[fi]? with
    | some F => t.set! fi (some { odd, blocks := inferSumBlocks base F odd })
    | none => t

/-- Greatest fixpoint of the summaries of `cands`: the first table `checkSummaries` accepts,
dropping the candidates whose summary fails and inferring again; `#[]` when no candidate is left
or `fuel` runs out. -/
def sumsFix (p : Program) : List (FunId × List Nat) → Nat → Array (Option CallSummary)
  | _, 0 => noCallSums
  | [], _ + 1 => noCallSums
  | c :: cs, fuel + 1 =>
      let s := inferSumTable p (c :: cs)
      if checkSummaries p s then s
      else sumsFix p ((c :: cs).filter fun (fi, _) => checkSummary p s fi) fuel

/-- The call summaries of `p` that a check of a replacement in `p` may use: `sumsFix` over the
functions with an odd-entry dispatch, `#[]` when there is none. -/
def progSums (p : Program) : Array (Option CallSummary) :=
  let cands := sumCandidates p
  sumsFix p cands (cands.length + 1)



end Check

section Licm

def noOddSums : Array (Option (List Nat)) := Array.replicate 0 none
private def mapRangeArr {α : Type} (n : Nat) (f : Nat → α) : Array α :=
  let rec go : Nat → Nat → Array α → Array α
    | 0, _, acc => acc
    | fuel + 1, i, acc => go fuel (i + 1) (acc.push (f i))
  go n 0 (Array.mkEmpty n)

open IxCC

open IxCC.Lir (VReg Label FunId Width Ext Base Addr Arg Cond BinOp Ovf LimbOp
  Rhs Stmt Edge Term Block Func)

/-! ## Helpers -/

/-- Fresh register strictly above every register appearing in `F`. -/
def nextFreshVReg (F : Func) : VReg :=
  let maxList (xs : List VReg) (acc : VReg) : VReg := xs.foldl max acc
  let m0 := maxList F.params 0
  let m1 := F.blocks.foldl (init := m0) fun acc b =>
    let acc := maxList b.params acc
    let acc := b.body.foldl (init := acc) fun a s => maxList s.uses (maxList s.defs a)
    maxList b.term.edgeUses (maxList b.term.defs (maxList b.term.uses acc))
  m1 + 1

/-- Whether a statement is pure and total (safe to hoist speculatively before a loop). -/
def isHoistableStmt : Stmt → Bool
  | .assign _ r =>
      match r with
      | .arg _ | .addr _ | .select .. | .test .. => true
      | .bin o w _ b =>
          binOpIsTotal o || match b with | .imm k => w.truncate k != 0 | _ => false
      | .bsr64 (.imm k) => k != 0
      | .bsr64 _ | .load .. => false
  | .limb _ _ op =>
      match op with
      | .mulWide64 .. | .addCarry64 .. | .subBorrow64 .. | .mulAddCarry64 .. => true
      | .divWide64 .. => false
  | .store .. | .call .. => false

/-- Substitute register occurrences according to `env : Src.NatMap Arg`. -/
def substArg (env : Src.NatMap Arg) : Arg → Arg
  | .v x => env.getD x (.v x)
  | .imm w => .imm w

def substAddr (env : Src.NatMap Arg) (m : Addr) : Addr :=
  let base := match m.base with
    | some (.v x) =>
        match env.get? x with
        | some (.v y) => some (.v y)
        | _ => some (.v x)
    | b => b
  let index := match m.index with
    | some (x, s) =>
        match env.get? x with
        | some (.v y) => some (y, s)
        | _ => some (x, s)
    | none => none
  { m with base, index }

def substRhs (env : Src.NatMap Arg) : Rhs → Rhs
  | .arg a => .arg (substArg env a)
  | .bin o w a b => .bin o w (substArg env a) (substArg env b)
  | .load w e m => .load w e (substAddr env m)
  | .addr m => .addr (substAddr env m)
  | .select c w a b t f =>
      .select c w (substArg env a) (substArg env b) (substArg env t) (substArg env f)
  | .test c w a b => .test c w (substArg env a) (substArg env b)
  | .bsr64 a => .bsr64 (substArg env a)

def substLimb (env : Src.NatMap Arg) : LimbOp → LimbOp
  | .mulWide64 a b => .mulWide64 (substArg env a) (substArg env b)
  | .divWide64 hi lo d => .divWide64 (substArg env hi) (substArg env lo) (substArg env d)
  | .addCarry64 a b c => .addCarry64 (substArg env a) (substArg env b) (substArg env c)
  | .subBorrow64 a b c => .subBorrow64 (substArg env a) (substArg env b) (substArg env c)
  | .mulAddCarry64 a b acc carry =>
      .mulAddCarry64 (substArg env a) (substArg env b) (substArg env acc) (substArg env carry)

def substStmt (env : Src.NatMap Arg) : Stmt → Stmt
  | .assign x r => .assign x (substRhs env r)
  | .limb r1 r2 op => .limb r1 r2 (substLimb env op)
  | .store w m a => .store w (substAddr env m) (substArg env a)
  | .call rs f as => .call rs f (as.map (substArg env))

def substEdge (env : Src.NatMap Arg) (e : Edge) : Edge :=
  { e with args := e.args.map (substArg env) }

def substTerm (env : Src.NatMap Arg) : Term → Term
  | .jump e => .jump (substEdge env e)
  | .br c w a b t f => .br c w (substArg env a) (substArg env b) (substEdge env t) (substEdge env f)
  | .brOvf o x a b ok ovf => .brOvf o x (substArg env a) (substArg env b) (substEdge env ok) (substEdge env ovf)
  | .ret as => .ret (as.map (substArg env))
  | .tail f as => .tail f (as.map (substArg env))
  | .fail r => .fail r
  | .trap => .trap

def substBlock (env : Src.NatMap Arg) (b : Block) : Block :=
  { b with body := b.body.map (substStmt env), term := substTerm env b.term }

/-- Map each defined register in `F` to its defining block label. -/
def defBlockMap (F : Func) : Src.NatMap Label :=
  let m0 := F.params.foldl (fun m x => m.insert x 0) Src.NatMap.empty
  (List.range F.blocks.size).foldl (init := m0) fun m b =>
    match F.blocks[b]? with
    | none => m
    | some blk =>
        let m := blk.params.foldl (fun m x => m.insert x b) m
        let m := blk.body.foldl (fun m s => s.defs.foldl (fun m x => m.insert x b) m) m
        blk.term.defs.foldl (fun m x => m.insert x b) m

/-- Natural loop nodes for header `h` given back-edge sources `backSrcs` and predecessor array `preds`. -/
def naturalLoopNodes (n : Nat) (preds : Array (List Label)) (h : Label) (backSrcs : List Label) :
    Src.NatSet :=
  let rec bfs : Nat → List Label → Src.NatSet → Src.NatSet
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, b :: work, seen =>
        let ps := (preds[b]?.getD []).filter fun p => !seen.contains p
        let seen' := natSetInsertList seen ps
        bfs fuel (ps ++ work) seen'
  let init0 : Src.NatSet := Src.NatSet.ofList [h]
  let start := backSrcs.filter fun b => b != h
  let init : Src.NatSet := natSetInsertList init0 start
  bfs (n * n + 2) start init

/-- Shift all edge targets `≥ cut` up by `delta`. -/
def shiftEdgeTargets (cut delta : Nat) (e : Edge) : Edge :=
  if e.target ≥ cut then { e with target := e.target + delta } else e

def shiftTermTargets (cut delta : Nat) (t : Term) : Term :=
  t.setEdges (t.edges.map (shiftEdgeTargets cut delta))

/-- Insert a dedicated preheader block right before loop header `h` (at label `h`),
redirecting all outside edges `u → h` (with `u ∉ loopNodes`) to `ph = h` while back-edges
from `loopNodes` go to `h + 1`. -/
def insertPreheader (F : Func) (h : Label) (loopNodes : Src.NatSet) : Func × Label :=
  match F.blocks[h]? with
  | none => (F, h)
  | some hdr =>
      let fresh0 := nextFreshVReg F
      let phParams := (List.range hdr.params.length).map (fresh0 + ·)
      let phBlk : Block :=
        { params := phParams
          body := #[]
          term := .jump { target := h + 1, args := listMapArgV phParams }
          cold := hdr.cold }
      let n := F.blocks.size
      let rewriteBlock (b : Label) (blk : Block) : Block :=
        let inLoop := loopNodes.contains b
        let newEdges := blk.term.edges.map fun e =>
          if e.target == h then
            if inLoop then { e with target := h + 1 }
            else { e with target := h } -- points to preheader `ph`!
          else shiftEdgeTargets h 1 e
        { blk with term := blk.term.setEdges newEdges }
      let before := (List.range h).filterMap fun b => (F.blocks[b]?).map (rewriteBlock b)
      let after := (List.range (n - h)).filterMap fun d =>
        let b := h + d
        (F.blocks[b]?).map (rewriteBlock b)
      ({ F with blocks := (before ++ [phBlk] ++ after).toArray }, h)

/-- Detect whether edge `e` goes with no args to an immediate `.fail r` block and return `r`. -/
def failEdgeResource? (F : Func) (e : Edge) : Option Sem.Resource :=
  if !e.args.isEmpty then none
  else match F.blocks[e.target]? with
  | some b =>
      if b.params.isEmpty && b.body.isEmpty then
        match b.term with | .fail r => some r | _ => none
      else none
  | none => none

/-- Find unconditional entry blocks of loop `h` (starting from `h`, following only
single-succ non-back forward edges inside `loopNodes` with no stores/calls). -/
def unconditionalLoopBlocks (F : Func) (loopNodes : Src.NatSet) (h : Label) : List Label :=
  let rec go : Nat → Label → Src.NatSet → List Label → List Label
    | 0, _, _, acc => acc.reverse
    | fuel + 1, b, seen, acc =>
        match F.blocks[b]? with
        | none => acc.reverse
        | some blk =>
            let acc' := b :: acc
            let hasEffect := blk.body.any fun | .store .. | .call .. => true | _ => false
            if hasEffect then acc'.reverse
            else match blk.term with
            | .jump e =>
                if e.target > b && loopNodes.contains e.target && !seen.contains e.target then
                  go fuel e.target (seen.insert e.target) acc'
                else acc'.reverse
            | .br _ _ _ _ t f =>
                -- Can continue past an immediate fail-guard!
                if (failEdgeResource? F f).isSome && t.target > b &&
                   loopNodes.contains t.target && !seen.contains t.target then
                  go fuel t.target (seen.insert t.target) acc'
                else if (failEdgeResource? F t).isSome && f.target > b &&
                   loopNodes.contains f.target && !seen.contains f.target then
                  go fuel f.target (seen.insert f.target) acc'
                else acc'.reverse
            | _ => acc'.reverse
  go (F.blocks.size + 1) h (Src.NatSet.ofList [h]) []

/-- Optimize one natural loop with header `h` (recomputing dominators cleanly).
Returns the updated function and a label-remapping function from old labels to new labels. -/
def optimizeLoop (F : Func) (h : Label) : Func × List (Label × Nat) :=
  let n := F.blocks.size
  if h == 0 || h ≥ n then (F, [])
  else
    let doms := FastDom.ofFunc F
    let preds := F.preds
    let backSrcs := (preds[h]!).filter fun b => doms.dominates h b
    if backSrcs.isEmpty then (F, [])
    else
      let loopNodes := naturalLoopNodes n preds h backSrcs
      let outsidePreds := (preds[h]!).filter fun p => !loopNodes.contains p
      if outsidePreds.isEmpty then (F, [])
      else
        -- Step 1: Loop-invariant block parameter substitution
        let hdr := F.blocks[h]!
        let defMap := defBlockMap F
        let domStrictH (a : Arg) : Bool :=
          match a with
          | .imm _ => true
          | .v x =>
              match defMap.get? x with
              | some db => db != h && doms.dominates db h
              | none => false
        let invSub : Src.NatMap Arg :=
          hdr.params.zipIdx.foldl (init := Src.NatMap.empty) fun sub (p, idx) =>
            -- Check all outside edges pass the exact same dominating arg `a0`
            let outArgs := outsidePreds.flatMap fun u =>
              (F.blocks[u]!.term.edges.filter (·.target == h)).filterMap fun e => e.args[idx]?
            match outArgs with
            | [] => sub
            | a0 :: rest =>
                if domStrictH a0 && rest.all (· == a0) then
                  -- Check all back-edges pass `.v p` or `a0` at position `idx`
                  let backOk := backSrcs.all fun b =>
                    (F.blocks[b]!.term.edges.filter (·.target == h)).all fun e =>
                      e.args[idx]? == some (.v p) || e.args[idx]? == some a0
                  if backOk then sub.insert p a0 else sub
                else sub
        let F1 : Func :=
          if invSub.toList.isEmpty then F
          else
            let newBlocks := mapRangeArr n fun b =>
              let blk := F.blocks[b]!
              if doms.dominates h b then substBlock invSub blk else blk
            { F with blocks := newBlocks }
        -- Step 2: Check whether there is anything hoistable BEFORE inserting a new preheader
        let doms1 := doms
        let defMap1 := defBlockMap F1
        let domStrictH1 (x : VReg) : Bool :=
          match defMap1.get? x with
          | some db => db != h && doms1.dominates db h
          | none => false
        let anyHoistable : Bool :=
          (listMapFst loopNodes.toList).any fun b =>
            match F1.blocks[b]? with
            | none => false
            | some blk =>
                (blk.body.any fun s => isHoistableStmt s && s.uses.all domStrictH1) ||
                (match blk.term with
                 | .br _ _ a b' t f =>
                     ((failEdgeResource? F1 t).isSome || (failEdgeResource? F1 f).isSome) &&
                     (a.uses ++ b'.uses).all domStrictH1
                 | _ => false)
        if !anyHoistable then (F1, [])
        else
          -- Step 3: Locate existing dedicated preheader, or insert one for multi-entry loops
          let uniqueOutside := dedupNatFirst outsidePreds
          let dedicatedPh? : Option Label :=
            match uniqueOutside with
            | [ph] =>
                match F1.blocks[ph]? with
                | some phBlk =>
                    match phBlk.term with
                    | .jump e => if e.target == h then some ph else none
                    | _ => none
                | none => none
            | _ => none
          let (F2, ph, h2, loopNodes2, remap1) :=
            match dedicatedPh? with
            | some ph => (F1, ph, h, loopNodes, ([] : List (Label × Nat)))
            | none =>
                let (Fins, phNew) := insertPreheader F1 h loopNodes
                let shiftedLoop := Src.NatSet.ofList ((listMapFst loopNodes.toList).map fun b => if b ≥ h then b + 1 else b)
                (Fins, phNew, h + 1, shiftedLoop, [(h, 1)])
          -- Step 4: Iteratively hoist pure total loop-invariant statements into `ph`
          let doms2 := if dedicatedPh?.isSome then doms1 else FastDom.ofFunc F2
          let defMap2 := defBlockMap F2
          let initHoisted : Src.NatSet :=
            Src.NatSet.ofList <| defMap2.toList.filterMap fun (x, db) =>
              if doms2.dominates db ph then some x else none
          let loopOrder := F2.rpo.toList.filter loopNodes2.contains
          let hoistRound (cur : Func) (avail : Src.NatSet) : Func × Src.NatSet × Bool :=
            loopOrder.foldl (init := (cur, avail, false)) fun (fAcc, avAcc, chAcc) b =>
              match fAcc.blocks[b]? with
              | none => (fAcc, avAcc, chAcc)
              | some blk =>
                  let (kept, moved, av') := blk.body.foldl
                    (init := (#[], #[], avAcc)) fun (k, m, av) s =>
                      if isHoistableStmt s && s.uses.all av.contains then
                        let av1 := s.defs.foldl (fun a x => a.insert x) av
                        (k, m.push s, av1)
                      else (k.push s, m, av)
                  if moved.isEmpty then (fAcc, avAcc, chAcc)
                  else
                    let bs1 := fAcc.blocks.set! b { blk with body := kept }
                    let phBlk := bs1[ph]!
                    let bs2 := bs1.set! ph { phBlk with body := phBlk.body ++ moved }
                    ({ fAcc with blocks := bs2 }, av', true)
          let rec hoistFix : Nat → Func → Src.NatSet → Func × Src.NatSet
            | 0, cur, av => (cur, av)
            | fuel + 1, cur, av =>
                let (cur', av', ch) := hoistRound cur av
                if !ch then (cur', av') else hoistFix fuel cur' av'
          let (F3, avail3) := hoistFix 8 F2 initHoisted
          -- Step 5: Hoist invariant unconditional `.fail r` checks into `ph`
          -- (splitting `ph → h2` with a forward trampoline `hop` right after `ph` to avoid critical edges!)
          let unconds := unconditionalLoopBlocks F3 loopNodes2 h2
          let hoistableGuard? : Option (Label × Cond × Width × Arg × Arg × Edge × Sem.Resource × Bool) :=
            unconds.findSome? fun b =>
              match F3.blocks[b]? with
              | none => none
              | some blk =>
                  match blk.term with
                  | .br c w a b' t f =>
                      if (a.uses ++ b'.uses).all avail3.contains then
                        match failEdgeResource? F3 f with
                        | some r => some (b, c, w, a, b', t, r, false)
                        | none =>
                            match failEdgeResource? F3 t with
                            | some r => some (b, c, w, a, b', f, r, true)
                            | none => none
                      else none
                  | _ => none
          match hoistableGuard?, F3.blocks[ph]? with
          | some (gb, c, w, a, b', okEdge, res, failOnTrue), some phBlk =>
              match phBlk.term with
              | .jump eToH =>
                  -- Insert `hop` at index `ph + 1` (shifting labels `≥ ph + 1` up by 1),
                  -- and append `failBlk` at the end (no critical edge!).
                  let cut := ph + 1
                  let n3 := F3.blocks.size
                  let failIdx := n3 + 1
                  let hopBlk : Block :=
                    { params := []
                      body := #[]
                      term := .jump (shiftEdgeTargets cut 1 eToH)
                      cold := phBlk.cold }
                  let failBlk : Block := { params := [], body := #[], term := .fail res, cold := true }
                  let newPhTerm : Term :=
                    if failOnTrue then
                      .br c w a b' { target := failIdx, args := [] } { target := cut, args := [] }
                    else
                      .br c w a b' { target := cut, args := [] } { target := failIdx, args := [] }
                  let rewriteBlk (idx : Label) (blk : Block) : Block :=
                    if idx == ph then { blk with term := newPhTerm }
                    else if idx == gb then { blk with term := .jump (shiftEdgeTargets cut 1 okEdge) }
                    else { blk with term := shiftTermTargets cut 1 blk.term }
                  let before := (List.range cut).filterMap fun i => (F3.blocks[i]?).map (rewriteBlk i)
                  let after := (List.range (n3 - cut)).filterMap fun d =>
                    let i := cut + d
                    (F3.blocks[i]?).map (rewriteBlk i)
                  let remap2 : List (Label × Nat) := remap1 ++ [(cut, 1)]
                  ({ F3 with blocks := (before ++ [hopBlk] ++ after ++ [failBlk]).toArray }, remap2)
              | _ => (F3, remap1)
          | _, _ => (F3, remap1)

/-! ## Preheader BCE loop versioning & straight-line constant-index BCE hoisting -/

/-- Whether edge `e` jumps with no args to a `.trap` block (directly or via 1 empty jump hop). -/
private def isTrapEdge (F : Func) (e : Edge) : Bool :=
  e.args.isEmpty &&
  match F.blocks[e.target]? with
  | some b =>
      b.params.isEmpty && b.body.isEmpty &&
      match b.term with
      | .trap => true
      | .jump e2 =>
          e2.args.isEmpty &&
          match F.blocks[e2.target]? with
          | some b2 =>
              b2.params.isEmpty && b2.body.isEmpty &&
              match b2.term with | .trap => true | _ => false
          | none => false
      | _ => false
  | none => false

/-- Extract `(idx, len, okEdge)` from a 64-bit unsigned bounds check trapping iff `idx ≥ len`. -/
private def extractTrapBound (F : Func) : Term → Option (Arg × Arg × Edge)
  | .br .uge .w64 x y bt bf => if isTrapEdge F bt then some (x, y, bf) else none
  | .br .ule .w64 x y bt bf => if isTrapEdge F bt then some (y, x, bf) else none
  | .br .ult .w64 x y bt bf => if isTrapEdge F bf then some (x, y, bt) else none
  | .br .ugt .w64 x y bt bf => if isTrapEdge F bf then some (y, x, bt) else none
  | _ => none

/-- Extract `(iv, limit, isStrict)` from a loop guard `br c .w64 a b t f` when taking arm `onTrue`. -/
def extractLoopUpper (c : Cond) (a b : Arg) (onTrue : Bool) : Option (VReg × Arg × Bool) :=
  let c' := if onTrue then c else condNegate c
  match c', a, b with
  | .ult, .v iv, lim => some (iv, lim, true)
  | .ugt, lim, .v iv => some (iv, lim, true)
  | .ule, .v iv, lim => some (iv, lim, false)
  | .uge, lim, .v iv => some (iv, lim, false)
  | _, _, _ => none

/-- Walk up to `fuel` unconditional entry blocks starting at loop header `h` (skipping initial
fuel/counter exit guards like `fuel == 0 -> exit`) to find `(guardBlk, iv, limit, isStrict)`
where `limit` satisfies `limitOk`. -/
private def domStrictArgCheck (domCheck? : Option (Src.NatMap Label × FastDom × Label)) (a : Arg) : Bool :=
  match domCheck? with
  | none => true
  | some (defMap, doms, h0) =>
      match a with
      | .imm _ => true
      | .v x =>
          match defMap.get? x with
          | some db => db != h0 && doms.dominates db h0
          | none => false

def findLoopUpper (F : Func) (preds : Array (List Label)) (loopNodes : Src.NatSet)
    (domCheck? : Option (Src.NatMap Label × FastDom × Label)) (h : Label) (fuel : Nat := 3) :
    Option (Label × VReg × Arg × Bool) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match F.blocks[h]? with
      | none => none
      | some blk =>
          match blk.term with
          | .jump e =>
              if e.args.isEmpty && e.target > h && loopNodes.contains e.target &&
                 (preds[e.target]?.getD []).length == 1 then
                findLoopUpper F preds loopNodes domCheck? e.target fuel'
              else none
          | .br c .w64 a b' t f =>
              let rTrue : Option (Label × VReg × Arg × Bool) :=
                if loopNodes.contains t.target && !loopNodes.contains f.target then
                  match extractLoopUpper c a b' true with
                  | some (iv, lim, isSt) =>
                      if domStrictArgCheck domCheck? lim then some (h, iv, lim, isSt)
                      else if t.args.isEmpty && t.target > h && (preds[t.target]?.getD []).length == 1 then
                        findLoopUpper F preds loopNodes domCheck? t.target fuel'
                      else none
                  | none =>
                      if t.args.isEmpty && t.target > h && (preds[t.target]?.getD []).length == 1 then
                        findLoopUpper F preds loopNodes domCheck? t.target fuel'
                      else none
                else none
              match rTrue with
              | some r => some r
              | none =>
                  if loopNodes.contains f.target && !loopNodes.contains t.target then
                    match extractLoopUpper c a b' false with
                    | some (iv, lim, isSt) =>
                        if domStrictArgCheck domCheck? lim then some (h, iv, lim, isSt)
                        else if f.args.isEmpty && f.target > h && (preds[f.target]?.getD []).length == 1 then
                          findLoopUpper F preds loopNodes domCheck? f.target fuel'
                        else none
                    | none =>
                        if f.args.isEmpty && f.target > h && (preds[f.target]?.getD []).length == 1 then
                          findLoopUpper F preds loopNodes domCheck? f.target fuel'
                        else none
                  else none
          | _ => none

/-- Step a single statement in the forward LSB parity lattice. -/
def stepStmtParity (pm : Src.NatMap Parity) : Stmt → Src.NatMap Parity
  | .assign x r =>
      let pArg : Arg → Parity
        | .imm k => if k &&& 1 == 0 then .even else .odd
        | .v v => pm.getD v .unknown
      let p : Parity := match r with
        | .arg a => pArg a
        | .bin .add .w64 a b | .bin .sub .w64 a b | .bin .xor .w64 a b =>
            (pArg a).xor (pArg b)
        | .bin .mul .w64 a b => (pArg a).mul (pArg b)
        | .bin .or .w64 a b => (pArg a).or (pArg b)
        | .bin .and .w64 a b => (pArg a).and (pArg b)
        | .bin .shl .w64 a (.imm k) =>
            if (k &&& 63) != 0 then .even else pArg a
        | .select _ _ _ _ t f => (pArg t).join (pArg f)
        | .addr m =>
            let pb := match m.base with
              | none => Parity.even
              | some (.v v) => pm.getD v .unknown
              | some .ctx => .unknown
            let pi := match m.index with
              | none => Parity.even
              | some (v, .one) => pm.getD v .unknown
              | some (_, _) => .even
            -- `r + r*1` is `2r`, even whatever `r` is.
            let pbi := match m.base, m.index with
              | some (.v b), some (i, .one) => if b == i then Parity.even else pb.xor pi
              | _, _ => pb.xor pi
            let pd := if dispWordClean m.disp &&& 1 == 0 then Parity.even else .odd
            pbi.xor pd
        | _ => .unknown
      if p == .unknown then pm else pm.insert x p
  | .limb r1 r2 _ => (pm.insert r1 .unknown).insert r2 .unknown
  | .call rs _ _ => rs.foldl (fun m r => m.insert r .unknown) pm
  | .store .. => pm

/-- `stepStmtParity`, where a call to a function whose summary in `oddSums` (its odd parameter
indices) has odd arguments gives odd results. -/
def stepStmtParitySum (oddSums : Array (Option (List Nat))) (pm : Src.NatMap Parity) :
    Stmt → Src.NatMap Parity
  | .call rs g as =>
      let argOdd (i : Nat) : Bool :=
        match as[i]? with
        | some (.imm k) => k &&& 1 == 1
        | some (.v x) => pm.getD x .unknown == .odd
        | none => false
      match oddSums[g]? with
      | some (some idxs) =>
          if idxs.all argOdd then rs.foldl (fun m r => m.insert r .odd) pm
          else stepStmtParity pm (.call rs g as)
      | _ => stepStmtParity pm (.call rs g as)
  | s => stepStmtParity pm s

/-- Forward parity dataflow over `F.rpo`, returning per-block entry parity maps; `oddSums` are
the odd parameter indices of the summarised callees. -/

private def rpoListClean (f : IxCC.Lir.Func) : List IxCC.Lir.Label :=
  let n := f.blocks.size
  if n == 0 then []
  else
    let rec loop (fuel : Nat) (stack : List (IxCC.Lir.Label × List IxCC.Lir.Label))
        (visited : Array Bool) (post : List IxCC.Lir.Label) : List IxCC.Lir.Label :=
      match fuel, stack with
      | 0, _ | _, [] => post
      | fuel + 1, (b, []) :: rest => loop fuel rest visited (b :: post)
      | fuel + 1, (b, s :: ss) :: rest =>
          if s < n && !visited[s]! then
            loop fuel ((s, f.succs s) :: (b, ss) :: rest) (visited.set! s true) post
          else
            loop fuel ((b, ss) :: rest) visited post
    loop (2 * n + f.edgeCount + 1) [(0, f.succs 0)] ((Array.replicate n false).set! 0 true) []

def inferBlockParityMaps (F : Func) (oddSums : Array (Option (List Nat)) := noOddSums) :
    Array (Option (Src.NatMap Parity)) :=
  let n := F.blocks.size
  if n == 0 then #[]
  else
    let order := rpoListClean F
    let pArg (pm : Src.NatMap Parity) : Arg → Parity
      | .imm k => if k &&& 1 == 0 then .even else .odd
      | .v x => pm.getD x .unknown
    let meetMap (a b : Src.NatMap Parity) : Src.NatMap Parity :=
      a.toList.foldl (init := .leaf) fun acc (x, pa) =>
        let p := pa.join (b.getD x .unknown)
        if p == .unknown then acc else acc.insert x p
    let rec upsert (xs : List ((Label × Nat) × Src.NatMap Parity)) (k : Label × Nat)
        (v : Src.NatMap Parity) : List ((Label × Nat) × Src.NatMap Parity) :=
      match xs with
      | [] => [(k, v)]
      | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: upsert rest k v
    let mergeIn : List ((Label × Nat) × Src.NatMap Parity) → Src.NatMap Parity
      | [] => .leaf
      | (_, m) :: rest => rest.foldl (fun acc (_, m') => meetMap acc m') m
    let rec markAndOdd (fuel : Nat) (pm : Src.NatMap Parity)
        (andPairs : Src.NatMap (VReg × VReg)) (x : VReg) : Src.NatMap Parity :=
      match fuel with
      | 0 => pm
      | fuel' + 1 =>
          match andPairs.get? x with
          | some (x1, x2) =>
              let pm1 := (pm.insert x1 ((pm.getD x1 .unknown).meet .odd)).insert x2
                ((pm.getD x2 .unknown).meet .odd)
              markAndOdd fuel' (markAndOdd fuel' pm1 andPairs x1) andPairs x2
          | none => pm
    let refineBr (pm : Src.NatMap Parity) (andPairs : Src.NatMap (VReg × VReg))
        (c : Cond) (w : Width) (a b : Arg) (res : Bool) : Src.NatMap Parity :=
      let applySide (x : VReg) (c' : Cond) (k : Lir.Word) : Src.NatMap Parity :=
        let p := parityFromCondImm w c' k res
        let pm1 := if p == .unknown then pm else pm.insert x ((pm.getD x .unknown).meet p)
        if w == .w64 && k == 1 && ((if res then c' else condNegate c') == .tnz) then
          markAndOdd 8 pm1 andPairs x
        else pm1
      match a, b with
      | .v x, .imm k => applySide x c k
      | .imm k, .v x => applySide x (condSwap c) k
      | _, _ => pm
    let evalBrParity (pm : Src.NatMap Parity) (c : Cond) (w : Width) (a b : Arg) : Option Bool :=
      let checkSide (p : Parity) (c' : Cond) (k : Lir.Word) : Option Bool :=
        if w == .w64 && k == 1 then
          match c', p with
          | .tnz, .odd => some true
          | .tnz, .even => some false
          | .tz, .even => some true
          | .tz, .odd => some false
          | _, _ => none
        else none
      match a, b with
      | .v x, .imm k => checkSide (pm.getD x .unknown) c k
      | .imm k, .v x => checkSide (pm.getD x .unknown) (condSwap c) k
      | _, _ => none
    let initBlocks : Array (Option (Src.NatMap Parity)) := (Array.replicate n none).set! 0 (some .leaf)
    let initEdges : Array (List ((Label × Nat) × Src.NatMap Parity)) := Array.replicate n []
    let pass (bs : Array (Option (Src.NatMap Parity)))
        (es : Array (List ((Label × Nat) × Src.NatMap Parity))) :
        Array (Option (Src.NatMap Parity)) × Array (List ((Label × Nat) × Src.NatMap Parity)) × Bool :=
      order.foldl (init := (bs, es, false)) fun (cur, edges, ch) L =>
        match cur[L]?, F.blocks[L]? with
        | some (some pm0), some blk =>
            let (pm1, andPairs) := blk.body.foldl (init := (pm0, (Src.NatMap.leaf : Src.NatMap (VReg × VReg))))
              fun (pm, ap) s =>
                let ap' := match s with
                  | .assign x (.bin .and .w64 (.v r1) (.v r2)) => ap.insert x (r1, r2)
                  | _ => ap
                (stepStmtParitySum oddSums pm s, ap')
            let outs : List (Nat × Edge × Src.NatMap Parity) := match blk.term with
              | .jump e => [(0, e, pm1)]
              | .br c w a b t f =>
                  match evalBrParity pm1 c w a b with
                  | some true => [(0, t, refineBr pm1 andPairs c w a b true)]
                  | some false => [(1, f, refineBr pm1 andPairs c w a b false)]
                  | none =>
                      [(0, t, refineBr pm1 andPairs c w a b true),
                       (1, f, refineBr pm1 andPairs c w a b false)]
              | .brOvf o x a b ok ovf =>
                  let px := match o with
                    | .addC | .subB => (pArg pm1 a).xor (pArg pm1 b)
                    | .mulOvf => (pArg pm1 a).mul (pArg pm1 b)
                  let pm2 := if px == .unknown then pm1 else pm1.insert x px
                  [(0, ok, pm2), (1, ovf, pm2)]
              | _ => []
            outs.foldl (init := (cur, edges, ch)) fun (cAcc, eAcc, chAcc) (eIdx, e, pmEdge) =>
              match F.blocks[e.target]? with
              | none => (cAcc, eAcc, chAcc)
              | some tBlk =>
                  if e.target < cAcc.size then
                    let pVals := e.args.map (pArg pmEdge)
                    let pmTgt := (tBlk.params.zip pVals).foldl (init := pmEdge) fun m (p, pv) =>
                      if pv == .unknown then m.insert p .unknown else m.insert p pv
                    let esTgt := upsert eAcc[e.target]! (L, eIdx) pmTgt
                    let eAcc' := eAcc.set! e.target esTgt
                    let merged := mergeIn esTgt
                    match cAcc[e.target]! with
                    | none => (cAcc.set! e.target (some merged), eAcc', true)
                    | some old =>
                        if merged.toList == old.toList then (cAcc, eAcc', chAcc)
                        else (cAcc.set! e.target (some merged), eAcc', true)
                  else (cAcc, eAcc, chAcc)
        | _, _ => (cur, edges, ch)
    let rec fix : Nat → Array (Option (Src.NatMap Parity)) →
        Array (List ((Label × Nat) × Src.NatMap Parity)) → Array (Option (Src.NatMap Parity))
      | 0, bs, _ => bs
      | fuel + 1, bs, es =>
          let (bs', es', ch) := pass bs es
          if !ch then bs' else fix fuel bs' es'
    fix (4 * n + 4) initBlocks initEdges

/-- Forward parity dataflow over `F.rpo` to discover inductive LSB parity facts at loop
headers and merge points (e.g., odd tagged `Nat` accumulators and counters), with odd results
after calls to the callees `oddSums` summarises. -/
def inferBlockParities (F : Func) (oddSums : Array (Option (List Nat)) := noOddSums) :
    Array (List PFact) :=
  let n := F.blocks.size
  if n == 0 then #[]
  else
    let finalMaps := inferBlockParityMaps F oddSums
    mapRangeArr n fun b =>
      match finalMaps[b]?, F.blocks[b]? with
      | some (some pm), some blk =>
          blk.params.filterMap fun p =>
            match pm.getD p .unknown with
            | .odd => some { cond := .tnz, width := .w64, lhs := .reg p, rhs := .imm 1, result := true }
            | .even => some { cond := .tz, width := .w64, lhs := .reg p, rhs := .imm 1, result := true }
            | .unknown => none
      | _, _ => []

private def renameV (m : Src.NatMap VReg) (x : VReg) : VReg := m.getD x x

private def renameArg (m : Src.NatMap VReg) : Arg → Arg
  | .v x => .v (renameV m x)
  | .imm w => .imm w

private def renameAddr (m : Src.NatMap VReg) (ad : Addr) : Addr :=
  { ad with
    base := match ad.base with
      | some (.v x) => some (.v (renameV m x))
      | b => b
    index := ad.index.map fun (x, s) => (renameV m x, s) }

private def renameRhs (m : Src.NatMap VReg) : Rhs → Rhs
  | .arg a => .arg (renameArg m a)
  | .bin o w a b => .bin o w (renameArg m a) (renameArg m b)
  | .load w e ad => .load w e (renameAddr m ad)
  | .addr ad => .addr (renameAddr m ad)
  | .select c w a b t f =>
      .select c w (renameArg m a) (renameArg m b) (renameArg m t) (renameArg m f)
  | .test c w a b => .test c w (renameArg m a) (renameArg m b)
  | .bsr64 a => .bsr64 (renameArg m a)

private def renameLimb (m : Src.NatMap VReg) : LimbOp → LimbOp
  | .mulWide64 a b => .mulWide64 (renameArg m a) (renameArg m b)
  | .divWide64 hi lo d => .divWide64 (renameArg m hi) (renameArg m lo) (renameArg m d)
  | .addCarry64 a b c => .addCarry64 (renameArg m a) (renameArg m b) (renameArg m c)
  | .subBorrow64 a b c => .subBorrow64 (renameArg m a) (renameArg m b) (renameArg m c)
  | .mulAddCarry64 a b acc c =>
      .mulAddCarry64 (renameArg m a) (renameArg m b) (renameArg m acc) (renameArg m c)

private def renameStmt (m : Src.NatMap VReg) : Stmt → Stmt
  | .assign x r => .assign (renameV m x) (renameRhs m r)
  | .limb r1 r2 op => .limb (renameV m r1) (renameV m r2) (renameLimb m op)
  | .store w ad a => .store w (renameAddr m ad) (renameArg m a)
  | .call rs f as => .call (rs.map (renameV m)) f (as.map (renameArg m))

private def renameEdge (m : Src.NatMap VReg) (e : Edge) : Edge :=
  { e with args := e.args.map (renameArg m) }

private def renameTerm (m : Src.NatMap VReg) : Term → Term
  | .jump e => .jump (renameEdge m e)
  | .br c w a b t f => .br c w (renameArg m a) (renameArg m b) (renameEdge m t) (renameEdge m f)
  | .brOvf o x a b ok ovf =>
      .brOvf o (renameV m x) (renameArg m a) (renameArg m b) (renameEdge m ok) (renameEdge m ovf)
  | .ret as => .ret (as.map (renameArg m))
  | .tail f as => .tail f (as.map (renameArg m))
  | .fail r => .fail r
  | .trap => .trap

private def blockAllDefs (blk : Block) : List VReg :=
  blk.params ++ blk.body.toList.flatMap (·.defs) ++ blk.term.defs

private def blockAllUses (blk : Block) : List VReg :=
  blk.body.toList.flatMap (·.uses) ++ blk.term.uses ++ blk.term.edgeUses

private def isTrapOrFailEdge (F : Func) (e : Edge) : Bool :=
  isTrapEdge F e || (failEdgeResource? F e).isSome

/-- 2-way preheader BCE loop versioning for one natural loop `h` given precomputed `(doms, preds,
defMap)` and lazily-supplied entry parity maps. Returns `some (F', remap, parityMaps')` iff `F`
was transformed; `none` (with updated `parityMaps'`) otherwise so callers can reuse `(doms, preds,
defMap)` across untouched loop headers without recomputation. -/
private def bceFindGuards (F : Func) (doms : FastDom) (preds : Array (List Label))
    (defMap : Src.NatMap Label) (parityCache : Option (Array (Option (Src.NatMap Parity))))
    (h : Label) (loopNodes : Src.NatSet) (loopList : List Label) :
    List (List Stmt × Cond × Arg × Arg) × VReg × Option (Array (Option (Src.NatMap Parity))) :=
  let n := F.blocks.size
  let domStrictH (x : VReg) : Bool :=
    match defMap.get? x with
    | some db => db != h && doms.dominates db h
    | none => false
  let domStrictHArg : Arg → Bool
    | .imm _ => true
    | .v x => domStrictH x
  -- Step 1: Extract loop induction upper bound `iv < limit` / `iv ≤ limit` from header `h`
  -- (looking past initial fuel/counter exit guards like `fuel == 0`).
  let upper? := findLoopUpper F preds loopNodes (some (defMap, doms, h)) h 3
  let freshStart := nextFreshVReg F
  let (bceGuards, fresh1, parityCache') :
      List (List Stmt × Cond × Arg × Arg) × VReg × Option (Array (Option (Src.NatMap Parity))) :=
    match upper? with
    | none => ([], freshStart, parityCache)
    | some (guardBlk, ivReg, limitArg, isStrict) =>
        -- Map `r ↦ arr` for in-loop `r := load64 [arr + 8]` and `arr ↦ len0` for dominating loads
        let domLenLoad : Src.NatMap VReg :=
          (List.range n).foldl (init := .leaf) fun acc b =>
            if b != h && doms.dominates b h then
              match F.blocks[b]? with
              | some blk =>
                  blk.body.foldl (init := acc) fun m s =>
                    match s with
                    | .assign r (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
                        m.insert arr r
                    | _ => m
              | none => acc
            else acc
        let domTagLen : Src.NatMap VReg :=
          let lenToArr : Src.NatMap VReg :=
            domLenLoad.toList.foldl (init := .leaf) fun m (arr, len0) => m.insert len0 arr
          (List.range n).foldl (init := .leaf) fun acc b =>
            if b != h && doms.dominates b h then
              match F.blocks[b]? with
              | some blk =>
                  let (m1, _) := blk.body.foldl (init := (acc, (Src.NatMap.leaf : Src.NatMap VReg)))
                    fun (m, sm) s =>
                      match s with
                      | .assign r (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
                          if l1 == l2 then
                            match lenToArr.get? l1 with
                            | some arr => (m.insert arr r, sm)
                            | none => (m, sm)
                          else (m, sm)
                      | .assign r (.bin .shl .w64 (.v l1) (.imm 1)) =>
                          (m, sm.insert r l1)
                      | .assign r (.bin .or .w64 (.v sh) (.imm 1))
                      | .assign r (.bin .or .w64 (.imm 1) (.v sh))
                      | .assign r (.bin .add .w64 (.v sh) (.imm 1))
                      | .assign r (.bin .add .w64 (.imm 1) (.v sh)) =>
                          match match sm.get? sh with | some l => lenToArr.get? l | none => none with
                          | some arr => (m.insert arr r, sm)
                          | none => (m, sm)
                      | _ => (m, sm)
                  m1
              | none => acc
            else acc
        let inLoopLenArr : Src.NatMap VReg :=
          loopList.foldl (init := .leaf) fun acc b =>
            match F.blocks[b]? with
            | some blk =>
                blk.body.foldl (init := acc) fun m s =>
                  match s with
                  | .assign r (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
                      if domStrictH arr then m.insert r arr else m
                  | _ => m
            | none => acc
        let inLoopTagArr : Src.NatMap VReg :=
          let m0 := loopList.foldl (init := .leaf) fun acc b =>
            match F.blocks[b]? with
            | some blk =>
                let (m1, _) := blk.body.foldl (init := (acc, (Src.NatMap.leaf : Src.NatMap VReg)))
                  fun (m, sm) s =>
                    match s with
                    | .assign r (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
                        if l1 == l2 then
                          match inLoopLenArr.get? l1 with
                          | some arr => (m.insert r arr, sm)
                          | none => (m, sm)
                        else (m, sm)
                    | .assign r (.bin .shl .w64 (.v l1) (.imm 1)) => (m, sm.insert r l1)
                    | .assign r (.bin .or .w64 (.v sh) (.imm 1))
                    | .assign r (.bin .or .w64 (.imm 1) (.v sh))
                    | .assign r (.bin .add .w64 (.v sh) (.imm 1))
                    | .assign r (.bin .add .w64 (.imm 1) (.v sh)) =>
                        match match sm.get? sh with | some l => inLoopLenArr.get? l | none => none with
                        | some arr => (m.insert r arr, sm)
                        | none => (m, sm)
                    | _ => (m, sm)
                m1
            | none => acc
          -- Also map dominating `tagLen0` registers back to their `arr`
          let m1 := domTagLen.toList.foldl (init := m0) fun m (arr, tl) => m.insert tl arr
          -- Propagate across 1-hop block parameter merges inside the loop
          loopList.foldl (init := m1) fun acc b =>
            match F.blocks[b]? with
            | none => acc
            | some blk =>
                blk.term.edges.foldl (init := acc) fun m e =>
                  if loopNodes.contains e.target && e.target != h then
                    match F.blocks[e.target]? with
                    | some tb =>
                        (tb.params.zip e.args).foldl (init := m) fun m' (p, a) =>
                          match a with
                          | .v r => match m'.get? r with | some arr => m'.insert p arr | none => m'
                          | _ => m'
                    | none => m
                  else m
        -- Map `r` defined inside the loop as `r := ivReg >>> 1` or `r := ivReg + 2`
        let (ivShr1, ivPlus2) : Src.NatSet × Src.NatSet :=
          loopList.foldl (init := (.leaf, .leaf)) fun (s1, s2) b =>
            match F.blocks[b]? with
            | some blk =>
                blk.body.foldl (init := (s1, s2)) fun (a1, a2) st =>
                  match st with
                  | .assign r (.bin .shr .w64 (.v x) (.imm 1)) =>
                      (if x == ivReg then a1.insert r else a1, a2)
                  | .assign r (.bin .add .w64 (.v x) (.imm 2))
                  | .assign r (.bin .add .w64 (.imm 2) (.v x)) =>
                      (a1, if x == ivReg then a2.insert r else a2)
                  | _ => (a1, a2)
            | none => (s1, s2)
        let hasScaledStore : Bool :=
          loopList.any fun b =>
            match F.blocks[b]? with
            | some blk =>
                blk.body.any fun
                  | .store _ m _ => m.disp ≥ 24 && m.index.isSome
                  | _ => false
            | none => false
        -- Step 2: Find bounds checks `(guardLen, mode, need258)` in the loop:
        -- mode 0 = raw/tag `iv < guardLen`, mode 1 = tagged `iv >>> 1 < guardLen`,
        -- mode 2 = strict offset `iv + 2 < guardLen` (requires `limit + 1 < guardLen` + `limit < 2^58`).
        let rawTrapCands : List (Arg × Nat × Bool) :=
          loopList.filterMap fun b =>
            match F.blocks[b]? with
            | none => none
            | some blk =>
                match extractTrapBound F blk.term with
                | none => none
                | some (idxArg, lenArg, _) =>
                    let mode? : Option Nat :=
                      if idxArg == .v ivReg then some 0
                      else match idxArg with
                        | .v r => if ivShr1.contains r then some 1 else none
                        | _ => none
                    match mode? with
                    | none => none
                    | some mode =>
                        if domStrictHArg lenArg then
                          some (lenArg, mode, false)
                        else match lenArg with
                        | .v lr =>
                            match match inLoopLenArr.get? lr with | some a => domLenLoad.get? a | none => none with
                            | some len0 => some (.v len0, mode, true)
                            | none => none
                        | _ => none
        let rawDiamondCands : List (Arg × Nat × Bool) :=
          loopList.filterMap fun b =>
            if b == guardBlk then none
            else match F.blocks[b]? with
            | none => none
            | some blk =>
                match blk.term with
                | .br c .w64 a b' t f =>
                    if loopNodes.contains t.target && loopNodes.contains f.target then
                      let matchPair? : Option (Nat × VReg) :=
                        match a with
                        | .v va =>
                            match b' with
                            | .v vb =>
                                let checkXY (x tr : VReg) : Option (Nat × VReg) :=
                                  if x == ivReg then some (0, tr)
                                  else if isStrict && ivPlus2.contains x then some (2, tr)
                                  else none
                                if c == .ult || c == .uge then checkXY va vb
                                else if c == .ugt || c == .ule then checkXY vb va
                                else none
                            | _ => none
                        | _ => none
                      match matchPair? with
                      | some (mode, tr) =>
                          match match inLoopTagArr.get? tr with | some a => domTagLen.get? a | none => none with
                          | some tag0 => some (.v tag0, mode, true)
                          | none => none
                      | none => none
                    else none
                | _ => none
        let rawCands := rawTrapCands ++ rawDiamondCands
        let hasTaggedStrict := isStrict && rawCands.any (fun p => p.2.1 == 1)
        let limitIsEvenImm := match limitArg with | .imm k => k &&& 1 == 0 | .v _ => false
        let (taggedParityOk, pCache1) : Bool × Option (Array (Option (Src.NatMap Parity))) :=
          if !hasTaggedStrict || limitIsEvenImm then (true, parityCache)
          else
            let pms := match parityCache with
              | some cached => cached
              | none => inferBlockParityMaps F
            let gBody := (F.blocks[guardBlk]?.map (·.body)).getD #[]
            let ok := match pms[guardBlk]? with
              | some (some pm0) =>
                  let pm := gBody.foldl stepStmtParity pm0
                  pm.getD ivReg .unknown == .odd ||
                  (match limitArg with
                   | .v lr => pm.getD lr .unknown == .even
                   | .imm _ => false)
              | _ => false
            (ok, some pms)
        -- Only keep tagged strict candidates when `iv` is proven odd or `limit` even
        -- (matching `Check.ultTrans` so the fast copy genuinely folds the bounds check).
        let rec dedupBceCands (seen : List (Arg × Nat × Bool)) : List (Arg × Nat × Bool) → List (Arg × Nat × Bool)
          | [] => []
          | x :: xs => if seen.contains x then dedupBceCands seen xs else x :: dedupBceCands (x :: seen) xs
        let cands := (dedupBceCands [] (rawCands.filter fun (_, mode, _) => mode != 1 || taggedParityOk)).take 2
        if cands.isEmpty then ([], freshStart, pCache1)
        else
          let limitLt258 : Bool :=
            match limitArg with
            | .imm k => k.toNat < 2 ^ 58
            | .v _ => false
          let need258 := (!limitLt258) && (cands.any (·.2.2) || hasScaledStore)
          let (guardsRev, fr1) := cands.foldl
            (init := (([] : List (List Stmt × Cond × Arg × Arg)), freshStart))
            fun (gs, fr) (guardLen, mode, _) =>
              if mode == 0 then
                if isStrict && limitArg == guardLen then (gs, fr)
                else (([], if isStrict then .ule else .ult, limitArg, guardLen) :: gs, fr)
              else if mode == 1 then
                let limRaw := fr
                let st := Stmt.assign limRaw (.bin .shr .w64 limitArg (.imm 1))
                (([st], if isStrict then .ule else .ult, .v limRaw, guardLen) :: gs, fr + 1)
              else
                let limP1 := fr
                let st := Stmt.assign limP1 (.bin .add .w64 limitArg (.imm 1))
                (([st], .ult, .v limP1, guardLen) :: gs, fr + 1)
          let guards0 := guardsRev.reverse
          let gsFinal :=
            if need258 && guards0.length < 3 then
              guards0 ++ [([], .ult, limitArg, .imm (UInt64.ofNat (2 ^ 58)))]
            else guards0.take 3
          (gsFinal, fr1, pCache1)
  (bceGuards, fresh1, parityCache')

private def bceEmitVersioned (F2 : Func) (ph h2 ex2 : Label) (phBlk : Block) (eToH : Edge)
    (guards : List (List Stmt × Cond × Arg × Arg)) (fresh1 : VReg)
    (loopList2 : List Label) (loopDefs outsideUses : List VReg) (addExitParams : Bool)
    (remap1 : List (Label × Nat)) (parityCache' : Option (Array (Option (Src.NatMap Parity)))) :
    Option (Func × List (Label × Nat)) × Option (Array (Option (Src.NatMap Parity))) :=
  -- Step 5: Insert guard chain + orig hops at `cut = ph + 1` (delta = 2*k - 1)
  let k := guards.length
  let delta := 2 * k - 1
  let cut := ph + 1
  let shift (l : Label) : Label := if l ≥ cut then l + delta else l
  let n2 := F2.blocks.size
  let nShifted := n2 + delta
  let hOrig := shift h2
  let exShifted := shift ex2
  let loopList3 := loopList2.map shift
  let loopSet3 := Src.NatSet.ofList loopList3
  let eToHOrig := shiftEdgeTargets cut delta eToH
  let hopFastIdx := nShifted
  let fastBase := nShifted + 1
  let fastLabelMap : Src.NatMap Label :=
    loopList3.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (fastBase + i)
  let hFast := fastLabelMap.getD hOrig fastBase
  let eToHFast : Edge := { eToHOrig with target := hFast }
  -- Allocate fresh VRegs for fast loop clone + exit live-out params
  let fr0 := max fresh1 (nextFreshVReg F2)
  let (renameMap, fr1) := loopDefs.foldl (init := (.leaf, fr0)) fun (m, fr) v =>
    (m.insert v fr, fr + 1)
  let (exitParams, outSub, _) :=
    if addExitParams then
      outsideUses.foldl
        (init := ([], (.leaf : Src.NatMap Arg), fr1)) fun (ps, sub, fr) v =>
          (ps ++ [fr], sub.insert v (.v fr), fr + 1)
    else ([], .leaf, fr1)
  -- First build shifted base array with `ph` + `2*k - 1` guard/hopOrig blocks inserted
  let gLabel (i : Nat) : Label := if i == 0 then ph else cut + i - 1
  let hopOrigLabel (i : Nat) : Label := cut + (k - 1) + i
  let mkGuardBlock (i : Nat) (baseBody : Array Stmt) (baseParams : List VReg)
      (baseCold : Bool) : Block :=
    let (gStmts, gc, ga, gb) := guards[i]!
    let trueTgt := if i + 1 < k then gLabel (i + 1) else hopFastIdx
    let falseTgt := hopOrigLabel i
    { params := baseParams
      body := baseBody ++ gStmts.toArray
      term := .br gc .w64 ga gb { target := trueTgt, args := [] } { target := falseTgt, args := [] }
      cold := baseCold }
  let phNewBlk := mkGuardBlock 0 phBlk.body phBlk.params phBlk.cold
  let extraGuards : List Block :=
    (List.range (k - 1)).map fun j => mkGuardBlock (j + 1) #[] [] phBlk.cold
  let origHops : List Block :=
    (List.range k).map fun _ =>
      { params := [], body := #[], term := .jump eToHOrig, cold := true }
  let shiftBlk (oldIdx : Label) (blk : Block) : Block :=
    let newIdx := shift oldIdx
    let blk1 := { blk with term := shiftTermTargets cut delta blk.term }
    if addExitParams && !loopSet3.contains newIdx then
      let blk2 := substBlock outSub blk1
      if newIdx == exShifted then
        { blk2 with params := blk2.params ++ exitParams }
      else blk2
    else blk1
  let before := (List.range cut).filterMap fun i =>
    if i == ph then some phNewBlk
    else (F2.blocks[i]?).map (shiftBlk i)
  let after := (List.range (n2 - cut)).filterMap fun d =>
    let i := cut + d
    (F2.blocks[i]?).map (shiftBlk i)
  let baseBlocks : Array Block :=
    (before ++ extraGuards ++ origHops ++ after).toArray
  -- Append `hopFast`, then `fastBlocks`, then any needed exit trampolines / terminal clones
  let hopFastBlk : Block :=
    { params := [], body := #[], term := .jump eToHFast, cold := phBlk.cold }
  let origExtraArgs : List Arg := listMapArgV outsideUses
  let fastExtraArgs : List Arg := outsideUses.map fun v => .v (renameV renameMap v)
  let nextAuxStart := fastBase + loopList3.length
  -- Rewrite exit edges on both `orig` loop blocks (inside `baseBlocks`) and `fast` loop blocks
  let rewriteEdges (isFast : Bool) (bsAcc : Array Block) (auxAcc : List Block)
      (term : Term) : Term × List Block :=
    let edges := term.edges
    let isMultiSucc := edges.length > 1
    let (edgesRev, aux') := edges.foldl (init := ([], auxAcc)) fun (es, aux) e =>
      let tgt := e.target
      if loopSet3.contains tgt then
        let tgt' := if isFast then fastLabelMap.getD tgt tgt else tgt
        ({ e with target := tgt' } :: es, aux)
      else
        -- Exit edge!
        let eAdj :=
          if addExitParams && tgt == exShifted then
            { e with args := e.args ++ (if isFast then fastExtraArgs else origExtraArgs) }
          else e
        let isCloneableTerm := match bsAcc[tgt]? with
          | some tb =>
              e.args.isEmpty && tb.params.isEmpty && tb.body.isEmpty &&
              (match tb.term with | .trap | .fail _ | .ret _ | .tail _ _ => true | _ => false)
          | none => false
        if isCloneableTerm then
          if isFast then
            let newTgt := nextAuxStart + aux.length
            let tb := bsAcc[tgt]!
            let cloneBlk : Block :=
              { params := [], body := #[], term := renameTerm renameMap tb.term, cold := tb.cold }
            ({ target := newTgt, args := [] } :: es, aux ++ [cloneBlk])
          else (eAdj :: es, aux)
        else if isMultiSucc then
          let hopTgt := nextAuxStart + aux.length
          let hopBlk : Block := { params := [], body := #[], term := .jump eAdj, cold := !isFast }
          ({ target := hopTgt, args := [] } :: es, aux ++ [hopBlk])
        else (eAdj :: es, aux)
    (term.setEdges edgesRev.reverse, aux')
  -- First rewrite orig loop blocks' exit edges
  let (baseBlocks2, aux1) := loopList3.foldl (init := (baseBlocks, ([] : List Block)))
    fun (bs, aux) b =>
      let blk := bs[b]!
      let (t', aux') := rewriteEdges false bs aux blk.term
      (bs.set! b { blk with term := t' }, aux')
  -- Build fast loop blocks (renamed + edges rewritten)
  let (fastBlksRev, aux2) := loopList3.foldl (init := (([] : List Block), aux1))
    fun (fAcc, aux) b =>
      let blk := baseBlocks[b]!
      let rBlk : Block :=
        { params := blk.params.map (renameV renameMap)
          body := blk.body.map (renameStmt renameMap)
          term := renameTerm renameMap blk.term
          cold := blk.cold }
      let (t', aux') := rewriteEdges true baseBlocks2 aux rBlk.term
      ({ rBlk with term := t' } :: fAcc, aux')
  let allBlocks := baseBlocks2 ++ #[hopFastBlk] ++ fastBlksRev.reverse.toArray ++ aux2.toArray
  let remap2 : List (Label × Nat) := remap1 ++ [(cut, delta)]
  (some ({ F2 with blocks := allBlocks }, remap2), parityCache')


private def bceVersionLoopWith (F : Func) (doms : FastDom)
    (preds : Array (List Label)) (defMap : Src.NatMap Label)
    (parityCache : Option (Array (Option (Src.NatMap Parity)))) (h : Label) :
    Option (Func × List (Label × Nat)) × Option (Array (Option (Src.NatMap Parity))) :=
  let n := F.blocks.size
  if h == 0 || h ≥ n then (none, parityCache)
  else
    let backSrcs := (preds[h]!).filter fun b => doms.dominates h b
    if backSrcs.isEmpty then (none, parityCache)
    else
      let loopNodes := naturalLoopNodes n preds h backSrcs
      let loopList := sortNat (listMapFst loopNodes.toList)
      let outsidePreds := (preds[h]!).filter fun p => !loopNodes.contains p
      let hasCall := loopList.any fun b =>
        match F.blocks[b]? with
        | some blk => bodyHasCall blk.body
        | none => false
      if outsidePreds.isEmpty || loopList.length > 20 || hasCall || !loopList.all (h ≤ ·) then
        (none, parityCache)
      else
        let hdr := F.blocks[h]!
        if hdr.cold then (none, parityCache)
        else
        let (bceGuards, fresh1, parityCache') := bceFindGuards F doms preds defMap parityCache h loopNodes loopList
        let guards := bceGuards
        if guards.isEmpty then (none, parityCache')
        else
                  -- Step 3: Check SSA live-out dominance safety
                  let loopDefs := (loopList.flatMap fun b =>
                    match F.blocks[b]? with | some blk => blockAllDefs blk | none => []) |> dedupNatFirst
                  let loopDefSet := Src.NatSet.ofList loopDefs
                  let outsideUses := ((List.range n).flatMap fun u =>
                    if loopNodes.contains u then []
                    else match F.blocks[u]? with
                      | some blk => (blockAllUses blk).filter loopDefSet.contains
                      | none => []) |> dedupNatFirst
                  let nonTrapExits := (loopList.flatMap fun b =>
                    match F.blocks[b]? with
                    | some blk =>
                        blk.term.edges.filterMap fun e =>
                          if !loopNodes.contains e.target && !isTrapOrFailEdge F e then some e.target
                          else none
                    | none => []) |> dedupNatFirst
                  let nonTrapSet := Src.NatSet.ofList nonTrapExits
                  let cloneAllExits : Bool :=
                    !nonTrapExits.isEmpty &&
                    nonTrapExits.all (fun ex =>
                      (preds[ex]!).all loopNodes.contains &&
                      match F.blocks[ex]? with
                      | some exBlk =>
                          exBlk.params.isEmpty && exBlk.body.isEmpty &&
                          match exBlk.term with | .ret _ | .tail _ _ => true | _ => false
                      | none => false) &&
                    !((List.range n).any fun u =>
                      !nonTrapSet.contains u && !loopNodes.contains u &&
                      match F.blocks[u]? with
                      | some blk => (blockAllUses blk).any loopDefSet.contains
                      | none => false)
                  let exitTarget? : Option Label :=
                    if outsideUses.isEmpty || cloneAllExits then some 0 -- unused placeholder
                    else match nonTrapExits with
                      | [ex] => if (preds[ex]!).all loopNodes.contains then some ex else none
                      | _ => none
                  let addExitParams : Bool := !outsideUses.isEmpty && !cloneAllExits
                  match exitTarget? with
                  | none => (none, parityCache')
                  | some exRaw =>
                      -- Step 4: Ensure a dedicated preheader `ph` with `.jump h`
                      let uniqueOutside := dedupNatFirst outsidePreds
                      let dedicatedPh? : Option Label :=
                        match uniqueOutside with
                        | [ph] =>
                            match F.blocks[ph]? with
                            | some phBlk =>
                                match phBlk.term with
                                | .jump e => if e.target == h && ph < h then some ph else none
                                | _ => none
                            | none => none
                        | _ => none
                      let (F2, ph, h2, _loopNodes2, loopList2, ex2, remap1) :=
                        match dedicatedPh? with
                        | some ph => (F, ph, h, loopNodes, loopList, exRaw, ([] : List (Label × Nat)))
                        | none =>
                            let (Fins, phNew) := insertPreheader F h loopNodes
                            let rm : List (Label × Nat) := [(h, 1)]
                            let sl := applyShiftsList rm loopList
                            (Fins, phNew, h + 1, Src.NatSet.ofList sl, sl, applyShifts rm exRaw, rm)
                      let phBlk := F2.blocks[ph]!
                      let eToH? : Option Edge := match phBlk.term with | .jump e => some e | _ => none
                      match eToH? with
                      | none => (none, parityCache')
                      | some eToH =>
                          bceEmitVersioned F2 ph h2 ex2 phBlk eToH guards fresh1 loopList2 loopDefs outsideUses addExitParams remap1 parityCache'

/-- 2-way preheader BCE loop versioning for one natural loop `h`:
when `h` has an unsigned loop upper bound `iv < limit` (or `iv ≤ limit`) with loop-invariant
`limit` and the call-free loop body (`≤ 20` blocks) performs `.trap` bounds checks on `iv`
(or tagged `iv >>> 1` when `iv` is odd or `limit` even) against a loop-invariant array length
`len` (or `[arr + 8]` previously loaded into dominating `len0`), versions the loop into a fast
copy (guarded by `limit ≤ len` and, when scaled stores exist, `limit < 2^58`) and the original
slow copy. Validated fail-closed by `Lir.Opt.check` (no speculative loads or traps). -/
def bceVersionLoop (F : Func) (h : Label) : Func × List (Label × Nat) :=
  match (bceVersionLoopWith F (FastDom.ofFunc F) F.preds (defBlockMap F) none h).1 with
  | some res => res
  | none => (F, [])

/-- Run preheader BCE loop versioning across all natural loops of `F` (innermost first),
reusing `(doms, preds, defMap, parityMaps)` across loop headers that are not transformed. -/
def bceVersionLoops (F : Func) : Func :=
  let n := F.blocks.size
  if n ≤ 1 then F
  else
      let doms0 := FastDom.ofFunc F
      let preds0 := F.preds
      let headers := ((List.range n).filter fun h =>
        h > 0 && (preds0[h]!).any fun b => doms0.dominates h b).reverse
      if headers.isEmpty then F
      else
        let defMap0 := defBlockMap F
        let rec go : Nat → List Label → Func →
            FastDom → Array (List Label) → Src.NatMap Label →
            Option (Array (Option (Src.NatMap Parity))) → Func
          | 0, _, cur, _, _, _, _ => cur
          | _, [], cur, _, _, _, _ => cur
          | fuel + 1, h :: rest, cur, doms, preds, defMap, pCache =>
              match bceVersionLoopWith cur doms preds defMap pCache h with
              | (some (cur', remap), _) =>
                  let rest' := applyShiftsList remap rest
                  if rest'.isEmpty then cur'
                  else go fuel rest' cur' (FastDom.ofFunc cur') cur'.preds (defBlockMap cur') none
              | (none, pCache') =>
                  go fuel rest cur doms preds defMap pCache'
        go (headers.length + 1) headers F doms0 preds0 defMap0 none

/-- Extract `(k, lenReg, okEdge)` from a constant-index trap bounds check (`k < len` on `okEdge`,
`k < 2^62`, `okEdge.args.isEmpty`). -/
private def extractConstTrapBound (F : Func) (t : Term) : Option (Lir.Word × VReg × Edge) :=
  match extractTrapBound F t with
  | some (.imm k, .v lenReg, okEdge) =>
      if k.toNat < 2 ^ 62 && okEdge.args.isEmpty then some (k, lenReg, okEdge) else none
  | _ => none

/-- Blocks reachable from entry block `0` without traversing `cold` blocks. -/
private def hotReachable (F : Func) : Src.NatSet :=
  let n := F.blocks.size
  let rec go : Nat → List Label → Src.NatSet → Src.NatSet
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, b :: work, seen =>
        if b ≥ n || seen.contains b then go fuel work seen
        else match F.blocks[b]? with
        | none => go fuel work seen
        | some blk =>
            if blk.cold then go fuel work seen
            else go fuel ((listMapEdgeTarget blk.term.edges) ++ work) (seen.insert b)
  go (n * 4 + 1) [0] .leaf

/-- Perform one straight-line constant-index `len ≥ K` 2-way BCE versioning on `F`, returning
`some F'` when a call-free chain with `≥ 3` constant-index bounds checks on the same `len`
(and `maxK > k0`) is hoisted. Validated fail-closed by `Lir.Opt.check` via `checkBrSplitArm`. -/
private def hoistConstBceOnce (F : Func) : Option Func :=
  let n := F.blocks.size
  if n ≤ 2 then none
  else
    let preds := F.preds
    let hotReach := hotReachable F
    -- Walk a straight-line chain starting at `start` collecting `(blkLabel, boundK?, okNext?)`
    let rec walkChain : Nat → Label → Label → VReg → List (Label × Option (Lir.Word × Edge)) →
        List (Label × Option (Lir.Word × Edge))
      | 0, _, _, _, acc => acc.reverse
      | fuel + 1, prev, b, lenReg, acc =>
          if b ≤ prev || b ≥ n || (preds[b]!).length != 1 then acc.reverse
          else match F.blocks[b]? with
          | none => acc.reverse
          | some blk =>
              let hasCall := bodyHasCall blk.body
              if !blk.params.isEmpty || hasCall then acc.reverse
              else match extractConstTrapBound F blk.term with
              | some (k, lr, okE) =>
                  if lr == lenReg then
                    walkChain fuel b okE.target lenReg ((b, some (k, okE)) :: acc)
                  else acc.reverse
              | none =>
                  match blk.term with
                  | .jump e =>
                      if e.args.isEmpty && e.target > b then
                        walkChain fuel b e.target lenReg ((b, none) :: acc)
                      else acc.reverse
                  | _ => acc.reverse
    -- Drop trailing non-check jump blocks so the chain ends right on the last bounds check
    let rec trimTail : List (Label × Option (Lir.Word × Edge)) → List (Label × Option (Lir.Word × Edge))
      | [] => []
      | (b, some info) :: rest =>
          match trimTail rest with
          | [] => [(b, some info)]
          | rest' => (b, some info) :: rest'
      | (b, none) :: rest =>
          match trimTail rest with
          | [] => []
          | rest' => (b, none) :: rest'
    (List.range n).findSome? fun L0 =>
      if !hotReach.contains L0 then none
      else match F.blocks[L0]? with
      | none => none
      | some blk0 =>
          match extractConstTrapBound F blk0.term with
          | none => none
          | some (k0, lenReg, ok1) =>
              let rawChain := walkChain 64 L0 ok1.target lenReg []
              let chain := trimTail rawChain
              let ks : List Lir.Word := k0 :: chain.filterMap fun p => p.2.map Prod.fst
              let maxK : Lir.Word := ks.foldl (fun a b => if b.toNat > a.toNat then b else a) k0
              if ks.length < 3 || maxK.toNat ≤ k0.toNat || maxK.toNat + 1 ≥ 2 ^ 63 then none
              else match chain.getLast? with
              | some (bLast, some (_, lastOk)) =>
                  let postChain := lastOk.target
                  let chainLabels := (listMapFst chain)
                  let chainSet := Src.NatSet.ofList chainLabels
                  if chainSet.contains postChain || postChain == L0 then none
                  else
                    let chainDefs := (chainLabels.flatMap fun b =>
                      match F.blocks[b]? with | some blk => blockAllDefs blk | none => []) |> dedupNatFirst
                    let chainDefSet := Src.NatSet.ofList chainDefs
                    let outsideUses := ((List.range n).flatMap fun u =>
                      if chainSet.contains u then []
                      else match F.blocks[u]? with
                        | some blk => (blockAllUses blk).filter chainDefSet.contains
                        | none => []) |> dedupNatFirst
                    if !outsideUses.isEmpty && (preds[postChain]!).length != 1 then none
                    else
                      -- Build versioned blocks:
                      -- L0 -> br .uge len (maxK + 1) fastStart origRelay
                      -- origRelay (at n): original L0.term
                      -- origExitHop (at n + 1): jump postChain (with orig outsideUses)
                      -- fastBlocks (at n + 2 ..): cloned chain with all `k_i < len` checks folded to `.jump`!
                      let guardK := UInt64.ofNat (maxK.toNat + 1)
                      let origRelayIdx := n
                      let origExitHopIdx := n + 1
                      let fastStart := n + 2
                      let fastMap : Src.NatMap Label :=
                        chainLabels.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (fastStart + i)
                      let fr0 := nextFreshVReg F
                      let (renameMap, fr1) := chainDefs.foldl (init := (.leaf, fr0)) fun (m, fr) v =>
                        (m.insert v fr, fr + 1)
                      let (exitParams, outSub, _) := outsideUses.foldl
                        (init := ([], (.leaf : Src.NatMap Arg), fr1)) fun (ps, sub, fr) v =>
                          (ps ++ [fr], sub.insert v (.v fr), fr + 1)
                      let origPostArgs := lastOk.args ++ listMapArgV outsideUses
                      let fastPostArgs := lastOk.args.map (renameArg renameMap) ++
                        outsideUses.map fun v => .v (renameV renameMap v)
                      let origRelayBlk : Block :=
                        { params := [], body := #[], term := blk0.term, cold := true }
                      let origExitHopBlk : Block :=
                        { params := [], body := #[], term := .jump { target := postChain, args := origPostArgs }, cold := true }
                      let replaceEdgeTgt (t : Term) (oldTgt newTgt : Label) : Term :=
                        t.setEdges (t.edges.map fun e => if e.target == oldTgt then { target := newTgt, args := [] } else e)
                      let bs1 : Array Block := mapRangeArr n fun i =>
                        let blk := F.blocks[i]!
                        let blk1 :=
                          if !outsideUses.isEmpty && !chainSet.contains i then
                            let bSub := substBlock outSub blk
                            if i == postChain then { bSub with params := bSub.params ++ exitParams } else bSub
                          else blk
                        if i == L0 then
                          { blk1 with
                            term := .br .uge .w64 (.v lenReg) (.imm guardK)
                              { target := fastStart, args := [] } { target := origRelayIdx, args := [] } }
                        else if i == bLast then
                          { blk1 with term := replaceEdgeTgt blk1.term postChain origExitHopIdx }
                        else blk1
                      let fastBlks : List Block := chain.map fun (b, checkInfo?) =>
                        let blk := F.blocks[b]!
                        let body' := blk.body.map (renameStmt renameMap)
                        let term' : Term :=
                          match checkInfo? with
                          | some (_, okE) =>
                              if b == bLast then
                                .jump { target := postChain, args := fastPostArgs }
                              else
                                .jump { target := fastMap.getD okE.target okE.target, args := [] }
                          | none =>
                              match blk.term with
                              | .jump e => .jump { target := fastMap.getD e.target e.target, args := [] }
                              | t => renameTerm renameMap t
                        { params := [], body := body', term := term', cold := blk.cold }
                      some { F with blocks := bs1 ++ #[origRelayBlk, origExitHopBlk] ++ fastBlks.toArray }
              | _ => none

/-- Iteratively hoist straight-line constant-index `len ≥ K` bounds-check chains (up to 8 chains). -/
def hoistConstBceFunc (F : Func) : Func :=
  let rec go : Nat → Func → Func
    | 0, cur => cur
    | fuel + 1, cur =>
        match hoistConstBceOnce cur with
        | some cur' => go fuel cur'
        | none => cur
  go 8 F

/-- Extract `(arr, evenEdge)` from a 64-bit pointer-tag test `br .tnz/.tz arr, 1`. -/
private def extractArrTagCheck : Term → Option (VReg × Edge)
  | .br .tnz .w64 (.v arr) (.imm 1) _ f => some (arr, f)
  | .br .tnz .w64 (.imm 1) (.v arr) _ f => some (arr, f)
  | .br .tz .w64 (.v arr) (.imm 1) t _ => some (arr, t)
  | .br .tz .w64 (.imm 1) (.v arr) t _ => some (arr, t)
  | _ => none

/-- Peel 1 iteration of one call-free natural loop `h` that performs a loop-invariant pointer-tag
check `br tnz/tz arr, 1` and `load.64 [arr + 8]` inside the loop (with no dominating length load
outside `h` yet). Guards `tz arr, 1` (and `limit < 2^58` when scaled stores exist) in the
preheader, runs 1 peeled iteration (`h_peel`, placed after `h_even` so backedges charge the clock)
to non-speculatively load `[arr + 8]`, and routes `bLoad`-dominated backedges into `h_even` where
`load.64 [arr + 8]` and `2*len + 1` strictly dominate the loop for LICM/CSE/BCE. -/
private def peelArrayEmit (F2 : Func) (n : Nat) (doms : FastDom)
    (loopNodes : Src.NatSet) (ph h2 : Label) (phBlk : Block) (eToH : Edge)
    (arr : VReg) (guards : List (Cond × Arg × Arg))
    (loopList2 peelList2 hotBackList2 : List Label) (loopDefs : List VReg)
    (exitSpecs : List (Label × List VReg)) (rmShift : List (Label × Nat)) : Option Func :=
  let k := guards.length
  let delta := 2 * k - 1
  let cut := ph + 1
  let shift (l : Label) : Label := if l ≥ cut then l + delta else l
  let n2 := F2.blocks.size
  let nShifted := n2 + delta
  let hOrig := shift h2
  let loopList3 := loopList2.map shift
  let loopSet3 := Src.NatSet.ofList loopList3
  let peelList3 := peelList2.map shift
  let hotBackSet3 := Src.NatSet.ofList (hotBackList2.map shift)
  let eToHOrig := shiftEdgeTargets cut delta eToH
  -- Layout:
  -- [0 .. nShifted - 1]: shifted orig blocks with preheader guard chain
  -- [evenBase .. evenBase + peelK - 1]: `h_even` loop copy
  -- [hopPeelIdx]: `.jump { eToHOrig with target := peelBase }`
  -- [peelBase .. peelBase + peelK - 1]: `h_peel` 1-iter peel (backedges < peelBase!)
  -- [nextAuxStart ..]: cloned leaf exits + exit trampolines
  let peelK := peelList3.length
  let evenBase := nShifted
  let hopPeelIdx := evenBase + peelK
  let peelBase := hopPeelIdx + 1
  let nextAuxStart := peelBase + peelK
  let evenMap : Src.NatMap Label :=
    peelList3.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (evenBase + i)
  let peelMap : Src.NatMap Label :=
    peelList3.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (peelBase + i)
  let hEven := evenMap.getD hOrig evenBase
  let hPeel := peelMap.getD hOrig peelBase
  let eToHPeel : Edge := { eToHOrig with target := hPeel }
  -- Fresh VRegs for `h_even`, `h_peel`, and optional per-exit `exitParams`
  let fr0 := nextFreshVReg F2
  let (renameEven, fr1) := loopDefs.foldl (init := (.leaf, fr0)) fun (m, fr) v =>
    (m.insert v fr, fr + 1)
  let (renamePeel, fr2) := loopDefs.foldl (init := (.leaf, fr1)) fun (m, fr) v =>
    (m.insert v fr, fr + 1)
  let rec buildExMaps (specs : List (Label × List VReg))
      (pm : Src.NatMap (List VReg)) (um : Src.NatMap (List VReg))
      (dm : Src.NatMap (Src.NatMap Arg)) (fr : VReg) :
      Src.NatMap (List VReg) × Src.NatMap (List VReg) × Src.NatMap (Src.NatMap Arg) × VReg :=
    match specs with
    | [] => (pm, um, dm, fr)
    | (exOrig, us) :: rest =>
        let (ps, sub, fr') := us.foldl
          (init := ([], (.leaf : Src.NatMap Arg), fr)) fun (pAcc, sAcc, frC) v =>
            (pAcc ++ [frC], sAcc.insert v (.v frC), frC + 1)
        let exSh := shift (applyShifts rmShift exOrig)
        let dm' := (List.range n).foldl (init := dm) fun acc u =>
          if !loopNodes.contains u && doms.dominates exOrig u then
            acc.insert (shift (applyShifts rmShift u)) sub
          else acc
        buildExMaps rest (pm.insert exSh ps) (um.insert exSh us) dm' fr'
  let (exParamsMap, exUsesMap, domSubMap, _) := buildExMaps exitSpecs .leaf .leaf .leaf fr2
  let gLabel (i : Nat) : Label := if i == 0 then ph else cut + i - 1
  let hopOrigLabel (i : Nat) : Label := cut + (k - 1) + i
  let mkGuardBlock (i : Nat) (baseBody : Array Stmt) (baseParams : List VReg)
      (baseCold : Bool) : Block :=
    let (gc, ga, gb) := guards[i]!
    let trueTgt := if i + 1 < k then gLabel (i + 1) else hopPeelIdx
    let falseTgt := hopOrigLabel i
    { params := baseParams
      body := baseBody
      term := .br gc .w64 ga gb { target := trueTgt, args := [] } { target := falseTgt, args := [] }
      cold := baseCold }
  let phNewBlk := mkGuardBlock 0 phBlk.body phBlk.params phBlk.cold
  let extraGuards : List Block :=
    (List.range (k - 1)).map fun j => mkGuardBlock (j + 1) #[] [] phBlk.cold
  let origHops : List Block :=
    (List.range k).map fun _ =>
      { params := [], body := #[], term := .jump eToHOrig, cold := true }
  let shiftBlk (oldIdx : Label) (blk : Block) : Block :=
    let newIdx := shift oldIdx
    let blk1 := { blk with term := shiftTermTargets cut delta blk.term }
    if !loopSet3.contains newIdx then
      let blk2 := match domSubMap.get? newIdx with
        | some sub => substBlock sub blk1
        | none => blk1
      match exParamsMap.get? newIdx with
      | some ps => { blk2 with params := blk2.params ++ ps }
      | none => blk2
    else blk1
  let before := (List.range cut).filterMap fun i =>
    if i == ph then some phNewBlk
    else (F2.blocks[i]?).map (shiftBlk i)
  let after := (List.range (n2 - cut)).filterMap fun d =>
    let i := cut + d
    (F2.blocks[i]?).map (shiftBlk i)
  let baseBlocks : Array Block :=
    (before ++ extraGuards ++ origHops ++ after).toArray
  let hopPeelBlk : Block :=
    { params := [], body := #[], term := .jump eToHPeel, cold := phBlk.cold }
  -- Rewrite edges for `mode = 0 (orig) | 1 (even) | 2 (peel)`
  let rewriteEdges (mode : Nat) (bOrig : Label) (rmap : Src.NatMap VReg)
      (bsAcc : Array Block) (auxAcc : List Block)
      (term : Term) : Term × List Block :=
    let edges := term.edges
    let isMultiSucc := edges.length > 1
    let (edgesRev, aux') := edges.foldl (init := ([], auxAcc)) fun (es, aux) e =>
      let tgt := e.target
      if loopSet3.contains tgt then
        let tgt' :=
          if mode == 0 then tgt
          else if mode == 1 then
            if tgt == hOrig then hEven else evenMap.getD tgt tgt
          else
            if tgt == hOrig then
              if hotBackSet3.contains bOrig then hEven else hOrig
            else peelMap.getD tgt tgt
        ({ e with target := tgt' } :: es, aux)
      else
        let eAdj :=
          match exUsesMap.get? tgt with
          | some us =>
              let extraArgs :=
                if mode == 0 then listMapArgV us
                else us.map fun v => .v (renameV rmap v)
              { e with args := e.args ++ extraArgs }
          | none => e
        let isCloneableTerm := match bsAcc[tgt]? with
          | some tb =>
              e.args.isEmpty && tb.params.isEmpty && tb.body.isEmpty &&
              (match tb.term with | .trap | .fail _ | .ret _ | .tail _ _ => true | _ => false)
          | none => false
        if isCloneableTerm then
          if mode != 0 then
            let newTgt := nextAuxStart + aux.length
            let tb := bsAcc[tgt]!
            let cloneBlk : Block :=
              { params := [], body := #[], term := renameTerm rmap tb.term, cold := tb.cold }
            ({ target := newTgt, args := [] } :: es, aux ++ [cloneBlk])
          else (eAdj :: es, aux)
        else if isMultiSucc then
          let hopTgt := nextAuxStart + aux.length
          let hopBlk : Block := { params := [], body := #[], term := .jump eAdj, cold := mode == 0 }
          ({ target := hopTgt, args := [] } :: es, aux ++ [hopBlk])
        else (eAdj :: es, aux)
    (term.setEdges edgesRev.reverse, aux')
  -- 1. Rewrite `orig` loop exit edges (and mark cold fallback `hOrig` so it is not re-peeled/re-versioned)
  let (baseBlocks2, aux1) := loopList3.foldl (init := (baseBlocks, ([] : List Block)))
    fun (bs, aux) b =>
      let blk := bs[b]!
      let (t', aux') := rewriteEdges 0 b .leaf bs aux blk.term
      let c' := if b == hOrig then true else blk.cold
      (bs.set! b { blk with term := t', cold := c' }, aux')
  -- Helper to fold `br tnz/tz arr, 1` to `.jump evenEdge` in cloned copies
  let foldTagTerm (rmap : Src.NatMap VReg) (t : Term) : Term :=
    let t1 := match extractArrTagCheck t with
      | some (a, evenE) => if a == arr then .jump evenE else t
      | none => t
    renameTerm rmap t1
  -- 2. Build `h_even` blocks
  let (evenBlksRev, aux2) := peelList3.foldl (init := (([] : List Block), aux1))
    fun (acc, aux) b =>
      let blk := baseBlocks[b]!
      let rBlk : Block :=
        { params := blk.params.map (renameV renameEven)
          body := blk.body.map (renameStmt renameEven)
          term := foldTagTerm renameEven blk.term
          cold := blk.cold }
      let (t', aux') := rewriteEdges 1 b renameEven baseBlocks2 aux rBlk.term
      ({ rBlk with term := t' } :: acc, aux')
  -- 3. Build `h_peel` blocks
  let (peelBlksRev, aux3) := peelList3.foldl (init := (([] : List Block), aux2))
    fun (acc, aux) b =>
      let blk := baseBlocks[b]!
      let rBlk : Block :=
        { params := blk.params.map (renameV renamePeel)
          body := blk.body.map (renameStmt renamePeel)
          term := foldTagTerm renamePeel blk.term
          cold := blk.cold }
      let (t', aux') := rewriteEdges 2 b renamePeel baseBlocks2 aux rBlk.term
      ({ rBlk with term := t' } :: acc, aux')
  let allBlocks :=
    baseBlocks2 ++ evenBlksRev.reverse.toArray ++ #[hopPeelBlk] ++
    peelBlksRev.reverse.toArray ++ aux3.toArray
  some { F2 with blocks := allBlocks }

private def peelArrayLoopOnce (F : Func) : Option Func :=
  let n := F.blocks.size
  if n ≤ 1 then none
  else
    let doms := FastDom.ofFunc F
    let preds := F.preds
    let defMap := defBlockMap F
    let headers := ((List.range n).filter fun h =>
      h > 0 && (preds[h]!).any fun b => doms.dominates h b).reverse
    headers.findSome? fun h =>
      let backSrcs := (preds[h]!).filter fun b => doms.dominates h b
      if backSrcs.isEmpty then none
      else
        let loopNodes := naturalLoopNodes n preds h backSrcs
        let loopList := sortNat (listMapFst loopNodes.toList)
        let outsidePreds := (preds[h]!).filter fun p => !loopNodes.contains p
        let hasCall := loopList.any fun b =>
          match F.blocks[b]? with
          | some blk => bodyHasCall blk.body
          | none => false
        let backsSingleSucc := backSrcs.all fun b =>
          (F.blocks[b]?.map (·.term.edges.length)).getD 0 == 1
        if outsidePreds.isEmpty || loopList.length > 20 || hasCall ||
           !loopList.all (h ≤ ·) || !backsSingleSucc ||
           n + 2 * loopList.length + 16 > 650 then none
        else
          let hdr := F.blocks[h]!
          -- Defer peeling when the loop still tests odd-fixnum tags on a non-array parameter
          -- so odd-fixnum loop versioning can prove IV parity before peeling/BCE.
          let isMemBaseInLoop (x : VReg) : Bool :=
            loopList.any fun b =>
              match F.blocks[b]? with
              | some blk => blk.body.any fun
                  | .assign _ (.load _ _ m) | .store _ m _ => m.base == some (.v x)
                  | _ => false
              | none => false
          let hasUnversionedFixnumTag : Bool :=
            loopList.any fun b =>
              match F.blocks[b]? with
              | some blk =>
                  match extractArrTagCheck blk.term with
                  | some (x, _) => (hdr.params.contains x || F.params.contains x) && !isMemBaseInLoop x
                  | none => false
              | none => false
          if hdr.cold || hasUnversionedFixnumTag then none
          else
            let domStrictH (x : VReg) : Bool :=
              match defMap.get? x with
              | some db => db != h && doms.dominates db h
              | none => false
            let domStrictHArg : Arg → Bool
              | .imm _ => true
              | .v x => domStrictH x
            -- Arrays that already have a dominating `load.64 [arr + 8]` outside `h`
            let domLenArrays : Src.NatSet :=
              (List.range n).foldl (init := .leaf) fun acc b =>
                if b != h && doms.dominates b h then
                  match F.blocks[b]? with
                  | some blk =>
                      blk.body.foldl (init := acc) fun s st =>
                        match st with
                        | .assign _ (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
                            s.insert arr
                        | _ => s
                  | none => acc
                else acc
            -- Map loop-invariant header params `p ↦ outer` when every backedge passes `.v p`
            -- and every outside predecessor passes the same strictly-dominating `.v outer`.
            let invParamOuter : Src.NatMap VReg :=
              hdr.params.zipIdx.foldl (init := .leaf) fun acc (p, idx) =>
                let backSame := backSrcs.all fun b =>
                  match F.blocks[b]? with
                  | some blk => blk.term.edges.all fun e => e.target != h || e.args[idx]? == some (.v p)
                  | none => false
                if !backSame then acc
                else
                  let outArgs : List Arg := outsidePreds.flatMap fun pr =>
                    match F.blocks[pr]? with
                    | some blk => blk.term.edges.filterMap fun e => if e.target == h then e.args[idx]? else none
                    | none => []
                  match outArgs with
                  | .v outer :: rest =>
                      if domStrictH outer && rest.all (· == .v outer) then acc.insert p outer else acc
                  | _ => acc
            -- Arrays already known even (`arr & 1 == 0`) from a dominating tag check outside `h`
            let domArrEven : Src.NatSet :=
              (List.range n).foldl (init := .leaf) fun acc b =>
                if b != h && doms.dominates b h then
                  match match F.blocks[b]? with | some blk => extractArrTagCheck blk.term | none => none with
                  | some (arr, evenE) =>
                      if doms.dominates evenE.target h then acc.insert arr else acc
                  | none => acc
                else acc
            -- Find a loop-invariant array `arr` (either strictly dominating `h` or an invariant
            -- header parameter) tested by `br tnz/tz arr, 1` (inside `loopList` or already
            -- dominating `h`) and loaded at `[arr + 8]`.
            let candArr? : Option (VReg × VReg × Label) :=
              (loopList.findSome? fun bTag =>
                match match F.blocks[bTag]? with | some blk => extractArrTagCheck blk.term | none => none with
                | none => none
                | some (arr, evenE) =>
                    let guardReg? : Option VReg :=
                      if domStrictH arr then some arr else invParamOuter.get? arr
                    match guardReg? with
                    | none => none
                    | some arrGuard =>
                        if domLenArrays.contains arr || domLenArrays.contains arrGuard ||
                           !loopNodes.contains evenE.target then none
                        else
                          -- Find a block `bLoad` in `loopList` loading `[arr + 8]`
                          loopList.findSome? fun bLoad =>
                            match F.blocks[bLoad]? with
                            | none => none
                            | some lBlk =>
                                let loadsArr := lBlk.body.any fun
                                  | .assign _ (.load .w64 .zero { base := some (.v a), index := none, disp := 8 }) =>
                                      a == arr
                                  | _ => false
                                if loadsArr then some (arr, arrGuard, bLoad) else none).orElse fun _ =>
                loopList.findSome? fun bLoad =>
                  match F.blocks[bLoad]? with
                  | none => none
                  | some lBlk =>
                      lBlk.body.findSome? fun
                        | .assign _ (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
                            let guardReg? : Option VReg :=
                              if domStrictH arr then some arr else invParamOuter.get? arr
                            match guardReg? with
                            | none => none
                            | some arrGuard =>
                                if (domArrEven.contains arr || domArrEven.contains arrGuard) &&
                                   !domLenArrays.contains arr && !domLenArrays.contains arrGuard then
                                  some (arr, arrGuard, bLoad)
                                else none
                        | _ => none
            match candArr? with
            | none => none
            | some (arr, arrGuard, bLoad) =>
                -- Defer multi-array writing loops to `TagUnswitch` + `GuardPeel`/`peelAndBceFastLoops`,
                -- which version all arrays together with base-disjointness guards (`ringGapDisjoint`/
                -- `diffBaseDisjoint`). Half-peeling one array here without disjointness guards leaves
                -- other arrays' `[arr + 8]` reloads and bounds checks inside the loop and starves
                -- `TagUnswitch`/`GuardPeel`.
                let loopStoresArr : Bool := loopList.any fun b =>
                  match F.blocks[b]? with
                  | some blk => blk.body.any fun
                      | .store _ m _ => match m.base with | some (.v _) => true | _ => false
                      | _ => false
                  | none => false
                let loopLoadsOtherHdr : Bool := loopList.any fun b =>
                  match F.blocks[b]? with
                  | some blk => blk.body.any fun
                      | .assign _ (.load .w64 .zero { base := some (.v a), index := none, disp := 8 }) => a != arr
                      | _ => false
                  | none => false
                if loopStoresArr && loopLoadsOtherHdr then none
                else
                -- Fold `br tnz/tz arr, 1` inside `loopList` and find reachable loop blocks `peelList`
                let foldedEdges (b : Label) : List Edge :=
                  match F.blocks[b]? with
                  | none => []
                  | some blk =>
                      match extractArrTagCheck blk.term with
                      | some (a, evenE) => if a == arr then [evenE] else blk.term.edges
                      | none => blk.term.edges
                let rec bfsLoop (skipBlk? : Option Label) : Nat → List Label → Src.NatSet → Src.NatSet
                  | 0, _, seen => seen
                  | _, [], seen => seen
                  | fuel + 1, b :: work, seen =>
                      if skipBlk? == some b || seen.contains b || !loopNodes.contains b then
                        bfsLoop skipBlk? fuel work seen
                      else
                        let nexts := (foldedEdges b).filterMap fun e =>
                          if e.target != h && loopNodes.contains e.target then some e.target else none
                        bfsLoop skipBlk? fuel (nexts ++ work) (seen.insert b)
                let peelSet := bfsLoop none (loopList.length * 4 + 4) [h] .leaf
                let peelList := sortNat (listMapFst peelSet.toList)
                if !peelSet.contains bLoad || peelList.isEmpty then none
                else
                  let reachWithoutLoad := bfsLoop (some bLoad) (loopList.length * 4 + 4) [h] .leaf
                  let hotBackSet : Src.NatSet :=
                    backSrcs.foldl (init := .leaf) fun s b =>
                      if peelSet.contains b && !reachWithoutLoad.contains b then s.insert b else s
                  if hotBackSet.toList.isEmpty then none
                  else
                    -- Check if scaled stores with non-narrow indices require `limit < 2^58` before peeling
                    let narrowConsts : Src.NatSet :=
                      (List.range n).foldl (init := .leaf) fun acc b =>
                        match F.blocks[b]? with
                        | none => acc
                        | some blk =>
                            blk.body.foldl (init := acc) fun s st =>
                              match st with
                              | .assign r (.arg (.imm k)) => if k.toNat < 2 ^ 58 then s.insert r else s
                              | _ => s
                    let narrowDefs : Src.NatSet :=
                      peelList.foldl (init := .leaf) fun acc b =>
                        match F.blocks[b]? with
                        | none => acc
                        | some blk =>
                            blk.body.foldl (init := acc) fun s st =>
                              match st with
                              | .assign r (.load w .zero _) => if w != .w64 then s.insert r else s
                              | .assign r (.bin .and .w64 _ (.imm k))
                              | .assign r (.bin .and .w64 (.imm k) _) =>
                                  if k.toNat < 2 ^ 58 then s.insert r else s
                              | .assign r (.bin .and .w64 (.v a) (.v b)) =>
                                  if narrowConsts.contains a || narrowConsts.contains b then s.insert r else s
                              | .assign r (.bin _ w _ _) => if w != .w64 then s.insert r else s
                              | _ => s
                    let hasUnboundedScaledStore : Bool :=
                      peelList.any fun b =>
                        match F.blocks[b]? with
                        | some blk =>
                            blk.body.any fun
                              | .store _ m _ =>
                                  m.disp ≥ 24 &&
                                  match m.index with
                                  | some (idx, _) => !narrowDefs.contains idx
                                  | none => false
                              | _ => false
                        | none => false
                    let guards? : Option (List (Cond × Arg × Arg)) :=
                      if !hasUnboundedScaledStore then
                        some [(.tz, .v arrGuard, .imm 1)]
                      else
                        match findLoopUpper F preds loopNodes (some (defMap, doms, h)) h 3 with
                        | none => none
                        | some (ivReg, _, limitArg, _) =>
                            let limOk : Bool := match limitArg with | .imm k => decide (k.toNat < 2 ^ 58) | .v _ => false
                            let baseGuards :=
                              if limOk then [(.tz, .v arrGuard, .imm 1)]
                              else [(.tz, .v arrGuard, .imm 1), (.ult, limitArg, .imm (UInt64.ofNat (2 ^ 58)))]
                            let ovfStep? : Option VReg :=
                              peelList.findSome? fun b =>
                                match F.blocks[b]? with
                                | some blk =>
                                    match blk.term with
                                    | .brOvf .addC _ (.v a) (.v s) _ _ =>
                                        if a == ivReg && domStrictHArg (.v s) then some s
                                        else if s == ivReg && domStrictHArg (.v a) then some a
                                        else none
                                    | _ => none
                                | none => none
                            let guards := match ovfStep? with
                              | some s =>
                                  if baseGuards.length < 3 then
                                    baseGuards ++ [(.ult, .v s, .imm (UInt64.ofNat (2 ^ 58)))]
                                  else baseGuards
                              | none => baseGuards
                            some guards
                    match guards? with
                    | none => none
                    | some guards =>
                        -- Check SSA live-out dominance safety (same discipline as `bceVersionLoopWith`)
                        let loopDefs := (loopList.flatMap fun b =>
                          match F.blocks[b]? with | some blk => blockAllDefs blk | none => []) |> dedupNatFirst
                        let loopDefSet := Src.NatSet.ofList loopDefs
                        let outsideUses := ((List.range n).flatMap fun u =>
                          if loopNodes.contains u then []
                          else match F.blocks[u]? with
                            | some blk => (blockAllUses blk).filter loopDefSet.contains
                            | none => []) |> dedupNatFirst
                        let nonTrapExits := (loopList.flatMap fun b =>
                          match F.blocks[b]? with
                          | some blk =>
                              blk.term.edges.filterMap fun e =>
                                if !loopNodes.contains e.target && !isTrapOrFailEdge F e then some e.target
                                else none
                          | none => []) |> dedupNatFirst
                        let nonTrapSet := Src.NatSet.ofList nonTrapExits
                        let cloneAllExits : Bool :=
                          !nonTrapExits.isEmpty &&
                          nonTrapExits.all (fun ex =>
                            (preds[ex]!).all loopNodes.contains &&
                            match F.blocks[ex]? with
                            | some exBlk =>
                                exBlk.params.isEmpty && exBlk.body.isEmpty &&
                                match exBlk.term with | .ret _ | .tail _ _ => true | _ => false
                            | none => false) &&
                          !((List.range n).any fun u =>
                            !nonTrapSet.contains u && !loopNodes.contains u &&
                            match F.blocks[u]? with
                            | some blk => (blockAllUses blk).any loopDefSet.contains
                            | none => false)
                        let exitSpecs? : Option (List (Label × List VReg)) :=
                          if outsideUses.isEmpty || cloneAllExits then some []
                          else if !nonTrapExits.isEmpty && nonTrapExits.all (fun ex => (preds[ex]!).all loopNodes.contains) then
                            let uniqueDomOk := (List.range n).all fun u =>
                              loopNodes.contains u ||
                              !((F.blocks[u]?.map blockAllUses).getD []).any loopDefSet.contains ||
                              (nonTrapExits.filter fun ex => doms.dominates ex u).length == 1
                            if uniqueDomOk then
                              let specs := nonTrapExits.filterMap fun ex =>
                                let us := outsideUses.filter fun v =>
                                  (List.range n).any fun u =>
                                    !loopNodes.contains u && doms.dominates ex u &&
                                    ((F.blocks[u]?.map blockAllUses).getD []).contains v
                                if us.isEmpty then none else some (ex, us)
                              some specs
                            else none
                          else none
                        match exitSpecs? with
                        | none => none
                        | some exitSpecs =>
                            -- Ensure a dedicated preheader `ph < h`
                            let uniqueOutside := dedupNatFirst outsidePreds
                            let dedicatedPh? : Option Label :=
                              match uniqueOutside with
                              | [ph] =>
                                  match F.blocks[ph]? with
                                  | some phBlk =>
                                      match phBlk.term with
                                      | .jump e => if e.target == h && ph < h then some ph else none
                                      | _ => none
                                  | none => none
                              | _ => none
                            let (F2, ph, h2, loopList2, peelList2, hotBackList2, rmShift) :=
                              match dedicatedPh? with
                              | some ph =>
                                  (F, ph, h, loopList, peelList, (listMapFst hotBackSet.toList), ([] : List (Label × Nat)))
                              | none =>
                                  let (Fins, phNew) := insertPreheader F h loopNodes
                                  let rm : List (Label × Nat) := [(h, 1)]
                                  (Fins, phNew, h + 1, applyShiftsList rm loopList, applyShiftsList rm peelList,
                                   applyShiftsList rm (listMapFst hotBackSet.toList), rm)
                            let phBlk := F2.blocks[ph]!
                            match phBlk.term with
                            | .jump eToH =>
                                peelArrayEmit F2 n doms loopNodes ph h2 phBlk eToH arr guards loopList2 peelList2 hotBackList2 loopDefs exitSpecs rmShift
                            | _ => none

/-- Peel up to 2 call-free natural loops whose invariant array pointer-tag check and length load
live inside the loop body. -/
def peelArrayLoops (F : Func) : Func :=
  let rec go : Nat → Func → Func
    | 0, cur => cur
    | fuel + 1, cur =>
        match peelArrayLoopOnce cur with
        | some cur' => go fuel cur'
        | none => cur
  go 2 F

/-- Version one acyclic entry diamond-BCE site: a non-cold block `L0` that loads `len := [arr + 8]`,
tags `tagLen := 2*len + 1`, and jumps to a 1-parameter merge `M` whose reachable acyclic DAG `R`
performs `≥ 4` constant-index bounds checks on `arr` (max raw index `maxK < 256`). Guards
`len ≥ maxK + 1 ∧ len < 2^58` at `L0` and clones `R` into a fast path where all constant-index
bounds checks and diamonds fold away, enabling straight-line store-to-load forwarding and DSE! -/
private def hoistDiamondBceOnce (F : Func) : Option Func :=
  let n := F.blocks.size
  if n ≤ 4 || n > 2000 then none
  else
    let preds := F.preds
    let hotReach := hotReachable F
    -- Scan `blk.body` for `[arr + 8]` length loads and `2*len + 1` tagged length definitions.
    let rec scanTagStmts (la sm tl : Src.NatMap VReg) (last : Option (VReg × VReg × VReg)) :
        List Stmt → Src.NatMap VReg × Src.NatMap VReg × Option (VReg × VReg × VReg)
      | [] => (la, tl, last)
      | st :: rest =>
          match st with
          | .assign r (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
              scanTagStmts (la.insert r arr) sm tl last rest
          | .assign r (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
              if l1 == l2 then
                let last' := match la.get? l1 with | some arr => some (arr, l1, r) | none => last
                scanTagStmts la sm (tl.insert r l1) last' rest
              else scanTagStmts la sm tl last rest
          | .assign r (.bin .shl .w64 (.v l1) (.imm 1)) =>
              scanTagStmts la (sm.insert r l1) tl last rest
          | .assign r (.bin .or .w64 (.v sh) (.imm 1))
          | .assign r (.bin .or .w64 (.imm 1) (.v sh))
          | .assign r (.bin .add .w64 (.v sh) (.imm 1))
          | .assign r (.bin .add .w64 (.imm 1) (.v sh)) =>
              match sm.get? sh with
              | some l1 =>
                  let last' := match la.get? l1 with | some arr => some (arr, l1, r) | none => last
                  scanTagStmts la sm (tl.insert r l1) last' rest
              | none => scanTagStmts la sm tl last rest
          | _ => scanTagStmts la sm tl last rest
    let scanTagLenLoads (blk : Block) : Src.NatMap VReg × Src.NatMap VReg × Option (VReg × VReg × VReg) :=
      scanTagStmts .leaf .leaf .leaf none blk.body.toList
    -- Extract `(arr, lenReg)` from `L0`'s body when `argReg` is `2*len + 1` for `len = [arr+8]`
    let extractTagLenLoad (blk : Block) (argReg : VReg) : Option (VReg × VReg) :=
      let (lenArr, tagOfLen, _) := scanTagLenLoads blk
      match tagOfLen.get? argReg with
      | some lenReg =>
          match lenArr.get? lenReg with
          | some arr => some (arr, lenReg)
          | none => none
      | none => none
    -- Collect reachable strictly-forward DAG `R` from `start` (returns `none` if any back-edge or too large)
    let collectDag (start : Label) : Option (List Label) :=
      let rec bfs : Nat → List Label → Src.NatSet → Nat → Option Src.NatSet
        | 0, _, _, _ => none
        | _, [], seen, _ => some seen
        | fuel + 1, b :: work, seen, cnt =>
            if seen.contains b then bfs fuel work seen cnt
            else if cnt ≥ 1000 then none
            else match F.blocks[b]? with
            | none => none
            | some blk =>
                let es := blk.term.edges
                if es.any (fun e => e.target ≤ b) then none
                else bfs fuel ((es.map (·.target)) ++ work) (seen.insert b) (cnt + 1)
      match bfs 3000 [start] .leaf 0 with
      | none => none
      | some s => some (sortNat (listMapFst s.toList))
    -- Evaluate candidate sites and pick the one with the most constant-index checks
    let scoreCand (L0 : Label) : Option (Nat × Label × VReg × Edge × List Label × Nat) :=
      if !hotReach.contains L0 then none
      else match F.blocks[L0]? with
      | none => none
      | some blk0 =>
          if blk0.cold then none
          else match blk0.term with
          | .jump eToM =>
              let M := eToM.target
              if M ≤ L0 then none
              else match F.blocks[M]? with
              | none => none
              | some mBlk =>
                  let site? : Option (VReg × VReg × VReg) :=
                    match eToM.args, mBlk.params with
                    | [.v tagLen], [tagParam] =>
                        if (preds[M]?.getD []).length == 2 then
                          (extractTagLenLoad blk0 tagLen).map fun (arr, lenReg) => (arr, lenReg, tagParam)
                        else none
                    | [], [] =>
                        if (preds[M]?.getD []).length == 1 then
                          (scanTagLenLoads blk0).2.2
                        else none
                    | _, _ => none
                  match site? with
                  | none => none
                  | some (arr, lenReg, initTag) =>
                      match collectDag M with
                      | none => none
                      | some dag =>
                          if n + dag.length + 8 > 2500 then none
                          else
                            -- Propagate `arrFlow`, `tagLenSet`, `rawLenSet` forward along `dag`
                            let (_, tagSet, rawSet) := dag.foldl
                              (init := (Src.NatSet.ofList [arr], Src.NatSet.ofList [initTag], Src.NatSet.ofList [lenReg]))
                              fun (af, ts, rs) b =>
                                match F.blocks[b]? with
                                | none => (af, ts, rs)
                                | some blk =>
                                    let (af1, ts1, rs1) := blk.body.foldl (init := (af, ts, rs))
                                      fun (aS, tS, rS) st =>
                                        match st with
                                        | .assign r (.arg (.v x)) =>
                                            (if aS.contains x then aS.insert r else aS,
                                             if tS.contains x then tS.insert r else tS,
                                             if rS.contains x then rS.insert r else rS)
                                        | .assign r (.bin .shr .w64 (.v x) (.imm 1)) =>
                                            (aS, tS, if tS.contains x then rS.insert r else rS)
                                        | .assign r (.load .w64 .zero { base := some (.v a), index := none, disp := 8 }) =>
                                            (aS, tS, if aS.contains a then rS.insert r else rS)
                                        | .assign r (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
                                            (aS, if l1 == l2 && rS.contains l1 then tS.insert r else tS, rS)
                                        | _ => (aS, tS, rS)
                                    blk.term.edges.foldl (init := (af1, ts1, rs1)) fun (aS, tS, rS) e =>
                                      match F.blocks[e.target]? with
                                      | none => (aS, tS, rS)
                                      | some tb =>
                                          (tb.params.zip e.args).foldl (init := (aS, tS, rS)) fun (aS', tS', rS') (p, arg) =>
                                            match arg with
                                            | .v x =>
                                                (if aS'.contains x then aS'.insert p else aS',
                                                 if tS'.contains x then tS'.insert p else tS',
                                                 if rS'.contains x then rS'.insert p else rS')
                                            | _ => (aS', tS', rS')
                            -- Count constant-index checks in `dag`
                            let (cnt, maxK) := dag.foldl (init := (0, 0)) fun (c, mk) b =>
                              match F.blocks[b]? with
                              | none => (c, mk)
                              | some blk =>
                                  let k? : Option Nat := match blk.term with
                                    | .br .ult .w64 (.imm k) (.v r) _ _
                                    | .br .ugt .w64 (.v r) (.imm k) _ _ =>
                                        if tagSet.contains r then
                                          if k < 512 then some (k.toUInt16.toNat / 2) else none
                                        else if rawSet.contains r then
                                          if k < 256 then some k.toUInt8.toNat else none
                                        else none
                                    | .br .uge .w64 (.imm k) (.v r) _ _
                                    | .br .ule .w64 (.v r) (.imm k) _ _ =>
                                        if rawSet.contains r && k < 256 then some k.toUInt8.toNat else none
                                    | _ => none
                                  match k? with
                                  | some kv => if kv < 256 then (c + 1, max mk kv) else (c, mk)
                                  | none => (c, mk)
                            if cnt ≥ 4 && maxK < 256 then some (cnt, L0, lenReg, eToM, dag, maxK)
                            else none
          | _ => none
    let best? := (List.range n).foldl (init := (none : Option (Nat × Label × VReg × Edge × List Label × Nat)))
      fun acc L0 =>
        match scoreCand L0 with
        | none => acc
        | some cand =>
            match acc with
            | none => some cand
            | some prev => if cand.1 > prev.1 then some cand else acc
    match best? with
    | none => none
    | some (_, L0, lenReg, eToM, dag, maxK) =>
        let g2Idx := n
        let origHopIdx := n + 1
        let origHop2Idx := n + 2
        let fastStart := n + 3
        let fastMap : Src.NatMap Label :=
          dag.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (fastStart + i)
        let dagDefs := (dag.flatMap fun b =>
          match F.blocks[b]? with | some blk => blockAllDefs blk | none => []) |> dedupNatFirst
        let fr0 := nextFreshVReg F
        let (renameMap, _) := dagDefs.foldl (init := (.leaf, fr0)) fun (m, fr) v =>
          (m.insert v fr, fr + 1)
        let blk0 := F.blocks[L0]!
        let blk0' : Block :=
          { blk0 with
            term := .br .uge .w64 (.v lenReg) (.imm (UInt64.ofNat (maxK + 1)))
              { target := g2Idx, args := [] } { target := origHopIdx, args := [] } }
        let g2Blk : Block :=
          { params := [], body := #[],
            term := .br .ult .w64 (.v lenReg) (.imm (UInt64.ofNat (2 ^ 58)))
              { target := fastStart, args := eToM.args } { target := origHop2Idx, args := [] },
            cold := blk0.cold }
        let origHopBlk : Block := { params := [], body := #[], term := .jump eToM, cold := true }
        let origHop2Blk : Block := { params := [], body := #[], term := .jump eToM, cold := true }
        let fastBlks : List Block := dag.map fun b =>
          let blk := F.blocks[b]!
          let t1 := renameTerm renameMap blk.term
          let t2 := t1.setEdges (t1.edges.map fun e => { e with target := fastMap.getD e.target e.target })
          { params := blk.params.map (renameV renameMap)
            body := blk.body.map (renameStmt renameMap)
            term := t2
            cold := blk.cold }
        let bs1 := F.blocks.set! L0 blk0'
        some { F with blocks := bs1 ++ #[g2Blk, origHopBlk, origHop2Blk] ++ fastBlks.toArray }

/-- Version one acyclic `.br`-terminated constant-index diamond-BCE site: a hot non-cold block
`L0` ending in `br ult k0, r` or `br ugt r, k0` whose in-bounds strictly-forward DAG `R`
performs `≥ 4` constant-index checks against `r` (max constant `maxK > k0`, `maxK < 512`).
Inserts a single guard `br uge r, (maxK + 1) -> fastStart, origRelay`, where `fastStart` clones
`R` directly and `origRelay` (`cold := true`) runs `L0`'s original branch. Validated fail-closed
by `Check.checkBrSplitArm`. -/
private def hoistBrDiamondBceOnce (F : Func) : Option Func :=
  let n := F.blocks.size
  if n ≤ 4 || n > 2000 then none
  else
    let hotReach := hotReachable F
    let collectDag (start : Label) : Option (List Label) :=
      let rec bfs : Nat → List Label → Src.NatSet → Nat → Option Src.NatSet
        | 0, _, _, _ => none
        | _, [], seen, _ => some seen
        | fuel + 1, b :: work, seen, cnt =>
            if seen.contains b then bfs fuel work seen cnt
            else if cnt ≥ 1000 then none
            else match F.blocks[b]? with
            | none => none
            | some blk =>
                let es := blk.term.edges
                if es.any (fun e => e.target ≤ b) then none
                else bfs fuel ((es.map (·.target)) ++ work) (seen.insert b) (cnt + 1)
      match bfs 3000 [start] .leaf 0 with
      | none => none
      | some s => some (sortNat (listMapFst s.toList))
    let matchConstGt (t : Term) : Option (Nat × VReg × Edge × Edge) :=
      match t with
      | .br .ult .w64 (.imm k) (.v r) te fe
      | .br .ugt .w64 (.v r) (.imm k) te fe =>
          if k < 512 then some (k.toUInt16.toNat, r, te, fe) else none
      | _ => none
    let scoreCand (L0 : Label) : Option (Nat × Label × VReg × List Label × Nat) :=
      if !hotReach.contains L0 then none
      else match F.blocks[L0]? with
      | none => none
      | some blk0 =>
          if blk0.cold then none
          else match matchConstGt blk0.term with
          | none => none
          | some (k0, r0, tEdge, fEdge) =>
              if !tEdge.args.isEmpty || !fEdge.args.isEmpty ||
                 tEdge.target ≤ L0 || fEdge.target ≤ L0 then none
              else match collectDag tEdge.target with
              | none => none
              | some dag =>
                  if n + dag.length + 4 > 2500 then none
                  else
                    let rSet := dag.foldl (init := Src.NatSet.ofList [r0]) fun rs b =>
                      match F.blocks[b]? with
                      | none => rs
                      | some blk =>
                          let rs1 := blk.body.foldl (init := rs) fun s st =>
                            match st with
                            | .assign r (.arg (.v x)) => if s.contains x then s.insert r else s
                            | _ => s
                          blk.term.edges.foldl (init := rs1) fun s e =>
                            match F.blocks[e.target]? with
                            | none => s
                            | some tb =>
                                (tb.params.zip e.args).foldl (init := s) fun s' (p, arg) =>
                                  match arg with
                                  | .v x => if s'.contains x then s'.insert p else s'
                                  | _ => s'
                    let (cnt, maxK) := dag.foldl (init := (0, k0)) fun (c, mk) b =>
                      match F.blocks[b]? with
                      | none => (c, mk)
                      | some blk =>
                          match matchConstGt blk.term with
                          | some (kv, r, _, _) =>
                              if rSet.contains r then (c + 1, max mk kv) else (c, mk)
                          | none => (c, mk)
                    if cnt ≥ 4 && maxK > k0 && maxK < 512 then
                      some (cnt, L0, r0, dag, maxK)
                    else none
    let best? := (List.range n).foldl (init := (none : Option (Nat × Label × VReg × List Label × Nat)))
      fun acc L0 =>
        match scoreCand L0 with
        | none => acc
        | some cand =>
            match acc with
            | none => some cand
            | some prev => if cand.1 > prev.1 then some cand else acc
    match best? with
    | none => none
    | some (_, L0, r0, dag, maxK) =>
        let origRelayIdx := n
        let fastStart := n + 1
        let fastMap : Src.NatMap Label :=
          dag.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (fastStart + i)
        let dagDefs := (dag.flatMap fun b =>
          match F.blocks[b]? with | some blk => blockAllDefs blk | none => []) |> dedupNatFirst
        let fr0 := nextFreshVReg F
        let (renameMap, _) := dagDefs.foldl (init := (.leaf, fr0)) fun (m, fr) v =>
          (m.insert v fr, fr + 1)
        let blk0 := F.blocks[L0]!
        let blk0' : Block :=
          { blk0 with
            term := .br .uge .w64 (.v r0) (.imm (UInt64.ofNat (maxK + 1)))
              { target := fastStart, args := [] } { target := origRelayIdx, args := [] } }
        let origRelayBlk : Block := { params := [], body := #[], term := blk0.term, cold := true }
        let fastBlks : List Block := dag.map fun b =>
          let blk := F.blocks[b]!
          let t1 := renameTerm renameMap blk.term
          let t2 := t1.setEdges (t1.edges.map fun e => { e with target := fastMap.getD e.target e.target })
          { params := blk.params.map (renameV renameMap)
            body := blk.body.map (renameStmt renameMap)
            term := t2
            cold := blk.cold }
        let bs1 := F.blocks.set! L0 blk0'
        some { F with blocks := bs1 ++ #[origRelayBlk] ++ fastBlks.toArray }

/-- Run entry diamond-BCE versioning once per `licmFunc` call (subsequent passes after GVN pruning
can version a second array if needed without inflating intermediate block counts). -/
def hoistDiamondBceFunc (F : Func) : Func :=
  match hoistDiamondBceOnce F with | some G => G | none => (hoistBrDiamondBceOnce F).getD F

/-- Pure natural-loop LICM across all loops of `F` (invariant block-param substitution, pure
loop-invariant hoisting, and invariant `.fail` guard hoisting, without peeling or BCE cloning). -/
def licmPureFunc (F : Func) : Func :=
  let n := F.blocks.size
  if n ≤ 1 then F
  else
    let doms := FastDom.ofFunc F
    let preds := F.preds
    let headers := ((List.range n).filter fun h =>
      h > 0 && (preds[h]!).any fun b => doms.dominates h b).reverse
    let rec go : Nat → List Label → Func → Func
      | 0, _, cur => cur
      | _, [], cur => cur
      | fuel + 1, h :: rest, cur =>
          let (cur', remap) := optimizeLoop cur h
          go fuel (applyShiftsList remap rest) cur'
    go (headers.length + 1) headers F

/-- Run LICM across all natural loops of `F` (innermost first, by descending header index),
followed by 1-iteration array-loop peeling, 2-way preheader BCE loop versioning,
straight-line constant-index BCE hoisting, and entry diamond-BCE versioning. -/
def licmFunc (F : Func) : Func :=
  if F.blocks.size ≤ 1 then F
  else
    let F1 := licmPureFunc F
    let F2 := peelArrayLoops F1
    let F3 := bceVersionLoops F2
    let F4 := hoistConstBceFunc F3
    hoistDiamondBceFunc F4

/-- Whether `k` is a 64-bit immediate that does not fit signed 32-bit (requiring 10-byte `movabs`
on x86-64 whenever materialized in an ALU/compare/test/select instruction). -/
def isLargeImm64 (k : Lir.Word) : Bool :=
  k.toNat ≥ 0x80000000 && k.toNat < 0xffffffff80000000

private def collectLargeArg (acc : List Lir.Word) : Arg → List Lir.Word
  | .imm k => if isLargeImm64 k && !acc.contains k then acc ++ [k] else acc
  | .v _ => acc

private def collectLargeBlock (acc : List Lir.Word) (blk : Block) : List Lir.Word :=
  if blk.cold then acc
  else
    let acc1 := blk.body.foldl (init := acc) fun a s =>
      match s with
      | .assign _ (.bin _ .w64 x y) => collectLargeArg (collectLargeArg a x) y
      | .assign _ (.test _ .w64 x y) => collectLargeArg (collectLargeArg a x) y
      | .assign _ (.select _ .w64 x y t f) =>
          collectLargeArg (collectLargeArg (collectLargeArg (collectLargeArg a x) y) t) f
      | _ => a
    match blk.term with
    | .br _ .w64 x y _ _ => collectLargeArg (collectLargeArg acc1 x) y
    | _ => acc1

private def replLargeArg (tbl : List (Lir.Word × VReg)) : Arg → Arg
  | .imm k => match findWordReg tbl k with | some r => .v r | none => .imm k
  | .v x => .v x

private def replLargeStmt (tbl : List (Lir.Word × VReg)) : Stmt → Stmt
  | .assign d (.bin o .w64 x y) => .assign d (.bin o .w64 (replLargeArg tbl x) (replLargeArg tbl y))
  | .assign d (.test c .w64 x y) => .assign d (.test c .w64 (replLargeArg tbl x) (replLargeArg tbl y))
  | .assign d (.select c .w64 x y t f) =>
      .assign d (.select c .w64 (replLargeArg tbl x) (replLargeArg tbl y)
        (replLargeArg tbl t) (replLargeArg tbl f))
  | s => s

private def replLargeTerm (tbl : List (Lir.Word × VReg)) : Term → Term
  | .br c .w64 x y t f => .br c .w64 (replLargeArg tbl x) (replLargeArg tbl y) t f
  | t => t

private def countLargeInBlock (blk : Block) : List (Lir.Word × Nat) :=
  if blk.cold then []
  else
    let addW (acc : List (Lir.Word × Nat)) : Arg → List (Lir.Word × Nat)
      | .imm k =>
          if isLargeImm64 k then
            if acc.any (·.1 == k) then acc.map fun (w, n) => if w == k then (w, n + 1) else (w, n)
            else acc ++ [(k, 1)]
          else acc
      | .v _ => acc
    let acc1 := blk.body.foldl (init := []) fun a s =>
      match s with
      | .assign _ (.bin _ .w64 x y) => addW (addW a x) y
      | .assign _ (.test _ .w64 x y) => addW (addW a x) y
      | .assign _ (.select _ .w64 x y t f) => addW (addW (addW (addW a x) y) t) f
      | _ => a
    match blk.term with
    | .br _ .w64 x y _ _ => addW (addW acc1 x) y
    | _ => acc1

/-- Hoist up to 2 large 64-bit immediates (requiring 10-byte `movabs`, e.g. 64-bit bitmasks or
magic multipliers) out of call-free natural loops into their preheader, and hoist large immediates
repeated ≥ 2 times within a single call-free non-cold block to the top of that block. Runs after
GVN so GVN does not copy-propagate the constants back; validated by `Lir.Opt.check`. -/
def hoistLargeConstsFunc (F : Func) : Func :=
  let n := F.blocks.size
  if n == 0 then F
  else
    let doms := FastDom.ofFunc F
    let preds := F.preds
    let headers := ((List.range n).filter fun h =>
      h > 0 && (preds[h]!).any fun b => doms.dominates h b).reverse
    let F1 := headers.foldl (init := F) fun cur h =>
      let backSrcs := (preds[h]!).filter fun b => doms.dominates h b
      let loopNodes := naturalLoopNodes n preds h backSrcs
      let hasCall := (listMapFst loopNodes.toList).any fun b =>
        match cur.blocks[b]? with
        | some blk => bodyHasCall blk.body
        | none => false
      if hasCall then cur
      else
        let outsidePreds := dedupNatFirst ((preds[h]!).filter fun p => !loopNodes.contains p)
        match outsidePreds with
        | [ph] =>
            if !doms.dominates ph h then cur
            else match cur.blocks[ph]? with
            | some phBlk =>
                match phBlk.term with
                | .jump e =>
                    if e.target != h then cur
                    else
                      let consts := ((listMapFst loopNodes.toList).foldl (init := ([] : List Lir.Word)) fun acc b =>
                        match cur.blocks[b]? with
                        | some blk => collectLargeBlock acc blk
                        | none => acc).take 2
                      if consts.isEmpty then cur
                      else
                        let fr0 := nextFreshVReg cur
                        let tbl := consts.zipIdx.map fun (k, i) => (k, fr0 + i)
                        let hoistStmts := tbl.map fun (k, r) => Stmt.assign r (.arg (.imm k))
                        let bs1 := mapRangeArr n fun b =>
                          let blk := cur.blocks[b]!
                          if b == ph then { blk with body := blk.body ++ hoistStmts.toArray }
                          else if loopNodes.contains b && !blk.cold then
                            { blk with body := blk.body.map (replLargeStmt tbl), term := replLargeTerm tbl blk.term }
                          else blk
                        { cur with blocks := bs1 }
                | _ => cur
            | none => cur
        | _ => cur
    -- Also hoist large immediates repeated ≥ 2 times inside any single call-free non-cold block!
    let (bs2, _) := (List.range F1.blocks.size).foldl (init := (F1.blocks, nextFreshVReg F1)) fun (bs, fr) b =>
      let blk := bs[b]!
      let hasCall := bodyHasCall blk.body
      if blk.cold || hasCall then (bs, fr)
      else
        let repConsts := ((countLargeInBlock blk).filter (·.2 ≥ 2)).map (·.1) |>.take 2
        if repConsts.isEmpty then (bs, fr)
        else
          let tbl := repConsts.zipIdx.map fun (k, i) => (k, fr + i)
          let hoistStmts := tbl.map fun (k, r) => Stmt.assign r (.arg (.imm k))
          let blk' :=
            { blk with
              body := hoistStmts.toArray ++ blk.body.map (replLargeStmt tbl)
              term := replLargeTerm tbl blk.term }
          (bs.set! b blk', fr + repConsts.length)
    { F1 with blocks := bs2 }


/-! ## Loop-Invariant Load PRE (`hoistInvariantLoadsFunc`) -/

/-- Whether a load `(wl, ml)` is provably byte-disjoint from store `(ws, ms)` inside a loop. -/
private def loadDisjointFromStore (_boundedRegs : Src.NatSet) (wl : Width) (ml : Addr)
    (ws : Width) (ms : Addr) : Bool :=
  if ml.base == ms.base && ml.index == ms.index then
    let d1 := ml.disp
    let d2 := ms.disp
    d1 + Int.ofNat wl.bytes ≤ d2 || d2 + Int.ofNat ws.bytes ≤ d1
  else false

/-- Also prove disjointness between an array header load `[arr + 0..23]` and an element store
`[arr + idx·s + disp]` with `disp ≥ 24` when `idx` is provably `< 2^58` (no 64-bit wrap). -/
private def headerLoadDisjointFromElemStore (boundedRegs : Src.NatSet) (wl : Width) (ml : Addr)
    (ws : Width) (ms : Addr) : Bool :=
  match ml.base, ml.index, ms.base, ms.index with
  | some (.v a1), none, some (.v a2), some (idx, _) =>
      a1 == a2 && decide (0 ≤ ml.disp) && decide (ml.disp + Int.ofNat wl.bytes ≤ 24) &&
        decide (24 ≤ ms.disp) && boundedRegs.contains idx
  | some (.v a1), none, some (.v a2), none =>
      a1 == a2 && decide (ml.disp + Int.ofNat wl.bytes ≤ ms.disp ||
        ms.disp + Int.ofNat ws.bytes ≤ ml.disp)
  | _, _, _, _ => false

/-- Collect registers provably `< 2^58` inside a natural loop (narrow loads, `and` masks,
`shr ≥ 6`). -/
private def loopBounded58Regs (F : Func) (doms : FastDom) (ph : Label) (loopNodes : Src.NatSet) : Src.NatSet :=
  let blocks := (List.range F.blocks.size).filter fun b =>
    loopNodes.contains b || doms.dominates b ph
  blocks.foldl (init := .leaf) fun acc b =>
    match F.blocks[b]? with
    | none => acc
    | some blk =>
        blk.body.foldl (init := acc) fun s st =>
          match st with
          | .assign r (.load w .zero _) => if w != .w64 then s.insert r else s
          | .assign r (.bin .shr .w64 _ (.imm sh)) =>
              if (sh &&& 63).toNat ≥ 6 then s.insert r else s
          | .assign r (.bin .and .w64 _ (.imm k))
          | .assign r (.bin .and .w64 (.imm k) _) =>
              if k.toNat < 2 ^ 58 then s.insert r else s
          | .assign r (.bin _ w _ _) => if w != .w64 then s.insert r else s
          | _ => s

/-- Remap a register through `m`, leaving unmapped registers unchanged. -/
private def preRv (m : Src.NatMap VReg) (x : VReg) : VReg :=
  m.get? x |>.getD x

private def preRa (m : Src.NatMap VReg) : Arg → Arg
  | .v x => .v (preRv m x)
  | .imm k => .imm k

private def preRb (m : Src.NatMap VReg) : Base → Base
  | .v x => .v (preRv m x)
  | .ctx => .ctx

private def preRm (m : Src.NatMap VReg) (a : Addr) : Addr :=
  { base := a.base.map (preRb m)
    index := a.index.map fun (x, s) => (preRv m x, s)
    disp := a.disp }

private def preRr (m : Src.NatMap VReg) : Rhs → Rhs
  | .arg a => .arg (preRa m a)
  | .bin o w a b => .bin o w (preRa m a) (preRa m b)
  | .load w e a => .load w e (preRm m a)
  | .addr a => .addr (preRm m a)
  | .select c w a b t f => .select c w (preRa m a) (preRa m b) (preRa m t) (preRa m f)
  | .test c w a b => .test c w (preRa m a) (preRa m b)
  | .bsr64 a => .bsr64 (preRa m a)

private def preRs (m : Src.NatMap VReg) : Stmt → Stmt
  | .assign x r => .assign (preRv m x) (preRr m r)
  | .limb x y op =>
      let op' := match op with
        | .mulWide64 a b => .mulWide64 (preRa m a) (preRa m b)
        | .divWide64 hi lo d => .divWide64 (preRa m hi) (preRa m lo) (preRa m d)
        | .addCarry64 a b c => .addCarry64 (preRa m a) (preRa m b) (preRa m c)
        | .subBorrow64 a b c => .subBorrow64 (preRa m a) (preRa m b) (preRa m c)
        | .mulAddCarry64 a b acc c => .mulAddCarry64 (preRa m a) (preRa m b) (preRa m acc) (preRa m c)
      .limb (preRv m x) (preRv m y) op'
  | .store w a v => .store w (preRm m a) (preRa m v)
  | .call rs g as => .call (rs.map (preRv m)) g (as.map (preRa m))

private def preRe (m : Src.NatMap VReg) (e : Edge) : Edge :=
  { e with args := e.args.map (preRa m) }

private def preRt (m : Src.NatMap VReg) : Term → Term
  | .jump e => .jump (preRe m e)
  | .br c w a b t f => .br c w (preRa m a) (preRa m b) (preRe m t) (preRe m f)
  | .brOvf op r a b ok bad =>
      .brOvf op (preRv m r) (preRa m a) (preRa m b) (preRe m ok) (preRe m bad)
  | .ret as => .ret (as.map (preRa m))
  | .tail g as => .tail g (as.map (preRa m))
  | .fail r => .fail r
  | .trap => .trap

/-- Collect all SSA registers defined inside a block (params, body, terminator). -/
private def blockDefRegs (blk : Block) : List VReg :=
  blk.params ++ blk.body.toList.flatMap Stmt.defs ++ blk.term.defs

/-- Loop Load PRE via zero-speculation 1-iteration peel: for a small call-free natural loop whose
header `h` (or unconditional entry prefix) loads invariant `.zero`-extended values `(wl, ml)`
provably byte-disjoint from every store in the loop, keep the original loop body as the peeled
first iteration (redirecting its back-edges to a fresh steady-state clone `fast`) and replace the
redundant invariant loads inside `fast` with the registers produced by iteration 1.
Because iteration 1 executes only the source program's own loads, `checkFuncWithPlan` validates
the transform with zero speculation and zero TCB expansion. -/
private def preExitArg (exitPassMap : Src.NatMap (List VReg)) (vMap? : Option (Src.NatMap VReg))
    (e : Edge) : Edge :=
  match exitPassMap.get? e.target with
  | none => e
  | some ps =>
      match vMap? with
      | none => { e with args := e.args ++ listMapArgV ps }
      | some vm => { e with args := e.args ++ ps.map (fun x => .v (preRv vm x)) }

private def preMapExitArgTerm (exitPassMap : Src.NatMap (List VReg)) (vMap? : Option (Src.NatMap VReg)) :
    Term → Term
  | .jump e => .jump (preExitArg exitPassMap vMap? e)
  | .br c w a x t e => .br c w a x (preExitArg exitPassMap vMap? t) (preExitArg exitPassMap vMap? e)
  | .brOvf op r a x ok bad => .brOvf op r a x (preExitArg exitPassMap vMap? ok) (preExitArg exitPassMap vMap? bad)
  | t => t

private def preSplitTrampEdge (loopNodes : Src.NatSet) (exitPassMap : Src.NatMap (List VReg))
    (vMap? : Option (Src.NatMap VReg)) (trampBase : Label) (acc : Array Block) (e : Edge) :
    Array Block × Edge :=
  if loopNodes.contains e.target then (acc, e)
  else
    let tl := trampBase + acc.size
    (acc.push { params := [], body := #[], term := .jump (preExitArg exitPassMap vMap? e) },
     { target := tl, args := [] })

private def preSplitTramps (loopNodes : Src.NatSet) (exitPassMap : Src.NatMap (List VReg))
    (vMap? : Option (Src.NatMap VReg)) (trampBase : Label) (tramps : Array Block) (t : Term) :
    Array Block × Term :=
  if t.succs.length ≤ 1 then (tramps, preMapExitArgTerm exitPassMap vMap? t)
  else match t with
  | .br c w a x t1 f1 =>
      let (a1, t1') := preSplitTrampEdge loopNodes exitPassMap vMap? trampBase tramps t1
      let (a2, f1') := preSplitTrampEdge loopNodes exitPassMap vMap? trampBase a1 f1
      (a2, .br c w a x t1' f1')
  | .brOvf op r a x ok bad =>
      let (a1, ok') := preSplitTrampEdge loopNodes exitPassMap vMap? trampBase tramps ok
      let (a2, bad') := preSplitTrampEdge loopNodes exitPassMap vMap? trampBase a1 bad
      (a2, .brOvf op r a x ok' bad')
  | other => (tramps, other)

private def preRedirPhEdge (h peelH : Label) (e : Edge) : Edge :=
  if e.target == h then { e with target := peelH } else e

private def preRedirPhTerm (h peelH : Label) : Term → Term
  | .jump e => .jump (preRedirPhEdge h peelH e)
  | .br c w a x t e => .br c w a x (preRedirPhEdge h peelH t) (preRedirPhEdge h peelH e)
  | .brOvf op r a x ok bad => .brOvf op r a x (preRedirPhEdge h peelH ok) (preRedirPhEdge h peelH bad)
  | t => t

private def preRedirPeelEdge (h : Label) (loopNodes : Src.NatSet) (peelLblMap : Src.NatMap Label)
    (e : Edge) : Edge :=
  if e.target == h then e
  else if loopNodes.contains e.target then { e with target := peelLblMap.getD e.target e.target }
  else e

private def preRedirPeelTerm (h : Label) (loopNodes : Src.NatSet) (peelLblMap : Src.NatMap Label) :
    Term → Term
  | .jump e => .jump (preRedirPeelEdge h loopNodes peelLblMap e)
  | .br c w a x t e => .br c w a x (preRedirPeelEdge h loopNodes peelLblMap t) (preRedirPeelEdge h loopNodes peelLblMap e)
  | .brOvf op r a x ok bad => .brOvf op r a x (preRedirPeelEdge h loopNodes peelLblMap ok) (preRedirPeelEdge h loopNodes peelLblMap bad)
  | t => t

private def findHoistedLoad (wl : Width) (ml : Addr) : List (Width × Addr × VReg) → Option VReg
  | [] => none
  | (w', m', r) :: rest => if w' == wl && m' == ml then some r else findHoistedLoad wl ml rest

def hoistInvariantLoadsFunc (F : Func) : Func :=
  let n := F.blocks.size
  if n == 0 || n > 64 then F
  else
    let doms := FastDom.ofFunc F
    let preds := F.preds
    let headers := ((List.range n).filter fun h =>
      h > 0 && (preds[h]!).any fun b => doms.dominates h b).reverse
    headers.foldl (init := F) fun cur h =>
      let nCur := cur.blocks.size
      if nCur > 64 || h ≥ nCur then cur
      else
        let doms := FastDom.ofFunc cur
        let preds := cur.preds
        let backSrcs := (preds[h]!).filter fun b => doms.dominates h b
        if backSrcs.isEmpty then cur
        else
          let loopNodes := naturalLoopNodes nCur preds h backSrcs
          let loopList := sortNat (listMapFst loopNodes.toList)
          if loopList.length > 8 then cur
          else
            let hasCall := loopList.any fun b =>
              match cur.blocks[b]? with
              | some blk => bodyHasCall blk.body
              | none => false
            if hasCall then cur
            else
              let outsidePreds := dedupNatFirst ((preds[h]!).filter fun p => !loopNodes.contains p)
              match outsidePreds with
              | [ph] =>
                  if !doms.dominates ph h then cur
                  else
                    -- Ensure no outside edge jumps into any non-header loop block, so `h`
                    -- strictly dominates the entire `fast` clone.
                    let singleEntry := loopList.all fun b =>
                      b == h || (preds[b]!).all loopNodes.contains
                    if !singleEntry then cur
                    else
                      let defMap := defBlockMap cur
                      let avail : Src.NatSet :=
                        Src.NatSet.ofList <| defMap.toList.filterMap fun (x, db) =>
                          if doms.dominates db ph then some x else none
                      let stores := loopList.flatMap fun b =>
                        match cur.blocks[b]? with
                        | some blk => blk.body.toList.filterMap fun
                            | .store ws ms _ => some (ws, ms)
                            | _ => none
                        | none => []
                      let bounded58 := loopBounded58Regs cur doms ph loopNodes
                      let loadSafe (wl : Width) (ml : Addr) : Bool :=
                        ml.uses.all avail.contains &&
                        stores.all fun (ws, ms) =>
                          loadDisjointFromStore bounded58 wl ml ws ms ||
                          headerLoadDisjointFromElemStore bounded58 wl ml ws ms
                      -- Unconditional entry blocks (excluding blocks with prior stores/calls).
                      let unconds := unconditionalLoopBlocks cur loopNodes h
                      -- Pick the first occurrence `(wl, ml) -> r_peel` for each safe invariant load.
                      let candidates := unconds.foldl
                        (init := ([] : List (Width × Addr × VReg))) fun acc b =>
                          match cur.blocks[b]? with
                          | none => acc
                          | some blk =>
                              blk.body.foldl (init := acc) fun a st =>
                                match st with
                                | .assign x (.load wl .zero ml) =>
                                    if loadSafe wl ml &&
                                       !a.any (fun (w', m', _) => w' == wl && m' == ml) then
                                      a ++ [(wl, ml, x)]
                                    else a
                                | _ => a
                      let hoisted := candidates.take 4
                      if hoisted.isEmpty then cur
                      else
                        -- Every hoisted load must stay defined in `h` or an unconditional block
                        -- that dominates all back-edge sources so it is live across `fast`.
                        let allLive := hoisted.all fun (_, _, r) =>
                          match defMap.get? r with
                          | some db => backSrcs.all fun bs => doms.dominates db bs
                          | none => false
                        if !allLive then cur
                        else
                          -- Collect loop-defined registers referenced by outside blocks; we only
                          -- handle exits whose outside blocks have all predecessors inside `loopNodes`
                          -- (adding pass-through params for any loop-defined free vars so `peel` and
                          -- `fast` can share the exit block cleanly).
                          let loopDefs := (loopList.flatMap fun b =>
                            match cur.blocks[b]? with
                            | some blk => blockDefRegs blk
                            | none => []) |> dedupNatFirst
                          let loopDefSet := Src.NatSet.ofList loopDefs
                          let exitTargets := (loopList.flatMap fun b =>
                            match cur.blocks[b]? with
                            | some blk => blk.term.succs.filter (!loopNodes.contains ·)
                            | none => []) |> dedupNatFirst
                          let exitOk := exitTargets.all fun ex =>
                            (preds[ex]!).all loopNodes.contains
                          if !exitOk then cur
                          else
                            -- Compute fresh pass-through params for each exit block using loop defs.
                            let fr0 := nextFreshVReg cur
                            let (exitPassMap, exitParamMap, fr1) :=
                              exitTargets.foldl
                                (init := (Src.NatMap.empty, Src.NatMap.empty, fr0))
                                fun (pMap, npMap, fr) ex =>
                                  match cur.blocks[ex]? with
                                  | none => (pMap, npMap, fr)
                                  | some exBlk =>
                                      let exDefs := Src.NatSet.ofList (blockDefRegs exBlk)
                                      let usedInEx :=
                                        (exBlk.body.toList.flatMap Stmt.uses ++ exBlk.term.uses).filter
                                          (fun x => loopDefSet.contains x && !exDefs.contains x)
                                          |> dedupNatFirst
                                      -- Also ensure no downstream block outside `loopNodes` reads a
                                      -- loop def without going through `ex`; restrict to exits with
                                      -- no outgoing non-exit edges if `usedInEx` is non-empty, or
                                      -- pass `usedInEx` when `ex` terminates (ret/tail/fail/trap).
                                      let pass :=
                                        if exBlk.term.succs.isEmpty then usedInEx else []
                                      if pass.isEmpty then (pMap, npMap, fr)
                                      else
                                        let newPs := (List.range pass.length).map (fr + ·)
                                        (pMap.insert ex pass, npMap.insert ex newPs, fr + pass.length)
                            -- Check that no other outside block reachable from `exitTargets` uses loop defs.
                            let exitOk2 := exitTargets.all fun ex =>
                              match cur.blocks[ex]? with
                              | none => false
                              | some exBlk =>
                                  if exBlk.term.succs.isEmpty then true
                                  else
                                    let exDefs := Src.NatSet.ofList (blockDefRegs exBlk)
                                    let used := (exBlk.body.toList.flatMap Stmt.uses ++ exBlk.term.uses).filter
                                      (fun x => loopDefSet.contains x && !exDefs.contains x)
                                    used.isEmpty
                            if !exitOk2 then cur
                            else
                              -- Build label map for peeled iteration 1: `loopList[i] ↦ nCur + i`.
                              -- Steady-state `fast` loop keeps the ORIGINAL labels `loopList` so
                              -- `peel -> fast` (`loopList[0] ≤ nCur + ...`) and `fast -> fast` are
                              -- both strictly backward (charged) edges in `Lir.Opt.Check`.
                              let peelLblMap : Src.NatMap Label :=
                                (loopList.zipIdx).foldl (init := Src.NatMap.empty) fun m (b, i) =>
                                  m.insert b (nCur + i)
                              let peelH := peelLblMap.getD h h
                              let vMap : Src.NatMap VReg :=
                                (loopDefs.zipIdx).foldl (init := Src.NatMap.empty) fun m (x, i) =>
                                  m.insert x (fr1 + i)
                              let trampBase := nCur + loopList.length
                              let (bs1', trampsA) :=
                                (List.range nCur).foldl (init := (#[], #[])) fun (accB, accT) b =>
                                  let blk := cur.blocks[b]!
                                  if b == ph then
                                    (accB.push { blk with term := preRedirPhTerm h peelH blk.term }, accT)
                                  else if loopNodes.contains b then
                                    let body' := blk.body.map fun st =>
                                      match st with
                                      | .assign x (.load wl .zero ml) =>
                                          match findHoistedLoad wl ml hoisted with
                                          | some rPeel => .assign (preRv vMap x) (.arg (.v rPeel))
                                          | none => preRs vMap st
                                      | _ => preRs vMap st
                                    let (accT', term1) := preSplitTramps loopNodes exitPassMap (some vMap) trampBase accT (preRt vMap blk.term)
                                    (accB.push { params := blk.params.map (preRv vMap), body := body', term := term1, cold := blk.cold }, accT')
                                  else
                                    match exitPassMap.get? b, exitParamMap.get? b with
                                    | some ps, some nps =>
                                        let exMap := (ps.zip nps).foldl (init := Src.NatMap.empty)
                                          fun m (x, nx) => m.insert x nx
                                        (accB.push { params := blk.params ++ nps, body := blk.body.map (preRs exMap), term := preRt exMap blk.term, cold := blk.cold }, accT)
                                    | _, _ => (accB.push blk, accT)
                              let (peelBlocks', trampsB) :=
                                loopList.foldl (init := (#[], trampsA)) fun (accP, accT) b =>
                                  let blk := cur.blocks[b]!
                                  let (accT', term1) := preSplitTramps loopNodes exitPassMap none trampBase accT blk.term
                                  (accP.push { params := blk.params, body := blk.body, term := preRedirPeelTerm h loopNodes peelLblMap term1, cold := blk.cold }, accT')
                              { cur with blocks := bs1' ++ peelBlocks' ++ trampsB }
              | _ => cur


end Licm

section Gvn

open IxCC
open IxCC.Lir.Opt (isPow2 checkMagicSimple checkMagicAddShift checkMagic32 checkMagic32AddShift findPow2 Magic64 Magic32 magicU64 magicU32)

open IxCC.Lir (VReg Label FunId Width Ext Base Addr Arg Cond BinOp Ovf LimbOp
  Rhs Stmt Edge Term Block Func Word sext fitsI32)

/-! ## Helpers -/

/-- Build dominator-tree child lists in `O(V + E)` via `FastDom`. -/
def domTreeChildren (F : Func) : Array (List Label) :=
  (FastDom.ofFunc F).domTreeChildren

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
  deriving BEq, Inhabited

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
  oddSums : Array (Option (List Nat)) := noOddSums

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

private def argToSymSc (sc : GvnScope) : Arg → SymExpr
  | .v x => symOf sc x
  | .imm w => .imm w

private def addrToSymSc (sc : GvnScope) (m : Addr) : SymExpr :=
  let baseExpr : SymExpr := match m.base with
    | none => .imm 0
    | some (.v x) => symOf sc x
    | some .ctx => .ctx
  let idxExpr : SymExpr := match m.index with
    | none => .imm 0
    | some (x, s) => mkBin .mul .w64 (symOf sc x) (.imm s.word)
  let sum1 := mkBin .add .w64 baseExpr idxExpr
  mkBin .add .w64 sum1 (.imm (dispWordClean m.disp))

private def addrToSymScShr (sc : GvnScope) (localShrs : Src.NatMap SymExpr) (m : Addr) : SymExpr :=
  let getS (x : VReg) : SymExpr := match localShrs.get? x with | some e => e | none => symOf sc x
  let baseExpr : SymExpr := match m.base with
    | none => .imm 0
    | some (.v x) => getS x
    | some .ctx => .ctx
  let idxExpr : SymExpr := match m.index with
    | none => .imm 0
    | some (x, s) => mkBin .mul .w64 (getS x) (.imm s.word)
  let sum1 := mkBin .add .w64 baseExpr idxExpr
  mkBin .add .w64 sum1 (.imm (dispWordClean m.disp))

private def toConstAddrSc (sc : GvnScope) (m : Addr) : Option ConstAddr :=
  if m.index.isSome || !decide (-2147483648 ≤ m.disp ∧ m.disp < 2147483648) then none
  else
    let b := match m.base with
      | none => .zero
      | some .ctx => .ctx
      | some (.v x) => .expr (symOf sc x).norm
    some ⟨b, m.disp⟩

private def lookupGvn (sc : GvnScope) (e : SymExpr) : Option VReg :=
  findSymVReg sc.gvnMap e

private def lookupLoad (sg : SegOpt) (e : SymExpr) : Option VReg :=
  findSymVReg sg.loadMap e

/-- Materialize a normalized `SymExpr` as a live dominating `Arg` if available. -/
private def symAsArg (sc : GvnScope) (sg : SegOpt) (e : SymExpr) : Option Arg :=
  match e with
  | .reg r => some (substArg sc.copyMap (.v r))
  | .imm k => some (.imm k)
  | _ =>
      match lookupGvn sc e with
      | some r => some (.v r)
      | none => match lookupLoad sg e with | some r => some (.v r) | none => none

private def findDivCacheAux (w : Width) (ea : SymExpr) (d : Word) :
    List (Width × SymExpr × Word × VReg) → Option VReg
  | [] => none
  | (w', e', d', r) :: rest =>
      if w' == w && e' == ea && d' == d then some r else findDivCacheAux w ea d rest

private def lookupDivCache (sg : SegOpt) (w : Width) (ea : SymExpr) (d : Word) : Option VReg :=
  findDivCacheAux w ea d sg.divCache

private def findStoreVal (w : Width) (ca : Option ConstAddr) :
    List (Width × Option ConstAddr × Arg) → Option Arg
  | [] => none
  | (sw, sca, sa) :: rest =>
      if constAddrSame w ca sw sca then some sa else findStoreVal w ca rest

private def findMemEqFact (facts : List PFact) (w : Width) (addr : SymExpr) :
    List MemFact → Option MemFact
  | [] => none
  | mf :: rest =>
      if mf.width == w && exprEquivFacts facts mf.addr addr then some mf else findMemEqFact facts w addr rest

/-- Map a shift amount `k ∈ {1, 2, 3}` to its x86 SIB scale. -/
private def scaleOfShift? : Word → Option X86.Scale
  | 1 => some .two
  | 2 => some .four
  | 3 => some .eight
  | _ => none

/-- Simplify a binary operation into a single `Rhs` (algebraic identities, constant folding,
power-of-2 shift/mask, 3-address `lea` `*3/*5/*9` & `addr` base/index/disp folding).
Does NOT emit multi-stmt magic division. -/
private def foldAddrPair (sc : GvnScope) (sg : SegOpt) (ra rb : VReg) : Option Rhs :=
  match sc.addrMap.get? ra with
  | some m =>
      if m.index.isNone && fitsI32 m.disp then
        some (.addr { m with index := some (rb, .one) })
      else none
  | none =>
      match symOf sc ra with
      | .bin .shl .w64 rx (.imm sh) =>
          match scaleOfShift? (sh &&& 63) with
          | none => none
          | some scale =>
              match symAsArg sc sg rx with
              | some (.v ri) =>
                  some (.addr { base := some (.v rb), index := some (ri, scale), disp := 0 })
              | _ => none
      | _ => none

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
              match foldAddrPair sc sg r1 r2 with
              | some rhs => rhs
              | none => match foldAddrPair sc sg r2 r1 with | some rhs => rhs | none => .bin .add .w64 a b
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
          | a, .imm 0 => if w == .w64 then .arg a else .bin .or w a (.imm 0)
          | _, .imm k => if w.truncate k == w.mask then .arg (.imm w.mask) else .bin .or w a (.imm k)
          | _, _ => if w == .w64 && a == b then .arg a else .bin .or w a b
      | .xor =>
          if a == b then .arg (.imm 0)
          else match w, a, b with
          | .w64, a, .imm 0 => .arg a
          | _, _, _ => .bin .xor w a b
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
  let m := foldConstIndex sc.copyMap m0
  match m.index with
  | some (x, s) =>
      let ex := (symOf sc x).normFacts sc.facts
      match ex with
      | .bin .add .w64 baseIdx (.imm k) =>
          match immAsSmallInt? k, symAsArg sc sg baseIdx with
          | some ki, some (.v idx0) =>
              if -16 ≤ ki && ki ≤ 16 && (sg.localDefs.contains x || sg.localDefs.contains idx0 ||
                    symOf sc idx0 == .reg idx0) then
                let d' := m.disp + ki * Int.ofNat s.word.toNat
                if fitsI32 d' then { m with index := some (idx0, s), disp := d' } else m
              else m
          | _, _ => m
      | _ => m
  | none => m

/-- Optimize one statement within a block, updating `(sc, sg, fresh)` and returning emitted stmts. -/
private def optAssignLoad (sc : GvnScope) (sg : SegOpt) (fresh : VReg) (x : VReg)
    (w : Width) (ext : Ext) (m0 : Addr) : List Stmt × GvnScope × SegOpt × VReg :=
  let m := foldAddrIndex sc sg m0
  let addr := (addrToSymSc sc m).norm
  let ca := toConstAddrSc sc m
  -- 1. Try store-to-load forwarding from `sg.storeVals`
  let fwd? : Option Rhs :=
    match findStoreVal w ca sg.storeVals with
    | some sa =>
        match w, ext with
        | .w64, _ => some (.arg sa)
        | _, .zero =>
            match sa with
            | .imm k => some (.arg (.imm (w.truncate k)))
            | _ =>
                let esa := (argToSymSc sc sa).norm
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
      let e := (argToSymSc sc sa).norm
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
          match findMemEqFact sc.facts w addr sc.memEq with
          | some mf => symAsArg sc sg mf.val
          | none => none
        else none
      match memHit? with
      | some prevArg =>
          let e := (argToSymSc sc prevArg).norm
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
            if ext == .zero && addr.isMemFree && memFactSurvivesEx sc.facts sg1.smem w addr && sc.memEq.length < 32 then
              { sc with memEq := { width := w, addr, val := .reg x } :: sc.memEq }
            else sc
          let sc2b :=
            if ext == .zero && w != .w64 then
              { sc2a with rangeMap := sc2a.rangeMap.insert x (GvnRange.ofWidth w) }
            else sc2a
          let sc2 :=
            if ext == .zero && (w == .w32 || w == .w8) && sc2b.facts.length < 24 then
              { sc2b with facts := { cond := .ule, width := .w64, lhs := .reg x, rhs := .imm w.mask, result := true } :: sc2b.facts }
            else sc2b
          ([.assign x (.load w ext m)], sc2, sg2, fresh)

private def optAssignBin (sc : GvnScope) (sg : SegOpt) (fresh : VReg) (x : VReg)
    (o : BinOp) (w : Width) (a b : Arg) : List Stmt × GvnScope × SegOpt × VReg :=
  let ea := (argToSymSc sc a).norm
  let eb := (argToSymSc sc b).norm
  let eRaw := mkBin o w ea eb
  let e := eRaw.normFacts sc.facts
  -- First check constant result or GVN hit (modulo `normFacts`)!
  match e with
  | .imm k =>
      let sc' := { sc with copyMap := sc.copyMap.insert x (.imm k), symMap := sc.symMap.insert x e }
      ([.assign x (.arg (.imm k))], sc', sg, fresh)
  | _ =>
      match match lookupGvn sc e with | some r => some r | none => lookupGvn sc eRaw with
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
                        match symAsArg sc sg rx with | some ax => some (.arg ax) | none => none
                      else if o == .and && w == .w64 && rx == ea && b == .imm k' then none
                      else match symAsArg sc sg rx with | some ax => some (.bin .and .w64 ax (.imm k')) | none => none
                  | .bin .shr .w64 rx (.imm s') =>
                      if o == .shr && w == .w64 && rx == ea && b == .imm s' then none
                      else match symAsArg sc sg rx with | some ax => some (.bin .shr .w64 ax (.imm s')) | none => none
                  | _ => none
            -- 1. Rotate peephole `(x >>> r) ||| (x <<< (w - r))` → `ror`
            let rot? : Option Rhs :=
              if o != .ror then
                match eRaw with
                | .bin .ror rw rx (.imm rc) =>
                    match symAsArg sc sg rx with | some ax => some (.bin .ror rw ax (.imm rc)) | none => none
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
                          match sc.addrMap.get? r with
                          | some m =>
                              if fitsI32 (m.disp + 1) then some (.addr { m with disp := m.disp + 1 })
                              else some (.addr { base := some (.v r), index := none, disp := 1 })
                          | none => some (.addr { base := some (.v r), index := none, disp := 1 })
                        else none
                    | _, _ => none
              else none
            match factFold? with | some r => some r | none => match rot? with | some r => some r | none => retag?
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

private def optLimbStmt (sc : GvnScope) (sg : SegOpt) (fresh : VReg) (r1 r2 : VReg)
    (op : LimbOp) : List Stmt × GvnScope × SegOpt × VReg :=
  let op1 := substLimb sc.copyMap op
  let (e1, e2) := match op1 with
    | .mulWide64 a b =>
        let ea := (argToSymSc sc a).norm; let eb := (argToSymSc sc b).norm
        (mkBin .mul .w64 ea eb, (SymExpr.mulHi ea eb).norm)
    | .divWide64 hi lo d =>
        let ehi := (argToSymSc sc hi).norm
        let elo := (argToSymSc sc lo).norm
        let ed := (argToSymSc sc d).norm
        ((SymExpr.divQ ehi elo ed).norm, (SymExpr.divR ehi elo ed).norm)
    | .addCarry64 a b c =>
        let ea := (argToSymSc sc a).norm
        let eb := (argToSymSc sc b).norm
        let ec := (argToSymSc sc c).norm
        ((SymExpr.addCLo ea eb ec).norm, (SymExpr.addCHi ea eb ec).norm)
    | .subBorrow64 a b c =>
        let ea := (argToSymSc sc a).norm
        let eb := (argToSymSc sc b).norm
        let ec := (argToSymSc sc c).norm
        ((SymExpr.subBLo ea eb ec).norm, (SymExpr.subBHi ea eb ec).norm)
    | .mulAddCarry64 a b acc carry =>
        let ea := (argToSymSc sc a).norm
        let eb := (argToSymSc sc b).norm
        let eacc := (argToSymSc sc acc).norm
        let ecarry := (argToSymSc sc carry).norm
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
    | _ => match lookupGvn sc e1 with | some r => some (.v r) | none => none
  let res2? : Option Arg := match e2 with
    | .imm k => some (.imm k)
    | _ => match lookupGvn sc e2 with | some r => some (.v r) | none => none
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

private def optStmt (sc : GvnScope) (sg : SegOpt) (fresh : VReg) (s : Stmt) :
    List Stmt × GvnScope × SegOpt × VReg :=
  match s with
  | .assign x r =>
      let r1 := substRhs sc.copyMap r
      match r1 with
      | .arg a =>
          let e := (argToSymSc sc a).norm
          let sc' := { sc with copyMap := sc.copyMap.insert x a, symMap := sc.symMap.insert x e }
          ([.assign x (.arg a)], sc', sg, fresh)
      | .addr m0 =>
          let m := foldAddrIndex sc sg m0
          let eRaw := (addrToSymSc sc m).norm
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
          let ea := (argToSymSc sc a).norm
          let eb := (argToSymSc sc b).norm
          let et := (argToSymSc sc t).norm
          let ef := (argToSymSc sc f).norm
          let e := (SymExpr.select c w ea eb et ef).norm
          let folded? : Option Arg :=
            if t == f then some t
            else match match condFromFacts sc.facts c w ea eb with
              | some r => some r
              | none => GvnRange.evalCond c w (GvnRange.argRange sc.rangeMap a) (GvnRange.argRange sc.rangeMap b) with
            | some true => some t
            | some false => some f
            | none => match e with | .imm k => some (.imm k) | _ => none
          match folded? with
          | some aRes =>
              let eRes := (argToSymSc sc aRes).norm
              let sc' := { sc with copyMap := sc.copyMap.insert x aRes, symMap := sc.symMap.insert x eRes }
              ([.assign x (.arg aRes)], sc', sg, fresh)
          | none =>
              match lookupGvn sc e with
              | some prev =>
                  let sc' := { sc with copyMap := sc.copyMap.insert x (.v prev), symMap := sc.symMap.insert x e }
                  ([.assign x (.arg (.v prev))], sc', sg, fresh)
              | none =>
                  let rng := GvnRange.join (GvnRange.argRange sc.rangeMap t) (GvnRange.argRange sc.rangeMap f)
                  let sc' := { sc with symMap := sc.symMap.insert x (capSym x e), rangeMap := sc.rangeMap.insert x rng, gvnMap := (e, x) :: sc.gvnMap }
                  ([.assign x (.select c w a b t f)], sc', sg, fresh)
      | .test c w a b =>
          let ea := (argToSymSc sc a).norm
          let eb := (argToSymSc sc b).norm
          let e := (SymExpr.test c w ea eb).norm
          let folded? : Option Word :=
            match match condFromFacts sc.facts c w ea eb with
              | some r => some r
              | none => GvnRange.evalCond c w (GvnRange.argRange sc.rangeMap a) (GvnRange.argRange sc.rangeMap b) with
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
                  let sc' := { sc with symMap := sc.symMap.insert x e, rangeMap := sc.rangeMap.insert x ⟨0, 1⟩, gvnMap := (e, x) :: sc.gvnMap }
                  ([.assign x (.test c w a b)], sc', sg, fresh)
      | .bsr64 a =>
          let ea := (argToSymSc sc a).norm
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
      | .load w ext m0 => optAssignLoad sc sg fresh x w ext m0
      | .bin o w a b => optAssignBin sc sg fresh x o w a b
  | .limb r1 r2 op => optLimbStmt sc sg fresh r1 r2 op
  | .store w m a =>
      let m' := foldAddrIndex sc sg (substAddr sc.copyMap m)
      let a' := substArg sc.copyMap a
      let addr := (addrToSymSc sc m').norm
      let ca := toConstAddrSc sc m'
      let val := (argToSymSc sc a').norm
      if isSelfStore sc.facts sc.memEq sg.smem w addr ca val then
        ([], sc, sg, fresh)
      else
        let smem' := SymMem.write sg.smem w addr ca val
        let storeVals' :=
          let kept := sg.storeVals.filter fun (sw, sca, _) => constAddrDisjoint w ca sw sca
          if ca.isSome then (w, ca, a') :: kept else kept
        let memEq0 := sc.memEq.filter fun mf => symAddrDisjointEx sc.facts mf.width mf.addr w addr
        let memEq' :=
          if ca.isSome && addr.isMemFree && memEq0.length < 32 then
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
        condFromFactsEx sc.facts .tnz .w64 (argToSymSc sc a).norm (.imm 1) == some true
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
        | _ => (s1, natSetInsertList s2 st.uses)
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
    | some k => termListContainsN (keep, k) == 1
    | none => false

/-- Optimize one block's body and terminator, returning the updated block, updated `fresh`,
and per-successor `(targetLabel, extraFacts, edgeArgs)` refinements for dominated children.
A terminator listed in `keep` is neither folded nor rewritten: its operands and edge arguments
still name registers the body defines, because GVN turns a redundant definition into a copy
rather than deleting it. -/
private def optBlockStmts : List Stmt → List Stmt → GvnScope → SegOpt → VReg →
    List Stmt × GvnScope × SegOpt × VReg
  | [], acc, scc, sgg, fr => (acc, scc, sgg, fr)
  | stmt :: rest, acc, scc, sgg, fr =>
      let (out, scc', sgg', fr') := optStmt scc sgg fr stmt
      let ld' := natSetInsertList sgg'.localDefs stmt.defs
      optBlockStmts rest (out.reverse ++ acc) scc' { sgg' with localDefs := ld' } fr'

private def mkMemFreeFact (cc : Cond) (ww : Width) (l r : SymExpr) (res : Bool) : List PFact :=
  if l.isMemFree && r.isMemFree then
    [{ cond := cc, width := ww, lhs := l, rhs := r, result := res }]
  else []

private def emitFoldedOvf (blk : Block) (body1 : List Stmt) (sc1 : GvnScope) (sg1 : SegOpt)
    (fresh1 : VReg) (o : Ovf) (x : VReg) (a b : Arg) (resSym : SymExpr) (edge : Edge) :
    Block × GvnScope × List (Label × List PFact × List Arg) × VReg :=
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

private def optBlock (keep : List Term) (or1Set : Src.NatSet) (sc : GvnScope) (fresh : VReg)
    (blk : Block) : Block × GvnScope × List (Label × List PFact × List Arg) × VReg :=
  let (revStmts, sc1, sg1, fresh1) := optBlockStmts blk.body.toList [] sc ({} : SegOpt) fresh
  let body1 := revStmts.reverse
  if termKept keep blk.term then
    match blk.term with
    | .br c w a b t f =>
        let ea := (argToSymSc sc1 a).norm
        let eb := (argToSymSc sc1 b).norm
        ({ blk with body := body1.toArray }, sc1,
         [(t.target, mkMemFreeFact c w ea eb true, t.args), (f.target, mkMemFreeFact c w ea eb false, f.args)], fresh1)
    | .brOvf o x a b ok ovf =>
        let resSym := ovfToSym o (argToSymSc sc1 a).norm (argToSymSc sc1 b).norm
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
      let ea := (argToSymSc sc1 a).norm
      let eb := (argToSymSc sc1 b).norm
      let condRes? : Option Bool :=
        match condFromFactsEx sc1.facts c w ea eb with
        | some v => some v
        | none => GvnRange.evalCond c w (GvnRange.argRange sc1.rangeMap a) (GvnRange.argRange sc1.rangeMap b)
      match condRes? with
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
            let fsT := mkMemFreeFact c2 w2 ea2 eb2 true ++ (if (c2, w2, ea2, eb2) != (c, w, ea, eb) then mkMemFreeFact c w ea eb true else [])
            let fsF := mkMemFreeFact c2 w2 ea2 eb2 false ++ (if (c2, w2, ea2, eb2) != (c, w, ea, eb) then mkMemFreeFact c w ea eb false else [])
            ({ blk with body := body1.toArray, term := .br c2 w2 a2 b2 t f }, sc1,
             [(t.target, fsT, t.args), (f.target, fsF, f.args)], fresh1)
  | .brOvf o x a b ok ovf =>
      let ea := (argToSymSc sc1 a).norm
      let eb := (argToSymSc sc1 b).norm
      let resSym := ovfToSym o ea eb
      let ovfRes? : Option Bool :=
        match ovfFromFacts sc1.facts o ea eb with
        | some v => some v
        | none => GvnRange.evalOvf o (GvnRange.argRange sc1.rangeMap a) (GvnRange.argRange sc1.rangeMap b)
      match ovfRes? with
      | some false => emitFoldedOvf blk body1 sc1 sg1 fresh1 o x a b resSym ok
      | some true => emitFoldedOvf blk body1 sc1 sg1 fresh1 o x a b resSym ovf
      | none =>
          if ok == ovf then emitFoldedOvf blk body1 sc1 sg1 fresh1 o x a b resSym ok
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
            match cancel? with
            | some (a', b') =>
                let x' := fresh1
                let taggedSym := mkAdd64 resSym (.imm 1)
                let sc2 :=
                  { sc1 with
                    symMap := (sc1.symMap.insert x resSym).insert x' taggedSym
                    gvnMap := (taggedSym, x') :: sc1.gvnMap }
                ({ blk with body := body1.toArray, term := .brOvf .addC x' a' b' ok ovf }, sc2,
                 [(ok.target, [], ok.args), (ovf.target, [], ovf.args)], fresh1 + 1)
            | none =>
                let sc2 := { sc1 with symMap := sc1.symMap.insert x resSym, gvnMap := (resSym, x) :: sc1.gvnMap }
                ({ blk with body := body1.toArray, term := .brOvf o x a b ok ovf }, sc2,
                 [(ok.target, [], ok.args), (ovf.target, [], ovf.args)], fresh1)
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
    mapRangeArr n fun h =>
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
private def inferLoopStoresWith (F : Func) (doms : FastDom) (preds : Array (List Label)) :
    Array (Option LoopStoreInfo) :=
  let n := F.blocks.size
  if n ≤ 1 then Array.replicate n none
  else
    let rec bfs : Nat → List Label → Src.NatSet → Src.NatSet
      | 0, _, seen => seen
      | _, [], seen => seen
      | fuel + 1, b :: work, seen =>
          let ps := (preds[b]?.getD []).filter fun p => !seen.contains p
          let seen' := natSetInsertList seen ps
          bfs fuel (ps ++ work) seen'
    mapRangeArr n fun h =>
      let backs := (preds[h]?.getD []).filter fun b => doms.dominates h b
      if h == 0 || backs.isEmpty then none
      else
        let start := backs.filter fun b => b != h
        let init := start.foldl (fun s b => s.insert b) (Src.NatSet.ofList [h])
        let nodeSet := bfs (n * n + 2) start init
        let nodes := (listMapFst nodeSet.toList)
        if nodes.length > 24 then none
        else
          let hasCall := nodes.any fun b =>
            match F.blocks[b]? with
            | some blk => bodyHasCall blk.body
            | none => false
          if hasCall then none
          else
            let upper? : Option (VReg × Arg × Bool) :=
              match findLoopUpper F preds nodeSet none h 3 with | some (_, iv, lim, isSt) => some (iv, lim, isSt) | none => none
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
        let limSym := (argToSymSc sc limArg).norm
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
        let limSym := (argToSymSc sc limArg).norm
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
      let sa := (addrToSymSc sc sm).norm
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
private def collectMergeStores (F : Func) (doms : FastDom) (predsList : Array (List Label))
    (dom ch : Label) : Option (List (Width × Addr) × List (VReg × Arg)) :=
  let ps := predsList[ch]?.getD []
  if ps.isEmpty || ps.any (fun p => doms.dominates ch p) then none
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
              if bodyHasCall blk.body then none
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
private def mergeSurvivingMemEq (F : Func) (doms : FastDom) (predsList : Array (List Label))
    (sc : GvnScope) (dom ch : Label) : List MemFact :=
  if sc.memEq.isEmpty then []
  else match collectMergeStores F doms predsList dom ch with
  | none => []
  | some ([], _) => sc.memEq
  | some (stores, shrDefs) =>
      let localShrs : Src.NatMap SymExpr :=
        shrDefs.foldl (init := .leaf) fun m (r, a) =>
          m.insert r (mkBin .shr .w64 (argToSymSc sc (substArg sc.copyMap a)) (.imm 1))
      let storeSyms := stores.map fun (sw, sm) =>
        let sm1 := foldConstIndex sc.copyMap (substAddr sc.copyMap sm)
        (sw, (addrToSymScShr sc localShrs sm1).norm)
      sc.memEq.filter fun mf =>
        storeSyms.all fun (sw, sa) => symAddrDisjointEx sc.facts mf.width mf.addr sw sa

/-- For a multi-predecessor block `ch`, find parameters whose incoming argument is identical across
every predecessor edge (after substituting dominating copies `copyMap`) and strictly dominates `ch`. -/
private def identicalMergeParams (F : Func) (doms : FastDom) (defMap : Src.NatMap Label)
    (predsList : Array (List Label)) (copyMap : Src.NatMap Arg) (ch : Label) :
    List (VReg × Arg) :=
  match F.blocks[ch]? with
  | none => []
  | some chBlk =>
      if chBlk.params.isEmpty then []
      else
        let ps := dedupNatFirst (predsList[ch]?.getD [])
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
                  | some db => db != ch && doms.dominates db ch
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
def gvnPassFunc (F : Func) (keep : List Term := []) (sums : Array (Option CallSummary) := noCallSums) :
    Func :=
  let n := F.blocks.size
  if n == 0 then F
  else
    let doms := FastDom.ofFunc F
    let predsList := F.preds
    let defMap := defBlockMap F
    let children := doms.domTreeChildren
    let preds := F.predCounts
    let fresh0 := nextFreshVReg F
    let or1Set := or1OnlyUses F
    let oddSums := sums.map (·.map (·.odd))
    let blockParities := inferBlockParities F oddSums
    let blockSumInvs := inferBlockSumInvs F
    let loopStores := inferLoopStoresWith F doms predsList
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
                                let ea := (argToSymSc sc1 a).norm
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
                      let nonBack := ps.filter fun p => !doms.dominates ch p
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
                      let ea := (argToSymSc sc1 a).norm
                      { s with copyMap := s.copyMap.insert p a, symMap := s.symMap.insert p ea }
                dfs fuel ch scChild bsAcc frAcc
    let (bsFinal, _) := dfs (n + 1) 0 { oddSums } F.blocks fresh0
    { F with blocks := bsFinal }

/-! ## Intra-block Dead Store Elimination (DSE) -/

/-- Backward DSE over one call-free segment, given symbolic register map `symMap` before
each statement. Mirrors `SymMem.write` / `dropShadowed` / `readAux` exactly. -/
private def dseSegment (sym0 : Src.NatMap SymExpr) (stmts : List Stmt) : List Stmt :=
  -- Forward pass: attach `(stmt, ca?)` where `ca?` is the `ConstAddr` for `.load`/`.store`
  let (_, annotatedRev) := stmts.foldl (init := (sym0, ([] : List (Stmt × Option (Width × Option ConstAddr)))))
    fun (m, acc) s =>
      match s with
      | .assign x (.load w _ addr) =>
          let ca := toConstAddrEnv m addr
          (m.insert x (.reg x), (s, some (w, ca)) :: acc)
      | .assign x r =>
          let e := match r with
            | .arg a => (argToSymEnv m a).norm
            | .bin o w a b => mkBin o w (argToSymEnv m a).norm (argToSymEnv m b).norm
            | .addr ad => (addrToSymEnv m ad).norm
            | _ => .reg x
          (m.insert x (capSym x e), (s, none) :: acc)
      | .limb r1 r2 _ =>
          ((m.insert r1 (.reg r1)).insert r2 (.reg r2), (s, none) :: acc)
      | .store w addr _ =>
          let ca := toConstAddrEnv m addr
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
    let u1 := natSetInsertList u blk.term.uses
    let u2 := natSetInsertList u1 blk.term.edgeUses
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
    let (reach, visCount) := fastReachable F
    if visCount == n then F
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
registers unchanged. Prevents exponential `3^N` growth of `Func.defBound` across repeated
structural rewrites. -/
def compactVRegs (F : Func) : Func :=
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
  if maxDef < thresh then F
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
    { F with blocks := F.blocks.map fun blk =>
        { blk with
          params := blk.params.map mr
          body := blk.body.map mstmt
          term := mterm blk.term } }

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
private def asMulWide64 : Stmt → Option (VReg × VReg × Arg × Arg)
  | .limb lo hi (.mulWide64 a b) => some (lo, hi, a, b)
  | _ => none

private def asAddCarry0 : Stmt → Option (VReg × VReg × VReg × Arg)
  | .limb lo hi (.addCarry64 (.v x) y (.imm 0)) => some (lo, hi, x, y)
  | _ => none

private def asAdd64Stmt : Stmt → Option (VReg × Arg × Arg)
  | .assign dst (.bin .add .w64 u v) => some (dst, u, v)
  | _ => none

private def fuseMulAddCarryLoop (uses : Src.NatMap Nat) : Nat → List Stmt → List Stmt
  | 0, xs => xs
  | _, [] => []
  | fuel + 1, s0 :: r0 =>
      match asMulWide64 s0 with
      | none => s0 :: fuseMulAddCarryLoop uses fuel r0
      | some (pLo, pHi, a, b) =>
          let fused5 : Option (Stmt × List Stmt) :=
            match r0 with
            | s1 :: s2 :: s3 :: s4 :: rest =>
                match asAddCarry0 s1, asAddCarry0 s2, asAdd64Stmt s3, asAdd64Stmt s4 with
                | some (s1r, c1, pLo', acc), some (lo, c2, s1', carry), some (h1, u1, v1), some (hi, u2, v2) =>
                    if pLo' == pLo && s1' == s1r && carry != .imm 0 &&
                       isAddPair u1 v1 pHi c1 && isAddPair u2 v2 h1 c2 &&
                       pLo != pHi && s1r != c1 && lo != c2 && lo != hi &&
                       pLo != s1r && pLo != c1 && pHi != s1r && pHi != c1 &&
                       !argUsesReg acc pLo && !argUsesReg acc pHi &&
                       !argUsesReg carry pLo && !argUsesReg carry pHi &&
                       !argUsesReg carry s1r && !argUsesReg carry c1 &&
                       uses.getD pLo 0 == 1 && uses.getD pHi 0 == 1 &&
                       uses.getD s1r 0 == 1 && uses.getD c1 0 == 1 &&
                       uses.getD c2 0 == 1 && uses.getD h1 0 == 1 then
                      some (.limb lo hi (.mulAddCarry64 a b acc carry), rest)
                    else none
                | _, _, _, _ => none
            | _ => none
          match fused5 with
          | some (st, rest) => st :: fuseMulAddCarryLoop uses fuel rest
          | none =>
              let fused3 : Option (Stmt × List Stmt) :=
                match r0 with
                | s1 :: s2 :: rest =>
                    match asAddCarry0 s1, asAdd64Stmt s2 with
                    | some (lo, c1, pLo', acc), some (hi, u1, v1) =>
                        if pLo' == pLo && isAddPair u1 v1 pHi c1 &&
                           pLo != pHi && lo != c1 && lo != hi &&
                           !argUsesReg acc pLo && !argUsesReg acc pHi &&
                           uses.getD pLo 0 == 1 && uses.getD pHi 0 == 1 && uses.getD c1 0 == 1 then
                          some (.limb lo hi (.mulAddCarry64 a b acc (.imm 0)), rest)
                        else none
                    | _, _ => none
                | _ => none
              match fused3 with
              | some (st, rest) => st :: fuseMulAddCarryLoop uses fuel rest
              | none => s0 :: fuseMulAddCarryLoop uses fuel r0

def fuseMulAddCarryStmts (uses : Src.NatMap Nat) (xs : List Stmt) : List Stmt :=
  fuseMulAddCarryLoop uses xs.length xs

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
  let doms := FastDom.ofFunc F
  let preds := F.preds
  (List.range n).foldl (init := .leaf) fun acc h =>
    if h == 0 then acc
    else
      let backs := (preds[h]?.getD []).filter fun b => doms.dominates h b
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
      { F with blocks := mapRangeArr n fun b =>
          let blk := F.blocks[b]!
          if coldMarks.contains b then { blk with cold := true } else blk }

/-! ## Validated little-endian byte load/store widening (`widenMemOpsFunc`) -/

private structure WideLoadTree where
  epoch : Nat
  base : Option Base
  index : Option (VReg × X86.Scale)
  baseDisp : Int
  mask : Nat
  deriving BEq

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
          match match tryW .w64 with | some r => some r | none => match tryW .w32 with | some r => some r | none => tryW .w16 with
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
    if isNatMapLeaf delSet && isNatMapLeaf repMap then seg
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

/-- Combined mask-narrowing + GVN + DSE + LE load/store widening + DCE + `mulAddCarry64` fusion +
non-loop cold-OOB marking + unreachable-block pruning pass on one function.
Repeats `gvnPassFunc + pruneUnreachable` up to 3 times whenever dead arms were pruned, so newly
exposed single-predecessor blocks immediately receive full fact/copy/memory forwarding. -/
def gvnFunc (F : Func) (keep : List Term := []) (sums : Array (Option CallSummary) := noCallSums) :
    Func :=
  let F0 := elimRedundantMasksFunc F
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


end Gvn

namespace TagUnswitch

open IxCC
open IxCC.Lir (VReg Label Arg Addr Base Rhs LimbOp Stmt Edge Term Block Func Program)
open IxCC.Bootstrap.SelfHost.LirOptClean (naturalLoopNodes defBlockMap nextFreshVReg insertPreheader shiftEdgeTargets
  shiftTermTargets findLoopUpper gvnFunc hoistDiamondBceFunc checkFuncWithPlan inferFuncPlan)

def maxLoopBlocks : Nat := 96
def maxRegionBlocks : Nat := 320
def maxRegionTotal : Nat := 512
def maxEntryBlocks : Nat := 1000
def maxGuards : Nat := 4
def maxGrowth : Nat := 160

/-- `Lir.Opt.maxLocalOptBlocks` (`Driver.lean` imports this file, so it cannot be used here;
`Driver.lean` checks the two are equal). -/
def maxFuncBlocks : Nat := 6000

/-- `Lir.Opt.isTrivialStub` (same reason; `Driver.lean` checks the two agree). -/
def trivialStub (F : Func) : Bool :=
  F.blocks.size == 0 || (F.blocks.size == 1 && F.blocks[0]!.body.isEmpty) ||
  (F.params.isEmpty && F.blocks.size > 1600 &&
    !(List.range F.blocks.size).any fun b =>
      match F.blocks[b]? with
      | some blk => blk.term.edges.any fun e => decide (e.target ≤ b)
      | none => false)

/-! ## Renaming the copied region -/

def rv (m : Src.NatMap VReg) (x : VReg) : VReg := m.getD x x

def rArg (m : Src.NatMap VReg) : Arg → Arg
  | .v x => .v (rv m x)
  | .imm w => .imm w

def rAddr (m : Src.NatMap VReg) (ad : Addr) : Addr :=
  { ad with
    base := match ad.base with
      | some (.v x) => some (.v (rv m x))
      | b => b
    index := ad.index.map fun (x, s) => (rv m x, s) }

def rRhs (m : Src.NatMap VReg) : Rhs → Rhs
  | .arg a => .arg (rArg m a)
  | .bin o w a b => .bin o w (rArg m a) (rArg m b)
  | .load w e ad => .load w e (rAddr m ad)
  | .addr ad => .addr (rAddr m ad)
  | .select c w a b t f => .select c w (rArg m a) (rArg m b) (rArg m t) (rArg m f)
  | .test c w a b => .test c w (rArg m a) (rArg m b)
  | .bsr64 a => .bsr64 (rArg m a)

def rLimb (m : Src.NatMap VReg) : LimbOp → LimbOp
  | .mulWide64 a b => .mulWide64 (rArg m a) (rArg m b)
  | .divWide64 hi lo d => .divWide64 (rArg m hi) (rArg m lo) (rArg m d)
  | .addCarry64 a b c => .addCarry64 (rArg m a) (rArg m b) (rArg m c)
  | .subBorrow64 a b c => .subBorrow64 (rArg m a) (rArg m b) (rArg m c)
  | .mulAddCarry64 a b acc c => .mulAddCarry64 (rArg m a) (rArg m b) (rArg m acc) (rArg m c)

def rStmt (m : Src.NatMap VReg) : Stmt → Stmt
  | .assign x r => .assign (rv m x) (rRhs m r)
  | .limb r1 r2 op => .limb (rv m r1) (rv m r2) (rLimb m op)
  | .store w ad a => .store w (rAddr m ad) (rArg m a)
  | .call rs f as => .call (rs.map (rv m)) f (as.map (rArg m))

/-- An edge relabelled by `lab`, its arguments renamed by `m`. -/
def rEdge (m : Src.NatMap VReg) (lab : Label → Label) (e : Edge) : Edge :=
  { target := lab e.target, args := e.args.map (rArg m) }

def rTerm (m : Src.NatMap VReg) (lab : Label → Label) : Term → Term
  | .jump e => .jump (rEdge m lab e)
  | .br c w a b t f => .br c w (rArg m a) (rArg m b) (rEdge m lab t) (rEdge m lab f)
  | .brOvf o x a b ok ovf =>
      .brOvf o (rv m x) (rArg m a) (rArg m b) (rEdge m lab ok) (rEdge m lab ovf)
  | .ret as => .ret (as.map (rArg m))
  | .tail f as => .tail f (as.map (rArg m))
  | .fail r => .fail r
  | .trap => .trap

/-! ## The transformation -/

/-- The register a terminator tests for the empty-array immediate (`br tnz/tz arr, 1`). -/
def tagTest? : Term → Option VReg
  | .br .tnz .w64 (.v a) (.imm 1) _ _ => some a
  | .br .tz .w64 (.v a) (.imm 1) _ _ => some a
  | _ => none

/-- Whether `s` loads or stores at an address whose base is `x`. -/
def accessesBase (x : VReg) (s : Stmt) : Bool :=
  let baseIs (m : Addr) : Bool := match m.base with
    | some (.v y) => y == x
    | _ => false
  match s with
  | .assign _ (.load _ _ m) => baseIs m
  | .store _ m _ => baseIs m
  | _ => false

/-- Whether `s` stores at an address whose base is `x`. -/
def storesToBase (x : VReg) (s : Stmt) : Bool :=
  match s with
  | .store _ m _ => match m.base with
    | some (.v y) => y == x
    | _ => false
  | _ => false

/-- The loop headers of `F`, innermost (highest label) first. -/
def loopHeaders (F : Func) : List Label :=
  let n := F.blocks.size
  let doms := FastDom.ofFunc F
  let preds := F.preds
  ((List.range n).filter fun h =>
    h > 0 && (preds[h]?.getD []).any fun b => doms.dominates h b).reverse

/-- Loop blocks reachable from header `h` along the pointer-even and in-bounds arms of array
tag/length guards inside `loopNodes`. Any `.call` strictly outside this set lies on an
out-of-bounds or scalar fallback arm and vanishes once loop versioning folds the guard. -/
def inBoundsLoopNodes (F : Func) (loopNodes : Src.NatSet) (loopList : List Label) (h : Label) :
    Src.NatSet :=
  let rawLens : Src.NatSet := loopList.foldl (init := .leaf) fun acc b =>
    match F.blocks[b]? with
    | none => acc
    | some blk => blk.body.foldl (init := acc) fun s st =>
        match st with
        | .assign r (.load .w64 .zero { base := some (.v _), index := none, disp := 8 }) => s.insert r
        | _ => s
  let tagLens0 : Src.NatSet := loopList.foldl (init := rawLens) fun acc b =>
    match F.blocks[b]? with
    | none => acc
    | some blk => blk.body.foldl (init := acc) fun s st =>
        match st with
        | .assign t (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
            if l1 == l2 && rawLens.contains l1 then s.insert t else s
        | _ => s
  let lenRegs : Src.NatSet := loopList.foldl (init := tagLens0) fun acc b =>
    match F.blocks[b]? with
    | none => acc
    | some blk => blk.term.edges.foldl (init := acc) fun s e =>
        if !loopNodes.contains e.target then s
        else match F.blocks[e.target]? with
        | none => s
        | some tb => (tb.params.zip e.args).foldl (init := s) fun s' (p, a) =>
            match a with
            | .v r => if tagLens0.contains r then s'.insert p else s'
            | _ => s'
  let rec bfs : Nat → List Label → Src.NatSet → Src.NatSet
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, b :: work, seen =>
        if seen.contains b || !loopNodes.contains b then bfs fuel work seen
        else
          let nexts : List Label := match F.blocks[b]? with
            | none => []
            | some blk =>
                match blk.term with
                | .br .tnz .w64 (.v _) (.imm 1) _ evenE => [evenE.target]
                | .br .tz .w64 (.v _) (.imm 1) evenE _ => [evenE.target]
                | .br .ult .w64 _ (.v lr) inB _ =>
                    if lenRegs.contains lr then [inB.target] else listMapEdgeTarget blk.term.edges
                | .br .uge .w64 _ (.v lr) _ inB =>
                    if lenRegs.contains lr then [inB.target] else listMapEdgeTarget blk.term.edges
                | .br .ugt .w64 (.v lr) _ inB _ =>
                    if lenRegs.contains lr then [inB.target] else listMapEdgeTarget blk.term.edges
                | .br .ule .w64 (.v lr) _ _ inB =>
                    if lenRegs.contains lr then [inB.target] else listMapEdgeTarget blk.term.edges
                | _ => listMapEdgeTarget blk.term.edges
          let filt := nexts.filter fun t => t != h && loopNodes.contains t
          bfs fuel (filt ++ work) (seen.insert b)
  bfs (loopList.length * 4 + 4) [h] .leaf

/-- Unswitch the loop at header `h`, which must have a dedicated preheader `ph`. Returns the new
function with `(cut, delta)`: every old label `≥ cut` moved up by `delta`. Errors: `some loopNodes`
when the loop qualifies but has no dedicated preheader, `none` when it does not qualify. -/
def unswitchCore (F : Func) (h : Label) : Except (Option Src.NatSet) (Func × Nat × Nat) :=
  let n := F.blocks.size
  if h == 0 || h ≥ n then .error (none)
  else
    let doms := FastDom.ofFunc F
    let preds := F.preds
    let backSrcs := (preds[h]?.getD []).filter fun b => doms.dominates h b
    if backSrcs.isEmpty then .error (none)
    else
      let loopNodes := naturalLoopNodes n preds h backSrcs
      let loopList := sortNat (listMapFst loopNodes.toList)
      let hotCount (bs : List Label) : Nat :=
        bs.countP fun b => match F.blocks[b]? with
          | some blk => !blk.cold
          | none => true
      if loopList.length > maxRegionTotal then .error (none)
      else
        match F.blocks[h]? with
        | none => .error (none)
        | some hdr =>
          if hdr.cold then .error (none)
          else
            let blocksOf : List Block := getBlocksList F loopList
            if blocksOf.length != loopList.length then .error (none)
            else
              let inBSet := inBoundsLoopNodes F loopNodes loopList h
              let inBList := loopList.filter inBSet.contains
              if hotCount inBList > maxLoopBlocks then .error (none)
              else
                let inBBlocks : List Block := getBlocksList F inBList
                if inBBlocks.any (fun blk => bodyHasCall blk.body) then .error (none)
                else
                  let defMap := defBlockMap F
                  let above (x : VReg) : Bool :=
                    match defMap.get? x with
                    | some db => db != h && doms.dominates db h
                    | none => false
                  let accessed (x : VReg) : Bool := inBBlocks.any fun blk => blk.body.any (accessesBase x)
                  let arrs := ((dedupNatFirst (inBBlocks.filterMap fun blk => tagTest? blk.term)).filter fun a =>
                    above a && accessed a).take maxGuards
                  if arrs.isEmpty then .error (none)
                  else
                    if !(arrs.any (fun a => inBBlocks.any fun blk => blk.body.any (storesToBase a))) then .error (none)
                    else
                      let outside := dedupNatFirst ((preds[h]?.getD []).filter fun p => !loopNodes.contains p)
                      let dedicated? : Option (Label × Edge) :=
                        match outside with
                        | [ph] =>
                          match F.blocks[ph]? with
                          | some phBlk =>
                            match phBlk.term with
                            | .jump e => if e.target == h && ph < h then some (ph, e) else none
                            | _ => none
                          | none => none
                        | _ => none
                      match dedicated? with
                      | none => if outside.isEmpty then .error none else .error (some loopNodes)
                      | some (ph, eToH) =>
                        match F.blocks[ph]? with
                        | none => .error none
                        | some phBlk =>
                        let region := (List.range n).filter fun b => doms.dominates h b
                        if hotCount region > maxRegionBlocks || region.length > maxRegionTotal then .error none
                        else
                        -- Collect constant-offset disjointness pairs `(src, dst, maxEnd)` when a unique guarded array
                        -- `dst` has ≥ 2 constant-offset stores (`disp ≥ 24`) in `region` and another guarded `src` has
                        -- ≥ 2 header loads `[src + 8]` (so `src - dst ∈ [maxEnd, 2^64 - 24]` keeps `[src + 8]` alive
                        -- across straight-line constant-offset round/block writes inside the versioned region).
                        let regionBlocks := getBlocksList F region
                        let storedArrs := arrs.filter fun a => regionBlocks.any fun blk => blk.body.any (storesToBase a)
                        let disjPairs : List (VReg × VReg × Nat) :=
                          match storedArrs with
                          | [dst] =>
                              let constStores := regionBlocks.flatMap fun blk =>
                                blk.body.toList.filterMap fun
                                  | .store w m _ =>
                                      match m.base, m.index with
                                      | some (.v b), none =>
                                          if b == dst && m.disp ≥ 24 && m.disp.toNat + w.bytes < 2 ^ 31 then
                                            some (m.disp.toNat + w.bytes)
                                          else none
                                      | _, _ => none
                                  | _ => none
                              if constStores.length < 2 then []
                              else
                                let maxEnd := constStores.foldl max 0
                                let hdrCount (src : VReg) : Nat :=
                                  regionBlocks.foldl (init := 0) fun acc blk =>
                                    acc + blk.body.toList.countP fun
                                      | .assign _ (.load .w64 .zero { base := some (.v a), index := none, disp := 8 }) => a == src
                                      | _ => false
                                let maxPairs := (6 - arrs.length) / 2
                                (arrs.filter fun s => s != dst && hdrCount s ≥ 2).take maxPairs |>.map fun s => (s, dst, maxEnd)
                          | _ => []
                        -- Layout (labels after the change): the guard chain and the hops back into the original
                        -- loop are inserted right after `ph`, so every entry into the original loop stays a forward
                        -- edge (`inferFuncPlan` follows only forward relays into a loop header); everything from
                        -- `ph + 1` on moves up by `delta`. The hop into the copy and the copy are appended.
                        let k := arrs.length
                        let totalG := k + 2 * disjPairs.length
                        let cut := ph + 1
                        let delta := 2 * totalG - 1
                        let shift (l : Label) : Label := if l ≥ cut then l + delta else l
                        let gLabel (i : Nat) : Label := if i == 0 then ph else cut + i - 1
                        let hopOrig (i : Nat) : Label := cut + (totalG - 1) + i
                        let hopFast : Label := n + delta
                        let fastBase : Label := n + delta + 1
                        let fastLab : Src.NatMap Label :=
                          region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert (shift b) (fastBase + i)
                        let lab (l : Label) : Label := fastLab.getD l l
                        let defs := (region.flatMap fun b => match F.blocks[b]? with
                          | some blk => blk.defs
                          | none => []) |> dedupNatFirst
                        let (ren, frAfterRen) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), nextFreshVReg F))
                          fun (m, fr) v => (m.insert v fr, fr + 1)
                        let eToH' : Edge := shiftEdgeTargets cut delta eToH
                        let nextOf (i : Nat) : Edge :=
                          if i + 1 < totalG then { target := gLabel (i + 1) } else { target := hopFast }
                        let hi24 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 64 - 24)
                        let tagGuards : List (Array Stmt × Term) :=
                          arrs.zipIdx.map fun (a, i) =>
                            (#[], .br .tz .w64 (.v a) (.imm 1) (nextOf i) { target := hopOrig i })
                        let disjGuards : List (Array Stmt × Term) :=
                          disjPairs.zipIdx.flatMap fun ((src, dst, maxEnd), j) =>
                            let idxA := k + 2 * j
                            let idxB := k + 2 * j + 1
                            let dReg := frAfterRen + j
                            [(#[.assign dReg (.bin .sub .w64 (.v src) (.v dst))],
                              .br .uge .w64 (.v dReg) (.imm (UInt64.ofNat maxEnd)) (nextOf idxA) { target := hopOrig idxA }),
                             (#[],
                              .br .ule .w64 (.v dReg) (.imm hi24) (nextOf idxB) { target := hopOrig idxB })]
                        let allGuards := tagGuards ++ disjGuards
                        let shifted (blk : Block) : Block := { blk with term := shiftTermTargets cut delta blk.term }
                        let before : List Block := (List.range cut).filterMap fun b =>
                          if b == ph then
                            match allGuards with
                            | (gb, gt) :: _ => some { phBlk with body := phBlk.body ++ gb, term := gt }
                            | [] => some phBlk
                          else F.blocks[b]?.map shifted
                        let gBlocks : List Block := (allGuards.drop 1).map fun (gb, gt) =>
                          { params := [], body := gb, term := gt, cold := phBlk.cold }
                        let oBlocks : List Block := (List.range totalG).map fun _ =>
                          { params := [], body := #[], term := .jump eToH', cold := true }
                        let after : List Block := (List.range (n - cut)).filterMap fun d => F.blocks[cut + d]?.map shifted
                        let fBlock : Block :=
                          { params := [], body := #[], term := .jump { eToH' with target := lab (shift h) },
                            cold := phBlk.cold }
                        let fast : List Block := region.filterMap fun b => F.blocks[b]?.map fun blk =>
                          { params := blk.params.map (rv ren), body := blk.body.map (rStmt ren)
                            term := rTerm ren lab (shiftTermTargets cut delta blk.term), cold := blk.cold }
                        .ok ({ F with blocks := (before ++ gBlocks ++ oBlocks ++ after ++ [fBlock] ++ fast).toArray },
                          cut, delta)

/-- `unswitchCore`, inserting a dedicated preheader first when the loop qualifies but lacks one. -/
def unswitchAt (F : Func) (h : Label) : Option (Func × Nat × Nat) :=
  match unswitchCore F h with
  | .ok r => some r
  | .error none => none
  | .error (some loopNodes) =>
    -- `insertPreheader` moves every label `≥ h` up by one; the core's own move follows.
    let (F', _) := insertPreheader F h loopNodes
    match unswitchCore F' (h + 1) with
    | .ok r => some r
    | .error _ => none

/-- The loops at `hs` (labels of the original function, innermost first, so a preheader inserted
for one never moves the next), each unswitched once; `adj` maps an original label to its label
in `cur`. -/
def unswitchLoops (limit : Nat) (adj : List (Label × Nat)) : List Label → Func → Func
  | [], cur => cur
  | h :: rest, cur =>
    if cur.blocks.size > limit then cur
    else match unswitchAt cur (applyShifts adj h) with
      | some (G, cut, delta) =>
        unswitchLoops limit (adj ++ [(cut, delta)]) rest G
      | none => unswitchLoops limit adj rest cur

/-- Blocks reachable from `start` in `F`, in ascending label order. -/
def reachableFrom (F : Func) (start : Label) : List Label :=
  let n := F.blocks.size
  let rec go : Nat → List Label → Src.NatSet → Src.NatSet
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, l :: work, seen =>
        if l ≥ n || seen.contains l then go fuel work seen
        else
          let seen' := seen.insert l
          let succs := match F.blocks[l]? with
            | some blk => listMapEdgeTarget blk.term.edges
            | none => []
          go fuel (succs ++ work) seen'
  let seen := go (n * 4 + 1) [start] .leaf
  sortNat (listMapFst seen.toList)

/-- Straight-line entry pointer-tag (and constant-offset base-disjointness) unswitching for
call-free loop-free functions with repeated array parameter tag tests (`br tnz/tz arr, 1`) and
at least one store into a guarded array. Inserts `br tz arr, 1` guards (plus `src - dst` modular
interval disjointness guards when one guarded array receives only constant-offset element stores)
at entry, routing into a renamed clone of the reachable region where tag checks, disjoint header
reloads, and redundant traps fold away under `gvnFunc`. -/
def unswitchEntry (F : Func) : Option Func :=
  let n := F.blocks.size
  if n < 2 || n > maxEntryBlocks then none
  else
    if F.blocks.any (fun blk => bodyHasCall blk.body) then none
    else
      match F.blocks[0]? with
      | none => none
      | some b0 =>
        if b0.cold || !b0.body.isEmpty then none
        else
          match (
              match b0.term with
              | .jump e => some (e, none, true)
              | .br .tnz .w64 (.v a0) (.imm 1) _ f => some (f, some a0, false)
              | .br .tz .w64 (.v a0) (.imm 1) t _ => some (t, some a0, false)
              | _ => none) with
          | none => none
          | some (eEntry, alreadyEven?, isJump) =>
            let region := reachableFrom F eEntry.target
            if region.isEmpty || region.contains 0 then none
            else
              let regionBlocks := getBlocksList F region
              if regionBlocks.length != region.length then none
              else
                let testCount (x : VReg) : Nat := regionBlocks.countP fun blk => tagTest? blk.term == some x
                let accessed (x : VReg) : Bool := regionBlocks.any fun blk => blk.body.any (accessesBase x)
                let candParams := (dedupNatFirst F.params).filter fun p =>
                  alreadyEven? != some p && accessed p && testCount p ≥ 2
                let rec insertDesc (x : VReg) (cx : Nat) : List (VReg × Nat) → List (VReg × Nat)
                  | [] => [(x, cx)]
                  | (y, cy) :: rest => if cx ≥ cy then (x, cx) :: (y, cy) :: rest else (y, cy) :: insertDesc x cx rest
                let ranked := listMapFst (candParams.foldl (init := ([] : List (VReg × Nat))) fun acc p => insertDesc p (testCount p) acc)
                let arrs := ranked.take maxGuards
                if arrs.isEmpty then none
                else
                  let allGuarded : List VReg := match alreadyEven? with | some a0 => a0 :: arrs | none => arrs
                  let totalTests : Nat := allGuarded.foldl (fun acc x => acc + testCount x) 0
                  if totalTests < 4 then none
                  else
                    let storedGuarded := allGuarded.filter fun a =>
                      regionBlocks.any fun blk => blk.body.any (storesToBase a)
                    if storedGuarded.isEmpty then none
                    else
                      let disjPairs : List (VReg × VReg × Nat) :=
                        match storedGuarded with
                        | [dst] =>
                            let allStores := regionBlocks.flatMap fun blk =>
                              blk.body.toList.filterMap fun | .store w m _ => some (w, m) | _ => none
                            let constRange? : Option Nat :=
                              allStores.foldl (init := some 0) fun acc (w, m) =>
                                match acc, m.base, m.index with
                                | some mx, some (.v b), none =>
                                    if b == dst && m.disp ≥ 24 then
                                      let endOff := m.disp.toNat + w.bytes
                                      if endOff < 2 ^ 31 then some (max mx endOff) else none
                                    else none
                                | _, _, _ => none
                            match constRange? with
                            | some maxEnd =>
                                if maxEnd ≥ 24 then
                                  let hasHdrLoad (src : VReg) : Bool :=
                                    regionBlocks.any fun blk => blk.body.any fun
                                      | .assign _ (.load .w64 .zero { base := some (.v a), index := none, disp := 8 }) => a == src
                                      | _ => false
                                  let maxPairs := (7 - arrs.length) / 2
                                  (allGuarded.filter fun s => s != dst && hasHdrLoad s).take maxPairs |>.map fun s => (s, dst, maxEnd)
                                else []
                            | none => []
                        | _ => []
                      let k := arrs.length
                      let totalG := k + 2 * disjPairs.length
                      let cut : Label := 1
                      -- Insert `gBlocks` followed by `totalG` cold relay blocks `oBlocks` (`jump eEntry'`) so no guard
                      -- creates a critical edge into `shift eEntry.target`.
                      let delta : Nat := if isJump then 2 * totalG - 1 else 2 * totalG
                      let gLabel (i : Nat) : Label := if isJump then i else 1 + i
                      let hopOrig (i : Nat) : Label := (if isJump then totalG else 1 + totalG) + i
                      let shift (l : Label) : Label := if l ≥ cut then l + delta else l
                      let fastBase : Label := n + delta
                      let fastLab : Src.NatMap Label :=
                        region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert (shift b) (fastBase + i)
                      let lab (l : Label) : Label := fastLab.getD l l
                      let defs := dedupNatFirst (regionBlocks.flatMap Block.defs)
                      let (ren, frAfterRen) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), nextFreshVReg F))
                        fun (m, fr) v => (m.insert v fr, fr + 1)
                      let eEntry' : Edge := shiftEdgeTargets cut delta eEntry
                      let nextOf (i : Nat) : Edge :=
                        if i + 1 < totalG then { target := gLabel (i + 1) } else { eEntry' with target := lab (shift eEntry.target) }
                      let tagGuards : List (Array Stmt × Term) :=
                        arrs.zipIdx.map fun (a, i) =>
                          (#[], .br .tz .w64 (.v a) (.imm 1) (nextOf i) { target := hopOrig i })
                      let hi24 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 64 - 24)
                      let disjGuards : List (Array Stmt × Term) :=
                        disjPairs.zipIdx.flatMap fun ((src, dst, maxEnd), j) =>
                          let idxA := k + 2 * j
                          let idxB := k + 2 * j + 1
                          let dReg := frAfterRen + j
                          [(#[.assign dReg (.bin .sub .w64 (.v src) (.v dst))],
                            .br .uge .w64 (.v dReg) (.imm (UInt64.ofNat maxEnd)) (nextOf idxA) { target := hopOrig idxA }),
                           (#[],
                            .br .ule .w64 (.v dReg) (.imm hi24) (nextOf idxB) { target := hopOrig idxB })]
                      let allGuards := tagGuards ++ disjGuards
                      let b0' : Block :=
                        if isJump then
                          match allGuards with
                          | (gb, gt) :: _ => { b0 with body := gb, term := gt }
                          | [] => b0
                        else match b0.term with
                          | .br .tnz .w64 (.v a0) (.imm 1) t _ =>
                              { b0 with term := .br .tnz .w64 (.v a0) (.imm 1) (shiftEdgeTargets cut delta t) { target := gLabel 0 } }
                          | .br .tz .w64 (.v a0) (.imm 1) _ f =>
                              { b0 with term := .br .tz .w64 (.v a0) (.imm 1) { target := gLabel 0 } (shiftEdgeTargets cut delta f) }
                          | _ => b0
                      let gBlocks : List Block :=
                        (if isJump then allGuards.drop 1 else allGuards).map fun (gb, gt) =>
                          { params := [], body := gb, term := gt, cold := false }
                      let oBlocks : List Block :=
                        (List.range totalG).map fun _ =>
                          { params := [], body := #[], term := .jump eEntry', cold := true }
                      let after : List Block := (List.range (n - 1)).filterMap fun d =>
                        F.blocks[1 + d]?.map fun blk => { blk with term := shiftTermTargets cut delta blk.term }
                      let fast : List Block := region.filterMap fun b => F.blocks[b]?.map fun blk =>
                        { params := blk.params.map (rv ren), body := blk.body.map (rStmt ren)
                          term := rTerm ren lab (shiftTermTargets cut delta blk.term), cold := blk.cold }
                      some { F with blocks := ([b0'] ++ gBlocks ++ oBlocks ++ after ++ fast).toArray }

/-- Peel iteration 0 of an already tag-unswitched fast loop `h` (with dedicated preheader `ph`),
guarding `lim >>> 1 < 2^58` and modular base-disjointness `src - dst ∈ [24 + (lim >>> 1)*scale, 2^64 - 24]`
in `ph`, non-speculatively loading `[arr + 8]` in the peeled iteration (`h_peel`, placed after
`h_fast` so backedges charge the clock), and guarding `lim >>> 1 ≤ len` / `lim ≤ 2*len + 1` on
the store-performing backedge into `h_fast` so all header reloads and bounds checks fold away
inside `h_fast` under `gvnFunc`. -/
private def peelBceFindHdrLim (F : Func) (doms : FastDom) (preds : Array (List Label))
    (defMap : Src.NatMap Label) (loopNodes : Src.NatSet) (hdr : Block) (h : Label)
    (domStrictH : VReg → Bool) : Option (VReg × Arg × Option (VReg × VReg × VReg)) :=
  let rec findHdrLim : Nat → Label → Src.NatMap VReg → Src.NatMap (VReg × VReg) →
      Option (VReg × Arg × Option (VReg × VReg × VReg))
    | 0, _, _, _ => none
    | fuel + 1, cur, lenMap, tagInfo =>
        match F.blocks[cur]? with
        | none => none
        | some blk =>
            let lenMap' : Src.NatMap VReg := blk.body.foldl (init := lenMap) fun m st =>
              match st with
              | .assign lr (.load .w64 .zero { base := some (.v a), index := none, disp := 8 }) =>
                  if domStrictH a then m.insert lr a else m
              | _ => m
            let tagInfo' : Src.NatMap (VReg × VReg) := blk.body.foldl (init := tagInfo) fun m st =>
              match st with
              | .assign t (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
                  if l1 == l2 then
                    match lenMap'.get? l1 with
                    | some a => m.insert t (a, l1)
                    | none => m
                  else m
              | _ => m
            match blk.term with
            | .br .ult .w64 (.v iv) (.v limR) tE fE =>
                if hdr.params.contains iv && loopNodes.contains tE.target && !loopNodes.contains fE.target then
                  match tagInfo'.get? limR with
                  | some (a, lr) => some (iv, .v limR, some (a, lr, limR))
                  | none => none
                else none
            | .jump e =>
                if loopNodes.contains e.target && e.target != h then
                  let tagInfo'' := match F.blocks[e.target]? with
                    | none => tagInfo'
                    | some tb => (tb.params.zip e.args).foldl (init := tagInfo') fun m (p, arg) =>
                        match arg with
                        | .v r => match tagInfo'.get? r with | some info => m.insert p info | none => m
                        | _ => m
                  findHdrLim fuel e.target lenMap' tagInfo''
                else none
            | _ => none
  let _ := doms
  match findLoopUpper F preds loopNodes (some (defMap, doms, h)) h 3 with
  | some (_, iv, lim, true) => some (iv, lim, none)
  | _ => findHdrLim 4 h .leaf .leaf

private def peelBceCheckParity (F : Func) (doms : FastDom) (preds : Array (List Label))
    (defMap : Src.NatMap Label) (loopNodes : Src.NatSet) (backSrcs : List Label)
    (h : Label) (ivReg : VReg) (ivIdx : Nat) (ivInit : Arg) (domStrictH : VReg → Bool) : Bool :=
  let n := F.blocks.size
  -- Confirm `iv` is odd (odd init + every backedge steps `iv` by `+2`, also tracing `x + 2`
  -- or 1-hop phi of odd `+ 2` values produced by an earlier peeled iteration)
  let isDirectlyOdd (v : VReg) : Bool :=
    let andSources : List VReg := (List.range n).flatMap fun b =>
      if doms.dominates b h then
        match F.blocks[b]? with
        | some blk => blk.body.toList.filterMap fun
            | .assign r (.bin .and .w64 (.v a) (.v b')) =>
                if a == v || b' == v then some r else none
            | _ => none
        | none => []
      else []
    (List.range n).any fun b =>
      if b != h && doms.dominates b h then
        match F.blocks[b]? with
        | some blk =>
            match blk.term with
            | .br .tnz .w64 (.v t) (.imm 1) tE _ =>
                (t == v || andSources.contains t) && doms.dominates tE.target h
            | _ => false
        | none => false
      else false
  let stepEvenOrigin (v : VReg) : Option VReg :=
    match defMap.get? v with
    | none => none
    | some db =>
        match F.blocks[db]? with
        | none => none
        | some blk => blk.body.toList.findSome? fun
            | .assign r (.bin .add .w64 (.v x) (.imm k))
            | .assign r (.bin .add .w64 (.imm k) (.v x)) =>
                if r == v && (k &&& 1) == 0 then some x else none
            | .assign r (.addr { base := some (.v x), index := none, disp := d }) =>
                if r == v && d % 2 == 0 then some x else none
            | _ => none
  let isOddReg (v : VReg) : Bool :=
    isDirectlyOdd v ||
    (match stepEvenOrigin v with | some x => isDirectlyOdd x | none => false)
  let initOdd : Bool := match ivInit with
    | .imm k => (k &&& 1) == 1
    | .v initV =>
        isOddReg initV ||
        match defMap.get? initV with
        | none => false
        | some db =>
            match F.blocks[db]? with
            | none => false
            | some dblk =>
                match dblk.params.idxOf? initV with
                | none => false
                | some pidx =>
                    let inPreds := preds[db]?.getD []
                    !inPreds.isEmpty && inPreds.all fun p =>
                      match F.blocks[p]? with
                      | none => false
                      | some pblk =>
                          pblk.term.edges.all fun e =>
                            if e.target != db then true
                            else match e.args[pidx]? with
                            | some (.imm k) => (k &&& 1) == 1
                            | some (.v v) => isOddReg v
                            | none => false
  if !initOdd then false else
  let isEvenReg (s : VReg) : Bool :=
    let defEven : Bool := match defMap.get? s with
      | none => false
      | some db => match F.blocks[db]? with
          | none => false
          | some blk => blk.body.any fun
              | .assign r (.bin .shl .w64 _ (.imm k)) => r == s && (k &&& 63).toNat ≥ 1
              | .assign r (.bin .add .w64 (.v a) (.v b)) => r == s && a == b
              | .assign r (.bin .and .w64 _ (.imm m))
              | .assign r (.bin .and .w64 (.imm m) _) => r == s && (m &&& 1) == 0
              | .assign r (.bin .mul .w64 _ (.imm k))
              | .assign r (.bin .mul .w64 (.imm k) _) => r == s && (k &&& 1) == 0
              | _ => false
    defEven ||
    (List.range n).any fun b =>
      if b != h && doms.dominates b h then
        match F.blocks[b]? with
        | some blk => match blk.term with
            | .br .tz .w64 (.v t) (.imm 1) tE _ => t == s && doms.dominates tE.target h
            | .br .tnz .w64 (.v t) (.imm 1) _ fE => t == s && doms.dominates fE.target h
            | _ => false
        | none => false
      else false
  let isEvenStep (_b : Label) (arg : Arg) : Bool :=
    match arg with
    | .v nxt =>
        match defMap.get? nxt with
        | some db =>
            loopNodes.contains db &&
            match F.blocks[db]? with
            | some blk =>
                blk.body.any (fun
                  | .assign r (.bin .add .w64 (.v x) (.imm k))
                  | .assign r (.bin .add .w64 (.imm k) (.v x)) =>
                      r == nxt && x == ivReg && (k &&& 1) == 0
                  | .assign r (.bin .sub .w64 (.v x) (.imm k)) =>
                      r == nxt && x == ivReg && (k &&& 1) == 0
                  | .assign r (.addr { base := some (.v x), index := none, disp := d }) =>
                      r == nxt && x == ivReg && d % 2 == 0
                  | .assign r (.bin .add .w64 (.v x) (.v s)) =>
                      r == nxt &&
                      ((x == ivReg && domStrictH s && isEvenReg s) ||
                       (s == ivReg && domStrictH x && isEvenReg x))
                  | .assign r (.bin .sub .w64 (.v x) (.v s)) =>
                      r == nxt && x == ivReg && domStrictH s && isEvenReg s
                  | _ => false) ||
                (match blk.term with
                 | .brOvf .addC r (.v x) (.imm k) _ _
                 | .brOvf .addC r (.imm k) (.v x) _ _
                 | .brOvf .subB r (.v x) (.imm k) _ _ =>
                     r == nxt && x == ivReg && (k &&& 1) == 0
                 | .brOvf .addC r (.v x) (.v s) _ _ =>
                     r == nxt &&
                     ((x == ivReg && domStrictH s && isEvenReg s) ||
                      (s == ivReg && domStrictH x && isEvenReg x))
                 | .brOvf .subB r (.v x) (.v s) _ _ =>
                     r == nxt && x == ivReg && domStrictH s && isEvenReg s
                 | _ => false)
            | none => false
        | none => false
    | _ => false
  let backStepOk := backSrcs.all fun b =>
    match F.blocks[b]? with
    | some blk =>
        match blk.term with
        | .jump e =>
            e.target == h &&
            match e.args[ivIdx]? with
            | some a => isEvenStep b a
            | none => false
        | _ => false
    | none => false
  backStepOk

private def peelBceBuildPre (F : Func) (n ph : Label) (allPostMode outerPlus2 : Bool)
    (outerLim? : Option VReg) (readArrs : List VReg) (mPre cut delta : Nat)
    (limShrReg endOffReg limP1Reg limP2Reg diffBase dst : VReg)
    (limArg : Arg) (scale : X86.Scale) (eToH' eToPeel : Edge)
    (hi24 lim58 : IxCC.Lir.Word) : List Block × List Block × List Block × List Block :=
  let shifted (blk : Block) : Block := { blk with term := shiftTermTargets cut delta blk.term }
    if allPostMode then
      let bs := (List.range n).filterMap fun b =>
        if b == ph then some { params := [], body := #[], term := .jump eToPeel, cold := false }
        else F.blocks[b]?
      (bs, [], [], [])
    else
      let gLbl (i : Nat) : Label := ph + i
      let preHopLbl (i : Nat) : Label := ph + mPre + i
      let nextPre (i : Nat) : Edge :=
        if i + 1 < mPre then { target := gLbl (i + 1) } else eToPeel
      let phBody : Array Stmt :=
        #[.assign limShrReg (.bin .shr .w64 limArg (.imm 1))] ++
        (if outerPlus2 then
           #[.assign limP1Reg (.bin .add .w64 (.v limShrReg) (.imm 1)),
             .assign limP2Reg (.bin .add .w64 limArg (.imm 2))]
         else #[]) ++
        (if readArrs.isEmpty then #[]
         else #[.assign endOffReg (.addr { base := none, index := some (limShrReg, scale), disp := 24 })])
      let phBlk' : Block :=
        { params := [], body := phBody
          term := .br .ult .w64 (if outerPlus2 then limArg else .v limShrReg) (.imm lim58)
            (nextPre 0) { target := preHopLbl 0 }
          cold := false }
      let outerGuard : List Block := match outerLim? with
        | none => []
        | some ol =>
            [{ params := [], body := #[],
               term := .br .ule .w64 (if outerPlus2 then .v limP2Reg else limArg) (.v ol)
                 (nextPre 1) { target := preHopLbl 1 }, cold := false }]
      let readBase := 1 + outerGuard.length
      let readGuards : List Block :=
        readArrs.zipIdx.flatMap fun (src, j) =>
          let idxA := readBase + 2 * j
          let idxB := readBase + 2 * j + 1
          let dReg := diffBase + j
          [{ params := [], body := #[.assign dReg (.bin .sub .w64 (.v src) (.v dst))],
             term := .br .uge .w64 (.v dReg) (.v endOffReg) (nextPre idxA) { target := preHopLbl idxA }, cold := false },
           { params := [], body := #[],
             term := .br .ule .w64 (.v dReg) (.imm hi24) (nextPre idxB) { target := preHopLbl idxB }, cold := false }]
      let pHops : List Block :=
        (List.range mPre).map fun _ =>
          { params := [], body := #[], term := .jump eToH', cold := true }
      let bef : List Block := (List.range cut).filterMap fun b =>
        if b == ph then some phBlk' else F.blocks[b]?.map shifted
      let aft : List Block := (List.range (n - cut)).filterMap fun d => F.blocks[cut + d]?.map shifted
      (bef, outerGuard ++ readGuards, pHops, aft)

private def peelBceBuildPeel (F : Func) (region hotBacks backSrcs : List Label)
    (allPostMode : Bool) (hdrLim? : Option (VReg × VReg × VReg)) (off? : Option VReg)
    (readArrs : List VReg) (postBoundsSpec : List (Nat × VReg))
    (cut delta : Nat) (h hFast extraPostStart : Label)
    (limShrReg limP1Reg dst : VReg) (limArg : Arg) (scale : X86.Scale)
    (renPeel : Src.NatMap VReg) (labPeel : Label → Label)
    (hi24 lim58 : IxCC.Lir.Word) (fr3 : VReg) (foldOuterTerm : Term → Term) :
    List Block × List Block × VReg :=
  let shift (l : Label) : Label := if l ≥ cut then l + delta else l
 region.foldl
    (init := (([] : List Block), ([] : List Block), fr3))
    fun (acc, ex, frCur) b =>
      match F.blocks[b]? with
      | none => (acc, ex, frCur)
      | some blk =>
          let isHotBack := hotBacks.contains b
          let isColdBack := !isHotBack && backSrcs.contains b
          let baseParams := blk.params.map (rv renPeel)
          let baseBody := blk.body.map (rStmt renPeel)
          if isHotBack then
            match blk.term with
            | .jump eBack =>
                let eBackRen : Edge := { target := shift h, args := eBack.args.map (rArg renPeel) }
                let eBackFast : Edge := { target := hFast, args := eBackRen.args }
                -- Build per-backedge post-peel guard sequence `(guardBody, cond, lhs, rhs)`
                let (postList, frNext) : List (Array Stmt × Lir.Cond × Arg × Arg) × VReg :=
                  if !allPostMode then
                    let (gsRev, frN) := postBoundsSpec.foldl (init := ([], frCur)) fun (gs, fr) (kind, r) =>
                      let rp := rv renPeel r
                      if kind == 0 then ((#[], .ule, .v limShrReg, .v rp) :: gs, fr)
                      else if kind == 4 then
                        let tReg := fr
                        ((#[.assign tReg (.addr { base := some (.v rp), index := some (rp, .one), disp := 1 })],
                          .ule, limArg, .v tReg) :: gs, fr + 1)
                      else if kind == 5 then ((#[], .ule, .v limP1Reg, .v rp) :: gs, fr)
                      else ((#[], .ule, limArg, .v rp) :: gs, fr)
                    (gsRev.reverse, frN)
                  else
                    let limP : Arg := match hdrLim? with
                      | some (_, _, limR) => .v (rv renPeel limR)
                      | none => limArg
                    match off? with
                    | none =>
                        -- Header-loaded limit with direct indexing (`mul1` shape)
                        let limShrP : VReg := match hdrLim? with
                          | some (_, srcLenR, _) => rv renPeel srcLenR
                          | none => limShrReg
                        let endOffP := frCur
                        let dBaseP := frCur + 1
                        let frN := dBaseP + readArrs.length
                        let lim57 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 57)
                        let g0Body : Array Stmt :=
                          if readArrs.isEmpty then #[]
                          else #[.assign endOffP (.addr { base := none, index := some (limShrP, scale), disp := 24 })]
                        let g0 : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                          [(g0Body, .ult, .v limShrP, .imm lim57)]
                        let gDisj : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                          readArrs.zipIdx.flatMap fun (src, j) =>
                            let dR := dBaseP + j
                            [(#[.assign dR (.bin .sub .w64 (.v src) (.v dst))], .uge, .v dR, .v endOffP),
                             (#[], .ule, .v dR, .imm hi24)]
                        let gBnd : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                          postBoundsSpec.map fun (kind, r) =>
                            if kind == 0 then (#[], .ule, .v limShrP, .v (rv renPeel r))
                            else (#[], .ule, limP, .v (rv renPeel r))
                        (g0 ++ gDisj ++ gBnd, frN)
                    | some off =>
                        -- Offset-indexed store (`dst[off + i]`)
                        let limSub1P := frCur
                        let offLimP := frCur + 1
                        let endLimP := frCur + 2
                        let limShrP := frCur + 3
                        let endOffP := frCur + 4
                        let dBaseP := frCur + 5
                        let frN := dBaseP + readArrs.length
                        let (limShrArg, needShrStmt) : Arg × Bool := match hdrLim? with
                          | some (_, srcLenR, _) => (.v (rv renPeel srcLenR), false)
                          | none => (.v limShrP, assocHasNat 0 postBoundsSpec)
                        let prep : Array Stmt :=
                          #[.assign limSub1P (.bin .sub .w64 limP (.imm 1)),
                            .assign offLimP (.bin .add .w64 (.v off) (.v limSub1P)),
                            .assign endLimP (.bin .shr .w64 (.v offLimP) (.imm 1))] ++
                          (if needShrStmt then #[.assign limShrP (.bin .shr .w64 limP (.imm 1))] else #[]) ++
                          (if readArrs.isEmpty then #[]
                           else #[.assign endOffP (.addr { base := none, index := some (endLimP, scale), disp := 24 })])
                        let gPre : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                          [(prep, .tnz, .v off, .imm 1),
                           (#[], .ult, .v off, .imm lim58),
                           (#[], .ult, limP, .imm lim58),
                           (#[], .ult, .v endLimP, .imm lim58)]
                        let gDisj : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                          readArrs.zipIdx.flatMap fun (src, j) =>
                            let dR := dBaseP + j
                            [(#[.assign dR (.bin .sub .w64 (.v src) (.v dst))], .uge, .v dR, .v endOffP),
                             (#[], .ule, .v dR, .imm hi24)]
                        let gBnd : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                          postBoundsSpec.map fun (kind, r) =>
                            match kind with
                            | 0 => (#[], .ule, limShrArg, .v (rv renPeel r))
                            | 1 => (#[], .ule, limP, .v (rv renPeel r))
                            | 2 => (#[], .ule, .v endLimP, .v (rv renPeel r))
                            | _ => (#[], .ule, .v offLimP, .v (rv renPeel r))
                        (gPre ++ gDisj ++ gBnd, frN)
                let mPost := postList.length
                let extraStart := extraPostStart + ex.length
                let fastHopLbl : Label := extraStart + (mPost - 1)
                let postHopLbl (idx : Nat) : Label := fastHopLbl + 1 + idx
                let mkPostTerm (idx : Nat) (nextE : Edge) : Term :=
                  match postList[idx]? with
                  | some (_, c, lhs, rhs) => .br c .w64 lhs rhs nextE { target := postHopLbl idx }
                  | none => .jump { target := fastHopLbl }
                let firstBody : Array Stmt := match postList[0]? with | some (bs, _, _, _) => bs | none => #[]
                let firstNext : Edge := if mPost == 1 then { target := fastHopLbl } else { target := extraStart }
                let pBlk : Block :=
                  { params := baseParams, body := baseBody ++ firstBody, term := mkPostTerm 0 firstNext, cold := blk.cold }
                let tailGuards : List Block := (List.range (mPost - 1)).map fun j =>
                  let idx := j + 1
                  let gBody : Array Stmt := match postList[idx]? with | some (bs, _, _, _) => bs | none => #[]
                  let nxt := if idx + 1 < mPost then { target := extraStart + j + 1 } else { target := fastHopLbl }
                  { params := [], body := gBody, term := mkPostTerm idx nxt, cold := false }
                let fastHopBlk : Block :=
                  { params := [], body := #[], term := .jump eBackFast, cold := false }
                let postHops : List Block := (List.range mPost).map fun _ =>
                  { params := [], body := #[], term := .jump eBackRen, cold := true }
                (pBlk :: acc, ex ++ tailGuards ++ [fastHopBlk] ++ postHops, frNext)
            | _ =>
                let pBlk : Block := { params := baseParams, body := baseBody, term := rTerm renPeel labPeel (shiftTermTargets cut delta blk.term), cold := blk.cold }
                (pBlk :: acc, ex, frCur)
          else if isColdBack then
            match blk.term with
            | .jump eBack =>
                let eBackRen : Edge := { target := shift h, args := eBack.args.map (rArg renPeel) }
                let pBlk : Block := { params := baseParams, body := baseBody, term := .jump eBackRen, cold := blk.cold }
                (pBlk :: acc, ex, frCur)
            | _ =>
                let pBlk : Block := { params := baseParams, body := baseBody, term := rTerm renPeel labPeel (shiftTermTargets cut delta blk.term), cold := blk.cold }
                (pBlk :: acc, ex, frCur)
          else
            let pBlk : Block := { params := baseParams, body := baseBody, term := rTerm renPeel labPeel (shiftTermTargets cut delta (foldOuterTerm blk.term)), cold := blk.cold }
            (pBlk :: acc, ex, frCur)

def peelAndBceOneLoop (F : Func) (h : Label) : Option Func :=
  let n := F.blocks.size
  if h == 0 || h ≥ n then none
  else
    let doms := FastDom.ofFunc F
    let preds := F.preds
    let backSrcs := (preds[h]?.getD []).filter fun b => doms.dominates h b
    if backSrcs.isEmpty then none
    else
      let loopNodes := naturalLoopNodes n preds h backSrcs
      let loopList := sortNat (listMapFst loopNodes.toList)
      if loopList.length > maxRegionBlocks then none
      else
        match F.blocks[h]? with
        | none => none
        | some hdr =>
          if hdr.cold || hdr.params.isEmpty then none
          else
            let loopBlocks := getBlocksList F loopList
            if loopBlocks.length != loopList.length then none
            else
              let inBSet := inBoundsLoopNodes F loopNodes loopList h
              let inBBlocks : List Block := loopList.filterMap fun b =>
                if inBSet.contains b then F.blocks[b]? else none
              if inBBlocks.any (fun blk => bodyHasCall blk.body) then none
              else
                if inBBlocks.any (fun blk => (tagTest? blk.term).isSome) then none
                else
                  let outside := dedupNatFirst ((preds[h]?.getD []).filter fun p => !loopNodes.contains p)
                  match (match outside with
                      | [ph] =>
                          match F.blocks[ph]? with
                          | some phBlk =>
                              if ph < h && phBlk.params.isEmpty && phBlk.body.isEmpty then
                                match phBlk.term with
                                | .jump e => if e.target == h then some (ph, e) else none
                                | _ => none
                              else none
                          | none => none
                      | _ => none) with
                  | none => none
                  | some (ph, eToH) =>
                    let region := (List.range n).filter fun b => doms.dominates h b
                    if region.isEmpty || region.length > maxRegionBlocks then none
                    else
                      if n + 2 * region.length + 16 > maxFuncBlocks then none
                      else
                        let defMap := defBlockMap F
                        let domStrictH (x : VReg) : Bool :=
                          match defMap.get? x with
                          | some db => db != h && doms.dominates db h
                          | none => false
                        -- Find strict upper bound `iv < lim`: either strictly dominating `h`, or header-loaded
                        -- `srcLen = load.64 [limArr + 8]; lim = addr [srcLen + srcLen*1 + 1]; ...; br ult iv, lim`
                        -- along up to 4 unconditional forward jump hops from `h` (before `mergeJump` collapses relays).
                        match (peelBceFindHdrLim F doms preds defMap loopNodes hdr h domStrictH) with
                        | none => none
                        | some (ivReg, limArg, hdrLim?) =>
                          match hdr.params.idxOf? ivReg with
                          | none => none
                          | some ivIdx =>
                            match eToH.args[ivIdx]? with
                            | none => none
                            | some ivInit =>
                              if !peelBceCheckParity F doms preds defMap loopNodes backSrcs h ivReg ivIdx ivInit domStrictH then none
                              else
                                let ivShr1s : Src.NatSet := loopBlocks.foldl (init := .leaf) fun acc blk =>
                                  blk.body.foldl (init := acc) fun s st =>
                                    match st with
                                    | .assign r (.bin .shr .w64 (.v x) (.imm 1)) => if x == ivReg then s.insert r else s
                                    | _ => s
                                let ivSub1s : Src.NatSet := loopBlocks.foldl (init := .leaf) fun acc blk =>
                                  blk.body.foldl (init := acc) fun s st =>
                                    match st with
                                    | .assign r (.bin .sub .w64 (.v x) (.imm 1)) => if x == ivReg then s.insert r else s
                                    | .assign r (.bin .add .w64 (.v x) (.imm k))
                                    | .assign r (.bin .add .w64 (.imm k) (.v x)) =>
                                        if x == ivReg && k == UInt64.ofNat (2 ^ 64 - 1) then s.insert r else s
                                    | .assign r (.addr { base := some (.v x), index := none, disp := -1 }) =>
                                        if x == ivReg then s.insert r else s
                                    | _ => s
                                let offTagPairs : List (VReg × VReg) := loopBlocks.flatMap fun blk =>
                                  let fromBody := blk.body.toList.filterMap fun
                                    | .assign r (.bin .add .w64 (.v a) (.v b)) =>
                                        if ivSub1s.contains b && domStrictH a then some (r, a)
                                        else if ivSub1s.contains a && domStrictH b then some (r, b)
                                        else none
                                    | .assign r (.addr { base := some (.v a), index := some (b, .one), disp := -1 }) =>
                                        if b == ivReg && domStrictH a then some (r, a)
                                        else if a == ivReg && domStrictH b then some (r, b)
                                        else none
                                    | _ => none
                                  let fromTerm := match blk.term with
                                    | .brOvf .addC r (.v a) (.v b) _ _ =>
                                        if ivSub1s.contains b && domStrictH a then [(r, a)]
                                        else if ivSub1s.contains a && domStrictH b then [(r, b)]
                                        else []
                                    | _ => []
                                  fromBody ++ fromTerm
                                let offRawPairs : List (VReg × VReg) := loopBlocks.flatMap fun blk =>
                                  blk.body.toList.filterMap fun
                                    | .assign r (.bin .shr .w64 (.v t) (.imm 1)) =>
                                        (assocFindNat t offTagPairs).map fun (_, off) => (r, off)
                                    | _ => none
                                -- Collect all stores on the in-bounds hot path; require a single `(dst, scale)` with `disp = 24`
                                -- indexed either directly (`ivShr1s`, `off? = none`) or offset-indexed (`offRawPairs`, `off? = some off`).
                                let allStores := inBBlocks.flatMap fun blk =>
                                  blk.body.toList.filterMap fun | .store w m _ => some (w, m) | _ => none
                                if allStores.isEmpty then none
                                else
                                  let directStore? : Option (VReg × X86.Scale × Option VReg) :=
                                    if ivShr1s == .leaf then none
                                    else
                                      (allStores.foldl (init := (none : Option (VReg × X86.Scale))) fun acc (w, m) =>
                                        match m.base, m.index with
                                        | some (.v d), some (idx, sc) =>
                                            if domStrictH d && m.disp == 24 && ivShr1s.contains idx && w.bytes ≤ sc.word.toNat then
                                              match acc with
                                              | none => some (d, sc)
                                              | some (d0, sc0) => if d == d0 && sc == sc0 then some (d0, sc0) else none
                                            else none
                                        | _, _ => none).map fun (d, sc) => (d, sc, none)
                                  let offsetStore? : Option (VReg × X86.Scale × Option VReg) :=
                                    if offRawPairs.isEmpty then none
                                    else
                                      (allStores.foldl (init := (none : Option (VReg × X86.Scale × VReg))) fun acc (w, m) =>
                                        match m.base, m.index with
                                        | some (.v d), some (idx, sc) =>
                                            match assocFindNat idx offRawPairs with
                                            | some (_, off) =>
                                                if domStrictH d && m.disp == 24 && w.bytes ≤ sc.word.toNat then
                                                  match acc with
                                                  | none => some (d, sc, off)
                                                  | some (d0, sc0, off0) =>
                                                      if d == d0 && sc == sc0 && off == off0 then some (d0, sc0, off0) else none
                                                else none
                                            | none => none
                                        | _, _ => none).map fun (d, sc, off) => (d, sc, some off)
                                  match (match directStore? with | some r => some r | none => offsetStore?) with
                                  | none => none
                                  | some (dst, scale, off?) =>
                                    let hotBacks := backSrcs.filter fun b =>
                                      inBSet.contains b &&
                                      match F.blocks[b]? with
                                      | some blk => bodyHasStore blk.body
                                      | none => false
                                    if hotBacks.isEmpty then none
                                    else
                                      let ivPlus2s : Src.NatSet := loopBlocks.foldl (init := .leaf) fun acc blk =>
                                        blk.body.foldl (init := acc) fun s st =>
                                          match st with
                                          | .assign r (.bin .add .w64 (.v x) (.imm 2))
                                          | .assign r (.bin .add .w64 (.imm 2) (.v x)) => if x == ivReg then s.insert r else s
                                          | _ => s
                                      let ivPlus2Shr1s : Src.NatSet := loopBlocks.foldl (init := .leaf) fun acc blk =>
                                        blk.body.foldl (init := acc) fun s st =>
                                          match st with
                                          | .assign r (.bin .shr .w64 (.v x) (.imm 1)) => if ivPlus2s.contains x then s.insert r else s
                                          | _ => s
                                      let outerLim? : Option VReg :=
                                        if hdrLim?.isSome || off?.isSome then none
                                        else inBBlocks.findSome? fun blk =>
                                          match blk.term with
                                          | .br .ult .w64 (.v iv) (.v ol) _ _ =>
                                              if iv == ivReg && domStrictH ol && .v ol != limArg then some ol else none
                                          | _ => none
                                      let outerPlus2 : Bool := match outerLim? with
                                        | none => false
                                        | some ol => loopBlocks.any fun blk =>
                                            match blk.term with
                                            | .br .ult .w64 (.v r) (.v ol') _ _ => ol' == ol && ivPlus2s.contains r
                                            | _ => false
                                      let foldOuterTerm (t : Term) : Term :=
                                        match outerLim?, t with
                                        | some ol, .br .ult .w64 (.v idx) (.v ol') tE _ =>
                                            if ol' == ol && (idx == ivReg || (outerPlus2 && ivPlus2s.contains idx)) then .jump tE
                                            else t
                                        | _, _ => t
                                      let domsEff := match outerLim? with
                                        | none => doms
                                        | some _ => FastDom.ofFunc ({ F with blocks := F.blocks.map (fun (blk : Block) => { blk with term := foldOuterTerm blk.term }) } : Func)
                                      -- Collect invariant header loads `lenReg = load.64 [arr + 8]` dominating all `hotBacks`
                                      -- (keeping the deepest/latest load per array so earlier OOB panic calls cannot clobber `memEq`),
                                      -- and any tagged lengths `tagReg = addr [lenReg + lenReg*1 + 1]`.
                                      let domAllHot (b : Label) : Bool := hotBacks.all fun hb => domsEff.dominates b hb
                                      let hdrLoads : List (VReg × VReg) :=
                                        (F.rpo.toList.filter fun b => loopNodes.contains b && domAllHot b).foldl (init := []) fun acc b =>
                                          match F.blocks[b]? with
                                          | none => acc
                                          | some blk =>
                                              blk.body.foldl (init := acc) fun a st =>
                                                match st with
                                                | .call .. => []
                                                | .assign lenR (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
                                                    if domStrictH arr && !(a.any fun (a0, _) => a0 == arr) then a ++ [(arr, lenR)] else a
                                                | _ => a
                                      if hdrLoads.isEmpty || hdrLoads.length > 3 then none
                                      else
                                        let tagOfLenAll : Src.NatMap VReg := loopList.foldl (init := .leaf) fun acc b =>
                                          match F.blocks[b]? with
                                          | none => acc
                                          | some blk => blk.body.foldl (init := acc) fun m st =>
                                              match st with
                                              | .assign tR (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
                                                  if l1 == l2 then m.insert l1 tR else m
                                              | _ => m
                                        let tagOfLen : Src.NatMap VReg := loopList.foldl (init := .leaf) fun acc b =>
                                          if !domAllHot b then acc
                                          else match F.blocks[b]? with
                                            | none => acc
                                            | some blk => blk.body.foldl (init := acc) fun m st =>
                                                match st with
                                                | .assign tR (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
                                                    if l1 == l2 then m.insert l1 tR else m
                                                | _ => m
                                        let allHdrRegsOf (arr : VReg) : List VReg :=
                                          loopBlocks.flatMap fun blk =>
                                            blk.body.toList.filterMap fun
                                              | .assign r (.load .w64 .zero { base := some (.v a), index := none, disp := 8 }) =>
                                                  if a == arr then some r else none
                                              | _ => none
                                        let tagAliases (tagR : VReg) : Src.NatSet :=
                                          loopBlocks.foldl (init := Src.NatSet.ofList [tagR]) fun s blk =>
                                            blk.term.edges.foldl (init := s) fun s1 e =>
                                              match F.blocks[e.target]? with
                                              | none => s1
                                              | some tb =>
                                                  (tb.params.zip e.args).foldl (init := s1) fun s2 (p, arg) =>
                                                    match arg with
                                                    | .v v => if s2.contains v then Src.NatSet.insert s2 p else s2
                                                    | _ => s2
                                        let offTagSet : Src.NatSet := match off? with
                                          | none => .leaf
                                          | some off => Src.NatSet.ofList ((offTagPairs.filter (·.2 == off)).map Prod.fst)
                                        let offRawSet : Src.NatSet := match off? with
                                          | none => .leaf
                                          | some off => Src.NatSet.ofList ((offRawPairs.filter (·.2 == off)).map Prod.fst)
                                        -- Collect bounds guards needed on hot backedges:
                                        -- `(kind, targetReg)` where:
                                        --   `0` = raw direct (`limShr ≤ lenR`), `1` = tag direct (`lim ≤ tagR`),
                                        --   `2` = raw offset (`endLim ≤ lenR`), `3` = tag offset (`offLim ≤ tagR`),
                                        --   `4` = synthesized tag direct (`lim ≤ 2*lenR + 1`),
                                        --   `5` = raw plus-1 (`limShr + 1 ≤ lenR`, for `i + 1` stencil reads).
                                        let limArr? := hdrLim?.map Prod.fst
                                        let rawNeeded : List (Nat × VReg) :=
                                          hdrLoads.flatMap fun (arr, lenR) =>
                                            if limArr? == some arr then []
                                            else
                                              let arrLenRegs := allHdrRegsOf arr
                                              let hasPlus1 := outerPlus2 && loopBlocks.any fun blk =>
                                                match blk.term with
                                                | .br .uge .w64 (.v idx) (.v lr) _ _ | .br .ult .w64 (.v idx) (.v lr) _ _ =>
                                                    ivPlus2Shr1s.contains idx && arrLenRegs.contains lr
                                                | _ => false
                                              let hasDirect := !hasPlus1 && loopBlocks.any fun blk =>
                                                match blk.term with
                                                | .br .uge .w64 (.v idx) (.v lr) _ _ | .br .ult .w64 (.v idx) (.v lr) _ _ =>
                                                    ivShr1s.contains idx && arrLenRegs.contains lr
                                                | _ => false
                                              let hasOff := off?.isSome && loopBlocks.any fun blk =>
                                                match blk.term with
                                                | .br .uge .w64 (.v idx) (.v lr) _ _ | .br .ult .w64 (.v idx) (.v lr) _ _ =>
                                                    offRawSet.contains idx && arrLenRegs.contains lr
                                                | _ => false
                                              (if hasPlus1 then [(5, lenR)] else []) ++
                                              (if hasDirect then [(0, lenR)] else []) ++
                                              (if hasOff then [(2, lenR)] else [])
                                        let tagNeeded : List (Nat × VReg) :=
                                          hdrLoads.flatMap fun (arr, lenR) =>
                                            if limArr? == some arr then []
                                            else
                                              let arrLenRegs := allHdrRegsOf arr
                                              let allTagRegs : List VReg := arrLenRegs.filterMap fun lr => tagOfLenAll.get? lr
                                              let allTagSet : Src.NatSet := allTagRegs.foldl (init := .leaf) fun s tr =>
                                                (tagAliases tr).toList.foldl (init := s) fun s1 (v, _) => Src.NatSet.insert s1 v
                                              let hasDirect := loopBlocks.any fun blk =>
                                                match blk.term with
                                                | .br .ult .w64 (.v iv) (.v tr) _ _ | .br .uge .w64 (.v iv) (.v tr) _ _ =>
                                                    iv == ivReg && allTagSet.contains tr
                                                | _ => false
                                              let hasOff := off?.isSome && loopBlocks.any fun blk =>
                                                match blk.term with
                                                | .br .ult .w64 (.v iv) (.v tr) _ _ | .br .uge .w64 (.v iv) (.v tr) _ _ =>
                                                    offTagSet.contains iv && allTagSet.contains tr
                                                | _ => false
                                              match tagOfLen.get? lenR with
                                              | some tagR =>
                                                  (if hasDirect then [(1, tagR)] else []) ++ (if hasOff then [(3, tagR)] else [])
                                              | none =>
                                                  if hasDirect && hdrLim?.isNone && off?.isNone then [(4, lenR)] else []
                                        let postBoundsSpec : List (Nat × VReg) := rawNeeded ++ tagNeeded
                                        if postBoundsSpec.isEmpty || postBoundsSpec.length > 4 then none
                                        else
                                          let readArrs : List VReg :=
                                            ((listMapFst hdrLoads)).filter (· != dst)
                                          if readArrs.length > 2 then none
                                          else
                                            let allPostMode : Bool := hdrLim?.isSome || off?.isSome
                                            if allPostMode && hotBacks.length > 4 then none
                                            else
                                              let mPre := if allPostMode then 0 else 1 + (if outerLim?.isSome then 1 else 0) + 2 * readArrs.length
                                              let cut : Label := if allPostMode then n else ph + 1
                                              let delta : Nat := if allPostMode then 0 else 2 * mPre - 1
                                              let shift (l : Label) : Label := if l ≥ cut then l + delta else l
                                              let rLen := region.length
                                              let fastBase : Label := n + delta
                                              let peelBase : Label := fastBase + rLen
                                              let fastLab : Src.NatMap Label :=
                                                region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert (shift b) (fastBase + i)
                                              let peelLab : Src.NatMap Label :=
                                                region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert (shift b) (peelBase + i)
                                              let labFast (l : Label) : Label := fastLab.getD l l
                                              let labPeel (l : Label) : Label := peelLab.getD l l
                                              let regionBlocks := getBlocksList F region
                                              let defs := dedupNatFirst (regionBlocks.flatMap Block.defs)
                                              let fr0 := nextFreshVReg F
                                              let limShrReg := fr0
                                              let endOffReg := fr0 + 1
                                              let limP1Reg := fr0 + 2
                                              let limP2Reg := fr0 + 3
                                              let diffBase := fr0 + 4
                                              let fr1 := diffBase + readArrs.length
                                              let (renFast, fr2) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), fr1))
                                                fun (m, fr) v => (m.insert v fr, fr + 1)
                                              let (renPeel, fr3) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), fr2))
                                                fun (m, fr) v => (m.insert v fr, fr + 1)
                                              let eToH' : Edge := shiftEdgeTargets cut delta eToH
                                              let hFast := labFast (shift h)
                                              let hPeel := labPeel (shift h)
                                              let eToPeel : Edge := { eToH' with target := hPeel }
                                              let hi24 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 64 - 24)
                                              let lim58 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 58)
                                              let (before, preGuards, preHops, after) := peelBceBuildPre F n ph allPostMode outerPlus2 outerLim? readArrs mPre cut delta limShrReg endOffReg limP1Reg limP2Reg diffBase dst limArg scale eToH' eToPeel hi24 lim58
                                              -- In `fastBlks` (entered only from `peel` after disjointness and bounds guards), reuse the
                                              -- peel's already-loaded `[arr + 8]` lengths so GVN immediately folds in-bounds OOB/trap branches.
                                              let hdrLoadOf : Src.NatMap VReg :=
                                                hdrLoads.foldl (init := .leaf) fun m (arr, lenR) => m.insert arr (rv renPeel lenR)
                                              let rStmtFast (s : Stmt) : Stmt :=
                                                match s with
                                                | .assign r (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
                                                    match hdrLoadOf.get? arr with
                                                    | some peelLen => .assign (rv renFast r) (.arg (.v peelLen))
                                                    | none => rStmt renFast s
                                                | _ => rStmt renFast s
                                              let fastBlks : List Block := region.filterMap fun b => F.blocks[b]?.map fun blk =>
                                                { params := blk.params.map (rv renFast), body := blk.body.map rStmtFast
                                                  term := rTerm renFast labFast (shiftTermTargets cut delta blk.term), cold := blk.cold }
                                              let extraPostStart := peelBase + rLen
                                              -- Build `h_peel` blocks + extra post-peel guard blocks and 1-pred relays (`fastHop` & `postHops`)
                                              -- so no post-peel guard introduces a critical edge into `hFast` or `shift h`.
                                              let (peelBlksRev, extraPost, _) := peelBceBuildPeel F region hotBacks backSrcs allPostMode hdrLim? off? readArrs postBoundsSpec cut delta h hFast extraPostStart limShrReg limP1Reg dst limArg scale renPeel labPeel hi24 lim58 fr3 foldOuterTerm
                                              some { F with blocks := (before ++ preGuards ++ preHops ++ after ++ fastBlks ++ peelBlksRev.reverse ++ extraPost).toArray }

                                            /-- Count `[arr + 8]` header loads and `.trap` blocks inside the natural loop rooted at `h`. -/
                                            def loopHeaderTrapCost (F : Func) (h : Label) : Nat :=
                                              let doms := FastDom.ofFunc F
                                              let preds := F.preds
                                              let backs := (preds[h]?.getD []).filter fun b => doms.dominates h b
                                              if backs.isEmpty then 0
                                              else
                                                let lnodes := naturalLoopNodes F.blocks.size preds h backs
                                                (listMapFst lnodes.toList).foldl (init := 0) fun acc b =>
                                                  match F.blocks[b]? with
                                                  | none => acc
                                                  | some blk =>
                                                      let hdrs := blk.body.toList.countP fun
                                                        | .assign _ (.load .w64 .zero { base := some (.v _), index := none, disp := 8 }) => true
                                                        | _ => false
                                                      let trap := match blk.term with | .trap => 1 | _ => 0
                                                      acc + hdrs + trap

/-- Count non-cold loops in `F` whose `(hdrLoads + traps)` cost is strictly below `bound`. -/
def countFastLoopsBelow (F : Func) (bound : Nat) : Nat :=
  (loopHeaders F).countP fun h =>
    !((F.blocks[h]?.map Block.cold).getD true) && loopHeaderTrapCost F h < bound

/-- Peel iteration 0 of a tag-free loop `h` whose bounds checks are governed by either:
1. a loop-invariant bitwise mask (`idx = x &&& mask`, guarding `mask < len` or `(mask >>> 1) < len`
   for `and_ult_trans`), or
2. a raw / variable-step / decrementing / affine-fuel upper bound (`idx < lim`, `idx + step ≤ lim`,
   or `idx = a - b` with `b ≤ a ≤ lim`, guarding `lim ≤ len` for `ultTrans`/`ultAddBound`/`ultSubBound`).
All guards are placed on the post-peel backedge so zero `[arr + 8]` header loads are speculative. -/
private def peelSpecBuildPeel (F : Func) (region hotBacks backSrcs : List Label)
    (h hFast extraPostStart : Label) (renPeel : Src.NatMap VReg) (labPeel : Label → Label)
    (maskGuards : List (VReg × Arg × Bool)) (rawGuards : List (VReg × Arg))
    (dstInfo? : Option (VReg × X86.Scale)) (disjBound? : Option Arg)
    (readArrs : List VReg) (hi24 lim58 : IxCC.Lir.Word) (fr2 : VReg) :
    List Block × List Block × VReg :=
 region.foldl
    (init := (([] : List Block), ([] : List Block), fr2))
    fun (acc, ex, frCur) b =>
      match F.blocks[b]? with
      | none => (acc, ex, frCur)
      | some blk =>
          let isHotBack := hotBacks.contains b
          let isColdBack := !isHotBack && backSrcs.contains b
          let baseParams := blk.params.map (rv renPeel)
          let baseBody := blk.body.map (rStmt renPeel)
          if isHotBack then
            match blk.term with
            | .jump eBack =>
                let eBackRen : Edge := { target := h, args := eBack.args.map (rArg renPeel) }
                let eBackFast : Edge := { target := hFast, args := eBackRen.args }
                let (gMaskRev, frA) := maskGuards.foldl (init := ([], frCur)) fun (gs, fr) (lenR, mArg, isShr1) =>
                  let lp := rv renPeel lenR
                  if isShr1 then
                    let shrR := fr
                    ((#[.assign shrR (.bin .shr .w64 mArg (.imm 1))], .ult, .v shrR, .v lp) :: gs, fr + 1)
                  else ((#[], .ult, mArg, .v lp) :: gs, fr)
                let gRaw : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                  rawGuards.map fun (lenR, limA) => (#[], .ule, limA, .v (rv renPeel lenR))
                let (gDisj, frNext) : List (Array Stmt × Lir.Cond × Arg × Arg) × VReg :=
                  match dstInfo?, disjBound? with
                  | some (dst, sc), some bnd =>
                      if readArrs.isEmpty then ([], frA)
                      else
                        let bndReg := frA
                        let endOff := frA + 1
                        let dBase := frA + 2
                        let prepEnd : Array Stmt :=
                          match bnd with
                          | .v br =>
                              #[.assign endOff (.addr { base := none, index := some (br, sc), disp := 24 })]
                          | .imm k =>
                              #[.assign bndReg (.arg (.imm k)),
                                .assign endOff (.addr { base := none, index := some (bndReg, sc), disp := 24 })]
                        let gBound : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                          [(prepEnd, .ult, bnd, .imm lim58)]
                        let gPairs : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                          readArrs.zipIdx.flatMap fun (src, j) =>
                            let dR := dBase + j
                            [(#[.assign dR (.bin .sub .w64 (.v src) (.v dst))], .uge, .v dR, .v endOff),
                             (#[], .ule, .v dR, .imm hi24)]
                        (gBound ++ gPairs, dBase + readArrs.length)
                  | _, _ => ([], frA)
                let postList := gDisj ++ gMaskRev.reverse ++ gRaw
                let mPost := postList.length
                let extraStart := extraPostStart + ex.length
                let fastHopLbl : Label := extraStart + (mPost - 1)
                let postHopLbl (idx : Nat) : Label := fastHopLbl + 1 + idx
                let mkPostTerm (idx : Nat) (nextE : Edge) : Term :=
                  match postList[idx]? with
                  | some (_, c, lhs, rhs) => .br c .w64 lhs rhs nextE { target := postHopLbl idx }
                  | none => .jump { target := fastHopLbl }
                let firstBody : Array Stmt := match postList[0]? with | some (bs, _, _, _) => bs | none => #[]
                let firstNext : Edge := if mPost == 1 then { target := fastHopLbl } else { target := extraStart }
                let pBlk : Block :=
                  { params := baseParams, body := baseBody ++ firstBody, term := mkPostTerm 0 firstNext, cold := blk.cold }
                let tailGuards : List Block := (List.range (mPost - 1)).map fun j =>
                  let idx := j + 1
                  let gBody : Array Stmt := match postList[idx]? with | some (bs, _, _, _) => bs | none => #[]
                  let nxt := if idx + 1 < mPost then { target := extraStart + j + 1 } else { target := fastHopLbl }
                  { params := [], body := gBody, term := mkPostTerm idx nxt, cold := false }
                let fastHopBlk : Block :=
                  { params := [], body := #[], term := .jump eBackFast, cold := false }
                let postHops : List Block := (List.range mPost).map fun _ =>
                  { params := [], body := #[], term := .jump eBackRen, cold := true }
                (pBlk :: acc, ex ++ tailGuards ++ [fastHopBlk] ++ postHops, frNext)
            | _ =>
                let pBlk : Block := { params := baseParams, body := baseBody, term := rTerm renPeel labPeel blk.term, cold := blk.cold }
                (pBlk :: acc, ex, frCur)
          else if isColdBack then
            match blk.term with
            | .jump eBack =>
                let eBackRen : Edge := { target := h, args := eBack.args.map (rArg renPeel) }
                let pBlk : Block := { params := baseParams, body := baseBody, term := .jump eBackRen, cold := blk.cold }
                (pBlk :: acc, ex, frCur)
            | _ =>
                let pBlk : Block := { params := baseParams, body := baseBody, term := rTerm renPeel labPeel blk.term, cold := blk.cold }
                (pBlk :: acc, ex, frCur)
          else
            let pBlk : Block := { params := baseParams, body := baseBody, term := rTerm renPeel labPeel blk.term, cold := blk.cold }
            (pBlk :: acc, ex, frCur)

def peelAndBceSpecialLoop (F : Func) (h : Label) : Option Func :=
  let n := F.blocks.size
  if h == 0 || h ≥ n then none
  else
    let doms := FastDom.ofFunc F
    let preds := F.preds
    let backSrcs := (preds[h]?.getD []).filter fun b => doms.dominates h b
    if backSrcs.isEmpty then none
    else
      let loopNodes := naturalLoopNodes n preds h backSrcs
      let loopList := sortNat (listMapFst loopNodes.toList)
      if loopList.length > maxRegionBlocks then none
      else
        match F.blocks[h]? with
        | none => none
        | some hdr =>
          if hdr.cold || hdr.params.isEmpty then none
          else
            let loopBlocks := getBlocksList F loopList
            if loopBlocks.length != loopList.length then none
            else
              let inBSet := inBoundsLoopNodes F loopNodes loopList h
              let inBBlocks : List Block := loopList.filterMap fun b =>
                if inBSet.contains b then F.blocks[b]? else none
              if inBBlocks.any (fun blk => bodyHasCall blk.body) then none
              else
                if inBBlocks.any (fun blk => (tagTest? blk.term).isSome) then none
                else
                  let outside := dedupNatFirst ((preds[h]?.getD []).filter fun p => !loopNodes.contains p)
                  match (match outside with
                      | [ph] =>
                          match F.blocks[ph]? with
                          | some phBlk =>
                              if ph < h && phBlk.params.isEmpty && phBlk.body.isEmpty then
                                match phBlk.term with
                                | .jump e => if e.target == h then some (ph, e) else none
                                | _ => none
                              else none
                          | none => none
                      | _ => none) with
                  | none => none
                  | some (ph, eToH) =>
                    let region := (List.range n).filter fun b => doms.dominates h b
                    if region.isEmpty || region.length > maxRegionBlocks then none
                    else
                      if n + 2 * region.length + 16 > maxFuncBlocks then none
                      else
                        let defMap := defBlockMap F
                        let domStrictH (x : VReg) : Bool :=
                          match defMap.get? x with
                          | some db => db != h && doms.dominates db h
                          | none => false
                        let domStrictHArg : Arg → Bool
                          | .imm _ => true
                          | .v x => domStrictH x
                        let hotBacks := backSrcs.filter fun b => inBSet.contains b
                        if hotBacks.isEmpty || hotBacks.length > 4 then none
                        else
                          let domAllHot (b : Label) : Bool := hotBacks.all fun hb => doms.dominates b hb
                          -- Collect invariant header loads `lenR = load.64 [arr + 8]` dominating all `hotBacks`
                          let hdrLoads : List (VReg × VReg) :=
                            (F.rpo.toList.filter fun b => loopNodes.contains b && domAllHot b).foldl (init := []) fun acc b =>
                              match F.blocks[b]? with
                              | none => acc
                              | some blk =>
                                  blk.body.foldl (init := acc) fun a st =>
                                    match st with
                                    | .call .. => []
                                    | .assign lenR (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
                                        if domStrictH arr && !(a.any fun (a0, _) => a0 == arr) then a ++ [(arr, lenR)] else a
                                    | _ => a
                          if hdrLoads.isEmpty || hdrLoads.length > 3 then none
                          else
                            let allHdrRegsOf (arr : VReg) : List VReg :=
                              loopBlocks.flatMap fun blk =>
                                blk.body.toList.filterMap fun
                                  | .assign r (.load .w64 .zero { base := some (.v a), index := none, disp := 8 }) =>
                                      if a == arr then some r else none
                                  | _ => none
                            -- Pattern A: masked index `idx = x &&& mask` (or tagged `(x &&& mask) >>> 1`) where `mask` is
                            -- loop-invariant, checked against `[arr + 8]` via `ult`/`uge`.
                            let maskedDefs : List (VReg × Arg × Bool) := loopBlocks.flatMap fun blk =>
                              let rawAnds : List (VReg × Arg) := blk.body.toList.filterMap fun
                                | .assign r (.bin .and .w64 a b) =>
                                    if domStrictHArg b then some (r, b)
                                    else if domStrictHArg a then some (r, a)
                                    else none
                                | _ => none
                              let shrAnds : List (VReg × Arg × Bool) := blk.body.toList.filterMap fun
                                | .assign r (.bin .shr .w64 (.v x) (.imm 1)) =>
                                    (assocFindNat x rawAnds).map fun (_, m) => (r, m, true)
                                | _ => none
                              (rawAnds.map fun (r, m) => (r, m, false)) ++ shrAnds
                            let maskGuards : List (VReg × Arg × Bool) :=
                              hdrLoads.flatMap fun (arr, lenR) =>
                                let arrLenRegs := allHdrRegsOf arr
                                let matched? := loopBlocks.findSome? fun blk =>
                                  match blk.term with
                                  | .br .ult .w64 (.v idx) (.v lr) _ _ | .br .uge .w64 (.v idx) (.v lr) _ _ =>
                                      if arrLenRegs.contains lr then
                                        (assocFindNat idx maskedDefs).map fun (_, m, isShr1) => (lenR, m, isShr1)
                                      else none
                                  | _ => none
                                match matched? with | some g => [g] | none => []
                            -- Pattern B: raw / variable-step / decrementing / affine-fuel upper bound `limArg`:
                            -- find a loop-exiting branch `ult/ule` on `iv` (or `iv + step`) against a loop-invariant `lim`,
                            -- or a decrementing `sub a b` where `a` is loop-invariant or bounded by `lim`.
                            let rawLim? : Option (VReg × Arg) :=
                              if !maskGuards.isEmpty then none
                              else
                                match findLoopUpper F preds loopNodes (some (defMap, doms, h)) h 3 with
                                | some (_, iv, lim, _) => some (iv, lim)
                                | none =>
                                    -- Also match `add sum = iv + step; br ule sum, lim` (variable-step / affine-fuel)
                                    -- or `br ugt iv, 0` with `idx = iv - step` and `iv ≤ lim` (from `hdr.params` + init).
                                    let addMap : List (VReg × VReg) := loopBlocks.flatMap fun blk =>
                                      blk.body.toList.filterMap fun
                                        | .assign r (.bin .add .w64 (.v a) (.v b)) =>
                                            if hdr.params.contains a && domStrictH b then some (r, a)
                                            else if hdr.params.contains b && domStrictH a then some (r, b)
                                            else none
                                        | .assign r (.bin .add .w64 (.v a) (.imm _))
                                        | .assign r (.bin .add .w64 (.imm _) (.v a)) =>
                                            if hdr.params.contains a then some (r, a) else none
                                        | _ => none
                                    let rawLim1? := loopBlocks.findSome? fun blk =>
                                      match blk.term with
                                      | .br .ule .w64 (.v iv) lim tE fE
                                      | .br .ult .w64 (.v iv) lim tE fE =>
                                          if hdr.params.contains iv && domStrictHArg lim &&
                                             loopNodes.contains tE.target && !loopNodes.contains fE.target then
                                            some (iv, lim)
                                          else none
                                      | .br .uge .w64 lim (.v iv) tE fE
                                      | .br .ugt .w64 lim (.v iv) tE fE =>
                                          if hdr.params.contains iv && domStrictHArg lim &&
                                             loopNodes.contains tE.target && !loopNodes.contains fE.target then
                                            some (iv, lim)
                                          else none
                                      | _ => none
                                    match rawLim1? with
                                    | some r => some r
                                    | none =>
                                    loopBlocks.findSome? fun blk =>
                                      match blk.term with
                                      | .br .ule .w64 (.v sumR) lim tE fE =>
                                          if domStrictHArg lim && loopNodes.contains tE.target && !loopNodes.contains fE.target then
                                            (assocFindNat sumR addMap).map fun (_, iv) => (iv, lim)
                                          else none
                                      | .br .ugt .w64 (.v sumR) lim fE tE =>
                                          if domStrictHArg lim && loopNodes.contains tE.target && !loopNodes.contains fE.target then
                                            (assocFindNat sumR addMap).map fun (_, iv) => (iv, lim)
                                          else none
                                      | _ => none
                            -- Collect derived raw indices bounded by `rawLim?`: `iv` itself, `iv - b`, or `lim - b`.
                            let rawGuards : List (VReg × Arg) := match rawLim? with
                              | none => []
                              | some (iv, lim) =>
                                  let derivedIdxs : Src.NatSet := loopBlocks.foldl (init := Src.NatSet.ofList [iv]) fun acc blk =>
                                    blk.body.foldl (init := acc) fun s st =>
                                      match st with
                                      | .assign r (.bin .sub .w64 (.v a) _) =>
                                          if a == iv || (.v a) == lim then s.insert r else s
                                      | .assign r (.bin .add .w64 (.v a) (.imm k))
                                      | .assign r (.bin .add .w64 (.imm k) (.v a)) =>
                                          let neg := 2 ^ 64 - k.toNat
                                          if (a == iv || (.v a) == lim) && 1 ≤ neg && neg < 2 ^ 31 then s.insert r else s
                                      | _ => s
                                  hdrLoads.flatMap fun (arr, lenR) =>
                                    let arrLenRegs := allHdrRegsOf arr
                                    let hasCheck := loopBlocks.any fun blk =>
                                      match blk.term with
                                      | .br .ult .w64 (.v idx) (.v lr) _ _ | .br .uge .w64 (.v idx) (.v lr) _ _ =>
                                          derivedIdxs.contains idx && arrLenRegs.contains lr
                                      | _ => false
                                    if hasCheck then [(lenR, lim)] else []
                            if maskGuards.isEmpty && rawGuards.isEmpty then none
                            else
                              let allStores := inBBlocks.flatMap fun blk =>
                                blk.body.toList.filterMap fun | .store w m _ => some (w, m) | _ => none
                              let dstInfo? : Option (VReg × X86.Scale) :=
                                if allStores.isEmpty then none
                                else
                                  allStores.foldl (init := (none : Option (VReg × X86.Scale))) fun acc (w, m) =>
                                    match m.base, m.index with
                                    | some (.v d), some (_, sc) =>
                                        if domStrictH d && m.disp == 24 && w.bytes ≤ sc.word.toNat then
                                          match acc with
                                          | none => some (d, sc)
                                          | some (d0, sc0) => if d == d0 && sc == sc0 then some (d0, sc0) else none
                                        else none
                                    | _, _ => none
                              if !allStores.isEmpty && dstInfo?.isNone then none
                              else
                                let readArrs : List VReg := match dstInfo? with
                                  | none => []
                                  | some (dst, _) => ((listMapFst hdrLoads)).filter (· != dst)
                                if readArrs.length > 2 then none
                                else
                                  let disjBound? : Option Arg :=
                                    if !maskGuards.isEmpty then
                                      match maskGuards.head? with
                                      | some (_, m, false) => some m
                                      | _ => none
                                    else rawLim?.map Prod.snd
                                  if !readArrs.isEmpty && disjBound?.isNone then none
                                  else
                                    let rLen := region.length
                                    let fastBase : Label := n
                                    let peelBase : Label := fastBase + rLen
                                    let fastLab : Src.NatMap Label :=
                                      region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (fastBase + i)
                                    let peelLab : Src.NatMap Label :=
                                      region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (peelBase + i)
                                    let labFast (l : Label) : Label := fastLab.getD l l
                                    let labPeel (l : Label) : Label := peelLab.getD l l
                                    let regionBlocks := getBlocksList F region
                                    let defs := dedupNatFirst (regionBlocks.flatMap Block.defs)
                                    let fr0 := nextFreshVReg F
                                    let (renFast, fr1) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), fr0))
                                      fun (m, fr) v => (m.insert v fr, fr + 1)
                                    let (renPeel, fr2) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), fr1))
                                      fun (m, fr) v => (m.insert v fr, fr + 1)
                                    let hFast := labFast h
                                    let hPeel := labPeel h
                                    let eToPeel : Edge := { eToH with target := hPeel }
                                    let hi24 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 64 - 24)
                                    let lim58 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 58)
                                    let before : List Block := (List.range n).filterMap fun b =>
                                      if b == ph then some { params := [], body := #[], term := .jump eToPeel, cold := false }
                                      else F.blocks[b]?
                                    let hdrLoadOf : Src.NatMap VReg :=
                                      hdrLoads.foldl (init := .leaf) fun m (arr, lenR) => m.insert arr (rv renPeel lenR)
                                    let rStmtFast (s : Stmt) : Stmt :=
                                      match s with
                                      | .assign r (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
                                          match hdrLoadOf.get? arr with
                                          | some peelLen => .assign (rv renFast r) (.arg (.v peelLen))
                                          | none => rStmt renFast s
                                      | _ => rStmt renFast s
                                    let fastBlks : List Block := region.filterMap fun b => F.blocks[b]?.map fun blk =>
                                      { params := blk.params.map (rv renFast), body := blk.body.map rStmtFast
                                        term := rTerm renFast labFast blk.term, cold := blk.cold }
                                    let extraPostStart := peelBase + rLen
                                    let (peelBlksRev, extraPost, _) := peelSpecBuildPeel F region hotBacks backSrcs h hFast extraPostStart renPeel labPeel maskGuards rawGuards dstInfo? disjBound? readArrs hi24 lim58 fr2
                                    some { F with blocks := (before ++ fastBlks ++ peelBlksRev.reverse ++ extraPost).toArray }

/-- Apply `peelAndBceOneLoop` (and `peelAndBceSpecialLoop` fallback for masked/raw/decrementing
loops) to qualifying fast loops of `G` (up to 2 loops), keeping each peel only when it strictly
creates a non-cold loop with fewer `hdrLoads + traps`. -/
def peelAndBceFastLoops (G : Func) : Func :=
  let rec go : Nat → Func → Func
    | 0, cur => cur
    | fuel + 1, cur =>
        match (loopHeaders cur).findSome? (fun h =>
          let before := loopHeaderTrapCost cur h
          if before == 0 then none
          else
            let cand? := match peelAndBceOneLoop cur h with | some c => some c | none => peelAndBceSpecialLoop cur h
            match cand? with
            | none => none
            | some cand =>
                let cur' := gvnFunc cand
                if countFastLoopsBelow cur' before > countFastLoopsBelow cur before then some cur'
                else none) with
        | some cur' => go fuel cur'
        | none => cur
  go 2 G

/-- Unswitch every qualifying loop of `F` (innermost first), or entry-unswitch a qualifying
call-free straight-line function, fold the decided tests with `gvnFunc`, optionally peel and
bounds-version already-unswitched fast loops, and keep the result only if the proved validator
accepts it against `F`. -/
def unswitchFunc (F : Func) : Func :=
  if trivialStub F || F.blocks.size > maxFuncBlocks then F
  else
    let n := F.blocks.size
    let hs := loopHeaders F
    let G :=
      if hs.isEmpty then (unswitchEntry F).getD F
      else unswitchLoops (2 * n + maxGrowth) [] hs F
    if IxCC.Bootstrap.SelfHost.LirOptClean.eqFuncN (G, F) == 1 then
      if hs.isEmpty then F
      else
        let G2 := peelAndBceFastLoops F
        if IxCC.Bootstrap.SelfHost.LirOptClean.eqFuncN (G2, F) == 0 && G2.blocks.size ≤ maxFuncBlocks &&
           checkFuncWithPlan F G2 (inferFuncPlan F G2) then G2
        else F
    else
      let G1 := gvnFunc G
      let ok1 := G1.blocks.size ≤ maxFuncBlocks && checkFuncWithPlan F G1 (inferFuncPlan F G1)
      if !ok1 then F
      else if hs.isEmpty then
        -- Follow straight-line entry unswitching with up to 2 rounds of hot constant-index
        -- length-guard specialization + GVN (folding constant-index bounds checks and enabling
        -- straight-line store-to-load forwarding and DSE across unswitched regions).
        let rec specializeEntry : Nat → Func → Func
          | 0, cur => cur
          | fuel + 1, cur =>
              let cand := hoistDiamondBceFunc cur
              if IxCC.Bootstrap.SelfHost.LirOptClean.eqFuncN (cand, cur) == 1 || cand.blocks.size > maxFuncBlocks then cur
              else
                let cand' := gvnFunc cand
                if IxCC.Bootstrap.SelfHost.LirOptClean.eqFuncN (cand', cur) == 0 && cand'.blocks.size ≤ maxFuncBlocks &&
                   checkFuncWithPlan F cand' (inferFuncPlan F cand') then
                  specializeEntry fuel cand'
                else cur
        specializeEntry 2 G1
      else
        let G2 := peelAndBceFastLoops G1
        if IxCC.Bootstrap.SelfHost.LirOptClean.eqFuncN (G2, G1) == 0 && G2.blocks.size ≤ maxFuncBlocks &&
           checkFuncWithPlan F G2 (inferFuncPlan F G2) then G2
        else G1

/-- `unswitchFunc` on every function of `p` (the output of `Lir.Opt.run`), each kept only if it is
also well formed in `p`. The plain-RC `--opt` certificate producer's `optLir`. -/
def unswitchProgram (p : Program) : Program :=
  { p with funcs := (List.range p.funcs.size).toArray.map fun fi =>
      match p.funcs[fi]? with
      | none => default
      | some F =>
        let G := unswitchFunc F
        if G != F && checkFuncShapeClean p G && checkFuncSsaClean G then G else F }

/-- Strip-mine a 4×-unrolled clean counted loop chain (either 5-block merged
`c0 -> b0 -> b1 -> b2 -> b3 -> c0` after `mergeJumpAt` or 8-block unmerged
`c0 -> body0 -> c1 -> body1 -> c2 -> body2 -> c3 -> body3 -> c0`, step `1` or `2`):
guards `lim ≥ 3*step + 1` and `lim4 := lim - 3*step < 2^58` in `ph`, and versions `c0` into a
single-test main header `br ult iv, lim4 -> b0_fast, shift c0` (using the original loop as the
scalar tail). Under `gvnFunc` all 3 internal bounds checks fold to `true` and `(iv + 2k) >>> 1`
folds into shared-index displaced addressing `[base + idx0*s + 24 + k*s]`, after which `mergeJump`
collapses all 4 bodies into one straight-line basic block. -/
private def stripMine4EmitBefore (F : Func) (n ph c0 body0 : Label) (chain : List Label)
    (iv0 lim4Reg : VReg) (limArg : Arg) (eToC0 : Edge) (renFast : Src.NatMap VReg)
    (h4Params : List VReg) (minLim subAmt fLen : Nat) (lim58 : IxCC.Lir.Word) : Option Func :=
    let cut1 : Label := ph + 1
    let gDelta : Nat := 4
    let fastBase : Label := c0 + gDelta
    let hopTailLbl : Label := fastBase + fLen
    let shift (l : Label) : Label :=
      if l ≥ c0 then l + gDelta + fLen + 1 else if l ≥ cut1 then l + gDelta else l
    let shiftEdge (e : Edge) : Edge := { e with target := shift e.target }
    let shiftTerm (t : Term) : Term := t.setEdges (t.edges.map shiftEdge)
    let fastLab : Src.NatMap Label :=
      chain.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert (shift b) (fastBase + i)
    let labFast (l : Label) : Label := fastLab.getD l l
    let eToC0' : Edge := shiftEdge eToC0
    let g1Lbl : Label := ph + 1
    let hopOrig0Lbl : Label := ph + 2
    let hopOrig1Lbl : Label := ph + 3
    let hopFastLbl : Label := ph + 4
    let before : List Block := (List.range cut1).filterMap fun b =>
      if b == ph then
        F.blocks[b]?.map fun blk =>
          { blk with
              term := .br .uge .w64 limArg (.imm (UInt64.ofNat minLim))
                { target := g1Lbl } { target := hopOrig0Lbl } }
      else F.blocks[b]?.map fun blk => { blk with term := shiftTerm blk.term }
    let g1Blk : Block :=
      { params := [], body := #[.assign lim4Reg (.bin .sub .w64 limArg (.imm (UInt64.ofNat subAmt)))]
        term := .br .ult .w64 (.v lim4Reg) (.imm lim58) { target := hopFastLbl } { target := hopOrig1Lbl }
        cold := false }
    let hopOrig0 : Block := { params := [], body := #[], term := .jump eToC0', cold := true }
    let hopOrig1 : Block := { params := [], body := #[], term := .jump eToC0', cold := true }
    let hopFastBlk : Block :=
      { params := [], body := #[], term := .jump { target := fastBase, args := eToC0'.args }, cold := false }
    let mid : List Block := (List.range (c0 - cut1)).filterMap fun d =>
      F.blocks[cut1 + d]?.map fun blk => { blk with term := shiftTerm blk.term }
    let h4Blk : Block :=
      { params := h4Params, body := #[]
        term := .br .ult .w64 (.v (rv renFast iv0)) (.v lim4Reg)
          { target := labFast (shift body0), args := [] }
          { target := hopTailLbl, args := [] }
        cold := false }
    let restFastBlks : List Block := (chain.drop 1).filterMap fun b => F.blocks[b]?.map fun blk =>
      { params := blk.params.map (rv renFast)
        body := blk.body.map (rStmt renFast)
        term := rTerm renFast labFast (shiftTerm blk.term)
        cold := blk.cold }
    let hopTailBlk : Block :=
      { params := [], body := #[], term := .jump { target := shift c0, args := listMapArgV h4Params }, cold := false }
    let after : List Block := (List.range (n - c0)).filterMap fun d =>
      F.blocks[c0 + d]?.map fun blk => { blk with term := shiftTerm blk.term }
    some { F with
      blocks := (before ++ [g1Blk, hopOrig0, hopOrig1, hopFastBlk] ++ mid ++ [h4Blk] ++ restFastBlks ++ [hopTailBlk] ++ after).toArray }

private def stripMine4EmitAfter (F : Func) (n ph c0 body0 : Label) (chain : List Label)
    (iv0 lim4Reg : VReg) (limArg : Arg) (eToC0 : Edge) (renFast : Src.NatMap VReg)
    (h4Params : List VReg) (minLim subAmt fLen : Nat) (lim58 : IxCC.Lir.Word) : Option Func :=
    let fastBase : Label := c0
    let hopTailLbl : Label := fastBase + fLen
    let shift (l : Label) : Label := if l ≥ c0 then l + fLen + 1 else l
    let shiftEdge (e : Edge) : Edge := { e with target := shift e.target }
    let shiftTerm (t : Term) : Term := t.setEdges (t.edges.map shiftEdge)
    let fastLab : Src.NatMap Label :=
      chain.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert (shift b) (fastBase + i)
    let labFast (l : Label) : Label := fastLab.getD l l
    let eToC0' : Edge := shiftEdge eToC0
    let g1Lbl : Label := n + fLen + 1
    let hopOrig0Lbl : Label := n + fLen + 2
    let hopOrig1Lbl : Label := n + fLen + 3
    let hopFastLbl : Label := n + fLen + 4
    let before : List Block := (List.range c0).filterMap fun b =>
      F.blocks[b]?.map fun blk => { blk with term := shiftTerm blk.term }
    let h4Blk : Block :=
      { params := h4Params, body := #[]
        term := .br .ult .w64 (.v (rv renFast iv0)) (.v lim4Reg)
          { target := labFast (shift body0), args := [] }
          { target := hopTailLbl, args := [] }
        cold := false }
    let restFastBlks : List Block := (chain.drop 1).filterMap fun b => F.blocks[b]?.map fun blk =>
      { params := blk.params.map (rv renFast)
        body := blk.body.map (rStmt renFast)
        term := rTerm renFast labFast (shiftTerm blk.term)
        cold := blk.cold }
    let hopTailBlk : Block :=
      { params := [], body := #[], term := .jump { target := shift c0, args := listMapArgV h4Params }, cold := false }
    let after : List Block := (List.range (n - c0)).filterMap fun d =>
      let orig := c0 + d
      if orig == ph then
        F.blocks[orig]?.map fun blk =>
          { blk with
              term := .br .uge .w64 limArg (.imm (UInt64.ofNat minLim))
                { target := g1Lbl } { target := hopOrig0Lbl } }
      else F.blocks[orig]?.map fun blk => { blk with term := shiftTerm blk.term }
    let g1Blk : Block :=
      { params := [], body := #[.assign lim4Reg (.bin .sub .w64 limArg (.imm (UInt64.ofNat subAmt)))]
        term := .br .ult .w64 (.v lim4Reg) (.imm lim58) { target := hopFastLbl } { target := hopOrig1Lbl }
        cold := false }
    let hopOrig0 : Block := { params := [], body := #[], term := .jump eToC0', cold := true }
    let hopOrig1 : Block := { params := [], body := #[], term := .jump eToC0', cold := true }
    let hopFastBlk : Block :=
      { params := [], body := #[], term := .jump { target := fastBase, args := eToC0'.args }, cold := false }
    some { F with
      blocks := (before ++ [h4Blk] ++ restFastBlks ++ [hopTailBlk] ++ after ++ [g1Blk, hopOrig0, hopOrig1, hopFastBlk]).toArray }


private def sm4StepFromStmt (ivPrev nxt : VReg) : Stmt → Option Nat
  | .assign r (.bin .add .w64 (.v x) (.imm d))
  | .assign r (.bin .add .w64 (.imm d) (.v x)) =>
      if r == nxt && x == ivPrev && (d == 1 || d == 2) then some d.toNat else none
  | .assign r (.addr { base := some (.v x), index := none, disp := d }) =>
      if r == nxt && x == ivPrev && (d == 1 || d == 2) then some d.toNat else none
  | _ => none

private def sm4FindStep1 (iv0 : VReg) (blk : Block) (a : Arg) : Option Nat :=
  match a with
  | .v nxt => blk.body.toList.findSome? (sm4StepFromStmt iv0 nxt)
  | _ => none

private def sm4IsStepIn (iv0 : VReg) (blk : Block) (ivPrev : VReg) (step k : Nat) (a : Arg) : Bool :=
  let stepW := UInt64.ofNat step
  let totW := UInt64.ofNat (k * step)
  let stepI := Int.ofNat step
  let totI := Int.ofNat (k * step)
  match a with
  | .v nxt =>
      blk.body.any fun
        | .assign r (.bin .add .w64 (.v x) (.imm d))
        | .assign r (.bin .add .w64 (.imm d) (.v x)) =>
            r == nxt && ((x == ivPrev && d == stepW) || (x == iv0 && d == totW))
        | .assign r (.addr { base := some (.v x), index := none, disp := d }) =>
            r == nxt && ((x == ivPrev && d == stepI) || (x == iv0 && d == totI))
        | _ => false
  | _ => false

private def sm4BodyOk (preds : Array (List Label)) (blk : Block) (bLbl : Label) : Bool :=
  !blk.cold && blk.params.isEmpty && blk.body.size ≤ 20 &&
  !bodyHasCall blk.body && (preds[bLbl]?.getD []).length == 1

private def sm4CheckMerged (F : Func) (preds : Array (List Label)) (loopNodes : Src.NatSet)
    (iv0 : VReg) (limArg : Arg) (step : Nat) (bLbl : Label) (ivPrev : VReg) (k : Nat) :
    Option (VReg × Label) :=
  match F.blocks[bLbl]? with
  | none => none
  | some blk =>
      if !sm4BodyOk preds blk bLbl then none
      else match blk.term with
      | .br .ult .w64 (.v iv) lim tE fE =>
          if lim == limArg && sm4IsStepIn iv0 blk ivPrev step k (.v iv) && tE.args.isEmpty &&
             loopNodes.contains tE.target && !loopNodes.contains fE.target then
            some (iv, tE.target)
          else none
      | _ => none

private def sm4CheckCopy (F : Func) (preds : Array (List Label)) (loopNodes : Src.NatSet)
    (c0ParamLen ivIdx : Nat) (limArg : Arg) (cLbl : Label) : Option (VReg × Label) :=
  match F.blocks[cLbl]? with
  | none => none
  | some blk =>
      if blk.cold || !blk.body.isEmpty || blk.params.length != c0ParamLen then none
      else if (preds[cLbl]?.getD []).length != 1 then none
      else match blk.params[ivIdx]? with
      | none => none
      | some iv =>
          match blk.term with
          | .br .ult .w64 (.v iv') lim tE fE =>
              if iv' == iv && lim == limArg && tE.args.isEmpty &&
                 loopNodes.contains tE.target && !loopNodes.contains fE.target then
                some (iv, tE.target)
              else none
          | _ => none

private def sm4CheckBody (F : Func) (preds : Array (List Label))
    (c0ParamLen ivIdx : Nat) (iv0 : VReg) (step : Nat) (bLbl : Label) (ivPrev : VReg) (k : Nat) :
    Option Label :=
  match F.blocks[bLbl]? with
  | none => none
  | some blk =>
      if !sm4BodyOk preds blk bLbl then none
      else match blk.term with
      | .jump e =>
          if e.args.length != c0ParamLen then none
          else match e.args[ivIdx]? with
          | none => none
          | some nxtArg => if sm4IsStepIn iv0 blk ivPrev step k nxtArg then some e.target else none
      | _ => none

def stripMine4OneLoop (F : Func) (c0 : Label) : Option Func :=
  let n := F.blocks.size
  if c0 == 0 || c0 ≥ n || n + 20 > maxFuncBlocks then none
  else
  let doms := FastDom.ofFunc F
  let preds := F.preds
  let backSrcs := (preds[c0]?.getD []).filter fun b => doms.dominates c0 b
  if backSrcs.length != 1 then none
  else
  let loopNodes := naturalLoopNodes n preds c0 backSrcs
  let loopList := sortNat (listMapFst loopNodes.toList)
  if loopList.length != 5 && loopList.length != 8 then none
  else match F.blocks[c0]? with
  | none => none
  | some c0Blk =>
  if c0Blk.cold || c0Blk.params.isEmpty || !c0Blk.body.isEmpty then none
  else
  let outside := dedupNatFirst ((preds[c0]?.getD []).filter fun p => !loopNodes.contains p)
  let phOpt : Option (Label × Edge) := match outside with
    | [ph] =>
        match F.blocks[ph]? with
        | some phBlk =>
            if ph != c0 then
              match phBlk.term with
              | .jump e => if e.target == c0 then some (ph, e) else none
              | _ => none
            else none
        | none => none
    | _ => none
  match phOpt with
  | none => none
  | some (ph, eToC0) =>
  let defMap := defBlockMap F
  let limOpt : Option (VReg × Arg × Label) := match c0Blk.term with
    | .br .ult .w64 (.v iv) lim tE fE =>
        let limOk : Bool := match lim with
          | .imm k => k.toNat ≥ 4 && k.toNat < 2 ^ 58
          | .v lr => match defMap.get? lr with | some db => doms.dominates db ph | none => false
        if limOk && tE.args.isEmpty && loopNodes.contains tE.target && !loopNodes.contains fE.target then
          some (iv, lim, tE.target)
        else none
    | _ => none
  match limOpt with
  | none => none
  | some (iv0, limArg, body0) =>
  match c0Blk.params.idxOf? iv0 with
  | none => none
  | some ivIdx =>
  let c0ParamLen := c0Blk.params.length
  let chainOpt : Option (Nat × List Label) :=
    if loopList.length == 5 then
      match F.blocks[body0]? with
      | none => none
      | some b0Blk =>
        if !sm4BodyOk preds b0Blk body0 then none
        else match b0Blk.term with
        | .br .ult .w64 (.v iv1) lim tE fE =>
            if lim == limArg && tE.args.isEmpty && loopNodes.contains tE.target && !loopNodes.contains fE.target then
              let b1 := tE.target
              match sm4FindStep1 iv0 b0Blk (.v iv1) with
              | none => none
              | some step =>
                match sm4CheckMerged F preds loopNodes iv0 limArg step b1 iv1 2 with
                | none => none
                | some (iv2, b2) =>
                  match sm4CheckMerged F preds loopNodes iv0 limArg step b2 iv2 3 with
                  | none => none
                  | some (iv3, b3) =>
                    match F.blocks[b3]? with
                    | none => none
                    | some b3Blk =>
                      if !sm4BodyOk preds b3Blk b3 then none
                      else match b3Blk.term with
                      | .jump e =>
                          if e.target != c0 || e.args.length != c0ParamLen then none
                          else match e.args[ivIdx]? with
                          | none => none
                          | some nxtArg =>
                              if sm4IsStepIn iv0 b3Blk iv3 step 4 nxtArg then
                                some (step, [c0, body0, b1, b2, b3])
                              else none
                      | _ => none
            else none
        | _ => none
    else
      match F.blocks[body0]? with
      | none => none
      | some b0Blk =>
        if !sm4BodyOk preds b0Blk body0 then none
        else match b0Blk.term with
        | .jump e =>
            if e.args.length != c0ParamLen then none
            else match e.args[ivIdx]? with
            | none => none
            | some nxtArg =>
              match sm4FindStep1 iv0 b0Blk nxtArg with
              | none => none
              | some step =>
                let c1 := e.target
                match sm4CheckCopy F preds loopNodes c0ParamLen ivIdx limArg c1 with
                | none => none
                | some (iv1, body1) =>
                  match sm4CheckBody F preds c0ParamLen ivIdx iv0 step body1 iv1 2 with
                  | none => none
                  | some c2 =>
                    match sm4CheckCopy F preds loopNodes c0ParamLen ivIdx limArg c2 with
                    | none => none
                    | some (iv2, body2) =>
                      match sm4CheckBody F preds c0ParamLen ivIdx iv0 step body2 iv2 3 with
                      | none => none
                      | some c3 =>
                        match sm4CheckCopy F preds loopNodes c0ParamLen ivIdx limArg c3 with
                        | none => none
                        | some (iv3, body3) =>
                          match sm4CheckBody F preds c0ParamLen ivIdx iv0 step body3 iv3 4 with
                          | none => none
                          | some cEnd =>
                            if cEnd == c0 then some (step, [c0, body0, c1, body1, c2, body2, c3, body3])
                            else none
        | _ => none
  match chainOpt with
  | none => none
  | some (step, chain) =>
  let subAmt : Nat := 3 * step
  let minLim : Nat := subAmt + 1
  let limOk2 := match limArg with | .imm k => !(k.toNat < minLim) | _ => true
  if !limOk2 || (dedupNatFirst chain).length != loopList.length || !allInSet loopNodes chain then none
  else
  -- Layout (exact 1:1 clock-tick preservation & zero critical edges for both `ph < c0` and `ph > c0`):
  --   `h4` is always placed strictly before `shift c0` so `h4 -> shift c0` is a 0-tick forward relay.
  --   When `ph < c0`: `[0..ph], [g1, hopOrig0, hopOrig1, hopFast], [ph+1..c0-1], [h4..], [c0..n-1]`.
  --   When `ph > c0`: `[0..c0-1], [h4..], [c0..n-1] (with ph' rewritten), [g1, hopOrig0, hopOrig1, hopFast]`.
  let fLen : Nat := chain.length
  let lim58 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 58)
  let chainBlocks := getBlocksList F chain
  let defs := dedupNatFirst (chainBlocks.flatMap Block.defs)
  let lim4Reg : VReg := nextFreshVReg F
  let (renFast, _) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), lim4Reg + 1))
    fun (m, fr) v => (m.insert v fr, fr + 1)
  let h4Params := c0Blk.params.map (rv renFast)
  if ph < c0 then
    stripMine4EmitBefore F n ph c0 body0 chain iv0 lim4Reg limArg eToC0 renFast h4Params minLim subAmt fLen lim58
  else
    stripMine4EmitAfter F n ph c0 body0 chain iv0 lim4Reg limArg eToC0 renFast h4Params minLim subAmt fLen lim58

/-- Apply `stripMine4OneLoop` + `gvnFunc` to up to 2 qualifying 4×-unrolled loops in `F`,
returning `some (G, pl)` only when `checkFuncWithPlan F G pl` accepts the result. -/
def stripMine4Func (F : Func) : Option (Func × IxCC.Bootstrap.SelfHost.LirOptClean.FuncPlan) :=
  if trivialStub F || F.blocks.size > maxFuncBlocks then none
  else
    let rec go : Nat → Func → Func
      | 0, cur => cur
      | fuel + 1, cur =>
          match (loopHeaders cur).findSome? (fun h =>
            match stripMine4OneLoop cur h with
            | none => none
            | some cand =>
                let cur' := gvnFunc cand
                if IxCC.Bootstrap.SelfHost.LirOptClean.eqFuncN (cur', cur) == 0 && cur'.blocks.size ≤ maxFuncBlocks then some cur' else none) with
          | some cur' => go fuel cur'
          | none => cur
    let G := go 2 F
    if IxCC.Bootstrap.SelfHost.LirOptClean.eqFuncN (G, F) == 1 then none
    else
      let pl := inferFuncPlan F G
      if checkFuncWithPlan F G pl then some (G, pl) else none


end TagUnswitch

namespace GuardPeel

open IxCC
open IxCC.Lir (VReg Label Arg Addr Base Rhs Stmt Edge Term Block Func Program)
open IxCC.Bootstrap.SelfHost.LirOptClean (naturalLoopNodes defBlockMap nextFreshVReg pruneUnreachable checkFuncWithPlan
  inferFuncPlan inferFuncPlanAllDefs FuncPlan ProgPlan)
open IxCC.Bootstrap.SelfHost.LirOptClean.TagUnswitch (rv rStmt rTerm rEdge loopHeaders maxLoopBlocks maxRegionBlocks
  maxFuncBlocks trivialStub)

/-- A loop's set guard: block `g` holds `lr := load.64 [arr + 8]`, `tl := addr [lr + lr·1 + 1]`
(the array's tagged length) and ends in `br ult.64 iv, tl -> gt, _`. -/
structure SetGuard where
  g : Label
  arr : VReg
  lr : VReg
  tl : VReg
  gt : Edge

/-- `lr := load.64 [arr + 8]` (an array's length word); returns `(lr, arr)`. -/
def lenLoad? : Stmt → Option (VReg × VReg)
  | .assign lr (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) => some (lr, arr)
  | _ => none

/-- `tl := addr [lr + lr·1 + 1]`, the tagged form of length `lr`; returns `tl`. -/
def tagLen? (lr : VReg) : Stmt → Option VReg
  | .assign tl (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
      if l1 == lr && l2 == lr then some tl else none
  | _ => none

/-- The set guard of block `g` on the loop index `iv`, if it has one, over an array defined
above the loop: `tl` and `lr` may be defined in any block of the loop (`loopBody`), e.g. when the
length load is shared with a bounds test of the same array earlier in the iteration. -/
def setGuardIn (iv : VReg) (above : VReg → Bool) (inLoop : Label → Bool) (loopBody : List Stmt)
    (g : Label) (blk : Block) : Option SetGuard :=
  match blk.term with
  | .br .ult .w64 (.v x) (.v tl) gt gf =>
      if x != iv || !inLoop gt.target || !inLoop gf.target then none
      else loopBody.findSome? fun s =>
        match lenLoad? s with
        | some (lr, arr) =>
            if above arr && loopBody.any (fun s' => tagLen? lr s' == some tl) then
              some { g, arr, lr, tl, gt }
            else none
        | none => none
  | _ => none

/-- `2^58`: with `lim < 2^58` the validator keeps `[arr + 8]` across the loop's stores
`[arr + idx·8 + 24]` (`symAddrDisjointEx`). -/
def lim58 : Lir.Word := UInt64.ofNat (2 ^ 58)

/-- The most source arrays one loop is versioned on (each adds three guards; `checkEdge`'s
`maxEdgeHops` bounds the chain from the peeled latch to `F`). -/
def maxSrc : Nat := 3

/-- Peel and version the loop at header `h` of `G` (see the module doc). Every new block is
appended; the old region becomes unreachable (removed by `pruneUnreachable`). -/
def peelAt (G : Func) (h : Label) (withSrc : Bool := true) : Option Func :=
  let n := G.blocks.size
  if h == 0 || h ≥ n then none
  else
    let doms := FastDom.ofFunc G
    let preds := G.preds
    let backSrcs := (preds[h]?.getD []).filter fun b => doms.dominates h b
    if backSrcs.isEmpty then none
    else
      let loopNodes := naturalLoopNodes n preds h backSrcs
      let loopList := sortNat (listMapFst loopNodes.toList)
      if loopList.length > maxLoopBlocks then none
      else
        match (G.blocks[h]?) with
        | none => none
        | some hdr =>
          if hdr.cold then none
          else
            let blocksOf : List Block := getBlocksList G loopList
            if blocksOf.length != loopList.length then none
            else
              if blocksOf.any (fun blk => bodyHasCall blk.body) then none
              else
                if blocksOf.any (fun blk => (TagUnswitch.tagTest? blk.term).isSome) then none
                else
                  let defMap := defBlockMap G
                  let above (x : VReg) : Bool :=
                    match defMap.get? x with
                    | some db => db != h && doms.dominates db h
                    | none => false
                  -- the header's test `iv < lim` (body in the loop, exit outside)
                  match (match hdr.term with
                      | .br .ult .w64 (.v iv) lim t f =>
                          if hdr.params.contains iv && loopNodes.contains t.target && !loopNodes.contains f.target &&
                             (match lim with | .imm _ => true | .v x => above x) then some (iv, lim) else none
                      | _ => none) with
                  | none => none
                  | some (iv, lim) =>
                    let loopBody : List Stmt := blocksOf.flatMap fun blk => blk.body.toList
                    match (loopList.findSome? fun b =>
                        G.blocks[b]?.bind (setGuardIn iv above loopNodes.contains loopBody b)) with
                    | none => none
                    | some sg =>
                      let storeBases := blocksOf.flatMap fun blk => blk.body.toList.filterMap fun
                        | .store _ m _ => some m.base
                        | _ => none
                      if storeBases.isEmpty || storeBases.any (· != some (Base.v sg.arr)) then none
                      else
                        if !backSrcs.all (fun b => doms.dominates sg.g b) then none
                        else
                          let region := (List.range n).filter fun b => doms.dominates h b
                          if region.length > maxRegionBlocks then none
                          else
                            if region.any (fun b => b != h && (preds[b]?.getD []).any fun p => doms.dominates b p) then none
                            else
                              let outside := dedupNatFirst ((preds[h]?.getD []).filter fun p => !loopNodes.contains p)
                              match (match outside with | [ph] => some ph | _ => none) with
                              | none => none
                              | some ph =>
                                match (G.blocks[ph]?) with
                                | none => none
                                | some phBlk =>
                                  match (match phBlk.term with
                                      | .jump e => if e.target == h then some e else none
                                      | _ => none) with
                                  | none => none
                                  | some eToH =>
                                    let rawIdx : List VReg := loopBody.filterMap fun
                                      | .assign x (.bin .shr .w64 (.v y) (.imm 1)) => if y == iv then some x else none
                                      | _ => none
                                    -- the in-bounds arm of a bounds test of the raw index against one of the lengths `ls`
                                    let boundsIn (ls : List VReg) (t : Term) : Option Edge :=
                                      match t with
                                      | .br .uge .w64 (.v x) (.v l) _ f => if ls.contains l && rawIdx.contains x then some f else none
                                      | .br .ult .w64 (.v x) (.v l) t _ => if ls.contains l && rawIdx.contains x then some t else none
                                      | _ => none
                                    let hasBounds : Bool := blocksOf.any fun blk => (boundsIn [sg.lr] blk.term).isSome
                                    let k := if hasBounds then 1 else 0
                                    -- the source arrays (`withSrc`): another array `s` defined above the loop whose length the loop
                                    -- loads once, `ls := load.64 [s + 8]`, and tests the raw index against. `F` reuses the peeled
                                    -- iteration's `ls_P` and takes the in-bounds arm, under `lim >>> 1 ≤ ls_P` and the two ring-gap
                                    -- guards `(lim >>> 1) <<< 3 ≤ (s + 8) - (arr + 24)`, `8 ≤ (arr + 24) - (s + 8)`, with which the
                                    -- validator keeps `[s + 8]` across the stores into `arr` (`ringGapDisjoint`)
                                    let srcLens : List (VReg × VReg) :=
                                      if !withSrc then []
                                      else
                                        let loads := loopBody.filterMap fun st =>
                                          match lenLoad? st with
                                          | some (ls, a) => if a != sg.arr && above a then some (ls, a) else none
                                          | none => none
                                        (loads.filter fun (ls, a) =>
                                          loads.all (fun (ls', a') => a' != a || ls' == ls) &&
                                          blocksOf.any fun blk => (boundsIn [ls] blk.term).isSome).take (maxSrc - k)
                                    let lensF : List VReg := sg.lr :: (listMapFst srcLens)
                                    -- layout: the relays (`M`, the guards `V_i`, one relay into `S` per guard, `Rf`), then `S`, `F`, `P`
                                    let r := region.length
                                    let gN := 2 + k + 3 * srcLens.length
                                    let mL := n
                                    let rfL := n + 2 * gN
                                    let sBase := rfL + 1
                                    let fBase := sBase + r
                                    let pBase := fBase + r
                                    let idx : Src.NatMap Nat := region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b i
                                    let labS (l : Label) : Label := match idx.get? l with | some i => sBase + i | none => l
                                    let labF (l : Label) : Label := match idx.get? l with | some i => fBase + i | none => l
                                    let labP (l : Label) : Label :=
                                      if l == h then mL else match idx.get? l with | some i => pBase + i | none => l
                                    let defs := (region.flatMap fun b => match G.blocks[b]? with
                                      | some blk => blk.defs
                                      | none => []) |> dedupNatFirst
                                    let fresh (base : VReg) : Src.NatMap VReg × VReg :=
                                      defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), base)) fun (m, fr) v =>
                                        (m.insert v fr, fr + 1)
                                    let (renS, fr1) := fresh (nextFreshVReg G)
                                    let (renP, fr2) := fresh fr1
                                    let (renF0, fr3) := fresh fr2
                                    let lrP := rv renP sg.lr
                                    let tlP := rv renP sg.tl
                                    let renF := srcLens.foldl (init := (renF0.insert sg.lr lrP).insert sg.tl tlP)
                                      fun m (ls, _) => m.insert ls (rv renP ls)
                                    let mParams := (List.range hdr.params.length).map (fr3 + ·)
                                    let copy (ren : Src.NatMap VReg) (lab : Label → Label) (blk : Block) : Block :=
                                      { params := blk.params.map (rv ren), body := blk.body.map (rStmt ren)
                                        term := rTerm ren lab blk.term, cold := blk.cold }
                                    let sBlocks := region.filterMap fun b => G.blocks[b]?.map (copy renS labS)
                                    let pBlocks := region.filterMap fun b => G.blocks[b]?.map (copy renP labP)
                                    -- in `F` every other read of `arr`'s length is the peeled iteration's too (the validator
                                    -- reads a source load of `[arr + 8]` from its memory invariant, a target load from memory)
                                    let reuseLen (s : Stmt) : Stmt :=
                                      match lenLoad? s with
                                      | some (x, a) => if a == sg.arr then .assign x (.arg (.v sg.lr)) else s
                                      | none => s
                                    -- `lr`, `tl` and the source lengths themselves are dropped from `F` (they are `lr_P`, `tl_P`,
                                    -- `ls_P` there)
                                    let keep (s : Stmt) : Bool :=
                                      lenLoad? s != some (sg.lr, sg.arr) && tagLen? sg.lr s != some sg.tl &&
                                      !(srcLens.any fun p => lenLoad? s == some p)
                                    let fBlocks := region.filterMap fun b => G.blocks[b]?.map fun blk =>
                                      let body := (blk.body.filter keep).map reuseLen
                                      if b == sg.g then
                                        { params := blk.params.map (rv renF), body := body.map (rStmt renF)
                                          term := .jump (rEdge renF labF sg.gt), cold := blk.cold }
                                      else
                                        let t : Term := match (if loopNodes.contains b then boundsIn lensF blk.term else none) with
                                          | some okE => .jump (rEdge renF labF okE)
                                          | none => rTerm renF labF blk.term
                                        { params := blk.params.map (rv renF), body := body.map (rStmt renF), term := t, cold := blk.cold }
                                    let toArgs := listMapArgV mParams
                                    -- `M`'s body (the only relay with one): `lim >>> 1`, and for the source arrays `(lim >>> 1) <<< 3`,
                                    -- `arr + 24` and per array `s + 8`, `(s + 8) - (arr + 24)`, `(arr + 24) - (s + 8)`
                                    let halfLim : VReg := fr3 + hdr.params.length
                                    let t3 : VReg := halfLim + 1
                                    let tb : VReg := halfLim + 2
                                    let srcRegs : List (VReg × VReg × VReg × VReg) :=
                                      srcLens.zipIdx.map fun ((ls, _), i) => (ls, halfLim + 3 + 3 * i, halfLim + 4 + 3 * i, halfLim + 5 + 3 * i)
                                    let mBody : Array Stmt :=
                                      (if hasBounds || !srcLens.isEmpty then #[.assign halfLim (.bin .shr .w64 lim (.imm 1))] else #[]) ++
                                      (if srcLens.isEmpty then #[] else
                                        #[.assign t3 (.bin .shl .w64 (.v halfLim) (.imm 3)),
                                          .assign tb (.addr { base := some (.v sg.arr), index := none, disp := 24 })]) ++
                                      (srcLens.zip srcRegs).foldl (init := (#[] : Array Stmt)) fun acc ((_, s), (_, ta, t1, t2)) =>
                                        acc ++ #[.assign ta (.addr { base := some (.v s), index := none, disp := 8 }),
                                                 .assign t1 (.bin .sub .w64 (.v ta) (.v tb)),
                                                 .assign t2 (.bin .sub .w64 (.v tb) (.v ta))]
                                    -- the guards, in order: `lim < 2^58` (in `M`), `lim ≤ tl_P`, `lim >>> 1 ≤ lr_P` (with `arr`'s own
                                    -- bounds test), then per source array its bound and its two ring-gap guards
                                    let conds : List (Lir.Cond × Arg × Arg) :=
                                      [(.ult, lim, .imm lim58), (.ule, lim, .v tlP)] ++
                                      (if hasBounds then [(.ule, .v halfLim, .v lrP)] else []) ++
                                      srcRegs.flatMap fun (ls, _, t1, t2) =>
                                        [(.ule, .v halfLim, .v (rv renP ls)), (.uge, .v t1, .v t3), (.uge, .v t2, .imm 8)]
                                    let toS : Block := { params := [], body := #[], cold := true, term := .jump { target := labS h, args := toArgs } }
                                    let guardBlocks : List Block := conds.zipIdx.map fun ((c, a, b), i) =>
                                      { params := if i == 0 then mParams else [], cold := hdr.cold
                                        body := if i == 0 then mBody else #[]
                                        term := .br c .w64 a b { target := if i + 1 < gN then n + i + 1 else rfL } { target := n + gN + i } }
                                    let relays : List Block :=
                                      guardBlocks ++ List.replicate gN toS ++
                                      [{ params := [], body := #[], cold := hdr.cold, term := .jump { target := labF h, args := toArgs } }]
                                    let hP := pBase + (idx.get? h).getD 0
                                    let G1 := G.blocks.set! ph { phBlk with term := .jump { eToH with target := hP } }
                                    some ({ G with blocks := G1 ++ (relays ++ sBlocks ++ fBlocks ++ pBlocks).toArray })

/-- Every qualifying loop of `G` peeled and versioned (headers of the original `G`, innermost
first; new blocks are appended, so earlier labels do not move), then the old regions removed. No
`gvnFunc` here: with a constant start index it would fold a peeled latch to an empty block, which
the plan inference would take for an exit trampoline. -/
def peelLoops (G : Func) (withSrc : Bool := true) : Func :=
  let n := G.blocks.size
  let H := (loopHeaders G).foldl (init := G) fun cur h =>
    if cur.blocks.size > 3 * n + 4 * TagUnswitch.maxGrowth then cur
    else (peelAt cur h withSrc).getD cur
  if IxCC.Bootstrap.SelfHost.LirOptClean.eqFuncN (H, G) == 1 then G else pruneUnreachable H

/-- `peelLoops` on the unswitched function `G` of source function `F`, kept with the plan
`inferFuncPlanAllDefs` infers only if the proved validator accepts that plan: first with the
source arrays versioned too, then (if that is refused) with the destination's guard alone. -/
def peelFunc (F G : Func) : Option (Func × FuncPlan) :=
  if trivialStub G || G.blocks.size > maxFuncBlocks then none
  else
    let attempt (H : Func) : Option (Func × FuncPlan) :=
      if IxCC.Bootstrap.SelfHost.LirOptClean.eqFuncN (H, G) == 1 || H.blocks.size > maxFuncBlocks then none
      else
        let pl := inferFuncPlanAllDefs F H
        if checkFuncWithPlan F H pl then some (H, pl) else none
    let H1 := peelLoops G true
    match attempt H1 with
    | some r => some r
    | none =>
        let H0 := peelLoops G false
        if IxCC.Bootstrap.SelfHost.LirOptClean.eqFuncN (H0, H1) == 1 then none else attempt H0

/-- The producer of `Lir.Opt.runLoopVersion` on one function: `TagUnswitch.unswitchFunc`, then
`peelFunc` on its result; the result with a plan the proved validator accepts (`inferFuncPlanAllDefs`'s
after the peel, `inferFuncPlan`'s after the unswitch alone), or `none` when neither applies. -/
def versionFunc (F : Func) : Option (Func × FuncPlan) :=
  let G := TagUnswitch.unswitchFunc F
  if IxCC.Bootstrap.SelfHost.LirOptClean.eqFuncN (G, F) == 1 then none
  else match peelFunc F G with
    | some r => some r
    | none => some (G, inferFuncPlan F G)

/-- The plain-RC `--opt` certificate producer's loop stage on `p` (the output of `Lir.Opt.run`):
`TagUnswitch.unswitchProgram`, then `peelFunc` on every function the unswitch changed. Returns
the program and, when some function was peeled, a plan for every changed function (`peelFunc`'s
for the peeled ones, `inferFuncPlan`'s for the others), which the certificate must carry. With
`allowPlan = false` nothing is peeled. -/
def produce (p : Program) (allowPlan : Bool := true) : Program × Option ProgPlan :=
  let q := TagUnswitch.unswitchProgram p
  if !allowPlan then (q, none)
  else
    let step : Array (Func × Option FuncPlan) := (List.range q.funcs.size).toArray.map fun fi =>
      match p.funcs[fi]?, q.funcs[fi]? with
      | some F, some G =>
          if IxCC.Bootstrap.SelfHost.LirOptClean.eqFuncN (G, F) == 1 then (G, none)
          else match peelFunc F G with
            | some (H, pl) =>
                if checkFuncShapeClean q H && checkFuncSsaClean H then (H, some pl) else (G, none)
            | none => (G, none)
      | _, some G => (G, none)
      | _, none => (default, none)
    if step.all (·.2.isNone) then (q, none)
    else
      let r : Program := { q with funcs := arrMapFst step }
      let plan : ProgPlan := { funcs := (List.range r.funcs.size).toArray.map fun fi =>
        match p.funcs[fi]?, r.funcs[fi]?, step[fi]? with
        | some F, some H, some (_, pl?) =>
            if H == F then none else some (pl?.getD (inferFuncPlan F H))
        | _, _, _ => none }
      (r, some plan)


end GuardPeel

namespace DynLoopVersion

open IxCC
open IxCC.Lir (VReg Label Arg Addr Base Cond Rhs Stmt Edge Term Block Func Word)
open IxCC.Bootstrap.SelfHost.LirOptClean (naturalLoopNodes defBlockMap nextFreshVReg pruneUnreachable
  checkFuncWithPlan inferFuncPlanAllDefs FuncPlan)
open IxCC.Bootstrap.SelfHost.LirOptClean.TagUnswitch (rv rStmt rTerm rEdge maxLoopBlocks maxRegionBlocks
  maxFuncBlocks trivialStub)

/-- `2^58`: guarantees `elemAddr arr idx 8 = arr + 24 + 8 * idx` never wraps onto
header slots `[arr + 0]` or `[arr + 8]` (`symAddrDisjointEx`). -/
def lim58 : Word := UInt64.ofNat (2 ^ 58)

/-- A per-iteration uniqueness guard `rc := load.64 [arr + 0]; br eq/ne rc, 0`. -/
structure UniqueGuard where
  blk : Label
  arr : VReg
  rc : VReg
  fastEdge : Edge
  deriving Inhabited

/-- A per-iteration bounds guard `sz := load.64 [arr + 8]; br ult/ule/uge/ugt idx, sz`. -/
structure SizeGuard where
  blk : Label
  arr : VReg
  sz : VReg
  inEdge : Edge
  deriving Inhabited

/-- Match `rc := load.64 .zero [arr + 0]`. -/
def rcLoad? : Stmt → Option (VReg × VReg)
  | .assign rc (.load .w64 .zero { base := some (.v arr), index := none, disp := 0 }) =>
      some (rc, arr)
  | _ => none

/-- Match `sz := load.64 .zero [arr + 8]`. -/
def sizeLoad? : Stmt → Option (VReg × VReg)
  | .assign sz (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
      some (sz, arr)
  | _ => none

/-- Whether every store in `blocksOf` writes strictly to element offsets (`disp ≥ 24`) of `arr`. -/
def storesOnlyArrElems (arr : VReg) (blocksOf : List Block) : Bool :=
  blocksOf.all fun blk =>
    blk.body.all fun
      | .store _ m _ =>
          m.base == some (.v arr) && decide (m.disp ≥ 24)
      | _ => true

/-- Match a uniqueness check block `br eq/ne .w64 rc, 0`. Returns the edge taken when `rc == 0`. -/
def matchUniqueGuard (inLoop : Label → Bool) (above : VReg → Bool) (loopBody : List Stmt)
    (b : Label) (blk : Block) : Option UniqueGuard :=
  match blk.term with
  | .br .eq .w64 (.v rc) (.imm 0) t f
  | .br .eq .w64 (.imm 0) (.v rc) t f =>
      if !inLoop t.target then none
      else loopBody.findSome? fun s =>
        match rcLoad? s with
        | some (r, arr) =>
            if r == rc && above arr && f.target != t.target then
              some { blk := b, arr, rc, fastEdge := t }
            else none
        | none => none
  | .br .ne .w64 (.v rc) (.imm 0) t f
  | .br .ne .w64 (.imm 0) (.v rc) t f =>
      if !inLoop f.target then none
      else loopBody.findSome? fun s =>
        match rcLoad? s with
        | some (r, arr) =>
            if r == rc && above arr && f.target != t.target then
              some { blk := b, arr, rc, fastEdge := f }
            else none
        | none => none
  | _ => none

/-- Match a bounds check block comparing `iv` (or `iv >>> 1`) against `sz := load.64 [arr + 8]`. -/
def matchSizeGuard (iv : VReg) (rawIdxs : List VReg) (arr : VReg)
    (inLoop : Label → Bool) (loopBody : List Stmt) (b : Label) (blk : Block) :
    Option SizeGuard :=
  let isIv (x : VReg) : Bool := x == iv || rawIdxs.contains x
  let findSz (sz : VReg) : Bool :=
    loopBody.any fun s => sizeLoad? s == some (sz, arr)
  match blk.term with
  | .br .ult .w64 (.v x) (.v sz) t _ =>
      if isIv x && findSz sz && inLoop t.target then some { blk := b, arr, sz, inEdge := t }
      else none
  | .br .uge .w64 (.v x) (.v sz) _ f =>
      if isIv x && findSz sz && inLoop f.target then some { blk := b, arr, sz, inEdge := f }
      else none
  | .br .ugt .w64 (.v sz) (.v x) t _ =>
      if isIv x && findSz sz && inLoop t.target then some { blk := b, arr, sz, inEdge := t }
      else none
  | .br .ule .w64 (.v sz) (.v x) _ f =>
      if isIv x && findSz sz && inLoop f.target then some { blk := b, arr, sz, inEdge := f }
      else none
  | _ => none

/-- Peel one iteration `P` and version the loop at header `h` of `G` so `F` drops the
per-iteration `isUnique(arr)` check and optional `idx < arr.size` check, guarded strictly by
`P`'s own loaded `rc_P`, `sz_P`, and `lim < 2^58` (zero speculation). -/
def versionAt (G : Func) (h : Label) : Option Func :=
  let n := G.blocks.size
  if h == 0 || h ≥ n then none
  else
    let doms := FastDom.ofFunc G
    let preds := G.preds
    let backSrcs := (preds[h]?.getD []).filter fun b => doms.dominates h b
    if backSrcs.isEmpty then none
    else
      let loopNodes := naturalLoopNodes n preds h backSrcs
      let loopList := sortNat (listMapFst loopNodes.toList)
      if loopList.length > maxLoopBlocks then none
      else
        match (G.blocks[h]?) with
        | none => none
        | some hdr =>
          if hdr.cold then none
          else
            let blocksOf : List Block := getBlocksList G loopList
            if blocksOf.length != loopList.length then none
            else
              if blocksOf.any (fun blk => bodyHasCall blk.body) then none
              else
                let defMap := defBlockMap G
                let above (x : VReg) : Bool :=
                  match defMap.get? x with
                  | some db => db != h && doms.dominates db h
                  | none => false
                -- Match header test `br ult/ule .w64 iv, lim -> body, exit`
                match (match hdr.term with
                    | .br .ult .w64 (.v iv) lim t f =>
                        if hdr.params.contains iv && loopNodes.contains t.target && !loopNodes.contains f.target &&
                           (match lim with | .imm _ => true | .v x => above x) then
                          some (iv, lim, true)
                        else none
                    | .br .ule .w64 (.v iv) lim t f =>
                        if hdr.params.contains iv && loopNodes.contains t.target && !loopNodes.contains f.target &&
                           (match lim with | .imm _ => true | .v x => above x) then
                          some (iv, lim, false)
                        else none
                    | _ => none) with
                | none => none
                | some (iv, lim, isStrict) =>
                  let loopBody : List Stmt := blocksOf.flatMap fun blk => blk.body.toList
                  let rawIdxs : List VReg := loopBody.filterMap fun
                    | .assign x (.bin .shr .w64 (.v y) (.imm 1)) => if y == iv then some x else none
                    | _ => none
                  -- Must find a per-iteration uniqueness guard on an invariant array `arr`
                  match (loopList.findSome? fun b =>
                      G.blocks[b]?.bind (matchUniqueGuard loopNodes.contains above loopBody b)) with
                  | none => none
                  | some ug =>
                    let arr := ug.arr
                    if !storesOnlyArrElems arr blocksOf then none
                    else
                      let sg? : Option SizeGuard := loopList.findSome? fun b =>
                        G.blocks[b]?.bind (matchSizeGuard iv rawIdxs arr loopNodes.contains loopBody b)
                      -- Every iteration that comes back has executed the guard(s) we eliminate
                      if !backSrcs.all (fun b => doms.dominates ug.blk b) then none
                      else
                        if (match sg? with | some sg => !backSrcs.all (fun b => doms.dominates sg.blk b) | none => false) then none
                        else
                          let region := (List.range n).filter fun b => doms.dominates h b
                          if region.length > maxRegionBlocks then none
                          else
                            if region.any (fun b => b != h && (preds[b]?.getD []).any fun p => doms.dominates b p) then none
                            else
                              let outside := dedupNatFirst ((preds[h]?.getD []).filter fun p => !loopNodes.contains p)
                              match (match outside with | [ph] => some ph | _ => none) with
                              | none => none
                              | some ph =>
                                match (G.blocks[ph]?) with
                                | none => none
                                | some phBlk =>
                                  match (match phBlk.term with
                                      | .jump e => if e.target == h then some e else none
                                      | _ => none) with
                                  | none => none
                                  | some eToH =>
                                    let r := region.length
                                    let gN := 2 + (if sg?.isSome then 1 else 0)
                                    let mL := n
                                    let rfL := n + 2 * gN
                                    let sBase := rfL + 1
                                    let fBase := sBase + r
                                    let pBase := fBase + r
                                    let idx : Src.NatMap Nat := region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b i
                                    let labS (l : Label) : Label := match idx.get? l with | some i => sBase + i | none => l
                                    let labF (l : Label) : Label := match idx.get? l with | some i => fBase + i | none => l
                                    let labP (l : Label) : Label :=
                                      if l == h then mL else match idx.get? l with | some i => pBase + i | none => l
                                    let defs := (region.flatMap fun b => match G.blocks[b]? with
                                      | some blk => blk.defs
                                      | none => []) |> dedupNatFirst
                                    let mkFresh (base : VReg) : Src.NatMap VReg × VReg :=
                                      defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), base)) fun (m, fr) v =>
                                        (m.insert v fr, fr + 1)
                                    let (renS, fr1) := mkFresh (nextFreshVReg G)
                                    let (renP, fr2) := mkFresh fr1
                                    let (renF0, fr3) := mkFresh fr2
                                    let rcP := rv renP ug.rc
                                    let renF1 := renF0.insert ug.rc rcP
                                    let renF := match sg? with
                                      | some sg => renF1.insert sg.sz (rv renP sg.sz)
                                      | none => renF1
                                    let mParams := (List.range hdr.params.length).map (fr3 + ·)
                                    let copy (ren : Src.NatMap VReg) (lab : Label → Label) (blk : Block) : Block :=
                                      { params := blk.params.map (rv ren)
                                        body := blk.body.map (rStmt ren)
                                        term := rTerm ren lab blk.term
                                        cold := blk.cold }
                                    let sBlocks := region.filterMap fun b => G.blocks[b]?.map (copy renS labS)
                                    let pBlocks := region.filterMap fun b => G.blocks[b]?.map (copy renP labP)
                                    let dropInF (s : Stmt) : Bool :=
                                      rcLoad? s != some (ug.rc, arr) &&
                                      match sg? with
                                      | some sg => sizeLoad? s != some (sg.sz, arr)
                                      | none => true
                                    let fBlocks := region.filterMap fun b => G.blocks[b]?.map fun blk =>
                                      let body := (blk.body.filter dropInF).map (rStmt renF)
                                      let term :=
                                        if b == ug.blk then .jump (rEdge renF labF ug.fastEdge)
                                        else match sg? with
                                          | some sg => if b == sg.blk then .jump (rEdge renF labF sg.inEdge) else rTerm renF labF blk.term
                                          | none => rTerm renF labF blk.term
                                      { params := blk.params.map (rv renF), body, term, cold := blk.cold }
                                    let toArgs := listMapArgV mParams
                                    let szCond : Cond := if isStrict then .ule else .ult
                                    let conds : List (Cond × Arg × Arg) :=
                                      [(.ult, lim, .imm lim58), (.eq, .v rcP, .imm 0)] ++
                                      match sg? with
                                      | some sg => [(szCond, lim, .v (rv renP sg.sz))]
                                      | none => []
                                    let toS : Block :=
                                      { params := [], body := #[], cold := true
                                        term := .jump { target := labS h, args := toArgs } }
                                    let guardBlocks : List Block := conds.zipIdx.map fun ((c, a, b), i) =>
                                      { params := if i == 0 then mParams else []
                                        cold := hdr.cold
                                        body := #[]
                                        term := .br c .w64 a b
                                          { target := if i + 1 < gN then n + i + 1 else rfL }
                                          { target := n + gN + i } }
                                    let relays : List Block :=
                                      guardBlocks ++ List.replicate gN toS ++
                                      [{ params := [], body := #[], cold := hdr.cold,
                                         term := .jump { target := labF h, args := toArgs } }]
                                    let hP := pBase + (idx.get? h).getD 0
                                    let G1 := G.blocks.set! ph { phBlk with term := .jump { eToH with target := hP } }
                                    let out := pruneUnreachable { G with blocks := G1 ++ (relays ++ sBlocks ++ fBlocks ++ pBlocks).toArray }
                                    if out.blocks.size > maxFuncBlocks then none else some out

/-- Dynamic loop versioning producer for one function: tries qualifying loops innermost-first,
returning the transformed function and its inferred plan **only** if `checkFuncWithPlan` accepts
the plan. -/
def versionFunc (F : Func) : Option (Func × FuncPlan) :=
  if trivialStub F || F.blocks.size > maxFuncBlocks then none
  else
    let headers := (TagUnswitch.loopHeaders F).reverse
    let rec go : List Label → Option (Func × FuncPlan)
      | [] => none
      | h :: hs =>
          match versionAt F h with
          | none => go hs
          | some G =>
              if IxCC.Bootstrap.SelfHost.LirOptClean.eqFuncN (G, F) == 1 then go hs
              else
                let pl := inferFuncPlanAllDefs F G
                if checkFuncWithPlan F G pl then some (G, pl) else go hs
    go headers


end DynLoopVersion

/-! ## Validated LIR SSA + Structural Driver (`IxCC.Bootstrap.SelfHost.LirOptClean`) -/

section Driver

open IxCC
open IxCC.Lir (FunId Label VReg Block Func Program Term Stmt Arg Edge)
open IxCC.Lir.Opt (CopyDeny copyDenied findMergeJumpSite mergeJumpMode mergeJumpSite
  findSinkLoadSite sinkLoadSite slowExitFunc tailLoopFunc
  findVersionOddFuncSiteIn versionOddFuncSite
  findTailHelperSite inlineTailSite inlineCallSite
  findSelfCallSite funcHotBlockCount weightedBlockCount funcWeightedBlockCount
  maxLoopLeafCallerBlocks calleeInlineOk
  collectBlocksDefs computeLoopAvail versionOddLoopOk buildVersionedOddFunc
  loopCloneOk buildUnrolledFunc
  DiamondArm ArmStep extractDiamondArm checkArmPure buildIfConvFunc computeAvail
  checkAvailMap loopMapArg funcRegsLt)

/-- First-order zero-closure helpers for `ifConvDiamondOkWithClean` and `findIfConvDiamondSiteClean`. -/
private def ifcListDisjoint (s : Src.NatSet) : List Nat → Bool
  | [] => true
  | x :: xs => !s.contains x && ifcListDisjoint s xs

private def ifcListSubset (s : Src.NatSet) : List Nat → Bool
  | [] => true
  | x :: xs => s.contains x && ifcListSubset s xs

private def ifcGuarDisjoint (off : VReg) (dT dF : Src.NatSet) : List VReg → Bool
  | [] => true
  | x :: xs => decide (x < off) && !dT.contains x && !dF.contains x && ifcGuarDisjoint off dT dF xs

private def ifcStmtsUsesDefs : List Stmt → List VReg
  | [] => []
  | s :: ss => s.uses ++ s.defs ++ ifcStmtsUsesDefs ss

private def ifcStmtsUses : List Stmt → List VReg
  | [] => []
  | s :: ss => s.uses ++ ifcStmtsUses ss

private def ifcRegsInEither (s1 s2 : Src.NatSet) : List VReg → Bool
  | [] => true
  | x :: xs => (s1.contains x || s2.contains x) && ifcRegsInEither s1 s2 xs

private def ifcArmStmtsOuterOk (armDefs guar : Src.NatSet) : List Stmt → Bool
  | [] => true
  | s :: ss => ifcRegsInEither armDefs guar s.uses && ifcArmStmtsOuterOk armDefs guar ss

private def ifcArmStepsOuterOk (armDefs guar : Src.NatSet) : List ArmStep → Bool
  | [] => true
  | st :: rest =>
      ifcArmStmtsOuterOk armDefs guar st.body &&
      (match st.guard? with | none => true | some g => ifcRegsInEither armDefs guar g.uses) &&
      ifcArmStepsOuterOk armDefs guar rest

private def ifcDiffJoinArgsOk (armTDefs armFDefs guar : Src.NatSet) (off : VReg) :
    List Arg → List Arg → Bool
  | [], [] => true
  | at_ :: ts, af_ :: fs =>
      let at' := loopMapArg armTDefs off 1 at_
      let af' := loopMapArg armFDefs off 2 af_
      (if eqArgN (at', af') == 1 then true
       else ifcRegsInEither armTDefs guar at_.uses && ifcRegsInEither armFDefs guar af_.uses) &&
      ifcDiffJoinArgsOk armTDefs armFDefs guar off ts fs
  | _, _ => true

private def ifcEdgesNoEnter (tLbls fLbls : Src.NatSet) (inT inF : Bool) : List Edge → Bool
  | [] => true
  | e :: es =>
      (inT || !tLbls.contains e.target) && (inF || !fLbls.contains e.target) &&
      ifcEdgesNoEnter tLbls fLbls inT inF es

private def ifcOutsideBlocksOk (F : Func) (b n : Nat) (tLbls fLbls armTDefs armFDefs : Src.NatSet) :
    Nat → Bool
  | 0 => true
  | rem + 1 =>
      let u := n - 1 - rem
      match F.blocks[u]? with
      | none => false
      | some uBlk =>
          let inT := tLbls.contains u
          let inF := fLbls.contains u
          let noOutsideEnter := if u == b then true else ifcEdgesNoEnter tLbls fLbls inT inF uBlk.term.edges
          let uUses := ifcStmtsUses uBlk.body.toList ++ uBlk.term.uses ++ uBlk.term.edgeUses
          noOutsideEnter &&
          (inT || ifcListDisjoint armTDefs uUses) &&
          (inF || ifcListDisjoint armFDefs uUses) &&
          ifcOutsideBlocksOk F b n tLbls fLbls armTDefs armFDefs rem

/-- Clean mirror of `IxCC.Lir.Opt.verifyArmMatches` using 1-arg `Nat`-returning `eqStmtListN`/`eqTermN`
(evicts `instDecidableEqTerm`/`instDecidableEqStmt` from `StageLirOptStructA`). -/
def verifyArmMatchesClean (F : Func) (b start join : Label) (commonRes? : Option Sem.Resource)
    (arm : DiamondArm) : Bool :=
  let rec go (cur : Label) : List ArmStep → Bool
    | [] => false
    | [st] =>
        st.label == cur &&
        decide (join ≤ b || cur < join) &&
        st.guard?.isNone &&
        match F.blocks[cur]? with
        | none => false
        | some blk =>
            blk.params.isEmpty &&
            eqStmtListN (blk.body.toList, st.body) == 1 &&
            eqTermN (blk.term, .jump { target := join, args := arm.joinArgs }) == 1
    | st :: next :: rest =>
        st.label == cur &&
        decide (cur < next.label) &&
        match st.guard?, F.blocks[cur]? with
        | some (.ovf o x oa ob res), some blk =>
            (match commonRes? with | some r0 => res == r0 | none => false) &&
            blk.params.isEmpty &&
            eqStmtListN (blk.body.toList, st.body) == 1 &&
            match blk.term with
            | .brOvf o' x' oa' ob' okEdge ovfEdge =>
                o' == o && x' == x && eqArgN (oa', oa) == 1 && eqArgN (ob', ob) == 1 &&
                eqEdgeN (okEdge, { target := next.label, args := [] }) == 1 &&
                failEdgeResource? F ovfEdge == some res &&
                go next.label (next :: rest)
            | _ => false
        | some (.brFail c w oa ob res), some blk =>
            (match commonRes? with | some r0 => res == r0 | none => false) &&
            blk.params.isEmpty &&
            eqStmtListN (blk.body.toList, st.body) == 1 &&
            match blk.term with
            | .br c' w' oa' ob' eT eF =>
                w' == w && eqArgN (oa', oa) == 1 && eqArgN (ob', ob) == 1 &&
                ((c' == c && eqEdgeN (eF, { target := next.label, args := [] }) == 1 &&
                  failEdgeResource? F eT == some res) ||
                 (c' == condNegate c && eqEdgeN (eT, { target := next.label, args := [] }) == 1 &&
                  failEdgeResource? F eF == some res)) &&
                go next.label (next :: rest)
            | _ => false
        | _, _ => false
  arm.join == join && go start arm.steps

def ifConvDiamondOkWithClean (avail : Array (List VReg)) (F : Func) (b : Label)
    (armT armF : DiamondArm) (off : VReg) : Bool :=
  match F.blocks[b]? with
  | none => false
  | some blk =>
      match blk.term with
      | .br _ _ a bArg eT eF =>
          let join := armT.join
          let n := F.blocks.size
          let commonRes? := match armT.failRes? with | some r => some r | none => armF.failRes?
          let armTDefs := armT.defs
          let armFDefs := armF.defs
          let tLbls := Src.NatSet.ofList armT.labels
          let fLbls := Src.NatSet.ofList armF.labels
          let bNoOverlap := !tLbls.contains b && !fLbls.contains b &&
            !tLbls.contains join && !fLbls.contains join &&
            ifcListDisjoint fLbls armT.labels
          let guaranteedList : List VReg :=
            avail.getD b [] ++ F.params ++ blk.params ++
            ifcStmtsUsesDefs blk.body.toList ++ a.uses ++ bArg.uses
          let guaranteedDef : Src.NatSet := Src.NatSet.ofList guaranteedList
          checkAvailMap F avail &&
          (b != 0 || blk.params.isEmpty) &&
          decide (b < eT.target) &&
          decide (b < eF.target) &&
          decide (join < n) &&
          eT.args.isEmpty &&
          eF.args.isEmpty &&
          armT.join == armF.join &&
          armT.joinArgs.length == armF.joinArgs.length &&
          (match F.blocks[join]? with
           | some jBlk => armT.joinArgs.length == jBlk.params.length
           | none => false) &&
          bNoOverlap &&
          ifcGuarDisjoint off armTDefs armFDefs guaranteedList &&
          ifcListSubset guaranteedDef (avail.getD join []) &&
          funcRegsLt F off &&
          verifyArmMatchesClean F b eT.target join commonRes? armT &&
          verifyArmMatchesClean F b eF.target join commonRes? armF &&
          checkArmPure armT armTDefs &&
          checkArmPure armF armFDefs &&
          ifcArmStepsOuterOk armTDefs guaranteedDef armT.steps &&
          ifcArmStepsOuterOk armFDefs guaranteedDef armF.steps &&
          ifcDiffJoinArgsOk armTDefs armFDefs guaranteedDef off armT.joinArgs armF.joinArgs &&
          ifcOutsideBlocksOk F b n tLbls fLbls armTDefs armFDefs n
      | _ => false

def ifConvDiamondSiteClean (p : Program) (fi : FunId) (b : Label) : Option Program :=
  match p.funcs[fi]? with
  | none => none
  | some F =>
      match F.blocks[b]? with
      | none => none
      | some blk =>
          match blk.term with
          | .br _ _ _ _ eT eF =>
              match extractDiamondArm F b b 5 eT.target, extractDiamondArm F b b 5 eF.target with
              | some armT, some armF =>
                  let off := nextFreshVReg F
                  if ifConvDiamondOkWithClean (computeAvail F) F b armT armF off then
                    let F' := buildIfConvFunc F b armT armF off
                    some { p with funcs := p.funcs.set! fi F' }
                  else none
              | _, _ => none
          | _ => none

private def ifcStmtsHasMul : List Stmt → Bool
  | [] => false
  | .assign _ (.bin .mul ..) :: _ | .limb _ _ (.mulWide64 ..) :: _ => true
  | _ :: ss => ifcStmtsHasMul ss

private def ifcStepsHasMul : List ArmStep → Bool
  | [] => false
  | st :: rest =>
      ifcStmtsHasMul st.body ||
      (match st.guard? with | some (.ovf .mulOvf ..) => true | _ => false) ||
      ifcStepsHasMul rest

private def ifcStmtsAllHoistable : List Stmt → Bool
  | [] => true
  | s :: ss => isHoistableStmt s && ifcStmtsAllHoistable ss

private def ifcStepsAllHoistable : List ArmStep → Bool
  | [] => true
  | st :: rest => ifcStmtsAllHoistable st.body && ifcStepsAllHoistable rest

private def ifcStepsBodyLen : List ArmStep → Nat → Nat
  | [], acc => acc
  | st :: rest, acc => ifcStepsBodyLen rest (acc + st.body.length)

private def ifcCollectCands (F : Func) (n : Nat) :
    Nat → List (Label × DiamondArm × DiamondArm) → List (Label × DiamondArm × DiamondArm)
  | 0, acc => acc.reverse
  | rem + 1, acc =>
      let b := n - 1 - rem
      let acc' :=
        match F.blocks[b]? with
        | none => acc
        | some blk =>
            if blk.cold then acc
            else match blk.term with
            | .br _ _ _ _ eT eF =>
                if !eT.args.isEmpty || !eF.args.isEmpty || !(b < eT.target) || !(b < eF.target) then acc
                else match extractDiamondArm F b b 5 eT.target, extractDiamondArm F b b 5 eF.target with
                | some armT, some armF =>
                    if armT.join != armF.join then acc
                    else
                      let stT := ifcStepsBodyLen armT.steps 0
                      let stF := ifcStepsBodyLen armF.steps 0
                      if stT + stF ≤ 10 && armT.steps.length ≤ 4 && armF.steps.length ≤ 4 &&
                         !((stT == 0 && ifcStepsHasMul armF.steps) || (stF == 0 && ifcStepsHasMul armT.steps)) &&
                         !armT.joinArgs.isEmpty && eqArgsN (armT.joinArgs, armF.joinArgs) == 0 &&
                         ifcStepsAllHoistable armT.steps && ifcStepsAllHoistable armF.steps then
                        (b, armT, armF) :: acc
                      else acc
                | _, _ => acc
            | _ => acc
      ifcCollectCands F n rem acc'

private def ifcFilterBackSrcs (doms : FastDom) (h : Label) : List Label → List Label
  | [] => []
  | b :: bs => if doms.dominates h b then b :: ifcFilterBackSrcs doms h bs else ifcFilterBackSrcs doms h bs

private def ifcAddLoopNodes (ns : Src.NatSet) (n : Nat) : Nat → Src.NatSet → Src.NatSet
  | 0, acc => acc
  | rem + 1, acc =>
      let x := n - 1 - rem
      ifcAddLoopNodes ns n rem (if ns.contains x then Src.NatSet.insert acc x else acc)

private def ifcCollectInLoop (n : Nat) (doms : FastDom) (preds : Array (List Label)) :
    Nat → Src.NatSet → Src.NatSet
  | 0, acc => acc
  | rem + 1, acc =>
      let h := n - 1 - rem
      let acc' :=
        if h == 0 then acc
        else
          let backSrcs := ifcFilterBackSrcs doms h (preds[h]!)
          if backSrcs.isEmpty then acc
          else ifcAddLoopNodes (naturalLoopNodes n preds h backSrcs) n n acc
      ifcCollectInLoop n doms preds rem acc'

private def ifcPickCand (inLoop : Src.NatSet) (avail : Array (List VReg)) (F : Func) (off : VReg) :
    List (Label × DiamondArm × DiamondArm) → Option Label
  | [] => none
  | (b, armT, armF) :: rest =>
      if inLoop.contains b && ifConvDiamondOkWithClean avail F b armT armF off then some b
      else ifcPickCand inLoop avail F off rest

def findIfConvDiamondSiteClean (F : Func) : Option Label :=
  let n := F.blocks.size
  if n < 4 || n > 512 then none
  else
    let cands := ifcCollectCands F n n []
    if cands.isEmpty then none
    else
      let doms := FastDom.ofFunc F
      let preds := F.preds
      let inLoop := ifcCollectInLoop n doms preds n .leaf
      let off := nextFreshVReg F
      let avail := computeAvail F
      ifcPickCand inLoop avail F off cands

/-- Unreachable-block pruning of `F` with its validated `FuncPlan`. -/
def pruneFuncWithPlan (F : Func) (sums : Array (Option CallSummary) := noCallSums) :
    Func × Option FuncPlan :=
  let P := pruneUnreachable F
  if eqFuncN (P, F) == 1 then (F, none)
  else
    let pl := inferFuncPlan F P sums
    if checkFuncWithPlan F P pl sums then (P, some pl) else (F, none)

/-- Full local pipeline with terminators in `keep` left as written. -/
def fullPipeline (F : Func) (keep : List Term := []) (sums : Array (Option CallSummary) := noCallSums) :
    Func × Func :=
  let F1 := gvnFunc F keep sums
  (F1, hoistLargeConstsFunc (gvnFunc (hoistInvariantLoadsFunc (licmFunc F1)) keep sums))

/-- `keep` keys of conditional terminators of `F` whose blocks `checkBlockAt` refuses under `plan`. -/
def refusedTermKeys (F G : Func) (plan : FuncPlan) (sums : Array (Option CallSummary) := noCallSums) :
    List Term :=
  let valOff := funcRegBound F
  let refused (L : Label) (bp : BlockPlan) : Option Term :=
    match F.blocks[L]?, G.blocks[bp.target]? with
    | some b1, some b2 =>
        let segOk := bp.entryInv.isMemFree &&
          (checkSeg valOff bp.entryInv (splitByCalls b1.body.toList).1
            (splitByCalls b2.body.toList).1).isSome
        let changed := eqOptTermN (termKeepKey? b1.term, termKeepKey? b2.term) == 0 ||
          listMapEdgeArgs b1.term.edges != listMapEdgeArgs b2.term.edges
        if segOk && changed && !checkBlockAt valOff F G plan L bp sums then termKeepKey? b1.term else none
    | _, _ => none
  let main := (List.range F.blocks.size).filterMap fun L =>
    match plan.blocks[L]? with
    | some (some bp) => refused L bp
    | _ => none
  main ++ plan.extra.filterMap fun (L, bp) => refused L bp

/-- Rounds of the full pipeline leaving refused conditional terminators as written. -/
def repairFullWithPlan (F : Func) (sums : Array (Option CallSummary)) :
    Nat → List Term → Func → FuncPlan → Option (Func × FuncPlan)
  | 0, _, _, _ => none
  | rounds + 1, keep, G, pl =>
      let keep' := (refusedTermKeys F G pl sums).foldl
        (fun k t => if termListContainsN (k, t) == 1 then k else k ++ [t]) keep
      if keep'.length == keep.length then none
      else
        let G' := (fullPipeline F keep' sums).2
        if eqFuncN (G', F) == 1 || eqFuncN (G', G) == 1 then none
        else
          let pl' := inferFuncPlan F G' sums
          if checkFuncWithPlan F G' pl' sums then some (G', pl')
          else repairFullWithPlan F sums rounds keep' G' pl'

def repairRounds : Nat := 2

/-- Validated local optimization pipeline on a single function (`gvn → licm → hoistLoads → gvn → hoistConsts`
with `repairFullWithPlan`, `licmPureFunc`, GVN-only, and `pruneFuncWithPlan` fallbacks). -/
def optimizeFuncWithPlan (F : Func) (sums : Array (Option CallSummary) := noCallSums) :
    Func × Option FuncPlan :=
  let F1 := gvnFunc F (sums := sums)
  let F2 := hoistInvariantLoadsFunc (licmFunc F1)
  let F3 := gvnFunc F2 (sums := sums)
  let G := hoistLargeConstsFunc F3
  if eqFuncN (G, F) == 1 then (F, none)
  else
    let plG := inferFuncPlan F G sums
    if checkFuncWithPlan F G plG sums then (G, some plG)
    else match repairFullWithPlan F sums repairRounds [] G plG with
    | some (Gk, plK) => (Gk, some plK)
    | none =>
      let F2p := licmPureFunc F1
      let Gp := hoistLargeConstsFunc (gvnFunc F2p (sums := sums))
      if eqFuncN (Gp, G) == 0 && eqFuncN (Gp, F) == 0 && eqFuncN (Gp, F1) == 0 then
        let plP := inferFuncPlan F Gp sums
        if checkFuncWithPlan F Gp plP sums then (Gp, some plP)
        else
          let pl1 := inferFuncPlan F F1 sums
          if eqFuncN (F1, F) == 0 && checkFuncWithPlan F F1 pl1 sums then (F1, some pl1)
          else pruneFuncWithPlan F sums
      else if eqFuncN (F1, G) == 0 then
        let pl1 := inferFuncPlan F F1 sums
        if eqFuncN (F1, F) == 0 && checkFuncWithPlan F F1 pl1 sums then (F1, some pl1)
        else pruneFuncWithPlan F sums
      else pruneFuncWithPlan F sums

def maxLocalOptBlocks : Nat := 6000

def hasBackEdge (F : Func) : Bool :=
  (List.range F.blocks.size).any fun i =>
    match F.blocks[i]? with
    | none => false
    | some b => b.term.edges.any fun e => decide (e.target ≤ i)

def isTrivialStub (F : Func) : Bool :=
  F.blocks.size == 0 || (F.blocks.size == 1 && F.blocks[0]!.body.isEmpty) ||
  (F.params.isEmpty && F.blocks.size > 1600 && !hasBackEdge F)

def checkFuncWf (p : Program) (fi : FunId) : Bool :=
  match p.funcs[fi]? with
  | none => false
  | some F => checkFuncShapeClean p F && checkFuncSsaClean F

def acceptFuncStep (p : Program) (fi : FunId) (q? : Option Program) : Program × Bool :=
  match q? with
  | none => (p, false)
  | some q => if checkFuncWf q fi then (q, true) else (p, false)

def localOptPair (p : Program) (fi : Nat) : Func × Option FuncPlan :=
  match p.funcs[fi]? with
  | none => (default, none)
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then (F, none)
      else match optimizeFuncWithPlan F noCallSums with
      | (_, none) => (F, none)
      | (G, some pl) =>
          if checkFuncShapeClean p G && checkFuncSsaClean G then (G, some pl)
          else (F, none)

def runLocal (p : Program) : Program :=
  { p with funcs := (List.range p.funcs.size).toArray.map fun fi => (localOptPair p fi).1 }

def runLocalAt (p : Program) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then p
      else match optimizeFuncWithPlan F (progSums p) with
      | (_, none) => p
      | (G, some _) =>
          let cand : Program := { p with funcs := p.funcs.set! fi G }
          if checkFuncWf cand fi then cand else p

def runCompactAt (p : Program) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      if defBoundClean F ≤ 2048 then p
      else
        let G := compactVRegs F
        if eqFuncN (G, F) == 1 then p
        else
          let cand : Program := { p with funcs := p.funcs.set! fi G }
          let plan : ProgPlan :=
            { funcs := (Array.replicate p.funcs.size none).set! fi (some (inferFuncPlan F G noCallSums))
              sums := noCallSums }
          if checkProgramWithPlan p cand plan && checkFuncWf cand fi then cand else p

def runPruneAt (p : Program) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then p
      else
        let G := pruneUnreachable F
        if eqFuncN (G, F) == 1 then p
        else
          let cand : Program := { p with funcs := p.funcs.set! fi G }
          let plan : ProgPlan :=
            { funcs := (Array.replicate p.funcs.size none).set! fi (some (inferFuncPlan F G noCallSums))
              sums := noCallSums }
          if checkProgramWithPlan p cand plan && checkFuncWf cand fi then cand else p

def loopVersionPair (p : Program) (i : Nat) : Func × Option FuncPlan :=
  match p.funcs[i]? with
  | none => (default, none)
  | some F =>
      let cand? := match GuardPeel.versionFunc F with | some r => some r | none => DynLoopVersion.versionFunc F
      match cand? with
      | none => (F, none)
      | some (G, pl) =>
          if checkFuncWithPlan F G pl noCallSums && checkFuncShapeClean p G && checkFuncSsaClean G then
            (G, some pl)
          else (F, none)

def runLoopVersion (p : Program) : Program :=
  let pairs : Array (Func × Option FuncPlan) :=
    (List.range p.funcs.size).toArray.map (loopVersionPair p)
  let cand : Program := { p with funcs := arrMapFst pairs }
  let plan : ProgPlan := { funcs := arrMapSnd pairs, sums := noCallSums }
  if checkProgramWithPlan p cand plan then cand else p

def stripMinePair (p : Program) (i : Nat) : Func × Option FuncPlan :=
  match p.funcs[i]? with
  | none => (default, none)
  | some F =>
      match TagUnswitch.stripMine4Func F with
      | none => (F, none)
      | some (G, pl) =>
          if checkFuncWithPlan F G pl noCallSums && checkFuncShapeClean p G && checkFuncSsaClean G then
            (G, some pl)
          else (F, none)

def runStripMine (p : Program) : Program :=
  let pairs : Array (Func × Option FuncPlan) :=
    (List.range p.funcs.size).toArray.map (stripMinePair p)
  let cand : Program := { p with funcs := arrMapFst pairs }
  let plan : ProgPlan := { funcs := arrMapSnd pairs, sums := noCallSums }
  if checkProgramWithPlan p cand plan then cand else p

def sameFuncs (p q : Program) : Src.NatSet :=
  (List.range p.funcs.size).foldl (init := .leaf) fun s fi =>
    if eqOptFuncN (p.funcs[fi]?, q.funcs[fi]?) == 1 then s.insert fi else s

def diffFuncs (p q : Program) : Src.NatSet :=
  (List.range p.funcs.size).foldl (init := .leaf) fun s fi =>
    if eqOptFuncN (p.funcs[fi]?, q.funcs[fi]?) == 0 then s.insert fi else s

def unionNatSets (a b : Src.NatSet) : Src.NatSet :=
  b.toList.foldl (init := a) fun s (k, _) => s.insert k

def versionOddFuncFuel : Nat := 64
def mergeJumpFuel : Nat := 512
def mergeJumpPassFuel : Nat := 256
def tailInlineFuel : Nat := 32
def helperInlineFuel : Nat := 128
def versionOddFuel : Nat := 32
def ifConvFuel : Nat := 128
def selfInlineFuel : Nat := 64
def unrollFuel : Nat := 16
def postUnrollFuel : Nat := 6
def sinkLoadFuel : Nat := 64
def sinkLoadPassFuel : Nat := 256
def selfInlineMaxBlocks : Nat := 96

def hotFuncOrder (funcs : Array Func) : List FunId :=
  let n := funcs.size
  if n == 0 then []
  else
    let hotCallees (F : Func) : List FunId :=
      F.blocks.foldl (init := []) fun acc blk =>
        if blk.cold then acc
        else
          let acc1 := blk.body.foldl (init := acc) fun a s =>
            match s with
            | .call _ g _ => g :: a
            | _ => a
          match blk.term with
          | .tail g _ => g :: acc1
          | _ => acc1
    let rec bfs : Nat → List FunId → Array Bool → Array Bool
      | 0, _, seen => seen
      | _, [], seen => seen
      | fuel + 1, fi :: rest, seen =>
          match funcs[fi]? with
          | none => bfs fuel rest seen
          | some F =>
              let (next, seen') := (hotCallees F).foldl (init := (rest, seen)) fun (q, s) g =>
                if g < n && !s[g]?.getD true then (g :: q, s.set! g true) else (q, s)
              bfs fuel next seen'
    let exportRoots := (List.range n).filter fun fi =>
      match funcs[fi]? with
      | some F => match F.conv with | .sysvExport _ => true | .internal => false
      | none => false
    let seeds := if exportRoots.isEmpty then [0] else exportRoots
    let seen0 := seeds.foldl (init := Array.replicate n false) fun s fi => s.set! fi true
    let hot := bfs n seeds seen0
    let (hs, cs) := (List.range n).foldl (init := (([] : List FunId), ([] : List FunId)))
      fun (hAcc, cAcc) fi =>
        if hot[fi]?.getD false then (fi :: hAcc, cAcc) else (hAcc, fi :: cAcc)
    hs.reverse ++ cs.reverse

/-! ### Fast `O(V + E)` structural site pickers (zero Big-Nat `F.dominators` in Inline/Unroll/SplitEdges) -/

private def mjFindSiteLoop2 (F : Func) (predCounts : Array Nat) (useSite : Src.NatMap Nat) (n : Nat) :
    Nat → Nat → Option (Label × Label)
  | 0, _ => none
  | rem + 1, a =>
      if a ≥ n then none
      else
        let hit : Option (Label × Label) :=
          match F.blocks[a]? with
          | none => none
          | some blkA =>
              if blkA.cold then none
              else match blkA.term with
              | .jump { target := b, .. } =>
                  if fdGetNatAt predCounts b 0 != 1 then none
                  else match F.blocks[b]? with
                  | none => none
                  | some blkB =>
                      if blkA.body.size + blkB.body.size ≤ 256 &&
                         mergeJumpModeFast F predCounts useSite a b == some true then
                        some (a, b)
                      else none
              | _ => none
        match hit with
        | some r => some r
        | none => mjFindSiteLoop2 F predCounts useSite n rem (a + 1)

def findMergeJumpSiteDriver (F : Func) : Option (Label × Label) :=
  let n := F.blocks.size
  if n ≤ 1 then none
  else
    let predCounts := F.predCounts
    let useSite := mjBuildParamUseSite F
    match mjFindSiteLoop1 F predCounts useSite n n 0 with
    | some r => some r
    | none => mjFindSiteLoop2 F predCounts useSite n n 0

private def hlpHotStmtCount (F : Func) : Nat :=
  F.blocks.foldl (fun acc b => if b.cold then acc else acc + b.body.size) 0

private def hlpHasStore (F : Func) : Bool :=
  F.blocks.any fun b => b.body.any fun | .store .. => true | _ => false

private def hlpHasHotStore (F : Func) : Bool :=
  F.blocks.any fun b => !b.cold && b.body.any fun | .store .. => true | _ => false

private def hlpHasRet (F : Func) : Bool :=
  F.blocks.any fun b => match b.term with | .ret _ => true | _ => false

private def hlpCallsFun (F : Func) (g : FunId) : Bool :=
  F.blocks.any fun b =>
    b.body.any (fun | .call _ g' _ => g' == g | _ => false) ||
    match b.term with | .tail g' _ => g' == g | _ => false

private def hlpHasCall (F : Func) : Bool :=
  F.blocks.any fun b =>
    b.body.any (fun | .call .. => true | _ => false) ||
    match b.term with | .tail .. => true | _ => false

private def hlpIsRcHeaderStore : Stmt → Bool
  | .store .w32 { base := some (.v _), index := none, disp := 4 } _ => true
  | _ => false

private def hlpHasHotNonRcStore (F : Func) : Bool :=
  F.blocks.any fun blk =>
    !blk.cold && blk.body.any fun s =>
      match s with
      | .store .. => !hlpIsRcHeaderStore s
      | _ => false

private def hlpCollectLoopBlocks (n : Nat) (doms : FastDom) (preds : Array (List Label)) :
    Nat → Nat → Src.NatSet → Src.NatSet
  | 0, _, acc => acc
  | rem + 1, h, acc =>
      let backSrcs := (preds[h]?.getD []).filter fun b => doms.dominates h b
      let acc' :=
        if backSrcs.isEmpty then acc
        else
          let nodes := naturalLoopNodes n preds h backSrcs
          nodes.toList.foldl (fun s (b, _) => s.insert b) acc
      hlpCollectLoopBlocks n doms preds rem (h + 1) acc'

private def hlpLoopBlockSet (F : Func) : Src.NatSet :=
  let n := F.blocks.size
  if n == 0 then .leaf
  else
    let doms := FastDom.ofFunc F
    let preds := F.preds
    hlpCollectLoopBlocks n doms preds n 0 .leaf

private def hlpIsReadOnlyLoopLeaf (F : Func) : Bool :=
  !hlpHasStore F && !hlpHasCall F && F.blocks.size ≤ 128 && hlpHotStmtCount F ≤ 48 &&
  !isNatMapLeaf (hlpLoopBlockSet F)

/-- Exact `FastDom`-powered mirror of `IxCC.Lir.Opt.findHelperCallSite` (skips callers with
`callerWeighted ≥ maxLoopLeafCallerBlocks` before computing dominators, and uses `FastDom`
with zero Big-Nats otherwise). -/
def findHelperCallSiteClean (p : Program) (fi : FunId) (deny : CopyDeny := .leaf) :
    Option (Nat × Nat) :=
  match p.funcs[fi]? with
  | none => none
  | some caller =>
      let callerWeighted := funcWeightedBlockCount caller
      if callerWeighted ≥ maxLoopLeafCallerBlocks then none
      else
        let inLoop := hlpLoopBlockSet caller
        (List.range caller.blocks.size).findSome? fun b =>
          match caller.blocks[b]? with
          | none => none
          | some blk =>
              if blk.cold then none
              else
                blk.body.toList.zipIdx.findSome? fun (s, pos) =>
                  match s with
                  | .call rs gi as =>
                      if gi == fi || copyDenied deny gi fi then none
                      else match p.funcs[gi]? with
                      | none => none
                      | some callee =>
                          let hot := inLoop.contains b
                          let hotBlks := funcHotBlockCount callee
                          let hotStmts := hlpHotStmtCount callee
                          let weightedBlks := weightedBlockCount callee.blocks.size hotBlks
                          let hasHotStore := hlpHasHotStore callee
                          let hasNonRcStore := hlpHasHotNonRcStore callee
                          let smallEnough :=
                            if hot then
                              if hasNonRcStore then
                                hotBlks ≤ 8 && hotStmts ≤ 48 && weightedBlks ≤ 16
                              else if hasHotStore then
                                hotBlks ≤ 14 && hotStmts ≤ 36 && weightedBlks ≤ 48
                              else
                                hotBlks ≤ 20 && hotStmts ≤ 60
                            else
                              !hasHotStore && hotBlks ≤ 4 && hotStmts ≤ 12
                          let leafLoop := hot && hlpIsReadOnlyLoopLeaf callee
                          let maxCaller := if leafLoop then maxLoopLeafCallerBlocks else 200
                          if (smallEnough || leafLoop) &&
                             callerWeighted + weightedBlks + 1 ≤ maxCaller &&
                             !hlpCallsFun callee gi &&
                             hlpHasRet callee &&
                             calleeInlineOk callee as.length rs.length then
                            some (b, pos)
                          else none
                  | _ => none

private def ulAbsorbOnce (F : Func) (preds : Array (List Label)) (h cut0 : Label)
    (ns : Src.NatSet) : Src.NatSet :=
  let isNonZeroNonLeaf (tgt : Label) : Bool :=
    decide (0 < tgt) &&
      match F.blocks[tgt]? with
      | some tBlk => !tBlk.term.edges.isEmpty
      | none => false
  (List.range cut0).foldl (init := ns) fun s t =>
    if t ≤ h || s.contains t then s
    else match F.blocks[t]? with
    | none => s
    | some blk =>
        let ps := preds[t]?.getD []
        if !ps.isEmpty && ps.all (fun p => s.contains p) then
          if blk.term.edges.isEmpty then
            if ps.any (fun p => decide (t ≤ p)) then s.insert t else s
          else if blk.term.edges.all (fun e => decide (t < e.target)) ||
              (blk.body.isEmpty &&
                match blk.term with
                | .jump e => decide (e.target < t) && decide (h < e.target)
                | _ => false) ||
              (blk.cold &&
                blk.term.edges.all (fun e =>
                  s.contains e.target || decide (t < e.target) ||
                    (decide (e.target < t) && isNonZeroNonLeaf e.target))) then
            s.insert t
          else s
        else s

private def ulAbsorbLoop (F : Func) (preds : Array (List Label)) (h cut0 : Label) :
    Nat → Src.NatSet → Src.NatSet
  | 0, s => s
  | fuel + 1, s =>
      let s' := ulAbsorbOnce F preds h cut0 s
      if s'.toList == s.toList then s else ulAbsorbLoop F preds h cut0 fuel s'

/-- Exact `FastDom`-powered mirror of `IxCC.Lir.Opt.classifyLoopExits`, reusing precomputed
`(doms, preds)` across all headers of `F` (eliminating `O(V)` Big-Nat `F.dominators` per function). -/
def classifyLoopExitsWith (F : Func) (doms : FastDom) (preds : Array (List Label)) (h : Label) :
    Option (List Label × List Label × List Label) :=
  let n := F.blocks.size
  if h == 0 || h ≥ n then none
  else
    let backSrcs := (preds[h]?.getD []).filter fun b => doms.dominates h b
    if backSrcs.isEmpty then none
    else
      let nodeSet0 := naturalLoopNodes n preds h backSrcs
      let nodes0 := (List.range n).filter nodeSet0.contains
      let maxNode0 := nodes0.getLastD h
      let cut0 := maxNode0 + 1
      let nodeSet := ulAbsorbLoop F preds h cut0 32 nodeSet0
      let nodes := (List.range n).filter nodeSet.contains
      let maxNode := nodes.getLastD h
      let cut := maxNode + 1
      let exitTargets : List Label :=
        sortNat (dedupNatFirst
          ((nodes.flatMap fun b =>
              match F.blocks[b]? with
              | some blk => blk.term.edges.map (·.target)
              | none => []).filter fun t => !nodeSet.contains t))
      let leafExits := exitTargets.filter fun t =>
        match F.blocks[t]? with
        | some blk => blk.term.edges.isEmpty
        | none => false
      let nonLeafExits := exitTargets.filter fun t =>
        match F.blocks[t]? with
        | some blk =>
            !blk.term.edges.isEmpty && decide (0 < t) &&
            (decide (cut ≤ t) ||
              nodes.all fun b =>
                match F.blocks[b]? with
                | some bBlk => bBlk.term.edges.all fun e => e.target != t || decide (t ≤ b)
                | none => true)
        | none => false
      some (nodes, leafExits, nonLeafExits)

private def ulParityFlowStep (F : Func) (lbls : List Label) (s0 : Src.NatSet) : Src.NatSet :=
  lbls.foldl (init := s0) fun acc b =>
    match F.blocks[b]? with
    | none => acc
    | some blk =>
        let acc1 := blk.body.foldl (init := acc) fun s st =>
          match st with
          | .assign x (.arg (.v a)) =>
              if s.contains a then s.insert x else s
          | .assign x (.bin .add .w64 (.v a) (.imm _))
          | .assign x (.bin .add .w64 (.imm _) (.v a))
          | .assign x (.bin .sub .w64 (.v a) (.imm _))
          | .assign x (.bin .xor .w64 (.v a) (.imm _))
          | .assign x (.bin .xor .w64 (.imm _) (.v a)) =>
              if s.contains a then s.insert x else s
          | .assign x (.addr m) =>
              match m.base, m.index with
              | some (.v a), none => if s.contains a then s.insert x else s
              | _, _ => s
          | _ => s
        let acc2 := match blk.term with
          | .brOvf .addC x (.v a) (.imm _) _ _
          | .brOvf .addC x (.imm _) (.v a) _ _
          | .brOvf .subB x (.v a) (.imm _) _ _ =>
              if acc1.contains a then acc1.insert x else acc1
          | _ => acc1
        blk.term.edges.foldl (init := acc2) fun s e =>
          match F.blocks[e.target]? with
          | none => s
          | some tBlk =>
              (tBlk.params.zip e.args).foldl (init := s) fun s' (tp, arg) =>
                match arg with
                | .v a => if s'.contains a then s'.insert tp else s'
                | .imm _ => s'

private def ulParityFlowLoop (F : Func) (lbls : List Label) : Nat → Src.NatSet → Src.NatSet
  | 0, s => s
  | fuel + 1, s =>
      let s' := ulParityFlowStep F lbls s
      if s'.toList == s.toList then s else ulParityFlowLoop F lbls fuel s'

private def ulFlowHasNonRcDeref (F : Func) (lbls : List Label) (flowSet : Src.NatSet) : Bool :=
  lbls.any fun b =>
    match F.blocks[b]? with
    | none => false
    | some blk =>
        blk.body.any fun st =>
          match st with
          | .assign _ (.load _ _ m) | .store _ m _ =>
              match m.base with
              | some (.v r) => flowSet.contains r && m.disp != 4
              | _ => false
          | _ => false

private def ulLoopTestsTagOnParam (F : Func) (nodes : List Label) (p : VReg) : Bool :=
  let flowSet := ulParityFlowLoop F nodes 4 (Src.NatSet.ofList [p])
  if ulFlowHasNonRcDeref F nodes flowSet then false
  else
    let andOfP : Src.NatSet := nodes.foldl (init := flowSet) fun acc b =>
      match F.blocks[b]? with
      | none => acc
      | some blk =>
          blk.body.foldl (init := acc) fun s st =>
            match st with
            | .assign x (.bin .and .w64 (.v a) (.v b')) =>
                if s.contains a || s.contains b' then s.insert x else s
            | _ => s
    nodes.any fun b =>
      match F.blocks[b]? with
      | none => false
      | some blk =>
          !blk.cold &&
          match blk.term with
          | .br .tz .w64 (.v r) (.imm 1) _ _ | .br .tnz .w64 (.v r) (.imm 1) _ _
          | .br .tz .w64 (.imm 1) (.v r) _ _ | .br .tnz .w64 (.imm 1) (.v r) _ _ =>
              andOfP.contains r
          | _ => false

def findVersionOddLoopSiteClean (F : Func) : Option (Label × List Nat × List VReg) :=
  let n := F.blocks.size
  if n ≤ 1 || funcHotBlockCount F > 180 || n > 2000 then none
  else
    let doms := FastDom.ofFunc F
    let preds := F.preds
    (List.range n).reverse.findSome? fun h =>
      match classifyLoopExitsWith F doms preds h with
      | none => none
      | some (nodes, leafExits, nonLeafExits) =>
          let hotNodes :=
            nodes.foldl (fun acc b =>
              if (F.blocks[b]?.map (·.cold)).getD true then acc else acc + 1) 0
          let hotStmts :=
            nodes.foldl (fun acc b =>
              match F.blocks[b]? with
              | some blk => if blk.cold then acc else acc + blk.body.size
              | none => acc) 0
          let extra := 3 + nodes.length + leafExits.length + 2 * nonLeafExits.length
          if hotNodes > 48 || hotStmts > 128 || n + extra > 2400 then none
          else
            let off := nextFreshVReg F
            let availMap := computeLoopAvail F h nodes leafExits
            let clonedDefs := collectBlocksDefs F (nodes ++ leafExits)
            match F.blocks[h]? with
            | none => none
            | some hBlk =>
                if hBlk.cold then none
                else
                  let paramIdxs := hBlk.params.zipIdx.filterMap fun (p, idx) =>
                    if ulLoopTestsTagOnParam F nodes p then some idx else none
                  let outerRegs := dedupNatFirst (F.params.filter fun r =>
                    !clonedDefs.contains r && ulLoopTestsTagOnParam F nodes r)
                  if !(paramIdxs.isEmpty && outerRegs.isEmpty) &&
                     versionOddLoopOk F h nodes leafExits nonLeafExits
                       paramIdxs outerRegs off availMap then
                    some (h, paramIdxs, outerRegs)
                  else none

def versionOddLoopSiteClean (p : Program) (fi : FunId) (h : Label)
    (testParamIdxs : List Nat) (outerTestRegs : List VReg := []) : Option Program :=
  match p.funcs[fi]? with
  | none => none
  | some F =>
      let doms := FastDom.ofFunc F
      let preds := F.preds
      match classifyLoopExitsWith F doms preds h with
      | none => none
      | some (nodes, leafExits, nonLeafExits) =>
          let off := nextFreshVReg F
          let availMap := computeLoopAvail F h nodes leafExits
          if versionOddLoopOk F h nodes leafExits nonLeafExits
              testParamIdxs outerTestRegs off availMap then
            let F' := buildVersionedOddFunc F h nodes leafExits nonLeafExits
              testParamIdxs outerTestRegs off
            some { p with funcs := p.funcs.set! fi F' }
          else none

def findUnrollLoopSiteClean (F : Func) : Option (Label × Nat) :=
  let n := F.blocks.size
  let w := funcWeightedBlockCount F
  if n ≤ 1 || n > 1200 || w > 400 then none
  else
    let doms := FastDom.ofFunc F
    let preds := F.preds
    (List.range n).reverse.findSome? fun h =>
      match classifyLoopExitsWith F doms preds h with
      | none => none
      | some (nodes, leafExits, nonLeafExits) =>
          match F.blocks[h]? with
          | none => none
          | some hBlk =>
              if hBlk.cold then none
              else
                let hotNodes := nodes.foldl (init := 0) fun acc b =>
                  match F.blocks[b]? with
                  | some blk => if blk.cold then acc else acc + 1
                  | none => acc
                let loopStmts := nodes.foldl (init := 0) fun acc b =>
                  match F.blocks[b]? with
                  | some blk => if blk.cold then acc else acc + blk.body.size
                  | none => acc
                let hasCall := nodes.any fun b =>
                  match F.blocks[b]? with
                  | some blk => !blk.cold && blk.body.any fun | .call .. => true | _ => false
                  | none => false
                let hasIndexedStore := nodes.any fun b =>
                  match F.blocks[b]? with
                  | some blk => !blk.cold && blk.body.any fun
                      | .store _ m _ => m.index.isSome
                      | _ => false
                  | none => false
                let hasUnswitchedStoreGuard := hasIndexedStore && nodes.any fun b =>
                  match F.blocks[b]? with
                  | some blk =>
                      match blk.term with
                      | .trap => true
                      | .br .tz .w64 _ (.imm 1) _ _ | .br .tnz .w64 _ (.imm 1) _ _
                      | .br .tz .w64 (.imm 1) _ _ _ | .br .tnz .w64 (.imm 1) _ _ _ => !blk.cold
                      | _ => false
                  | none => false
                let activeNodes := nodes.foldl (init := 0) fun acc b =>
                  match F.blocks[b]? with
                  | some blk =>
                      if blk.cold || (blk.body.isEmpty && (match blk.term with | .jump _ => true | _ => false)) then acc
                      else acc + 1
                  | none => acc
                let isTight :=
                  activeNodes ≤ 4 && hotNodes ≤ 12 &&
                    (loopStmts ≤ 14 || (hasIndexedStore && loopStmts ≤ 20))
                let maxStmts := if hasIndexedStore then 20 else 18
                if hasCall || hasUnswitchedStoreGuard || activeNodes > 6 || hotNodes > 12 ||
                   loopStmts > maxStmts || (!isTight && w > 180) then none
                else
                  let U := if isTight || (activeNodes ≤ 5 && loopStmts ≤ 12) then 4 else 2
                  let hotLeaf := leafExits.foldl (init := 0) fun acc b =>
                    match F.blocks[b]? with | some blk => if blk.cold then acc else acc + 1 | none => acc
                  let hotNonLeaf := nonLeafExits.foldl (init := 0) fun acc b =>
                    match F.blocks[b]? with | some blk => if blk.cold then acc else acc + 1 | none => acc
                  let extra := nonLeafExits.length +
                    (U - 1) * (nodes.length + leafExits.length + nonLeafExits.length)
                  let extraHot := hotNonLeaf + (U - 1) * (hotNodes + hotLeaf + hotNonLeaf)
                  let extraW := extraHot + (extra - extraHot) / 4
                  let maxW := if isTight then 450 else 200
                  if w + extraW > maxW || n + extra > 1400 then none
                  else
                    let off := nextFreshVReg F
                    let availMap := computeLoopAvail F h nodes leafExits
                    if loopCloneOk F h nodes leafExits nonLeafExits off availMap then
                      some (h, U)
                    else none

def unrollLoopSiteClean (p : Program) (fi : FunId) (h : Label) (U : Nat) : Option Program :=
  if U < 2 then none
  else match p.funcs[fi]? with
  | none => none
  | some F =>
      let doms := FastDom.ofFunc F
      let preds := F.preds
      match classifyLoopExitsWith F doms preds h with
      | none => none
      | some (nodes, leafExits, nonLeafExits) =>
          let off := nextFreshVReg F
          let availMap := computeLoopAvail F h nodes leafExits
          if loopCloneOk F h nodes leafExits nonLeafExits off availMap then
            let F' := buildUnrolledFunc F h nodes leafExits nonLeafExits U off
            some { p with funcs := p.funcs.set! fi F' }
          else none

def findNextMergeJumpFunc (doneFns : Src.NatSet) (p : Program) : Option FunId :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if doneFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F =>
        if F.blocks.size ≤ 6000 && (findMergeJumpSiteDriver F).isSome then some fi else none

def findNextSinkLoadFunc (doneFns : Src.NatSet) (p : Program) : Option FunId :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if doneFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F =>
        if F.blocks.size ≤ 3000 && (findSinkLoadSite F).isSome then some fi else none

def findNextTailHelperSite (p : Program) (deny : CopyDeny := .leaf) (skipFns : Src.NatSet := .leaf) :
    Option (FunId × Label) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if skipFns.contains fi then none
    else (findTailHelperSite p fi deny).map fun b => (fi, b)

def findNextHelperSite (p : Program) (deny : CopyDeny := .leaf) (skipFns : Src.NatSet := .leaf) :
    Option (FunId × Nat × Nat) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if skipFns.contains fi then none
    else (findHelperCallSiteClean p fi deny).map fun (b, pos) => (fi, b, pos)

def findNextSelfSite (counts : Src.NatMap Nat) (p : Program) (skipFns : Src.NatSet := .leaf) :
    Option (FunId × Nat × Nat) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if skipFns.contains fi then none
    else (findSelfCallSite p fi selfInlineMaxBlocks (counts.getD fi 0)).map fun (b, pos) => (fi, b, pos)

def findNextVersionOddSite (doneFns : Src.NatSet) (p : Program) :
    Option (FunId × Label × List Nat × List VReg) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if doneFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F => (findVersionOddLoopSiteClean F).map fun (h, idxs, outers) => (fi, h, idxs, outers)

def findNextIfConvSite (skipFns : Src.NatSet) (p : Program) : Option (FunId × Label) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if skipFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F => (findIfConvDiamondSiteClean F).map fun b => (fi, b)

def findNextUnrollSite (doneFns : Src.NatSet) (p : Program) :
    Option (FunId × Label × Nat) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if doneFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F => (findUnrollLoopSiteClean F).map fun (h, U) => (fi, h, U)

def mergeJumpFuncLoop : Nat → Program → FunId → Program
  | 0, p, _ => p
  | fuel + 1, p, fi =>
      match p.funcs[fi]? with
      | none => p
      | some F =>
          match findMergeJumpSiteDriver F with
          | none => p
          | some (a, b) =>
              match mergeJumpSiteClean p fi a b with
              | none => p
              | some p1 => mergeJumpFuncLoop fuel p1 fi

private def sceCountCritEdges (preds : Array Nat) : List Edge → Nat → Nat
  | [], acc => acc
  | e :: rest, acc =>
      let acc' := if fdGetNatAt preds e.target 0 ≥ 2 then acc + 1 else acc
      sceCountCritEdges preds rest acc'

private def sceBuildLabels (blocks : Array Block) (preds : Array Nat) :
    Nat → Nat → Nat → Array Label → Array Label × Nat
  | 0, _, offset, labels => (labels, offset)
  | rem + 1, b, offset, labels =>
      match blocks[b]? with
      | none => (labels, offset)
      | some blk =>
          let k := if blk.term.edges.length ≥ 2 then sceCountCritEdges preds blk.term.edges 0 else 0
          sceBuildLabels blocks preds rem (b + 1) (offset + k) (labels.push (b + offset))

private def sceRelabel (labels : Array Label) (n total l : Nat) : Label :=
  if l < n then fdGetNatAt labels l l else l + total

private def sceSplitEdges (preds labels : Array Nat) (n total : Nat) (multi : Bool)
    (first pendCnt : Nat) : List Edge → List Edge → List Edge → List Edge × List Edge
  | [], edgesRev, pendRev => (edgesRev.reverse, pendRev.reverse)
  | e :: rest, edgesRev, pendRev =>
      if multi && fdGetNatAt preds e.target 0 ≥ 2 then
        sceSplitEdges preds labels n total multi first (pendCnt + 1) rest
          ({ target := first + pendCnt, args := [] } :: edgesRev) (e :: pendRev)
      else
        sceSplitEdges preds labels n total multi first pendCnt rest
          ({ e with target := sceRelabel labels n total e.target } :: edgesRev) pendRev

private def sceEmitPending (blocks : Array Block) (labels : Array Label) (n total : Nat)
    (srcCold : Bool) : List Edge → Array Block → Array Block
  | [], acc => acc
  | e :: rest, acc =>
      let tgtCold := (blocks[e.target]?.map (·.cold)).getD false
      let splitBlk : Block :=
        { params := [], body := #[]
          term := .jump { e with target := sceRelabel labels n total e.target }
          cold := srcCold || tgtCold }
      sceEmitPending blocks labels n total srcCold rest (acc.push splitBlk)

private def sceEmitBlocks (blocks : Array Block) (preds labels : Array Nat) (n total : Nat) :
    Nat → Nat → Array Block → Array Block
  | 0, _, acc => acc
  | rem + 1, b, acc =>
      match blocks[b]? with
      | none => acc
      | some blk =>
          let label := fdGetNatAt labels b b
          let (edges', pending) :=
            sceSplitEdges preds labels n total (blk.term.edges.length ≥ 2) (label + 1) 0
              blk.term.edges [] []
          let acc1 := acc.push { blk with term := blk.term.setEdges edges' }
          let acc2 := sceEmitPending blocks labels n total blk.cold pending acc1
          sceEmitBlocks blocks preds labels n total rem (b + 1) acc2

/-- `O(V + E)` critical-edge splitting matching `IxCC.Lir.Func.splitCriticalEdges` identically. -/
def splitCriticalEdgesClean (f : Func) : Func :=
  let n := f.blocks.size
  if n == 0 then f
  else
    let preds := f.predCounts
    let (labels, total) := sceBuildLabels f.blocks preds n 0 0 (Array.mkEmpty n)
    if total == 0 then f
    else { f with blocks := sceEmitBlocks f.blocks preds labels n total n 0 (Array.mkEmpty (n + total)) }

/-- Split critical edges in function `fi` only (preserving exact clock and interface). -/
def splitCriticalEdgesAt (p : Program) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F => { p with funcs := p.funcs.set! fi (splitCriticalEdgesClean F) }

def mergeJumpOnlyAt (p : Program) (fi : FunId) : Program :=
  let q0 := mergeJumpFuncLoop mergeJumpFuel p fi
  if eqProgramN (q0, p) == 1 then p
  else
    let q1 := if checkFuncWf q0 fi then q0 else splitCriticalEdgesAt q0 fi
    let q2 := runPruneAt q1 fi
    if checkFuncWf q2 fi then q2 else p

def mergeJumpAt (p : Program) (fi : FunId) : Program :=
  let q0 := mergeJumpFuncLoop mergeJumpFuel p fi
  if eqProgramN (q0, p) == 1 then p
  else
    let q1 := if checkFuncWf q0 fi then q0 else splitCriticalEdgesAt q0 fi
    let q2 := runLocalAt q1 fi
    let q3 := mergeJumpOnlyAt q2 fi
    if checkFuncWf q3 fi then q3 else p

/-- Coalesce forward jump chains across functions using `mergeJumpOnlyAt` (no `runLocalAt`/`progSums`),
ideal right after `runLocal` in `StageLirOptLocal`. -/
def mergeJumpOnlyPassLoop : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextMergeJumpFunc doneFns p with
      | none => p
      | some fi => mergeJumpOnlyPassLoop fuel (doneFns.insert fi) (mergeJumpOnlyAt p fi)

def mergeJumpPassLoop : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextMergeJumpFunc doneFns p with
      | none => p
      | some fi => mergeJumpPassLoop fuel (doneFns.insert fi) (mergeJumpAt p fi)

def hotCostAt (p : Program) (fi : FunId) : Nat :=
  match p.funcs[fi]? with
  | none => 0
  | some F =>
      F.blocks.foldl (init := 0) fun n b =>
        if b.cold then n
        else
          let termCost := match b.term with | .br .. | .brOvf .. => 2 | _ => 1
          n + b.body.size + termCost

def slowExitAt (p : Program) (fi : FunId) : Option Program :=
  match p.funcs[fi]? with
  | none => none
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then none
      else match slowExitFunc F with
        | none => none
        | some G =>
            if G.blocks.size > maxLocalOptBlocks then none
            else
              let cand : Program := { p with funcs := p.funcs.set! fi G }
              if checkFuncWf cand fi && checkFuncWithPlan F G (inferFuncPlan F G noCallSums) noCallSums then some cand
              else none

def slowExitStep (p : Program) (fi : FunId) : Program :=
  match slowExitAt p fi with
  | none => p
  | some q =>
      let q1 := runLocalAt q fi
      if eqProgramN (q1, q) == 1 then p
      else
        let r := mergeJumpAt q1 fi
        if hotCostAt r fi < hotCostAt p fi then r else p

def slowExitPass (fis : List FunId) (p : Program) : Program :=
  fis.foldl slowExitStep p

def tailLoopAt (p : Program) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      if isTrivialStub F || 2 * F.blocks.size > maxLocalOptBlocks then p
      else match tailLoopFunc F fi with
        | none => p
        | some G =>
            let cand : Program := { p with funcs := p.funcs.set! fi G }
            if checkFuncWf cand fi && checkFuncWithPlan F G (inferFuncPlan F G noCallSums) noCallSums (some fi) then
              mergeJumpAt (runLocalAt cand fi) fi
            else p

def tailLoopPass (fis : List FunId) (p : Program) : Program :=
  fis.foldl tailLoopAt p

def sinkLoadFuncLoop : Nat → Program → FunId → Program
  | 0, p, _ => p
  | fuel + 1, p, fi =>
      match p.funcs[fi]? with
      | none => p
      | some F =>
          match findSinkLoadSite F with
          | none => p
          | some (b, pos, x, w, ext, addr, t1, inSub1, t2?, inSub2) =>
              match sinkLoadSite p fi b pos x w ext addr t1 inSub1 t2? inSub2 with
              | none => p
              | some p1 => sinkLoadFuncLoop fuel p1 fi

def sinkLoadAt (p : Program) (fi : FunId) : Program :=
  let q0 := sinkLoadFuncLoop sinkLoadFuel p fi
  if eqProgramN (q0, p) == 1 then p
  else
    let q1 := runLocalAt q0 fi
    let q2 := mergeJumpOnlyAt q1 fi
    if checkFuncWf q2 fi then q2 else p

def sinkLoadPassLoop : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextSinkLoadFunc doneFns p with
      | none => p
      | some fi => sinkLoadPassLoop fuel (doneFns.insert fi) (sinkLoadAt p fi)

def versionOddFuncSimplifies (funcs : Array Func) (fi : FunId) (oddParams : List VReg) : Bool :=
  let p : Program := { funcs, main := 0 }
  match versionOddFuncSite p fi oddParams with
  | none => false
  | some q =>
      hotCostAt (mergeJumpAt (runLocalAt q fi) fi) fi <
        hotCostAt (mergeJumpAt (runLocalAt p fi) fi) fi + oddParams.length + 1

def findNextVersionOddFuncSite (doneFns : Src.NatSet) (p : Program) :
    Option (FunId × List VReg) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if doneFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F =>
        match findVersionOddFuncSiteIn p fi F with
        | none => none
        | some ps => if versionOddFuncSimplifies p.funcs fi ps then some (fi, ps) else none

def versionOddFuncLoop : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextVersionOddFuncSite doneFns p with
      | none => p
      | some (fi, oddParams) =>
          let (p1, ch) := acceptFuncStep p fi (versionOddFuncSite p fi oddParams)
          if ch then
            versionOddFuncLoop fuel (doneFns.insert fi) (mergeJumpAt (runLocalAt p1 fi) fi)
          else
            versionOddFuncLoop fuel (doneFns.insert fi) p

def inlineTailLoopWith (deny : CopyDeny) : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, skipFns, p =>
      match findNextTailHelperSite p deny skipFns with
      | none => p
      | some (fi, blk) =>
          let (p1, ch) := acceptFuncStep p fi (inlineTailSite p fi blk)
          if ch then inlineTailLoopWith deny fuel skipFns (mergeJumpAt (runLocalAt p1 fi) fi)
          else inlineTailLoopWith deny fuel (skipFns.insert fi) p

def inlineTailLoop (deny : CopyDeny) (fuel : Nat) (p : Program) : Program :=
  inlineTailLoopWith deny fuel .leaf p

def inlineHelpersLoopWith (deny : CopyDeny) : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, skipFns, p =>
      match findNextHelperSite p deny skipFns with
      | none => p
      | some (fi, blk, pos) =>
          let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi blk pos)
          if ch then inlineHelpersLoopWith deny fuel skipFns (mergeJumpAt (runLocalAt p1 fi) fi)
          else inlineHelpersLoopWith deny fuel (skipFns.insert fi) p

def inlineHelpersLoop (deny : CopyDeny) (fuel : Nat) (p : Program) : Program :=
  inlineHelpersLoopWith deny fuel .leaf p

def versionOddLoop : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextVersionOddSite doneFns p with
      | none => p
      | some (fi, h, idxs, outers) =>
          let (p1, ch) := acceptFuncStep p fi (versionOddLoopSiteClean p fi h idxs outers)
          if ch then
            versionOddLoop fuel (doneFns.insert fi) (mergeJumpAt (runLocalAt p1 fi) fi)
          else
            versionOddLoop fuel (doneFns.insert fi) p

def ifConvFuncLoop : Nat → Program → FunId → Program
  | 0, p, _ => p
  | fuel + 1, p, fi =>
      match p.funcs[fi]? with
      | none => p
      | some F =>
          match findIfConvDiamondSiteClean F with
          | none => p
          | some b =>
              match ifConvDiamondSiteClean p fi b with
              | none => p
              | some p1 => ifConvFuncLoop fuel p1 fi

def ifConvDiamondStep (p : Program) (fi : FunId) (b : Label) : Program × Bool :=
  match ifConvDiamondSiteClean p fi b with
  | none => (p, false)
  | some q0 =>
      let q1 := runPruneAt (ifConvFuncLoop ifConvFuel q0 fi) fi
      let q2 := runCompactAt (mergeJumpOnlyAt (runLocalAt (mergeJumpOnlyAt q1 fi) fi) fi) fi
      if checkFuncWf q2 fi then (q2, true) else (p, false)

def ifConvLoop : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, skipFns, p =>
      match findNextIfConvSite skipFns p with
      | none => p
      | some (fi, b) =>
          let (p1, ch) := ifConvDiamondStep p fi b
          if ch then ifConvLoop fuel skipFns p1 else ifConvLoop fuel (skipFns.insert fi) p

def inlineSelfLoopWith : Nat → Src.NatMap Nat → Src.NatSet → Program → Program
  | 0, _, _, p => p
  | fuel + 1, counts, skipFns, p =>
      match findNextSelfSite counts p skipFns with
      | none => p
      | some (fi, blk, pos) =>
          let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi blk pos)
          if ch then
            let counts' := counts.insert fi (counts.getD fi 0 + 1)
            inlineSelfLoopWith fuel counts' skipFns (slowExitStep (mergeJumpAt (runLocalAt p1 fi) fi) fi)
          else
            inlineSelfLoopWith fuel counts (skipFns.insert fi) p

def inlineSelfLoop (fuel : Nat) (counts : Src.NatMap Nat) (p : Program) : Program :=
  inlineSelfLoopWith fuel counts .leaf p

def unrollLoop : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextUnrollSite doneFns p with
      | none => p
      | some (fi, h, U) =>
          if 1 ≤ U && U ≤ 4 then
            let (p1, ch) := acceptFuncStep p fi (unrollLoopSiteClean p fi h U)
            if ch then
              unrollLoop fuel (doneFns.insert fi) (mergeJumpAt (runLocalAt p1 fi) fi)
            else
              unrollLoop fuel (doneFns.insert fi) p
          else
            unrollLoop fuel (doneFns.insert fi) p

def loopStages (p : Program) : Program :=
  let q := runLoopVersion p
  mergeJumpPassLoop mergeJumpPassFuel (sameFuncs p q) q

/-! ## Zero-do / zero-WellFormed 4× straight-line strip-mining (mirrors `Unroll.stripMine4Program`) -/

private def checkStripMine4SiteClean (F : Func) (ph h b ivIdx step : Nat) :
    Option IxCC.Lir.Opt.StripMine4Site :=
  let n := F.blocks.size
  if !(step == 1 || step == 2) || !(0 < h && ph < h && h < b && b < n) then none
  else match F.blocks[ph]? with
  | none => none
  | some phBlk =>
  match F.blocks[h]? with
  | none => none
  | some hBlk =>
  match F.blocks[b]? with
  | none => none
  | some bBlk =>
  if !(hBlk.body.isEmpty && bBlk.params.isEmpty) then none
  else
  let ps := hBlk.params
  if !IxCC.Lir.Opt.vregsNoDup ps then none
  else match ps[ivIdx]? with
  | none => none
  | some iv =>
  let eInit? := match phBlk.term with | .jump e => if e.target == h then some e else none | _ => none
  match eInit? with
  | none => none
  | some eInit =>
  if eInit.args.length != ps.length then none
  else match eInit.args[ivIdx]? with
  | none => none
  | some ivInit =>
  let limExit? := match hBlk.term with
    | .br .ult .w64 (.v iv') limArg eT eF =>
        if iv' == iv && eT.target == b && eT.args.isEmpty &&
           eF.target != h && eF.target != b && eF.target < n then some (limArg, eF)
        else none
    | _ => none
  match limExit? with
  | none => none
  | some (limArg, exitEdge) =>
  let eBack? := match bBlk.term with | .jump e => if e.target == h then some e else none | _ => none
  match eBack? with
  | none => none
  | some eBack =>
  if eBack.args.length != ps.length then none
  else match eBack.args[ivIdx]? with
  | some (.v ivNext) =>
      let invOk := (List.range ps.length).all fun k =>
        if k == ivIdx then true
        else match ps[k]?, eBack.args[k]? with
          | some pk, some (.v ak) => ak == pk
          | _, _ => false
      if !invOk then none
      else
      let bDefs := IxCC.Lir.Opt.collectBodyDefs bBlk
      let limAtPh? : Option IxCC.Lir.Arg := match limArg with
        | .imm k => some (.imm k)
        | .v r =>
            if r == iv || bDefs.contains r then none
            else match IxCC.Lir.Opt.listIndexOf ps r with
            | some k => eInit.args[k]?
            | none => some (.v r)
      match limAtPh? with
      | none => none
      | some limAtPh =>
      let usesDisj := (List.range n).all fun u =>
        if u == b then true
        else match F.blocks[u]? with
          | some blk => IxCC.Lir.Opt.blockUsesDisjoint blk bDefs
          | none => false
      if !usesDisj then none
      else
      let off := IxCC.Lir.Opt.nextFreshVReg F
      if !(0 < off && IxCC.Lir.Opt.funcRegsLt F off) then none
      else match IxCC.Lir.Opt.analyzeStripMine4Body ps ivIdx iv step bDefs off bBlk.body.toList with
      | none => none
      | some info =>
          if info.emitted.isEmpty || !(info.minIv ≤ 16) ||
             info.ivMap.get? ivNext != some (.ivOff (step : Int)) then none
          else some {
            ph, h, b, ivIdx, iv, step, limArg, limAtPh,
            initArgs := eInit.args, ivInit, exitEdge, ivNext, off, info
          }
  | _ => none

private def findStripMine4SiteClean (F : Func) : Option (Label × Label × Label × Nat × Nat) :=
  let n := F.blocks.size
  if n < 3 || n > 400 then none
  else
    (List.range n).reverse.findSome? fun h =>
      match F.blocks[h]? with
      | none => none
      | some hBlk =>
          if hBlk.cold || !hBlk.body.isEmpty || hBlk.params.isEmpty then none
          else match hBlk.term with
          | .br .ult .w64 (.v iv) _ eT _ =>
              let b := eT.target
              match IxCC.Lir.Opt.listIndexOf hBlk.params iv, F.blocks[b]? with
              | some ivIdx, some bBlk =>
                  let hasIndexedStore := bBlk.body.any fun
                    | .store _ m _ => m.index.isSome
                    | _ => false
                  if !hasIndexedStore || bBlk.body.size > 24 then none
                  else
                    (List.range n).findSome? fun ph =>
                      if ph == h || ph == b then none
                      else match F.blocks[ph]? with
                      | some phBlk =>
                          match phBlk.term with
                          | .jump e =>
                              if e.target == h then
                                match checkStripMine4SiteClean F ph h b ivIdx 1 with
                                | some _ => some (ph, h, b, ivIdx, 1)
                                | none =>
                                    match checkStripMine4SiteClean F ph h b ivIdx 2 with
                                    | some _ => some (ph, h, b, ivIdx, 2)
                                    | none => none
                              else none
                          | _ => none
                      | none => none
              | _, _ => none
          | _ => none

private def stripMine4ProgramCleanLoop : Nat → Program → Program
  | 0, p => p
  | fuel + 1, p =>
      let hit? : Option (FunId × Label × Label × Label × Nat × Nat) :=
        (List.range p.funcs.size).findSome? fun fi =>
          match p.funcs[fi]? with
          | none => none
          | some F =>
              match findStripMine4SiteClean F with
              | some (ph, h, b, ivIdx, step) => some (fi, ph, h, b, ivIdx, step)
              | none => none
      match hit? with
      | none => p
      | some (fi, ph, h, b, ivIdx, step) =>
          match p.funcs[fi]? with
          | none => p
          | some F =>
              match checkStripMine4SiteClean F ph h b ivIdx step with
              | none => p
              | some site =>
                  let q : Program := { p with funcs := p.funcs.set! fi (IxCC.Lir.Opt.buildStripMine4Func F site) }
                  if checkFuncWf q fi then stripMine4ProgramCleanLoop fuel q else p

def stripMine4ProgramClean (p : Program) : Program :=
  stripMine4ProgramCleanLoop IxCC.Lir.Opt.stripMine4Fuel p

/-! ## Compact validated local cleanup (`runLocalGvnAt`) for modular structural stages -/

/-- Validated intra-procedural cleanup (`gvnFunc` + `licmPureFunc` + `gvnFunc` + `pruneUnreachable`,
validated fail-closed by `checkFuncWithPlan` + `checkFuncWf` with `progSums`), avoiding duplicating
heavy BCE/peel/PRE passes inside structural stages (those run in full `StageLirOptLocal` before and
after the structural stages). -/
def optimizeFuncGvnWithPlan (F : Func) (sums : Array (Option CallSummary) := noCallSums) :
    Func × Option FuncPlan :=
  let F1 := gvnFunc F (sums := sums)
  let F2 := licmPureFunc F1
  let G := gvnFunc F2 (sums := sums)
  if eqFuncN (G, F) == 1 then (F, none)
  else
    let plG := inferFuncPlan F G sums
    if checkFuncWithPlan F G plG sums then (G, some plG)
    else
      let pl1 := inferFuncPlan F F1 sums
      if eqFuncN (F1, F) == 0 && checkFuncWithPlan F F1 pl1 sums then (F1, some pl1)
      else pruneFuncWithPlan F sums

def runLocalGvnAt (p : Program) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then p
      else match optimizeFuncGvnWithPlan F (progSums p) with
      | (_, none) => p
      | (G, some _) =>
          let cand : Program := { p with funcs := p.funcs.set! fi G }
          if checkFuncWf cand fi then cand else p

def mergeJumpGvnAt (p : Program) (fi : FunId) : Program :=
  let q0 := mergeJumpFuncLoop mergeJumpFuel p fi
  if eqProgramN (q0, p) == 1 then p
  else
    let q1 := if checkFuncWf q0 fi then q0 else splitCriticalEdgesAt q0 fi
    let q2 := runLocalGvnAt q1 fi
    let q3 := mergeJumpOnlyAt q2 fi
    if checkFuncWf q3 fi then q3 else p

def mergeJumpPassLoopFast : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextMergeJumpFunc doneFns p with
      | none => p
      | some fi => mergeJumpPassLoopFast fuel (doneFns.insert fi) (mergeJumpGvnAt p fi)

def slowExitStepFast (p : Program) (fi : FunId) : Program :=
  match slowExitAt p fi with
  | none => p
  | some q =>
      let q1 := runLocalGvnAt q fi
      if eqProgramN (q1, q) == 1 then p
      else
        let r := mergeJumpGvnAt q1 fi
        if hotCostAt r fi < hotCostAt p fi then r else p

def slowExitPassFast (fis : List FunId) (p : Program) : Program :=
  fis.foldl slowExitStepFast p

def tailLoopAtFast (p : Program) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      if isTrivialStub F || 2 * F.blocks.size > maxLocalOptBlocks then p
      else match tailLoopFunc F fi with
        | none => p
        | some G =>
            let cand : Program := { p with funcs := p.funcs.set! fi G }
            if checkFuncWf cand fi && checkFuncWithPlan F G (inferFuncPlan F G noCallSums) noCallSums (some fi) then
              mergeJumpGvnAt (runLocalGvnAt cand fi) fi
            else p

def tailLoopPassFast (fis : List FunId) (p : Program) : Program :=
  fis.foldl tailLoopAtFast p

def sinkLoadAtFast (p : Program) (fi : FunId) : Program :=
  let q0 := sinkLoadFuncLoop sinkLoadFuel p fi
  if eqProgramN (q0, p) == 1 then p
  else
    let q1 := runLocalGvnAt q0 fi
    let q2 := mergeJumpOnlyAt q1 fi
    if checkFuncWf q2 fi then q2 else p

def sinkLoadPassLoopFast : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextSinkLoadFunc doneFns p with
      | none => p
      | some fi => sinkLoadPassLoopFast fuel (doneFns.insert fi) (sinkLoadAtFast p fi)

def versionOddFuncSimplifiesFast (funcs : Array Func) (fi : FunId) (oddParams : List VReg) : Bool :=
  let p : Program := { funcs, main := 0 }
  match versionOddFuncSite p fi oddParams with
  | none => false
  | some q =>
      hotCostAt (mergeJumpGvnAt (runLocalGvnAt q fi) fi) fi <
        hotCostAt (mergeJumpGvnAt (runLocalGvnAt p fi) fi) fi + oddParams.length + 1

def findNextVersionOddFuncSiteFast (doneFns : Src.NatSet) (p : Program) :
    Option (FunId × List VReg) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if doneFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F =>
        match findVersionOddFuncSiteIn p fi F with
        | none => none
        | some ps => if versionOddFuncSimplifiesFast p.funcs fi ps then some (fi, ps) else none

def versionOddFuncLoopFast : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextVersionOddFuncSiteFast doneFns p with
      | none => p
      | some (fi, oddParams) =>
          let (p1, ch) := acceptFuncStep p fi (versionOddFuncSite p fi oddParams)
          if ch then
            versionOddFuncLoopFast fuel (doneFns.insert fi) (mergeJumpGvnAt (runLocalGvnAt p1 fi) fi)
          else
            versionOddFuncLoopFast fuel (doneFns.insert fi) p

def inlineTailLoopFast (deny : CopyDeny) : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, skipFns, p =>
      match findNextTailHelperSite p deny skipFns with
      | none => p
      | some (fi, blk) =>
          let (p1, ch) := acceptFuncStep p fi (inlineTailSite p fi blk)
          if ch then inlineTailLoopFast deny fuel skipFns (mergeJumpGvnAt (runLocalGvnAt p1 fi) fi)
          else inlineTailLoopFast deny fuel (skipFns.insert fi) p

def inlineHelpersLoopFast (deny : CopyDeny) : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, skipFns, p =>
      match findNextHelperSite p deny skipFns with
      | none => p
      | some (fi, blk, pos) =>
          let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi blk pos)
          if ch then inlineHelpersLoopFast deny fuel skipFns (mergeJumpGvnAt (runLocalGvnAt p1 fi) fi)
          else inlineHelpersLoopFast deny fuel (skipFns.insert fi) p

def versionOddLoopFast : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextVersionOddSite doneFns p with
      | none => p
      | some (fi, h, idxs, outers) =>
          let (p1, ch) := acceptFuncStep p fi (versionOddLoopSiteClean p fi h idxs outers)
          if ch then
            versionOddLoopFast fuel (doneFns.insert fi) (mergeJumpGvnAt (runLocalGvnAt p1 fi) fi)
          else
            versionOddLoopFast fuel (doneFns.insert fi) p

def ifConvDiamondStepFast (p : Program) (fi : FunId) (b : Label) : Program × Bool :=
  match ifConvDiamondSiteClean p fi b with
  | none => (p, false)
  | some q0 =>
      let q1 := runPruneAt (ifConvFuncLoop ifConvFuel q0 fi) fi
      let q2 := runCompactAt (mergeJumpOnlyAt (runLocalGvnAt (mergeJumpOnlyAt q1 fi) fi) fi) fi
      if checkFuncWf q2 fi then (q2, true) else (p, false)

def ifConvLoopFast : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, skipFns, p =>
      match findNextIfConvSite skipFns p with
      | none => p
      | some (fi, b) =>
          let (p1, ch) := ifConvDiamondStepFast p fi b
          if ch then ifConvLoopFast fuel skipFns p1 else ifConvLoopFast fuel (skipFns.insert fi) p

def inlineSelfLoopFast : Nat → Src.NatMap Nat → Src.NatSet → Program → Program
  | 0, _, _, p => p
  | fuel + 1, counts, skipFns, p =>
      match findNextSelfSite counts p skipFns with
      | none => p
      | some (fi, blk, pos) =>
          let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi blk pos)
          if ch then
            let counts' := counts.insert fi (counts.getD fi 0 + 1)
            inlineSelfLoopFast fuel counts' skipFns (slowExitStepFast (mergeJumpGvnAt (runLocalGvnAt p1 fi) fi) fi)
          else
            inlineSelfLoopFast fuel counts (skipFns.insert fi) p

def unrollLoopFast : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextUnrollSite doneFns p with
      | none => p
      | some (fi, h, U) =>
          if 1 ≤ U && U ≤ 4 then
            let (p1, ch) := acceptFuncStep p fi (unrollLoopSiteClean p fi h U)
            if ch then
              unrollLoopFast fuel (doneFns.insert fi) (mergeJumpGvnAt (runLocalGvnAt p1 fi) fi)
            else
              unrollLoopFast fuel (doneFns.insert fi) p
          else
            unrollLoopFast fuel (doneFns.insert fi) p

def loopStagesFast (p : Program) : Program :=
  let q := runLoopVersion p
  mergeJumpPassLoopFast mergeJumpPassFuel (sameFuncs p q) q

def postLoopStagesFast (unchanged : Src.NatSet) (p : Program) : Program :=
  let q0 := stripMine4ProgramClean p
  let q1 := unrollLoopFast postUnrollFuel (unionNatSets unchanged (diffFuncs p q0)) q0
  let q2 := runStripMine q1
  mergeJumpPassLoopFast mergeJumpPassFuel (sameFuncs p q2) q2

def postLoopStages (unchanged : Src.NatSet) (p : Program) : Program :=
  let q0 := stripMine4ProgramClean p
  let q1 := unrollLoop postUnrollFuel (unionNatSets unchanged (diffFuncs p q0)) q0
  let q2 := runStripMine q1
  mergeJumpPassLoop mergeJumpPassFuel (sameFuncs p q2) q2

end Driver

/-- Realize every new recursive `.eq_def` synchronously into `LirOptClean.olean` so
`ix compile --equations` finds all unfolding equations directly in the module environment
without relying on async `realizeConst` tasks (Lean 4.37 `asyncConsts`). -/
private theorem _realizeFastDomEqDefs : True := by
  have _ := @fdCountEdgesBlocks.eq_def
  have _ := @fdPostorderDfs.eq_def
  have _ := @fdReachablePushSuccs.eq_def
  have _ := @fdReachableDfs.eq_def
  have _ := @fdBuildRpoAndIdx.eq_def
  have _ := @fdPushRpoPredsSuccs.eq_def
  have _ := @fdBuildRpoPreds.eq_def
  have _ := @fdChkIntersect.eq_def
  have _ := @fdChkMeetPreds.eq_def
  have _ := @fdChkPass.eq_def
  have _ := @fdChkFix.eq_def
  have _ := @fdBuildDomChildren.eq_def
  have _ := @fdEulerTourDfs.eq_def
  have _ := @fdVerifyPredAncestors.eq_def
  have _ := @fdVerifyDomSound.eq_def
  have _ := @fdMapToBlocks.eq_def
  have _ := @fdIdomsLoop.eq_def
  have _ := @fdDomTreeChildrenRev.eq_def
  have _ := @wfDefList.eq_def
  have _ := @wfDefStmts.eq_def
  have _ := @wfDefBlocks.eq_def
  have _ := @wfCheckUseList.eq_def
  have _ := @wfCheckUseStmts.eq_def
  have _ := @wfCheckUseBlocks.eq_def
  have _ := @mjRecordUsesList.eq_def
  have _ := @mjRecordStmts.eq_def
  have _ := @mjBuildParamUseSiteLoop.eq_def
  have _ := @mjParamsUnusedFast.eq_def
  have _ := @mjParamsLocalFast.eq_def
  have _ := @mjFindSiteLoop1.eq_def
  have _ := @mjFindSiteLoop2.eq_def
  have _ := @entryDomDefsWalk.eq_def
  have _ := @hlpCollectLoopBlocks.eq_def
  have _ := @ulAbsorbLoop.eq_def
  have _ := @ulParityFlowLoop.eq_def
  have _ := @sceCountCritEdges.eq_def
  have _ := @sceBuildLabels.eq_def
  have _ := @sceSplitEdges.eq_def
  have _ := @sceEmitPending.eq_def
  have _ := @sceEmitBlocks.eq_def
  trivial

end IxCC.Bootstrap.SelfHost.LirOptClean
