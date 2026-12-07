import IxCCAiur.TypedLower
import IxCCAiur.FieldIntrinsic
import Std.Data.HashMap
import Std.Data.HashSet

/-! # Flow-Selective Arbitrary-Precision `BigNat` Lowering (`IxCCAiur.BigNatLower`)

Extends `IxCCAiur.TypedLower` with an arbitrary-precision multi-limb `Nat`
representation (`BigRep.bigNat`, lowered to `KernelPrim`'s `Lists::List<UInt64::U64>`)
without disturbing `TypedLower`/`TypedBackward`'s existing 56-bit `Field` core:

* **Zero overhead on bounded/small `Nat`s**: `inferBigNatPlan` runs a strictly
  forward fixed-point over `(P, cert)` seeded only from:
  1. `Fir.Arg.lit (.nat n)` with `n ≥ 2^56`,
  2. explicit `@[circuit_repr(limbs ...)]` schedule directives, and
  3. unbounded-growth primitives (`.natPow`, `.natShl`, and `.natMul` inside
     recursive functions / recursive join points, e.g. `decodeNatBlobAux`).
  All indices, lengths, tags, fuel counters, `ByteList` bytes, and non-recursive
  guess checkers stay 1-column raw `Field`s (`Rep.nat`).
* **Fast path (`bigPlan.isEmpty`)**: delegates directly to `TypedLower.lowerProgram`,
  preserving bit-identical output on every program that needs no big `Nat`s.
* **Complete verified `KernelPrim::klimbs_*` lowering**: lowers arbitrary-precision
  constants (`natToKlimbsExpr`), all 16 `Lam.Prim` `Nat` operations, O(1) modular
  `word.{w8,w16,w32,w64}.ofNat` (`klimbs_low_u*`), `Nat.zero`/`Nat.succ` `case`
  and `proj` (`klimbs_is_zero`/`klimbs_dec`), exact coercions
  (`klimbs_{of,to}_{field,u32,u64}`), and arbitrary-precision `Obj` boxing
  (`Obj::BN(Lists::List<UInt64::U64>)`).
* **Zero TCB expansion**: every emitted expression is plain (`Lower.isPlainExpr = true`)
  and proved backward-sound directly from `KernelPrimSpec.KernelPrimContracts` in
  `IxCCAiur.BigNatProof`.

Strictly total (zero `partial`), zero `sorry`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatLower

open IxCC.Fir (Program Fun FunId Var JoinId Arg Rhs Code Alt CtorInfo)
open IxCC.Key
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape)
open IxCC.Fir.Shape (ShapeCert FunShapes)
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit objName objTy funName entryName jpFunName localName
   entryParamName ctorNameOf allDistinct objCtorNames mk natE erasedE strE pN pC
   callE vE litE letE seqE matchE addE subE assertion)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
  (TCx Demand TState TLowerM TVarMap OffMap LoadedMap lookupLoaded codeProjectsVar
   LoweredProgram mulE dataToObjFnName objToDataFnName u32LitExpr u64LitExpr
   skipObjNatArm demandedHelpers)

/-! ## 1. `BigRep`, `limbsTy`, and Constant Builder (`natToKlimbsExpr`) -/

/-- Source-level Formal Aiur type for multi-limb arbitrary-precision naturals
(definitionally identical to `KernelPrimSpec.limbsTy`). -/
def limbsTy : Ty := .named "Lists::List" [u64Ty]

/-- Representation extending `TypedRep.Rep` with arbitrary-precision `bigNat`. -/
inductive BigRep where
  | base (r : Rep)
  | bigNat
  deriving DecidableEq, Repr, Inhabited

def BigRep.aiurTy : BigRep → Ty
  | .base r => r.aiurTy
  | .bigNat => limbsTy

def BigRep.isFieldNat : BigRep → Bool
  | .base r => r.isFieldNat
  | .bigNat => false

def BigRep.fieldBound : BigRep → Nat
  | .base r => r.fieldBound
  | .bigNat => natLimit

def BigRep.toBaseRep : BigRep → Rep
  | .base r => r
  | .bigNat => .nat natLimit

/-- Decompose any `n : Nat` into canonical little-endian 64-bit limbs
(definitionally identical to `KernelPrimSpec.natToLimbs`). -/
def natToLimbs (n : Nat) : List UInt64 :=
  if n = 0 then []
  else UInt64.ofNat (n % (2 ^ 64)) :: natToLimbs (n / (2 ^ 64))
termination_by n
decreasing_by
  omega

/-- Plain Formal Aiur expression constructing a `KernelPrim` `Limbs` list from
concrete `UInt64` limbs. -/
def limbsToKlimbsExpr : List UInt64 → Expr
  | [] => callE "KernelPrim::klimbs_nil" []
  | w :: rest =>
    callE "KernelPrim::klimbs_cons" [u64LitExpr w.toNat, limbsToKlimbsExpr rest]

/-- Plain Formal Aiur constant expression constructing any arbitrary-precision
`n : Nat` (including `n ≥ 2^56` / `2^64`+) as canonical `KernelPrim` `Limbs`. -/
def natToKlimbsExpr (n : Nat) : Expr :=
  limbsToKlimbsExpr (natToLimbs n)

/-- Extended `Obj` enum adding variant `BN(Lists::List<UInt64::U64>)` for boxing
arbitrary-precision `Nat` values without a 56-bit truncation trap. -/
def objEnumDeclWithBigNat (P : Program) : Aiur.Generic.EnumDecl :=
  let base := Lower.objEnumDecl P
  { base with constructors := base.constructors ++ [{ name := "BN", fields := [limbsTy] }] }

/-! ## 2. Flow-Selective `BigNatPlan` Inference -/

/-- Set of unbounded `Nat` slots upgraded from 56-bit `Field` (`Rep.nat`) to
arbitrary-precision multi-limb `KernelPrim::Limbs` (`BigRep.bigNat`). -/
structure BigNatPlan where
  bigVars : Std.HashSet (FunId × Var) := {}
  bigRets : Std.HashSet FunId := {}
  /-- `(dataId, ctorIdx, fieldIdx)` triples upgraded to `BigRep.bigNat`. -/
  bigDataFields : Std.HashSet (Nat × Nat × Nat) := {}
  deriving Inhabited

def BigNatPlan.empty : BigNatPlan := {}

def BigNatPlan.isEmpty (p : BigNatPlan) : Bool :=
  p.bigVars.isEmpty && p.bigRets.isEmpty && p.bigDataFields.isEmpty

def BigNatPlan.isBigVar (p : BigNatPlan) (f : FunId) (x : Var) : Bool :=
  p.bigVars.contains (f, x)

def BigNatPlan.isBigRet (p : BigNatPlan) (f : FunId) : Bool :=
  p.bigRets.contains f

def BigNatPlan.isBigDataField (p : BigNatPlan) (d ci fi : Nat) : Bool :=
  p.bigDataFields.contains (d, ci, fi)

private def isNatArithPrim : Prim → Bool
  | .natPred | .natAdd | .natSub | .natMul | .natDiv | .natMod
  | .natPow | .natGcd | .natLand | .natLor | .natXor | .natShl | .natShr => true
  | _ => false

private def dataCtorIdx (D : IxCC.Shape.DataDecl CtorKey) (k : CtorKey) :
    Option (Nat × List Shape) :=
  let rec go (i : Nat) : List (CtorKey × List Shape) → Option (Nat × List Shape)
    | [] => none
    | (k', fl) :: rest => if k' == k then some (i, fl) else go (i + 1) rest
  go 0 D.ctors

private structure InferSt where
  vars : Std.HashSet (FunId × Var) := {}
  rets : Std.HashSet FunId := {}
  fields : Std.HashSet (Nat × Nat × Nat) := {}
  changed : Bool := false

private def InferSt.markVar (st : InferSt) (f : FunId) (x : Var) : InferSt :=
  if st.vars.contains (f, x) then st
  else { st with vars := st.vars.insert (f, x), changed := true }

private def InferSt.markRet (st : InferSt) (f : FunId) : InferSt :=
  if st.rets.contains f then st
  else { st with rets := st.rets.insert f, changed := true }

private def InferSt.markField (st : InferSt) (d ci fi : Nat) : InferSt :=
  if st.fields.contains (d, ci, fi) then st
  else { st with fields := st.fields.insert (d, ci, fi), changed := true }

private def wordRepOf : IxCC.Src.Width → Rep
  | .w8 => .w8
  | .w16 => .w16
  | .w32 => .w32
  | .w64 => .w64

private def wordOutRep (w : IxCC.Src.Width) : IxCC.Src.WordOp → Option Rep
  | .decEq | .decLt | .decLe | .toNat => none
  | .convert w' => some (wordRepOf w')
  | _ => some (wordRepOf w)

private def argIsBig (st : InferSt) (f : FunId) : Arg → Bool
  | .var z => st.vars.contains (f, z)
  | .lit (.nat n) => decide (n ≥ natLimit)
  | _ => false

private structure SmallW64St where
  small : Std.HashSet Var := {}
  lits : Std.HashMap Var Nat := {}

structure FastRepEnv where
  feat : Features := {}
  datasArr : Array (IxCC.Shape.DataDecl CtorKey) := #[]
  validDataArr : Array Bool := #[]
  validEnumSet : Std.HashSet IxCC.Src.CId := {}
  ctorSrcMap : Std.HashMap IxCC.Src.CId (Nat × Lam.CtorInfo) := {}
  ptrDataArr : Array Bool := #[]
  ptrNeeds : Std.HashSet (Nat × Nat) := {}
  datasHasW32 : Bool := false
  deriving Inhabited

def FastRepEnv.ctorEntry? (env : FastRepEnv) (P : Program) : CtorKey → Option (Nat × Lam.CtorInfo)
  | .src cid => env.ctorSrcMap[cid]?
  | k => Lower.ctorEntry? P k

def FastRepEnv.repOf (env : FastRepEnv) : Shape → Rep
  | .irr => .irr
  | .word .w8 => .w8
  | .word .w16 => .w16
  | .word .w32 => .w32
  | .word .w64 => .w64
  | .natLt b =>
    if env.feat.usesW32 && b == 2 ^ 32 then .w32
    else if env.feat.usesW64 && b == 2 ^ 64 then .w64
    else if b ≤ natLimit then .nat b
    else .nat natLimit
  | .nat => .nat natLimit
  | .enum ind => if env.validEnumSet.contains ind then .enum ind else .obj
  | .data d => if env.validDataArr.getD d false then .data d else .obj
  | _ => .obj

def FastRepEnv.isUnboundedNat (env : FastRepEnv) (sh : Shape) : Bool :=
  match env.repOf sh with
  | .nat b => decide (b ≥ natLimit)
  | _ => false

def FastRepEnv.isObj (env : FastRepEnv) (sh : Shape) : Bool :=
  env.repOf sh == .obj

def FastRepEnv.isW64 (env : FastRepEnv) (sh : Shape) : Bool :=
  env.repOf sh == .w64

def FastRepEnv.isPtrData (env : FastRepEnv) (d : Nat) : Bool :=
  env.ptrDataArr.getD d false

def FastRepEnv.dataFieldNeedsPtr (env : FastRepEnv) (owner : Nat) : Rep → Bool
  | .data d' => env.ptrNeeds.contains (owner, d')
  | _ => false

private def dataCanReachFast (adj : Array (Array Nat)) (start target : Nat) : Bool := Id.run do
  if start == target then return true
  let mut visited : Std.HashSet Nat := ({} : Std.HashSet Nat).insert start
  let mut stack : List Nat := [start]
  for _ in [0:(adj.size + 1)] do
    match stack with
    | [] => return false
    | cur :: rest =>
      stack := rest
      for next in adj.getD cur #[] do
        if next == target then return true
        if !visited.contains next then
          visited := visited.insert next
          stack := next :: stack
  return false

private def dataWordWidthAuxFast (env : FastRepEnv) :
    Nat → Std.HashSet Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, seen, d =>
    if seen.contains d then 1
    else match env.datasArr[d]? with
    | none => 1
    | some D =>
      let seen' := seen.insert d
      let tagW := if D.ctors.length ≤ 1 then 0 else 1
      let maxArm := D.ctors.foldl (init := 0) fun acc (_, fl) =>
        if acc > 12 then acc
        else
          let armW := fl.foldl (init := 0) fun s sh =>
            if s > 12 then s
            else
              let fw := match env.repOf sh with
                | .irr => 0
                | .nat _ | .w8 | .w16 | .enum _ => 1
                | .obj => 13
                | .w32 => 4
                | .w64 => 8
                | .data d' => dataWordWidthAuxFast env fuel seen' d'
              s + fw
          max acc armW
      tagW + maxArm

private def isIntrinsicListDeclFast (env : FastRepEnv) (d : Nat)
    (D : IxCC.Shape.DataDecl CtorKey) : Bool :=
  let isElem : Rep → Bool
    | .nat _ | .w8 | .w16 | .w64 | .obj => true
    | _ => false
  let isNil : List Shape → Bool
    | [] => true
    | _ => false
  let isCons (fl : List Shape) : Bool :=
    match fl with
    | [s0, s1] =>
      let r0 := env.repOf s0
      let r1 := env.repOf s1
      (isElem r0 && (r1 == .data d || r1 == .obj)) || (r0 == .data d && isElem r1)
    | _ => false
  match D.ctors with
  | [(_, fl0), (_, fl1)] => (isNil fl0 && isCons fl1) || (isNil fl1 && isCons fl0)
  | _ => false

private def isIntrinsicDigestDeclFast (env : FastRepEnv)
    (D : IxCC.Shape.DataDecl CtorKey) : Bool :=
  match D.ctors with
  | [(_, fl)] =>
    fl.length == 8 && fl.all fun sh =>
      match env.repOf sh with
      | .nat _ | .w8 | .w16 | .obj => true
      | _ => false
  | _ => false

private def postCyclicWidthAuxFast (env : FastRepEnv) (cyclicPtrArr : Array Bool) :
    Nat → Std.HashSet Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, seen, d =>
    if seen.contains d || cyclicPtrArr.getD d false then 1
    else match env.datasArr[d]? with
    | none => 1
    | some D =>
      let seen' := seen.insert d
      let tagW := if D.ctors.length ≤ 1 then 0 else 1
      let maxArm := D.ctors.foldl (init := 0) fun acc (_, fl) =>
        if acc > 12 then acc
        else
          let armW := fl.foldl (init := 0) fun s sh =>
            if s > 12 then s
            else
              let fw := match env.repOf sh with
                | .irr => 0
                | .nat _ | .w8 | .w16 | .enum _ => 1
                | .obj => 13
                | .w32 => 4
                | .w64 => 8
                | .data d' => postCyclicWidthAuxFast env cyclicPtrArr fuel seen' d'
              s + fw
          max acc armW
      tagW + maxArm

private def dataHasPtrFieldAuxFast (env : FastRepEnv) (cyclicPtrArr : Array Bool) :
    Nat → Std.HashSet Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, seen, d =>
    if seen.contains d then false
    else match env.datasArr[d]? with
    | none => false
    | some D =>
      let seen' := seen.insert d
      D.ctors.any fun (_, fl) =>
        fl.any fun sh =>
          match env.repOf sh with
          | .obj => true
          | .data d' => cyclicPtrArr.getD d' false || dataHasPtrFieldAuxFast env cyclicPtrArr fuel seen' d'
          | _ => false

def buildFastRepEnv (P : Program) (cert : ShapeCert) (feat : Features) : FastRepEnv := Id.run do
  let mut ctorSrcMap : Std.HashMap IxCC.Src.CId (Nat × Lam.CtorInfo) := {}
  for (e, idx) in P.ctors.zipIdx do
    if let .src cid := e.key then
      if !ctorSrcMap.contains cid then
        ctorSrcMap := ctorSrcMap.insert cid (idx, e)
  let mut validEnumSet : Std.HashSet IxCC.Src.CId := {}
  for (ind, ks) in cert.enums do
    let ok := !ks.isEmpty && ks.all fun k =>
      match k with
      | .src cid => match ctorSrcMap[cid]? with | some (_, e) => e.arity == 0 | none => false
      | _ => match Lower.ctorEntry? P k with | some (_, e) => e.arity == 0 | none => false
    if ok then
      validEnumSet := validEnumSet.insert ind
  let datasArr := cert.datas.toArray
  let validDataArr := datasArr.map fun D =>
    !D.ctors.isEmpty && D.ctors.all fun (k, fl) =>
      match k with
      | .src cid => match ctorSrcMap[cid]? with | some (_, e) => e.arity == fl.length | none => false
      | _ => match Lower.ctorEntry? P k with | some (_, e) => e.arity == fl.length | none => false
  let baseEnv : FastRepEnv := { feat, datasArr, validDataArr, validEnumSet, ctorSrcMap }
  let mut datasHasW32 := false
  let mut dataAdj : Array (Array Nat) := Array.emptyWithCapacity datasArr.size
  for d in [0:datasArr.size] do
    let D := datasArr[d]!
    let isVal := validDataArr.getD d false
    let mut nbrs : Array Nat := #[]
    let mut seenNbr : Std.HashSet Nat := {}
    for (_, fl) in D.ctors do
      for sh in fl do
        match baseEnv.repOf sh with
        | .w32 =>
          if isVal then datasHasW32 := true
        | .data next =>
          if !seenNbr.contains next then
            seenNbr := seenNbr.insert next
            nbrs := nbrs.push next
        | _ => ()
    dataAdj := dataAdj.push nbrs
  let mut exportDataSet : Std.HashSet Nat := {}
  for fid in P.exports do
    if let .data d := baseEnv.repOf (cert.fn fid).ret then
      exportDataSet := exportDataSet.insert d
  let mut cyclicArr : Array Bool := Array.emptyWithCapacity datasArr.size
  let mut cyclicPtrArr : Array Bool := Array.emptyWithCapacity datasArr.size
  for d in [0:datasArr.size] do
    let isCyc := dataAdj[d]!.any fun next => dataCanReachFast dataAdj next d
    cyclicArr := cyclicArr.push isCyc
    let D := datasArr[d]!
    let isCycPtr :=
      validDataArr.getD d false && !exportDataSet.contains d &&
      !isIntrinsicListDeclFast baseEnv d D && isCyc
    cyclicPtrArr := cyclicPtrArr.push isCycPtr
  let mut ptrDataArr : Array Bool := Array.emptyWithCapacity datasArr.size
  for d in [0:datasArr.size] do
    let D := datasArr[d]!
    let isPtr :=
      if !validDataArr.getD d false || exportDataSet.contains d then false
      else if isIntrinsicListDeclFast baseEnv d D || isIntrinsicDigestDeclFast baseEnv D then false
      else if cyclicArr.getD d false then true
      else
        let w := postCyclicWidthAuxFast baseEnv cyclicPtrArr 4 {} d
        if D.ctors.length ≥ 2 then decide (w > 3)
        else decide (w ≥ 3) && dataHasPtrFieldAuxFast baseEnv cyclicPtrArr 4 {} d
    ptrDataArr := ptrDataArr.push isPtr
  let mut ptrNeeds : Std.HashSet (Nat × Nat) := {}
  for owner in [0:datasArr.size] do
    let nCtors := datasArr[owner]!.ctors.length
    let thresh :=
      if nCtors ≥ 6 then 1
      else if nCtors ≥ 4 then 2
      else if nCtors ≥ 2 then 4
      else 0
    for d' in dataAdj[owner]! do
      if !ptrDataArr.getD d' false then
        let need :=
          dataCanReachFast dataAdj d' owner ||
          (thresh > 0 &&
            dataWordWidthAuxFast baseEnv 4 (({} : Std.HashSet Nat).insert owner) d' > thresh)
        if need then
          ptrNeeds := ptrNeeds.insert (owner, d')
  return { baseEnv with ptrDataArr, ptrNeeds, datasHasW32 }

private def argLitNat? (lits : Std.HashMap Var Nat) : Arg → Option Nat
  | .lit (.nat n) => some n
  | .var z => lits[z]?
  | _ => none

mutual

private def collectSmallW64Code (env : FastRepEnv)
    (smallRets : Std.HashSet FunId) (fs : FunShapes) : Code → SmallW64St → SmallW64St
  | .bind y r k, st0 =>
    let st1 := Id.run do
      let mut small := st0.small.erase y
      let mut lits := st0.lits.erase y
      match r with
      | .arg (.lit (.nat n)) =>
        if n < natLimit then
          small := small.insert y
          lits := lits.insert y n
      | .arg (.var x) =>
        if st0.small.contains x then small := small.insert y
        if let some n := st0.lits[x]? then lits := lits.insert y n
      | .prim (.word .w64 .ofNat) [.lit (.nat n)] =>
        let m := n % (2 ^ 64)
        if m < natLimit then
          small := small.insert y
          lits := lits.insert y m
      | .prim (.word .w64 .ofNat) [.var x] =>
        if let some n := st0.lits[x]? then
          let m := n % (2 ^ 64)
          if m < natLimit then
            small := small.insert y
            lits := lits.insert y m
        else match env.repOf (fs.var x) with
          | .w8 | .w16 | .w32 => small := small.insert y
          | .nat b => if b < natLimit then small := small.insert y
          | _ => ()
      | .prim (.word .w64 .mod) [_, b] =>
        if let some m := argLitNat? st0.lits b then
          if 0 < m && m ≤ natLimit then small := small.insert y
      | .prim (.word .w64 .div) [_, b] =>
        if let some d := argLitNat? st0.lits b then
          if d ≥ 256 then small := small.insert y
      | .prim (.word .w64 .land) [a, b] =>
        if (argLitNat? st0.lits a).any (fun n => decide (n < natLimit)) ||
           (argLitNat? st0.lits b).any (fun n => decide (n < natLimit)) then
          small := small.insert y
      | .prim (.word .w64 .shiftRight) [_, b] =>
        if let some s := argLitNat? st0.lits b then
          if 8 ≤ s % 64 then small := small.insert y
      | .prim (.word w (.convert .w64)) [_] =>
        if w != .w64 then small := small.insert y
      | .call g _ =>
        if smallRets.contains g then small := small.insert y
      | _ => ()
      return { small, lits }
    collectSmallW64Code env smallRets fs k st1
  | .jp _ _ _ b k, st0 =>
    let st1 := collectSmallW64Code env smallRets fs b st0
    collectSmallW64Code env smallRets fs k st1
  | .case _ alts dflt, st0 =>
    collectSmallW64Opt env smallRets fs dflt
      (collectSmallW64Alts env smallRets fs alts st0)
  | _, st0 => st0

private def collectSmallW64Alts (env : FastRepEnv)
    (smallRets : Std.HashSet FunId) (fs : FunShapes) : List Alt → SmallW64St → SmallW64St
  | [], st => st
  | .mk _ b :: rest, st =>
    collectSmallW64Alts env smallRets fs rest
      (collectSmallW64Code env smallRets fs b st)

private def collectSmallW64Opt (env : FastRepEnv)
    (smallRets : Std.HashSet FunId) (fs : FunShapes) : Option Code → SmallW64St → SmallW64St
  | none, st => st
  | some c, st => collectSmallW64Code env smallRets fs c st

end

mutual

private def allRetsSmallW64 (small : Std.HashSet Var) : Code → Bool
  | .bind _ _ k => allRetsSmallW64 small k
  | .jp _ _ _ b k => allRetsSmallW64 small b && allRetsSmallW64 small k
  | .jmp _ _ => true
  | .case _ alts dflt => allRetsSmallW64Alts small alts && allRetsSmallW64Opt small dflt
  | .ret a => match a with
    | .var z => small.contains z
    | .lit (.nat n) => decide (n < natLimit)
    | _ => false
  | .tcall _ _ => false
  | .trap => true

private def allRetsSmallW64Alts (small : Std.HashSet Var) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => allRetsSmallW64 small b && allRetsSmallW64Alts small rest

private def allRetsSmallW64Opt (small : Std.HashSet Var) : Option Code → Bool
  | none => true
  | some c => allRetsSmallW64 small c

end

private def argIsLargeW64 (env : FastRepEnv)
    (fs : FunShapes) (small : Std.HashSet Var) : Arg → Bool
  | .var z => env.isW64 (fs.var z) && !small.contains z
  | _ => false

private def argIsObj (env : FastRepEnv) (fs : FunShapes) : Arg → Bool
  | .var z => env.isObj (fs.var z)
  | _ => false

private def argIsBigOrLargeW64 (env : FastRepEnv)
    (fs : FunShapes) (small : Std.HashSet Var) (st : InferSt) (f : FunId) (a : Arg) : Bool :=
  argIsBig st f a || argIsLargeW64 env fs small a

private def argMayExceedU56 (small : Std.HashSet Var) : Arg → Bool
  | .var z => !small.contains z
  | .lit (.nat n) => decide (n ≥ natLimit)
  | _ => false

private structure MulGraph where
  edges : Std.HashMap (Nat × Nat) (List (Nat × Nat)) := {}
  muls : List (FunId × Var × List Var) := []

private def MulGraph.addEdge (g : MulGraph) (u v : Nat × Nat) : MulGraph :=
  let prev := g.edges[u]?.getD []
  if prev.contains v then g else { g with edges := g.edges.insert u (v :: prev) }

mutual

private def collectMulGraphCode (P : Program) (f : FunId)
    (jps : Std.HashMap JoinId (List Var)) : Code → MulGraph → MulGraph
  | .bind y r k, g0 =>
    let g1 := Id.run do
      let mut g := g0
      let yNode := (f, y + 1)
      match r with
      | .arg (.var x) => g := g.addEdge (f, x + 1) yNode
      | .prim op as =>
        if isNatArithPrim op then
          for a in as do
            if let .var x := a then g := g.addEdge (f, x + 1) yNode
          if op == .natMul then
            let vs := as.filterMap fun | .var x => some x | _ => none
            g := { g with muls := (f, y, vs) :: g.muls }
      | .ctor c as =>
        if P.known.natSucc == some c.key then
          for a in as do
            if let .var x := a then g := g.addEdge (f, x + 1) yNode
      | .proj z c idx =>
        if P.known.natSucc == some c && idx == 0 then
          g := g.addEdge (f, z + 1) yNode
      | .call callee as =>
        if let some cfd := P.fun? callee then
          for ((gp, _), a) in cfd.params.zip as do
            if let .var x := a then g := g.addEdge (f, x + 1) (callee, gp + 1)
        g := g.addEdge (callee, 0) yNode
      | _ => ()
      return g
    collectMulGraphCode P f jps k g1
  | .jp j ps _ b k, g0 =>
    let jps' := jps.insert j ps
    collectMulGraphCode P f jps' k (collectMulGraphCode P f jps' b g0)
  | .jmp j as, g0 =>
    Id.run do
      let mut g := g0
      if let some ps := jps[j]? then
        for (p, a) in ps.zip as do
          if let .var x := a then g := g.addEdge (f, x + 1) (f, p + 1)
      return g
  | .case _ alts dflt, g0 =>
    collectMulGraphOpt P f jps dflt (collectMulGraphAlts P f jps alts g0)
  | .ret (.var x), g0 => g0.addEdge (f, x + 1) (f, 0)
  | .ret _, g0 => g0
  | .tcall callee as, g0 =>
    Id.run do
      let mut g := g0
      if let some cfd := P.fun? callee then
        for ((gp, _), a) in cfd.params.zip as do
          if let .var x := a then g := g.addEdge (f, x + 1) (callee, gp + 1)
      g := g.addEdge (callee, 0) (f, 0)
      return g
  | .trap, g0 => g0

private def collectMulGraphAlts (P : Program) (f : FunId)
    (jps : Std.HashMap JoinId (List Var)) : List Alt → MulGraph → MulGraph
  | [], g => g
  | .mk _ b :: rest, g =>
    collectMulGraphAlts P f jps rest (collectMulGraphCode P f jps b g)

private def collectMulGraphOpt (P : Program) (f : FunId)
    (jps : Std.HashMap JoinId (List Var)) : Option Code → MulGraph → MulGraph
  | none, g => g
  | some c, g => collectMulGraphCode P f jps c g

end

/-- Identify `.prim .natMul` bindings whose output lies on a directed scalar `Nat`
value-flow cycle back to one of its own operands (e.g. `mult := mult * 256` in
`decodeNatBlobAux`), keeping one-shot `k * x` multiplies inside structurally
recursive functions (e.g. `serTagHeader`, `serMode`, `splitByte256`) as 1-column `Field`s. -/
private def cyclicNatMulSites (P : Program) : Std.HashSet (FunId × Var) := Id.run do
  let mut g : MulGraph := {}
  for (f, fd) in P.funList do
    g := collectMulGraphCode P f {} fd.body g
  let mut out : Std.HashSet (FunId × Var) := {}
  for (f, y, opVars) in g.muls do
    if opVars.isEmpty then continue
    let start : Nat × Nat := (f, y + 1)
    let mut targets : Std.HashSet (Nat × Nat) := ({} : Std.HashSet (Nat × Nat)).insert start
    for x in opVars do
      targets := targets.insert (f, x + 1)
    let mut seen : Std.HashSet (Nat × Nat) := {}
    let mut work : List (Nat × Nat) := g.edges[start]?.getD []
    let mut hit := false
    for _ in [0:4096] do
      match work with
      | [] => break
      | cur :: rest =>
        work := rest
        if targets.contains cur then
          hit := true
          break
        if !seen.contains cur then
          seen := seen.insert cur
          for nxt in g.edges[cur]?.getD [] do
            if !seen.contains nxt then
              work := nxt :: work
    if hit then
      out := out.insert (f, y)
  return out

private def isSmallBoundedNatPrim : Prim → List Arg → Bool
  | .natMod, [_, .lit (.nat m)] => 0 < m && m ≤ natLimit
  | .natLand, [_, .lit (.nat m)] => m < natLimit
  | .natLand, [.lit (.nat m), _] => m < natLimit
  | _, _ => false

private structure DemandSt where
  vars : Std.HashSet (FunId × Var) := {}
  rets : Std.HashSet FunId := {}
  changed : Bool := false

private def DemandSt.markVar (st : DemandSt) (f : FunId) (x : Var) : DemandSt :=
  if st.vars.contains (f, x) then st
  else { st with vars := st.vars.insert (f, x), changed := true }

private def DemandSt.markRet (st : DemandSt) (f : FunId) : DemandSt :=
  if st.rets.contains f then st
  else { st with rets := st.rets.insert f, changed := true }

mutual

private def demandStepCode (P : Program) (cert : ShapeCert) (env : FastRepEnv)
    (bigFields : Std.HashSet (Nat × Nat × Nat)) (f : FunId) (fs : FunShapes)
    (jps : Std.HashMap JoinId (List Var)) : Code → DemandSt → DemandSt
  | .bind y r k, st0 =>
    let st1 := demandStepCode P cert env bigFields f fs jps k st0
    Id.run do
      let mut st := st1
      let yDem := st.vars.contains (f, y)
      match r with
      | .arg (.var x) =>
        if (yDem || env.isObj (fs.var y)) && env.isUnboundedNat (fs.var x) then
          st := st.markVar f x
      | .prim op args =>
        -- Wide arithmetic consumes the full natural values of its operands. A bounded
        -- temporary here would truncate a value produced by boxed arithmetic before reduction.
        if yDem && isNatArithPrim op then
          for arg in args do
            if let .var x := arg then
              if env.isUnboundedNat (fs.var x) then
                st := st.markVar f x
      | .ctor c as =>
        if let .data d := fs.var y then
          if let some D := env.datasArr[d]? then
            if let some (ci, fl) := dataCtorIdx D c.key then
              for ((a, sh), idx) in (as.zip fl).zipIdx do
                if bigFields.contains (d, ci, idx) || env.isObj sh then
                  if let .var x := a then
                    if env.isUnboundedNat (fs.var x) then
                      st := st.markVar f x
        else if env.isObj (fs.var y) then
          for a in as do
            if let .var x := a then
              if env.isUnboundedNat (fs.var x) then
                st := st.markVar f x
      | .call g as =>
        if (yDem || env.isObj (fs.var y)) && env.isUnboundedNat (cert.fn g).ret then
          st := st.markRet g
        if let some gfd := P.fun? g then
          let gfs := cert.fn g
          for ((gp, _), a) in gfd.params.zip as do
            if st.vars.contains (g, gp) || env.isObj (gfs.var gp) then
              if let .var x := a then
                if env.isUnboundedNat (fs.var x) then
                  st := st.markVar f x
      | _ => ()
      return st
  | .jp j ps _ b k, st0 =>
    let jps' := jps.insert j ps
    let st1 := demandStepCode P cert env bigFields f fs jps' k st0
    demandStepCode P cert env bigFields f fs jps' b st1
  | .jmp j as, st0 =>
    Id.run do
      let mut st := st0
      if let some ps := jps[j]? then
        for (p, a) in ps.zip as do
          if st.vars.contains (f, p) || env.isObj (fs.var p) then
            if let .var x := a then
              if env.isUnboundedNat (fs.var x) then
                st := st.markVar f x
      return st
  | .case _ alts dflt, st0 =>
    demandStepOpt P cert env bigFields f fs jps dflt
      (demandStepAlts P cert env bigFields f fs jps alts st0)
  | .ret (.var x), st0 =>
    if (st0.rets.contains f || env.isObj fs.ret) && env.isUnboundedNat (fs.var x) then
      st0.markVar f x
    else st0
  | .tcall g as, st0 =>
    Id.run do
      let mut st := st0
      if (st.rets.contains f || env.isObj fs.ret) && env.isUnboundedNat (cert.fn g).ret then
        st := st.markRet g
      if let some gfd := P.fun? g then
        let gfs := cert.fn g
        for ((gp, _), a) in gfd.params.zip as do
          if st.vars.contains (g, gp) || env.isObj (gfs.var gp) then
            if let .var x := a then
              if env.isUnboundedNat (fs.var x) then
                st := st.markVar f x
      return st
  | _, st0 => st0

private def demandStepAlts (P : Program) (cert : ShapeCert) (env : FastRepEnv)
    (bigFields : Std.HashSet (Nat × Nat × Nat)) (f : FunId) (fs : FunShapes)
    (jps : Std.HashMap JoinId (List Var)) : List Alt → DemandSt → DemandSt
  | [], st => st
  | .mk _ b :: rest, st =>
    demandStepAlts P cert env bigFields f fs jps rest
      (demandStepCode P cert env bigFields f fs jps b st)

private def demandStepOpt (P : Program) (cert : ShapeCert) (env : FastRepEnv)
    (bigFields : Std.HashSet (Nat × Nat × Nat)) (f : FunId) (fs : FunShapes)
    (jps : Std.HashMap JoinId (List Var)) : Option Code → DemandSt → DemandSt
  | none, st => st
  | some c, st => demandStepCode P cert env bigFields f fs jps c st

end

mutual

private def seedDemandedObjCode (P : Program) (env : FastRepEnv)
    (demVars : Std.HashSet (FunId × Var)) (f : FunId) (fs : FunShapes) :
    Code → InferSt → InferSt
  | .bind y r k, st0 =>
    let st :=
      if demVars.contains (f, y) && env.isUnboundedNat (fs.var y) then
        let upgrade : Bool := match r with
          | .prim op as =>
            isNatArithPrim op && !isSmallBoundedNatPrim op as && as.any (argIsObj env fs)
          | .ctor c as =>
            P.known.natSucc == some c.key && as.any (argIsObj env fs)
          | .arg a => argIsObj env fs a
          | .proj z _ _ => env.isObj (fs.var z)
          | _ => false
        if upgrade then st0.markVar f y else st0
      else st0
    seedDemandedObjCode P env demVars f fs k st
  | .jp _ _ _ b k, st0 =>
    seedDemandedObjCode P env demVars f fs k
      (seedDemandedObjCode P env demVars f fs b st0)
  | .case _ alts dflt, st0 =>
    seedDemandedObjOpt P env demVars f fs dflt
      (seedDemandedObjAlts P env demVars f fs alts st0)
  | _, st0 => st0

private def seedDemandedObjAlts (P : Program) (env : FastRepEnv)
    (demVars : Std.HashSet (FunId × Var)) (f : FunId) (fs : FunShapes) :
    List Alt → InferSt → InferSt
  | [], st => st
  | .mk _ b :: rest, st =>
    seedDemandedObjAlts P env demVars f fs rest
      (seedDemandedObjCode P env demVars f fs b st)

private def seedDemandedObjOpt (P : Program) (env : FastRepEnv)
    (demVars : Std.HashSet (FunId × Var)) (f : FunId) (fs : FunShapes) :
    Option Code → InferSt → InferSt
  | none, st => st
  | some c, st => seedDemandedObjCode P env demVars f fs c st

end

mutual

private def inferStepCode (P : Program) (cert : ShapeCert) (env : FastRepEnv)
    (cyclicMuls : Std.HashSet (FunId × Var)) (smallRets : Std.HashSet FunId)
    (f : FunId) (fs : FunShapes) (small : Std.HashSet Var)
    (jps : Std.HashMap JoinId (List Var)) : Code → InferSt → InferSt
  | .bind y r k, st0 =>
    let st := Id.run do
      let mut st := st0
      let yCand := env.isUnboundedNat (fs.var y)
      match r with
      | .arg a =>
        if yCand && argIsBigOrLargeW64 env fs small st f a then st := st.markVar f y
      | .prim op as =>
        if yCand then
          if isNatArithPrim op && !isSmallBoundedNatPrim op as then
            let isSeed := op == .natPow || op == .natShl ||
              (op == .natMul && cyclicMuls.contains (f, y))
            if isSeed || as.any (argIsBigOrLargeW64 env fs small st f) then
              st := st.markVar f y
          else if op == .word .w64 .toNat then
            if as.any (argMayExceedU56 small) then
              st := st.markVar f y
          else if let .word w wop := op then
            if wordOutRep w wop == some .w64 && !small.contains y then
              st := st.markVar f y
      | .call g as =>
        if let some gfd := P.fun? g then
          let gfs := cert.fn g
          for ((gp, _), a) in gfd.params.zip as do
            if env.isUnboundedNat (gfs.var gp) &&
               argIsBigOrLargeW64 env fs small st f a then
              st := st.markVar g gp
        let gRetLargeW64 :=
          env.isW64 (cert.fn g).ret && !smallRets.contains g
        if yCand && (st.rets.contains g || gRetLargeW64) then
          st := st.markVar f y
      | .ctor c as =>
        if let .data d := fs.var y then
          if let some D := env.datasArr[d]? then
            if let some (ci, fl) := dataCtorIdx D c.key then
              for ((a, sh), idx) in (as.zip fl).zipIdx do
                if env.isUnboundedNat sh &&
                   argIsBigOrLargeW64 env fs small st f a then
                  st := st.markField d ci idx
        else if yCand && P.known.natSucc == some c.key &&
                as.any (argIsBigOrLargeW64 env fs small st f) then
          st := st.markVar f y
      | .proj z c idx =>
        if yCand then
          match fs.var z with
          | .data d =>
            if let some D := env.datasArr[d]? then
              if let some (ci, fl) := dataCtorIdx D c then
                let fieldW64 := match fl[idx]? with
                  | some sh => env.isW64 sh
                  | none => false
                if st.fields.contains (d, ci, idx) || fieldW64 then
                  st := st.markVar f y
          | _ =>
            if P.known.natSucc == some c && idx == 0 && st.vars.contains (f, z) then
              st := st.markVar f y
      return st
    inferStepCode P cert env cyclicMuls smallRets f fs small jps k st
  | .jp j ps _ b k, st0 =>
    let jps' := jps.insert j ps
    let st1 := inferStepCode P cert env cyclicMuls smallRets f fs small jps' b st0
    inferStepCode P cert env cyclicMuls smallRets f fs small jps' k st1
  | .jmp j as, st0 =>
    Id.run do
      let mut st := st0
      if let some ps := jps[j]? then
        for (p, a) in ps.zip as do
          if env.isUnboundedNat (fs.var p) &&
             argIsBigOrLargeW64 env fs small st f a then
            st := st.markVar f p
      return st
  | .case _ alts dflt, st0 =>
    inferStepOpt P cert env cyclicMuls smallRets f fs small jps dflt
      (inferStepAlts P cert env cyclicMuls smallRets f fs small jps alts st0)
  | .ret a, st0 =>
    if env.isUnboundedNat fs.ret &&
       argIsBigOrLargeW64 env fs small st0 f a then st0.markRet f else st0
  | .tcall g as, st0 =>
    Id.run do
      let mut st := st0
      if let some gfd := P.fun? g then
        let gfs := cert.fn g
        for ((gp, _), a) in gfd.params.zip as do
          if env.isUnboundedNat (gfs.var gp) &&
             argIsBigOrLargeW64 env fs small st f a then
            st := st.markVar g gp
      let gRetLargeW64 :=
        env.isW64 (cert.fn g).ret && !smallRets.contains g
      if env.isUnboundedNat fs.ret && (st.rets.contains g || gRetLargeW64) then
        st := st.markRet f
      return st
  | .trap, st0 => st0

private def inferStepAlts (P : Program) (cert : ShapeCert) (env : FastRepEnv)
    (cyclicMuls : Std.HashSet (FunId × Var)) (smallRets : Std.HashSet FunId)
    (f : FunId) (fs : FunShapes) (small : Std.HashSet Var)
    (jps : Std.HashMap JoinId (List Var)) : List Alt → InferSt → InferSt
  | [], st => st
  | .mk _ b :: rest, st =>
    inferStepAlts P cert env cyclicMuls smallRets f fs small jps rest
      (inferStepCode P cert env cyclicMuls smallRets f fs small jps b st)

private def inferStepOpt (P : Program) (cert : ShapeCert) (env : FastRepEnv)
    (cyclicMuls : Std.HashSet (FunId × Var)) (smallRets : Std.HashSet FunId)
    (f : FunId) (fs : FunShapes) (small : Std.HashSet Var)
    (jps : Std.HashMap JoinId (List Var)) : Option Code → InferSt → InferSt
  | none, st => st
  | some c, st => inferStepCode P cert env cyclicMuls smallRets f fs small jps c st

end

/-- Other linked intrinsics have placeholder bodies. A field intrinsic retains its body
when field lowering is disabled, its inferred interface is non-scalar, or the modulus is a
parameter. In the last case only calls with a known ambient modulus specialize. Limb promotions
can change the choice of ABI during propagation. -/
def inferBody (env : FastRepEnv) (fieldLower : Bool) (intrinsic : Option String)
    (st : InferSt) (f : FunId) (fd : Fun) (fs : FunShapes) : Bool :=
  match intrinsic with
  | none => true
  | some name =>
    match FieldLower.FieldOp.ofIntrinsicName? name with
    | none => name.startsWith "field."
    | some op =>
      let scalar (sh : Shape) (limbs : Bool) := !limbs && (env.repOf sh).isFieldNat
      let allFields := scalar fs.ret (st.rets.contains f) &&
        fd.params.all fun (p, _) => scalar (fs.var p) (st.vars.contains (f, p))
      !fieldLower || op.dropModulus? allFields fd.params.length != some false

theorem inferBody_eq_false_of_nonField (env : FastRepEnv) (fieldLower : Bool) (name : String)
    (st : InferSt) (f : FunId) (fd : Fun) (fs : FunShapes)
    (h1 : FieldLower.FieldOp.ofIntrinsicName? name = none)
    (h2 : name.startsWith "field." = false) :
    inferBody env fieldLower (some name) st f fd fs = false := by
  simp [inferBody, h1, h2]

private def isNonFieldIntrinsic (sched : CircuitSchedule) (f : FunId) : Bool :=
  match (sched.forFun f).intrinsic with
  | some name => FieldLower.FieldOp.ofIntrinsicName? name == none && !name.startsWith "field."
  | none => false

mutual

private def collectCalleesCode : Code → Std.HashSet FunId → Std.HashSet FunId
  | .bind _ (.call callee _) k, s => collectCalleesCode k (s.insert callee)
  | .bind _ _ k, s => collectCalleesCode k s
  | .jp _ _ _ b k, s => collectCalleesCode k (collectCalleesCode b s)
  | .jmp _ _, s => s
  | .case _ alts dflt, s => collectCalleesOpt dflt (collectCalleesAlts alts s)
  | .ret _, s => s
  | .tcall callee _, s => s.insert callee
  | .trap, s => s

private def collectCalleesAlts : List Alt → Std.HashSet FunId → Std.HashSet FunId
  | [], s => s
  | .mk _ b :: rest, s => collectCalleesAlts rest (collectCalleesCode b s)

private def collectCalleesOpt : Option Code → Std.HashSet FunId → Std.HashSet FunId
  | none, s => s
  | some c, s => collectCalleesCode c s

end

/-- Functions reachable from program roots without descending into bodies of non-field intrinsics
(which are replaced by linked chips after lowering). When `P.exports` is empty (as in
`functionsOnly` / structured-entry lowering), seeds reachability from functions not reachable
from any non-field intrinsic body. Returns `none` when no non-field intrinsic is scheduled or
no roots are found. -/
private def liveFunsExcludingIntrinsics? (P : Program) (sched : CircuitSchedule) :
    Option (Std.HashSet FunId) :=
  let funs := P.funList
  if !funs.any (fun (f, _) => isNonFieldIntrinsic sched f) then
    none
  else
    let roots : List FunId :=
      if !P.exports.isEmpty then
        P.exports
      else
        Id.run do
          let mut intrReach : Std.HashSet FunId := {}
          let mut iwork : List FunId := []
          for (f, fd) in funs do
            if isNonFieldIntrinsic sched f then
              for g in collectCalleesCode fd.body {} do
                if !intrReach.contains g then
                  intrReach := intrReach.insert g
                  iwork := g :: iwork
          for _ in [0:funs.length + P.size + iwork.length + 1] do
            match iwork with
            | [] => break
            | f :: rest =>
              iwork := rest
              if let some fd := P.fun? f then
                for g in collectCalleesCode fd.body {} do
                  if !intrReach.contains g then
                    intrReach := intrReach.insert g
                    iwork := g :: iwork
          return funs.filterMap fun (f, _) =>
            if !intrReach.contains f then some f else none
    if roots.isEmpty then
      none
    else
      some <| Id.run do
        let mut seen : Std.HashSet FunId := {}
        let mut work : List FunId := []
        for f in roots do
          if !seen.contains f then
            seen := seen.insert f
            work := f :: work
        for _ in [0:funs.length + P.size + roots.length + 1] do
          match work with
          | [] => break
          | f :: rest =>
            work := rest
            if isNonFieldIntrinsic sched f then continue
            if let some fd := P.fun? f then
              let callees := collectCalleesCode fd.body {}
              for g in callees do
                if !seen.contains g then
                  seen := seen.insert g
                  work := g :: work
        return seen

private structure WorkInferSt where
  vars : Std.HashSet (FunId × Var) := {}
  rets : Std.HashSet FunId := {}
  fields : Std.HashSet (Nat × Nat × Nat) := {}
  dirtyVars : List FunId := []
  dirtyRets : List FunId := []
  dirtyFields : List (Nat × Nat × Nat) := []

private def WorkInferSt.markVar (st : WorkInferSt) (f : FunId) (x : Var) : WorkInferSt :=
  if st.vars.contains (f, x) then st
  else { st with vars := st.vars.insert (f, x), dirtyVars := f :: st.dirtyVars }

private def WorkInferSt.markRet (st : WorkInferSt) (f : FunId) : WorkInferSt :=
  if st.rets.contains f then st
  else { st with rets := st.rets.insert f, dirtyRets := f :: st.dirtyRets }

private def WorkInferSt.markField (st : WorkInferSt) (d ci fi : Nat) : WorkInferSt :=
  if st.fields.contains (d, ci, fi) then st
  else { st with fields := st.fields.insert (d, ci, fi), dirtyFields := (d, ci, fi) :: st.dirtyFields }

private def WorkInferSt.toInferSt (st : WorkInferSt) : InferSt :=
  { vars := st.vars, rets := st.rets, fields := st.fields, changed := false }

private def workArgIsBigOrLargeW64 (env : FastRepEnv) (fs : FunShapes)
    (small : Std.HashSet Var) (st : WorkInferSt) (f : FunId) (a : Arg) : Bool :=
  (match a with
   | .var z => st.vars.contains (f, z)
   | .lit (.nat n) => decide (n ≥ natLimit)
   | _ => false) || argIsLargeW64 env fs small a

private structure WorkDemandSt where
  vars : Std.HashSet (FunId × Var) := {}
  rets : Std.HashSet FunId := {}
  dirtyVars : List FunId := []
  dirtyRets : List FunId := []

private def WorkDemandSt.markVar (st : WorkDemandSt) (f : FunId) (x : Var) : WorkDemandSt :=
  if st.vars.contains (f, x) then st
  else { st with vars := st.vars.insert (f, x), dirtyVars := f :: st.dirtyVars }

private def WorkDemandSt.markRet (st : WorkDemandSt) (f : FunId) : WorkDemandSt :=
  if st.rets.contains f then st
  else { st with rets := st.rets.insert f, dirtyRets := f :: st.dirtyRets }

mutual

private def collectProjFieldsCode (env : FastRepEnv) (fs : FunShapes) :
    Code → Std.HashSet (Nat × Nat × Nat) → Std.HashSet (Nat × Nat × Nat)
  | .bind _ (.proj z c idx) k, s =>
    let s1 :=
      match fs.var z with
      | .data d =>
        match env.datasArr[d]? with
        | some D =>
          match dataCtorIdx D c with
          | some (ci, _) => s.insert (d, ci, idx)
          | none => s
        | none => s
      | _ => s
    collectProjFieldsCode env fs k s1
  | .bind _ _ k, s => collectProjFieldsCode env fs k s
  | .jp _ _ _ b k, s => collectProjFieldsCode env fs k (collectProjFieldsCode env fs b s)
  | .jmp _ _, s => s
  | .case _ alts dflt, s => collectProjFieldsOpt env fs dflt (collectProjFieldsAlts env fs alts s)
  | .ret _, s => s
  | .tcall _ _, s => s
  | .trap, s => s

private def collectProjFieldsAlts (env : FastRepEnv) (fs : FunShapes) :
    List Alt → Std.HashSet (Nat × Nat × Nat) → Std.HashSet (Nat × Nat × Nat)
  | [], s => s
  | .mk _ b :: rest, s => collectProjFieldsAlts env fs rest (collectProjFieldsCode env fs b s)

private def collectProjFieldsOpt (env : FastRepEnv) (fs : FunShapes) :
    Option Code → Std.HashSet (Nat × Nat × Nat) → Std.HashSet (Nat × Nat × Nat)
  | none, s => s
  | some c, s => collectProjFieldsCode env fs c s

end

mutual

private def inferStepWorkCode (P : Program) (funArr : Array (Option Fun)) (fsArr : Array FunShapes)
    (env : FastRepEnv) (cyclicMuls : Std.HashSet (FunId × Var)) (smallRets : Std.HashSet FunId)
    (f : FunId) (fs : FunShapes) (small : Std.HashSet Var)
    (jps : Std.HashMap JoinId (List Var)) : Code → WorkInferSt → WorkInferSt
  | .bind y r k, st0 =>
    let st := Id.run do
      let mut st := st0
      let yCand := env.isUnboundedNat (fs.var y)
      match r with
      | .arg a =>
        if yCand && workArgIsBigOrLargeW64 env fs small st f a then st := st.markVar f y
      | .prim op as =>
        if yCand then
          if isNatArithPrim op && !isSmallBoundedNatPrim op as then
            let isSeed := op == .natPow || op == .natShl ||
              (op == .natMul && cyclicMuls.contains (f, y))
            if isSeed || as.any (workArgIsBigOrLargeW64 env fs small st f) then
              st := st.markVar f y
          else if op == .word .w64 .toNat then
            if as.any (argMayExceedU56 small) then
              st := st.markVar f y
          else if let .word w wop := op then
            if wordOutRep w wop == some .w64 && !small.contains y then
              st := st.markVar f y
      | .call g as =>
        let gfs := fsArr.getD g default
        if let some gfd := funArr.getD g none then
          for ((gp, _), a) in gfd.params.zip as do
            if env.isUnboundedNat (gfs.var gp) &&
               workArgIsBigOrLargeW64 env fs small st f a then
              st := st.markVar g gp
        let gRetLargeW64 :=
          env.isW64 gfs.ret && !smallRets.contains g
        if yCand && (st.rets.contains g || gRetLargeW64) then
          st := st.markVar f y
      | .ctor c as =>
        if let .data d := fs.var y then
          if let some D := env.datasArr[d]? then
            if let some (ci, fl) := dataCtorIdx D c.key then
              for ((a, sh), idx) in (as.zip fl).zipIdx do
                if env.isUnboundedNat sh &&
                   workArgIsBigOrLargeW64 env fs small st f a then
                  st := st.markField d ci idx
        else if yCand && P.known.natSucc == some c.key &&
                as.any (workArgIsBigOrLargeW64 env fs small st f) then
          st := st.markVar f y
      | .proj z c idx =>
        if yCand then
          match fs.var z with
          | .data d =>
            if let some D := env.datasArr[d]? then
              if let some (ci, fl) := dataCtorIdx D c then
                let fieldW64 := match fl[idx]? with
                  | some sh => env.isW64 sh
                  | none => false
                if st.fields.contains (d, ci, idx) || fieldW64 then
                  st := st.markVar f y
          | _ =>
            if P.known.natSucc == some c && idx == 0 && st.vars.contains (f, z) then
              st := st.markVar f y
      return st
    inferStepWorkCode P funArr fsArr env cyclicMuls smallRets f fs small jps k st
  | .jp j ps _ b k, st0 =>
    let jps' := jps.insert j ps
    let st1 := inferStepWorkCode P funArr fsArr env cyclicMuls smallRets f fs small jps' b st0
    inferStepWorkCode P funArr fsArr env cyclicMuls smallRets f fs small jps' k st1
  | .jmp j as, st0 =>
    Id.run do
      let mut st := st0
      if let some ps := jps[j]? then
        for (p, a) in ps.zip as do
          if env.isUnboundedNat (fs.var p) &&
             workArgIsBigOrLargeW64 env fs small st f a then
            st := st.markVar f p
      return st
  | .case _ alts dflt, st0 =>
    inferStepWorkOpt P funArr fsArr env cyclicMuls smallRets f fs small jps dflt
      (inferStepWorkAlts P funArr fsArr env cyclicMuls smallRets f fs small jps alts st0)
  | .ret a, st0 =>
    if env.isUnboundedNat fs.ret &&
       workArgIsBigOrLargeW64 env fs small st0 f a then st0.markRet f else st0
  | .tcall g as, st0 =>
    Id.run do
      let mut st := st0
      let gfs := fsArr.getD g default
      if let some gfd := funArr.getD g none then
        for ((gp, _), a) in gfd.params.zip as do
          if env.isUnboundedNat (gfs.var gp) &&
             workArgIsBigOrLargeW64 env fs small st f a then
            st := st.markVar g gp
      let gRetLargeW64 :=
        env.isW64 gfs.ret && !smallRets.contains g
      if env.isUnboundedNat fs.ret && (st.rets.contains g || gRetLargeW64) then
        st := st.markRet f
      return st
  | .trap, st0 => st0

private def inferStepWorkAlts (P : Program) (funArr : Array (Option Fun)) (fsArr : Array FunShapes)
    (env : FastRepEnv) (cyclicMuls : Std.HashSet (FunId × Var)) (smallRets : Std.HashSet FunId)
    (f : FunId) (fs : FunShapes) (small : Std.HashSet Var)
    (jps : Std.HashMap JoinId (List Var)) : List Alt → WorkInferSt → WorkInferSt
  | [], st => st
  | .mk _ b :: rest, st =>
    inferStepWorkAlts P funArr fsArr env cyclicMuls smallRets f fs small jps rest
      (inferStepWorkCode P funArr fsArr env cyclicMuls smallRets f fs small jps b st)

private def inferStepWorkOpt (P : Program) (funArr : Array (Option Fun)) (fsArr : Array FunShapes)
    (env : FastRepEnv) (cyclicMuls : Std.HashSet (FunId × Var)) (smallRets : Std.HashSet FunId)
    (f : FunId) (fs : FunShapes) (small : Std.HashSet Var)
    (jps : Std.HashMap JoinId (List Var)) : Option Code → WorkInferSt → WorkInferSt
  | none, st => st
  | some c, st => inferStepWorkCode P funArr fsArr env cyclicMuls smallRets f fs small jps c st

end

mutual

private def demandStepWorkCode (funArr : Array (Option Fun)) (fsArr : Array FunShapes)
    (env : FastRepEnv) (bigFields : Std.HashSet (Nat × Nat × Nat)) (f : FunId) (fs : FunShapes)
    (jps : Std.HashMap JoinId (List Var)) : Code → WorkDemandSt → WorkDemandSt
  | .bind y r k, st0 =>
    let st1 := demandStepWorkCode funArr fsArr env bigFields f fs jps k st0
    Id.run do
      let mut st := st1
      let yDem := st.vars.contains (f, y)
      match r with
      | .arg (.var x) =>
        if (yDem || env.isObj (fs.var y)) && env.isUnboundedNat (fs.var x) then
          st := st.markVar f x
      | .prim op args =>
        if yDem && isNatArithPrim op then
          for arg in args do
            if let .var x := arg then
              if env.isUnboundedNat (fs.var x) then
                st := st.markVar f x
      | .ctor c as =>
        if let .data d := fs.var y then
          if let some D := env.datasArr[d]? then
            if let some (ci, fl) := dataCtorIdx D c.key then
              for ((a, sh), idx) in (as.zip fl).zipIdx do
                if bigFields.contains (d, ci, idx) || env.isObj sh then
                  if let .var x := a then
                    if env.isUnboundedNat (fs.var x) then
                      st := st.markVar f x
        else if env.isObj (fs.var y) then
          for a in as do
            if let .var x := a then
              if env.isUnboundedNat (fs.var x) then
                st := st.markVar f x
      | .call g as =>
        let gfs := fsArr.getD g default
        if (yDem || env.isObj (fs.var y)) && env.isUnboundedNat gfs.ret then
          st := st.markRet g
        if let some gfd := funArr.getD g none then
          for ((gp, _), a) in gfd.params.zip as do
            if st.vars.contains (g, gp) || env.isObj (gfs.var gp) then
              if let .var x := a then
                if env.isUnboundedNat (fs.var x) then
                  st := st.markVar f x
      | _ => ()
      return st
  | .jp j ps _ b k, st0 =>
    let jps' := jps.insert j ps
    let st1 := demandStepWorkCode funArr fsArr env bigFields f fs jps' k st0
    demandStepWorkCode funArr fsArr env bigFields f fs jps' b st1
  | .jmp j as, st0 =>
    Id.run do
      let mut st := st0
      if let some ps := jps[j]? then
        for (p, a) in ps.zip as do
          if st.vars.contains (f, p) || env.isObj (fs.var p) then
            if let .var x := a then
              if env.isUnboundedNat (fs.var x) then
                st := st.markVar f x
      return st
  | .case _ alts dflt, st0 =>
    demandStepWorkOpt funArr fsArr env bigFields f fs jps dflt
      (demandStepWorkAlts funArr fsArr env bigFields f fs jps alts st0)
  | .ret (.var x), st0 =>
    if (st0.rets.contains f || env.isObj fs.ret) && env.isUnboundedNat (fs.var x) then
      st0.markVar f x
    else st0
  | .tcall g as, st0 =>
    Id.run do
      let mut st := st0
      let gfs := fsArr.getD g default
      if (st.rets.contains f || env.isObj fs.ret) && env.isUnboundedNat gfs.ret then
        st := st.markRet g
      if let some gfd := funArr.getD g none then
        for ((gp, _), a) in gfd.params.zip as do
          if st.vars.contains (g, gp) || env.isObj (gfs.var gp) then
            if let .var x := a then
              if env.isUnboundedNat (fs.var x) then
                st := st.markVar f x
      return st
  | _, st0 => st0

private def demandStepWorkAlts (funArr : Array (Option Fun)) (fsArr : Array FunShapes)
    (env : FastRepEnv) (bigFields : Std.HashSet (Nat × Nat × Nat)) (f : FunId) (fs : FunShapes)
    (jps : Std.HashMap JoinId (List Var)) : List Alt → WorkDemandSt → WorkDemandSt
  | [], st => st
  | .mk _ b :: rest, st =>
    demandStepWorkAlts funArr fsArr env bigFields f fs jps rest
      (demandStepWorkCode funArr fsArr env bigFields f fs jps b st)

private def demandStepWorkOpt (funArr : Array (Option Fun)) (fsArr : Array FunShapes)
    (env : FastRepEnv) (bigFields : Std.HashSet (Nat × Nat × Nat)) (f : FunId) (fs : FunShapes)
    (jps : Std.HashMap JoinId (List Var)) : Option Code → WorkDemandSt → WorkDemandSt
  | none, st => st
  | some c, st => demandStepWorkCode funArr fsArr env bigFields f fs jps c st

end

mutual

private def seedDemandedObjWorkCode (P : Program) (env : FastRepEnv)
    (demVars : Std.HashSet (FunId × Var)) (f : FunId) (fs : FunShapes) :
    Code → WorkInferSt → WorkInferSt
  | .bind y r k, st0 =>
    let st :=
      if demVars.contains (f, y) && env.isUnboundedNat (fs.var y) then
        let upgrade : Bool := match r with
          | .prim op as =>
            isNatArithPrim op && !isSmallBoundedNatPrim op as && as.any (argIsObj env fs)
          | .ctor c as =>
            P.known.natSucc == some c.key && as.any (argIsObj env fs)
          | .arg a => argIsObj env fs a
          | .proj z _ _ => env.isObj (fs.var z)
          | _ => false
        if upgrade then st0.markVar f y else st0
      else st0
    seedDemandedObjWorkCode P env demVars f fs k st
  | .jp _ _ _ b k, st0 =>
    seedDemandedObjWorkCode P env demVars f fs k
      (seedDemandedObjWorkCode P env demVars f fs b st0)
  | .case _ alts dflt, st0 =>
    seedDemandedObjWorkOpt P env demVars f fs dflt
      (seedDemandedObjWorkAlts P env demVars f fs alts st0)
  | _, st0 => st0

private def seedDemandedObjWorkAlts (P : Program) (env : FastRepEnv)
    (demVars : Std.HashSet (FunId × Var)) (f : FunId) (fs : FunShapes) :
    List Alt → WorkInferSt → WorkInferSt
  | [], st => st
  | .mk _ b :: rest, st =>
    seedDemandedObjWorkAlts P env demVars f fs rest
      (seedDemandedObjWorkCode P env demVars f fs b st)

private def seedDemandedObjWorkOpt (P : Program) (env : FastRepEnv)
    (demVars : Std.HashSet (FunId × Var)) (f : FunId) (fs : FunShapes) :
    Option Code → WorkInferSt → WorkInferSt
  | none, st => st
  | some c, st => seedDemandedObjWorkCode P env demVars f fs c st

end

private def inferBigNatPlanWorklist (P : Program) (cert : ShapeCert)
    (sched : CircuitSchedule) (env : FastRepEnv) (fieldLower : Bool)
    (cyclicMuls : Std.HashSet (FunId × Var)) (smallRets : Std.HashSet FunId)
    (smallByFun : Std.HashMap FunId (Std.HashSet Var)) (st0 : InferSt)
    (live? : Option (Std.HashSet FunId)) : BigNatPlan := Id.run do
  let functions := P.funList
  let nFuns := functions.foldl (fun m (f, _) => max m (f + 1)) P.size
  let byFunMap : Std.HashMap FunId IxCC.AiurBackend.Schedule.FnSchedule :=
    sched.byFun.foldl (init := {}) fun m (fid, fs) =>
      if m.contains fid then m else m.insert fid fs
  let isLive (f : FunId) : Bool :=
    match live? with
    | none => true
    | some live => live.contains f
  let mut funArr : Array (Option Fun) := Array.replicate nFuns none
  let mut fsArr : Array FunShapes := Array.replicate nFuns default
  let mut intrArr : Array (Option String) := Array.replicate nFuns none
  let mut liveArr : Array Bool := Array.replicate nFuns false
  let mut smallArr : Array (Std.HashSet Var) := Array.replicate nFuns {}
  let mut liveFunsRev : List FunId := []
  for (f, fd) in functions do
    funArr := funArr.setIfInBounds f (some fd)
    fsArr := fsArr.setIfInBounds f (cert.fn f)
    intrArr := intrArr.setIfInBounds f ((byFunMap[f]?).bind (·.intrinsic))
    let lv := isLive f
    liveArr := liveArr.setIfInBounds f lv
    smallArr := smallArr.setIfInBounds f (smallByFun.getD f {})
    if lv then
      liveFunsRev := f :: liveFunsRev
  let liveFuns := liveFunsRev.reverse
  let mut callersOf : Array (Array FunId) := Array.replicate nFuns #[]
  let mut projUsersOf : Std.HashMap (Nat × Nat × Nat) (Array FunId) := {}
  for f in liveFuns do
    if let some fd := funArr.getD f none then
      for g in collectCalleesCode fd.body {} do
        if g < nFuns then
          callersOf := callersOf.set! g ((callersOf[g]!).push f)
      let fs := fsArr.getD f default
      for pf in collectProjFieldsCode env fs fd.body {} do
        projUsersOf := projUsersOf.insert pf ((projUsersOf.getD pf #[]).push f)
  let bound := functions.foldl (fun n (f, _) => n + (fsArr.getD f default).vars.size + 1) 1 +
    cert.datas.foldl (fun n data => data.ctors.foldl (fun m c => m + c.2.length) n) 0
  let stepCap := bound * (liveFuns.length + 1)
  let mut st : WorkInferSt := { vars := st0.vars, rets := st0.rets, fields := st0.fields }
  let mut initFwd := liveFuns
  for _ in [0:bound] do
    let mut work : List FunId := []
    let mut inWork : Array Bool := Array.replicate nFuns false
    for f in initFwd do
      if f < nFuns && liveArr.getD f false && !inWork[f]! then
        inWork := inWork.set! f true
        work := f :: work
    work := work.reverse
    for _ in [0:stepCap] do
      match work with
      | [] => break
      | f :: rest =>
        work := rest
        if f < nFuns then
          inWork := inWork.set! f false
          if let some fd := funArr.getD f none then
            let fs := fsArr.getD f default
            if inferBody env fieldLower (intrArr.getD f none) st.toInferSt f fd fs then
              st := inferStepWorkCode P funArr fsArr env cyclicMuls smallRets f fs
                (smallArr.getD f {}) {} fd.body st
              if !st.dirtyVars.isEmpty || !st.dirtyRets.isEmpty || !st.dirtyFields.isEmpty then
                for g in st.dirtyVars do
                  if g < nFuns && liveArr.getD g false && !inWork[g]! then
                    inWork := inWork.set! g true
                    work := g :: work
                for g in st.dirtyRets do
                  if g < nFuns then
                    if liveArr.getD g false && !inWork[g]! then
                      inWork := inWork.set! g true
                      work := g :: work
                    for c in callersOf[g]! do
                      if c < nFuns && liveArr.getD c false && !inWork[c]! then
                        inWork := inWork.set! c true
                        work := c :: work
                for pf in st.dirtyFields do
                  for u in projUsersOf.getD pf #[] do
                    if u < nFuns && liveArr.getD u false && !inWork[u]! then
                      inWork := inWork.set! u true
                      work := u :: work
                st := { st with dirtyVars := [], dirtyRets := [], dirtyFields := [] }
    if st.vars.isEmpty && st.rets.isEmpty && st.fields.isEmpty then break
    let mut dem : WorkDemandSt := { vars := st.vars, rets := st.rets }
    let mut dwork : List FunId := liveFuns
    let mut inDWork : Array Bool := Array.replicate nFuns false
    for f in liveFuns do
      if f < nFuns then
        inDWork := inDWork.set! f true
    for _ in [0:stepCap] do
      match dwork with
      | [] => break
      | f :: rest =>
        dwork := rest
        if f < nFuns then
          inDWork := inDWork.set! f false
          if let some fd := funArr.getD f none then
            let fs := fsArr.getD f default
            if inferBody env fieldLower (intrArr.getD f none) st.toInferSt f fd fs then
              dem := demandStepWorkCode funArr fsArr env st.fields f fs {} fd.body dem
              if !dem.dirtyVars.isEmpty || !dem.dirtyRets.isEmpty then
                for g in dem.dirtyVars do
                  if g < nFuns then
                    if liveArr.getD g false && !inDWork[g]! then
                      inDWork := inDWork.set! g true
                      dwork := g :: dwork
                    for c in callersOf[g]! do
                      if c < nFuns && liveArr.getD c false && !inDWork[c]! then
                        inDWork := inDWork.set! c true
                        dwork := c :: dwork
                for g in dem.dirtyRets do
                  if g < nFuns && liveArr.getD g false && !inDWork[g]! then
                    inDWork := inDWork.set! g true
                    dwork := g :: dwork
                dem := { dem with dirtyVars := [], dirtyRets := [] }
    st := { st with dirtyVars := [], dirtyRets := [], dirtyFields := [] }
    for f in liveFuns do
      if let some fd := funArr.getD f none then
        let fs := fsArr.getD f default
        if inferBody env fieldLower (intrArr.getD f none) st.toInferSt f fd fs then
          st := seedDemandedObjWorkCode P env dem.vars f fs fd.body st
    if st.dirtyVars.isEmpty then break
    initFwd := st.dirtyVars
    st := { st with dirtyVars := [] }
  return { bigVars := st.vars, bigRets := st.rets, bigDataFields := st.fields }


/-- Infer the minimal forward-closed `BigNatPlan` using a prebuilt `FastRepEnv`. -/
def inferBigNatPlanFast (P : Program) (cert : ShapeCert)
    (sched : CircuitSchedule := {}) (env : FastRepEnv) (fieldLower : Bool := true) : BigNatPlan := Id.run do
  let cyclicMuls := cyclicNatMulSites P
  let mut smallRets : Std.HashSet FunId := {}
  for (f, fd) in P.funList do
    let fs := cert.fn f
    if env.isW64 fs.ret then
      let s0 := collectSmallW64Code env {} fs fd.body {}
      if allRetsSmallW64 s0.small fd.body then
        smallRets := smallRets.insert f
  let mut smallByFun : Std.HashMap FunId (Std.HashSet Var) := {}
  for (f, fd) in P.funList do
    let s1 := collectSmallW64Code env smallRets (cert.fn f) fd.body {}
    smallByFun := smallByFun.insert f s1.small
  let mut st : InferSt := {}
  -- Seed explicit `@[circuit_repr(limbs ...)]` directives.
  for (f, fd) in P.funList do
    match (sched.forFun f).repr with
    | some (.limbs _ _) =>
      let fs := cert.fn f
      for (p, _) in fd.params do
        if env.isUnboundedNat (fs.var p) then
          st := st.markVar f p
      if env.isUnboundedNat fs.ret then
        st := st.markRet f
    | _ => ()
  -- Seed multi-limb `ixvm.prim.*` intrinsics whose bodies are skipped below so their
  -- arbitrary-precision `Nat` / `Int` slots stay `BigNat::Limbs` instead of trapping on `to_field`.
  let markDataNatFields (s0 : InferSt) (sh : Shape) : InferSt :=
    match sh with
    | .data d =>
      match env.datasArr[d]? with
      | some D => Id.run do
        let mut s := s0
        for ((_, fl), ci) in D.ctors.zipIdx do
          for (fsh, fi) in fl.zipIdx do
            if env.isUnboundedNat fsh then
              s := s.markField d ci fi
        return s
      | none => s0
    | _ => s0
  let functions := P.funList
  let live? := liveFunsExcludingIntrinsics? P sched
  let isLive (f : FunId) : Bool :=
    match live? with
    | none => true
    | some live => live.contains f
  for (f, fd) in functions do
    if isLive f then
      match (sched.forFun f).intrinsic with
      | some intr =>
        let fs := cert.fn f
        let isMultiLimbNatRet :=
          intr == "ixvm.prim.int_nat_abs" || intr == "ixvm.prim.bitvec_to_nat" ||
          (intr.startsWith "ixvm.prim.nat_" &&
            intr != "ixvm.prim.nat_beq" && intr != "ixvm.prim.nat_ble" &&
            intr != "ixvm.prim.nat_blt" && intr != "ixvm.prim.nat_div_mod")
        let isMultiLimbInt := intr.startsWith "ixvm.prim.int_"
        let isMultiLimbNatParam :=
          intr.startsWith "ixvm.prim.nat_" || intr.startsWith "ixvm.prim.bitvec_" ||
          intr == "ixvm.prim.int_bdiv" || intr == "ixvm.prim.int_bmod" || intr == "ixvm.prim.int_pow"
        if isMultiLimbNatParam then
          for (p, _) in fd.params do
            if env.isUnboundedNat (fs.var p) then
              st := st.markVar f p
        if isMultiLimbNatRet && env.isUnboundedNat fs.ret then
          st := st.markRet f
        if intr == "ixvm.prim.nat_div_mod" || isMultiLimbInt then
          st := markDataNatFields st fs.ret
          for (p, _) in fd.params do
            st := markDataNatFields st (fs.var p)
      | none => ()
  if functions.length > 16 then
    return inferBigNatPlanWorklist P cert sched env fieldLower cyclicMuls smallRets smallByFun st live?
  -- Each changing pass adds a variable, function result, or data field; this bound
  -- allows any call-chain length while unchanged passes finish immediately.
  let bound := functions.foldl (fun n (f, _) => n + (cert.fn f).vars.size + 1) 1 +
    cert.datas.foldl (fun n data => data.ctors.foldl (fun m c => m + c.2.length) n) 0
  for _ in [0:bound] do
    for _ in [0:bound] do
      st := {st with changed := false}
      for (f, fd) in functions do
        let fs := cert.fn f
        if inferBody env fieldLower (sched.forFun f).intrinsic st f fd fs && isLive f then
          st := inferStepCode P cert env cyclicMuls smallRets f fs (smallByFun.getD f {}) {} fd.body st
      if !st.changed then break
    if st.vars.isEmpty && st.rets.isEmpty && st.fields.isEmpty then break
    let mut dem : DemandSt := {vars := st.vars, rets := st.rets}
    for _ in [0:bound] do
      dem := {dem with changed := false}
      for (f, fd) in functions do
        let fs := cert.fn f
        if inferBody env fieldLower (sched.forFun f).intrinsic st f fd fs && isLive f then
          dem := demandStepCode P cert env st.fields f fs {} fd.body dem
      if !dem.changed then break
    st := {st with changed := false}
    for (f, fd) in functions do
      let fs := cert.fn f
      if inferBody env fieldLower (sched.forFun f).intrinsic st f fd fs && isLive f then
        st := seedDemandedObjCode P env dem.vars f fs fd.body st
    if !st.changed then break
  return { bigVars := st.vars, bigRets := st.rets, bigDataFields := st.fields }

/-- Infer the minimal forward-closed `BigNatPlan` for `(P, cert, feat, sched)`. -/
def inferBigNatPlan (P : Program) (cert : ShapeCert) (feat : Features)
    (sched : CircuitSchedule := {}) (fieldLower : Bool := true) : BigNatPlan :=
  inferBigNatPlanFast P cert sched (buildFastRepEnv P cert feat) fieldLower

/-! ### Sound Inference (`inferBigNatPlanAll`, `inferBigNatPlanSound`) (`S4-02`) -/

private def addAllBigArgVars (env : FastRepEnv) (f : FunId) (fs : FunShapes)
    (a : Arg) (s : Std.HashSet (FunId × Var)) : Std.HashSet (FunId × Var) :=
  match a with
  | .var x => if env.isUnboundedNat (fs.var x) then s.insert (f, x) else s
  | _ => s

private def addAllBigArgsVars (env : FastRepEnv) (f : FunId) (fs : FunShapes)
    (as : List Arg) (s : Std.HashSet (FunId × Var)) : Std.HashSet (FunId × Var) :=
  as.foldl (fun acc a => addAllBigArgVars env f fs a acc) s

mutual

private def collectAllBigVarsCode (env : FastRepEnv) (f : FunId) (fs : FunShapes) :
    Code → Std.HashSet (FunId × Var) → Std.HashSet (FunId × Var)
  | .bind y r k, s0 =>
    let s1 := if env.isUnboundedNat (fs.var y) then s0.insert (f, y) else s0
    let s2 := match r with
      | .arg a => addAllBigArgVars env f fs a s1
      | .ctor _ as | .prim _ as | .call _ as => addAllBigArgsVars env f fs as s1
      | .proj z _ _ => addAllBigArgVars env f fs (.var z) s1
    collectAllBigVarsCode env f fs k s2
  | .jp _ ps _ b k, s0 =>
    let s1 := ps.foldl (fun acc p =>
      if env.isUnboundedNat (fs.var p) then acc.insert (f, p) else acc) s0
    let s2 := collectAllBigVarsCode env f fs b s1
    collectAllBigVarsCode env f fs k s2
  | .jmp _ as, s0 => addAllBigArgsVars env f fs as s0
  | .case x alts d, s0 =>
    let s1 := addAllBigArgVars env f fs (.var x) s0
    collectAllBigVarsOpt env f fs d (collectAllBigVarsAlts env f fs alts s1)
  | .ret a, s0 => addAllBigArgVars env f fs a s0
  | .tcall _ as, s0 => addAllBigArgsVars env f fs as s0
  | .trap, s0 => s0

private def collectAllBigVarsAlts (env : FastRepEnv) (f : FunId) (fs : FunShapes) :
    List Alt → Std.HashSet (FunId × Var) → Std.HashSet (FunId × Var)
  | [], s => s
  | .mk _ b :: rest, s =>
    collectAllBigVarsAlts env f fs rest (collectAllBigVarsCode env f fs b s)

private def collectAllBigVarsOpt (env : FastRepEnv) (f : FunId) (fs : FunShapes) :
    Option Code → Std.HashSet (FunId × Var) → Std.HashSet (FunId × Var)
  | none, s => s
  | some c, s => collectAllBigVarsCode env f fs c s

end

/-- `--all-bignat` plan: upgrades EVERY unbounded `Shape.nat` slot (all function parameters,
locals, join-point parameters, return slots, and valid data constructor fields) to `.bigNat`. -/
def inferBigNatPlanAll (P : Program) (cert : ShapeCert) : BigNatPlan := Id.run do
  let feat := scanFeatures P
  let env := buildFastRepEnv P cert feat
  let mut bigVars : Std.HashSet (FunId × Var) := {}
  let mut bigRets : Std.HashSet FunId := {}
  let mut bigDataFields : Std.HashSet (Nat × Nat × Nat) := {}
  for (f, fd) in P.funList do
    let fs := cert.fn f
    for (p, _) in fd.params do
      if env.isUnboundedNat (fs.var p) then
        bigVars := bigVars.insert (f, p)
    bigVars := collectAllBigVarsCode env f fs fd.body bigVars
    if env.isUnboundedNat fs.ret then
      bigRets := bigRets.insert f
  for (D, d) in cert.datas.zipIdx do
    if env.validDataArr.getD d false then
      for ((_, fl), ci) in D.ctors.zipIdx do
        for (sh, fi) in fl.zipIdx do
          if env.isUnboundedNat sh then
            bigDataFields := bigDataFields.insert (d, ci, fi)
  return { bigVars, bigRets, bigDataFields }

private def soundArgBound? (env : FastRepEnv) (fs : FunShapes)
    (st : InferSt) (f : FunId) : Arg → Option Nat
  | .var z =>
    if st.vars.contains (f, z) then none
    else match env.repOf (fs.var z) with
      | .nat b => some (min b natLimit)
      | .w8 => some 256
      | .w16 => some 65536
      | _ => none
  | .lit (.nat n) => if n < natLimit then some (n + 1) else none
  | _ => none

private def soundArgTainted (env : FastRepEnv) (fs : FunShapes)
    (st : InferSt) (f : FunId) : Arg → Bool
  | .var z => st.vars.contains (f, z) || env.isW64 (fs.var z) || env.isObj (fs.var z)
  | .lit (.nat n) => decide (n ≥ natLimit)
  | _ => false

mutual

private def inferSoundStepCode (P : Program) (cert : ShapeCert) (env : FastRepEnv)
    (f : FunId) (fs : FunShapes) (jps : Std.HashMap JoinId (List Var)) :
    Code → InferSt → InferSt
  | .bind y r k, st0 =>
    let st := Id.run do
      let mut st := st0
      let yCand := env.isUnboundedNat (fs.var y)
      match r with
      | .arg a =>
        if yCand && soundArgTainted env fs st f a then
          st := st.markVar f y
      | .prim op as =>
        if yCand then
          match op, as with
          | .natAdd, [a, b] =>
            let safe :=
              !soundArgTainted env fs st f a && !soundArgTainted env fs st f b &&
              match soundArgBound? env fs st f a, soundArgBound? env fs st f b with
              | some ba, some bb =>
                ba + bb ≤ natLimit || TypedLower.isLitNat 0 a || TypedLower.isLitNat 0 b
              | _, _ => false
            if !safe then st := st.markVar f y
          | .natMul, [a, b] =>
            let safe :=
              !soundArgTainted env fs st f a && !soundArgTainted env fs st f b &&
              match soundArgBound? env fs st f a, soundArgBound? env fs st f b with
              | some ba, some bb =>
                ba * bb ≤ natLimit ||
                TypedLower.isLitNat 0 a || TypedLower.isLitNat 0 b ||
                TypedLower.isLitNat 1 a || TypedLower.isLitNat 1 b
              | _, _ => false
            if !safe then st := st.markVar f y
          | .natPow, [a, b] =>
            let safe :=
              !soundArgTainted env fs st f a && !soundArgTainted env fs st f b &&
              (TypedLower.isLitNat 0 b || TypedLower.isLitNat 0 a || TypedLower.isLitNat 1 a ||
               (TypedLower.isLitNat 1 b && (soundArgBound? env fs st f a).isSome))
            if !safe then st := st.markVar f y
          | .natShl, [a, b] =>
            let safe :=
              !soundArgTainted env fs st f a && !soundArgTainted env fs st f b &&
              match soundArgBound? env fs st f a, b with
              | some ba, .lit (.nat k) =>
                TypedLower.isLitNat 0 a || k == 0 || (k < 56 && ba * (2 ^ k) ≤ natLimit)
              | some _, _ => TypedLower.isLitNat 0 a || TypedLower.isLitNat 0 b
              | _, _ => false
            if !safe then st := st.markVar f y
          | .word .w64 .toNat, _ =>
            st := st.markVar f y
          | .word w wop, _ =>
            if wordOutRep w wop == some .w64 then
              st := st.markVar f y
          | _, _ =>
            if isNatArithPrim op && as.any (soundArgTainted env fs st f) then
              st := st.markVar f y
      | .call g as =>
        if let some gfd := P.fun? g then
          let gfs := cert.fn g
          for ((gp, _), a) in gfd.params.zip as do
            if env.isUnboundedNat (gfs.var gp) && soundArgTainted env fs st f a then
              st := st.markVar g gp
        let gRetTainted :=
          st.rets.contains g || env.isW64 (cert.fn g).ret || env.isObj (cert.fn g).ret
        if yCand && gRetTainted then
          st := st.markVar f y
      | .ctor c as =>
        if let .data d := fs.var y then
          if let some D := env.datasArr[d]? then
            if let some (ci, fl) := dataCtorIdx D c.key then
              for ((a, sh), idx) in (as.zip fl).zipIdx do
                if env.isUnboundedNat sh && soundArgTainted env fs st f a then
                  st := st.markField d ci idx
        else if yCand && P.known.natSucc == some c.key then
          let safe := match as with
            | [a] =>
              !soundArgTainted env fs st f a &&
              match soundArgBound? env fs st f a with
              | some ba => ba < natLimit
              | none => false
            | _ => false
          if !safe then st := st.markVar f y
      | .proj z c idx =>
        if yCand then
          match fs.var z with
          | .data d =>
            if let some D := env.datasArr[d]? then
              if let some (ci, fl) := dataCtorIdx D c then
                let fieldTainted := match fl[idx]? with
                  | some sh => env.isW64 sh || env.isObj sh
                  | none => false
                if st.fields.contains (d, ci, idx) || fieldTainted then
                  st := st.markVar f y
          | _ =>
            if soundArgTainted env fs st f (.var z) then
              st := st.markVar f y
      return st
    inferSoundStepCode P cert env f fs jps k st
  | .jp j ps _ b k, st0 =>
    let jps' := jps.insert j ps
    let st1 := inferSoundStepCode P cert env f fs jps' b st0
    inferSoundStepCode P cert env f fs jps' k st1
  | .jmp j as, st0 =>
    Id.run do
      let mut st := st0
      if let some ps := jps[j]? then
        for (p, a) in ps.zip as do
          if env.isUnboundedNat (fs.var p) && soundArgTainted env fs st f a then
            st := st.markVar f p
      return st
  | .case _ alts dflt, st0 =>
    inferSoundStepOpt P cert env f fs jps dflt
      (inferSoundStepAlts P cert env f fs jps alts st0)
  | .ret a, st0 =>
    if env.isUnboundedNat fs.ret && soundArgTainted env fs st0 f a then
      st0.markRet f
    else st0
  | .tcall g as, st0 =>
    Id.run do
      let mut st := st0
      if let some gfd := P.fun? g then
        let gfs := cert.fn g
        for ((gp, _), a) in gfd.params.zip as do
          if env.isUnboundedNat (gfs.var gp) && soundArgTainted env fs st f a then
            st := st.markVar g gp
      let gRetTainted :=
        st.rets.contains g || env.isW64 (cert.fn g).ret || env.isObj (cert.fn g).ret
      if env.isUnboundedNat fs.ret && gRetTainted then
        st := st.markRet f
      return st
  | .trap, st0 => st0

private def inferSoundStepAlts (P : Program) (cert : ShapeCert) (env : FastRepEnv)
    (f : FunId) (fs : FunShapes) (jps : Std.HashMap JoinId (List Var)) :
    List Alt → InferSt → InferSt
  | [], st => st
  | .mk _ b :: rest, st =>
    inferSoundStepAlts P cert env f fs jps rest
      (inferSoundStepCode P cert env f fs jps b st)

private def inferSoundStepOpt (P : Program) (cert : ShapeCert) (env : FastRepEnv)
    (f : FunId) (fs : FunShapes) (jps : Std.HashMap JoinId (List Var)) :
    Option Code → InferSt → InferSt
  | none, st => st
  | some c, st => inferSoundStepCode P cert env f fs jps c st

end

/-- Sound flow-selective `BigNatPlan` inference: upgrades EVERY potentially overflowing
`natMul` (acyclic or cyclic), `natAdd` (cyclic or unbounded acyclic), `natPow`, `natShl`,
literal `≥ 2^56`, and `.word .w64 .toNat`, propagating to fixed point up to
`P.size * 8 + 64` rounds with no unsound narrowing bypasses. -/
def inferBigNatPlanSound (P : Program) (cert : ShapeCert) : BigNatPlan := Id.run do
  let feat := scanFeatures P
  let env := buildFastRepEnv P cert feat
  let mut st : InferSt := {}
  let maxRounds := P.size * 8 + 64
  for _ in [0:maxRounds] do
    st := { st with changed := false }
    for (f, fd) in P.funList do
      st := inferSoundStepCode P cert env f (cert.fn f) {} fd.body st
    if !st.changed then break
  return { bigVars := st.vars, bigRets := st.rets, bigDataFields := st.fields }

/-! ## 3. Context, Monad, Coercions, and Lowering -/

structure BigCx where
  base : TCx
  bigPlan : BigNatPlan := .empty
  fast : FastRepEnv := {}

def BigCx.varRep (cx : BigCx) (fid : FunId) (x : Var) : BigRep :=
  let r := cx.fast.repOf ((cx.base.funShapes fid).var x)
  match r with
  | .nat _ => if cx.bigPlan.isBigVar fid x then .bigNat else .base r
  | _ => .base r

def BigCx.retRep (cx : BigCx) (fid : FunId) : BigRep :=
  let r := cx.fast.repOf (cx.base.funShapes fid).ret
  match r with
  | .nat _ => if cx.bigPlan.isBigRet fid then .bigNat else .base r
  | _ => .base r

def BigCx.dataFieldRep (cx : BigCx) (d ci fi : Nat) (sh : Shape) : BigRep :=
  let r := cx.fast.repOf sh
  match r with
  | .nat _ => if cx.bigPlan.isBigDataField d ci fi then .bigNat else .base r
  | _ => .base r

def BigCx.isPtrData (cx : BigCx) (d : Nat) : Bool :=
  cx.fast.isPtrData d

def BigCx.aiurTy (cx : BigCx) : BigRep → Ty
  | .bigNat => limbsTy
  | .base (.data d) =>
    if cx.isPtrData d then .ptr (.named (dataName d) [])
    else .named (dataName d) []
  | .base r => r.aiurTy

def BigCx.dataFieldNeedsPtr (cx : BigCx) (owner : Nat) : BigRep → Bool
  | .bigNat => false
  | .base r => cx.fast.dataFieldNeedsPtr owner r

structure BState where
  base : TState := {}
  needBigNat : Bool := false
  needKlimbsToObj : Bool := false
  needU64ToObj : Bool := false
  needObjToKlimbs : Bool := false
  needObjToField : Bool := false
  needObjToU32 : Bool := false
  needObjToU64 : Bool := false
  needObjNatBeq : Bool := false
  needObjNatBle : Bool := false
  needObjNatBlt : Bool := false
  needObjNatPred : Bool := false
  needObjNatAdd : Bool := false
  needObjNatSub : Bool := false
  needObjNatMul : Bool := false
  needObjNatDiv : Bool := false
  needObjNatMod : Bool := false
  needObjNatGcd : Bool := false
  needObjNatLand : Bool := false
  needObjNatLor : Bool := false
  needObjNatXor : Bool := false
  needObjNatShr : Bool := false
  needObjLowU8 : Bool := false
  needObjLowU16 : Bool := false
  needObjLowU32 : Bool := false
  needObjLowU64 : Bool := false

abbrev BLowerM := StateT BState (Except String)

private def bLift {α : Type} (r : Except String α) : BLowerM α := fun st =>
  match r with
  | .ok a => .ok (a, st)
  | .error e => .error e

private def liftBase {α : Type} (m : TLowerM α) : BLowerM α := fun st =>
  match m st.base with
  | .ok (a, b') => .ok (a, { st with base := b' })
  | .error e => .error e

private def bFreshLocal : BLowerM String := fun st =>
  .ok (localName st.base.nextLocal,
       { st with base := { st.base with nextLocal := st.base.nextLocal + 1 } })

private def bFreshLocals : Nat → BLowerM (List String)
  | 0 => pure []
  | n + 1 => do
    let h ← bFreshLocal
    let t ← bFreshLocals n
    return h :: t

private def bFreshJp : BLowerM Nat := fun st =>
  .ok (st.base.nextJp,
       { st with base := { st.base with nextJp := st.base.nextJp + 1 } })

private def bEmitLifted (f : Fn) : BLowerM Unit := fun st =>
  .ok ((), { st with base := { st.base with lifted := st.base.lifted ++ [f] } })

private def bMark (upd : Demand → Demand) : BLowerM Unit := fun st =>
  .ok ((), { st with base := { st.base with demand := upd st.base.demand } })

private def bMarkBigNat : BLowerM Unit := fun st =>
  .ok ((), { st with
    needBigNat := true
    base := { st.base with demand := { st.base.demand with needU64Bitwise := true } } })

private def bMarkState (upd : BState → BState) : BLowerM Unit := fun st =>
  .ok ((), upd st)

private def bMarkKlimbsToObj : BLowerM Unit := fun st =>
  .ok ((), { st with
    needBigNat := true
    needKlimbsToObj := true
    base := { st.base with demand := { st.base.demand with needObj := true, needU64Bitwise := true } } })

private def bMarkU64ToObj : BLowerM Unit := fun st =>
  .ok ((), { st with
    needBigNat := true
    needU64ToObj := true
    base := { st.base with demand := { st.base.demand with needObj := true, needU64Bitwise := true } } })

private def bMarkObjToKlimbs : BLowerM Unit := fun st =>
  .ok ((), { st with
    needBigNat := true
    needObjToKlimbs := true
    base := { st.base with demand := { st.base.demand with needObj := true, needU64Bitwise := true } } })

private def bMarkObjToField : BLowerM Unit := fun st =>
  .ok ((), { st with
    needBigNat := true
    needObjToField := true
    base := { st.base with demand := { st.base.demand with needObj := true, needU64Bitwise := true } } })

private def bMarkObjToU32 : BLowerM Unit := fun st =>
  .ok ((), { st with
    needBigNat := true
    needObjToU32 := true
    base := { st.base with demand := { st.base.demand with
      needObj := true, needU32OfField := true, needU64Bitwise := true } } })

private def bMarkObjToU64 : BLowerM Unit := fun st =>
  .ok ((), { st with
    needBigNat := true
    needObjToU64 := true
    base := { st.base with demand := { st.base.demand with needObj := true, needU64Bitwise := true } } })

private def markBigRep : BigRep → BLowerM Unit
  | .bigNat => bMarkBigNat
  | .base .obj => bMark fun d => { d with needObj := true }
  | .base .w64 => bMark fun d => { d with needU64Bitwise := true }
  | .base _ => pure ()

abbrev BVarMap := List (Var × (String × BigRep))

private def bBindVm (vm : BVarMap) : List Var → List (String × BigRep) → BVarMap
  | x :: xs, nr :: nrs => bBindVm ((x, nr) :: vm) xs nrs
  | _, _ => vm

private def bvmToTvm (vm : BVarMap) : TVarMap :=
  vm.map fun (v, nm, br) => (v, nm, br.toBaseRep)

structure BJEntry where
  id : JoinId
  fnName : String
  capVars : List (String × BigRep)
  paramReps : List BigRep
  retRep : BigRep

/-! ### Isolated Non-Inline `Obj ↔ BigNat/Scalar` & `Obj::N` Fast-Path Helpers

Keeping `match Obj { BN | N }` boxing/unboxing and arithmetic dispatch in
dedicated `isInline := false` helpers:
1. Canonicalizes `BigNat → Obj` (`klimbs_to_obj`) so values `< 2^56` always box
   as `Obj::N(x)` and `Obj::BN(limbs)` is created ONLY for genuine `Nat ≥ 2^56`;
2. Executes `(Obj::N, Obj::N)` arithmetic/comparisons on the 1-row `Field` fast
   path (zero `KernelPrim::klimbs_*` overhead on the 99.999% small-`Nat` path)
   while falling back seamlessly to `KernelPrim::klimbs_*` on `Obj::BN` or
   overflow `≥ 2^56`;
3. Prevents nested inline selector trees inside large callers (`f506`/`f322`/`j*`). -/

private def byteRecompose8 : Expr :=
  addE (vE "h0")
    (addE (mulE (litE 256) (vE "h1"))
      (addE (mulE (litE 65536) (vE "h2"))
        (addE (mulE (litE 16777216) (vE "h3"))
          (addE (mulE (litE 4294967296) (vE "h4"))
            (addE (mulE (litE 1099511627776) (vE "h5"))
              (addE (mulE (litE 281474976710656) (vE "h6"))
                (mulE (litE 72057594037927936) (vE "h7"))))))))

private def bytePat8B : Pat :=
  .array ((List.range 8).map fun i => .bind s!"h{i}")

private def byteArr8B : Expr :=
  .array ((List.range 8).map fun i => vE s!"h{i}")

def klimbsSingleToObjFn : Fn :=
  { name := "klimbs_single_to_obj"
    params := [("lo", u64Ty), ("p", limbsTy)]
    result := objTy
    isInline := false
    body :=
      matchE (callE "UInt8::to_field" [.index (vE "lo") 7])
        [(.literal 0, natE (callE "UInt64::to_field" [vE "lo"])),
         (.wildcard, mk "BN" [vE "p"])] }

def klimbsToObjFn : Fn :=
  { name := "klimbs_to_obj"
    params := [("p", limbsTy)]
    result := objTy
    isInline := false
    body :=
      .letValue (.tuple [.bind "t0", .bind "lo", .bind "rest"])
        (callE "KernelPrim::klimbs_step" [vE "p"]) <|
      matchE (vE "t0")
        [(.literal 0, natE (litE 0)),
         (.wildcard,
           .letValue (.tuple [.bind "t1", .wildcard, .wildcard])
             (callE "KernelPrim::klimbs_step" [vE "rest"]) <|
           matchE (vE "t1")
             [(.literal 0, callE "klimbs_single_to_obj" [vE "lo", vE "p"]),
              (.wildcard, mk "BN" [vE "p"])])] }

def u64ToObjFn : Fn :=
  { name := "u64_to_obj"
    params := [("u", u64Ty)]
    result := objTy
    isInline := false
    body :=
      matchE (callE "UInt8::to_field" [.index (vE "u") 7])
        [(.literal 0, natE (callE "UInt64::to_field" [vE "u"])),
         (.wildcard, mk "BN" [callE "KernelPrim::klimbs_of_u64" [vE "u"]])] }

def objToKlimbsFn : Fn :=
  { name := "obj_to_klimbs"
    params := [("x", objTy)]
    result := limbsTy
    isInline := false
    body := matchE (vE "x")
      [(pC "BN" [.bind "v"], vE "v"),
       (pN (.bind "v"), callE "KernelPrim::klimbs_of_field" [vE "v"])] }

def objToFieldFn : Fn :=
  { name := "obj_to_field"
    params := [("x", objTy)]
    result := .field
    isInline := false
    body := matchE (vE "x")
      [(pN (.bind "v"), vE "v"),
       (pC "BN" [.bind "v"], callE "KernelPrim::klimbs_to_field" [vE "v"])] }

def objToU32Fn : Fn :=
  { name := "obj_to_u32"
    params := [("x", objTy)]
    result := u32Ty
    isInline := false
    body := matchE (vE "x")
      [(pN (.bind "v"), callE "u32_of_field" [vE "v"]),
       (pC "BN" [.bind "v"], callE "KernelPrim::klimbs_to_u32" [vE "v"])] }

def objToU64Fn : Fn :=
  { name := "obj_to_u64"
    params := [("x", objTy)]
    result := u64Ty
    isInline := false
    body := matchE (vE "x")
      [(pN (.bind "v"), callE "UInt64::from_field" [vE "v"]),
       (pC "BN" [.bind "v"], callE "KernelPrim::klimbs_to_u64" [vE "v"])] }

def objNatBeqFn : Fn :=
  { name := "obj_nat_beq"
    params := [("a", objTy), ("b", objTy)]
    result := .field
    isInline := false
    body := matchE (vE "a")
      [(pN (.bind "x"), matchE (vE "b")
          [(pN (.bind "y"), matchE (subE (vE "x") (vE "y")) [(.literal 0, litE 1), (.wildcard, litE 0)]),
           (pC "BN" [.bind "py"], callE "KernelPrim::klimbs_beq"
             [callE "KernelPrim::klimbs_of_field" [vE "x"], vE "py"])]),
       (pC "BN" [.bind "px"], callE "KernelPrim::klimbs_beq"
          [vE "px", callE "obj_to_klimbs" [vE "b"]])] }

def objNatBleFn : Fn :=
  { name := "obj_nat_ble"
    params := [("a", objTy), ("b", objTy)]
    result := .field
    isInline := false
    body := matchE (vE "a")
      [(pN (.bind "x"), matchE (vE "b")
          [(pN (.bind "y"), .project (callE "sub_borrow_56" [vE "y", vE "x"]) 1),
           (pC "BN" [.bind "py"], callE "KernelPrim::klimbs_le"
             [callE "KernelPrim::klimbs_of_field" [vE "x"], vE "py"])]),
       (pC "BN" [.bind "px"], callE "KernelPrim::klimbs_le"
          [vE "px", callE "obj_to_klimbs" [vE "b"]])] }

def objNatBltFn : Fn :=
  { name := "obj_nat_blt"
    params := [("a", objTy), ("b", objTy)]
    result := .field
    isInline := false
    body := matchE (vE "a")
      [(pN (.bind "x"), matchE (vE "b")
          [(pN (.bind "y"), subE (litE 1) (.project (callE "sub_borrow_56" [vE "x", vE "y"]) 1)),
           (pC "BN" [.bind "py"], callE "KernelPrim::klimbs_lt"
             [callE "KernelPrim::klimbs_of_field" [vE "x"], vE "py"])]),
       (pC "BN" [.bind "px"], callE "KernelPrim::klimbs_lt"
          [vE "px", callE "obj_to_klimbs" [vE "b"]])] }

def objNatPredFn : Fn :=
  { name := "obj_nat_pred"
    params := [("a", objTy)]
    result := objTy
    isInline := false
    body := matchE (vE "a")
      [(pN (.bind "x"), matchE (vE "x")
          [(.literal 0, natE (litE 0)),
           (.wildcard, natE (subE (vE "x") (litE 1)))]),
       (pC "BN" [.bind "px"], callE "klimbs_to_obj" [callE "KernelPrim::klimbs_dec" [vE "px"]])] }

def objAddNNFn : Fn :=
  { name := "obj_nat_add_nn"
    params := [("x", .field), ("y", .field)]
    result := objTy
    isInline := false
    body :=
      letE "s" (addE (vE "x") (vE "y")) <|
      .letValue bytePat8B (.hint (.array .field 8) (vE "s") "bytes_le") <|
      letE "u" (callE "UInt64::from_fields" [byteArr8B]) <|
      seqE (.builtin (.assertEq (assertion "obj_nat_add_nn: h7 bool"))
        [mulE (vE "h7") (subE (vE "h7") (litE 1)), litE 0]) <|
      seqE (.builtin (.assertEq (assertion "obj_nat_add_nn: recompose"))
        [byteRecompose8, vE "s"]) <|
      matchE (vE "h7")
        [(.literal 0, natE (vE "s")),
         (.wildcard, mk "BN" [callE "KernelPrim::klimbs_of_u64" [vE "u"]])] }

def objNatAddFn : Fn :=
  { name := "obj_nat_add"
    params := [("a", objTy), ("b", objTy)]
    result := objTy
    isInline := false
    body := matchE (vE "a")
      [(pN (.bind "x"), matchE (vE "b")
          [(pN (.bind "y"), callE "obj_nat_add_nn" [vE "x", vE "y"]),
           (pC "BN" [.bind "py"], callE "klimbs_to_obj"
             [callE "KernelPrim::klimbs_add" [callE "KernelPrim::klimbs_of_field" [vE "x"], vE "py"]])]),
       (pC "BN" [.bind "px"], callE "klimbs_to_obj"
          [callE "KernelPrim::klimbs_add" [vE "px", callE "obj_to_klimbs" [vE "b"]]])] }

def objNatSubFn : Fn :=
  { name := "obj_nat_sub"
    params := [("a", objTy), ("b", objTy)]
    result := objTy
    isInline := false
    body := matchE (vE "a")
      [(pN (.bind "x"), matchE (vE "b")
          [(pN (.bind "y"), natE (.project (callE "sub_borrow_56" [vE "x", vE "y"]) 0)),
           (pC "BN" [.bind "py"], callE "klimbs_to_obj"
             [callE "KernelPrim::klimbs_sub" [callE "KernelPrim::klimbs_of_field" [vE "x"], vE "py"]])]),
       (pC "BN" [.bind "px"], callE "klimbs_to_obj"
          [callE "KernelPrim::klimbs_sub" [vE "px", callE "obj_to_klimbs" [vE "b"]]])] }

def objMulU32Fn : Fn :=
  { name := "obj_nat_mul_u32"
    params := [("xlo", .field), ("ylo", .field)]
    result := objTy
    isInline := false
    body :=
      letE "p" (mulE (vE "xlo") (vE "ylo")) <|
      .letValue bytePat8B (.hint (.array .field 8) (vE "p") "bytes_le") <|
      letE "u" (callE "UInt64::from_fields" [byteArr8B]) <|
      matchE (vE "h7")
        [(.literal 0,
          seqE (.builtin (.assertEq (assertion "obj_nat_mul_u32: recompose0"))
            [byteRecompose8, vE "p"]) (natE (vE "p"))),
         (.literal 255,
          callE "klimbs_to_obj"
            [callE "KernelPrim::klimbs_mul"
              [callE "KernelPrim::klimbs_of_field" [vE "xlo"],
               callE "KernelPrim::klimbs_of_field" [vE "ylo"]]]),
         (.wildcard,
          seqE (.builtin (.assertEq (assertion "obj_nat_mul_u32: recompose"))
            [byteRecompose8, vE "p"])
            (mk "BN" [callE "KernelPrim::klimbs_of_u64" [vE "u"]]))] }

def objMulNNFn : Fn :=
  { name := "obj_nat_mul_nn"
    params := [("x", .field), ("y", .field)]
    result := objTy
    isInline := false
    body :=
      .letValue (.tuple [.bind "xlo", .bind "xhi"]) (callE "split_32_24" [vE "x"]) <|
      .letValue (.tuple [.bind "ylo", .bind "yhi"]) (callE "split_32_24" [vE "y"]) <|
      matchE (addE (vE "xhi") (vE "yhi"))
        [(.literal 0, callE "obj_nat_mul_u32" [vE "xlo", vE "ylo"]),
         (.wildcard, callE "klimbs_to_obj"
           [callE "KernelPrim::klimbs_mul"
             [callE "KernelPrim::klimbs_of_field" [vE "x"],
              callE "KernelPrim::klimbs_of_field" [vE "y"]]])] }

def objNatMulFn : Fn :=
  { name := "obj_nat_mul"
    params := [("a", objTy), ("b", objTy)]
    result := objTy
    isInline := false
    body := matchE (vE "a")
      [(pN (.bind "x"), matchE (vE "b")
          [(pN (.bind "y"), callE "obj_nat_mul_nn" [vE "x", vE "y"]),
           (pC "BN" [.bind "py"], callE "klimbs_to_obj"
             [callE "KernelPrim::klimbs_mul" [callE "KernelPrim::klimbs_of_field" [vE "x"], vE "py"]])]),
       (pC "BN" [.bind "px"], callE "klimbs_to_obj"
          [callE "KernelPrim::klimbs_mul" [vE "px", callE "obj_to_klimbs" [vE "b"]]])] }

def objDivNNFn : Fn :=
  { name := "obj_nat_div_nn"
    params := [("x", .field), ("y", .field)]
    result := objTy
    isInline := false
    body := matchE (vE "y")
      [(.literal 0, natE (litE 0)),
       (.wildcard, natE (.project (callE "divmod_56" [vE "x", vE "y"]) 0))] }

def objNatDivFn : Fn :=
  { name := "obj_nat_div"
    params := [("a", objTy), ("b", objTy)]
    result := objTy
    isInline := false
    body := matchE (vE "a")
      [(pN (.bind "x"), matchE (vE "b")
          [(pN (.bind "y"), callE "obj_nat_div_nn" [vE "x", vE "y"]),
           (pC "BN" [.bind "py"], callE "klimbs_to_obj"
             [callE "KernelPrim::klimbs_div" [callE "KernelPrim::klimbs_of_field" [vE "x"], vE "py"]])]),
       (pC "BN" [.bind "px"], callE "klimbs_to_obj"
          [callE "KernelPrim::klimbs_div" [vE "px", callE "obj_to_klimbs" [vE "b"]]])] }

def objModNNFn : Fn :=
  { name := "obj_nat_mod_nn"
    params := [("x", .field), ("y", .field)]
    result := objTy
    isInline := false
    body := matchE (vE "y")
      [(.literal 0, natE (vE "x")),
       (.wildcard, natE (.project (callE "divmod_56" [vE "x", vE "y"]) 1))] }

def objNatModFn : Fn :=
  { name := "obj_nat_mod"
    params := [("a", objTy), ("b", objTy)]
    result := objTy
    isInline := false
    body := matchE (vE "a")
      [(pN (.bind "x"), matchE (vE "b")
          [(pN (.bind "y"), callE "obj_nat_mod_nn" [vE "x", vE "y"]),
           (pC "BN" [.bind "py"], callE "klimbs_to_obj"
             [callE "KernelPrim::klimbs_mod" [callE "KernelPrim::klimbs_of_field" [vE "x"], vE "py"]])]),
       (pC "BN" [.bind "px"], callE "klimbs_to_obj"
          [callE "KernelPrim::klimbs_mod" [vE "px", callE "obj_to_klimbs" [vE "b"]]])] }

def objNatGcdFn : Fn :=
  { name := "obj_nat_gcd"
    params := [("a", objTy), ("b", objTy)]
    result := objTy
    isInline := false
    body := matchE (vE "a")
      [(pN (.bind "x"), matchE (vE "b")
          [(pN (.bind "y"), natE (callE "gcd_56" [vE "x", vE "y"])),
           (pC "BN" [.bind "py"], callE "klimbs_to_obj"
             [callE "KernelPrim::klimbs_gcd" [callE "KernelPrim::klimbs_of_field" [vE "x"], vE "py"]])]),
       (pC "BN" [.bind "px"], callE "klimbs_to_obj"
          [callE "KernelPrim::klimbs_gcd" [vE "px", callE "obj_to_klimbs" [vE "b"]]])] }

def objNatBitFn (nm u64Op kpOp : String) : Fn :=
  { name := nm
    params := [("a", objTy), ("b", objTy)]
    result := objTy
    isInline := false
    body := matchE (vE "a")
      [(pN (.bind "x"), matchE (vE "b")
          [(pN (.bind "y"), natE (callE "UInt64::to_field"
             [callE u64Op [callE "UInt64::from_field" [vE "x"], callE "UInt64::from_field" [vE "y"]]])),
           (pC "BN" [.bind "py"], callE "klimbs_to_obj"
             [callE kpOp [callE "KernelPrim::klimbs_of_field" [vE "x"], vE "py"]])]),
       (pC "BN" [.bind "px"], callE "klimbs_to_obj"
          [callE kpOp [vE "px", callE "obj_to_klimbs" [vE "b"]]])] }

def objNatShrFn : Fn :=
  { name := "obj_nat_shr"
    params := [("a", objTy), ("b", objTy)]
    result := objTy
    isInline := false
    body := matchE (vE "a")
      [(pN (.bind "x"), matchE (vE "b")
          [(pN (.bind "y"), natE (callE "shr_56" [vE "x", vE "y"])),
           (pC "BN" [.bind "py"], callE "klimbs_to_obj"
             [callE "KernelPrim::klimbs_shr" [callE "KernelPrim::klimbs_of_field" [vE "x"], vE "py"]])]),
       (pC "BN" [.bind "px"], callE "klimbs_to_obj"
          [callE "KernelPrim::klimbs_shr" [vE "px", callE "obj_to_klimbs" [vE "b"]]])] }

def objLowU8Fn : Fn :=
  { name := "obj_low_u8"
    params := [("a", objTy)]
    result := .field
    isInline := false
    body := matchE (vE "a")
      [(pN (.bind "x"), callE "UInt8::to_field" [.index (callE "UInt64::from_field" [vE "x"]) 0]),
       (pC "BN" [.bind "px"], callE "KernelPrim::klimbs_low_u8" [vE "px"])] }

def objLowU16Fn : Fn :=
  { name := "obj_low_u16"
    params := [("a", objTy)]
    result := .field
    isInline := false
    body := matchE (vE "a")
      [(pN (.bind "x"),
          letE "u" (callE "UInt64::from_field" [vE "x"])
            (addE (callE "UInt8::to_field" [.index (vE "u") 0])
              (mulE (litE 256) (callE "UInt8::to_field" [.index (vE "u") 1])))),
       (pC "BN" [.bind "px"], callE "KernelPrim::klimbs_low_u16" [vE "px"])] }

def objLowU32Fn : Fn :=
  { name := "obj_low_u32"
    params := [("a", objTy)]
    result := u32Ty
    isInline := false
    body := matchE (vE "a")
      [(pN (.bind "x"), callE "u32_of_field" [vE "x"]),
       (pC "BN" [.bind "px"], callE "KernelPrim::klimbs_low_u32" [vE "px"])] }

def objLowU64Fn : Fn :=
  { name := "obj_low_u64"
    params := [("a", objTy)]
    result := u64Ty
    isInline := false
    body := matchE (vE "a")
      [(pN (.bind "x"), callE "UInt64::from_field" [vE "x"]),
       (pC "BN" [.bind "px"], callE "KernelPrim::klimbs_low_u64" [vE "px"])] }

/-! ### Recursive `D<d> ↔ Obj` Coercion Helpers with `Obj::BN` Support -/

def bigDataToObjFieldExpr (cx : BigCx) (hasBN : Bool) (fr : BigRep) (raw : Expr) : Expr :=
  match fr with
  | .bigNat => callE "klimbs_to_obj" [raw]
  | .base .w64 =>
    if hasBN then callE "u64_to_obj" [raw]
    else TypedLower.dataToObjFieldExpr cx.base .w64 raw
  | .base r => TypedLower.dataToObjFieldExpr cx.base r raw

def bigObjToDataFieldExpr (cx : BigCx) (hasBN : Bool) (fr : BigRep) (raw : Expr) : Expr :=
  match fr with
  | .bigNat => callE "obj_to_klimbs" [raw]
  | .base (.nat _) | .base .w8 | .base .w16 =>
    if hasBN then callE "obj_to_field" [raw]
    else TypedLower.objToDataFieldExpr cx.base fr.toBaseRep raw
  | .base .w32 =>
    if hasBN then callE "obj_to_u32" [raw]
    else TypedLower.objToDataFieldExpr cx.base .w32 raw
  | .base .w64 =>
    if hasBN then callE "obj_to_u64" [raw]
    else TypedLower.objToDataFieldExpr cx.base .w64 raw
  | .base r => TypedLower.objToDataFieldExpr cx.base r raw

def bigDataToObjFn (cx : BigCx) (hasBN : Bool) (d : Nat) (D : IxCC.Shape.DataDecl CtorKey) : Fn :=
  let arms := D.ctors.zipIdx.filterMap fun ((k, fl), ci) =>
    (cx.fast.ctorEntry? cx.base.P k).map fun (idx, entry) =>
      let nm := ctorNameOf idx entry.key
      let fvars := (List.range fl.length).map localName
      let fieldExprs := (fl.zip fvars).zipIdx.map fun ((sh, fv), fi) =>
        let fr := cx.dataFieldRep d ci fi sh
        let raw := if cx.dataFieldNeedsPtr d fr then .load (vE fv) else vE fv
        Aiur.Generic.Expr.store (bigDataToObjFieldExpr cx hasBN fr raw)
      (Aiur.Generic.Pattern.construct (.named (dataName d) []) nm (fvars.map .bind),
        mk nm fieldExprs)
  let scrut : Expr := if cx.isPtrData d then .load (vE "x") else vE "x"
  { name := dataToObjFnName d
    params := [("x", cx.aiurTy (.base (.data d)))]
    result := objTy
    isInline := false
    body := matchE scrut arms }

def bigObjToDataFn (cx : BigCx) (hasBN : Bool) (d : Nat) (D : IxCC.Shape.DataDecl CtorKey) : Fn :=
  let arms := D.ctors.zipIdx.filterMap fun ((k, fl), ci) =>
    (cx.fast.ctorEntry? cx.base.P k).map fun (idx, entry) =>
      let nm := ctorNameOf idx entry.key
      let fvars := (List.range fl.length).map localName
      let fieldExprs := (fl.zip fvars).zipIdx.map fun ((sh, fv), fi) =>
        let fr := cx.dataFieldRep d ci fi sh
        let typed := bigObjToDataFieldExpr cx hasBN fr (.load (vE fv))
        if cx.dataFieldNeedsPtr d fr then .store typed else typed
      let node : Expr := Aiur.Generic.Expr.construct (dataName d) (some []) nm fieldExprs
      (pC nm (fvars.map .bind),
        if cx.isPtrData d then .store node else node)
  { name := objToDataFnName d
    params := [("x", objTy)]
    result := cx.aiurTy (.base (.data d))
    isInline := false
    body := matchE (vE "x") arms }

def bigDemandedDataCoerceFns (cx : BigCx) (hasBN : Bool) (d : Demand) : List Fn :=
  if d.needDataCoerce then
    (cx.base.cert.datas.zipIdx.filterMap fun (D, idx) =>
      if cx.fast.validDataArr.getD idx false then
        some [bigDataToObjFn cx hasBN idx D, bigObjToDataFn cx hasBN idx D]
      else none).flatten
  else []

/-! ### Coercions (`coerceBigE`) -/

def coerceBigE (cx : BigCx) (fromR toR : BigRep) (e : Expr) : BLowerM Expr := do
  if fromR == toR then return e
  match fromR, toR with
  | .base .obj, .base (.nat _) =>
    bMarkObjToField
    return callE "obj_to_field" [e]
  | .base .obj, .base .w8 =>
    bMarkObjToField
    bMark fun d => { d with needCheckU56 := true }
    let tmp ← bFreshLocal
    return letE tmp (callE "obj_to_field" [e])
      (seqE (callE "check_u8" [vE tmp]) (vE tmp))
  | .base .obj, .base .w16 =>
    bMarkObjToField
    bMark fun d => { d with needCheckU16 := true }
    let tmp ← bFreshLocal
    return letE tmp (callE "obj_to_field" [e])
      (seqE (callE "check_u16" [vE tmp]) (vE tmp))
  | .base .obj, .base .w32 =>
    bMarkObjToU32
    return callE "obj_to_u32" [e]
  | .base .obj, .base .w64 =>
    bMarkObjToU64
    return callE "obj_to_u64" [e]
  | .base .w64, .base .obj =>
    bMarkU64ToObj
    return callE "u64_to_obj" [e]
  | .base (.data d), .base .obj =>
    if cx.fast.validDataArr.getD d false then do
      bMark fun d0 => { d0 with needObj := true, needDataCoerce := true, needU32OfField := d0.needU32OfField || cx.fast.datasHasW32 }
      return callE (dataToObjFnName d) [e]
    else
      bLift (throw s!"coerce: invalid data {d}")
  | .base .obj, .base (.data d) =>
    if cx.fast.validDataArr.getD d false then do
      bMark fun d0 => { d0 with needObj := true, needDataCoerce := true, needU32OfField := d0.needU32OfField || cx.fast.datasHasW32 }
      return callE (objToDataFnName d) [e]
    else
      bLift (throw s!"coerce: invalid data {d}")
  | .base r1, .base r2 =>
    liftBase (TypedLower.coerceE cx.base r1 r2 e)
  | .base (.nat _), .bigNat | .base .w8, .bigNat | .base .w16, .bigNat =>
    bMarkBigNat
    return callE "KernelPrim::klimbs_of_field" [e]
  | .base .w32, .bigNat =>
    bMarkBigNat
    return callE "KernelPrim::klimbs_of_u32" [e]
  | .base .w64, .bigNat =>
    bMarkBigNat
    return callE "KernelPrim::klimbs_of_u64" [e]
  | .base .obj, .bigNat =>
    bMarkObjToKlimbs
    return callE "obj_to_klimbs" [e]
  | .bigNat, .base (.nat _) =>
    bMarkBigNat
    return callE "KernelPrim::klimbs_to_field" [e]
  | .bigNat, .base .w8 =>
    bMarkBigNat
    bMark fun d => { d with needCheckU56 := true }
    let tmp ← bFreshLocal
    return letE tmp (callE "KernelPrim::klimbs_to_field" [e])
      (seqE (callE "check_u8" [vE tmp]) (vE tmp))
  | .bigNat, .base .w16 =>
    bMarkBigNat
    bMark fun d => { d with needCheckU16 := true }
    let tmp ← bFreshLocal
    return letE tmp (callE "KernelPrim::klimbs_to_field" [e])
      (seqE (callE "check_u16" [vE tmp]) (vE tmp))
  | .bigNat, .base .w32 =>
    bMarkBigNat
    return callE "KernelPrim::klimbs_to_u32" [e]
  | .bigNat, .base .w64 =>
    bMarkBigNat
    return callE "KernelPrim::klimbs_to_u64" [e]
  | .bigNat, .base .obj =>
    bMarkKlimbsToObj
    return callE "klimbs_to_obj" [e]
  | _, _ =>
    bLift (throw s!"bigNat coerce: unsupported coercion from {reprStr fromR} to {reprStr toR}")

/-! ### Operands (`tArgBigRaw`, `tArgBigE`) -/

def tArgBigRaw (vm : BVarMap) : Arg → BLowerM (Expr × BigRep)
  | .var x =>
    match vm.lookup x with
    | some (nx, r) => return (vE nx, r)
    | none => bLift (throw s!"unbound variable {x}")
  | .lit (.nat n) =>
    if n < natLimit then return (litE n, .base (.nat (n + 1)))
    else do
      bMarkBigNat
      return (natToKlimbsExpr n, .bigNat)
  | .lit (.str s) => do
    bMark fun d => { d with needObj := true, needBytes := true }
    return (strE s, .base .obj)
  | .erased => return (.tuple [], .base .irr)

def tArgBigE (cx : BigCx) (vm : BVarMap) (a : Arg) (target : BigRep) : BLowerM Expr := do
  match a, target with
  | .lit (.nat n), .bigNat =>
    bMarkBigNat
    return natToKlimbsExpr n
  | .lit (.nat n), .base .w64 =>
    if n < 2 ^ 64 then
      bMark fun d => { d with needU64Bitwise := true }
      return u64LitExpr n
    else
      bLift (throw s!"UInt64 literal {n} ≥ 2^64")
  | _, _ =>
    let (e, r) ← tArgBigRaw vm a
    coerceBigE cx r target e

private def wrapBigBool (cx : BigCx) (condExpr : Expr) (target : BigRep) : BLowerM Expr := do
  match target with
  | .base (.enum ind) =>
    match cx.base.boolEnum? with
    | some (bind, tt, ff) =>
      if bind == ind then
        return matchE condExpr
          [(.literal 0, .construct (enumName ind) (some []) ff []),
           (.wildcard, .construct (enumName ind) (some []) tt [])]
      else bLift (throw "wrapBigBool: enum mismatch")
    | none => bLift (throw "wrapBigBool: Bool enum missing")
  | .base .obj =>
    bMark fun d => { d with needObj := true }
    let some (tt, ff) := (Lower.Cx.mk cx.base.P).boolNames
      | bLift (throw "wrapBigBool: Bool pins missing")
    return matchE condExpr [(.literal 0, mk ff []), (.wildcard, mk tt [])]
  | _ => bLift (throw s!"wrapBigBool: unexpected target rep {reprStr target}")

private def isBigArg (vm : BVarMap) : Arg → Bool
  | .var x => match vm.lookup x with | some (_, .bigNat) => true | _ => false
  | .lit (.nat n) => decide (n ≥ natLimit)
  | _ => false

private def isObjArg (vm : BVarMap) : Arg → Bool
  | .var x => match vm.lookup x with
    | some (_, .base .obj) => true
    | _ => false
  | _ => false

private def isW64Arg (vm : BVarMap) : Arg → Bool
  | .var x => match vm.lookup x with
    | some (_, .base .w64) => true
    | _ => false
  | _ => false

private def withUnboxedWordArgs (cx : BigCx) (vm : BVarMap) (w : IxCC.Src.Width)
    (as : List Arg) (k : BVarMap → List Arg → BLowerM Expr) : BLowerM Expr :=
  let rec go (vm' : BVarMap) (revAs : List Arg) : List Arg → BLowerM Expr
    | [] => k vm' revAs.reverse
    | a :: rest =>
      match a with
      | .var x =>
        match vm'.lookup x with
        | some (nx, .base .obj) => do
          let ux ← bFreshLocal
          let unboxed ← coerceBigE cx (.base .obj) (.base (wordRepOf w)) (vE nx)
          let body ← go ((x, ux, .base (wordRepOf w)) :: vm') (.var x :: revAs) rest
          return letE ux unboxed body
        | some (nx, .bigNat) => do
          let ux ← bFreshLocal
          let unboxed ← coerceBigE cx .bigNat (.base (wordRepOf w)) (vE nx)
          let body ← go ((x, ux, .base (wordRepOf w)) :: vm') (.var x :: revAs) rest
          return letE ux unboxed body
        | _ => go vm' (a :: revAs) rest
      | _ => go vm' (a :: revAs) rest
  go vm [] as

/-! ### Primitives (`tPrimBigE`) -/

def tPrimBigE (cx : BigCx) (vm : BVarMap) (op : Prim) (as : List Arg)
    (target : BigRep) : BLowerM Expr := do
  match op with
  | .natPred =>
    if target == .bigNat || as.any (isBigArg vm) || as.any (isW64Arg vm) then
      let [a] := as | bLift (throw "natPred: arity mismatch")
      bMarkBigNat
      let xa ← tArgBigE cx vm a .bigNat
      coerceBigE cx .bigNat target (callE "KernelPrim::klimbs_dec" [xa])
    else if as.any (isObjArg vm) then
      let [a] := as | bLift (throw "natPred: arity mismatch")
      bMarkKlimbsToObj
      bMarkState fun s => { s with needObjNatPred := true }
      let xa ← tArgBigE cx vm a (.base .obj)
      coerceBigE cx (.base .obj) target (callE "obj_nat_pred" [xa])
    else
      match target with
      | .base tr => liftBase (TypedLower.tPrimE cx.base (bvmToTvm vm) op as tr)
      | .bigNat => bLift (throw "unreachable")
  | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natPow | .natGcd
  | .natLand | .natLor | .natXor | .natShl | .natShr =>
    if target == .bigNat || as.any (isBigArg vm) || as.any (isW64Arg vm) ||
       ((op == .natPow || op == .natShl) && as.any (isObjArg vm)) then
      let [a, b] := as | bLift (throw s!"{op.name}: arity mismatch")
      bMarkBigNat
      let res ← match op, a, b with
        | .natAdd, _, .lit (.nat 1) =>
          let xa ← tArgBigE cx vm a .bigNat
          pure (callE "KernelPrim::klimbs_succ" [xa])
        | .natAdd, .lit (.nat 1), _ =>
          let xb ← tArgBigE cx vm b .bigNat
          pure (callE "KernelPrim::klimbs_succ" [xb])
        | .natSub, _, .lit (.nat 1) =>
          let xa ← tArgBigE cx vm a .bigNat
          pure (callE "KernelPrim::klimbs_dec" [xa])
        | _, _, _ =>
          let xa ← tArgBigE cx vm a .bigNat
          let xb ← tArgBigE cx vm b .bigNat
          let fnName := match op with
            | .natAdd => "KernelPrim::klimbs_add"
            | .natSub => "KernelPrim::klimbs_sub"
            | .natMul => "KernelPrim::klimbs_mul"
            | .natDiv => "KernelPrim::klimbs_div"
            | .natMod => "KernelPrim::klimbs_mod"
            | .natPow => "KernelPrim::klimbs_pow"
            | .natGcd => "KernelPrim::klimbs_gcd"
            | .natLand => "KernelPrim::klimbs_land"
            | .natLor => "KernelPrim::klimbs_lor"
            | .natXor => "KernelPrim::klimbs_xor"
            | .natShl => "KernelPrim::klimbs_shl"
            | _ => "KernelPrim::klimbs_shr"
          pure (callE fnName [xa, xb])
      coerceBigE cx .bigNat target res
    else if as.any (isObjArg vm) then
      let [a, b] := as | bLift (throw s!"{op.name}: arity mismatch")
      match op, b with
      | .natSub, .lit (.nat 1) =>
        bMarkKlimbsToObj
        bMarkState fun s => { s with needObjNatPred := true }
        let xa ← tArgBigE cx vm a (.base .obj)
        coerceBigE cx (.base .obj) target (callE "obj_nat_pred" [xa])
      | _, _ =>
        bMarkKlimbsToObj
        bMarkObjToKlimbs
        let xa ← tArgBigE cx vm a (.base .obj)
        let xb ← tArgBigE cx vm b (.base .obj)
        let fnName ← match op with
          | .natAdd =>
            bMarkState fun s => { s with needObjNatAdd := true }
            pure "obj_nat_add"
          | .natSub =>
            bMark fun d => { d with needSubBorrow56 := true }
            bMarkState fun s => { s with needObjNatSub := true }
            pure "obj_nat_sub"
          | .natMul =>
            bMark fun d => { d with needMul56 := true, needCheckU56 := true, needCheckU24 := true }
            bMarkState fun s => { s with needObjNatMul := true }
            pure "obj_nat_mul"
          | .natDiv =>
            bMark fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                                    needCheckU24 := true, needSubBorrow56 := true }
            bMarkState fun s => { s with needObjNatDiv := true }
            pure "obj_nat_div"
          | .natMod =>
            bMark fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                                    needCheckU24 := true, needSubBorrow56 := true }
            bMarkState fun s => { s with needObjNatMod := true }
            pure "obj_nat_mod"
          | .natGcd =>
            bMark fun d => { d with needGcd56 := true, needDivMod56 := true, needMul56 := true,
                                    needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true }
            bMarkState fun s => { s with needObjNatGcd := true }
            pure "obj_nat_gcd"
          | .natLand =>
            bMarkState fun s => { s with needObjNatLand := true }
            pure "obj_nat_land"
          | .natLor =>
            bMarkState fun s => { s with needObjNatLor := true }
            pure "obj_nat_lor"
          | .natXor =>
            bMarkState fun s => { s with needObjNatXor := true }
            pure "obj_nat_xor"
          | _ =>
            bMark fun d => { d with needShr56 := true, needPow56 := true, needDivMod56 := true,
                                    needMul56 := true, needCheckU56 := true, needCheckU24 := true,
                                    needSubBorrow56 := true }
            bMarkState fun s => { s with needObjNatShr := true }
            pure "obj_nat_shr"
        coerceBigE cx (.base .obj) target (callE fnName [xa, xb])
    else
      match target with
      | .base tr => liftBase (TypedLower.tPrimE cx.base (bvmToTvm vm) op as tr)
      | .bigNat => bLift (throw "unreachable")
  | .natBeq | .natBle | .natBlt =>
    if as.any (isBigArg vm) then
      let [a, b] := as | bLift (throw s!"{op.name}: arity mismatch")
      bMarkBigNat
      let xa ← tArgBigE cx vm a .bigNat
      let xb ← tArgBigE cx vm b .bigNat
      let fnName := match op with
        | .natBeq => "KernelPrim::klimbs_beq"
        | .natBle => "KernelPrim::klimbs_le"
        | _ => "KernelPrim::klimbs_lt"
      wrapBigBool cx (callE fnName [xa, xb]) target
    else if as.any (isObjArg vm) then
      let [a, b] := as | bLift (throw s!"{op.name}: arity mismatch")
      bMarkObjToKlimbs
      let xa ← tArgBigE cx vm a (.base .obj)
      let xb ← tArgBigE cx vm b (.base .obj)
      let fnName ← match op with
        | .natBeq =>
          bMarkState fun s => { s with needObjNatBeq := true }
          pure "obj_nat_beq"
        | .natBle =>
          bMark fun d => { d with needSubBorrow56 := true }
          bMarkState fun s => { s with needObjNatBle := true }
          pure "obj_nat_ble"
        | _ =>
          bMark fun d => { d with needSubBorrow56 := true }
          bMarkState fun s => { s with needObjNatBlt := true }
          pure "obj_nat_blt"
      wrapBigBool cx (callE fnName [xa, xb]) target
    else
      match target with
      | .base tr => liftBase (TypedLower.tPrimE cx.base (bvmToTvm vm) op as tr)
      | .bigNat => bLift (throw "bool prim targeting bigNat")
  | .word w wop =>
    match wop, as with
    | .ofNat, [.lit (.nat n)] =>
      let (raw, outR) ← match w with
        | .w8 => pure (litE (n % 256), Rep.w8)
        | .w16 => pure (litE (n % 65536), Rep.w16)
        | .w32 => pure (u32LitExpr n, Rep.w32)
        | .w64 =>
          bMark fun d => { d with needU64Bitwise := true }
          pure (u64LitExpr n, Rep.w64)
      coerceBigE cx (.base outR) target raw
    | .ofNat, [a] =>
      if isBigArg vm a then
        bMarkBigNat
        let xa ← tArgBigE cx vm a .bigNat
        let (fnName, outR) := match w with
          | .w8 => ("KernelPrim::klimbs_low_u8", Rep.w8)
          | .w16 => ("KernelPrim::klimbs_low_u16", Rep.w16)
          | .w32 => ("KernelPrim::klimbs_low_u32", Rep.w32)
          | .w64 => ("KernelPrim::klimbs_low_u64", Rep.w64)
        coerceBigE cx (.base outR) target (callE fnName [xa])
      else if isW64Arg vm a then
        bMark fun d => { d with needU64Bitwise := true }
        let xa ← tArgBigE cx vm a (.base .w64)
        let (raw, outR) ← match w with
          | .w8 =>
            pure (callE "UInt8::to_field" [.index xa 0], Rep.w8)
          | .w16 =>
            let tmp ← bFreshLocal
            let e := letE tmp xa <|
              addE (callE "UInt8::to_field" [.index (vE tmp) 0])
                (mulE (litE 256) (callE "UInt8::to_field" [.index (vE tmp) 1]))
            pure (e, Rep.w16)
          | .w32 =>
            let tmp ← bFreshLocal
            let e := letE tmp xa <|
              callE "UInt32::from_bytes"
                [.array [.index (vE tmp) 0, .index (vE tmp) 1,
                         .index (vE tmp) 2, .index (vE tmp) 3]]
            pure (e, Rep.w32)
          | .w64 =>
            pure (xa, Rep.w64)
        coerceBigE cx (.base outR) target raw
      else if isObjArg vm a then
        bMarkBigNat
        bMark fun d => { d with needObj := true }
        let xa ← tArgBigE cx vm a (.base .obj)
        let (fnName, outR) ← match w with
          | .w8 =>
            bMarkState fun s => { s with needObjLowU8 := true }
            pure ("obj_low_u8", Rep.w8)
          | .w16 =>
            bMarkState fun s => { s with needObjLowU16 := true }
            pure ("obj_low_u16", Rep.w16)
          | .w32 =>
            bMark fun d => { d with needU32OfField := true }
            bMarkState fun s => { s with needObjLowU32 := true }
            pure ("obj_low_u32", Rep.w32)
          | .w64 =>
            bMarkState fun s => { s with needObjLowU64 := true }
            pure ("obj_low_u64", Rep.w64)
        coerceBigE cx (.base outR) target (callE fnName [xa])
      else
        let outR := wordRepOf w
        let e ← liftBase (TypedLower.tPrimE cx.base (bvmToTvm vm) op as outR)
        coerceBigE cx (.base outR) target e
    | .toNat, [a] =>
      let xa ← tArgBigE cx vm a (.base (wordRepOf w))
      coerceBigE cx (.base (wordRepOf w)) target xa
    | _, _ =>
      let lowerWord (vm' : BVarMap) (as' : List Arg) : BLowerM Expr :=
        match wordOutRep w wop with
        | some outR => do
          let e ← liftBase (TypedLower.tPrimE cx.base (bvmToTvm vm') op as' outR)
          coerceBigE cx (.base outR) target e
        | none =>
          match target with
          | .base tr => liftBase (TypedLower.tPrimE cx.base (bvmToTvm vm') op as' tr)
          | .bigNat => bLift (throw "bool word prim targeting bigNat")
      if as.any (fun a => isObjArg vm a || isBigArg vm a) then
        withUnboxedWordArgs cx vm w as lowerWord
      else
        lowerWord vm as
  | .arr aop => bLift (throw s!"array primitive {(Prim.arr aop).name}: unsupported")

/-! ### Dummy Values, Traps, RHS, Case, Code, Functions, Entries -/

private def dummyOfBigRepAux (fuel : Nat) (cx : BigCx) : BigRep → BLowerM Expr
  | .bigNat => do
    bMarkBigNat
    return callE "KernelPrim::klimbs_nil" []
  | .base .irr => pure (.tuple [])
  | .base (.nat _) | .base .w8 | .base .w16 => pure (litE 0)
  | .base .w32 => pure (callE "UInt32::from_field" [litE 0])
  | .base .w64 => do
    bMark fun d => { d with needU64Bitwise := true }
    pure (callE "UInt64::from_field" [litE 0])
  | .base (.enum ind) => do
    let some (k :: _) := cx.base.cert.enum? ind | bLift (throw s!"dummy: empty enum {ind}")
    let some (idx, e) := cx.fast.ctorEntry? cx.base.P k | bLift (throw "dummy: missing enum ctor")
    return .construct (enumName ind) (some []) (ctorNameOf idx e.key) []
  | .base (.data d) =>
    match fuel with
    | 0 => bLift (throw s!"dummy: data {d} exceeded depth")
    | fuel' + 1 => do
      let some D := cx.fast.datasArr[d]? | bLift (throw s!"dummy: missing data {d}")
      let indexed := D.ctors.zipIdx
      let basePick :=
        indexed.find? (fun ((_, fl), _) =>
          fl.all fun s => match cx.fast.repOf s with | .data _ => false | _ => true)
        |>.orElse fun _ =>
          indexed.find? (fun ((_, fl), _) => fl.all fun s => cx.fast.repOf s != .data d)
      let some ((k, fl), ci) := basePick
        | bLift (throw s!"dummy: data {d} has no base constructor")
      let some (idx, e) := cx.fast.ctorEntry? cx.base.P k | bLift (throw "dummy: missing data ctor")
      let args ← fl.zipIdx.mapM fun (s, fi) => do
        let fr := cx.dataFieldRep d ci fi s
        let dv ← dummyOfBigRepAux fuel' cx fr
        return if cx.dataFieldNeedsPtr d fr then .store dv else dv
      let node : Expr := .construct (dataName d) (some []) (ctorNameOf idx e.key) args
      return if cx.isPtrData d then .store node else node
  | .base .obj => do
    bMark fun d => { d with needObj := true }
    pure erasedE

private def dummyOfBigRep (cx : BigCx) (r : BigRep) : BLowerM Expr :=
  dummyOfBigRepAux (cx.base.cert.datas.length + 2) cx r

private def bTrapE (cx : BigCx) (r : BigRep) (msg : String) : BLowerM Expr := do
  let dv ← dummyOfBigRep cx r
  return seqE (.builtin (.assertEq (assertion msg)) [litE 0, litE 1]) dv

private def stepDownBigNat (cx : BigCx) (offs : OffMap) (x : Var) (nx : String)
    (rx target : BigRep) : BLowerM (Expr × Option (String × Nat)) := do
  match offs.lookup x with
  | some (baseNm, d) =>
    if d < 256 then
      let e ← coerceBigE cx (.base (.nat rx.fieldBound)) target (subE (vE baseNm) (litE (d + 1)))
      let off? := match target with | .base (.nat _) => some (baseNm, d + 1) | _ => none
      return (e, off?)
    else
      let e ← coerceBigE cx (.base (.nat rx.fieldBound)) target (subE (vE nx) (litE 1))
      let off? := match target with | .base (.nat _) => some (nx, 1) | _ => none
      return (e, off?)
  | none =>
    let e ← coerceBigE cx (.base (.nat rx.fieldBound)) target (subE (vE nx) (litE 1))
    let off? := match target with | .base (.nat _) => some (nx, 1) | _ => none
    return (e, off?)

def preloadBigProj? (cx : BigCx) (vm : BVarMap) (loaded : LoadedMap)
    (x : Var) (r : Rhs) (k : Code) : Option (Var × String × Nat) :=
  match r with
  | .proj z _ _ =>
    if x != z && codeProjectsVar z k then
      match vm.lookup z with
      | some (nzNm, .base (.data d)) =>
        if cx.isPtrData d && (lookupLoaded loaded z d).isNone then
          some (z, nzNm, d)
        else none
      | _ => none
    else none
  | _ => none

def tRhsBigE (cx : BigCx) (vm : BVarMap) (nz : List Var) (offs : OffMap) (loaded : LoadedMap)
    (r : Rhs) (target : BigRep) : BLowerM (Expr × Option (String × Nat)) := do
  match r with
  | .arg a =>
    let e ← tArgBigE cx vm a target
    let off? := match a, target with
      | .var x, .base (.nat _) => offs.lookup x
      | _, _ => none
    return (e, off?)
  | .ctor c as =>
    let some (idx, entry) := cx.fast.ctorEntry? cx.base.P c.key
      | bLift (throw "constructor is not in the constructor table")
    unless as.length == entry.arity && c.arity == entry.arity do
      bLift (throw s!"constructor {ctorNameOf idx entry.key}: arity mismatch")
    let nm := ctorNameOf idx entry.key
    let e : Expr ← match target with
      | .base (.enum ind) =>
        pure (.construct (enumName ind) (some []) nm [])
      | .base (.data d) => do
        let some D := cx.fast.datasArr[d]? | bLift (throw s!"ctor: unknown data {d}")
        let some (ci, fl) := dataCtorIdx D c.key
          | bLift (throw s!"ctor {nm}: not in data {d}")
        let fieldExprs ← (as.zip fl).zipIdx.mapM fun ((a, sh), fi) => do
          let fr := cx.dataFieldRep d ci fi sh
          let ae ← tArgBigE cx vm a fr
          pure (if cx.dataFieldNeedsPtr d fr then .store ae else ae)
        let node : Expr := .construct (dataName d) (some []) nm fieldExprs
        pure (if cx.isPtrData d then .store node else node)
      | _ => do
        bMark fun d => { d with needObj := true }
        let argEs ← as.mapM fun a => do pure (.store (← tArgBigE cx vm a (.base .obj)))
        coerceBigE cx (.base .obj) target (mk nm argEs)
    return (e, none)
  | .proj x c i =>
    let some (nx, rx) := vm.lookup x | bLift (throw s!"unbound variable {x}")
    match rx with
    | .bigNat =>
      if cx.base.P.known.natSucc == some c && i == 0 then
        bMarkBigNat
        if nz.contains x then
          return (← coerceBigE cx .bigNat target (callE "KernelPrim::klimbs_dec" [vE nx]), none)
        else
          let tr ← bTrapE cx .bigNat "Nat.zero has no field"
          let res := matchE (callE "KernelPrim::klimbs_is_zero" [vE nx])
            [(.literal 0, callE "KernelPrim::klimbs_dec" [vE nx]), (.wildcard, tr)]
          return (← coerceBigE cx .bigNat target res, none)
      else return (← bTrapE cx target "projection of non-Nat.succ on Nat", none)
    | .base (.nat _) | .base .w8 | .base .w16 =>
      if cx.base.P.known.natSucc == some c && i == 0 then
        if nz.contains x then
          stepDownBigNat cx offs x nx rx target
        else
          let tr ← bTrapE cx (.base (.nat rx.fieldBound)) "Nat.zero has no field"
          let res := matchE (vE nx) [(.literal 0, tr), (.wildcard, subE (vE nx) (litE 1))]
          return (← coerceBigE cx (.base (.nat rx.fieldBound)) target res, none)
      else return (← bTrapE cx target "projection of non-Nat.succ on Nat", none)
    | .base (.data d) =>
      let some D := cx.fast.datasArr[d]? | bLift (throw s!"proj: unknown data {d}")
      match dataCtorIdx D c with
      | some (ci, fl) =>
        match cx.fast.ctorEntry? cx.base.P c, fl[i]? with
        | some (idx, entry), some sh =>
          let nm := ctorNameOf idx entry.key
          let fr := cx.dataFieldRep d ci i sh
          let q ← bFreshLocal
          let body0 := if cx.dataFieldNeedsPtr d fr then .load (vE q) else vE q
          let body ← coerceBigE cx fr target body0
          let scrut : Expr :=
            if cx.isPtrData d then
              match lookupLoaded loaded x d with
              | some vx => vE vx
              | none => .load (vE nx)
            else vE nx
          let pats := (List.range entry.arity).map fun j => if j = i then .bind q else .wildcard
          return (matchE scrut [(.construct (.named (dataName d) []) nm pats, body)], none)
        | _, _ => return (← bTrapE cx target "projection of missing data field", none)
      | none => return (← bTrapE cx target "projection of missing data ctor", none)
    | .base .obj =>
      bMark fun d => { d with needObj := true }
      if cx.base.P.known.natSucc == some c && i == 0 then
        bMarkKlimbsToObj
        let qn ← bFreshLocal
        let qbn ← bFreshLocal
        let tr ← bTrapE cx (.base .obj) "Nat.zero has no field"
        let raw := matchE (vE nx)
          [(pN (.bind qn), matchE (vE qn) [(.literal 0, tr), (.wildcard, natE (subE (vE qn) (litE 1)))]),
           (pC "BN" [.bind qbn], matchE (callE "KernelPrim::klimbs_is_zero" [vE qbn])
             [(.literal 0, callE "klimbs_to_obj" [callE "KernelPrim::klimbs_dec" [vE qbn]]), (.wildcard, tr)]),
           (.wildcard, tr)]
        return (← coerceBigE cx (.base .obj) target raw, none)
      else
        let raw := Lower.projE ⟨cx.base.P⟩ nx c i
        return (← coerceBigE cx (.base .obj) target raw, none)
    | _ => return (← bTrapE cx target "projection on non-constructor value", none)
  | .prim op as =>
    match op, as, target with
    | .natPred, [.var x], .base (.nat _) =>
      if nz.contains x then
        match vm.lookup x with
        | some (nx, rx) =>
          if rx.isFieldNat then stepDownBigNat cx offs x nx rx target
          else return (← tPrimBigE cx vm op as target, none)
        | none => return (← tPrimBigE cx vm op as target, none)
      else return (← tPrimBigE cx vm op as target, none)
    | .natSub, [.var x, .lit (.nat 1)], .base (.nat _) =>
      if nz.contains x then
        match vm.lookup x with
        | some (nx, rx) =>
          if rx.isFieldNat then stepDownBigNat cx offs x nx rx target
          else return (← tPrimBigE cx vm op as target, none)
        | none => return (← tPrimBigE cx vm op as target, none)
      else return (← tPrimBigE cx vm op as target, none)
    | .natAdd, [.var x, .lit (.nat k)], .base (.nat _)
    | .natAdd, [.lit (.nat k), .var x], .base (.nat _) =>
      match offs.lookup x with
      | some (baseNm, d) =>
        if k ≤ d then
          if k == d then return (vE baseNm, some (baseNm, 0))
          else return (subE (vE baseNm) (litE (d - k)), some (baseNm, d - k))
        else return (← tPrimBigE cx vm op as target, none)
      | none => return (← tPrimBigE cx vm op as target, none)
    | _, _, _ => return (← tPrimBigE cx vm op as target, none)
  | .call f as =>
    let some fd := cx.base.P.fun? f | bLift (throw s!"unknown function {f}")
    unless f < cx.base.P.size do bLift (throw s!"function {f} outside program size")
    unless as.length == fd.params.length do bLift (throw s!"function {f}: arity mismatch")
    let paramReps := (fd.params.map (·.1)).map fun p => cx.varRep f p
    let retRep := cx.retRep f
    let argEs ← (as.zip paramReps).mapM fun (a, pr) => tArgBigE cx vm a pr
    return (← coerceBigE cx retRep target (callE (funName f) argEs), none)

def tCaseBigE (cx : BigCx) (nx : String) (rx retR : BigRep)
    (alts : List (CtorKey × Expr)) (d : Option Expr) : BLowerM Expr := do
  let firsts := Lower.firstPerKey [] alts
  let fb ← match d with
    | some e => pure e
    | none => bTrapE cx retR "no alternative"
  let pick (ok : Option CtorKey) : BLowerM Expr := do
    match ok with
    | some k => return ((firsts.find? (·.1 == k)).map (·.2)).getD fb
    | none => bTrapE cx retR "unpinned Nat literal under case"
  match rx with
  | .bigNat =>
    bMarkBigNat
    let zBody ← pick cx.base.P.known.natZero
    let sBody ← pick cx.base.P.known.natSucc
    return matchE (callE "KernelPrim::klimbs_is_zero" [vE nx])
      [(.literal 0, sBody), (.wildcard, zBody)]
  | .base (.nat _) | .base .w8 | .base .w16 =>
    let zBody ← pick cx.base.P.known.natZero
    let sBody ← pick cx.base.P.known.natSucc
    return matchE (vE nx) [(.literal 0, zBody), (.wildcard, sBody)]
  | .base (.enum ind) =>
    let some ks := cx.base.cert.enum? ind | bLift (throw s!"case: unknown enum {ind}")
    let arms ← firsts.filterMapM fun (k, body) => do
      if ks.contains k then
        match cx.fast.ctorEntry? cx.base.P k with
        | some (idx, entry) =>
          return some (.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body)
        | none => return none
      else return none
    let dfltArm := match d with | some e => [(.wildcard, e)] | none => []
    let allArms := arms ++ dfltArm
    if allArms.isEmpty then bTrapE cx retR "empty enum case"
    else return matchE (vE nx) allArms
  | .base (.data did) =>
    let some D := cx.fast.datasArr[did]? | bLift (throw s!"case: unknown data {did}")
    let arms ← firsts.filterMapM fun (k, body) => do
      if D.ctors.any (·.1 == k) then
        match cx.fast.ctorEntry? cx.base.P k with
        | some (idx, entry) =>
          return some (.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
            (List.replicate entry.arity .wildcard), body)
        | none => return none
      else return none
    let dfltArm := match d with | some e => [(.wildcard, e)] | none => []
    let allArms := arms ++ dfltArm
    if allArms.isEmpty then bTrapE cx retR "empty data case"
    else return matchE (vE nx) allArms
  | .base .obj =>
    bMark fun dm => { dm with needObj := true }
    let arms := Lower.ctorArms ⟨cx.base.P⟩ firsts
    let erasedArm : Pat × Expr := (pC "E" [], ← bTrapE cx retR "case on an erased value")
    let strArm : Pat × Expr := (pC "S" [.wildcard], ← bTrapE cx retR "case on a string literal")
    let dfltArm := match d with | some e => [(.wildcard, e)] | none => []
    if skipObjNatArm cx.base.P firsts then
      return matchE (vE nx) (arms ++ [erasedArm, strArm] ++ dfltArm)
    else do
      bMarkBigNat
      let q ← bFreshLocal
      let qbn ← bFreshLocal
      let zBody ← pick cx.base.P.known.natZero
      let sBody ← pick cx.base.P.known.natSucc
      let natArm : Pat × Expr :=
        (pN (.bind q), matchE (vE q) [(.literal 0, zBody), (.wildcard, sBody)])
      let bigNatArm : Pat × Expr :=
        (pC "BN" [.bind qbn],
          matchE (callE "KernelPrim::klimbs_is_zero" [vE qbn])
            [(.literal 0, sBody), (.wildcard, zBody)])
      return matchE (vE nx) (arms ++ [natArm, bigNatArm, erasedArm, strArm] ++ dfltArm)
  | .base .irr => bTrapE cx retR "case on erased value"
  | .base .w32 =>
    let zBody ← pick cx.base.P.known.natZero
    let sBody ← pick cx.base.P.known.natSucc
    return matchE (callE "UInt32::compact_field" [callE "UInt32::compact" [vE nx]])
      [(.literal 0, zBody), (.wildcard, sBody)]
  | .base .w64 =>
    bMark fun d => { d with needU64Bitwise := true }
    let zBody ← pick cx.base.P.known.natZero
    let sBody ← pick cx.base.P.known.natSucc
    return matchE (callE "UInt64::is_zero" [vE nx]) [(.literal 1, zBody), (.wildcard, sBody)]

private def freeArgNamesB (vm : BVarMap) (bound : List Var) : Arg → List String
  | .var x =>
    if bound.contains x then []
    else match vm.lookup x with | some (nm, _) => [nm] | none => []
  | _ => []

private def freeArgsNamesB (vm : BVarMap) (bound : List Var) (as : List Arg) : List String :=
  as.flatMap (freeArgNamesB vm bound)

private def freeRhsNamesB (vm : BVarMap) (bound : List Var) : Rhs → List String
  | .arg a => freeArgNamesB vm bound a
  | .ctor _ as | .prim _ as | .call _ as => freeArgsNamesB vm bound as
  | .proj x _ _ => freeArgNamesB vm bound (.var x)

private def addUniqueStrsB (acc : List String) (xs : List String) : List String :=
  xs.foldl (init := acc) fun a s => if a.contains s then a else s :: a

mutual

private def freeCodeNamesBAcc (vm : BVarMap) (bound : List Var)
    (jmap : List (JoinId × List String)) (acc : List String) : Code → List String
  | .bind x r k =>
    let acc1 := addUniqueStrsB acc (freeRhsNamesB vm bound r)
    freeCodeNamesBAcc vm (x :: bound) jmap acc1 k
  | .jp j' ps' isRec' b' k' =>
    let bf := freeCodeNamesBAcc vm (ps' ++ bound) (if isRec' then (j', []) :: jmap else jmap) [] b'
    let acc1 := addUniqueStrsB acc bf
    freeCodeNamesBAcc vm bound ((j', bf) :: jmap) acc1 k'
  | .jmp j' as =>
    let acc1 := addUniqueStrsB acc ((jmap.lookup j').getD [])
    addUniqueStrsB acc1 (freeArgsNamesB vm bound as)
  | .case x alts d =>
    let acc1 := addUniqueStrsB acc (freeArgNamesB vm bound (.var x))
    let acc2 := freeAltsNamesBAcc vm bound jmap acc1 alts
    freeOptNamesBAcc vm bound jmap acc2 d
  | .ret a => addUniqueStrsB acc (freeArgNamesB vm bound a)
  | .tcall _ as => addUniqueStrsB acc (freeArgsNamesB vm bound as)
  | .trap => acc

private def freeAltsNamesBAcc (vm : BVarMap) (bound : List Var)
    (jmap : List (JoinId × List String)) (acc : List String) : List Alt → List String
  | [] => acc
  | .mk _ b :: rest =>
    let acc1 := freeCodeNamesBAcc vm bound jmap acc b
    freeAltsNamesBAcc vm bound jmap acc1 rest

private def freeOptNamesBAcc (vm : BVarMap) (bound : List Var)
    (jmap : List (JoinId × List String)) (acc : List String) : Option Code → List String
  | none => acc
  | some c => freeCodeNamesBAcc vm bound jmap acc c

end

private def collectBigJpCaptures (vm : BVarMap) (jenv : List BJEntry) (ps : List Var)
    (j : JoinId) (isRec : Bool) (body : Code) (filterCaps : Bool) : List (String × BigRep) :=
  let allScope : List (String × BigRep) :=
    let fromVm := vm.map fun (_, nm, r) => (nm, r)
    let fromJ := jenv.flatMap fun je => je.capVars
    (fromVm ++ fromJ).foldl (init := []) fun acc p =>
      if acc.any (·.1 == p.1) then acc else acc ++ [p]
  if !filterCaps then allScope
  else
    let initJmap :=
      let base := jenv.map fun je => (je.id, je.capVars.map (·.1))
      if isRec then (j, []) :: base else base
    let needed := freeCodeNamesBAcc vm ps initJmap [] body
    allScope.filter fun p => needed.contains p.1

mutual

def tCodeBigE (cx : BigCx) (fid : FunId) (retR : BigRep)
    (vm : BVarMap) (jenv : List BJEntry) (nz : List Var) (offs : OffMap) (loaded : LoadedMap) :
    Code → BLowerM Expr
  | .bind x r k => do
    let rx := cx.varRep fid x
    markBigRep rx
    match preloadBigProj? cx vm loaded x r k with
    | some (z, nzNm, d) =>
      let vx ← bFreshLocal
      let loaded0 : LoadedMap := (z, (vx, d)) :: loaded.filter (·.1 != z)
      let (re, xOff?) ← tRhsBigE cx vm nz offs loaded0 r rx
      let nx ← bFreshLocal
      let nz' := nz.filter (· != x)
      let offs' := match xOff? with
        | some off => (x, off) :: offs.filter (·.1 != x)
        | none => offs.filter (·.1 != x)
      let loaded' := loaded0.filter (·.1 != x)
      let ke ← tCodeBigE cx fid retR ((x, nx, rx) :: vm) jenv nz' offs' loaded' k
      return letE vx (.load (vE nzNm)) (letE nx re ke)
    | none =>
      let (re, xOff?) ← tRhsBigE cx vm nz offs loaded r rx
      let nx ← bFreshLocal
      let nz' := nz.filter (· != x)
      let offs' := match xOff? with
        | some off => (x, off) :: offs.filter (·.1 != x)
        | none => offs.filter (·.1 != x)
      let loaded' := loaded.filter (·.1 != x)
      let ke ← tCodeBigE cx fid retR ((x, nx, rx) :: vm) jenv nz' offs' loaded' k
      return letE nx re ke
  | .jp j ps isRec body k => do
    let capVars := collectBigJpCaptures vm jenv ps j isRec body cx.base.sched.filterJpCaptures
    let uid ← bFreshJp
    let jpName := jpFunName fid uid
    let paramReps := ps.map fun p => cx.varRep fid p
    for (_, cr) in capVars do markBigRep cr
    for pr in paramReps do markBigRep pr
    markBigRep retR
    let paramNames ← bFreshLocals ps.length
    let ji : BJEntry := ⟨j, jpName, capVars, paramReps, retR⟩
    let bodyVm := bBindVm vm ps (paramNames.zip paramReps)
    let bodyJenv := if isRec then ji :: jenv else jenv
    let bodyNz := nz.filter fun v => !ps.contains v
    let bodyOffs : OffMap :=
      (ps.zip (paramNames.zip paramReps)).filterMap fun (p, nm, r) =>
        match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none
    let bodyExpr ← tCodeBigE cx fid retR bodyVm bodyJenv bodyNz bodyOffs [] body
    let inlineFlag :=
      shouldInlineJp cx.base.sched j isRec body k (cx.base.sched.forFun fid).splitFastpath
    bEmitLifted {
      name := jpName
      params := capVars.map (fun (nm, r) => (nm, cx.aiurTy r)) ++
        (paramNames.zip paramReps).map (fun (nm, r) => (nm, cx.aiurTy r))
      result := cx.aiurTy retR
      body := bodyExpr
      isInline := inlineFlag
    }
    tCodeBigE cx fid retR vm (ji :: jenv) nz offs loaded k
  | .jmp j as => do
    let some ji := jenv.find? (·.id == j) | bLift (throw s!"unbound join point {j}")
    unless as.length == ji.paramReps.length do
      bLift (throw s!"join point {j}: arity mismatch")
    let argExprs ← (as.zip ji.paramReps).mapM fun (a, pr) => tArgBigE cx vm a pr
    let capExprs := ji.capVars.map fun (nm, _) => vE nm
    return callE ji.fnName (capExprs ++ argExprs)
  | .case x alts d => do
    let some (nx, rx) := vm.lookup x | bLift (throw s!"unbound variable {x}")
    match rx with
    | .base (.data did) =>
      if cx.isPtrData did then
        match lookupLoaded loaded x did with
        | some vx =>
          let altExprs ← tAltsBigE cx fid retR vm jenv nz offs loaded x rx alts
          let dExpr ← tOptBigE cx fid retR vm jenv nz offs loaded d
          tCaseBigE cx vx rx retR altExprs dExpr
        | none =>
          let vx ← bFreshLocal
          let loaded' : LoadedMap := (x, (vx, did)) :: loaded.filter (·.1 != x)
          let altExprs ← tAltsBigE cx fid retR vm jenv nz offs loaded' x rx alts
          let dExpr ← tOptBigE cx fid retR vm jenv nz offs loaded' d
          let ce ← tCaseBigE cx vx rx retR altExprs dExpr
          return letE vx (.load (vE nx)) ce
      else
        let altExprs ← tAltsBigE cx fid retR vm jenv nz offs loaded x rx alts
        let dExpr ← tOptBigE cx fid retR vm jenv nz offs loaded d
        tCaseBigE cx nx rx retR altExprs dExpr
    | _ =>
      let altExprs ← tAltsBigE cx fid retR vm jenv nz offs loaded x rx alts
      let dExpr ← tOptBigE cx fid retR vm jenv nz offs loaded d
      tCaseBigE cx nx rx retR altExprs dExpr
  | .ret a => tArgBigE cx vm a retR
  | .tcall f as => do
    let some fd := cx.base.P.fun? f | bLift (throw s!"unknown function {f}")
    unless f < cx.base.P.size do bLift (throw s!"function {f} outside program size")
    unless as.length == fd.params.length do bLift (throw s!"function {f}: arity mismatch")
    let paramReps := (fd.params.map (·.1)).map fun p => cx.varRep f p
    let gRet := cx.retRep f
    let argEs ← (as.zip paramReps).mapM fun (a, pr) => tArgBigE cx vm a pr
    coerceBigE cx gRet retR (callE (funName f) argEs)
  | .trap => bTrapE cx retR "trap"

def tAltsBigE (cx : BigCx) (fid : FunId) (retR : BigRep)
    (vm : BVarMap) (jenv : List BJEntry) (nz : List Var) (offs : OffMap) (loaded : LoadedMap)
    (scrut : Var) (scrutR : BigRep) : List Alt → BLowerM (List (CtorKey × Expr))
  | [] => pure []
  | .mk k b :: rest => do
    let nz' :=
      if (scrutR == .bigNat || scrutR.isFieldNat) && cx.base.P.known.natSucc == some k then
        if nz.contains scrut then nz else scrut :: nz
      else nz
    let be ← tCodeBigE cx fid retR vm jenv nz' offs loaded b
    let re ← tAltsBigE cx fid retR vm jenv nz offs loaded scrut scrutR rest
    return (k, be) :: re

def tOptBigE (cx : BigCx) (fid : FunId) (retR : BigRep)
    (vm : BVarMap) (jenv : List BJEntry) (nz : List Var) (offs : OffMap) (loaded : LoadedMap) :
    Option Code → BLowerM (Option Expr)
  | none => pure none
  | some c => do return some (← tCodeBigE cx fid retR vm jenv nz offs loaded c)

end

def tFunBigE (cx : BigCx) (fid : FunId) (fd : Fun)
    (ptrEqWrap? : Option PtrEqReflect.PtrEqWrapSpec := none) : BLowerM (List Fn) := do
  let paramReps := (fd.params.map (·.1)).map fun p => cx.varRep fid p
  let retR := cx.retRep fid
  for pr in paramReps do markBigRep pr
  markBigRep retR
  let paramNames ← bFreshLocals fd.params.length
  let vm := bBindVm [] (fd.params.map Prod.fst) (paramNames.zip paramReps)
  let initOffs : OffMap :=
    ((fd.params.map Prod.fst).zip (paramNames.zip paramReps)).filterMap fun (p, nm, r) =>
      match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none
  let prevLifted := (← get).base.lifted
  modify fun st => { st with base := { st.base with lifted := [] } }
  let body ← tCodeBigE cx fid retR vm [] [] initOffs [] fd.body
  let liftedHere := (← get).base.lifted
  modify fun st => { st with base := { st.base with lifted := prevLifted } }
  let params := (paramNames.zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r)
  let mainFn : Fn := {
    name := funName fid
    params
    result := cx.aiurTy retR
    body
    isInline := shouldInlineFun cx.base.P cx.base.sched fid fd
  }
  match ptrEqWrap? with
  | some w =>
    if paramNames.length == w.prefixLen + 2 then
      match paramNames.drop w.prefixLen with
      | [p0, p1] =>
        let wrapperFn : Fn := {
          name := funName fid
          params
          result := cx.aiurTy retR
          body := TypedLower.ptrEqWrapperBody w paramNames p0 p1
          isInline := false
        }
        let slowFn : Fn := {
          name := PtrEqReflect.slowFunName fid
          params
          result := cx.aiurTy retR
          body
          isInline := false
        }
        return wrapperFn :: slowFn :: liftedHere
      | _ => return mainFn :: liftedHere
    else return mainFn :: liftedHere
  | none => return mainFn :: liftedHere

def tEntryBigE (cx : BigCx) (i : Nat) (f : FunId) : BLowerM (Fn × Rep) := do
  let some fd := cx.base.P.fun? f | bLift (throw s!"export {i}: function {f} is missing")
  unless f < cx.base.P.size do bLift (throw s!"export {i}: function {f} outside program size")
  let paramReps := (fd.params.map (·.1)).map fun p => cx.varRep f p
  let retR := cx.retRep f
  let n := fd.params.length
  if n > 0 then
    bMark fun d => { d with needCheckU56 := true }
  let argExprs ← ((List.range n).zip paramReps).mapM fun (j, pr) => do
    let pName := entryParamName j
    let checked := seqE (callE "check_u56" [vE pName]) (vE pName)
    coerceBigE cx (.base (.nat natLimit)) pr checked
  return ({
    name := entryName i
    params := (List.range n).map fun j => (entryParamName j, (.field : Ty))
    result := cx.aiurTy retR
    body := callE (funName f) argExprs
    isInline := false
  }, retR.toBaseRep)

def bigDataDecls (cx : BigCx) : List Aiur.Generic.EnumDecl :=
  cx.base.cert.datas.zipIdx.filterMap fun (D, d) =>
    if cx.fast.validDataArr.getD d false then
      let cs := D.ctors.zipIdx.filterMap fun ((k, fl), ci) =>
        (cx.fast.ctorEntry? cx.base.P k).map fun (idx, e) =>
          let fieldTys := fl.zipIdx.map fun (sh, fi) =>
            let fr := cx.dataFieldRep d ci fi sh
            if cx.dataFieldNeedsPtr d fr then .ptr (cx.aiurTy fr) else cx.aiurTy fr
          ({ name := ctorNameOf idx e.key, fields := fieldTys } : Aiur.Generic.ConstructorDecl)
      some { name := dataName d, constructors := cs }
    else none

/-- Lower `(P, cert, sched)` with automatic flow-selective `BigNat` (`KernelPrim::Limbs`)
upgrade. When `inferBigNatPlan` finds no unbounded-growth `Nat` slots, delegates
directly to `TypedLower.lowerProgram` with zero overhead. -/
def lowerProgramWithBigNat (P : Program) (cert : ShapeCert)
    (sched : CircuitSchedule := {}) (fieldLower : Bool := true) : Except String (LoweredProgram × BigNatPlan) := do
  let feat := scanFeatures P
  let fast := buildFastRepEnv P cert feat
  let bigPlan := inferBigNatPlanFast P cert sched fast fieldLower
  if bigPlan.isEmpty then
    return (← TypedLower.lowerProgram P cert sched, .empty)
  unless allDistinct (P.ctors.map (·.key)) do
    throw "duplicate constructor key in constructor table"
  unless allDistinct (objCtorNames P) do
    throw "duplicate constructor name in constructor table"
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan, fast }
  let ptrEqCands := PtrEqReflect.discoverPtrEqCands P cert
  let repDataId (s : Shape) : Option Nat :=
    match fast.repOf s with | .data d => some d | _ => none
  let repEnumId (s : Shape) : Option IxCC.Src.CId :=
    match fast.repOf s with | .enum ind => some ind | _ => none
  let ptrEqWraps := PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId ptrEqCands
  let ((fns, entriesWithReps), st) ← (do
    for entry in cx.base.cert.datas.zipIdx do
      let D : IxCC.Shape.DataDecl CtorKey := entry.1
      let d : Nat := entry.2
      if cx.fast.validDataArr.getD d false then
        for ((_, fl), ci) in D.ctors.zipIdx do
          for (sh, fi) in fl.zipIdx do
            markBigRep (cx.dataFieldRep d ci fi sh)
    let fnGroups ← P.funList.mapM fun (f, fd) =>
      tFunBigE cx f fd (ptrEqWraps.find? (·.fid == f))
    let entries ← ((List.range P.exports.length).zip P.exports).mapM fun (i, f) => tEntryBigE cx i f
    pure (fnGroups.flatten, entries) : BLowerM _).run {}
  let d := st.base.demand
  let needBigNat := st.needBigNat
  let usesRangeCheck :=
    d.needCheckU56 || d.needCheckU16 || d.needCheckU24 || d.needSubBorrow56 ||
    d.needMul56 || d.needDivMod56
  let tier :=
    if !sched.demandLink then .u64
    else if d.needU64Bitwise || needBigNat then .u64
    else tableTier feat sched usesRangeCheck
  let usePair := tier == .u32 || tier == .u64
  let objUnboxHelpers : List Fn :=
    (if st.needKlimbsToObj || (d.needDataCoerce && needBigNat) then [klimbsSingleToObjFn, klimbsToObjFn] else []) ++
    (if st.needU64ToObj || (d.needDataCoerce && needBigNat) then [u64ToObjFn] else []) ++
    (if st.needObjToKlimbs || (d.needDataCoerce && needBigNat) then [objToKlimbsFn] else []) ++
    (if st.needObjToField || (d.needDataCoerce && needBigNat) then [objToFieldFn] else []) ++
    (if st.needObjToU32 || (d.needDataCoerce && needBigNat && d.needU32OfField) then [objToU32Fn] else []) ++
    (if st.needObjToU64 || (d.needDataCoerce && needBigNat) then [objToU64Fn] else []) ++
    (if st.needObjNatBeq then [objNatBeqFn] else []) ++
    (if st.needObjNatBle then [objNatBleFn] else []) ++
    (if st.needObjNatBlt then [objNatBltFn] else []) ++
    (if st.needObjNatPred then [objNatPredFn] else []) ++
    (if st.needObjNatAdd then [objAddNNFn, objNatAddFn] else []) ++
    (if st.needObjNatSub then [objNatSubFn] else []) ++
    (if st.needObjNatMul then [objMulU32Fn, objMulNNFn, objNatMulFn] else []) ++
    (if st.needObjNatDiv then [objDivNNFn, objNatDivFn] else []) ++
    (if st.needObjNatMod then [objModNNFn, objNatModFn] else []) ++
    (if st.needObjNatGcd then [objNatGcdFn] else []) ++
    (if st.needObjNatLand then [objNatBitFn "obj_nat_land" "UInt64::and" "KernelPrim::klimbs_land"] else []) ++
    (if st.needObjNatLor then [objNatBitFn "obj_nat_lor" "UInt64::or" "KernelPrim::klimbs_lor"] else []) ++
    (if st.needObjNatXor then [objNatBitFn "obj_nat_xor" "UInt64::xor" "KernelPrim::klimbs_xor"] else []) ++
    (if st.needObjNatShr then [objNatShrFn] else []) ++
    (if st.needObjLowU8 then [objLowU8Fn] else []) ++
    (if st.needObjLowU16 then [objLowU16Fn] else []) ++
    (if st.needObjLowU32 then [objLowU32Fn] else []) ++
    (if st.needObjLowU64 then [objLowU64Fn] else [])
  let helpers := demandedHelpers d usePair ++ objUnboxHelpers ++ bigDemandedDataCoerceFns cx needBigNat d
  let enums :=
    TypedLower.enumDecls cx.base ++
    bigDataDecls cx ++
    (if d.needBytes || d.needObj then [Lower.bytesEnumDecl] else []) ++
    (if d.needObj then
      [if needBigNat then objEnumDeclWithBigNat P else Lower.objEnumDecl P]
     else [])
  let fns := fns.map IxCC.AiurBackend.Peephole.rewriteFn
  return ({
    program := { functions := entriesWithReps.map Prod.fst ++ fns ++ helpers, enums }
    tier
    exportReps := entriesWithReps.map Prod.snd
    demand := d
    cert
    exportIsBigNat := P.exports.map fun f => cx.retRep f == .bigNat
  }, bigPlan)

/-! ## 4. Structured Limb Entrypoints (`tEntryBigLimbE`, `lowerProgramWithBigNatLimbEntry`) -/

/-- Structured limb entry wrapper: accepts `Lists::List<UInt64::U64>` directly for `.bigNat`
parameters (and `UInt64::U64`/`UInt32::U32` for `.w64`/`.w32` parameters) with NO `check_u56`
trap on `x ≥ 2^56`, and validated `< 2^56` `Field` inputs for bounded `.base (.nat _)` params.
Returns the exact `(Fn, BigRep)` preserving `.bigNat` return metadata! -/
def tEntryBigLimbE (cx : BigCx) (i : Nat) (f : FunId) : BLowerM (Fn × BigRep) := do
  let some fd := cx.base.P.fun? f | bLift (throw s!"export {i}: function {f} is missing")
  unless f < cx.base.P.size do bLift (throw s!"export {i}: function {f} outside program size")
  let paramReps := (fd.params.map (·.1)).map fun p => cx.varRep f p
  let retR := cx.retRep f
  markBigRep retR
  let n := fd.params.length
  let paramPairs ← ((List.range n).zip paramReps).mapM fun (j, pr) => do
    let pName := entryParamName j
    match pr with
    | .bigNat =>
      bMarkBigNat
      return ((pName, limbsTy), vE pName)
    | .base .w64 =>
      bMark fun d => { d with needU64Bitwise := true }
      return ((pName, u64Ty), vE pName)
    | .base .w32 =>
      return ((pName, u32Ty), vE pName)
    | _ =>
      bMark fun d => { d with needCheckU56 := true }
      let checked := seqE (callE "check_u56" [vE pName]) (vE pName)
      let ae ← coerceBigE cx (.base (.nat natLimit)) pr checked
      return ((pName, (.field : Ty)), ae)
  return ({
    name := entryName i
    params := paramPairs.map Prod.fst
    result := cx.aiurTy retR
    body := callE (funName f) (paramPairs.map Prod.snd)
    isInline := false
  }, retR)

/-- Lower `(P, cert)` using an explicit `bigPlan` and structured limb entrypoints
(`tEntryBigLimbE`), preserving exact `exportIsBigNat` return metadata for all exports. -/
def lowerProgramWithBigNatPlanLimbEntry (P : Program) (cert : ShapeCert)
    (bigPlan : BigNatPlan) (sched : CircuitSchedule := {}) :
    Except String (LoweredProgram × BigNatPlan) := do
  unless allDistinct (P.ctors.map (·.key)) do
    throw "duplicate constructor key in constructor table"
  unless allDistinct (objCtorNames P) do
    throw "duplicate constructor name in constructor table"
  let feat := scanFeatures P
  let fast := buildFastRepEnv P cert feat
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan, fast }
  let ptrEqCands := PtrEqReflect.discoverPtrEqCands P cert
  let repDataId (s : Shape) : Option Nat :=
    match fast.repOf s with | .data d => some d | _ => none
  let repEnumId (s : Shape) : Option IxCC.Src.CId :=
    match fast.repOf s with | .enum ind => some ind | _ => none
  let ptrEqWraps := PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId ptrEqCands
  let ((fns, entriesWithBigReps), st) ← (do
    for entry in cx.base.cert.datas.zipIdx do
      let D : IxCC.Shape.DataDecl CtorKey := entry.1
      let d : Nat := entry.2
      if cx.fast.validDataArr.getD d false then
        for ((_, fl), ci) in D.ctors.zipIdx do
          for (sh, fi) in fl.zipIdx do
            markBigRep (cx.dataFieldRep d ci fi sh)
    let fnGroups ← P.funList.mapM fun (f, fd) =>
      tFunBigE cx f fd (ptrEqWraps.find? (·.fid == f))
    let entries ← ((List.range P.exports.length).zip P.exports).mapM fun (i, f) => tEntryBigLimbE cx i f
    pure (fnGroups.flatten, entries) : BLowerM _).run {}
  let d := st.base.demand
  let needBigNat := st.needBigNat
  let usesRangeCheck :=
    d.needCheckU56 || d.needCheckU16 || d.needCheckU24 || d.needSubBorrow56 ||
    d.needMul56 || d.needDivMod56
  let tier :=
    if !sched.demandLink then .u64
    else if d.needU64Bitwise || needBigNat then .u64
    else tableTier feat sched usesRangeCheck
  let usePair := tier == .u32 || tier == .u64
  let objUnboxHelpers : List Fn :=
    (if st.needKlimbsToObj || (d.needDataCoerce && needBigNat) then [klimbsSingleToObjFn, klimbsToObjFn] else []) ++
    (if st.needU64ToObj || (d.needDataCoerce && needBigNat) then [u64ToObjFn] else []) ++
    (if st.needObjToKlimbs || (d.needDataCoerce && needBigNat) then [objToKlimbsFn] else []) ++
    (if st.needObjToField || (d.needDataCoerce && needBigNat) then [objToFieldFn] else []) ++
    (if st.needObjToU32 || (d.needDataCoerce && needBigNat && d.needU32OfField) then [objToU32Fn] else []) ++
    (if st.needObjToU64 || (d.needDataCoerce && needBigNat) then [objToU64Fn] else []) ++
    (if st.needObjNatBeq then [objNatBeqFn] else []) ++
    (if st.needObjNatBle then [objNatBleFn] else []) ++
    (if st.needObjNatBlt then [objNatBltFn] else []) ++
    (if st.needObjNatPred then [objNatPredFn] else []) ++
    (if st.needObjNatAdd then [objAddNNFn, objNatAddFn] else []) ++
    (if st.needObjNatSub then [objNatSubFn] else []) ++
    (if st.needObjNatMul then [objMulU32Fn, objMulNNFn, objNatMulFn] else []) ++
    (if st.needObjNatDiv then [objDivNNFn, objNatDivFn] else []) ++
    (if st.needObjNatMod then [objModNNFn, objNatModFn] else []) ++
    (if st.needObjNatGcd then [objNatGcdFn] else []) ++
    (if st.needObjNatLand then [objNatBitFn "obj_nat_land" "UInt64::and" "KernelPrim::klimbs_land"] else []) ++
    (if st.needObjNatLor then [objNatBitFn "obj_nat_lor" "UInt64::or" "KernelPrim::klimbs_lor"] else []) ++
    (if st.needObjNatXor then [objNatBitFn "obj_nat_xor" "UInt64::xor" "KernelPrim::klimbs_xor"] else []) ++
    (if st.needObjNatShr then [objNatShrFn] else []) ++
    (if st.needObjLowU8 then [objLowU8Fn] else []) ++
    (if st.needObjLowU16 then [objLowU16Fn] else []) ++
    (if st.needObjLowU32 then [objLowU32Fn] else []) ++
    (if st.needObjLowU64 then [objLowU64Fn] else [])
  let helpers := demandedHelpers d usePair ++ objUnboxHelpers ++ bigDemandedDataCoerceFns cx needBigNat d
  let enums :=
    TypedLower.enumDecls cx.base ++
    bigDataDecls cx ++
    (if d.needBytes || d.needObj then [Lower.bytesEnumDecl] else []) ++
    (if d.needObj then
      [if needBigNat then objEnumDeclWithBigNat P else Lower.objEnumDecl P]
     else [])
  let fns := fns.map IxCC.AiurBackend.Peephole.rewriteFn
  return ({
    program := { functions := entriesWithBigReps.map Prod.fst ++ fns ++ helpers, enums }
    tier
    exportReps := entriesWithBigReps.map fun (_, r) => r.toBaseRep
    demand := d
    cert
    exportIsBigNat := P.exports.map fun f => cx.retRep f == .bigNat
  }, bigPlan)

/-- Lower `(P, cert)` with sound `BigNatPlan` inference (defaulting to `inferBigNatPlanSound`,
or an explicit override such as `some (inferBigNatPlanAll P cert)`) and structured limb
entrypoints (`tEntryBigLimbE`). -/
def lowerProgramWithBigNatLimbEntry (P : Program) (cert : ShapeCert)
    (sched : CircuitSchedule := {}) (plan? : Option BigNatPlan := none) :
    Except String (LoweredProgram × BigNatPlan) :=
  lowerProgramWithBigNatPlanLimbEntry P cert (plan?.getD (inferBigNatPlanSound P cert)) sched

/-! ## 5. Return Metadata Lemmas (`S4-06`) & Forward-Lowerability Checkers (`S4-02`) -/

/-- Exact `BigRep` assigned to variable `x` of function `f` under `(P, cert, plan)`. -/
def varBigRep (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (f : FunId) (x : Var) : BigRep :=
  let fast := buildFastRepEnv P cert (scanFeatures P)
  let r := fast.repOf ((cert.fn f).var x)
  match r with
  | .nat _ => if plan.isBigVar f x then .bigNat else .base r
  | _ => .base r

/-- Exact `BigRep` assigned to function `f`'s return value under `(P, cert, plan)`. -/
def retBigRep (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (f : FunId) : BigRep :=
  let fast := buildFastRepEnv P cert (scanFeatures P)
  let r := fast.repOf (cert.fn f).ret
  match r with
  | .nat _ => if plan.isBigRet f then .bigNat else .base r
  | _ => .base r

theorem BigNatPlan.empty_isBigRet (f : FunId) : BigNatPlan.empty.isBigRet f = false := by
  simp [BigNatPlan.empty, BigNatPlan.isBigRet]

theorem retBigRep_empty_ne_bigNat (P : Program) (cert : ShapeCert) (f : FunId) :
    retBigRep P cert .empty f ≠ .bigNat := by
  unfold retBigRep
  dsimp only
  cases h : (buildFastRepEnv P cert (scanFeatures P)).repOf (cert.fn f).ret <;>
    simp [BigNatPlan.empty_isBigRet]

/-- On any non-empty `BigNatPlan`, `lowerProgramWithBigNat` populates `lp.exportIsBigNat`
with exact length `P.exports.length`. -/
theorem lowerProgramWithBigNat_exportIsBigNat_length
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    (h : lowerProgramWithBigNat P cert sched = .ok (lp, plan))
    (hne : plan.isEmpty = false) :
    lp.exportIsBigNat.length = P.exports.length := by
  unfold lowerProgramWithBigNat at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hE : (inferBigNatPlanFast P cert sched
      (buildFastRepEnv P cert (scanFeatures P))).isEmpty with
  | true =>
    simp only [hE, ↓reduceIte] at h
    cases htl : TypedLower.lowerProgram P cert sched with
    | error _ => simp [htl] at h
    | ok lp0 =>
      simp only [htl, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      have hemp : BigNatPlan.empty.isEmpty = true := rfl
      rw [hemp] at hne
      cases hne
  | false =>
    simp only [hE, Bool.false_eq_true, ↓reduceIte] at h
    repeat (split at h)
    all_goals first
      | (cases h; done)
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, _⟩ := h
         exact List.length_map _)

/-- Exact per-export `.bigNat` return metadata for `lowerProgramWithBigNat` (both empty-plan
fast path and non-empty `BigNat` path): `lp.exportIsBigNat[i]? = some true` iff
`retBigRep P cert plan f = .bigNat`. -/
theorem exportIsBigNat_getElem?_iff
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    (h : lowerProgramWithBigNat P cert sched = .ok (lp, plan))
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f) :
    lp.exportIsBigNat[i]? = some true ↔ retBigRep P cert plan f = .bigNat := by
  unfold lowerProgramWithBigNat at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hE : (inferBigNatPlanFast P cert sched
      (buildFastRepEnv P cert (scanFeatures P))).isEmpty with
  | true =>
    simp only [hE, ↓reduceIte] at h
    cases htl : TypedLower.lowerProgram P cert sched with
    | error _ => simp [htl] at h
    | ok lp0 =>
      simp only [htl, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [TypedLower.lowerProgram_exportIsBigNat htl]
      simp [retBigRep_empty_ne_bigNat]
  | false =>
    simp only [hE, Bool.false_eq_true, ↓reduceIte] at h
    repeat (split at h)
    all_goals first
      | (cases h; done)
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, rfl⟩ := h
         simp only [List.getElem?_map, hexp, Option.map_some, Option.some.injEq, beq_iff_eq]
         rfl)

/-- Unconditional export metadata length for `lowerProgramWithBigNatLimbEntry`. -/
theorem lowerProgramWithBigNatLimbEntry_exportIsBigNat_length
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {plan? : Option BigNatPlan}
    {lp : LoweredProgram} {plan : BigNatPlan}
    (h : lowerProgramWithBigNatLimbEntry P cert sched plan? = .ok (lp, plan)) :
    lp.exportIsBigNat.length = P.exports.length := by
  unfold lowerProgramWithBigNatLimbEntry lowerProgramWithBigNatPlanLimbEntry at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat (split at h)
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, _⟩ := h
       exact List.length_map _)

/-- Unconditional per-export `.bigNat` return metadata characterization for
`lowerProgramWithBigNatLimbEntry`. -/
theorem lowerProgramWithBigNatLimbEntry_exportIsBigNat_getElem?_iff
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {plan? : Option BigNatPlan}
    {lp : LoweredProgram} {plan : BigNatPlan}
    (h : lowerProgramWithBigNatLimbEntry P cert sched plan? = .ok (lp, plan))
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f) :
    lp.exportIsBigNat[i]? = some true ↔ retBigRep P cert plan f = .bigNat := by
  unfold lowerProgramWithBigNatLimbEntry lowerProgramWithBigNatPlanLimbEntry at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat (split at h)
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       simp only [List.getElem?_map, hexp, Option.map_some, Option.some.injEq, beq_iff_eq]
       rfl)

/-! ### Decidable `overflowFree`, `noNarrowingCoerceBig`, and `forwardLowerable` -/

private def bigArgRepOf (cx : BigCx) (f : FunId) : Arg → BigRep
  | .var x => cx.varRep f x
  | .lit (.nat n) => if n < natLimit then .base (.nat (n + 1)) else .bigNat
  | .lit (.str _) => .base .obj
  | .erased => .base .irr

private def isBoolTargetBig : BigRep → Bool
  | .base (.enum _) | .base .obj => true
  | _ => false

/-- Whether coercing `fromR` to `toR` via `coerceBigE` is guaranteed non-narrowing and
non-trapping (ruling out `klimbs_to_field`/`klimbs_to_u32`/`klimbs_to_u64`, `check_u8`/`check_u16`
narrowing, `UInt64::to_field` wraparound, and `obj_to_field`/`obj_to_u32`/`obj_to_u64`). -/
def isSafeCoerceBig (fromR toR : BigRep) : Bool :=
  if fromR == toR then true
  else match fromR, toR with
    | .bigNat, .base .obj => true
    | .bigNat, _ => false
    | .base (.nat _), .bigNat | .base .w8, .bigNat | .base .w16, .bigNat
    | .base .w32, .bigNat | .base .w64, .bigNat | .base .obj, .bigNat => true
    | .base (.nat a), .base (.nat b) => decide (min a natLimit ≤ min b natLimit)
    | .base .w8, .base (.nat b) => decide (256 ≤ min b natLimit)
    | .base .w16, .base (.nat b) => decide (65536 ≤ min b natLimit)
    | .base .w32, .base (.nat b) => decide (2 ^ 32 ≤ min b natLimit)
    | .base .w8, .base .w16 | .base .w8, .base .w32 | .base .w8, .base .w64
    | .base .w16, .base .w32 | .base .w16, .base .w64
    | .base .w32, .base .w64 => true
    | .base (.nat a), .base .w8 => decide (min a natLimit ≤ 256)
    | .base (.nat a), .base .w16 => decide (min a natLimit ≤ 65536)
    | .base (.nat a), .base .w32 => decide (min a natLimit ≤ 2 ^ 32)
    | .base (.nat _), .base .w64 => true
    | .base .irr, .base .obj | .base (.nat _), .base .obj | .base .w8, .base .obj
    | .base .w16, .base .obj | .base .w32, .base .obj | .base .w64, .base .obj
    | .base (.enum _), .base .obj | .base (.data _), .base .obj => true
    | .base .obj, .base .irr | .base .obj, .base (.enum _) | .base .obj, .base (.data _) => true
    | _, _ => false

private def isSafeArgCoerceBig (cx : BigCx) (f : FunId) (a : Arg) (target : BigRep) : Bool :=
  match a, target with
  | .lit (.nat _), .bigNat => true
  | .lit (.nat n), .base .w64 => decide (n < 2 ^ 64)
  | _, _ => isSafeCoerceBig (bigArgRepOf cx f a) target

private def litFitsBigTarget (a : Arg) (target : BigRep) : Bool :=
  match a, target with
  | .lit (.nat _), .bigNat => true
  | .lit (.nat n), .base .w64 => decide (n < 2 ^ 64)
  | .lit (.nat n), .base .w32 => decide (n < 2 ^ 32)
  | .lit (.nat n), .base .w16 => decide (n < 65536)
  | .lit (.nat n), .base .w8 => decide (n < 256)
  | .lit (.nat n), .base (.nat b) => decide (n < min b natLimit)
  | .lit (.nat n), .base .obj => decide (n < natLimit)
  | _, _ => true

private def overflowFreePrim (cx : BigCx) (f : FunId) (op : Prim) (as : List Arg)
    (target : BigRep) : Bool :=
  let hasBigOrW64OrObj := as.any fun a =>
    match bigArgRepOf cx f a with
    | .bigNat | .base .w64 | .base .obj => true
    | _ => false
  match op with
  | .natAdd =>
    match as with
    | [a, b] =>
      if target == .bigNat then true
      else if hasBigOrW64OrObj then false
      else
        let ra := bigArgRepOf cx f a
        let rb := bigArgRepOf cx f b
        ra.isFieldNat && rb.isFieldNat &&
        (ra.fieldBound + rb.fieldBound ≤ natLimit ||
         TypedLower.isLitNat 0 a || TypedLower.isLitNat 0 b)
    | _ => false
  | .natMul =>
    match as with
    | [a, b] =>
      if target == .bigNat then true
      else if hasBigOrW64OrObj then false
      else
        let ra := bigArgRepOf cx f a
        let rb := bigArgRepOf cx f b
        ra.isFieldNat && rb.isFieldNat &&
        (ra.fieldBound * rb.fieldBound ≤ natLimit ||
         TypedLower.isLitNat 0 a || TypedLower.isLitNat 0 b ||
         TypedLower.isLitNat 1 a || TypedLower.isLitNat 1 b)
    | _ => false
  | .natPow =>
    match as with
    | [a, b] =>
      if target == .bigNat then true
      else if hasBigOrW64OrObj then false
      else
        let ra := bigArgRepOf cx f a
        let rb := bigArgRepOf cx f b
        ra.isFieldNat && rb.isFieldNat &&
        (TypedLower.isLitNat 0 b || TypedLower.isLitNat 1 b ||
         TypedLower.isLitNat 0 a || TypedLower.isLitNat 1 a)
    | _ => false
  | .natShl =>
    match as with
    | [a, b] =>
      if target == .bigNat then true
      else if hasBigOrW64OrObj then false
      else
        let ra := bigArgRepOf cx f a
        let rb := bigArgRepOf cx f b
        ra.isFieldNat && rb.isFieldNat &&
        (TypedLower.isLitNat 0 a || TypedLower.isLitNat 0 b ||
         match b with
         | .lit (.nat k) => k < 56 && ra.fieldBound * (2 ^ k) ≤ natLimit
         | _ => false)
    | _ => false
  | .natPred =>
    match as with
    | [a] =>
      if target == .bigNat then true
      else !hasBigOrW64OrObj && (bigArgRepOf cx f a).isFieldNat
    | _ => false
  | .natSub | .natDiv | .natMod | .natGcd | .natLand | .natLor | .natXor | .natShr =>
    match as with
    | [a, b] =>
      if target == .bigNat then true
      else !hasBigOrW64OrObj && (bigArgRepOf cx f a).isFieldNat && (bigArgRepOf cx f b).isFieldNat
    | _ => false
  | .natBeq | .natBle | .natBlt =>
    match as with
    | [_, _] => isBoolTargetBig target
    | _ => false
  | .word w wop =>
    let wr : BigRep := .base (wordRepOf w)
    match wop, as with
    | .ofNat, [a] =>
      match a with
      | .lit (.nat _) => true
      | _ =>
        match bigArgRepOf cx f a with
        | .bigNat | .base .w64 | .base .w32 | .base .w16 | .base .w8 | .base (.nat _) | .base .obj => true
        | _ => false
    | .toNat, [a] =>
      litFitsBigTarget a wr &&
      match w with
      | .w64 => target == .bigNat || target == .base .w64 || target == .base .obj
      | _ => true
    | .convert w', [a] =>
      litFitsBigTarget a wr &&
      match w' with
      | .w64 => target == .bigNat || target == .base .w64 || target == .base .obj
      | _ => true
    | _, _ =>
      as.all (litFitsBigTarget · wr) &&
      (if wop.isDecision then isBoolTargetBig target
       else match w with
         | .w64 => target == .bigNat || target == .base .w64 || target == .base .obj
         | _ => true)
  | .arr _ => false

mutual

private def overflowFreeCode (cx : BigCx) (f : FunId) (retR : BigRep)
    (jps : List (JoinId × List Var)) : Code → Bool
  | .bind y r k =>
    let target := cx.varRep f y
    let rhsOk : Bool := match r with
      | .arg a =>
        litFitsBigTarget a target &&
        (match bigArgRepOf cx f a, target with
         | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
         | _, _ => true)
      | .prim op as => overflowFreePrim cx f op as target
      | .ctor c as =>
        match target with
        | .base (.data d) =>
          match cx.fast.datasArr[d]? with
          | some D =>
            match dataCtorIdx D c.key with
            | some (ci, fl) =>
              as.length == fl.length &&
              ((as.zip fl).zipIdx).all fun ((a, sh), fi) =>
                let fr := cx.dataFieldRep d ci fi sh
                litFitsBigTarget a fr &&
                (match bigArgRepOf cx f a, fr with
                 | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
                 | _, _ => true)
            | none => false
          | none => false
        | .base (.nat _) =>
          if cx.base.P.known.natSucc == some c.key then
            match as with
            | [a] =>
              let ra := bigArgRepOf cx f a
              ra.isFieldNat && ra.fieldBound < natLimit
            | _ => false
          else true
        | .base (.enum _) => as.isEmpty
        | _ => as.all (litFitsBigTarget · (.base .obj))
      | .proj z c i =>
        match cx.varRep f z with
        | .bigNat => target == .bigNat || target == .base .obj
        | .base (.data d) =>
          match cx.fast.datasArr[d]? with
          | some D =>
            match dataCtorIdx D c with
            | some (ci, fl) =>
              match fl[i]? with
              | some sh =>
                match cx.dataFieldRep d ci i sh, target with
                | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
                | _, _ => true
              | none => false
            | none => false
          | none => false
        | _ => true
      | .call g as =>
        match cx.base.P.fun? g with
        | some gfd =>
          as.length == gfd.params.length &&
          ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
            let pr := cx.varRep g gp
            litFitsBigTarget a pr &&
            (match bigArgRepOf cx f a, pr with
             | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
             | _, _ => true)) &&
          (match cx.retRep g, target with
           | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
           | _, _ => true)
        | none => false
    rhsOk && overflowFreeCode cx f retR jps k
  | .jp j ps _ b k =>
    let jps' := (j, ps) :: jps
    overflowFreeCode cx f retR jps' b && overflowFreeCode cx f retR jps' k
  | .jmp j as =>
    match jps.lookup j with
    | some ps =>
      as.length == ps.length &&
      (ps.zip as).all fun (p, a) =>
        let pr := cx.varRep f p
        litFitsBigTarget a pr &&
        (match bigArgRepOf cx f a, pr with
         | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
         | _, _ => true)
    | none => false
  | .case _ alts d =>
    overflowFreeAlts cx f retR jps alts && overflowFreeOpt cx f retR jps d
  | .ret a =>
    litFitsBigTarget a retR &&
    (match bigArgRepOf cx f a, retR with
     | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
     | _, _ => true)
  | .tcall g as =>
    match cx.base.P.fun? g with
    | some gfd =>
      as.length == gfd.params.length &&
      ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
        let pr := cx.varRep g gp
        litFitsBigTarget a pr &&
        (match bigArgRepOf cx f a, pr with
         | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
         | _, _ => true)) &&
      (match cx.retRep g, retR with
       | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
       | _, _ => true)
    | none => false
  | .trap => true

private def overflowFreeAlts (cx : BigCx) (f : FunId) (retR : BigRep)
    (jps : List (JoinId × List Var)) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    overflowFreeCode cx f retR jps b && overflowFreeAlts cx f retR jps rest

private def overflowFreeOpt (cx : BigCx) (f : FunId) (retR : BigRep)
    (jps : List (JoinId × List Var)) : Option Code → Bool
  | none => true
  | some c => overflowFreeCode cx f retR jps c

end

/-- Sound decidable overflow checker for `(P, cert, plan)`: verifies that NO `.base (.nat _)`
slot can overflow `2^56` (`natLimit`) — every potentially overflowing `natAdd`/`natMul`/
`natPow`/`natShl`, literal `≥ 2^56`, and `.word .w64 .toNat` is lowered as `.bigNat` (or
statically bounded `< 2^56`). -/
def overflowFree (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Bool :=
  let feat := scanFeatures P
  let fast := buildFastRepEnv P cert feat
  let cx : BigCx := { base := { P, cert, feat, sched := {} }, bigPlan := plan, fast }
  P.funList.all fun (f, fd) => overflowFreeCode cx f (cx.retRep f) [] fd.body

private def noNarrowPrimBig (cx : BigCx) (f : FunId) (op : Prim) (as : List Arg)
    (target : BigRep) : Bool :=
  let hasBig := as.any fun a => bigArgRepOf cx f a == .bigNat
  let hasW64 := as.any fun a => bigArgRepOf cx f a == .base .w64
  let hasObj := as.any fun a => bigArgRepOf cx f a == .base .obj
  match op with
  | .natPred | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natPow | .natGcd
  | .natLand | .natLor | .natXor | .natShl | .natShr =>
    if target == .bigNat || hasBig || hasW64 ||
       ((op == .natPow || op == .natShl) && hasObj) then
      as.all (isSafeArgCoerceBig cx f · .bigNat) && isSafeCoerceBig .bigNat target
    else if hasObj then
      as.all (isSafeArgCoerceBig cx f · (.base .obj)) && isSafeCoerceBig (.base .obj) target
    else
      let outB : Nat := match op, as with
        | .natPred, [a] => (bigArgRepOf cx f a).fieldBound
        | .natSub, [a, _] | .natDiv, [a, _] | .natShr, [a, _] => (bigArgRepOf cx f a).fieldBound
        | .natAdd, [a, b] =>
          let ba := (bigArgRepOf cx f a).fieldBound
          let bb := (bigArgRepOf cx f b).fieldBound
          if ba + bb ≤ natLimit then ba + bb else natLimit
        | .natMul, [a, b] =>
          let ba := (bigArgRepOf cx f a).fieldBound
          let bb := (bigArgRepOf cx f b).fieldBound
          if ba * bb ≤ natLimit then ba * bb else natLimit
        | .natLand, [a, b] | .natLor, [a, b] | .natXor, [a, b] =>
          if (bigArgRepOf cx f a).fieldBound ≤ 256 && (bigArgRepOf cx f b).fieldBound ≤ 256 then
            256
          else natLimit
        | _, _ => natLimit
      as.all (isSafeArgCoerceBig cx f · (.base (.nat natLimit))) &&
      isSafeCoerceBig (.base (.nat outB)) target
  | .natBeq | .natBle | .natBlt =>
    if hasBig then
      as.all (isSafeArgCoerceBig cx f · .bigNat) && isBoolTargetBig target
    else if hasObj then
      as.all (isSafeArgCoerceBig cx f · (.base .obj)) && isBoolTargetBig target
    else if hasW64 then
      as.all (isSafeArgCoerceBig cx f · (.base .w64)) && isBoolTargetBig target
    else
      as.all (isSafeArgCoerceBig cx f · (.base (.nat natLimit))) && isBoolTargetBig target
  | .word w wop =>
    let wr : BigRep := .base (wordRepOf w)
    match wop, as with
    | .ofNat, [_] =>
      -- Modular `word.w.ofNat` uses `klimbs_low_u*` on `.bigNat` and low-byte slice on `.w64`
      -- (never trapping narrowing!); only check the output coercion to `target`.
      isSafeCoerceBig wr target
    | .toNat, [a] =>
      isSafeArgCoerceBig cx f a wr && isSafeCoerceBig wr target
    | .convert w', [a] =>
      isSafeArgCoerceBig cx f a wr && isSafeCoerceBig (.base (wordRepOf w')) target
    | _, _ =>
      as.all (isSafeArgCoerceBig cx f · wr) &&
      (if wop.isDecision then isBoolTargetBig target else isSafeCoerceBig wr target)
  | .arr _ => false

mutual

private def noNarrowCodeBig (cx : BigCx) (f : FunId) (retR : BigRep)
    (jps : List (JoinId × List Var)) : Code → Bool
  | .bind y r k =>
    let target := cx.varRep f y
    let rhsOk : Bool := match r with
      | .arg a => isSafeArgCoerceBig cx f a target
      | .prim op as => noNarrowPrimBig cx f op as target
      | .ctor c as =>
        match target with
        | .base (.enum _) => as.isEmpty
        | .base (.data d) =>
          match cx.fast.datasArr[d]? with
          | some D =>
            match dataCtorIdx D c.key with
            | some (ci, fl) =>
              as.length == fl.length &&
              ((as.zip fl).zipIdx).all fun ((a, sh), fi) =>
                isSafeArgCoerceBig cx f a (cx.dataFieldRep d ci fi sh)
            | none => false
          | none => false
        | _ =>
          as.all (isSafeArgCoerceBig cx f · (.base .obj)) &&
          isSafeCoerceBig (.base .obj) target
      | .proj z c i =>
        match cx.varRep f z with
        | .bigNat => isSafeCoerceBig .bigNat target
        | .base (.nat b) => isSafeCoerceBig (.base (.nat (min b natLimit))) target
        | .base .w8 => isSafeCoerceBig (.base (.nat 256)) target
        | .base .w16 => isSafeCoerceBig (.base (.nat 65536)) target
        | .base (.data d) =>
          match cx.fast.datasArr[d]? with
          | some D =>
            match dataCtorIdx D c with
            | some (ci, fl) =>
              match fl[i]? with
              | some sh => isSafeCoerceBig (cx.dataFieldRep d ci i sh) target
              | none => false
            | none => false
          | none => false
        | .base .obj => isSafeCoerceBig (.base .obj) target
        | _ => false
      | .call g as =>
        match cx.base.P.fun? g with
        | some gfd =>
          as.length == gfd.params.length &&
          ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
            isSafeArgCoerceBig cx f a (cx.varRep g gp)) &&
          isSafeCoerceBig (cx.retRep g) target
        | none => false
    rhsOk && noNarrowCodeBig cx f retR jps k
  | .jp j ps _ b k =>
    let jps' := (j, ps) :: jps
    noNarrowCodeBig cx f retR jps' b && noNarrowCodeBig cx f retR jps' k
  | .jmp j as =>
    match jps.lookup j with
    | some ps =>
      as.length == ps.length &&
      (ps.zip as).all fun (p, a) => isSafeArgCoerceBig cx f a (cx.varRep f p)
    | none => false
  | .case _ alts d =>
    noNarrowAltsBig cx f retR jps alts && noNarrowOptBig cx f retR jps d
  | .ret a => isSafeArgCoerceBig cx f a retR
  | .tcall g as =>
    match cx.base.P.fun? g with
    | some gfd =>
      as.length == gfd.params.length &&
      ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
        isSafeArgCoerceBig cx f a (cx.varRep g gp)) &&
      isSafeCoerceBig (cx.retRep g) retR
    | none => false
  | .trap => true

private def noNarrowAltsBig (cx : BigCx) (f : FunId) (retR : BigRep)
    (jps : List (JoinId × List Var)) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    noNarrowCodeBig cx f retR jps b && noNarrowAltsBig cx f retR jps rest

private def noNarrowOptBig (cx : BigCx) (f : FunId) (retR : BigRep)
    (jps : List (JoinId × List Var)) : Option Code → Bool
  | none => true
  | some c => noNarrowCodeBig cx f retR jps c

end

/-- Decidable check that `coerceBigE` never emits an unguarded trapping narrowing coercion
(`.bigNat → .base (.nat _)/.w8/.w16/.w32/.w64`, `.w64 → .base (.nat _)/.w8/.w16/.w32`,
`.obj → .base (.nat _)/.w8/.w16/.w32/.w64`, or narrowing field bounds) anywhere in `(P, cert, plan)`. -/
def noNarrowingCoerceBig (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Bool :=
  let feat := scanFeatures P
  let fast := buildFastRepEnv P cert feat
  let cx : BigCx := { base := { P, cert, feat, sched := {} }, bigPlan := plan, fast }
  P.funList.all fun (f, fd) => noNarrowCodeBig cx f (cx.retRep f) [] fd.body

/-- Combined decidable forward-lowerability gate for `BigNatLower`:
no `Prim.arr`, every valid inductive data type is inhabited by a terminating base constructor,
no 56-bit `Field` overflow, and no trapping narrowing coercions. -/
def forwardLowerable (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Bool :=
  TypedLower.typedNoArrPrims P &&
  TypedLower.typedInhabitedDataOk P cert &&
  overflowFree P cert plan &&
  noNarrowingCoerceBig P cert plan

/-- Alias for `forwardLowerable`. -/
abbrev ForwardLowerable := forwardLowerable

/-! ## 6. Unit Tests (`#guard`) for `S4-02` & `S4-06` -/

section SemanticFixTests

private def mkTestVars (vs : List (Var × Shape)) : IxCC.Src.NatMap Shape :=
  vs.foldl (fun m (x, s) => m.insert x s) .leaf

private def testKnownNat : IxCC.Lam.Known :=
  { natZero := some (.src 0), natSucc := some (.src 1) }

private def testNatCtors : List IxCC.Lam.CtorInfo :=
  [{ key := .src 0, tag := 0, arity := 0 },
   { key := .src 1, tag := 1, arity := 1 }]

/-- Test 1: Acyclic `f(x) = x * x` (`natMul`). -/
private def testSqProg : Program :=
  let fd : Fun := {
    key := .const 0 []
    params := [(0, .tobj)]
    body := .bind 1 (.prim .natMul [.var 0, .var 0]) (.ret (.var 1))
    vars := 2
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testNatCtors
    known := testKnownNat }

private def testSqCert : ShapeCert :=
  let fsh : FunShapes := { params := [.nat], ret := .nat, vars := mkTestVars [(0, .nat), (1, .nat)] }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh }

#guard (inferBigNatPlanSound testSqProg testSqCert).isBigVar 0 1 == true
#guard (inferBigNatPlanSound testSqProg testSqCert).isBigRet 0 == true
#guard overflowFree testSqProg testSqCert (inferBigNatPlanSound testSqProg testSqCert) == true
#guard noNarrowingCoerceBig testSqProg testSqCert (inferBigNatPlanSound testSqProg testSqCert) == true
#guard forwardLowerable testSqProg testSqCert (inferBigNatPlanSound testSqProg testSqCert) == true
#guard (inferBigNatPlanAll testSqProg testSqCert).isBigVar 0 0 == true
#guard (inferBigNatPlanAll testSqProg testSqCert).isBigVar 0 1 == true
#guard (inferBigNatPlanAll testSqProg testSqCert).isBigRet 0 == true
#guard overflowFree testSqProg testSqCert (inferBigNatPlanAll testSqProg testSqCert) == true
#guard forwardLowerable testSqProg testSqCert (inferBigNatPlanAll testSqProg testSqCert) == true
-- Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` on `x * x`!
#guard overflowFree testSqProg testSqCert .empty == false
#guard TypedLower.typedOverflowFree testSqProg testSqCert == false

/-- Test 2: Cyclic `fib(n)` (`natAdd`). -/
private def testFibProg : Program :=
  let body : Code :=
    .case 0
      [.mk (.src 0) (.ret (.lit (.nat 0))),
       .mk (.src 1)
         (.bind 1 (.proj 0 (.src 1) 0) <|
          .case 1
            [.mk (.src 0) (.ret (.lit (.nat 1))),
             .mk (.src 1)
               (.bind 2 (.proj 1 (.src 1) 0) <|
                .bind 3 (.call 0 [.var 1]) <|
                .bind 4 (.call 0 [.var 2]) <|
                .bind 5 (.prim .natAdd [.var 3, .var 4]) <|
                .ret (.var 5))]
            none)]
      none
  let fd : Fun := {
    key := .const 1 []
    params := [(0, .tobj)]
    body := body
    vars := 6
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testNatCtors
    known := testKnownNat }

private def testFibCert : ShapeCert :=
  let fsh : FunShapes :=
    { params := [.nat], ret := .nat
      vars := mkTestVars [(0, .nat), (1, .nat), (2, .nat), (3, .nat), (4, .nat), (5, .nat)] }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh }

#guard (inferBigNatPlanSound testFibProg testFibCert).isBigVar 0 5 == true
#guard (inferBigNatPlanSound testFibProg testFibCert).isBigRet 0 == true
#guard overflowFree testFibProg testFibCert (inferBigNatPlanSound testFibProg testFibCert) == true
#guard noNarrowingCoerceBig testFibProg testFibCert (inferBigNatPlanSound testFibProg testFibCert) == true
#guard forwardLowerable testFibProg testFibCert (inferBigNatPlanSound testFibProg testFibCert) == true
#guard overflowFree testFibProg testFibCert (inferBigNatPlanAll testFibProg testFibCert) == true
#guard forwardLowerable testFibProg testFibCert (inferBigNatPlanAll testFibProg testFibCert) == true
#guard overflowFree testFibProg testFibCert .empty == false

/-- Test 3: `tEntryBigLimbE` lowers `f(x : .bigNat) = x` with `Lists::List<UInt64::U64>`
input and NO `check_u56`, and preserves `exportIsBigNat = [true]`. -/
private def testIdBigProg : Program :=
  let fd : Fun := {
    key := .const 2 []
    params := [(0, .tobj)]
    body := .ret (.var 0)
    vars := 1
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testNatCtors
    known := testKnownNat }

private def testIdBigCert : ShapeCert :=
  let fsh : FunShapes := { params := [.nat], ret := .nat, vars := mkTestVars [(0, .nat)] }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh }

private def testIdBigAllPlan : BigNatPlan := inferBigNatPlanAll testIdBigProg testIdBigCert

private def testIdLimbEntryOk : Bool :=
  let feat := scanFeatures testIdBigProg
  let fast := buildFastRepEnv testIdBigProg testIdBigCert feat
  let cx : BigCx := {
    base := { P := testIdBigProg, cert := testIdBigCert, feat, sched := {} }
    bigPlan := testIdBigAllPlan
    fast
  }
  match (tEntryBigLimbE cx 0 0).run {} with
  | .ok ((entryFn, retR), st) =>
    entryFn.params == [(entryParamName 0, limbsTy)] &&
    entryFn.result == limbsTy &&
    entryFn.body == callE (funName 0) [vE (entryParamName 0)] &&
    retR == .bigNat &&
    !st.base.demand.needCheckU56
  | .error _ => false

#guard testIdLimbEntryOk == true

private def testIdLimbLowerOk : Bool :=
  match lowerProgramWithBigNatLimbEntry testIdBigProg testIdBigCert {} (some testIdBigAllPlan) with
  | .ok (lp, _) => lp.exportIsBigNat == [true] && !lp.demand.needCheckU56
  | .error _ => false

#guard testIdLimbLowerOk == true

/-- Narrowing coercion plan (`.bigNat` param returned as `.base (.nat _)`) is rejected. -/
private def testBadNarrowPlan : BigNatPlan :=
  { bigVars := ({} : Std.HashSet (FunId × Var)).insert (0, 0) }

#guard noNarrowingCoerceBig testIdBigProg testIdBigCert testBadNarrowPlan == false
#guard forwardLowerable testIdBigProg testIdBigCert testBadNarrowPlan == false

/-- Test 4: `.w32` and `.w64` `case` lower cleanly without error in both `TypedLower`
and `BigNatLower`. -/
private def testWordCaseProg : Program :=
  let fd : Fun := {
    key := .const 3 []
    params := [(0, .tobj)]
    body := .case 0
      [.mk (.src 0) (.ret (.lit (.nat 0))),
       .mk (.src 1) (.ret (.lit (.nat 1)))]
      none
    vars := 1
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testNatCtors
    known := testKnownNat }

private def testWordCaseCert (w : IxCC.Src.Width) : ShapeCert :=
  let fsh : FunShapes := { params := [.word w], ret := .nat, vars := mkTestVars [(0, .word w)] }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh }

#guard (TypedLower.lowerProgram testWordCaseProg (testWordCaseCert .w32)).isOk == true
#guard (TypedLower.lowerProgram testWordCaseProg (testWordCaseCert .w64)).isOk == true
#guard (lowerProgramWithBigNatLimbEntry testWordCaseProg (testWordCaseCert .w32)).isOk == true
#guard (lowerProgramWithBigNatLimbEntry testWordCaseProg (testWordCaseCert .w64)).isOk == true

/-- Test 5: `.word .w64 .toNat` is upgraded by `inferBigNatPlanSound`, passes `overflowFree`,
and fails `TypedLower.typedOverflowFree` / empty-plan `overflowFree`. -/
private def testW64ToNatProg : Program :=
  let fd : Fun := {
    key := .const 4 []
    params := [(0, .tobj)]
    body := .bind 1 (.prim (.word .w64 .toNat) [.var 0]) (.ret (.var 1))
    vars := 2
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testNatCtors
    known := testKnownNat }

private def testW64ToNatCert : ShapeCert :=
  let fsh : FunShapes :=
    { params := [.word .w64], ret := .nat, vars := mkTestVars [(0, .word .w64), (1, .nat)] }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh }

#guard (inferBigNatPlanSound testW64ToNatProg testW64ToNatCert).isBigVar 0 1 == true
#guard (inferBigNatPlanSound testW64ToNatProg testW64ToNatCert).isBigRet 0 == true
#guard overflowFree testW64ToNatProg testW64ToNatCert (inferBigNatPlanSound testW64ToNatProg testW64ToNatCert) == true
#guard noNarrowingCoerceBig testW64ToNatProg testW64ToNatCert (inferBigNatPlanSound testW64ToNatProg testW64ToNatCert) == true
#guard forwardLowerable testW64ToNatProg testW64ToNatCert (inferBigNatPlanSound testW64ToNatProg testW64ToNatCert) == true
#guard overflowFree testW64ToNatProg testW64ToNatCert .empty == false
#guard TypedLower.typedOverflowFree testW64ToNatProg testW64ToNatCert == false

/-- Test 6: `typedInhabitedDataOk` accepts inhabited data and rejects all-self-recursive data. -/
private def testLoopDataCert : ShapeCert :=
  { datas := [{ ind := 10, params := [], ctors := [(.src 1, [.data 0])], struct := false }] }

private def testListDataCert : ShapeCert :=
  { datas := [{ ind := 11, params := [], ctors := [(.src 0, []), (.src 1, [.data 0])], struct := false }] }

#guard TypedLower.typedInhabitedDataOk testIdBigProg testLoopDataCert == false
#guard TypedLower.typedInhabitedDataOk testIdBigProg testListDataCert == true

/-- Test 7: `typedNoArrPrims` rejects programs containing `Prim.arr` and accepts scalar programs. -/
private def testArrPrimProg : Program :=
  let fd : Fun := {
    key := .const 5 []
    params := [(0, .tobj)]
    body := .bind 1 (.prim (.arr .size) [.var 0]) (.ret (.var 1))
    vars := 2
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testNatCtors
    known := testKnownNat }

#guard TypedLower.typedNoArrPrims testArrPrimProg == false
#guard TypedLower.typedNoArrPrims testSqProg == true
#guard forwardLowerable testArrPrimProg testSqCert (inferBigNatPlanAll testArrPrimProg testSqCert) == false

/-- Test 8: Safe modular `.word .w32 .ofNat` on a `.bigNat` intermediate passes both
`overflowFree` and `noNarrowingCoerceBig`. -/
private def testModU32Prog : Program :=
  let fd : Fun := {
    key := .const 6 []
    params := [(0, .tobj)]
    body :=
      .bind 1 (.prim .natMul [.var 0, .var 0]) <|
      .bind 2 (.prim (.word .w32 .ofNat) [.var 1]) <|
      .ret (.var 2)
    vars := 3
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testNatCtors
    known := testKnownNat }

private def testModU32Cert : ShapeCert :=
  let fsh : FunShapes :=
    { params := [.nat], ret := .word .w32
      vars := mkTestVars [(0, .nat), (1, .nat), (2, .word .w32)] }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh }

#guard (inferBigNatPlanSound testModU32Prog testModU32Cert).isBigVar 0 1 == true
#guard overflowFree testModU32Prog testModU32Cert (inferBigNatPlanSound testModU32Prog testModU32Cert) == true
#guard noNarrowingCoerceBig testModU32Prog testModU32Cert (inferBigNatPlanSound testModU32Prog testModU32Cert) == true
#guard forwardLowerable testModU32Prog testModU32Cert (inferBigNatPlanSound testModU32Prog testModU32Cert) == true

/-- Test 9: Statically bounded `natLt 1000` multiplication needs NO `BigNat` upgrade and passes
both `TypedLower.typedOverflowFree` and empty-plan `forwardLowerable`. -/
private def testBoundedSqCert : ShapeCert :=
  let fsh : FunShapes :=
    { params := [.natLt 1000], ret := .natLt 1000000
      vars := mkTestVars [(0, .natLt 1000), (1, .natLt 1000000)] }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh }

#guard (inferBigNatPlanSound testSqProg testBoundedSqCert).isEmpty == true
#guard TypedLower.typedOverflowFree testSqProg testBoundedSqCert == true
#guard forwardLowerable testSqProg testBoundedSqCert .empty == true

/-- Test 10: Mixed-parameter `tEntryBigLimbE` accepts validated `Field` for bounded `.base (.nat _)`
and `Lists::List<UInt64::U64>` directly for `.bigNat`. -/
private def testMixedProg : Program :=
  let fd : Fun := {
    key := .const 7 []
    params := [(0, .tobj), (1, .tobj)]
    body := .ret (.var 1)
    vars := 2
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testNatCtors
    known := testKnownNat }

private def testMixedCert : ShapeCert :=
  let fsh : FunShapes :=
    { params := [.natLt 100, .nat], ret := .nat
      vars := mkTestVars [(0, .natLt 100), (1, .nat)] }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh }

private def testMixedLimbOk : Bool :=
  let plan := inferBigNatPlanAll testMixedProg testMixedCert
  let feat := scanFeatures testMixedProg
  let fast := buildFastRepEnv testMixedProg testMixedCert feat
  let cx : BigCx := {
    base := { P := testMixedProg, cert := testMixedCert, feat, sched := {} }
    bigPlan := plan
    fast
  }
  match (tEntryBigLimbE cx 0 0).run {} with
  | .ok ((entryFn, retR), st) =>
    entryFn.params == [(entryParamName 0, (.field : Ty)), (entryParamName 1, limbsTy)] &&
    entryFn.result == limbsTy &&
    retR == .bigNat &&
    st.base.demand.needCheckU56
  | .error _ => false

#guard testMixedLimbOk == true

/-- Test 11: Empty-export (`functionsOnly`) programs exclude dead helpers reachable only from
non-field intrinsic bodies while keeping helpers shared with live callers. -/
private def testDeadIntrSched : CircuitSchedule :=
  { byFun := [(1, { intrinsic := some "blake3.hash_words" })] }

private def testDeadIntrEmptyExportsProg : Program :=
  let f0 : Fun := {
    key := .const 8 []
    params := [(0, .tobj)]
    body := .bind 1 (.call 1 [.var 0]) (.ret (.var 1))
    vars := 2
  }
  let f1 : Fun := {
    key := .const 9 []
    params := [(0, .tobj)]
    body := .bind 1 (.call 2 [.var 0]) (.ret (.var 1))
    vars := 2
  }
  let f2 : Fun := {
    key := .const 10 []
    params := [(0, .tobj)]
    body := .bind 1 (.prim .natShl [.var 0, .lit (.nat 16)]) (.ret (.var 1))
    vars := 2
  }
  { funs := IxCC.Src.NatMap.ofList [(0, f0), (1, f1), (2, f2)]
    size := 3
    exports := []
    ctors := testNatCtors
    known := testKnownNat }

private def testSharedIntrEmptyExportsProg : Program :=
  let f0 : Fun := {
    key := .const 8 []
    params := [(0, .tobj)]
    body :=
      .bind 1 (.call 1 [.var 0]) <|
      .bind 2 (.call 2 [.var 1]) <|
      .ret (.var 2)
    vars := 3
  }
  let f1 : Fun := {
    key := .const 9 []
    params := [(0, .tobj)]
    body := .bind 1 (.call 2 [.var 0]) (.ret (.var 1))
    vars := 2
  }
  let f2 : Fun := {
    key := .const 10 []
    params := [(0, .tobj)]
    body := .bind 1 (.prim .natShl [.var 0, .lit (.nat 16)]) (.ret (.var 1))
    vars := 2
  }
  { funs := IxCC.Src.NatMap.ofList [(0, f0), (1, f1), (2, f2)]
    size := 3
    exports := []
    ctors := testNatCtors
    known := testKnownNat }

private def testDeadIntrEmptyExportsCert : ShapeCert :=
  let fsh0 : FunShapes :=
    { params := [.nat], ret := .nat
      vars := mkTestVars [(0, .nat), (1, .nat), (2, .nat)] }
  let fsh1 : FunShapes :=
    { params := [.nat], ret := .nat
      vars := mkTestVars [(0, .nat), (1, .nat)] }
  let fsh2 : FunShapes :=
    { params := [.nat], ret := .nat
      vars := mkTestVars [(0, .nat), (1, .nat)] }
  { funs := IxCC.Src.NatMap.ofList [(0, fsh0), (1, fsh1), (2, fsh2)] }

#guard (inferBigNatPlan testDeadIntrEmptyExportsProg testDeadIntrEmptyExportsCert
  (scanFeatures testDeadIntrEmptyExportsProg) testDeadIntrSched).isEmpty == true
#guard (inferBigNatPlan testSharedIntrEmptyExportsProg testDeadIntrEmptyExportsCert
  (scanFeatures testSharedIntrEmptyExportsProg) testDeadIntrSched).isBigVar 2 1 == true
#guard (inferBigNatPlan testSharedIntrEmptyExportsProg testDeadIntrEmptyExportsCert
  (scanFeatures testSharedIntrEmptyExportsProg) testDeadIntrSched).isBigRet 2 == true

/-- Test 12: Worklist `inferBigNatPlanWorklist` matches `inferBigNatPlanFast` on empty-export
programs with both dead intrinsic helpers and shared live helpers. -/
private def testWorklistEq (P : Program) (cert : ShapeCert) (sched : CircuitSchedule) : Bool :=
  let env := buildFastRepEnv P cert (scanFeatures P)
  let pFull := inferBigNatPlanFast P cert sched env true
  let cyclicMuls := cyclicNatMulSites P
  let live? := liveFunsExcludingIntrinsics? P sched
  let pWork := inferBigNatPlanWorklist P cert sched env true cyclicMuls {} {} {} live?
  pFull.bigVars.toList.length == pWork.bigVars.toList.length &&
  pFull.bigVars.toList.all (fun x => pWork.bigVars.contains x) &&
  pFull.bigRets.toList.length == pWork.bigRets.toList.length &&
  pFull.bigRets.toList.all (fun x => pWork.bigRets.contains x) &&
  pFull.bigDataFields.toList.length == pWork.bigDataFields.toList.length &&
  pFull.bigDataFields.toList.all (fun x => pWork.bigDataFields.contains x)

#guard testWorklistEq testDeadIntrEmptyExportsProg testDeadIntrEmptyExportsCert testDeadIntrSched == true
#guard testWorklistEq testSharedIntrEmptyExportsProg testDeadIntrEmptyExportsCert testDeadIntrSched == true

end SemanticFixTests

/-! ## Axiom Fences -/

/-- info: 'IxCC.AiurBackend.TypedLower.lowerProgram_exportIsBigNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.TypedLower.lowerProgram_exportIsBigNat

/-- info: 'IxCC.AiurBackend.BigNatLower.lowerProgramWithBigNat_exportIsBigNat_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerProgramWithBigNat_exportIsBigNat_length

/-- info: 'IxCC.AiurBackend.BigNatLower.exportIsBigNat_getElem?_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exportIsBigNat_getElem?_iff

/-- info: 'IxCC.AiurBackend.BigNatLower.lowerProgramWithBigNatLimbEntry_exportIsBigNat_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerProgramWithBigNatLimbEntry_exportIsBigNat_length

/-- info: 'IxCC.AiurBackend.BigNatLower.lowerProgramWithBigNatLimbEntry_exportIsBigNat_getElem?_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerProgramWithBigNatLimbEntry_exportIsBigNat_getElem?_iff

end IxCC.AiurBackend.BigNatLower
