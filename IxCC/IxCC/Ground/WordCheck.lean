import IxCC.Ground.Check
import IxCC.Src.Word
import IxCC.Src.Pinned

/-!
# Production `Denotes`-free word grounding check (`IxCC.Ground.WordCheck`)

Pure Boolean word-grounding decision (`wordB`, `wordBOnly`, `checkPartsW`, `groundCheckW`) and its
syntactic specification terms (`TowKeys`, `TowAux`, `NForm`, `spec`, `bridgeK`, `wordStmtK`), moved
from `IxCCGrounding` into production so `ixcc` runs the exact same grounding checker that
`IxCCGrounding.WordCheck` / `WordRoot` prove sound. Imports neither `IxCCGrounding`, `IxCCCorrect`,
nor `IxCK.Kernel.Denotes`.
-/

namespace IxCC.Grounding

open Ix.Kernel
open IxCC.Src (Value Slot Term CId Program Levels PrimOp Width WordOp WordResult)

/-- `Nat.le a b` as a kernel term over the key `kLe`. -/
def leApp (kLe : KKey) (a b : KExpr) : KExpr := .app (.app (.const kLe []) a) b

/-- The keys a width's bridge names: the type `UIntN`, `UIntN.ofNat`, the tower's constructors
`UIntN.ofBitVec`, `BitVec.ofFin`, `Fin.mk`, and `Nat.le`. -/
structure TowKeys where
  ty : KKey
  ofNat : KKey
  u : KKey
  b : KKey
  f : KKey
  le : KKey
  deriving DecidableEq

/-- `x % S` over the role key of `Nat.mod`. -/
def modK (e : KExpr) (S : Nat) : KExpr := .app (.app (.const (primKey .mod) []) e) (litE S)

/-- The tower `UIntN.ofBitVec (BitVec.ofFin W (Fin.mk S n h))` as a kernel term. -/
def towK (tk : TowKeys) (W S : Nat) (n h : KExpr) : KExpr :=
  .app (.const tk.u []) (.app (.app (.const tk.b []) (litE W))
    (.app (.app (.app (.const tk.f []) (litE S)) n) h))

/-- **The reducing bridge's statement** (binder data as stored). -/
def bridgeK (tk : TowKeys) (W S : Nat) (m1 m2 : BinderMeta) : KExpr :=
  .forallE natK
    (.forallE (leApp tk.le (.app (.const natSuccName []) (modK (.bvar 0) S)) (litE S))
      (Expr.mkAppN (.const eqName [.succ .zero])
        [.const tk.ty [], .app (.const tk.ofNat []) (.bvar 1), towK tk W S (modK (.bvar 1) S) (.bvar 0)])
      m2) m1

/-- The tower's other keys: `BitVec`, `Fin`, `BitVec.toFin`, `LT.lt`. -/
structure TowAux where
  bv : KKey
  fin : KKey
  toFin : KKey
  lt : KKey
  deriving DecidableEq

/-- `Fin.mk`'s proof domain, `@LT.lt.{ls} a1 a2 #0 #1`. -/
def ltSpine (ta : TowAux) (ls : List Level) (a1 a2 : KExpr) : KExpr :=
  Expr.mkAppN (.const ta.lt ls) [a1, a2, .bvar 0, .bvar 1]

/-- A `Nat` formula over two variables. -/
inductive NForm where
  | x | y
  | lit (n : Nat)
  | op (o : PrimOp) (a b : NForm)
  deriving Inhabited

namespace NForm

/-- The arithmetic operations a formula may use (each a binary role with a `Nat` result). -/
def arith : PrimOp → Bool
  | .add | .sub | .mul | .div | .mod | .land | .lor | .xor | .shiftLeft | .shiftRight => true
  | _ => false

/-- Lean's `Nat` function of an arithmetic operation. -/
def natOp : PrimOp → Nat → Nat → Nat
  | .add, a, b => a + b | .sub, a, b => a - b | .mul, a, b => a * b | .div, a, b => a / b
  | .mod, a, b => a % b | .land, a, b => a &&& b | .lor, a, b => a ||| b | .xor, a, b => a ^^^ b
  | .shiftLeft, a, b => a <<< b | .shiftRight, a, b => a >>> b
  | _, _, _ => 0

/-- The formula as a kernel term, `ex` and `ey` for the variables. -/
def toK (ex ey : KExpr) : NForm → KExpr
  | .x => ex | .y => ey | .lit n => litE n
  | .op o a b => .app (.app (.const (primKey o) []) (a.toK ex ey)) (b.toK ex ey)

def val (vx vy : Nat) : NForm → Nat
  | .x => vx | .y => vy | .lit n => n
  | .op o a b => natOp o (a.val vx vy) (b.val vx vy)

/-- Every operation arithmetic. -/
def ok : NForm → Bool
  | .op o a b => arith o && a.ok && b.ok
  | _ => true

/-- The operations a formula uses. -/
def ops : NForm → List PrimOp
  | .op o a b => o :: (a.ops ++ b.ops)
  | _ => []

end NForm

open NForm in
/-- `Table.wordEqnType`'s right-hand side as a formula (`x`, `y` the theorem's variables); the
decisions have none. For `toNat` it is the `Nat` result; for `ofNat` the bridge's reduced number. -/
def spec (w : Width) : WordOp → Option NForm
  | o =>
    let S := NForm.lit w.size
    let xm := NForm.op .mod .x S
    let ym := NForm.op .mod .y S
    let red := fun (e : NForm) => NForm.op .mod e S
    match o with
    | .add => some (red (.op .add xm ym))
    | .sub => some (red (.op .add (.op .sub S ym) xm))
    | .mul => some (red (.op .mul xm ym))
    | .div => some (.op .div xm ym)
    | .mod => some (.op .mod xm ym)
    | .land => some (.op .land xm ym)
    | .lor => some (.op .lor xm ym)
    | .xor => some (.op .xor xm ym)
    | .shiftLeft => some (red (.op .shiftLeft xm (.op .mod ym (.lit w.bits))))
    | .shiftRight => some (.op .shiftRight xm (.op .mod ym (.lit w.bits)))
    | .complement => some (.op .xor (.lit (w.size - 1)) xm)
    | .neg => some (red (.op .sub S xm))
    | .convert w' => some (if w.bits ≤ w'.bits then xm else .op .mod xm (.lit w'.size))
    | .toNat => some xm
    | .ofNat => some xm
    | .mulWideLo => some (red (.op .mul xm ym))
    | .mulWideHi => some (.op .div (.op .mul xm ym) S)
    | .decEq | .decLt | .decLe
    | .clz64 | .divWideQ | .divWideR
    | .addCarryLo | .addCarryOut | .subBorrowLo | .subBorrowOut => none

/-- `@Eq.{1} T a b`. -/
def eqK (T a b : KExpr) : KExpr := Expr.mkAppN (.const eqName [.succ .zero]) [T, a, b]

/-- **A word entry's statement over keys** (every primitive operation but `ofNat`, whose theorem is
the bridge): `kc` the operation's key, `tk` the width's keys, `tk'` the result width's, `f` the
formula (`spec`); binder data as stored. -/
def wordStmtK (kc : KKey) (op : WordOp) (tk tk' : TowKeys) (f : NForm) (m1 m2 : BinderMeta) :
    KExpr :=
  if op.arity = 2 then
    .forallE natK (.forallE natK (eqK (.const tk'.ty [])
      (.app (.app (.const kc []) (.app (.const tk.ofNat []) (.bvar 1)))
        (.app (.const tk.ofNat []) (.bvar 0)))
      (.app (.const tk'.ofNat []) (f.toK (.bvar 1) (.bvar 0)))) m2) m1
  else if op = .toNat then
    .forallE natK (eqK natK (.app (.const kc []) (.app (.const tk.ofNat []) (.bvar 0)))
      (f.toK (.bvar 0) (.bvar 0))) m1
  else
    .forallE natK (eqK (.const tk'.ty []) (.app (.const kc []) (.app (.const tk.ofNat []) (.bvar 0)))
      (.app (.const tk'.ofNat []) (f.toK (.bvar 0) (.bvar 0)))) m1

/-- A `Nat` formula over three variables (IxMP lane R, E2). -/
inductive NForm3 where
  | x | y | z
  | lit (n : Nat)
  | op (o : PrimOp) (a b : NForm3)
  deriving Inhabited

namespace NForm3

/-- The formula as a kernel term, `ex`, `ey`, `ez` for the variables. -/
def toK (ex ey ez : KExpr) : NForm3 → KExpr
  | .x => ex | .y => ey | .z => ez | .lit n => litE n
  | .op o a b => .app (.app (.const (primKey o) []) (a.toK ex ey ez)) (b.toK ex ey ez)

def val (vx vy vz : Nat) : NForm3 → Nat
  | .x => vx | .y => vy | .z => vz | .lit n => n
  | .op o a b => NForm.natOp o (a.val vx vy vz) (b.val vx vy vz)

/-- Every operation arithmetic. -/
def ok : NForm3 → Bool
  | .op o a b => NForm.arith o && a.ok && b.ok
  | _ => true

/-- The operations a formula uses. -/
def ops : NForm3 → List PrimOp
  | .op o a b => o :: (a.ops ++ b.ops)
  | _ => []

end NForm3

/-- `Src.Table.statementWordEqnType`'s right-hand side for a carry component as a formula (`x`,
`y`, `z` the theorem's three variables, the carry last); every other operation has none. -/
def spec3 (w : Width) : WordOp → Option NForm3
  | o =>
    let S := NForm3.lit w.size
    let xm := NForm3.op .mod .x S
    let ym := NForm3.op .mod .y S
    let cm := NForm3.op .mod .z S
    let cin := NForm3.op .sub (.lit 1) (.op .sub (.lit 1) cm)
    let sum := NForm3.op .add (.op .add xm ym) cin
    let dif := NForm3.op .sub (.op .add S xm) (.op .add ym cin)
    match o with
    | .addCarryLo => some (.op .mod sum S)
    | .addCarryOut => some (.op .div sum S)
    | .subBorrowLo => some (.op .mod dif S)
    | .subBorrowOut => some (.op .sub (.lit 1) (.op .div dif S))
    | _ => none

/-- **A carry component's statement over keys**: `∀ x y z : Nat, kc (ofNat x) (ofNat y) (ofNat z) =
ofNat' (F x y z)`, binder data as stored. -/
def wordStmtK3 (kc : KKey) (tk tk' : TowKeys) (f : NForm3) (m1 m2 m3 : BinderMeta) : KExpr :=
  .forallE natK (.forallE natK (.forallE natK (eqK (.const tk'.ty [])
    (.app (.app (.app (.const kc []) (.app (.const tk.ofNat []) (.bvar 2)))
      (.app (.const tk.ofNat []) (.bvar 1))) (.app (.const tk.ofNat []) (.bvar 0)))
    (.app (.const tk'.ofNat []) (f.toK (.bvar 2) (.bvar 1) (.bvar 0)))) m3) m2) m1

/-- The role key of `Bool`. -/
abbrev wordBoolKey : KKey := roleKey .bool

/-- `Bool.false` / `Bool.true` as kernel terms. -/
def wordBoolLitK : Bool → KExpr
  | false => .const boolFalseName []
  | true => .const boolTrueName []

/-- Binary `Nat` primitive application over its role key. -/
def wordNatBinK (o : PrimOp) (a b : KExpr) : KExpr :=
  .app (.app (.const (primKey o) []) a) b

/-- `@cond.{1} Nat c t e`. -/
def wordCondNatK (kCond : KKey) (c t e : KExpr) : KExpr :=
  Expr.mkAppN (.const kCond [.succ .zero]) [natK, c, t, e]

/-- **`.clz64` statement over keys** (`Table.statementWordEqnType`, `IxMP.Word.clz_eqn`). -/
def clzWordStmtK (kc kCond kLog2 : KKey) (tk tk' : TowKeys) (m1 : BinderMeta) : KExpr :=
  let S := Width.size .w64
  let xm := wordNatBinK .mod (.bvar 0) (litE S)
  let isZero := wordNatBinK .beq xm (litE 0)
  let sub63 := wordNatBinK .sub (litE 63) (.app (.const kLog2 []) xm)
  let rhs := wordCondNatK kCond isZero (litE 64) sub63
  .forallE natK (eqK (.const tk'.ty [])
    (.app (.const kc []) (.app (.const tk.ofNat []) (.bvar 0)))
    (.app (.const tk'.ofNat []) rhs)) m1

/-- **`.divWideQ`/`.divWideR` statement over keys** (`Table.statementWordEqnType`,
`IxMP.Word.{divWideQ,divWideR}_eqn_nat`). -/
def divWideWordStmtK (kc : KKey) (w : Width) (op : WordOp) (tk tk' : TowKeys)
    (m1 m2 m3 m4 : BinderMeta) : KExpr :=
  let S := w.size
  let hiM0 := wordNatBinK .mod (.bvar 2) (litE S)
  let dM0 := wordNatBinK .mod (.bvar 0) (litE S)
  let bound := leApp tk.le (.app (.const natSuccName []) hiM0) dM0
  let hiM := wordNatBinK .mod (.bvar 3) (litE S)
  let loM := wordNatBinK .mod (.bvar 2) (litE S)
  let dM := wordNatBinK .mod (.bvar 1) (litE S)
  let num := wordNatBinK .add (wordNatBinK .mul hiM (litE S)) loM
  let rhs := if op = .divWideQ then wordNatBinK .div num dM else wordNatBinK .mod num dM
  .forallE natK (.forallE natK (.forallE natK (.forallE bound
    (eqK (.const tk'.ty [])
      (Expr.mkAppN (.const kc [])
        [.app (.const tk.ofNat []) (.bvar 3),
         .app (.const tk.ofNat []) (.bvar 2),
         .app (.const tk.ofNat []) (.bvar 1),
         .bvar 0])
      (.app (.const tk'.ofNat []) rhs)) m4) m3) m2) m1

/-- A placeholder binder datum. -/
def bm0 : BinderMeta := { pw := .never }

/-- The binder data of a term's first `n` `∀`s (read off the stored term, so that a comparison with
a term built over them decides the shape up to nothing). -/
def piMetas : Nat → KExpr → List BinderMeta
  | 0, _ => []
  | n + 1, .forallE _ b m => m :: piMetas n b
  | _ + 1, _ => []

/-- The binder data of a term's first `n` `λ`s. -/
def lamMetas : Nat → KExpr → List BinderMeta
  | 0, _ => []
  | n + 1, .lam _ b m => m :: lamMetas n b
  | _ + 1, _ => []

/-- The `i`-th datum, `bm0` past the list. -/
def bmAt (ms : List BinderMeta) (i : Nat) : BinderMeta := ms.getD i bm0

section Deciders

variable (env : KEnv)

/-- A key stored without level parameters. -/
def keyStoredB (k : KKey) : Bool :=
  match env.find? k with
  | some ci => decide (ci.toConstantVal.levelParams = [])
  | none => false

/-- `Nat.le` and its two constructors, exactly as `NatLeBasis` reads them. -/
def natLeB (kLe kR kS : KKey) : Bool :=
  (match env.find? kLe with
    | some (.indInfo cv _) =>
      let ms := piMetas 2 cv.type
      decide (cv.levelParams = [] ∧
        cv.type = .forallE natK (.forallE natK (.sort .zero) (bmAt ms 1)) (bmAt ms 0))
    | _ => false) &&
  (match env.find? kR with
    | some (.ctorInfo cv 1 0) =>
      decide (cv.type = .forallE natK (leApp kLe (.bvar 0) (.bvar 0)) (bmAt (piMetas 1 cv.type) 0))
    | _ => false) &&
  (match env.find? kS with
    | some (.ctorInfo cv 1 2) =>
      let ms := piMetas 3 cv.type
      decide (cv.type = .forallE natK (.forallE natK (.forallE (leApp kLe (.bvar 1) (.bvar 0))
        (leApp kLe (.bvar 2) (.app (.const natSuccName []) (.bvar 1))) (bmAt ms 2)) (bmAt ms 1))
        (bmAt ms 0))
    | _ => false)

/-- **The bridge, exactly** (`BridgeStored`): the theorem's statement is `bridgeK` over the keys and
the role key of `Nat.mod`, `Nat.le` as read, the keys the statement names stored. -/
def bridgeB (tk : TowKeys) (W S : Nat) (kThm kR kS : KKey) : Bool :=
  (match env.find? kThm with
    | some (.thmInfo cv _) =>
      let ms := piMetas 2 cv.type
      decide (cv.type = bridgeK tk W S (bmAt ms 0) (bmAt ms 1))
    | _ => false) &&
  natLeB env tk.le kR kS &&
  [tk.ofNat, tk.u, tk.b, tk.f, primKey .mod].all (keyStoredB env) &&
  decide (0 < S)

/-- An inductive `Nat → Sort _` with a graph-regime binder, no level parameter anywhere. -/
def famB (k : KKey) : Bool :=
  match env.find? k with
  | some (.indInfo cv _) =>
    match cv.type with
    | .forallE A (.sort _) m =>
      decide (cv.levelParams = [] ∧ A = natK ∧ m.pw = .never ∧ cv.type.hasLevelParam = false)
    | _ => false
  | none => false
  | some _ => false

/-- A projection-table entry of the given constructor and counts whose structure is natively
installed (`off ≤ 1`, where `Ix.Kernel.ProjLaw`'s η conjunct holds) and never a proposition. -/
def projEntryB (e : ProjEntry .anon) (kC : KKey) (np nf : Nat) : Bool :=
  decide (e.ctor = kC ∧ e.numParams = np ∧ e.numFields = nf ∧ e.off ≤ 1) &&
    match e.structSort with
    | .succ _ => true
    | _ => false

/-- A closed type without level parameters. -/
def closedTyB (T : KExpr) : Bool :=
  bvarsLt 0 T && !T.hasLevelParam && T.allLevelParamsDefined []

/-- `LT.lt`'s type: four graph-regime `∀`s ending in `Sort 0`. -/
def lt4B : KExpr → Bool
  | .forallE _ (.forallE _ (.forallE _ (.forallE _ (.sort .zero) m4) m3) m2) m1 =>
    decide (m1.pw = .never ∧ m2.pw = .never ∧ m3.pw = .never ∧ m4.pw = .never)
  | _ => false

/-- **The tower's stored shapes** (`TowerStored`), at the keys `ta`. -/
def towerB (tk : TowKeys) (ta : TowAux) : Bool :=
  famB env ta.bv && famB env ta.fin &&
  (match env.findProj? ta.bv 0 with
    | some e => projEntryB e tk.b 1 1
    | none => false) &&
  (match env.findProj? ta.fin 0, env.findProj? ta.fin 1 with
    | some e0, some e1 => projEntryB e0 tk.f 1 2 && projEntryB e1 tk.f 1 2 && decide (e0.off = e1.off)
    | _, _ => false) &&
  (match env.find? tk.u with
    | some (.ctorInfo cv 0 1) =>
      match cv.type with
      | .forallE (.app (.const kbv []) N8) _ m =>
        decide (cv.levelParams = [] ∧ kbv = ta.bv ∧
          cv.type = piTele [(.app (.const ta.bv []) N8, m)] (.const tk.ty []) ∧ m.pw = .never) &&
          closedTyB cv.type
      | _ => false
    | _ => false) &&
  (match env.find? tk.b with
    | some (.ctorInfo cv 1 1) =>
      match cv.type with
      | .forallE _ (.forallE (.app (.const _ []) Pe) _ m2) m1 =>
        decide (cv.levelParams = [] ∧
          cv.type = piTele [(natK, m1), (.app (.const ta.fin []) Pe, m2)]
            (.app (.const ta.bv []) (.bvar 1)) ∧ m1.pw = .never ∧ m2.pw = .never) &&
          closedTyB cv.type &&
          (match env.find? ta.toFin with
            | some (.defnInfo cvF val _) =>
              let ls := lamMetas 2 val
              let ms := piMetas 2 cvF.type
              decide (val = .lam natK (.lam (.app (.const ta.bv []) (.bvar 0)) (.proj ta.bv 0 (.bvar 0))
                  (bmAt ls 1)) (bmAt ls 0) ∧ cvF.levelParams = [] ∧
                cvF.type = .forallE natK (.forallE (.app (.const ta.bv []) (.bvar 0))
                  ((Expr.app (.const ta.fin []) Pe).liftLooseBVars 1 0) (bmAt ms 1)) (bmAt ms 0))
            | _ => false)
      | _ => false
    | _ => false) &&
  (match env.find? tk.f with
    | some (.ctorInfo cv 1 2) =>
      match cv.type with
      | .forallE _ (.forallE _ (.forallE
          (.app (.app (.app (.app (.const _ ls) a1) a2) (.bvar 0)) (.bvar 1)) _ m3) m2) m1 =>
        decide (cv.levelParams = [] ∧
          cv.type = piTele [(natK, m1), (natK, m2), (ltSpine ta ls a1 a2, m3)]
            (.app (.const ta.fin []) (.bvar 2)) ∧
          m1.pw = .never ∧ m2.pw = .never ∧ m3.pw = .never) &&
          closedTyB cv.type &&
          (match env.find? ta.lt with
            | some ci => decide (ls.length = ci.toConstantVal.levelParams.length) &&
                lt4B ci.toConstantVal.type
            | none => false)
      | _ => false
    | _ => false)

/-- `BitVec.toFin`'s key: the first stored definition of the projection function's value shape
(a candidate only: `towerB` decides it by the key). -/
def toFinKey? (kbv : KKey) : Option KKey :=
  env.consts.findSome? fun ci =>
    match ci with
    | .defnInfo cv (.lam A (.lam B (.proj s 0 (.bvar 0)) _) _) _ =>
      if decide (A = natK ∧ B = .app (.const kbv []) (.bvar 0) ∧ s = kbv) then some cv.name else none
    | _ => none

/-- The tower's other keys, read off the constructors' stored types (`BitVec` from `ofBitVec`'s
domain, `Fin` from `ofFin`'s field domain, `LT.lt` from `Fin.mk`'s proof domain) and the search for
`BitVec.toFin`. -/
def towAux? (tk : TowKeys) : Option TowAux := do
  let kbv ← match env.find? tk.u with
    | some (.ctorInfo cv _ _) =>
      match cv.type with
      | .forallE (.app (.const k _) _) _ _ => some k
      | _ => none
    | _ => none
  let kfin ← match env.find? tk.b with
    | some (.ctorInfo cv _ _) =>
      match cv.type with
      | .forallE _ (.forallE (.app (.const k _) _) _ _) _ => some k
      | _ => none
    | _ => none
  let klt ← match env.find? tk.f with
    | some (.ctorInfo cv _ _) =>
      match cv.type with
      | .forallE _ (.forallE _ (.forallE (.app (.app (.app (.app (.const k _) _) _) _) _) _ _) _) _ =>
        some k
      | _ => none
    | _ => none
  let ktf ← toFinKey? env kbv
  pure ⟨kbv, kfin, ktf, klt⟩

end Deciders

section Program

variable (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId)

/-- The constant at a pinned address (same lookup as `IxCC.Src.Table.pinnedId`, via
`IxCC.Src.Pinned` directly so grounding does not depend on the table validator). -/
def pinnedId (pin : Option Nat) : Option CId :=
  pin.bind fun n => p.lookup (IxCC.Src.Pinned.addrOfNat n)

/-- A word operation's constant, through its pin. -/
def wordOpId (w : Width) (op : WordOp) : Option CId :=
  pinnedId p (p.known.pins.wordOp? w op)

/-- The keys of a width's tower, from the program's pins. -/
def towKeys? (w : Width) : Option TowKeys := do
  let cT ← pinnedId p (p.known.pins.wordTypes.lookup w)
  let cO ← wordOpId p w .ofNat
  let cU ← p.wordCtor? w
  let cB ← p.known.bitVecOfFin
  let cF ← p.known.finMk
  let cL ← pinnedId p p.known.pins.natLe
  pure ⟨κ cT, κ cO, κ cU, κ cB, κ cF, κ cL⟩

/-- The bridge theorem of a width's `ofNat` entry, and `Nat.le`'s two constructors (the program's
declaration of the pinned `Nat.le`). -/
def bridgeKeys? (w : Width) : Option (KKey × KKey × KKey) := do
  let cO ← wordOpId p w .ofNat
  let thmO ← match p.table.resolveOf cO with
    | some (.word _ .ofNat thm) => some thm
    | _ => none
  let cL ← pinnedId p p.known.pins.natLe
  match p.decl? cL with
  | some (.induct _ _ _ _ _ [cR, cS]) => some (κ thmO, κ cR, κ cS)
  | _ => none

/-- The tower's constructors in `Sl`, without level parameters. -/
def towInSB (w : Width) : Bool :=
  [p.wordCtor? w, p.known.bitVecOfFin, p.known.finMk].all fun o =>
    match o with
    | some c => decide (c ∈ Sl ∧ lpsOf c = [])
    | none => false

/-- **A width's facts** (`WidthFacts`). -/
def widthB (w : Width) : Bool :=
  match towKeys? p κ w, bridgeKeys? p κ w with
  | some tk, some (kB, kR, kS) =>
    bridgeB env tk w.bits w.size kB kR kS &&
    (match towAux? env tk with
      | some ta => towerB env tk ta
      | none => false) &&
    towInSB p lpsOf Sl w
  | _, _ => false

/-- A word head stored without level parameters, with a binder for every source argument. -/
def headB (k : KKey) (w : Width) (op : WordOp) : Bool :=
  match env.find? k with
  | some ci => decide (ci.toConstantVal.levelParams = [] ∧ op.srcArity w ≤ kPis ci.toConstantVal.type)
  | none => false

/-- **An entry's statement** (`WordStmt`): at `ofNat` the operation is the bridge's (its result width
its own); otherwise the operation has a formula, whose `Nat` operations are stored, and the theorem's
statement is exactly `wordStmtK`. -/
def wordStmtB (kc kThm : KKey) (w : Width) (op : WordOp) (tk tk' : TowKeys) : Bool :=
  if op = .ofNat then decide (kc = tk.ofNat ∧ tk' = tk)
  else
    match spec w op with
    | some f =>
      f.ops.all (fun o => keyStoredB env (primKey o)) &&
      (match env.find? kThm with
        | some (.thmInfo cv _) =>
          let ms := piMetas 2 cv.type
          decide (cv.type = wordStmtK kc op tk tk' f (bmAt ms 0) (bmAt ms 1))
        | _ => false)
    | none => false

/-- **A three-argument entry's statement** (`WordStmt3`, IxMP lane R): the operation is ternary with
a carry formula (`spec3`), whose `Nat` operations are stored, and the theorem's statement is exactly
`wordStmtK3`. -/
def wordStmt3B (kc kThm : KKey) (w : Width) (op : WordOp) (tk tk' : TowKeys) : Bool :=
  decide (op.arity = 3) &&
  match spec3 w op with
  | some f =>
    f.ops.all (fun o => keyStoredB env (primKey o)) &&
    (match env.find? kThm with
      | some (.thmInfo cv _) =>
        let ms := piMetas 3 cv.type
        decide (cv.type = wordStmtK3 kc tk tk' f (bmAt ms 0) (bmAt ms 1) (bmAt ms 2))
      | _ => false)
  | none => false

/-- `Bool`, `Bool.false`, and `Bool.true` stored at `Sort 1` with no level parameters. -/
def wordClzBoolB (env : KEnv) : Bool :=
  (match env.find? wordBoolKey with
    | some (.indInfo cv _) => decide (cv.levelParams = [] ∧ cv.type = .sort (.succ .zero))
    | _ => false) &&
  (match env.find? boolFalseName with
    | some (.ctorInfo cv 0 0) =>
      decide (cv.levelParams = [] ∧ cv.type = .const wordBoolKey [])
    | _ => false) &&
  (match env.find? boolTrueName with
    | some (.ctorInfo cv 0 0) =>
      decide (cv.levelParams = [] ∧ cv.type = .const wordBoolKey [])
    | _ => false)

/-- `cond` at `Nat` (universe 1) stored with both branch theorems. -/
def wordCondNatB (env : KEnv) (kCond kCT kCF : KKey) : Bool :=
  (match env.find? kCond with
    | some ci => decide (ci.toConstantVal.levelParams.length = 1)
    | none => false) &&
  (match env.find? kCT with
    | some (.thmInfo cv _) =>
      let ms := piMetas 2 cv.type
      decide (cv.type = .forallE natK (.forallE natK (eqK natK
        (wordCondNatK kCond (wordBoolLitK true) (.bvar 1) (.bvar 0)) (.bvar 1))
        (bmAt ms 1)) (bmAt ms 0))
    | _ => false) &&
  (match env.find? kCF with
    | some (.thmInfo cv _) =>
      let ms := piMetas 2 cv.type
      decide (cv.type = .forallE natK (.forallE natK (eqK natK
        (wordCondNatK kCond (wordBoolLitK false) (.bvar 1) (.bvar 0)) (.bvar 0))
        (bmAt ms 1)) (bmAt ms 0))
    | _ => false)

/-- `Nat.log2 : Nat → Nat` stored with its recurrence equation theorem. -/
def wordLog2StoredB (env : KEnv) (kCond kLog2 kLogThm : KKey) : Bool :=
  (match env.find? kLog2 with
    | some ci =>
      let ms := piMetas 1 ci.toConstantVal.type
      decide (ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = .forallE natK natK (bmAt ms 0))
    | none => false) &&
  keyStoredB env (primKey .ble) &&
  keyStoredB env (primKey .div) &&
  (match env.find? kLogThm with
    | some (.thmInfo cv _) =>
      let ms := piMetas 1 cv.type
      decide (cv.type = .forallE natK (eqK natK
        (.app (.const kLog2 []) (.bvar 0))
        (wordCondNatK kCond (wordNatBinK .ble (litE 2) (.bvar 0))
          (.app (.const natSuccName []) (.app (.const kLog2 []) (wordNatBinK .div (.bvar 0) (litE 2))))
          (litE 0))) (bmAt ms 0))
    | _ => false)

/-- Extract `(kCond, kLog2)` from a candidate `.clz64` statement theorem. -/
def clzKeysOfThm? (env : KEnv) (kThm : KKey) : Option (KKey × KKey) :=
  match env.find? kThm with
  | some (.thmInfo cv _) =>
    match cv.type with
    | .forallE _ (.app (.app (.app _ _) _)
        (.app _ (.app (.app (.app (.app (.const kCond _) _) _) _)
          (.app (.app _ _) (.app (.const kLog2 _) _))))) _ => some (kCond, kLog2)
    | _ => none
  | _ => none

/-- Check whether `kCT`, `kCF`, `kLogThm` witness `wordCondNatB` and `wordLog2StoredB` for `kCond`, `kLog2`. -/
def wordStmtClzWitnessB (env : KEnv) (kCond kLog2 kCT kCF kLogThm : KKey) : Bool :=
  wordClzBoolB env &&
  wordCondNatB env kCond kCT kCF &&
  wordLog2StoredB env kCond kLog2 kLogThm

/-- **A `.clz64` statement-word entry's check** (`WordStmtClz`). -/
def wordStmtClzB (env : KEnv) (Sl : List CId) (κ : CId → KKey) (kc kThm : KKey)
    (w : Width) (op : WordOp) (tk tk' : TowKeys) : Bool :=
  decide (w = .w64 ∧ op = .clz64 ∧ tk' = tk) &&
  [.mod, .beq, .sub, .ble, .div].all (fun o => keyStoredB env (primKey o)) &&
  match clzKeysOfThm? env kThm, env.find? kThm with
  | some (kCond, kLog2), some (.thmInfo cv _) =>
    let ms := piMetas 1 cv.type
    decide (cv.type = clzWordStmtK kc kCond kLog2 tk tk' (bmAt ms 0)) &&
    let hasCT := Sl.any fun c =>
      match env.find? (κ c) with
      | some (.thmInfo cvT _) =>
        let mt := piMetas 2 cvT.type
        decide (cvT.type = .forallE natK (.forallE natK (eqK natK
          (wordCondNatK kCond (wordBoolLitK true) (.bvar 1) (.bvar 0)) (.bvar 1))
          (bmAt mt 1)) (bmAt mt 0))
      | _ => false
    let hasCF := Sl.any fun c =>
      match env.find? (κ c) with
      | some (.thmInfo cvF _) =>
        let mf := piMetas 2 cvF.type
        decide (cvF.type = .forallE natK (.forallE natK (eqK natK
          (wordCondNatK kCond (wordBoolLitK false) (.bvar 1) (.bvar 0)) (.bvar 0))
          (bmAt mf 1)) (bmAt mf 0))
      | _ => false
    let hasLog := Sl.any fun c => wordLog2StoredB env kCond kLog2 (κ c)
    wordClzBoolB env &&
    (match env.find? kCond with
      | some ci => decide (ci.toConstantVal.levelParams.length = 1)
      | none => false) &&
    hasCT && hasCF && hasLog
  | _, _ => false

/-- Check a proposition-head constant applied to 2 or 4 args (`Nat.le` or `LT.lt`). -/
def pfHeadOkB (env : KEnv) (kP : KKey) (ls : List Level) (nArgs : Nat) : Bool :=
  match env.find? kP with
  | some ciP =>
    match nArgs with
    | 2 =>
      match ciP.toConstantVal.type with
      | .forallE _ (.forallE _ (.sort .zero) m2) m1 =>
        decide (ls.length = ciP.toConstantVal.levelParams.length ∧ m1.pw = .never ∧ m2.pw = .never)
      | _ => false
    | 4 =>
      match ciP.toConstantVal.type with
      | .forallE _ (.forallE _ (.forallE _ (.forallE _ (.sort .zero) m4) m3) m2) m1 =>
        decide (ls.length = ciP.toConstantVal.levelParams.length ∧
          m1.pw = .never ∧ m2.pw = .never ∧ m3.pw = .never ∧ m4.pw = .never)
      | _ => false
    | _ => false
  | none => false

/-- Check that `kc`'s 4th binder domain is a `Sort 0`-valued 2- or 4-arg spine with graph-regime binders. -/
def divWideWordPfTyB (env : KEnv) (kc : KKey) : Bool :=
  match env.find? kc with
  | some ci =>
    match ci.toConstantVal.type with
    | .forallE _ (.forallE _ (.forallE _ (.forallE dom _ _) _) _) _ =>
      match dom with
      | .app (.app (.const kP ls) _) _ => pfHeadOkB env kP ls 2
      | .app (.app (.app (.app (.const kP ls) _) _) _) _ => pfHeadOkB env kP ls 4
      | _ => false
    | _ => false
  | none => false

/-- **A `.divWideQ`/`.divWideR` statement-word entry's check** (`WordStmtDivWide`). -/
def wordStmtDivWideB (env : KEnv) (kc kThm : KKey) (w : Width) (op : WordOp) (tk tk' : TowKeys) : Bool :=
  decide (w = .w64 ∧ (op = .divWideQ ∨ op = .divWideR) ∧ tk' = tk) &&
  [.mod, .mul, .add, .div].all (fun o => keyStoredB env (primKey o)) &&
  divWideWordPfTyB env kc &&
  match env.find? kThm with
  | some (.thmInfo cv _) =>
    let ms := piMetas 4 cv.type
    decide (cv.type = divWideWordStmtK kc w op tk tk' (bmAt ms 0) (bmAt ms 1) (bmAt ms 2) (bmAt ms 3))
  | _ => false

/-- **One entry's facts** (`WordEntryFacts`), the widths' decided once (`wok`). -/
def wordEntryB (wok : Width → Bool) (c : CId) (w : Width) (op : WordOp) (thm : CId) : Bool :=
  headB env (κ c) w op && eqBasisB env && wok w && wok (op.resultWidth w) &&
  match towKeys? p κ w, towKeys? p κ (op.resultWidth w) with
  | some tk, some tk' =>
    wordStmtB env (κ c) (κ thm) w op tk tk' ||
    wordStmt3B env (κ c) (κ thm) w op tk tk' ||
    wordStmtClzB env Sl κ (κ c) (κ thm) w op tk tk' ||
    wordStmtDivWideB env (κ c) (κ thm) w op tk tk'
  | _, _ => false

/-- The four widths' facts, decided once. -/
def widthTable : List (Width × Bool) := Width.all.map fun w => (w, widthB p env κ lpsOf Sl w)

/-- **The word check (word entries only)** (`WordFactsOnly`, fail-closed on `.word` entries,
leaving `.array` and `.limb` entries to their own checkers). -/
def wordBOnly : Bool :=
  let tab := widthTable p env κ lpsOf Sl
  let wok : Width → Bool := fun w => (tab.lookup w).getD false
  Sl.all fun c =>
    match p.table.resolveOf c with
    | some (.word w op thm) => wordEntryB p env κ Sl wok c w op thm
    | _ => true

/-- **The word check** (`WordFacts`, fail-closed): every word entry of `Sl` has its facts, and no
`.array` or `.limb` entry is present in `Sl`. -/
def wordB : Bool :=
  let tab := widthTable p env κ lpsOf Sl
  let wok : Width → Bool := fun w => (tab.lookup w).getD false
  Sl.all fun c =>
    match p.table.resolveOf c with
    | some (.word w op thm) => wordEntryB p env κ Sl wok c w op thm
    | some (.array ..) | some (.limb ..) => false
    | _ => true

end Program

/-- **The conjuncts of the word family's check**: `checkParts`, `noWord` replaced by `word`. -/
def checkPartsW (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : List (String × Bool) :=
  (checkParts p env κ lpsOf ann Sl).map fun nb =>
    if nb.1 = "noWord" then ("word", wordB p env κ lpsOf Sl) else nb

/-- **The word family's check.** -/
def groundCheckW (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : Bool :=
  (checkPartsW p env κ lpsOf ann Sl).all (·.2)

end IxCC.Grounding
