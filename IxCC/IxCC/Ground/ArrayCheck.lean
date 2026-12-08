import IxCC.Ground.LetTyped
import IxCC.Src.Table.Array

/-!
# Production `Denotes`-free Array & Route M Grounding Decisions (`IxCC.Ground.ArrayCheck`)

Moves the pure Boolean `Array` grounding checks (`eqE`, `listBasisB`, `ArrayKeys`, `arrayBasisB`,
`ListCanonKeys`, `ListOpsKeys`, `ArrayAuxKeys`, `listCanonB`, `listOpsStoredB`, `arrayStmtOkB`,
`arrayMkOkB`, `arrayHeadB`, `arrayPinsOkB`, `arrayB`) out of `IxCCGrounding.{BigNatBridge,ArrayFire}`
into production so `IxCC.Ground.Pipeline`, `IxCC.Exe.CertShaped`, and `IxCC.Cli` run the exact same
decisions that `IxCCGrounding.LetTyped` and `IxCCCorrect.VerifySoundStdinA` prove sound.

Also provides:
* `arrayAuxOfEnv?` / `arrayAuxDummy`: untrusted key search over any `(env, keyAt)` pair;
* `arrOkPB` / `noLimbPB` / `instWithArraysP` / `slWithArraysP`;
* `checkPartsArrL` / `groundCheckArrL`: production Route M + F6a (`Array`) grounding decision
  without limb entries.

Imports neither `IxCCGrounding`, `IxCCCorrect`, nor `IxCK.Kernel.Denotes`.
-/

set_option autoImplicit false

namespace IxCC.Grounding

open Ix.Kernel
open IxCC.Src (Value Slot Term CId Program Levels ArrayOp)

/-! ## Helper syntax & `List` / `Array` basis checks -/

/-- `@Eq.{u} T a b` in kernel syntax. -/
def eqE (u : Level) (T a b : KExpr) : KExpr :=
  Expr.mkAppN (.const eqName [u]) [T, a, b]

def listBasisB (env : KEnv) : Bool :=
  listTyOk (env.find? listName) &&
  listNilTyOk (env.find? listNilName) &&
  listConsTyOk (env.find? listConsName)

/-- Keys and universe parameter for `Array`, `Array.mk`, and `Array.toList`. -/
structure ArrayKeys where
  array : KKey
  arrayMk : KKey
  toList : KKey
  lvlParam : LevelParam := 0

/-- Decidable check for `ArrayBasis env ak`. -/
def arrayBasisB (env : KEnv) (ak : ArrayKeys) : Bool :=
  let p := ak.lvlParam
  let arrOk := match env.find? ak.array with
    | some (.indInfo cvA _) =>
      cvA.levelParams == [p] &&
      match cvA.type with
      | .forallE (.sort u1) (.sort u2) _ =>
        u1 == .succ (.param p) && u2 == .succ (.param p)
      | _ => false
    | _ => false
  let mkOk := match env.find? ak.arrayMk with
    | some (.ctorInfo cvM 1 1) =>
      cvM.levelParams == [p] &&
      match cvM.type with
      | .forallE (.sort u1) (.forallE (.app (.const l1 us1) (.bvar 0))
          (.app (.const a1 us2) (.bvar 1)) _) _ =>
        u1 == .succ (.param p) && l1 == listName && us1 == [.param p] &&
          a1 == ak.array && us2 == [.param p]
      | _ => false
    | _ => false
  let projOk := match env.findProj? ak.array 0 with
    | some entry =>
      decide (entry.ctor = ak.arrayMk) && entry.numParams == 1 && entry.numFields == 1 &&
      decide (entry.off ≤ 1) && entry.levelParams == [p] &&
      decide (entry.structSort = .succ (.param p))
    | none => false
  let toListOk := match env.find? ak.toList with
    | some (.defnInfo cvL val _) =>
      cvL.levelParams == [p] &&
      match val, cvL.type with
      | .lam (.sort u1) (.lam (.app (.const a1 us1) (.bvar 0)) (.proj a2 0 (.bvar 0)) mb2) mb1,
        .forallE (.sort u1') (.forallE (.app (.const a1' us1') (.bvar 0))
          (.app (.const l1' us2') (.bvar 1)) mb2') mb1' =>
        u1 == .succ (.param p) && a1 == ak.array && us1 == [.param p] && a2 == ak.array &&
        u1' == .succ (.param p) && a1' == ak.array && us1' == [.param p] &&
        l1' == listName && us2' == [.param p] && mb1 == mb1' && mb2 == mb2'
      | _, _ => false
    | _ => false
  arrOk && mkOk && projOk && toListOk

/-! ## Keys and stored-shape checkers for F6a (`Array`) -/

/-- Keys for `List.rec` and the stored `list_id_eq` theorem used by `list_canon`. -/
structure ListCanonKeys where
  listRec : KKey
  listIdEq : KKey
  deriving DecidableEq

/-- Keys for the 5 `List` operations and their 13 universe-0 defining equations used by
`BigNatBridge.ListOpsModel`. -/
structure ListOpsKeys where
  kLength : KKey
  kConcat : KKey
  kDropLast : KKey
  kSet : KKey
  kGetD : KKey
  thmLengthNil : KKey
  thmLengthCons : KKey
  thmConcatNil : KKey
  thmConcatCons : KKey
  thmDropLastNil : KKey
  thmDropLastSingle : KKey
  thmDropLastCons2 : KKey
  thmSetNil : KKey
  thmSetZero : KKey
  thmSetSucc : KKey
  thmGetDNil : KKey
  thmGetDZero : KKey
  thmGetDSucc : KKey
  deriving DecidableEq

/-- Bundled keys for F6a (`Array` basis + `List` canonicalizer + `ListOps` equations). -/
structure ArrayAuxKeys where
  ak : ArrayKeys
  lc : ListCanonKeys
  lo : ListOpsKeys

/-- Helper: `List.{u} (#i)`. -/
def listAppK (u : Level) (i : Nat) : KExpr :=
  .app (.const listName [u]) (.bvar i)

/-- Helper: `List.nil.{u} (#i)`. -/
def listNilAppK (u : Level) (i : Nat) : KExpr :=
  .app (.const listNilName [u]) (.bvar i)

/-- Helper: `List.cons.{u} (#i) h t`. -/
def listConsAppK (u : Level) (i : Nat) (h t : KExpr) : KExpr :=
  .app (.app (.app (.const listConsName [u]) (.bvar i)) h) t

/-- Helper: `Array.{u} (#i)`. -/
def arrayAppK (ak : ArrayKeys) (u : Level) (i : Nat) : KExpr :=
  .app (.const ak.array [u]) (.bvar i)

/-- Helper: `Array.toList.{u} (#i) a`. -/
def toListAppK (ak : ArrayKeys) (u : Level) (i : Nat) (a : KExpr) : KExpr :=
  .app (.app (.const ak.toList [u]) (.bvar i)) a

section ArrayCheckEnv

variable (env : KEnv)

def key1StoredB (k : KKey) : Bool :=
  match env.find? k with
  | some ci => ci.toConstantVal.levelParams.length == 1
  | none => false

def listCanonB (lc : ListCanonKeys) : Bool :=
  let recOk := match env.find? lc.listRec with
    | some (.recInfo cvr 4 4 [krlNil, krlCons]) =>
      match cvr.levelParams with
      | [uM, uA] =>
        let φR : LevelParam → Nat := fun q => if q == uM then 1 else 0
        let ms := piMetas 5 cvr.type
        let mm := match cvr.type with
          | .forallE _ (.forallE (.forallE _ _ mm) _ _) _ => mm
          | _ => bm0
        let mcs := match cvr.type with
          | .forallE _ (.forallE _ (.forallE _ (.forallE cty _ _) _) _) _ => piMetas 3 cty
          | _ => []
        let expectedTy : KExpr :=
          .forallE (.sort (.succ (.param uA)))
            (.forallE (.forallE (listAppK (.param uA) 0) (.sort (.param uM)) mm)
              (.forallE (.app (.bvar 0) (listNilAppK (.param uA) 1))
                (.forallE
                  (.forallE (.bvar 2)
                    (.forallE (listAppK (.param uA) 3)
                      (.forallE (.app (.bvar 3) (.bvar 0))
                        (.app (.bvar 4) (listConsAppK (.param uA) 5 (.bvar 2) (.bvar 1)))
                        (bmAt mcs 2)) (bmAt mcs 1)) (bmAt mcs 0))
                  (.forallE (listAppK (.param uA) 3) (.app (.bvar 3) (.bvar 0)) (bmAt ms 4))
                  (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
        let nilOk := match lamSplit 4 krlNil.rhs with
          | some (bsNil, bodyNil) =>
            krlNil.ctor == listNilName && krlNil.nfields == 0 && !krlNil.compareParams &&
            bodyNil == .bvar 1 &&
            bsNil.all fun bm => !bm.2.pw.holds φR
          | none => false
        let consOk := match lamSplit 6 krlCons.rhs with
          | some (bsCons, bodyCons) =>
            let expBody : KExpr :=
              Expr.mkAppN (.bvar 2)
                [.bvar 1, .bvar 0,
                 Expr.mkAppN (.const lc.listRec [.param uM, .param uA])
                   [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 0]]
            krlCons.ctor == listConsName && krlCons.nfields == 2 && !krlCons.compareParams &&
            bodyCons == expBody &&
            decide (bsCons[4]?.map (·.1) = some (.bvar 3)) &&
            decide (bsCons[5]?.map (·.1) = some (listAppK (.param uA) 4)) &&
            bsCons.all fun bm => !bm.2.pw.holds φR
          | none => false
        decide (uM ≠ uA) && decide (cvr.type = expectedTy) && nilOk && consOk &&
        !mm.pw.holds φR && !(bmAt mcs 0).pw.holds φR &&
        !(bmAt mcs 1).pw.holds φR && !(bmAt mcs 2).pw.holds φR
      | _ => false
    | _ => false
  let idOk := match env.find? lc.listIdEq with
    | some (.thmInfo cv _) =>
      cv.levelParams.isEmpty &&
      match cv.type with
      | .forallE _ (.forallE _ (.app (.app _ lhs) _) m2) m1 =>
        let mMot := match lhs with
          | .app (.app (.app (.app _ (.lam _ _ mMot)) _) _) _ => mMot
          | _ => bm0
        let mcs := match lhs with
          | .app (.app _ (.lam _ (.lam _ (.lam _ _ mc3) mc2) mc1)) _ => [mc1, mc2, mc3]
          | _ => []
        let mc1 := bmAt mcs 0
        let mc2 := bmAt mcs 1
        let mc3 := bmAt mcs 2
        let expTy : KExpr :=
          .forallE (.sort (.succ .zero))
            (.forallE (listAppK .zero 0)
              (eqE (.succ .zero) (listAppK .zero 1)
                (Expr.mkAppN (.const lc.listRec [.succ .zero, .zero])
                  [.bvar 1,
                   .lam (listAppK .zero 1) (listAppK .zero 2) mMot,
                   listNilAppK .zero 1,
                   .lam (.bvar 1)
                     (.lam (listAppK .zero 2)
                       (.lam (listAppK .zero 3)
                         (listConsAppK .zero 4 (.bvar 2) (.bvar 0))
                         mc3) mc2) mc1,
                   .bvar 0])
                (.bvar 0)) m2) m1
        decide (mMot.pw = .never ∧ mc1.pw = .never ∧ mc2.pw = .never ∧ mc3.pw = .never ∧
          cv.type = expTy)
      | _ => false
    | _ => false
  recOk && idOk

/-- Check a universe-0 theorem with `n` leading `∀` binders against a builder taking its binder metas. -/
def thm0B (k : KKey) (n : Nat) (mk : List BinderMeta → KExpr) : Bool :=
  match env.find? k with
  | some (.thmInfo cv _) =>
    cv.levelParams.isEmpty && decide (cv.type = mk (piMetas n cv.type))
  | _ => false

def listOpsStoredB (lo : ListOpsKeys) : Bool :=
  key1StoredB env lo.kLength && key1StoredB env lo.kConcat &&
  key1StoredB env lo.kDropLast && key1StoredB env lo.kSet && key1StoredB env lo.kGetD &&
  thm0B env lo.thmLengthNil 1 (fun ms =>
    .forallE (.sort (.succ .zero))
      (eqE (.succ .zero) natK
        (.app (.app (.const lo.kLength [.zero]) (.bvar 0)) (listNilAppK .zero 0))
        (litE 0)) (bmAt ms 0)) &&
  thm0B env lo.thmLengthCons 3 (fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (eqE (.succ .zero) natK
        (.app (.app (.const lo.kLength [.zero]) (.bvar 2))
          (listConsAppK .zero 2 (.bvar 1) (.bvar 0)))
        (.app (.const natSuccName [])
          (.app (.app (.const lo.kLength [.zero]) (.bvar 2)) (.bvar 0))))
      (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)) &&
  thm0B env lo.thmConcatNil 2 (fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0)
      (eqE (.succ .zero) (listAppK .zero 1)
        (.app (.app (.app (.const lo.kConcat [.zero]) (.bvar 1)) (listNilAppK .zero 1)) (.bvar 0))
        (listConsAppK .zero 1 (.bvar 0) (listNilAppK .zero 1)))
      (bmAt ms 1)) (bmAt ms 0)) &&
  thm0B env lo.thmConcatCons 4 (fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE (.bvar 2)
        (eqE (.succ .zero) (listAppK .zero 3)
          (.app (.app (.app (.const lo.kConcat [.zero]) (.bvar 3))
            (listConsAppK .zero 3 (.bvar 2) (.bvar 1))) (.bvar 0))
          (listConsAppK .zero 3 (.bvar 2)
            (.app (.app (.app (.const lo.kConcat [.zero]) (.bvar 3)) (.bvar 1)) (.bvar 0))))
        (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)) &&
  thm0B env lo.thmDropLastNil 1 (fun ms =>
    .forallE (.sort (.succ .zero))
      (eqE (.succ .zero) (listAppK .zero 0)
        (.app (.app (.const lo.kDropLast [.zero]) (.bvar 0)) (listNilAppK .zero 0))
        (listNilAppK .zero 0)) (bmAt ms 0)) &&
  thm0B env lo.thmDropLastSingle 2 (fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0)
      (eqE (.succ .zero) (listAppK .zero 1)
        (.app (.app (.const lo.kDropLast [.zero]) (.bvar 1))
          (listConsAppK .zero 1 (.bvar 0) (listNilAppK .zero 1)))
        (listNilAppK .zero 1)) (bmAt ms 1)) (bmAt ms 0)) &&
  thm0B env lo.thmDropLastCons2 4 (fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (.bvar 1)
      (.forallE (listAppK .zero 2)
        (eqE (.succ .zero) (listAppK .zero 3)
          (.app (.app (.const lo.kDropLast [.zero]) (.bvar 3))
            (listConsAppK .zero 3 (.bvar 2) (listConsAppK .zero 3 (.bvar 1) (.bvar 0))))
          (listConsAppK .zero 3 (.bvar 2)
            (.app (.app (.const lo.kDropLast [.zero]) (.bvar 3))
              (listConsAppK .zero 3 (.bvar 1) (.bvar 0)))))
        (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)) &&
  thm0B env lo.thmSetNil 3 (fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE natK (.forallE (.bvar 1)
      (eqE (.succ .zero) (listAppK .zero 2)
        (Expr.mkAppN (.const lo.kSet [.zero]) [.bvar 2, listNilAppK .zero 2, .bvar 1, .bvar 0])
        (listNilAppK .zero 2)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)) &&
  thm0B env lo.thmSetZero 4 (fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE (.bvar 2)
        (eqE (.succ .zero) (listAppK .zero 3)
          (Expr.mkAppN (.const lo.kSet [.zero])
            [.bvar 3, listConsAppK .zero 3 (.bvar 2) (.bvar 1), litE 0, .bvar 0])
          (listConsAppK .zero 3 (.bvar 0) (.bvar 1)))
        (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)) &&
  thm0B env lo.thmSetSucc 5 (fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE natK (.forallE (.bvar 3)
        (eqE (.succ .zero) (listAppK .zero 4)
          (Expr.mkAppN (.const lo.kSet [.zero])
            [.bvar 4, listConsAppK .zero 4 (.bvar 3) (.bvar 2),
             .app (.const natSuccName []) (.bvar 1), .bvar 0])
          (listConsAppK .zero 4 (.bvar 3)
            (Expr.mkAppN (.const lo.kSet [.zero]) [.bvar 4, .bvar 2, .bvar 1, .bvar 0])))
        (bmAt ms 4)) (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)) &&
  thm0B env lo.thmGetDNil 3 (fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE natK (.forallE (.bvar 1)
      (eqE (.succ .zero) (.bvar 2)
        (Expr.mkAppN (.const lo.kGetD [.zero]) [.bvar 2, listNilAppK .zero 2, .bvar 1, .bvar 0])
        (.bvar 0)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)) &&
  thm0B env lo.thmGetDZero 4 (fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE (.bvar 2)
        (eqE (.succ .zero) (.bvar 3)
          (Expr.mkAppN (.const lo.kGetD [.zero])
            [.bvar 3, listConsAppK .zero 3 (.bvar 2) (.bvar 1), litE 0, .bvar 0])
          (.bvar 2)) (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)) &&
  thm0B env lo.thmGetDSucc 5 (fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE natK (.forallE (.bvar 3)
        (eqE (.succ .zero) (.bvar 4)
          (Expr.mkAppN (.const lo.kGetD [.zero])
            [.bvar 4, listConsAppK .zero 4 (.bvar 3) (.bvar 2),
             .app (.const natSuccName []) (.bvar 1), .bvar 0])
          (Expr.mkAppN (.const lo.kGetD [.zero]) [.bvar 4, .bvar 2, .bvar 1, .bvar 0]))
        (bmAt ms 4)) (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0))

def arrayOpTyOkB (ak : ArrayKeys) (p : LevelParam) (op : ArrayOp) (T : KExpr) : Bool :=
  let u := Level.param p
  let ms := piMetas 5 T
  match op with
  | .emptyWithCapacity =>
    decide (T = .forallE (.sort (.succ u)) (.forallE natK (arrayAppK ak u 1) (bmAt ms 1)) (bmAt ms 0))
  | .size =>
    decide (T = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0) natK (bmAt ms 1)) (bmAt ms 0))
  | .push =>
    decide (T = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
      (.forallE (.bvar 1) (arrayAppK ak u 2) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0))
  | .pop =>
    decide (T = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
      (arrayAppK ak u 1) (bmAt ms 1)) (bmAt ms 0))
  | .setIfInBounds =>
    decide (T = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
      (.forallE natK (.forallE (.bvar 2) (arrayAppK ak u 3) (bmAt ms 3))
        (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0))
  | .getD =>
    decide (T = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
      (.forallE natK (.forallE (.bvar 2) (.bvar 3) (bmAt ms 3))
        (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0))
  | .set =>
    match T with
    | .forallE _ (.forallE _ (.forallE _ (.forallE _ (.forallE D4 _ m5) m4) m3) m2) m1 =>
      D4.allLevelParamsDefined [p] &&
      decide (T = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
        (.forallE natK (.forallE (.bvar 2) (.forallE D4 (arrayAppK ak u 4) m5) m4) m3) m2) m1)
    | _ => false
  | .getInternal =>
    match T with
    | .forallE _ (.forallE _ (.forallE _ (.forallE D3 _ m4) m3) m2) m1 =>
      D3.allLevelParamsDefined [p] &&
      decide (T = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
        (.forallE natK (.forallE D3 (.bvar 3) m4) m3) m2) m1)
    | _ => false
  | _ => false

/-- Decides `ArrayMkOk`. -/
def arrayMkOkB (ak : ArrayKeys) (kc : KKey) (op : ArrayOp) : Bool :=
  decide (op = .mk ∧ kc = ak.arrayMk)

def arrayStmtOkB (ak : ArrayKeys) (lo : ListOpsKeys) (kc kThm : KKey) (op : ArrayOp) : Bool :=
  match env.find? kc, env.find? kThm with
  | some ci, some (.thmInfo cvT _) =>
    match ci.toConstantVal.levelParams, cvT.levelParams with
    | [pC], [pT] =>
      let u := Level.param pT
      let ms := piMetas 5 cvT.type
      arrayOpTyOkB ak pC op ci.toConstantVal.type &&
      match op with
      | .emptyWithCapacity =>
        decide (cvT.type = .forallE (.sort (.succ u)) (.forallE natK
          (eqE (.succ u) (listAppK u 1)
            (toListAppK ak u 1 (.app (.app (.const kc [u]) (.bvar 1)) (.bvar 0)))
            (listNilAppK u 1)) (bmAt ms 1)) (bmAt ms 0))
      | .size =>
        decide (cvT.type = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
          (eqE (.succ .zero) natK
            (.app (.app (.const kc [u]) (.bvar 1)) (.bvar 0))
            (.app (.app (.const lo.kLength [u]) (.bvar 1)) (toListAppK ak u 1 (.bvar 0))))
          (bmAt ms 1)) (bmAt ms 0))
      | .push =>
        decide (cvT.type = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0) (.forallE (.bvar 1)
          (eqE (.succ u) (listAppK u 2)
            (toListAppK ak u 2 (.app (.app (.app (.const kc [u]) (.bvar 2)) (.bvar 1)) (.bvar 0)))
            (.app (.app (.app (.const lo.kConcat [u]) (.bvar 2))
              (toListAppK ak u 2 (.bvar 1))) (.bvar 0)))
          (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0))
      | .pop =>
        decide (cvT.type = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
          (eqE (.succ u) (listAppK u 1)
            (toListAppK ak u 1 (.app (.app (.const kc [u]) (.bvar 1)) (.bvar 0)))
            (.app (.app (.const lo.kDropLast [u]) (.bvar 1)) (toListAppK ak u 1 (.bvar 0))))
          (bmAt ms 1)) (bmAt ms 0))
      | .setIfInBounds =>
        decide (cvT.type = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
          (.forallE natK (.forallE (.bvar 2)
            (eqE (.succ u) (listAppK u 3)
              (toListAppK ak u 3
                (Expr.mkAppN (.const kc [u]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]))
              (Expr.mkAppN (.const lo.kSet [u])
                [.bvar 3, toListAppK ak u 3 (.bvar 2), .bvar 1, .bvar 0]))
            (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0))
      | .getD =>
        decide (cvT.type = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
          (.forallE natK (.forallE (.bvar 2)
            (eqE (.succ u) (.bvar 3)
              (Expr.mkAppN (.const kc [u]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
              (Expr.mkAppN (.const lo.kGetD [u])
                [.bvar 3, toListAppK ak u 3 (.bvar 2), .bvar 1, .bvar 0]))
            (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0))
      | .set =>
        match ci.toConstantVal.type with
        | .forallE _ (.forallE _ (.forallE _ (.forallE _ (.forallE D4 _ _) _) _) _) _ =>
          decide (cvT.type = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
            (.forallE natK (.forallE (.bvar 2)
              (.forallE (D4.instantiateLevelParams [pC] [u])
                (eqE (.succ u) (listAppK u 4)
                  (toListAppK ak u 4
                    (Expr.mkAppN (.const kc [u]) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))
                  (Expr.mkAppN (.const lo.kSet [u])
                    [.bvar 4, toListAppK ak u 4 (.bvar 3), .bvar 2, .bvar 1]))
                (bmAt ms 4)) (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0))
        | _ => false
      | .getInternal =>
        match ci.toConstantVal.type with
        | .forallE _ (.forallE _ (.forallE _ (.forallE D3 _ _) _) _) _ =>
          decide (cvT.type = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
            (.forallE natK (.forallE (D3.instantiateLevelParams [pC] [u])
              (.forallE (.bvar 3)
                (eqE (.succ u) (.bvar 4)
                  (Expr.mkAppN (.const kc [u]) [.bvar 4, .bvar 3, .bvar 2, .bvar 1])
                  (Expr.mkAppN (.const lo.kGetD [u])
                    [.bvar 4, toListAppK ak u 4 (.bvar 3), .bvar 2, .bvar 0]))
                (bmAt ms 4)) (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0))
        | _ => false
      | _ => false
    | _, _ => false
  | _, _ => false

def arrayHeadB (k : KKey) (op : ArrayOp) : Bool :=
  match env.find? k with
  | some ci =>
    decide (ci.toConstantVal.levelParams.length = 1 ∧ op.srcArity ≤ kPis ci.toConstantVal.type)
  | none => false

end ArrayCheckEnv

section ArrayCheckProgram

variable (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId)

def arrayPinsOkB (ak : ArrayKeys) : Bool :=
  (match p.known.arrayMk with
    | some c => decide (c ∈ Sl ∧ κ c = ak.arrayMk ∧ lpsOf c = [ak.lvlParam])
    | none => true) &&
  (match p.known.listNil with
    | some c =>
      decide (c ∈ Sl ∧ κ c = listNilName) &&
      match env.find? listNilName with
      | some ci => decide (lpsOf c = ci.toConstantVal.levelParams)
      | none => false
    | none => true) &&
  (match p.known.listCons with
    | some c =>
      decide (c ∈ Sl ∧ κ c = listConsName) &&
      match env.find? listConsName with
      | some ci => decide (lpsOf c = ci.toConstantVal.levelParams)
      | none => false
    | none => true)

def hasArrayEntry (p : Program) (Sl : List CId) : Bool :=
  Sl.any fun c =>
    match p.table.resolveOf c with
    | some (.array ..) => true
    | _ => false

theorem hasArrayEntry_of_mem {p : Program} {Sl : List CId} {c : CId} {op : ArrayOp} {thm : CId}
    (hc : c ∈ Sl) (hr : p.table.resolveOf c = some (.array op thm)) :
    hasArrayEntry p Sl = true :=
  List.any_eq_true.mpr ⟨c, hc, by simp [hr]⟩

/-- **The `Array` primitive check** (`ArrayFacts`, fail-closed): every `.array` entry of `Sl`
satisfies `ArrayBasis`, `ListBasis`, `ListCanonStored`, `ListOpsStored`, and its stored equation
(or, at `Array.mk`'s entry, is the constructor itself: `arrayMkOkB`, IxMP lane R). -/
def arrayB (aux : ArrayAuxKeys) : Bool :=
  if !hasArrayEntry p Sl then true
  else
    eqBasisB env && listBasisB env && arrayBasisB env aux.ak &&
    listCanonB env aux.lc && listOpsStoredB env aux.lo &&
    arrayPinsOkB p env κ lpsOf Sl aux.ak &&
    Sl.all fun c =>
      match p.table.resolveOf c with
      | some (.array op thm) =>
        arrayHeadB env (κ c) op &&
          (arrayStmtOkB env aux.ak aux.lo (κ c) (κ thm) op || arrayMkOkB aux.ak (κ c) op)
      | _ => true

end ArrayCheckProgram

/-! ## Production untrusted key search and Route M + Array check (`groundCheckArrL`) -/

/-- Level-monomorphic theorems of `env`. -/
def thm0KeysP (env : KEnv) : List KKey :=
  env.consts.filterMap fun ci =>
    match ci with
    | .thmInfo cv _ => if cv.levelParams.isEmpty then some ci.name else none
    | _ => none

/-- First candidate whose stored statement matches `mk` (`thm0B`). Untrusted. -/
def findThm0P (env : KEnv) (cands : List KKey) (n : Nat) (mk : List BinderMeta → KExpr) :
    Option KKey :=
  cands.find? fun k => thm0B env k n mk

/-- Untrusted search for `ListOpsKeys` over `env`. Checked by `listOpsStoredB`. -/
def listOpsKeysOfEnv? (env : KEnv) (kLength kConcat kDropLast kSet kGetD : KKey) :
    Option ListOpsKeys := do
  let cs := thm0KeysP env
  let f := findThm0P env cs
  let thmLengthNil ← f 1 fun ms =>
    .forallE (.sort (.succ .zero))
      (eqE (.succ .zero) natK
        (.app (.app (.const kLength [.zero]) (.bvar 0)) (listNilAppK .zero 0))
        (litE 0)) (bmAt ms 0)
  let thmLengthCons ← f 3 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (eqE (.succ .zero) natK
        (.app (.app (.const kLength [.zero]) (.bvar 2))
          (listConsAppK .zero 2 (.bvar 1) (.bvar 0)))
        (.app (.const natSuccName [])
          (.app (.app (.const kLength [.zero]) (.bvar 2)) (.bvar 0))))
      (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  let thmConcatNil ← f 2 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0)
      (eqE (.succ .zero) (listAppK .zero 1)
        (.app (.app (.app (.const kConcat [.zero]) (.bvar 1)) (listNilAppK .zero 1)) (.bvar 0))
        (listConsAppK .zero 1 (.bvar 0) (listNilAppK .zero 1)))
      (bmAt ms 1)) (bmAt ms 0)
  let thmConcatCons ← f 4 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE (.bvar 2)
        (eqE (.succ .zero) (listAppK .zero 3)
          (.app (.app (.app (.const kConcat [.zero]) (.bvar 3))
            (listConsAppK .zero 3 (.bvar 2) (.bvar 1))) (.bvar 0))
          (listConsAppK .zero 3 (.bvar 2)
            (.app (.app (.app (.const kConcat [.zero]) (.bvar 3)) (.bvar 1)) (.bvar 0))))
        (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  let thmDropLastNil ← f 1 fun ms =>
    .forallE (.sort (.succ .zero))
      (eqE (.succ .zero) (listAppK .zero 0)
        (.app (.app (.const kDropLast [.zero]) (.bvar 0)) (listNilAppK .zero 0))
        (listNilAppK .zero 0)) (bmAt ms 0)
  let thmDropLastSingle ← f 2 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0)
      (eqE (.succ .zero) (listAppK .zero 1)
        (.app (.app (.const kDropLast [.zero]) (.bvar 1))
          (listConsAppK .zero 1 (.bvar 0) (listNilAppK .zero 1)))
        (listNilAppK .zero 1)) (bmAt ms 1)) (bmAt ms 0)
  let thmDropLastCons2 ← f 4 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (.bvar 1)
      (.forallE (listAppK .zero 2)
        (eqE (.succ .zero) (listAppK .zero 3)
          (.app (.app (.const kDropLast [.zero]) (.bvar 3))
            (listConsAppK .zero 3 (.bvar 2) (listConsAppK .zero 3 (.bvar 1) (.bvar 0))))
          (listConsAppK .zero 3 (.bvar 2)
            (.app (.app (.const kDropLast [.zero]) (.bvar 3))
              (listConsAppK .zero 3 (.bvar 1) (.bvar 0)))))
        (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  let thmSetNil ← f 3 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE natK (.forallE (.bvar 1)
      (eqE (.succ .zero) (listAppK .zero 2)
        (Expr.mkAppN (.const kSet [.zero]) [.bvar 2, listNilAppK .zero 2, .bvar 1, .bvar 0])
        (listNilAppK .zero 2)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  let thmSetZero ← f 4 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE (.bvar 2)
        (eqE (.succ .zero) (listAppK .zero 3)
          (Expr.mkAppN (.const kSet [.zero])
            [.bvar 3, listConsAppK .zero 3 (.bvar 2) (.bvar 1), litE 0, .bvar 0])
          (listConsAppK .zero 3 (.bvar 0) (.bvar 1)))
        (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  let thmSetSucc ← f 5 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE natK (.forallE (.bvar 3)
        (eqE (.succ .zero) (listAppK .zero 4)
          (Expr.mkAppN (.const kSet [.zero])
            [.bvar 4, listConsAppK .zero 4 (.bvar 3) (.bvar 2),
             .app (.const natSuccName []) (.bvar 1), .bvar 0])
          (listConsAppK .zero 4 (.bvar 3)
            (Expr.mkAppN (.const kSet [.zero]) [.bvar 4, .bvar 2, .bvar 1, .bvar 0])))
        (bmAt ms 4)) (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  let thmGetDNil ← f 3 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE natK (.forallE (.bvar 1)
      (eqE (.succ .zero) (.bvar 2)
        (Expr.mkAppN (.const kGetD [.zero]) [.bvar 2, listNilAppK .zero 2, .bvar 1, .bvar 0])
        (.bvar 0)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  let thmGetDZero ← f 4 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE (.bvar 2)
        (eqE (.succ .zero) (.bvar 3)
          (Expr.mkAppN (.const kGetD [.zero])
            [.bvar 3, listConsAppK .zero 3 (.bvar 2) (.bvar 1), litE 0, .bvar 0])
          (.bvar 2)) (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  let thmGetDSucc ← f 5 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE natK (.forallE (.bvar 3)
        (eqE (.succ .zero) (.bvar 4)
          (Expr.mkAppN (.const kGetD [.zero])
            [.bvar 4, listConsAppK .zero 4 (.bvar 3) (.bvar 2),
             .app (.const natSuccName []) (.bvar 1), .bvar 0])
          (Expr.mkAppN (.const kGetD [.zero]) [.bvar 4, .bvar 2, .bvar 1, .bvar 0]))
        (bmAt ms 4)) (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  pure { kLength, kConcat, kDropLast, kSet, kGetD, thmLengthNil, thmLengthCons, thmConcatNil,
         thmConcatCons, thmDropLastNil, thmDropLastSingle, thmDropLastCons2, thmSetNil,
         thmSetZero, thmSetSucc, thmGetDNil, thmGetDZero, thmGetDSucc }

/-- Untrusted search for `ArrayAuxKeys` over `(env, keyAt)`. Checked by `arrayB`. -/
def arrayAuxOfEnv? (env : KEnv) (keyAt : Ixon.Address → Option KKey) : Option ArrayAuxKeys := do
  let pins := IxCC.Src.Table.ArrayPins.fixed
  let key := fun (n : Option Nat) => n.bind fun n => keyAt (IxCC.Src.Pinned.addrOfNat n)
  let array ← key pins.arrayType
  let arrayMk ← key pins.arrayMk
  let toList ← key pins.arrayToList
  let lvlParam ← (env.find? array).bind fun ci => ci.toConstantVal.levelParams.head?
  let kLength ← key pins.listLength
  let kConcat ← key pins.listConcat
  let kDropLast ← key pins.listDropLast
  let kSet ← key pins.listSet
  let kGetD ← key pins.listGetD
  let listRec ← (env.consts.find? fun ci =>
    match ci with
    | .recInfo _ 4 4 [r0, _] => r0.ctor == listNilName
    | _ => false).map (·.name)
  let listIdEq ← (thm0KeysP env).find? fun k => listCanonB env { listRec, listIdEq := k }
  let lo ← listOpsKeysOfEnv? env kLength kConcat kDropLast kSet kGetD
  pure { ak := { array, arrayMk, toList, lvlParam }, lc := { listRec, listIdEq }, lo }

/-- Dummy `ArrayAuxKeys` used when `Sl` contains no `.array` entry (never read by `arrayB` when
`hasArr = false`; fails `arrayB` closed if `hasArr = true`). -/
def arrayAuxDummy : ArrayAuxKeys :=
  { ak := { array := natName, arrayMk := natName, toList := natName, lvlParam := 0 },
    lc := { listRec := natName, listIdEq := natName },
    lo := { kLength := natName, kConcat := natName, kDropLast := natName, kSet := natName,
            kGetD := natName, thmLengthNil := natName, thmLengthCons := natName,
            thmConcatNil := natName, thmConcatCons := natName, thmDropLastNil := natName,
            thmDropLastSingle := natName, thmDropLastCons2 := natName, thmSetNil := natName,
            thmSetZero := natName, thmSetSucc := natName, thmGetDNil := natName,
            thmGetDZero := natName, thmGetDSucc := natName } }

/-- True when `c` is declared as a constructor in `p` and is not resolved as a `.case` or `.eqn`
entry (so it has no run terms, is not a recursor, and is never dispatched as a `.case` head). -/
def isCtorDecl (p : Program) (c : CId) : Bool :=
  (match p.table.resolveOf c with
   | some (.case _) | some (.eqn _ _) => false
   | _ => true) &&
  (match p.decl? c with
   | some (.ctor ..) => true
   | _ => false)

/-- Production check for `OkInCtor p ann Inst c ls`: either `okInPB p ann Inst c ls` OR `c` is a
constructor (`isCtorDecl p c`) at the right level count whose instance `(c, ls)` is recorded in
`Inst`. -/
def okInCtorPB (p : Program) (ann : IxCC.Src.Relevance.Ann) (Inst : List (CId × Levels))
    (c : CId) (ls : Levels) : Bool :=
  okInPB p ann Inst c ls ||
    ((ls.length == lvlsOf p c) && isCtorDecl p c && decide ((c, ls) ∈ Inst))

/-- Optional variant of `okInCtorPB` (`none` succeeds vacuously). -/
def optOkInCtorPB (p : Program) (ann : IxCC.Src.Relevance.Ann) (Inst : List (CId × Levels))
    (oc : Option CId) (ls : Levels) : Bool :=
  match oc with
  | some c => okInCtorPB p ann Inst c ls
  | none => true

/-- Production check for `OkIn` on `Array.mk`, `List.nil`, `List.cons` at `[0]` (without `Prod.mk`). -/
def arrOkPB (p : Program) (ann : IxCC.Src.Relevance.Ann) (Inst : List (CId × Levels)) : Bool :=
  optOkInPB p ann Inst p.known.arrayMk [0] &&
  optOkInPB p ann Inst p.known.listNil [0] &&
  optOkInPB p ann Inst p.known.listCons [0]

/-- Production check for `OkInCtor` on `Array.mk`, `List.nil`, `List.cons` at `[0]` (allows
constructors that only appear in input data or pattern matching without being called as
expressions, so `ann.constRel?` may omit them while `Inst` records their level `[0]`). -/
def arrOkCtorPB (p : Program) (ann : IxCC.Src.Relevance.Ann) (Inst : List (CId × Levels)) : Bool :=
  optOkInCtorPB p ann Inst p.known.arrayMk [0] &&
  optOkInCtorPB p ann Inst p.known.listNil [0] &&
  optOkInCtorPB p ann Inst p.known.listCons [0]

/-- Production check that `Sl` contains no `.limb` entry (F6l). -/
def noLimbPB (p : Program) (Sl : List CId) : Bool :=
  Sl.all fun c =>
    match p.table.resolveOf c with
    | some (.limb ..) => false
    | _ => true

/-- Extend `Inst` with the constructors F6a materializes (`Array.mk`, `List.nil`, `List.cons` at `[0]`). -/
def instWithArraysP (src : Program) (Inst : List (CId × Levels)) : List (CId × Levels) :=
  let extra := ([src.known.arrayMk, src.known.listNil, src.known.listCons].filterMap id).map
      (·, ([0] : Levels))
  Inst ++ extra.filter (!Inst.contains ·)

/-- Extend `Sl` with the constructors F6a materializes (`Array.mk`, `List.nil`, `List.cons`). -/
def slWithArraysP (src : Program) (Sl : List CId) : List CId :=
  Sl ++ ([src.known.arrayMk, src.known.listNil, src.known.listCons].filterMap id).filter
    (!Sl.contains ·)

/-- **Production Route M + F6a (`Array`) grounding conjuncts** (without limb entries):
`checkPartsBigNatCoreB` with `"eqnCorrStr"` → `"eqnCorrLet"`, `"valueCorrStr"` → `"valueCorrLet"`,
`"letWit"` → `"letWitL"`, plus `"array"` (`arrayB`), `"noLimb"` (`noLimbPB`), and
`"letTyped"` (`letTypedCheckB`). -/
def checkPartsArrL (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) (arrAux : ArrayAuxKeys) :
    List (String × Bool) :=
  ((checkPartsBigNatCoreB p env κ lpsOf ann Sl).map fun nb =>
    if nb.1 = "eqnCorrStr" then ("eqnCorrLet", Sl.all (eqnCorrLetB p env κ lpsOf))
    else if nb.1 = "valueCorrStr" then ("valueCorrLet", Sl.all (valueCorrLetB p env κ lpsOf))
    else if nb.1 = "letWit" then ("letWitL", Sl.all (letWitLB p env κ))
    else nb) ++
  [ ("array", arrayB p env κ lpsOf Sl arrAux),
    ("noLimb", noLimbPB p Sl),
    ("letTyped", letTypedCheckB p env κ lpsOf ann Sl) ]

/-- **Production Route M + F6a (`Array`) grounding check** (`checkPartsArrL` + `punitSortB`,
`Denotes`-free). Equivalent to `groundCheckBigNatL ... && noLimbB`. -/
def groundCheckArrL (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) (arrAux : ArrayAuxKeys) : Bool :=
  (checkPartsArrL p env κ lpsOf ann Sl arrAux).all (·.2) && Sl.all (punitSortB p env κ)

end IxCC.Grounding
