import IxCC.Ground.LetTyped
import IxCC.Src.Table.Array

/-!
# Production `Denotes`-free Array & Route M Grounding Decisions (`IxCC.Ground.ArrayCheck`)

Moves the pure Boolean `Array` grounding checks (`eqE`, `listBasisB`, `ArrayKeys`, `arrayBasisB`,
`ListCanonKeys`, `ListOpsKeys`, `ArrayAuxKeys`, `listCanonB`, `listOpsStoredB`, `arrayStmtOkB`,
`arrayMkOkB`, `arrayHeadB`, `arrayPinsOkB`, `arrayB`) out of `IxCCGrounding.{NatLibBridge,ArrayFire}`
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
`NatLibBridge.ListOpsModel`. -/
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

/-- An `Array` primitive's head: one level parameter (none for the representation primitives,
`ArrayOp.isNatRep`), a binder for every argument. -/
def arrayHeadB (k : KKey) (op : ArrayOp) : Bool :=
  match env.find? k with
  | some ci =>
    decide (ci.toConstantVal.levelParams.length = (if op.isNatRep then 0 else 1) ∧
      op.srcArity ≤ kPis ci.toConstantVal.type)
  | none => false

end ArrayCheckEnv

/-! ## The representation primitives' stored equations (`toLimbs`, `ofLimbs`)

The statements a closure's theorems must have for `IxCC.NatRep.toLimbs` (key `kTo`) and
`IxCC.NatRep.ofLimbs` (key `kOf`) to have a meaning in every model of the environment
(`IxCCGrounding.NatRepModel`): the four canonical equations of `IxCC.Nat.Rep`
(`toLimbs_zero_eqn`, `toLimbs_succ_eqn`, `ofLimbs_nil_eqn`, `ofLimbs_cons_eqn`) in kernel syntax,
over `UInt64`'s tower keys, the `Array` keys, `List`'s constructors and `Nat`'s operations.
`18446744073709551616` is `2^64`. -/

/-- The keys of the two primitives and of their four canonical equations. -/
structure NatRepKeys where
  toLimbs : KKey
  ofLimbs : KKey
  thmToZero : KKey
  thmToSucc : KKey
  thmOfNil : KKey
  thmOfCons : KKey
  deriving DecidableEq

/-- The radix `2^64` as a raw literal. -/
def limbRadix : Nat := 18446744073709551616

section Stmt

variable (tk : TowKeys) (ak : ArrayKeys)

/-- `UInt64`. -/
def u64K : KExpr := .const tk.ty []

/-- `List.{0} UInt64`. -/
def listU64K : KExpr := .app (.const listName [.zero]) (u64K tk)

/-- `@Array.toList.{0} UInt64 a`. -/
def toListU64K (a : KExpr) : KExpr := Expr.mkAppN (.const ak.toList [.zero]) [u64K tk, a]

/-- `@Array.mk.{0} UInt64 l`. -/
def mkU64K (l : KExpr) : KExpr := Expr.mkAppN (.const ak.arrayMk [.zero]) [u64K tk, l]

/-- `toLimbs_zero_eqn`: `Array.toList (toLimbs 0) = []`. -/
def toZeroK (kTo : KKey) : KExpr :=
  eqE (.succ .zero) (listU64K tk) (toListU64K tk ak (.app (.const kTo []) (litE 0)))
    (.app (.const listNilName [.zero]) (u64K tk))

/-- `toLimbs_succ_eqn`'s body (`n` is `#0`): `Array.toList (toLimbs (succ n)) =
ofNat (succ n % 2^64) :: Array.toList (toLimbs (succ n / 2^64))`. -/
def toSuccBodyK (kTo : KKey) : KExpr :=
  let sn : KExpr := .app succK (.bvar 0)
  eqE (.succ .zero) (listU64K tk) (toListU64K tk ak (.app (.const kTo []) sn))
    (Expr.mkAppN (.const listConsName [.zero])
      [u64K tk, .app (.const tk.ofNat []) (Expr.mkAppN (.const (primKey .mod) []) [sn, litE limbRadix]),
       toListU64K tk ak (.app (.const kTo [])
         (Expr.mkAppN (.const (primKey .div) []) [sn, litE limbRadix]))])

/-- `toLimbs_succ_eqn`. -/
def toSuccK (kTo : KKey) (ms : List BinderMeta) : KExpr :=
  .forallE natK (toSuccBodyK tk ak kTo) (bmAt ms 0)

/-- `ofLimbs_nil_eqn`: `ofLimbs (Array.mk []) = 0`. -/
def ofNilK (kOf : KKey) : KExpr :=
  eqE (.succ .zero) natK (.app (.const kOf []) (mkU64K tk ak (.app (.const listNilName [.zero]) (u64K tk))))
    (litE 0)

/-- `ofLimbs_cons_eqn`'s body (`x` is `#1`, `ls` is `#0`): `ofLimbs (Array.mk (ofNat x :: ls)) =
x % 2^64 + 2^64 * ofLimbs (Array.mk ls)`. -/
def ofConsBodyK (kOf : KKey) : KExpr :=
  eqE (.succ .zero) natK
    (.app (.const kOf []) (mkU64K tk ak (Expr.mkAppN (.const listConsName [.zero])
      [u64K tk, .app (.const tk.ofNat []) (.bvar 1), .bvar 0])))
    (Expr.mkAppN (.const (primKey .add) [])
      [Expr.mkAppN (.const (primKey .mod) []) [.bvar 1, litE limbRadix],
       Expr.mkAppN (.const (primKey .mul) [])
         [litE limbRadix, .app (.const kOf []) (mkU64K tk ak (.bvar 0))]])

/-- `ofLimbs_cons_eqn`. -/
def ofConsK (kOf : KKey) (ms : List BinderMeta) : KExpr :=
  .forallE natK (.forallE (listU64K tk) (ofConsBodyK tk ak kOf) (bmAt ms 1)) (bmAt ms 0)

/-- `toLimbs`'s stored type: `Nat → Array.{0} UInt64`. -/
def toTyK (ms : List BinderMeta) : KExpr :=
  .forallE natK (.app (.const ak.array [.zero]) (u64K tk)) (bmAt ms 0)

/-- `ofLimbs`'s stored type: `Array.{0} UInt64 → Nat`. -/
def ofTyK (ms : List BinderMeta) : KExpr :=
  .forallE (.app (.const ak.array [.zero]) (u64K tk)) natK (bmAt ms 0)

end Stmt

/-- A level-monomorphic constant stored with a type built from its binder metas. -/
def const0TyB (env : KEnv) (k : KKey) (n : Nat) (mk : List BinderMeta → KExpr) : Bool :=
  match env.find? k with
  | some ci =>
    ci.toConstantVal.levelParams.isEmpty &&
      decide (ci.toConstantVal.type = mk (piMetas n ci.toConstantVal.type))
  | none => false

/-- **`toLimbs` and its two canonical equations stored** (decided): `toLimbs` at its type,
`toLimbs_zero_eqn` and `toLimbs_succ_eqn` at their canonical statements, and `Nat.mod`/`Nat.div`. -/
def toLimbsStoredB (env : KEnv) (tk : TowKeys) (ak : ArrayKeys)
    (kTo thmToZero thmToSucc : KKey) : Bool :=
  const0TyB env kTo 1 (toTyK tk ak) &&
  thm0B env thmToZero 0 (fun _ => toZeroK tk ak kTo) &&
  thm0B env thmToSucc 1 (toSuccK tk ak kTo) &&
  [IxCC.Src.PrimOp.mod, .div].all (fun o => keyStoredB env (primKey o))

/-- **`ofLimbs` and its two canonical equations stored** (decided): `ofLimbs` at its type,
`ofLimbs_nil_eqn` and `ofLimbs_cons_eqn` at their canonical statements, and `Nat.{add,mul,mod}`. -/
def ofLimbsStoredB (env : KEnv) (tk : TowKeys) (ak : ArrayKeys)
    (kOf thmOfNil thmOfCons : KKey) : Bool :=
  const0TyB env kOf 1 (ofTyK tk ak) &&
  thm0B env thmOfNil 0 (fun _ => ofNilK tk ak kOf) &&
  thm0B env thmOfCons 2 (ofConsK tk ak kOf) &&
  [IxCC.Src.PrimOp.add, .mul, .mod].all (fun o => keyStoredB env (primKey o))

/-- **The two primitives and their four equations stored** (decided): the primitives at their
types, the theorems at their canonical statements, and `Nat`'s operations the statements name. -/
def natRepStoredB (env : KEnv) (tk : TowKeys) (ak : ArrayKeys) (nk : NatRepKeys) : Bool :=
  const0TyB env nk.toLimbs 1 (toTyK tk ak) &&
  const0TyB env nk.ofLimbs 1 (ofTyK tk ak) &&
  thm0B env nk.thmToZero 0 (fun _ => toZeroK tk ak nk.toLimbs) &&
  thm0B env nk.thmToSucc 1 (toSuccK tk ak nk.toLimbs) &&
  thm0B env nk.thmOfNil 0 (fun _ => ofNilK tk ak nk.ofLimbs) &&
  thm0B env nk.thmOfCons 2 (ofConsK tk ak nk.ofLimbs) &&
  [IxCC.Src.PrimOp.add, .mul, .mod, .div].all (fun o => keyStoredB env (primKey o))

/-- `UInt64 : Type` and `UInt64.ofNat : Nat → UInt64` stored without level parameters. -/
def uint64BasisB (env : KEnv) (tk : TowKeys) : Bool :=
  (match env.find? tk.ty with
    | some ci => ci.toConstantVal.levelParams.isEmpty &&
        ci.toConstantVal.type == .sort (.succ .zero)
    | none => false) &&
  (match env.find? tk.ofNat with
    | some ci =>
      ci.toConstantVal.levelParams.isEmpty &&
      match ci.toConstantVal.type with
      | .forallE (.const kN []) (.const kU []) _ => kN == natName && kU == tk.ty
      | _ => false
    | none => false)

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

/-- The `.array` entry of `Sl` for operation `op`, with its theorem. Untrusted. -/
def natRepEntryP (op : ArrayOp) : Option (CId × CId) :=
  Sl.findSome? fun c =>
    match p.table.resolveOf c with
    | some (.array op' thm) => if op' == op then some (c, thm) else none
    | _ => none

/-- A level-monomorphic theorem of `env` stated as `mk` (`thm0B`). Untrusted. -/
def findThm0EnvP (n : Nat) (mk : List BinderMeta → KExpr) : Option KKey :=
  (env.consts.find? fun ci => thm0B env ci.name n mk).map (·.name)

/-- Untrusted search for `NatRepKeys`: the two primitives and their table theorems (the successor
and `cons` equations) from `Sl`'s entries, the zero and `nil` equations from `env`. Checked by
`natRepStoredB`. -/
def natRepKeysP (tk : TowKeys) (ak : ArrayKeys) : Option NatRepKeys := do
  let (cT, thT) ← natRepEntryP p Sl .toLimbs
  let (cO, thO) ← natRepEntryP p Sl .ofLimbs
  let thmToZero ← findThm0EnvP env 0 fun _ => toZeroK tk ak (κ cT)
  let thmOfNil ← findThm0EnvP env 0 fun _ => ofNilK tk ak (κ cO)
  pure { toLimbs := κ cT, ofLimbs := κ cO, thmToZero, thmToSucc := κ thT, thmOfNil,
         thmOfCons := κ thO }

/-- **Per-primitive stored-equation check for `toLimbs` or `ofLimbs`**: finds the base-case
theorem (`toLimbs_zero_eqn` or `ofLimbs_nil_eqn`) in `env` and checks only that primitive's type,
canonical equations, and `Nat` operations. -/
def natRepOpB (env : KEnv) (tk : TowKeys) (ak : ArrayKeys) (kC : KKey) (op : ArrayOp)
    (kThm : KKey) : Bool :=
  match op with
  | .toLimbs =>
    match findThm0EnvP env 0 fun _ => toZeroK tk ak kC with
    | some thmToZero => toLimbsStoredB env tk ak kC thmToZero kThm
    | none => false
  | .ofLimbs =>
    match findThm0EnvP env 0 fun _ => ofNilK tk ak kC with
    | some thmOfNil => ofLimbsStoredB env tk ak kC thmOfNil kThm
    | none => false
  | _ => false

/-- **A representation primitive's entry** (`NatRepEntryOk`): the 64-bit width's facts, `UInt64`'s
basis, and the entry's own primitive and two canonical equations stored (`natRepOpB`: `toLimbs` and
`ofLimbs` are checked independently). -/
def natRepB (aux : ArrayAuxKeys) (c : CId) (op : ArrayOp) (thm : CId) : Bool :=
  widthB p env κ lpsOf Sl .w64 &&
  match towKeys? p κ .w64 with
  | some tk =>
    uint64BasisB env tk &&
    natRepOpB env tk aux.ak (κ c) op (κ thm)
  | none => false

/-- **The `Array` primitive check** (`ArrayFacts`, fail-closed): every `.array` entry of `Sl`
satisfies `ArrayBasis`, `ListBasis`, `ListCanonStored`, `ListOpsStored`, and its stored equation
(or, at `Array.mk`'s entry, is the constructor itself: `arrayMkOkB`, IxMP lane R; at a
representation primitive's entry, `natRepB`). -/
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
          (if op.isNatRep then natRepB p env κ lpsOf Sl aux c op thm
           else arrayStmtOkB env aux.ak aux.lo (κ c) (κ thm) op || arrayMkOkB aux.ak (κ c) op)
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
  let key := fun (n : Option Nat) => n.bind fun n => keyAt (IxCC.Src.Pinned.addrOfNat n)
  let pins := match key IxCC.Src.Table.ArrayPins.v437B2M16.arrayType with
    | some _ => IxCC.Src.Table.ArrayPins.v437B2M16
    | none => IxCC.Src.Table.ArrayPins.fixed
  let array ← key pins.arrayType
  let arrayMk ← key pins.arrayMk
  let toList ← key pins.arrayToList
  let lvlParam ← (env.find? array).bind fun ci => ci.toConstantVal.levelParams.head?
  let kLength ← key pins.listLength
  let kConcat ← key pins.listConcat
  let kDropLast ← key pins.listDropLast
  let kSet ← key pins.listSet
  let kGetD ← key pins.listGetD <|> key IxCC.Src.Table.ArrayPins.v437.listGetD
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

/-! ## The `BigNat` core conjuncts with the typed-let correspondence -/

/-- **The `BigNat` core conjuncts**: `checkPartsWP` with `"word"` narrowed to `wordBOnly`,
`"caseShapeP"`/`"caseProg"` gated on reachable constants, `"eqnCorr"`, `"valueCorr"` and
`"letWit"` read through `corrLetSB` and `witDomsL`, `"strs"` widened to the closure's literals
checked (`strLitsB`), plus `listCtorsPB`. -/
def checkPartsNatLibCoreL (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : List (String × Bool) :=
  ((checkPartsWP p env κ lpsOf ann Sl).map fun nb =>
    if nb.1 = "word" then ("wordOnly", wordBOnly p env κ lpsOf Sl)
    else if nb.1 = "caseShapeP" then ("caseShapeOkP", Sl.all (caseShapeOkPPB p env κ ann))
    else if nb.1 = "caseProg" then ("caseProgOkP", Sl.all (caseProgOkPPB p env κ ann Sl))
    else if nb.1 = "eqnCorr" then ("eqnCorrLet", Sl.all (eqnCorrLetB p env κ lpsOf))
    else if nb.1 = "valueCorr" then ("valueCorrLet", Sl.all (valueCorrLetB p env κ lpsOf))
    else if nb.1 = "letWit" then ("letWitL", Sl.all (letWitLB p env κ))
    else if nb.1 = "strs" then ("strLits", strLitsB p env κ lpsOf Sl)
    else nb) ++
  [("listCtors", listCtorsPB env)]

/-- The part names of `checkPartsNatLibCoreL`, in order. -/
theorem checkPartsNatLibCoreL_names (p : Program) (env : KEnv) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) :
    (checkPartsNatLibCoreL p env κ lpsOf ann Sl).map (·.1) =
      ["stored", "lvls", "nodup", "noCsimp", "wordOnly", "declOk", "recShape", "notOpaque",
       "prim", "ctor", "caseRecP", "defn", "eqnNames", "proj", "pins", "natBasis", "eqBasis",
       "eqnShape", "eqnCorrLet", "eqnClosed", "valueCorrLet", "valueClosed", "letWitL",
       "okClosed", "caseShapeOkP", "caseProgOkP", "strLits", "listCtors"] := by
  simp [checkPartsNatLibCoreL, checkPartsWP, checkPartsW, checkParts, checkPartsWith]

/-- **The `BigNat` core check**: `checkPartsNatLibCoreL`, `letTypedCheckB`, an array/limb
callback (so production stays `Denotes`-free) and `punitSortB` on `Sl`. -/
def groundCheckNatLibCoreL (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId)
    (arrLimbCheck : Program → KEnv → (CId → KKey) → (CId → List Nat) → List CId → Bool :=
      fun _ _ _ _ _ => true) : Bool :=
  (checkPartsNatLibCoreL p env κ lpsOf ann Sl).all (·.2) &&
  letTypedCheckB p env κ lpsOf ann Sl &&
  arrLimbCheck p env κ lpsOf Sl &&
  Sl.all (punitSortB p env κ)

/-- **Production Route M + F6a (`Array`) grounding conjuncts** (without limb entries):
`checkPartsNatLibCoreL` plus `"array"` (`arrayB`), `"noLimb"` (`noLimbPB`), and
`"letTyped"` (`letTypedCheckB`). -/
def checkPartsArrL (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) (arrAux : ArrayAuxKeys) :
    List (String × Bool) :=
  checkPartsNatLibCoreL p env κ lpsOf ann Sl ++
  [ ("array", arrayB p env κ lpsOf Sl arrAux),
    ("noLimb", noLimbPB p Sl),
    ("letTyped", letTypedCheckB p env κ lpsOf ann Sl) ]

/-- **Production Route M + F6a (`Array`) grounding check** (`checkPartsArrL` + `punitSortB`,
`Denotes`-free). Equivalent to `groundCheckNatLibL ... && noLimbB`. -/
def groundCheckArrL (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) (arrAux : ArrayAuxKeys) : Bool :=
  (checkPartsArrL p env κ lpsOf ann Sl arrAux).all (·.2) && Sl.all (punitSortB p env κ)

section NatRepGuards

private def nrTk : TowKeys :=
  { ty := charName, ofNat := stringName, u := boolTrueName, b := boolFalseName,
    f := eqReflName, le := eqName }

private def nrAk : ArrayKeys :=
  { array := listName, arrayMk := listNilName, toList := listConsName, lvlParam := 0 }

private def nrAx (k : KKey) (T : KExpr) : ConstantInfo .anon :=
  .axiomInfo { name := k, levelParams := [], type := T }

private def nrThm (k : KKey) (T : KExpr) : ConstantInfo .anon :=
  .thmInfo { name := k, levelParams := [], type := T } (.sort .zero)

private def nrToOnlyEnv : KEnv :=
  { consts := [
      nrAx natSubName (toTyK nrTk nrAk []),
      nrThm natPowName (toZeroK nrTk nrAk natSubName),
      nrThm natGcdName (toSuccK nrTk nrAk natSubName []),
      nrAx (primKey .mod) natK,
      nrAx (primKey .div) natK] }

private def nrOfOnlyEnv : KEnv :=
  { consts := [
      nrAx natBeqName (ofTyK nrTk nrAk []),
      nrThm natBleName (ofNilK nrTk nrAk natBeqName),
      nrThm natLandName (ofConsK nrTk nrAk natBeqName []),
      nrAx (primKey .add) natK,
      nrAx (primKey .mul) natK,
      nrAx (primKey .mod) natK] }

#guard natRepOpB nrToOnlyEnv nrTk nrAk natSubName .toLimbs natGcdName
#guard !natRepOpB nrToOnlyEnv nrTk nrAk natBeqName .ofLimbs natLandName
#guard !natRepOpB nrToOnlyEnv nrTk nrAk natSubName .toLimbs natPowName
#guard natRepOpB nrOfOnlyEnv nrTk nrAk natBeqName .ofLimbs natLandName
#guard !natRepOpB nrOfOnlyEnv nrTk nrAk natSubName .toLimbs natGcdName
#guard !natRepOpB nrOfOnlyEnv nrTk nrAk natBeqName .ofLimbs natBleName

end NatRepGuards

end IxCC.Grounding
