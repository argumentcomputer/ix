import IxCCGrounding.LimbFire
import IxCCGrounding.RecOrdinary

/-!
# F6a's meaning from the checked `Array` facts (`IxCCGrounding.ArrayFire`)

Connects `SrcEval`'s F6a firing (`Resolve.array op thm`, `Program.arrayValue`) to `BigNatBridge`'s
already-proved model-level `ArraySpec` acceleration theorems over `Ix.Kernel.Model`:
* `arrayEmpty_accel`
* `arraySize_accel`
* `arrayPush_accel`
* `arrayPop_accel`
* `arraySetIfInBounds_accel`
* `arrayGetD_accel`
* `arraySet_of_toList_eqn` (for `.set` using the fitting 5th proof argument directly)

Key theorem **`list_canon`** (and **`array_canon`**): canonicalizes any `List` / `Array` value in
`RelV` to `listSet M A Xs` / `arraySet M ak A Xs` **without `CtorCanon`**, using `paramsBlindIotaG`
on `List.rec` (both rules `compareParams = false`) + stored `list_id_eq` + `array_eta` /
`M.proj_law`.
-/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels ArrayOp)

universe w

/-! ## Keys and stored-shape specifications for F6a -/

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

/-! ## Stored shapes: `ListCanonStored`, `ListOpsStored`, `ArrayOpStored` -/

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

/-- `List.rec` stored with its 2 `compareParams = false` rules, and `list_id_eq` stored at universe 0. -/
structure ListCanonStored (env : KEnv) (lc : ListCanonKeys) : Prop where
  recStored : ∃ (cvr : ConstantVal .anon) (uM uA : LevelParam)
      (krlNil krlCons : RecRule .anon)
      (m1 m2 m3 m4 m5 mm mc1 mc2 mc3 : BinderMeta)
      (bsNil bsCons : List (KExpr × BinderMeta)),
      env.find? lc.listRec = some (.recInfo cvr 4 4 [krlNil, krlCons]) ∧
      cvr.levelParams = [uM, uA] ∧ uM ≠ uA ∧
      cvr.type =
        .forallE (.sort (.succ (.param uA)))
          (.forallE (.forallE (listAppK (.param uA) 0) (.sort (.param uM)) mm)
            (.forallE (.app (.bvar 0) (listNilAppK (.param uA) 1))
              (.forallE
                (.forallE (.bvar 2)
                  (.forallE (listAppK (.param uA) 3)
                    (.forallE (.app (.bvar 3) (.bvar 0))
                      (.app (.bvar 4) (listConsAppK (.param uA) 5 (.bvar 2) (.bvar 1)))
                      mc3) mc2) mc1)
                (.forallE (listAppK (.param uA) 3) (.app (.bvar 3) (.bvar 0)) m5)
                m4) m3) m2) m1 ∧
      krlNil.ctor = listNilName ∧ krlNil.nfields = 0 ∧ krlNil.compareParams = false ∧
      krlNil.rhs = lamTele bsNil (.bvar 1) ∧ bsNil.length = 4 ∧
      (∀ bm ∈ bsNil, bm.2.pw.holds (fun q => if q == uM then 1 else 0) = false) ∧
      krlCons.ctor = listConsName ∧ krlCons.nfields = 2 ∧ krlCons.compareParams = false ∧
      krlCons.rhs = lamTele bsCons
        (Expr.mkAppN (.bvar 2)
          [.bvar 1, .bvar 0,
           Expr.mkAppN (.const lc.listRec [.param uM, .param uA])
             [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 0]]) ∧
      bsCons.length = 6 ∧
      bsCons[4]?.map (·.1) = some (.bvar 3) ∧
      bsCons[5]?.map (·.1) = some (listAppK (.param uA) 4) ∧
      (∀ bm ∈ bsCons, bm.2.pw.holds (fun q => if q == uM then 1 else 0) = false) ∧
      mm.pw.holds (fun q => if q == uM then 1 else 0) = false ∧
      mc1.pw.holds (fun q => if q == uM then 1 else 0) = false ∧
      mc2.pw.holds (fun q => if q == uM then 1 else 0) = false ∧
      mc3.pw.holds (fun q => if q == uM then 1 else 0) = false
  idEq : ∃ (cv : ConstantVal .anon) (pf : KExpr)
      (m1 m2 mMot mc1 mc2 mc3 : BinderMeta),
      env.find? lc.listIdEq = some (.thmInfo cv pf) ∧
      cv.levelParams = [] ∧
      mMot.pw = .never ∧ mc1.pw = .never ∧ mc2.pw = .never ∧ mc3.pw = .never ∧
      cv.type =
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

/-- 1-level-parameter constant stored in `env`. -/
def Key1Stored (env : KEnv) (k : KKey) : Prop :=
  ∃ (ci : ConstantInfo .anon) (p : LevelParam),
    env.find? k = some ci ∧ ci.toConstantVal.levelParams = [p]

/-- The 5 `List` operations and their 13 universe-0 equations stored in `env`. -/
structure ListOpsStored (env : KEnv) (lo : ListOpsKeys) : Prop where
  kLength : Key1Stored env lo.kLength
  kConcat : Key1Stored env lo.kConcat
  kDropLast : Key1Stored env lo.kDropLast
  kSet : Key1Stored env lo.kSet
  kGetD : Key1Stored env lo.kGetD
  length_nil : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 : BinderMeta),
    env.find? lo.thmLengthNil = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
    cv.type = .forallE (.sort (.succ .zero))
      (eqE (.succ .zero) natK
        (.app (.app (.const lo.kLength [.zero]) (.bvar 0)) (listNilAppK .zero 0))
        (litE 0)) m1
  length_cons : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 m3 : BinderMeta),
    env.find? lo.thmLengthCons = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
    cv.type = .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (eqE (.succ .zero) natK
        (.app (.app (.const lo.kLength [.zero]) (.bvar 2))
          (listConsAppK .zero 2 (.bvar 1) (.bvar 0)))
        (.app (.const natSuccName [])
          (.app (.app (.const lo.kLength [.zero]) (.bvar 2)) (.bvar 0)))) m3) m2) m1
  concat_nil : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 : BinderMeta),
    env.find? lo.thmConcatNil = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
    cv.type = .forallE (.sort (.succ .zero)) (.forallE (.bvar 0)
      (eqE (.succ .zero) (listAppK .zero 1)
        (.app (.app (.app (.const lo.kConcat [.zero]) (.bvar 1)) (listNilAppK .zero 1)) (.bvar 0))
        (listConsAppK .zero 1 (.bvar 0) (listNilAppK .zero 1))) m2) m1
  concat_cons : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 m3 m4 : BinderMeta),
    env.find? lo.thmConcatCons = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
    cv.type = .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE (.bvar 2)
        (eqE (.succ .zero) (listAppK .zero 3)
          (.app (.app (.app (.const lo.kConcat [.zero]) (.bvar 3))
            (listConsAppK .zero 3 (.bvar 2) (.bvar 1))) (.bvar 0))
          (listConsAppK .zero 3 (.bvar 2)
            (.app (.app (.app (.const lo.kConcat [.zero]) (.bvar 3)) (.bvar 1)) (.bvar 0))))
        m4) m3) m2) m1
  dropLast_nil : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 : BinderMeta),
    env.find? lo.thmDropLastNil = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
    cv.type = .forallE (.sort (.succ .zero))
      (eqE (.succ .zero) (listAppK .zero 0)
        (.app (.app (.const lo.kDropLast [.zero]) (.bvar 0)) (listNilAppK .zero 0))
        (listNilAppK .zero 0)) m1
  dropLast_single : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 : BinderMeta),
    env.find? lo.thmDropLastSingle = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
    cv.type = .forallE (.sort (.succ .zero)) (.forallE (.bvar 0)
      (eqE (.succ .zero) (listAppK .zero 1)
        (.app (.app (.const lo.kDropLast [.zero]) (.bvar 1))
          (listConsAppK .zero 1 (.bvar 0) (listNilAppK .zero 1)))
        (listNilAppK .zero 1)) m2) m1
  dropLast_cons2 : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 m3 m4 : BinderMeta),
    env.find? lo.thmDropLastCons2 = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
    cv.type = .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (.bvar 1)
      (.forallE (listAppK .zero 2)
        (eqE (.succ .zero) (listAppK .zero 3)
          (.app (.app (.const lo.kDropLast [.zero]) (.bvar 3))
            (listConsAppK .zero 3 (.bvar 2) (listConsAppK .zero 3 (.bvar 1) (.bvar 0))))
          (listConsAppK .zero 3 (.bvar 2)
            (.app (.app (.const lo.kDropLast [.zero]) (.bvar 3))
              (listConsAppK .zero 3 (.bvar 1) (.bvar 0)))))
        m4) m3) m2) m1
  set_nil : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 m3 : BinderMeta),
    env.find? lo.thmSetNil = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
    cv.type = .forallE (.sort (.succ .zero)) (.forallE natK (.forallE (.bvar 1)
      (eqE (.succ .zero) (listAppK .zero 2)
        (Expr.mkAppN (.const lo.kSet [.zero]) [.bvar 2, listNilAppK .zero 2, .bvar 1, .bvar 0])
        (listNilAppK .zero 2)) m3) m2) m1
  set_zero : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 m3 m4 : BinderMeta),
    env.find? lo.thmSetZero = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
    cv.type = .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE (.bvar 2)
        (eqE (.succ .zero) (listAppK .zero 3)
          (Expr.mkAppN (.const lo.kSet [.zero])
            [.bvar 3, listConsAppK .zero 3 (.bvar 2) (.bvar 1), litE 0, .bvar 0])
          (listConsAppK .zero 3 (.bvar 0) (.bvar 1))) m4) m3) m2) m1
  set_succ : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 m3 m4 m5 : BinderMeta),
    env.find? lo.thmSetSucc = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
    cv.type = .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE natK (.forallE (.bvar 3)
        (eqE (.succ .zero) (listAppK .zero 4)
          (Expr.mkAppN (.const lo.kSet [.zero])
            [.bvar 4, listConsAppK .zero 4 (.bvar 3) (.bvar 2),
             .app (.const natSuccName []) (.bvar 1), .bvar 0])
          (listConsAppK .zero 4 (.bvar 3)
            (Expr.mkAppN (.const lo.kSet [.zero]) [.bvar 4, .bvar 2, .bvar 1, .bvar 0])))
        m5) m4) m3) m2) m1
  getD_nil : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 m3 : BinderMeta),
    env.find? lo.thmGetDNil = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
    cv.type = .forallE (.sort (.succ .zero)) (.forallE natK (.forallE (.bvar 1)
      (eqE (.succ .zero) (.bvar 2)
        (Expr.mkAppN (.const lo.kGetD [.zero]) [.bvar 2, listNilAppK .zero 2, .bvar 1, .bvar 0])
        (.bvar 0)) m3) m2) m1
  getD_zero : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 m3 m4 : BinderMeta),
    env.find? lo.thmGetDZero = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
    cv.type = .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE (.bvar 2)
        (eqE (.succ .zero) (.bvar 3)
          (Expr.mkAppN (.const lo.kGetD [.zero])
            [.bvar 3, listConsAppK .zero 3 (.bvar 2) (.bvar 1), litE 0, .bvar 0])
          (.bvar 2)) m4) m3) m2) m1
  getD_succ : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 m3 m4 m5 : BinderMeta),
    env.find? lo.thmGetDSucc = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
    cv.type = .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE natK (.forallE (.bvar 3)
        (eqE (.succ .zero) (.bvar 4)
          (Expr.mkAppN (.const lo.kGetD [.zero])
            [.bvar 4, listConsAppK .zero 4 (.bvar 3) (.bvar 2),
             .app (.const natSuccName []) (.bvar 1), .bvar 0])
          (Expr.mkAppN (.const lo.kGetD [.zero]) [.bvar 4, .bvar 2, .bvar 1, .bvar 0]))
        m5) m4) m3) m2) m1

/-- Exact kernel type of an `ArrayOp` constant (1 level parameter `p`). -/
def arrayOpTyOk (ak : ArrayKeys) (p : LevelParam) (op : ArrayOp) (T : KExpr) : Prop :=
  let u := Level.param p
  match op with
  | .emptyWithCapacity =>
    ∃ m1 m2, T = .forallE (.sort (.succ u)) (.forallE natK (arrayAppK ak u 1) m2) m1
  | .size =>
    ∃ m1 m2, T = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0) natK m2) m1
  | .push =>
    ∃ m1 m2 m3, T = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
      (.forallE (.bvar 1) (arrayAppK ak u 2) m3) m2) m1
  | .pop =>
    ∃ m1 m2, T = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0) (arrayAppK ak u 1) m2) m1
  | .setIfInBounds =>
    ∃ m1 m2 m3 m4, T = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
      (.forallE natK (.forallE (.bvar 2) (arrayAppK ak u 3) m4) m3) m2) m1
  | .getD =>
    ∃ m1 m2 m3 m4, T = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
      (.forallE natK (.forallE (.bvar 2) (.bvar 3) m4) m3) m2) m1
  | .set =>
    ∃ D4 m1 m2 m3 m4 m5, D4.allLevelParamsDefined [p] = true ∧
      T = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
        (.forallE natK (.forallE (.bvar 2) (.forallE D4 (arrayAppK ak u 4) m5) m4) m3) m2) m1
  | .getInternal =>
    ∃ D3 m1 m2 m3 m4, D3.allLevelParamsDefined [p] = true ∧
      T = .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
        (.forallE natK (.forallE D3 (.bvar 3) m4) m3) m2) m1
  | _ => False

/-- Exact stored equation statement for an `ArrayOp` (1-level-polymorphic at `pT`, matching
`Table.Array.arrayEqnType`). -/
def arrayStmtOk (env : KEnv) (ak : ArrayKeys) (lo : ListOpsKeys) (kc kThm : KKey)
    (op : ArrayOp) : Prop :=
  ∃ (ci : ConstantInfo .anon) (pC : LevelParam)
    (cvT : ConstantVal .anon) (pfT : KExpr) (pT : LevelParam),
    env.find? kc = some ci ∧ ci.toConstantVal.levelParams = [pC] ∧
    arrayOpTyOk ak pC op ci.toConstantVal.type ∧
    env.find? kThm = some (.thmInfo cvT pfT) ∧ cvT.levelParams = [pT] ∧
    let u := Level.param pT
    match op with
    | .emptyWithCapacity =>
      ∃ m1 m2, cvT.type =
        .forallE (.sort (.succ u)) (.forallE natK
          (eqE (.succ u) (listAppK u 1)
            (toListAppK ak u 1 (.app (.app (.const kc [u]) (.bvar 1)) (.bvar 0)))
            (listNilAppK u 1)) m2) m1
    | .size =>
      ∃ m1 m2, cvT.type =
        .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
          (eqE (.succ .zero) natK
            (.app (.app (.const kc [u]) (.bvar 1)) (.bvar 0))
            (.app (.app (.const lo.kLength [u]) (.bvar 1)) (toListAppK ak u 1 (.bvar 0))))
          m2) m1
    | .push =>
      ∃ m1 m2 m3, cvT.type =
        .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0) (.forallE (.bvar 1)
          (eqE (.succ u) (listAppK u 2)
            (toListAppK ak u 2 (.app (.app (.app (.const kc [u]) (.bvar 2)) (.bvar 1)) (.bvar 0)))
            (.app (.app (.app (.const lo.kConcat [u]) (.bvar 2))
              (toListAppK ak u 2 (.bvar 1))) (.bvar 0))) m3) m2) m1
    | .pop =>
      ∃ m1 m2, cvT.type =
        .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0)
          (eqE (.succ u) (listAppK u 1)
            (toListAppK ak u 1 (.app (.app (.const kc [u]) (.bvar 1)) (.bvar 0)))
            (.app (.app (.const lo.kDropLast [u]) (.bvar 1)) (toListAppK ak u 1 (.bvar 0))))
          m2) m1
    | .setIfInBounds =>
      ∃ m1 m2 m3 m4, cvT.type =
        .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0) (.forallE natK (.forallE (.bvar 2)
          (eqE (.succ u) (listAppK u 3)
            (toListAppK ak u 3
              (Expr.mkAppN (.const kc [u]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]))
            (Expr.mkAppN (.const lo.kSet [u])
              [.bvar 3, toListAppK ak u 3 (.bvar 2), .bvar 1, .bvar 0])) m4) m3) m2) m1
    | .getD =>
      ∃ m1 m2 m3 m4, cvT.type =
        .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0) (.forallE natK (.forallE (.bvar 2)
          (eqE (.succ u) (.bvar 3)
            (Expr.mkAppN (.const kc [u]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
            (Expr.mkAppN (.const lo.kGetD [u])
              [.bvar 3, toListAppK ak u 3 (.bvar 2), .bvar 1, .bvar 0])) m4) m3) m2) m1
    | .set =>
      ∃ D4 m1 m2 m3 m4 m5 mt1 mt2 mt3 mt4 mt5,
        D4.allLevelParamsDefined [pC] = true ∧
        ci.toConstantVal.type =
          .forallE (.sort (.succ (.param pC))) (.forallE (arrayAppK ak (.param pC) 0)
            (.forallE natK (.forallE (.bvar 2)
              (.forallE D4 (arrayAppK ak (.param pC) 4) m5) m4) m3) m2) m1 ∧
        cvT.type =
          .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0) (.forallE natK (.forallE (.bvar 2)
            (.forallE (D4.instantiateLevelParams [pC] [u])
              (eqE (.succ u) (listAppK u 4)
                (toListAppK ak u 4
                  (Expr.mkAppN (.const kc [u]) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))
                (Expr.mkAppN (.const lo.kSet [u])
                  [.bvar 4, toListAppK ak u 4 (.bvar 3), .bvar 2, .bvar 1]))
              mt5) mt4) mt3) mt2) mt1
    | .getInternal =>
      -- IxMP lane R, E1: `∀ α a i (h : D3) (d : α), getInternal a i h = List.getD (toList a) i d`
      ∃ D3 m1 m2 m3 m4 mt1 mt2 mt3 mt4 mt5,
        D3.allLevelParamsDefined [pC] = true ∧
        ci.toConstantVal.type =
          .forallE (.sort (.succ (.param pC))) (.forallE (arrayAppK ak (.param pC) 0)
            (.forallE natK (.forallE D3 (.bvar 3) m4) m3) m2) m1 ∧
        cvT.type =
          .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0) (.forallE natK
            (.forallE (D3.instantiateLevelParams [pC] [u]) (.forallE (.bvar 3)
              (eqE (.succ u) (.bvar 4)
                (Expr.mkAppN (.const kc [u]) [.bvar 4, .bvar 3, .bvar 2, .bvar 1])
                (Expr.mkAppN (.const lo.kGetD [u])
                  [.bvar 4, toListAppK ak u 4 (.bvar 3), .bvar 2, .bvar 0]))
              mt5) mt4) mt3) mt2) mt1
    | _ => False

/-- `Array.mk` has no stored-equation reading: no entry satisfies `arrayStmtOk` at `.mk`. In `arrayB`,
`Array.mk` is admitted only as the `Array` structure's constructor key via `ArrayMkOk`; every other
admitted array operation must carry its stored equation theorem (`ArrayTheoremFree`). -/
theorem arrayStmtOk_mk_false {env : KEnv} {ak : ArrayKeys} {lo : ListOpsKeys} {kc kThm : KKey} :
    ¬ arrayStmtOk env ak lo kc kThm .mk := by
  rintro ⟨_, _, _, _, _, _, _, hty, _⟩
  exact hty

/-- **`Array.mk`'s entry** (IxMP lane R, E1): the table's `.array .mk` entry is the structure's
constructor itself (added theorem-free by the table), so no theorem is read: the entry's key must be
`ArrayBasis`'s constructor key, whose stored type and projection `ArrayBasis` already decides. -/
def ArrayMkOk (ak : ArrayKeys) (kc : KKey) (op : ArrayOp) : Prop :=
  op = .mk ∧ kc = ak.arrayMk

/-- Program-level constructor pins needed by `Program.asArray?` / `Program.mkArray?`. -/
structure ArrayPinsOk (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) (ak : ArrayKeys) : Prop where
  arrayMk : ∀ c, p.known.arrayMk = some c →
    S c ∧ κ c = ak.arrayMk ∧ lpsOf c = [ak.lvlParam]
  listNil : ∀ c, p.known.listNil = some c →
    S c ∧ κ c = listNilName ∧
    ∃ ci, env.find? listNilName = some ci ∧ lpsOf c = ci.toConstantVal.levelParams
  listCons : ∀ c, p.known.listCons = some c →
    S c ∧ κ c = listConsName ∧
    ∃ ci, env.find? listConsName = some ci ∧ lpsOf c = ci.toConstantVal.levelParams

/-- One `Array` entry's checked facts. -/
def ArrayEntryFacts (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) (aux : ArrayAuxKeys) (c : CId) (op : ArrayOp) (thm : CId) : Prop :=
  (∃ ci : ConstantInfo .anon, env.find? (κ c) = some ci ∧
    ci.toConstantVal.levelParams.length = 1 ∧ op.srcArity ≤ kPis ci.toConstantVal.type) ∧
  EqBasis env ∧ ListBasis env ∧ ArrayBasis env aux.ak ∧
  ListCanonStored env aux.lc ∧ ListOpsStored env aux.lo ∧
  ArrayPinsOk p env κ lpsOf S aux.ak ∧
  (arrayStmtOk env aux.ak aux.lo (κ c) (κ thm) op ∨ ArrayMkOk aux.ak (κ c) op)

/-- Every `Array` entry in `S` has its checked facts. -/
def ArrayFacts (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) (aux : ArrayAuxKeys) : Prop :=
  ∀ c op thm, S c → p.table.resolveOf c = some (.array op thm) →
    ArrayEntryFacts p env κ lpsOf S aux c op thm

/-! ## Decidable checkers and soundness proofs -/

section Check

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

end Check

section CheckProgram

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

/-- **The `Array` primitive check** (`ArrayFacts`, fail-closed): every `.array` entry of `Sl`
satisfies `ArrayBasis`, `ListBasis`, `ListCanonStored`, `ListOpsStored`, and its stored equation
(or, at `Array.mk`'s entry, is the constructor itself: `arrayMkOkB`, IxMP lane R). -/
def arrayB (aux : ArrayAuxKeys) : Bool :=
  let hasArr := Sl.any fun c =>
    match p.table.resolveOf c with
    | some (.array ..) => true
    | _ => false
  if !hasArr then true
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

end CheckProgram

section CheckSound

variable {env : KEnv}

theorem listBasis_of_check (h : listBasisB env = true) : ListBasis env := by
  unfold listBasisB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hList, hNil⟩, hCons⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · cases hf : env.find? listName with
    | none => simp [listTyOk, hf] at hList
    | some ci =>
      simp only [listTyOk, hf] at hList
      cases hlp : ci.toConstantVal.levelParams with
      | nil => rw [hlp] at hList; cases hList
      | cons p rest =>
        cases rest with
        | cons _ _ => rw [hlp] at hList; cases hList
        | nil =>
          rw [hlp] at hList
          cases ht : ci.toConstantVal.type with
          | forallE d b mb =>
            rw [ht] at hList
            cases d with
            | sort u1 =>
              cases b with
              | sort u2 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hList
                exact ⟨ci, p, mb, rfl, hlp, by rw [ht, hList.1, hList.2]⟩
              | _ => simp at hList
            | _ => simp at hList
          | _ => rw [ht] at hList; cases hList
  · cases hf : env.find? listNilName with
    | none => simp [listNilTyOk, hf] at hNil
    | some ci =>
      simp only [listNilTyOk, hf] at hNil
      cases hlp : ci.toConstantVal.levelParams with
      | nil => rw [hlp] at hNil; cases hNil
      | cons p rest =>
        cases rest with
        | cons _ _ => rw [hlp] at hNil; cases hNil
        | nil =>
          rw [hlp] at hNil
          cases ht : ci.toConstantVal.type with
          | forallE d b mb =>
            rw [ht] at hNil
            cases d with
            | sort u1 =>
              cases b with
              | app f a =>
                cases f with
                | const l1 us1 =>
                  cases a with
                  | bvar i =>
                    cases i with
                    | zero =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hNil
                      exact ⟨ci, p, mb, rfl, hlp, by rw [ht, hNil.1.1, hNil.1.2, hNil.2]⟩
                    | succ _ => simp at hNil
                  | _ => simp at hNil
                | _ => simp at hNil
              | _ => simp at hNil
            | _ => simp at hNil
          | _ => rw [ht] at hNil; cases hNil
  · cases hf : env.find? listConsName with
    | none => simp [listConsTyOk, hf] at hCons
    | some ci =>
      simp only [listConsTyOk, hf] at hCons
      cases hlp : ci.toConstantVal.levelParams with
      | nil => rw [hlp] at hCons; cases hCons
      | cons p rest =>
        cases rest with
        | cons _ _ => rw [hlp] at hCons; cases hCons
        | nil =>
          rw [hlp] at hCons
          cases ht : ci.toConstantVal.type with
          | forallE d1 b1 mb1 =>
            rw [ht] at hCons
            cases d1 with
            | sort u1 =>
              cases b1 with
              | forallE d2 b2 mb2 =>
                cases d2 with
                | bvar i0 =>
                  cases i0 with
                  | zero =>
                    cases b2 with
                    | forallE d3 b3 mb3 =>
                      cases d3 with
                      | app f1 a1 =>
                        cases f1 with
                        | const l1 us1 =>
                          cases a1 with
                          | bvar i1 =>
                            cases i1 with
                            | zero => simp at hCons
                            | succ i1' =>
                              cases i1' with
                              | zero =>
                                cases b3 with
                                | app f2 a2 =>
                                  cases f2 with
                                  | const l2 us2 =>
                                    cases a2 with
                                    | bvar i2 =>
                                      cases i2 with
                                      | zero => simp at hCons
                                      | succ i2' =>
                                        cases i2' with
                                        | zero => simp at hCons
                                        | succ i2'' =>
                                          cases i2'' with
                                          | zero =>
                                            simp only [Bool.and_eq_true, beq_iff_eq] at hCons
                                            obtain ⟨⟨⟨⟨hu1, hl1⟩, hl2⟩, hus1⟩, hus2⟩ := hCons
                                            exact ⟨ci, p, mb1, mb2, mb3, rfl, hlp, by
                                              rw [ht, hu1, hl1, hl2, hus1, hus2]⟩
                                          | succ _ => simp at hCons
                                    | _ => simp at hCons
                                  | _ => simp at hCons
                                | _ => simp at hCons
                              | succ _ => simp at hCons
                          | _ => simp at hCons
                        | _ => simp at hCons
                      | _ => simp at hCons
                    | _ => simp at hCons
                  | succ _ => simp at hCons
                | _ => simp at hCons
              | _ => simp at hCons
            | _ => simp at hCons
          | _ => rw [ht] at hCons; cases hCons

theorem key1Stored_of_check {k : KKey} (h : key1StoredB env k = true) : Key1Stored env k := by
  unfold key1StoredB at h
  split at h
  · rename_i ci hf
    cases hlp : ci.toConstantVal.levelParams with
    | nil => simp [hlp] at h
    | cons p rest =>
      cases rest with
      | nil => exact ⟨ci, p, hf, hlp⟩
      | cons _ _ => simp [hlp] at h
  · cases h

theorem thm0_of_check {k : KKey} {n : Nat} {mk : List BinderMeta → KExpr}
    (h : thm0B env k n mk = true) :
    ∃ (cv : ConstantVal .anon) (pf : KExpr) (ms : List BinderMeta),
      env.find? k = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧ cv.type = mk ms := by
  unfold thm0B at h
  split at h
  · rename_i cv pf hf
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    exact ⟨cv, pf, piMetas n cv.type, hf, h.1, h.2⟩
  · cases h

theorem listCanon_of_check {lc : ListCanonKeys} (h : listCanonB env lc = true) :
    ListCanonStored env lc := by
  unfold listCanonB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hRec, hId⟩ := h
  refine ⟨?_, ?_⟩
  · split at hRec
    · rename_i cvr krlNil krlCons hf
      split at hRec
      · rename_i uM uA hlp
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hRec
        obtain ⟨⟨⟨⟨⟨⟨⟨hne, hty⟩, hNil⟩, hCons⟩, hmm⟩, hmc0⟩, hmc1⟩, hmc2⟩ := hRec
        split at hNil
        · rename_i bsNil bodyNil hspN
          split at hCons
          · rename_i bsCons bodyCons hspC
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
              List.all_eq_true] at hNil hCons
            obtain ⟨⟨⟨⟨hnC, hnF⟩, hnCmp⟩, rfl⟩, hnReg⟩ := hNil
            obtain ⟨⟨⟨⟨⟨⟨hcC, hcF⟩, hcCmp⟩, rfl⟩, hc4⟩, hc5⟩, hcReg⟩ := hCons
            obtain ⟨hRhsN, hLenN⟩ := lamSplit_spec 4 _ _ _ hspN
            obtain ⟨hRhsC, hLenC⟩ := lamSplit_spec 6 _ _ _ hspC
            exact ⟨cvr, uM, uA, krlNil, krlCons, _, _, _, _, _, _, _, _, _, bsNil, bsCons,
              hf, hlp, hne, hty, hnC, hnF, hnCmp, hRhsN, hLenN,
              fun bm hbm => by simpa using hnReg bm hbm,
              hcC, hcF, hcCmp, hRhsC, hLenC, hc4, hc5,
              fun bm hbm => by simpa using hcReg bm hbm, hmm, hmc0, hmc1, hmc2⟩
          · cases hCons
        · cases hNil
      · cases hRec
    · cases hRec
  · split at hId
    · rename_i cv pf hf
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hId
      obtain ⟨hlp, hId⟩ := hId
      split at hId
      · rename_i d1 d2 f1 lhs rhs m2 m1 hty0
        obtain ⟨hm1, hm2, hm3, hm4, hty⟩ := of_decide_eq_true hId
        exact ⟨cv, pf, m1, m2, _, _, _, _, hf, hlp, hm1, hm2, hm3, hm4, hty⟩
      · cases hId
    · cases hId

theorem listOpsStored_of_check {lo : ListOpsKeys} (h : listOpsStoredB env lo = true) :
    ListOpsStored env lo := by
  unfold listOpsStoredB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk1, hk2⟩, hk3⟩, hk4⟩, hk5⟩,
    h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  obtain ⟨cv1, pf1, ms1, hf1, hl1, ht1⟩ := thm0_of_check h1
  obtain ⟨cv2, pf2, ms2, hf2, hl2, ht2⟩ := thm0_of_check h2
  obtain ⟨cv3, pf3, ms3, hf3, hl3, ht3⟩ := thm0_of_check h3
  obtain ⟨cv4, pf4, ms4, hf4, hl4, ht4⟩ := thm0_of_check h4
  obtain ⟨cv5, pf5, ms5, hf5, hl5, ht5⟩ := thm0_of_check h5
  obtain ⟨cv6, pf6, ms6, hf6, hl6, ht6⟩ := thm0_of_check h6
  obtain ⟨cv7, pf7, ms7, hf7, hl7, ht7⟩ := thm0_of_check h7
  obtain ⟨cv8, pf8, ms8, hf8, hl8, ht8⟩ := thm0_of_check h8
  obtain ⟨cv9, pf9, ms9, hf9, hl9, ht9⟩ := thm0_of_check h9
  obtain ⟨cv10, pf10, ms10, hf10, hl10, ht10⟩ := thm0_of_check h10
  obtain ⟨cv11, pf11, ms11, hf11, hl11, ht11⟩ := thm0_of_check h11
  obtain ⟨cv12, pf12, ms12, hf12, hl12, ht12⟩ := thm0_of_check h12
  obtain ⟨cv13, pf13, ms13, hf13, hl13, ht13⟩ := thm0_of_check h13
  exact ⟨key1Stored_of_check hk1, key1Stored_of_check hk2, key1Stored_of_check hk3,
    key1Stored_of_check hk4, key1Stored_of_check hk5,
    ⟨cv1, pf1, _, hf1, hl1, ht1⟩, ⟨cv2, pf2, _, _, _, hf2, hl2, ht2⟩,
    ⟨cv3, pf3, _, _, hf3, hl3, ht3⟩, ⟨cv4, pf4, _, _, _, _, hf4, hl4, ht4⟩,
    ⟨cv5, pf5, _, hf5, hl5, ht5⟩, ⟨cv6, pf6, _, _, hf6, hl6, ht6⟩,
    ⟨cv7, pf7, _, _, _, _, hf7, hl7, ht7⟩, ⟨cv8, pf8, _, _, _, hf8, hl8, ht8⟩,
    ⟨cv9, pf9, _, _, _, _, hf9, hl9, ht9⟩, ⟨cv10, pf10, _, _, _, _, _, hf10, hl10, ht10⟩,
    ⟨cv11, pf11, _, _, _, hf11, hl11, ht11⟩, ⟨cv12, pf12, _, _, _, _, hf12, hl12, ht12⟩,
    ⟨cv13, pf13, _, _, _, _, _, hf13, hl13, ht13⟩⟩

theorem arrayOpTyOk_of_check {ak : ArrayKeys} {p : LevelParam} {op : ArrayOp} {T : KExpr}
    (h : arrayOpTyOkB ak p op T = true) : arrayOpTyOk ak p op T := by
  cases op with
  | emptyWithCapacity => exact ⟨_, _, of_decide_eq_true h⟩
  | size => exact ⟨_, _, of_decide_eq_true h⟩
  | push => exact ⟨_, _, _, of_decide_eq_true h⟩
  | pop => exact ⟨_, _, of_decide_eq_true h⟩
  | setIfInBounds => exact ⟨_, _, _, _, of_decide_eq_true h⟩
  | getD => exact ⟨_, _, _, _, of_decide_eq_true h⟩
  | set =>
    unfold arrayOpTyOkB at h
    cases T with
    | forallE _ b1 m1 =>
      cases b1 with
      | forallE _ b2 m2 =>
        cases b2 with
        | forallE _ b3 m3 =>
          cases b3 with
          | forallE _ b4 m4 =>
            cases b4 with
            | forallE D4 _ m5 =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              exact ⟨D4, m1, m2, m3, m4, m5, h.1, h.2⟩
            | _ => cases h
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | getInternal =>
    unfold arrayOpTyOkB at h
    cases T with
    | forallE _ b1 m1 =>
      cases b1 with
      | forallE _ b2 m2 =>
        cases b2 with
        | forallE _ b3 m3 =>
          cases b3 with
          | forallE D3 _ m4 =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact ⟨D3, m1, m2, m3, m4, h.1, h.2⟩
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | mk | extract | copySlice | swap => simp [arrayOpTyOkB] at h

theorem arrayStmtOk_of_check {ak : ArrayKeys} {lo : ListOpsKeys} {kc kThm : KKey} {op : ArrayOp}
    (h : arrayStmtOkB env ak lo kc kThm op = true) : arrayStmtOk env ak lo kc kThm op := by
  unfold arrayStmtOkB at h
  split at h
  · rename_i ci cvT pfT hfC hfT
    split at h
    · rename_i pC pT hlC hlT
      simp only [Bool.and_eq_true] at h
      obtain ⟨hTyB, hEqB⟩ := h
      have hTy := arrayOpTyOk_of_check hTyB
      refine ⟨ci, pC, cvT, pfT, pT, hfC, hlC, hTy, hfT, hlT, ?_⟩
      cases op with
      | emptyWithCapacity => exact ⟨_, _, of_decide_eq_true hEqB⟩
      | size => exact ⟨_, _, of_decide_eq_true hEqB⟩
      | push => exact ⟨_, _, _, of_decide_eq_true hEqB⟩
      | pop => exact ⟨_, _, of_decide_eq_true hEqB⟩
      | setIfInBounds => exact ⟨_, _, _, _, of_decide_eq_true hEqB⟩
      | getD => exact ⟨_, _, _, _, of_decide_eq_true hEqB⟩
      | set =>
        obtain ⟨D4, m1, m2, m3, m4, m5, hDef, hCiTy⟩ := hTy
        rw [hCiTy] at hEqB
        exact ⟨D4, m1, m2, m3, m4, m5, _, _, _, _, _, hDef, hCiTy, of_decide_eq_true hEqB⟩
      | getInternal =>
        obtain ⟨D3, m1, m2, m3, m4, hDef, hCiTy⟩ := hTy
        rw [hCiTy] at hEqB
        exact ⟨D3, m1, m2, m3, m4, _, _, _, _, _, hDef, hCiTy, of_decide_eq_true hEqB⟩
      | mk | extract | copySlice | swap => simp at hEqB
    · cases h
  · cases h

/-- `arrayMkOkB` decides `ArrayMkOk`. -/
theorem arrayMkOk_of_check {ak : ArrayKeys} {kc : KKey} {op : ArrayOp}
    (h : arrayMkOkB ak kc op = true) : ArrayMkOk ak kc op := by
  unfold arrayMkOkB at h
  exact (of_decide_eq_true h : op = .mk ∧ kc = ak.arrayMk)

theorem arrayHead_of_check {k : KKey} {op : ArrayOp} (h : arrayHeadB env k op = true) :
    ∃ ci : ConstantInfo .anon, env.find? k = some ci ∧
      ci.toConstantVal.levelParams.length = 1 ∧ op.srcArity ≤ kPis ci.toConstantVal.type := by
  unfold arrayHeadB at h
  split at h
  · rename_i ci hf
    obtain ⟨hl, har⟩ := of_decide_eq_true h
    exact ⟨ci, hf, hl, har⟩
  · cases h

theorem arrayPinsOk_of_check {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {Sl : List CId} {ak : ArrayKeys} (h : arrayPinsOkB p env κ lpsOf Sl ak = true) :
    ArrayPinsOk p env κ lpsOf (· ∈ Sl) ak := by
  unfold arrayPinsOkB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · simp only [hc, decide_eq_true_eq] at h1; exact h1
  · simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨⟨hS, hk⟩, hfind⟩ := h2
    split at hfind
    · rename_i ci hf; exact ⟨hS, hk, ci, hf, of_decide_eq_true hfind⟩
    · cases hfind
  · simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at h3
    obtain ⟨⟨hS, hk⟩, hfind⟩ := h3
    split at hfind
    · rename_i ci hf; exact ⟨hS, hk, ci, hf, of_decide_eq_true hfind⟩
    · cases hfind

/-- **`arrayB` is sound**: it establishes `ArrayFacts`. -/
theorem arrayFacts_of_check {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {Sl : List CId} {aux : ArrayAuxKeys}
    (h : arrayB p env κ lpsOf Sl aux = true) : ArrayFacts p env κ lpsOf (· ∈ Sl) aux := by
  intro c op thm hc hr
  have hhas : (Sl.any fun c => match p.table.resolveOf c with | some (.array ..) => true | _ => false) =
      true :=
    List.any_eq_true.mpr ⟨c, hc, by simp [hr]⟩
  unfold arrayB at h
  simp only [hhas, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hE, hL⟩, hA⟩, hLC⟩, hLO⟩, hP⟩, hAll⟩ := h
  have hEntry := List.all_eq_true.mp hAll c hc
  simp only [hr, Bool.and_eq_true] at hEntry
  exact ⟨arrayHead_of_check hEntry.1, eqBasis_of_check hE, listBasis_of_check hL,
    arrayBasis_of_check hA, listCanon_of_check hLC, listOpsStored_of_check hLO,
    arrayPinsOk_of_check hP,
    (Bool.or_eq_true_iff.mp hEntry.2).imp arrayStmtOk_of_check arrayMkOk_of_check⟩

end CheckSound

/-! ## Semantic lemmas: `list_canon`, `array_canon`, `listOpsModel_of_stored`, `arrayFires_of_facts` -/

section Sem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- Denotation of `.const n [.param p]` under `φ := fun _ => 0` when `n` has 1 level param. -/
theorem den_const_p0 {M : Model V env} (hcv : CvalParams M) {p : LevelParam}
    {ρ : BVarIdx → V} {n : KKey} {ci : ConstantInfo .anon} {q : LevelParam}
    (hf : env.find? n = some ci) (hl : ci.toConstantVal.levelParams = [q]) :
    Denotes M.cval env (fun _ => 0) ρ (.const n [.param p]) (M.cval n (fun _ => 0)) := by
  have h1 := Denotes.const (cval := M.cval) (env := env) (φ := fun _ => 0) (ρ := ρ)
    (us := [.param p]) hf (by rw [hl]; rfl)
  have heq : M.cval n (Level.substFn (fun _ => 0) ci.toConstantVal.levelParams [.param p]) =
      M.cval n (fun _ => 0) :=
    hcv n ci hf _ _ fun r hr => by
      rw [hl, List.mem_singleton] at hr; subst hr
      rw [hl]; simp [Level.substFn, Level.eval]
  rwa [heq] at h1

/-- Denotation of `.const n [.param uA]` under `φR := fun q => if q == uM then 1 else 0` (`uM ≠ uA`). -/
theorem den_const_paramA {M : Model V env} (hcv : CvalParams M) {uM uA : LevelParam}
    (hne : uM ≠ uA) {ρ : BVarIdx → V} {n : KKey} {ci : ConstantInfo .anon} {q : LevelParam}
    (hf : env.find? n = some ci) (hl : ci.toConstantVal.levelParams = [q]) :
    Denotes M.cval env (fun r => if r == uM then 1 else 0) ρ (.const n [.param uA])
      (M.cval n (fun _ => 0)) := by
  let φR : LevelParam → Nat := fun r => if r == uM then 1 else 0
  have h1 := Denotes.const (cval := M.cval) (env := env) (φ := φR) (ρ := ρ)
    (us := [.param uA]) hf (by rw [hl]; rfl)
  have heq : M.cval n (Level.substFn φR ci.toConstantVal.levelParams [.param uA]) =
      M.cval n (fun _ => 0) :=
    hcv n ci hf _ _ fun r hr => by
      rw [hl, List.mem_singleton] at hr; subst hr
      rw [hl]
      simp [Level.substFn, Level.eval, φR, hne.symm]
  rwa [heq] at h1

/-- `List.{0} A ∈ˢ univ 1` when `A ∈ˢ univ 1`. -/
theorem listA_mem_univ1 (M : Model V env) (hL : ListBasis env) {A : V} (hA : A ∈ˢ (univ 1 : V)) :
    app (M.cval listName (fun _ => 0)) A ∈ˢ (univ 1 : V) := by
  obtain ⟨ciL, pL, mb, hfL, hlpL, htyL⟩ := hL.list
  obtain ⟨T, hT, hm⟩ := mem_key M hfL (fun _ => 0) (fun _ => empty)
  rw [htyL] at hT
  have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty) (.sort (.succ (.param pL))) (univ 1) := by
    rw [den_sort]; simp [Level.eval]
  obtain ⟨B, hB, hmem⟩ := app_mem_den_pi hT hU hm hA
  rw [den_sort] at hB
  simpa [Level.eval] using hB ▸ hmem

/-- `Array.toList.{0} A x ∈ˢ List.{0} A` when `A ∈ˢ univ 1` and `x ∈ˢ Array.{0} A`. -/
theorem toList_mem (M : Model V env) (hcv : CvalParams M) (hL : ListBasis env) {ak : ArrayKeys}
    (hA : ArrayBasis env ak) {A x : V} (hA1 : A ∈ˢ (univ 1 : V))
    (hx : x ∈ˢ app (M.cval ak.array (fun _ => 0)) A) :
    app (app (M.cval ak.toList (fun _ => 0)) A) x ∈ˢ app (M.cval listName (fun _ => 0)) A := by
  obtain ⟨cvA, caps, _, hfA, hlpA, _⟩ := hA.array
  obtain ⟨cvL, hint, mb1, mb2, hfL, hlpL, htyL⟩ := hA.toList
  obtain ⟨ciL, pL, _, hfList, hlpList, _⟩ := hL.list
  obtain ⟨T, hT, hm⟩ := mem_key M hfL (fun _ => 0) (fun _ => empty)
  simp only [ConstantInfo.toConstantVal, htyL] at hT
  have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty)
      (.sort (.succ (.param ak.lvlParam))) (univ 1) := by
    rw [den_sort]; simp [Level.eval]
  obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hA1
  have hArrD : Denotes M.cval env (fun _ => 0) (push A (fun _ => empty))
      (.app (.const ak.array [.param ak.lvlParam]) (.bvar 0))
      (app (M.cval ak.array (fun _ => 0)) A) :=
    .app (den_const_p0 hcv hfA hlpA) .bvar
  obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 hArrD hm1 hx
  have hListD : Denotes M.cval env (fun _ => 0) (push x (push A (fun _ => empty)))
      (.app (.const listName [.param ak.lvlParam]) (.bvar 1))
      (app (M.cval listName (fun _ => 0)) A) :=
    .app (den_const_p0 hcv hfList hlpList) .bvar
  rwa [Denotes_functional hB2 hListD] at hm2

/-! ### `list_canon` and `array_canon` (ZERO `CtorCanon`!) -/

section Canon

variable {M : Model V env} {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
  {S : CId → Prop} {Ok : CId → Levels → Prop}

/-- **`list_canon` without `CtorCanon`**: any `List` value read by `asList?` related to `L ∈ˢ List.{0} A`
equals `listSet M A Xs` for elements `Xs` related to `xs` and lying in `A`.
Uses `paramsBlindIotaG` on `List.rec` (both rules `compareParams = false`) + stored `list_id_eq`. -/
theorem list_canon (hL : LawsCore M) (hE : EqBasis env) (hLB : ListBasis env)
    {lc : ListCanonKeys} (hLC : ListCanonStored env lc)
    (hNilPin : ∀ c, p.known.listNil = some c →
      κ c = listNilName ∧ ∃ ci, env.find? listNilName = some ci ∧ lpsOf c = ci.toConstantVal.levelParams)
    (hConsPin : ∀ c, p.known.listCons = some c →
      κ c = listConsName ∧ ∃ ci, env.find? listConsName = some ci ∧ lpsOf c = ci.toConstantVal.levelParams)
    {A : V} (hA1 : A ∈ˢ (univ 1 : V)) :
    ∀ {vl : Value} {L : V} {xs : List Value},
      RelV M p κ lpsOf S Ok vl L → p.asList? vl = some xs →
      L ∈ˢ app (M.cval listName (fun _ => 0)) A →
      ∃ Xs : List V, L = listSet M A Xs ∧ RelVs M p κ lpsOf S Ok xs Xs ∧ ∀ x ∈ Xs, x ∈ˢ A := by
  obtain ⟨ciL, pL, _, hfL, hlpL, _⟩ := hLB.list
  obtain ⟨ciN, pN, mbN, hfN, hlpN, htyN⟩ := hLB.listNil
  obtain ⟨ciK, pK, mbK1, mbK2, mbK3, hfK, hlpK, htyK⟩ := hLB.listCons
  obtain ⟨cvr, uM, uA, krlNil, krlCons, m1, m2, m3, m4, m5, mm, mc1, mc2, mc3, bsNil, bsCons,
    hfRec, hlpRec, hneMA, htyRec, hNilCtor, hNilNf, hNilCmp, hNilRhs, hNilLen, hNilReg,
    hConsCtor, hConsNf, hConsCmp, hConsRhs, hConsLen, hCons4, hCons5, hConsReg,
    hmmR, hmc1R, hmc2R, hmc3R⟩ := hLC.recStored
  obtain ⟨cvId, pfId, mid1, mid2, mMot, mci1, mci2, mci3, hfId, hlpId,
    hmMotN, hmci1N, hmci2N, hmci3N, htyId⟩ := hLC.idEq
  let φR : LevelParam → Nat := fun q => if q == uM then 1 else 0
  have hφRM : φR uM = 1 := by simp [φR]
  have hφRA : φR uA = 0 := by simp [φR, hneMA.symm]
  have hreg_of : ∀ pw : PropWhen, pw.holds φR = false → regime φR pw = 1 := fun pw hp => by
    simp [regime, hp]
  let ListA : V := app (M.cval listName (fun _ => 0)) A
  have hListA1 : ListA ∈ˢ (univ 1 : V) := listA_mem_univ1 M hLB hA1
  let MotiveV : V := lamR 1 ListA (fun _ => ListA)
  let NilV : V := listSet M A []
  let ConsV : V := lamR 1 A fun h => lamR 1 ListA fun _ => lamR 1 ListA fun ih =>
    app (app (app (M.cval listConsName (fun _ => 0)) A) h) ih
  let idList : V → V := fun X => [A, MotiveV, NilV, ConsV, X].foldl app (M.cval lc.listRec φR)
  have hRecEq : M.cval lc.listRec (Level.substFn (fun _ => 0) cvr.levelParams [.succ .zero, .zero]) =
      M.cval lc.listRec φR :=
    hL.cval_params lc.listRec (.recInfo cvr 4 4 [krlNil, krlCons]) hfRec _ _ fun q hq => by
      simp only [ConstantInfo.toConstantVal, hlpRec, List.mem_cons, List.mem_nil_iff,
        or_false] at hq
      rw [hlpRec]
      rcases hq with rfl | rfl
      · simp [Level.substFn, Level.eval, hφRM]
      · simp [Level.substFn, Level.eval, hneMA, hφRA]
  have hRecSelf : ∀ ρ', Denotes M.cval env φR ρ'
      (.const lc.listRec [.param uM, .param uA]) (M.cval lc.listRec φR) := fun ρ' => by
    have hc := Denotes.const (cval := M.cval) (env := env) (φ := φR) (ρ := ρ')
      (us := [.param uM, .param uA]) hfRec (by simp [ConstantInfo.toConstantVal, hlpRec])
    have heq : M.cval lc.listRec (Level.substFn φR cvr.levelParams [.param uM, .param uA]) =
        M.cval lc.listRec φR :=
      hL.cval_params lc.listRec (.recInfo cvr 4 4 [krlNil, krlCons]) hfRec _ _ fun q hq => by
        simp only [ConstantInfo.toConstantVal, hlpRec, List.mem_cons, List.mem_nil_iff,
          or_false] at hq
        rw [hlpRec]
        rcases hq with rfl | rfl
        · simp [Level.substFn, Level.eval]
        · simp [Level.substFn, Level.eval, hneMA]
    simpa [ConstantInfo.toConstantVal, heq] using hc
  -- `idList X = X` for every `X ∈ˢ List.{0} A` from stored `list_id_eq`
  have hidEq : ∀ {X : V}, X ∈ˢ ListA → idList X = X := by
    intro X hX
    let ρ0 : BVarIdx → V := fun _ => empty
    obtain ⟨T0, hT0, hm0⟩ := mem_key M hfId (fun _ => 0) ρ0
    simp only [ConstantInfo.toConstantVal, htyId] at hT0
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT0 (by rw [den_sort]; rfl) hm0 hA1
    have hListD0 : Denotes M.cval env (fun _ => 0) (push A ρ0) (listAppK .zero 0) ListA :=
      .app ((den_const_zero1 hL.cval_params hfL hlpL).mpr rfl) .bvar
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 hListD0 hm1 hX
    obtain ⟨⟨v, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB2 hm2
    let ρ2 : BVarIdx → V := push X (push A ρ0)
    have hMotD : Denotes M.cval env (fun _ => 0) ρ2
        (.lam (listAppK .zero 1) (listAppK .zero 2) mMot) MotiveV := by
      have hreg : regime (fun _ => 0) mMot.pw = 1 := by simp [regime, hmMotN]
      have hdom : Denotes M.cval env (fun _ => 0) ρ2 (listAppK .zero 1) ListA :=
        .app ((den_const_zero1 hL.cval_params hfL hlpL).mpr rfl) .bvar
      refine den_lam.mpr ⟨ListA, fun _ => ListA, hdom, fun _ _ =>
        .app ((den_const_zero1 hL.cval_params hfL hlpL).mpr rfl) .bvar,
        (fun h => by rw [hreg] at h; cases h), by rw [hreg]⟩
    have hNilD : Denotes M.cval env (fun _ => 0) ρ2 (listNilAppK .zero 1) NilV :=
      .app ((den_const_zero1 hL.cval_params hfN hlpN).mpr rfl) .bvar
    have hConsD : Denotes M.cval env (fun _ => 0) ρ2
        (.lam (.bvar 1) (.lam (listAppK .zero 2) (.lam (listAppK .zero 3)
          (listConsAppK .zero 4 (.bvar 2) (.bvar 0)) mci3) mci2) mci1) ConsV := by
      have hr1 : regime (fun _ => 0) mci1.pw = 1 := by simp [regime, hmci1N]
      have hr2 : regime (fun _ => 0) mci2.pw = 1 := by simp [regime, hmci2N]
      have hr3 : regime (fun _ => 0) mci3.pw = 1 := by simp [regime, hmci3N]
      refine den_lam.mpr ⟨A, _, .bvar, fun h hh => ?_,
        (fun h => by rw [hr1] at h; cases h), by rw [hr1]⟩
      refine den_lam.mpr ⟨ListA, _, .app ((den_const_zero1 hL.cval_params hfL hlpL).mpr rfl) .bvar,
        fun t ht => ?_, (fun h => by rw [hr2] at h; cases h), by rw [hr2]⟩
      refine den_lam.mpr ⟨ListA, _, .app ((den_const_zero1 hL.cval_params hfL hlpL).mpr rfl) .bvar,
        fun ih hih => ?_, (fun h => by rw [hr3] at h; cases h), by rw [hr3]⟩
      exact .app (.app (.app ((den_const_zero1 hL.cval_params hfK hlpK).mpr rfl) .bvar) .bvar) .bvar
    have hRecD : Denotes M.cval env (fun _ => 0) ρ2
        (.const lc.listRec [.succ .zero, .zero]) (M.cval lc.listRec φR) := by
      have hc := Denotes.const (cval := M.cval) (env := env) (φ := fun _ => 0) (ρ := ρ2)
        (us := [.succ .zero, .zero]) hfRec (by simp [ConstantInfo.toConstantVal, hlpRec])
      simpa [ConstantInfo.toConstantVal, hRecEq] using hc
    have hLhsD : Denotes M.cval env (fun _ => 0) ρ2
        (Expr.mkAppN (.const lc.listRec [.succ .zero, .zero])
          [.bvar 1, .lam (listAppK .zero 1) (listAppK .zero 2) mMot, listNilAppK .zero 1,
           .lam (.bvar 1) (.lam (listAppK .zero 2) (.lam (listAppK .zero 3)
             (listConsAppK .zero 4 (.bvar 2) (.bvar 0)) mci3) mci2) mci1, .bvar 0])
        (idList X) := by
      simp only [Expr.mkAppN, idList, List.foldl_cons, List.foldl_nil]
      exact .app (.app (.app (.app (.app hRecD .bvar) hMotD) hNilD) hConsD) .bvar
    exact (Denotes_functional hLhsD hv1).trans (Denotes_functional hv2 .bvar)
  -- `List.cons A h t ∈ˢ ListA` for any `h ∈ˢ A`, `t ∈ˢ ListA`
  have hConsMem : ∀ {h t : V}, h ∈ˢ A → t ∈ˢ ListA →
      app (app (app (M.cval listConsName (fun _ => 0)) A) h) t ∈ˢ ListA := by
    intro h t hh ht
    obtain ⟨T, hT, hm⟩ := mem_key M hfK (fun _ => 0) (fun _ => empty)
    rw [htyK] at hT
    have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty) (.sort (.succ (.param pK))) (univ 1) := by
      rw [den_sort]; simp [Level.eval]
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hA1
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 hh
    have hLD1 : Denotes M.cval env (fun _ => 0) (push h (push A (fun _ => empty)))
        (.app (.const listName [.param pK]) (.bvar 1)) ListA :=
      .app (den_const_p0 hL.cval_params hfL hlpL) .bvar
    obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 hLD1 hm2 ht
    have hLD2 : Denotes M.cval env (fun _ => 0) (push t (push h (push A (fun _ => empty))))
        (.app (.const listName [.param pK]) (.bvar 2)) ListA :=
      .app (den_const_p0 hL.cval_params hfL hlpL) .bvar
    rwa [Denotes_functional hB3 hLD2] at hm3
  -- `Fits` of `[A, MotiveV, NilV, ConsV, X]` against `cvr.type` at `φR` for any `X ∈ˢ ListA`
  have hRecFits : ∀ {X : V}, X ∈ˢ ListA →
      ∃ σ R, Fits M.cval env φR (fun _ => empty) cvr.type [A, MotiveV, NilV, ConsV, X] σ R := by
    intro X hX
    have hMotApp : ∀ {Y : V}, Y ∈ˢ ListA → app MotiveV Y = ListA :=
      fun hY => app_lamR_pos (by decide) hY
    have hNilMem : NilV ∈ˢ ListA := listSet_mem M hL.cval_params hLB hA1 (by simp)
    have hLA : ∀ (i : Nat) (ρ' : BVarIdx → V), ρ' i = A →
        Denotes M.cval env φR ρ' (listAppK (.param uA) i) ListA := fun i ρ' hi =>
      .app (den_const_paramA hL.cval_params hneMA hfL hlpL) (den_bvar.mpr hi.symm)
    have hD0 : Denotes M.cval env φR (fun _ => empty) (.sort (.succ (.param uA))) (univ 1) := by
      rw [den_sort]; simp [Level.eval, hφRA]
    have hD1 : Denotes M.cval env φR (push A (fun _ => empty))
        (.forallE (listAppK (.param uA) 0) (.sort (.param uM)) mm)
        (piR 1 ListA (fun _ => univ 1)) := by
      have hr := hreg_of mm.pw hmmR
      refine den_pi.mpr ⟨ListA, fun _ => univ 1, hLA 0 _ rfl,
        fun _ _ => by rw [den_sort]; simp [Level.eval, hφRM],
        (fun h => by rw [hr] at h; cases h), by rw [hr]⟩
    have hMotMem : MotiveV ∈ˢ piR 1 ListA (fun _ => univ 1) :=
      lamR_mem (B := fun _ => univ 1) fun _ _ => hListA1
    have hD2 : Denotes M.cval env φR (push MotiveV (push A (fun _ => empty)))
        (.app (.bvar 0) (listNilAppK (.param uA) 1)) (app MotiveV NilV) :=
      .app .bvar (.app (den_const_paramA hL.cval_params hneMA hfN hlpN) .bvar)
    have hNilM2 : NilV ∈ˢ app MotiveV NilV := by rw [hMotApp hNilMem]; exact hNilMem
    let ρ3 : BVarIdx → V := push NilV (push MotiveV (push A (fun _ => empty)))
    have hD3 : Denotes M.cval env φR ρ3
        (.forallE (.bvar 2) (.forallE (listAppK (.param uA) 3)
          (.forallE (.app (.bvar 3) (.bvar 0))
            (.app (.bvar 4) (listConsAppK (.param uA) 5 (.bvar 2) (.bvar 1)))
            mc3) mc2) mc1)
        (piR 1 A fun h => piR 1 ListA fun t => piR 1 (app MotiveV t) fun _ =>
          app MotiveV (app (app (app (M.cval listConsName (fun _ => 0)) A) h) t)) := by
      have hr1 := hreg_of mc1.pw hmc1R
      have hr2 := hreg_of mc2.pw hmc2R
      have hr3 := hreg_of mc3.pw hmc3R
      refine den_pi.mpr ⟨A, _, .bvar, fun h hh => ?_,
        (fun h => by rw [hr1] at h; cases h), by rw [hr1]⟩
      refine den_pi.mpr ⟨ListA, _, hLA 3 _ rfl, fun t ht => ?_,
        (fun h => by rw [hr2] at h; cases h), by rw [hr2]⟩
      refine den_pi.mpr ⟨app MotiveV t, _, .app .bvar .bvar, fun ih hih => ?_,
        (fun h => by rw [hr3] at h; cases h), by rw [hr3]⟩
      exact .app .bvar (.app (.app (.app (den_const_paramA hL.cval_params hneMA hfK hlpK) .bvar) .bvar) .bvar)
    have hConsM3 : ConsV ∈ˢ (piR 1 A fun h => piR 1 ListA fun t => piR 1 (app MotiveV t) fun _ =>
        app MotiveV (app (app (app (M.cval listConsName (fun _ => 0)) A) h) t)) := by
      refine lamR_mem fun h hh => lamR_mem fun t ht => ?_
      rw [hMotApp ht]
      refine lamR_mem fun ih hih => ?_
      rw [hMotApp (hConsMem hh ht)]
      exact hConsMem hh hih
    rw [htyRec]
    exact ⟨_, _, .cons hD0 hA1 (.cons hD1 hMotMem (.cons hD2 hNilM2
      (.cons hD3 hConsM3 (.cons (hLA 3 _ rfl) hX .nil))))⟩
  have hpbRec : piBody 4 cvr.type = .forallE (listAppK (.param uA) 3) (.app (.bvar 3) (.bvar 0)) m5 := by
    rw [htyRec]; rfl
  have hdomRec : (listAppK (.param uA) 3).getAppFn = .const listName [.param uA] := rfl
  -- Induction on `xs : List Value`
  intro vl L xs
  induction xs generalizing vl L with
  | nil =>
    intro hRel has hLmem
    cases vl with
    | con c ls ps fs =>
      unfold Program.asList? at has
      cases ps with
      | nil => simp at has
      | cons sα' psRest =>
        cases psRest with
        | cons _ _ => simp at has
        | nil =>
          cases fs with
          | nil =>
            simp only [Bool.and_eq_true, beq_iff_eq] at has
            split at has
            · rename_i hcond
              obtain ⟨hcNil, rfl⟩ := hcond
              obtain ⟨hkNil, ciN', hfN', hlpEq⟩ := hNilPin c hcNil.symm
              cases hRel with
              | @con _ _ _ _ ψ cvC np nf Ps Fs ρc σc Rc _ hlv hfC hPl hFl hPs hFs hFitC _ =>
                cases hPs with
                | @cons _ _ A' _ _ hPsNil =>
                  cases hPsNil; cases hFs
                  simp only [List.length_cons, List.length_nil] at hPl hFl
                  subst hPl hFl
                  rw [hkNil] at hfC hLmem ⊢
                  rw [hfC] at hfN hfN'
                  cases hfN; cases hfN'
                  simp only [ConstantInfo.toConstantVal] at hlpN htyN hlpEq
                  have hψ0 : ψ pN = 0 := by
                    have h := hlv 0 pN (by rw [hlpEq, hlpN]; rfl)
                    simpa using h
                  have hA'1 : A' ∈ˢ (univ 1 : V) := by
                    rw [htyN] at hFitC
                    cases hFitC with
                    | cons hS' hA' _ =>
                      rw [den_sort.mp hS'] at hA'
                      simpa [Level.eval, hψ0] using hA'
                  have hCvNil : M.cval listNilName ψ = M.cval listNilName (fun _ => 0) :=
                    hL.cval_params listNilName (.ctorInfo cvC 1 0) hfC ψ (fun _ => 0) fun q hq => by
                      simp only [ConstantInfo.toConstantVal, hlpN, List.mem_singleton] at hq
                      subst hq; exact hψ0
                  have hFitN : Fits M.cval env φR (fun _ => empty)
                      (cvC.type.instantiateLevelParams cvC.levelParams [.param uA]) [A']
                      (push A' (fun _ => empty))
                      (listAppK (.param uA) 0) := by
                    rw [htyN, hlpN]
                    have hsub : Level.subst [pN] [.param uA] (.param pN) = .param uA := by
                      simp [Level.subst, Level.subst.go]
                    have hsub1 : Level.subst [pN] [.param uA] (.succ (.param pN)) = .succ (.param uA) := by
                      simp [Level.subst, Level.subst.go]
                    simp only [Expr.instantiateLevelParams, List.map_cons, List.map_nil, hsub, hsub1]
                    exact .cons (by rw [den_sort]; simp [Level.eval, hφRA]) hA'1 .nil
                  obtain ⟨σR, RR, hFitR⟩ := hRecFits hLmem
                  have hKN : Denotes M.cval env φR (fun _ => empty) (.const krlNil.ctor [.param uA])
                      (M.cval listNilName (fun _ => 0)) := by
                    rw [hNilCtor]; exact den_const_paramA hL.cval_params hneMA hfC hlpN
                  have hMaj : [A, MotiveV, NilV, ConsV,
                      ([A'] ++ []).foldl app (M.cval listNilName ψ)][4]? =
                      some ([A'].foldl app (M.cval listNilName (fun _ => 0))) := by
                    simp [hCvNil]
                  obtain ⟨_, Y, _, hY, hEqY, _⟩ := paramsBlindIotaG (nP := 1) (nF := 0) M hL.iota_rule hfRec
                    (List.mem_cons_self ..) hNilCmp (by rw [hNilCtor]; exact hfC)
                    hNilRhs (by omega) (fun bm hbm => by rw [hreg_of _ (hNilReg bm hbm)]; decide)
                    hFitR rfl hpbRec hdomRec hKN hFitN rfl hMaj
                  have hYNil : Y = NilV := by
                    have h1 := den_bvar.mp hY
                    simpa [pushAll] using h1
                  have hId : idList (([A'] ++ []).foldl app (M.cval listNilName ψ)) =
                      ([A'] ++ []).foldl app (M.cval listNilName ψ) := hidEq hLmem
                  refine ⟨[], ?_, .nil, by simp⟩
                  rw [← hId]
                  exact hEqY.trans hYNil
            · cases has
          | cons hd rest1 =>
            cases rest1 with
            | nil => simp at has
            | cons tl rest2 =>
              cases rest2 with
              | cons _ _ => simp at has
              | nil =>
                by_cases hc : (some c == p.known.listCons && ls == [0]) = true
                · simp only [hc, ↓reduceIte] at has
                  cases hasTl : p.asList? tl <;> simp [hasTl] at has
                · simp [hc] at has
    | _ => simp [Program.asList?] at has
  | cons hd_v tl_xs ih =>
    intro hRel has hLmem
    cases vl with
    | con c ls ps fs =>
      unfold Program.asList? at has
      cases ps with
      | nil => simp at has
      | cons sα' psRest =>
        cases psRest with
        | cons _ _ => simp at has
        | nil =>
          cases fs with
          | nil =>
            by_cases hc : (some c == p.known.listNil && ls == [0]) = true <;> simp [hc] at has
          | cons hd rest1 =>
            cases rest1 with
            | nil => simp at has
            | cons tl rest2 =>
              cases rest2 with
              | cons _ _ => simp at has
              | nil =>
                simp only [Bool.and_eq_true, beq_iff_eq] at has
                split at has
                · rename_i hcond
                  obtain ⟨hcCons, rfl⟩ := hcond
                  cases hasTl : p.asList? tl with
                  | none => simp [hasTl] at has
                  | some tl_xs' =>
                    simp only [hasTl, Option.map_some, Option.some.injEq, List.cons.injEq] at has
                    obtain ⟨rfl, rfl⟩ := has
                    obtain ⟨hkCons, ciK', hfK', hlpEq⟩ := hConsPin c hcCons.symm
                    cases hRel with
                    | @con _ _ _ _ ψ cvC np nf Ps Fs ρc σc Rc _ hlv hfC hPl hFl hPs hFs hFitC _ =>
                      cases hPs with
                      | @cons _ _ A' _ _ hPsNil =>
                        cases hPsNil
                        cases hFs with
                        | @cons _ _ Xh _ hRelHd hFs1 =>
                          cases hFs1 with
                          | @cons _ _ Xt _ hRelTl hFsNil =>
                            cases hFsNil
                            simp only [List.length_cons, List.length_nil] at hPl hFl
                            subst hPl hFl
                            rw [hkCons] at hfC hLmem ⊢
                            rw [hfC] at hfK hfK'
                            cases hfK; cases hfK'
                            simp only [ConstantInfo.toConstantVal] at hlpK htyK hlpEq
                            have hψ0 : ψ pK = 0 := by
                              have h := hlv 0 pK (by rw [hlpEq, hlpK]; rfl)
                              simpa using h
                            have hCvCons : M.cval listConsName ψ = M.cval listConsName (fun _ => 0) :=
                              hL.cval_params listConsName (.ctorInfo cvC 1 2) hfC ψ (fun _ => 0)
                                fun q hq => by
                                  simp only [ConstantInfo.toConstantVal, hlpK,
                                    List.mem_singleton] at hq
                                  subst hq; exact hψ0
                            have hLψ : ∀ ρ', Denotes M.cval env ψ ρ' (.const listName [.param pK])
                                (M.cval listName (fun _ => 0)) := fun ρ' => by
                              have hc := Denotes.const (cval := M.cval) (env := env) (φ := ψ) (ρ := ρ')
                                (us := [.param pK]) hfL (by rw [hlpL]; rfl)
                              have heq : M.cval listName (Level.substFn ψ ciL.toConstantVal.levelParams [.param pK]) =
                                  M.cval listName (fun _ => 0) :=
                                hL.cval_params listName ciL hfL _ _ fun q hq => by
                                  rw [hlpL, List.mem_singleton] at hq; subst hq
                                  rw [hlpL]; simp [Level.substFn, Level.eval, hψ0]
                              rwa [heq] at hc
                            rw [htyK] at hFitC
                            cases hFitC with
                            | cons hS' hA' hF2 =>
                              cases hF2 with
                              | cons hA'D hXh' hF3 =>
                                cases hF3 with
                                | cons hLtD hXt' _ =>
                                  have hA'1 : A' ∈ˢ (univ 1 : V) := by
                                    rw [den_sort.mp hS'] at hA'
                                    simpa [Level.eval, hψ0] using hA'
                                  have hXhA' : Xh ∈ˢ A' := by
                                    rwa [den_bvar.mp hA'D] at hXh'
                                  have hXtA' : Xt ∈ˢ app (M.cval listName (fun _ => 0)) A' := by
                                    have hD : Denotes M.cval env ψ (push Xh (push A' ρc))
                                        (.app (.const listName [.param pK]) (.bvar 1))
                                        (app (M.cval listName (fun _ => 0)) A') :=
                                      .app (hLψ _) .bvar
                                    rwa [Denotes_functional hLtD hD] at hXt'
                                  have hFitK : Fits M.cval env φR (fun _ => empty)
                                      (cvC.type.instantiateLevelParams cvC.levelParams [.param uA])
                                      [A', Xh, Xt]
                                      (push Xt (push Xh (push A' (fun _ => empty))))
                                      (listAppK (.param uA) 2) := by
                                    rw [htyK, hlpK]
                                    have hsub : Level.subst [pK] [.param uA] (.param pK) = .param uA := by
                                      simp [Level.subst, Level.subst.go]
                                    have hsub1 : Level.subst [pK] [.param uA] (.succ (.param pK)) = .succ (.param uA) := by
                                      simp [Level.subst, Level.subst.go]
                                    simp only [Expr.instantiateLevelParams, List.map_cons,
                                      List.map_nil, hsub, hsub1]
                                    exact .cons (by rw [den_sort]; simp [Level.eval, hφRA]) hA'1
                                      (.cons .bvar hXhA'
                                        (.cons (.app (den_const_paramA hL.cval_params hneMA hfL hlpL) .bvar)
                                          hXtA' .nil))
                                  obtain ⟨σR, RR, hFitR⟩ := hRecFits hLmem
                                  have hKK : Denotes M.cval env φR (fun _ => empty)
                                      (.const krlCons.ctor [.param uA])
                                      (M.cval listConsName (fun _ => 0)) := by
                                    rw [hConsCtor]; exact den_const_paramA hL.cval_params hneMA hfC hlpK
                                  have hMaj : [A, MotiveV, NilV, ConsV,
                                      ([A'] ++ [Xh, Xt]).foldl app (M.cval listConsName ψ)][4]? =
                                      some ([A', Xh, Xt].foldl app (M.cval listConsName (fun _ => 0))) := by
                                    simp [hCvCons]
                                  obtain ⟨_, Y, _, hY, hEqY, hFitsRule⟩ := paramsBlindIotaG (nP := 1) (nF := 2) M hL.iota_rule
                                    hfRec (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hConsCmp
                                    (by rw [hConsCtor]; exact hfC) hConsRhs (by omega)
                                    (fun bm hbm => by rw [hreg_of _ (hConsReg bm hbm)]; decide)
                                    hFitR rfl hpbRec hdomRec hKK hFitK rfl hMaj
                                  -- Extract `Xh ∈ˢ A` and `Xt ∈ˢ ListA` from `hFitsRule`!
                                  have hRuleF := hFitsRule (.sort .zero)
                                  rcases bsCons with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, restB⟩⟩⟩⟩⟩⟩
                                  · simp at hConsLen
                                  · simp at hConsLen
                                  · simp at hConsLen
                                  · simp at hConsLen
                                  · simp at hConsLen
                                  · simp at hConsLen
                                  · cases restB with
                                    | cons _ _ => simp at hConsLen
                                    | nil =>
                                      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                                        Option.map_some, Option.some.injEq] at hCons4 hCons5
                                      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                                        List.drop_zero, List.cons_append, List.nil_append, piTele] at hRuleF hY
                                      cases hRuleF with
                                      | cons _ _ hR1 =>
                                        cases hR1 with
                                        | cons _ _ hR2 =>
                                          cases hR2 with
                                          | cons _ _ hR3 =>
                                            cases hR3 with
                                            | cons _ _ hR4 =>
                                              cases hR4 with
                                              | cons hD4 hXhA hR5 =>
                                                cases hR5 with
                                                | cons hD5 hXtL _ =>
                                                  rw [hCons4] at hD4
                                                  have hXhMem : Xh ∈ˢ A := by
                                                    rw [den_bvar.mp hD4] at hXhA
                                                    simpa [push] using hXhA
                                                  rw [hCons5] at hD5
                                                  have hXtD : Denotes M.cval env φR
                                                      (push Xh (push ConsV (push NilV (push MotiveV (push A (fun _ => empty))))))
                                                      (listAppK (.param uA) 4) ListA :=
                                                    .app (den_const_paramA hL.cval_params hneMA hfL hlpL) .bvar
                                                  have hXtMem : Xt ∈ˢ ListA := by
                                                    rwa [Denotes_functional hD5 hXtD] at hXtL
                                                  -- Evaluate `bodyCons` in `hY`
                                                  let ρB := push Xt (push Xh (push ConsV (push NilV (push MotiveV (push A (fun _ => empty))))))
                                                  have hRecB : Denotes M.cval env φR ρB
                                                      (Expr.mkAppN (.const lc.listRec [.param uM, .param uA])
                                                        [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 0])
                                                      (idList Xt) := by
                                                    simp only [Expr.mkAppN, idList, List.foldl_cons, List.foldl_nil]
                                                    exact .app (.app (.app (.app (.app
                                                      (hRecSelf ρB) .bvar) .bvar) .bvar) .bvar) .bvar
                                                  have hBodyD : Denotes M.cval env φR ρB
                                                      (Expr.mkAppN (.bvar 2)
                                                        [.bvar 1, .bvar 0,
                                                         Expr.mkAppN (.const lc.listRec [.param uM, .param uA])
                                                           [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 0]])
                                                      (app (app (app ConsV Xh) Xt) (idList Xt)) := by
                                                    simp only [Expr.mkAppN]
                                                    exact .app (.app (.app .bvar .bvar) .bvar) hRecB
                                                  have hYeq : Y = app (app (app ConsV Xh) Xt) (idList Xt) :=
                                                    Denotes_functional (by simpa [pushAll_cons, pushAll_nil, ρB] using hY) hBodyD
                                                  rw [hidEq hXtMem] at hYeq
                                                  have hConsApp : app (app (app ConsV Xh) Xt) Xt =
                                                      app (app (app (M.cval listConsName (fun _ => 0)) A) Xh) Xt := by
                                                    dsimp only [ConsV]
                                                    rw [app_lamR_pos (by decide) hXhMem,
                                                      app_lamR_pos (by decide) hXtMem,
                                                      app_lamR_pos (by decide) hXtMem]
                                                  rw [hConsApp] at hYeq
                                                  have hId : idList (([A'] ++ [Xh, Xt]).foldl app (M.cval listConsName ψ)) =
                                                      ([A'] ++ [Xh, Xt]).foldl app (M.cval listConsName ψ) := hidEq hLmem
                                                  have hLeq : ([A'] ++ [Xh, Xt]).foldl app (M.cval listConsName ψ) =
                                                      app (app (app (M.cval listConsName (fun _ => 0)) A) Xh) Xt := by
                                                    rw [← hId]; exact hEqY.trans hYeq
                                                  -- IH on `tl_xs`
                                                  obtain ⟨Xs', hXtEq, hRelTl', hXsMem⟩ :=
                                                    ih hRelTl hasTl hXtMem
                                                  refine ⟨Xh :: Xs', ?_, .cons hRelHd hRelTl', fun y hy => ?_⟩
                                                  · rw [hLeq, hXtEq]; rfl
                                                  · rcases List.mem_cons.mp hy with rfl | hy'
                                                    · exact hXhMem
                                                    · exact hXsMem y hy'
                · cases has
    | _ => simp [Program.asList?] at has

/-- **`array_canon` without `CtorCanon`**: any `Array` value read by `asArray?` related to
`Xa ∈ˢ Array.{0} A` equals `arraySet M ak A Xs` for elements `Xs` related to `xs` and lying in `A`.
Uses `array_eta`, `toList_eq_projVal`, `M.proj_law`, and `list_canon`. -/
theorem array_canon (hL : LawsCore M) (hE : EqBasis env) (hLB : ListBasis env)
    {ak : ArrayKeys} (hAB : ArrayBasis env ak) {lc : ListCanonKeys} (hLC : ListCanonStored env lc)
    (hPins : ArrayPinsOk p env κ lpsOf S ak)
    {A : V} (hA1 : A ∈ˢ (univ 1 : V))
    {va : Value} {Xa : V} {xs : List Value}
    (hRel : RelV M p κ lpsOf S Ok va Xa) (has : p.asArray? va = some xs)
    (hXa : Xa ∈ˢ app (M.cval ak.array (fun _ => 0)) A) :
    ∃ Xs : List V, Xa = arraySet M ak A Xs ∧ RelVs M p κ lpsOf S Ok xs Xs ∧ ∀ x ∈ Xs, x ∈ˢ A := by
  obtain ⟨cvA, caps, _, hfA, hlpA, _⟩ := hAB.array
  obtain ⟨cvM, mb1, mb2, hfM, hlpM, htyM⟩ := hAB.arrayMk
  obtain ⟨entry, hproj, hPctor, hPnp, hPnf, _, hPlp, hPss⟩ := hAB.proj
  obtain ⟨ciL, pL, _, hfL, hlpL, _⟩ := hLB.list
  unfold Program.asArray? at has
  split at has
  · rename_i c ls sα' vl
    split at has
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨hcMk, rfl⟩ := hcond
      obtain ⟨_, hkMk, hlpMk⟩ := hPins.arrayMk c hcMk.symm
      cases hRel with
      | @con _ _ _ _ ψ cvC np nf Ps Fs ρc σc Rc _ hlv hfC hPl hFl hPs hFs hFitC _ =>
        cases hPs with
        | @cons _ _ A' _ _ hPsNil =>
          cases hPsNil
          cases hFs with
          | @cons _ _ XL _ hRelL hFsNil =>
            cases hFsNil
            simp only [List.length_cons, List.length_nil] at hPl hFl
            subst hPl hFl
            rw [hkMk, hfM] at hfC
            cases hfC
            have hψ0 : ψ ak.lvlParam = 0 := by
              have h := hlv 0 ak.lvlParam (by rw [hlpMk]; rfl)
              simpa using h
            have hCvMk : M.cval ak.arrayMk ψ = M.cval ak.arrayMk (fun _ => 0) :=
              hL.cval_params ak.arrayMk (.ctorInfo cvM 1 1) hfM ψ (fun _ => 0) fun q hq => by
                simp only [ConstantInfo.toConstantVal, hlpM, List.mem_singleton] at hq
                subst hq; exact hψ0
            have hLψ : ∀ ρ', Denotes M.cval env ψ ρ' (.const listName [.param ak.lvlParam])
                (M.cval listName (fun _ => 0)) := fun ρ' => by
              have hc := Denotes.const (cval := M.cval) (env := env) (φ := ψ) (ρ := ρ')
                (us := [.param ak.lvlParam]) hfL (by rw [hlpL]; rfl)
              have heq : M.cval listName (Level.substFn ψ ciL.toConstantVal.levelParams [.param ak.lvlParam]) =
                  M.cval listName (fun _ => 0) :=
                hL.cval_params listName ciL hfL _ _ fun q hq => by
                  rw [hlpL, List.mem_singleton] at hq; subst hq
                  rw [hlpL]; simp [Level.substFn, Level.eval, hψ0]
              rwa [heq] at hc
            rw [htyM] at hFitC
            cases hFitC with
            | cons hS' hA' hF2 =>
              cases hF2 with
              | cons hLD hXL _ =>
                have hA'1 : A' ∈ˢ (univ 1 : V) := by
                  rw [den_sort.mp hS'] at hA'
                  simpa [Level.eval, hψ0] using hA'
                have hXLA' : XL ∈ˢ app (M.cval listName (fun _ => 0)) A' := by
                  have hD : Denotes M.cval env ψ (push A' ρc)
                      (.app (.const listName [.param ak.lvlParam]) (.bvar 0))
                      (app (M.cval listName (fun _ => 0)) A') :=
                    .app (hLψ _) .bvar
                  rwa [Denotes_functional hLD hD] at hXL
                -- `Array.toList A Xa = projVal ak.array 0 entry Xa = XL` via `M.proj_law`!
                have hXaEq : ([A'] ++ [XL]).foldl app (M.cval (κ c) ψ) =
                    app (app (M.cval ak.arrayMk (fun _ => 0)) A') XL := by
                  simp [hkMk, hCvMk]
                rw [hXaEq] at hXa ⊢
                have hProjEq : projVal M.cval ak.array 0 entry
                    (app (app (M.cval ak.arrayMk (fun _ => 0)) A') XL) = XL := by
                  obtain ⟨_, cvC', hfC', _, _, hlaw⟩ := M.proj_law ak.array 0 entry cvA caps hproj hfA
                  rw [hPctor, hPnp, hPnf, hfM] at hfC'
                  cases hfC'
                  have hF : Denotes M.cval env (fun _ => 0) (fun _ => empty) (.const ak.array [.zero])
                      (M.cval ak.array (fun _ => 0)) := (den_const_zero1 hL.cval_params hfA hlpA).mpr rfl
                  have hK : Denotes M.cval env (fun _ => 0) (fun _ => empty) (.const entry.ctor [.zero])
                      (M.cval ak.arrayMk (fun _ => 0)) := by
                    rw [hPctor]; exact (den_const_zero1 hL.cval_params hfM hlpM).mpr rfl
                  obtain ⟨hprojL, _⟩ := hlaw [.zero] (fun _ => 0) (fun _ => empty) _ _
                    (by rw [hPlp]; rfl) hF hK
                  have hFits0 : Fits M.cval env (fun _ => 0) (fun _ => empty)
                      (cvM.type.instantiateLevelParams cvM.levelParams [.zero]) [A', XL]
                      (push XL (push A' (fun _ => empty)))
                      (.app (.const ak.array [.zero]) (.bvar 1)) := by
                    rw [htyM, hlpM]
                    have hsub : Level.subst [ak.lvlParam] [.zero] (.param ak.lvlParam) = .zero := by
                      simp [Level.subst, Level.subst.go]
                    have hsub1 : Level.subst [ak.lvlParam] [.zero] (.succ (.param ak.lvlParam)) = .succ .zero := by
                      simp [Level.subst, Level.subst.go]
                    simp only [Expr.instantiateLevelParams, List.map_cons, List.map_nil, hsub, hsub1]
                    exact .cons (by rw [den_sort]; rfl) hA'1
                      (.cons (.app ((den_const_zero1 hL.cval_params hfL hlpL).mpr rfl) .bvar) hXLA' .nil)
                  have hss : Level.eval (Level.substFn (fun _ => 0) entry.levelParams [.zero])
                      entry.structSort ≠ 0 := by
                    rw [hPss, hPlp]; simp [Level.eval]
                  simpa [hPnp] using hprojL (fun h0 => absurd h0 hss) _ _ [A', XL] (by simp [hPnp, hPnf]) hFits0
                have hToListEq : app (app (M.cval ak.toList (fun _ => 0)) A)
                    (app (app (M.cval ak.arrayMk (fun _ => 0)) A') XL) = XL := by
                  rw [toList_eq_projVal M hL.cval_params hAB hproj hA1 hXa, hProjEq]
                have hXLMem : XL ∈ˢ app (M.cval listName (fun _ => 0)) A := by
                  rw [← hToListEq]
                  exact toList_mem M hL.cval_params hLB hAB hA1 hXa
                obtain ⟨Xs, hXLEq, hRelXs, hXsMem⟩ := list_canon hL hE hLB hLC
                  (fun c h => (hPins.listNil c h).2) (fun c h => (hPins.listCons c h).2)
                  hA1 hRelL has hXLMem
                refine ⟨Xs, ?_, hRelXs, hXsMem⟩
                rw [array_eta M hL.cval_params hAB hA1 hXa, hToListEq, hXLEq]
                rfl
    · cases has
  · cases has

end Canon

/-! ### `ListOpsModel` from `ListOpsStored` -/

/-- Build `BigNatBridge.ListOpsModel M A` for any `A ∈ˢ univ 1` from the 13 stored universe-0
`List` equations (`ListOpsStored`). -/
noncomputable def listOpsModel_of_stored (M : Model V env) (hcv : CvalParams M) (hN : NatBasis env)
    (hE : EqBasis env) (hLB : ListBasis env) {lo : ListOpsKeys} (hLO : ListOpsStored env lo)
    {A : V} (hA1 : A ∈ˢ (univ 1 : V)) : ListOpsModel M A := by
  let φ0 : LevelParam → Nat := fun _ => 0
  let ρ0 : BVarIdx → V := fun _ => empty
  have hF : NatFacts M φ0 := natFacts M hN φ0
  have hU : Denotes M.cval env φ0 ρ0 (.sort (.succ .zero)) (univ 1) := by rw [den_sort]; rfl
  have hLD : ∀ (i : Nat) (ρ' : BVarIdx → V), ρ' i = A →
      Denotes M.cval env φ0 ρ' (listAppK .zero i) (app (M.cval listName φ0) A) := fun i ρ' hi => by
    obtain ⟨ciL, pL, _, hfL, hlpL, _⟩ := hLB.list
    exact .app ((den_const_zero1 hcv hfL hlpL).mpr rfl) (den_bvar.mpr hi.symm)
  have hNilD : ∀ (i : Nat) (ρ' : BVarIdx → V), ρ' i = A →
      Denotes M.cval env φ0 ρ' (listNilAppK .zero i) (listSet M A []) := fun i ρ' hi => by
    obtain ⟨ciN, pN, _, hfN, hlpN, _⟩ := hLB.listNil
    exact .app ((den_const_zero1 hcv hfN hlpN).mpr rfl) (den_bvar.mpr hi.symm)
  have hConsD : ∀ (i : Nat) (ρ' : BVarIdx → V) (eh et : KExpr) (Xh Xt : V), ρ' i = A →
      Denotes M.cval env φ0 ρ' eh Xh → Denotes M.cval env φ0 ρ' et Xt →
      Denotes M.cval env φ0 ρ' (listConsAppK .zero i eh et)
        (app (app (app (M.cval listConsName φ0) A) Xh) Xt) := fun i ρ' eh et Xh Xt hi hh ht => by
    obtain ⟨ciK, pK, _, _, _, hfK, hlpK, _⟩ := hLB.listCons
    exact .app (.app (.app ((den_const_zero1 hcv hfK hlpK).mpr rfl) (den_bvar.mpr hi.symm)) hh) ht
  have hKeyD : ∀ {k : KKey} (_ : Key1Stored env k) (ρ' : BVarIdx → V),
      Denotes M.cval env φ0 ρ' (.const k [.zero]) (M.cval k φ0) := fun hk ρ' => by
    obtain ⟨ci, p, hf, hlp⟩ := hk
    exact (den_const_zero1 hcv hf hlp).mpr rfl
  refine
    { kLength := lo.kLength, kConcat := lo.kConcat, kDropLast := lo.kDropLast,
      kSet := lo.kSet, kGetD := lo.kGetD,
      length_nil := ?_, length_cons := ?_,
      concat_nil := ?_, concat_cons := ?_,
      dropLast_nil := ?_, dropLast_single := ?_, dropLast_cons2 := ?_,
      set_nil := ?_, set_zero := ?_, set_succ := ?_,
      getD_nil := ?_, getD_zero := ?_, getD_succ := ?_ }
  · obtain ⟨cv, pf, m1, hf, _, ht⟩ := hLO.length_nil
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ0 ρ0
    simp only [ConstantInfo.toConstantVal, ht] at hT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hA1
    obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB1 hm1
    exact (Denotes_functional (Denotes.app (Denotes.app (hKeyD hLO.kLength _) .bvar) (hNilD 0 _ rfl)) hv1).trans
      (Denotes_functional hv2 ((lit_den M hF _ 0 _).mpr rfl))
  · intro x xs hx hxs
    obtain ⟨cv, pf, m1, m2, m3, hf, _, ht⟩ := hLO.length_cons
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ0 ρ0
    simp only [ConstantInfo.toConstantVal, ht] at hT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hA1
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 hx
    obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 (hLD 1 _ rfl) hm2 (listSet_mem M hcv hLB hA1 hxs)
    obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB3 hm3
    exact (Denotes_functional (Denotes.app (Denotes.app (hKeyD hLO.kLength _) (.bvar (i := 2)))
        (hConsD 2 _ (.bvar 1) (.bvar 0) x (listSet M A xs) rfl .bvar .bvar)) hv1).trans
      (Denotes_functional hv2 (Denotes.app ((hF.succD _ _).mpr rfl)
        (Denotes.app (Denotes.app (hKeyD hLO.kLength _) (.bvar (i := 2))) .bvar)))
  · intro v hv
    obtain ⟨cv, pf, m1, m2, hf, _, ht⟩ := hLO.concat_nil
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ0 ρ0
    simp only [ConstantInfo.toConstantVal, ht] at hT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hA1
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 hv
    obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB2 hm2
    exact (Denotes_functional (Denotes.app (Denotes.app (Denotes.app (hKeyD hLO.kConcat _)
        (.bvar (i := 1))) (hNilD 1 _ rfl)) .bvar) hv1).trans
      (Denotes_functional hv2 (hConsD 1 _ (.bvar 0) (listNilAppK .zero 1) v (listSet M A []) rfl .bvar (hNilD 1 _ rfl)))
  · intro x xs v hx hxs hv
    obtain ⟨cv, pf, m1, m2, m3, m4, hf, _, ht⟩ := hLO.concat_cons
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ0 ρ0
    simp only [ConstantInfo.toConstantVal, ht] at hT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hA1
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 hx
    obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 (hLD 1 _ rfl) hm2 (listSet_mem M hcv hLB hA1 hxs)
    obtain ⟨B4, hB4, hm4⟩ := app_mem_den_pi hB3 (.bvar (i := 2)) hm3 hv
    obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB4 hm4
    exact (Denotes_functional (Denotes.app (Denotes.app (Denotes.app (hKeyD hLO.kConcat _)
        (.bvar (i := 3))) (hConsD 3 _ (.bvar 2) (.bvar 1) x (listSet M A xs) rfl .bvar .bvar)) .bvar) hv1).trans
      (Denotes_functional hv2 (hConsD 3 _ (.bvar 2) _ x _ rfl .bvar
        (Denotes.app (Denotes.app (Denotes.app (hKeyD hLO.kConcat _)
          (.bvar (i := 3))) (.bvar (i := 1))) .bvar)))
  · obtain ⟨cv, pf, m1, hf, _, ht⟩ := hLO.dropLast_nil
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ0 ρ0
    simp only [ConstantInfo.toConstantVal, ht] at hT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hA1
    obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB1 hm1
    exact (Denotes_functional (Denotes.app (Denotes.app (hKeyD hLO.kDropLast _) .bvar) (hNilD 0 _ rfl)) hv1).trans
      (Denotes_functional hv2 (hNilD 0 _ rfl))
  · intro x hx
    obtain ⟨cv, pf, m1, m2, hf, _, ht⟩ := hLO.dropLast_single
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ0 ρ0
    simp only [ConstantInfo.toConstantVal, ht] at hT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hA1
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 hx
    obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB2 hm2
    exact (Denotes_functional (Denotes.app (Denotes.app (hKeyD hLO.kDropLast _) (.bvar (i := 1)))
        (hConsD 1 _ (.bvar 0) (listNilAppK .zero 1) x (listSet M A []) rfl .bvar (hNilD 1 _ rfl))) hv1).trans
      (Denotes_functional hv2 (hNilD 1 _ rfl))
  · intro x y xs hx hy hxs
    obtain ⟨cv, pf, m1, m2, m3, m4, hf, _, ht⟩ := hLO.dropLast_cons2
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ0 ρ0
    simp only [ConstantInfo.toConstantVal, ht] at hT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hA1
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 hx
    obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 (.bvar (i := 1)) hm2 hy
    obtain ⟨B4, hB4, hm4⟩ := app_mem_den_pi hB3 (hLD 2 _ rfl) hm3 (listSet_mem M hcv hLB hA1 hxs)
    obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB4 hm4
    have hYxs := hConsD 3 (push (listSet M A xs) (push y (push x (push A ρ0))))
      (.bvar 1) (.bvar 0) y (listSet M A xs) rfl .bvar .bvar
    exact (Denotes_functional (Denotes.app (Denotes.app (hKeyD hLO.kDropLast _) (.bvar (i := 3)))
        (hConsD 3 _ (.bvar 2) _ x _ rfl .bvar hYxs)) hv1).trans
      (Denotes_functional hv2 (hConsD 3 _ (.bvar 2) _ x _ rfl .bvar
        (Denotes.app (Denotes.app (hKeyD hLO.kDropLast _) (.bvar (i := 3))) hYxs)))
  · intro i v hv
    obtain ⟨cv, pf, m1, m2, m3, hf, _, ht⟩ := hLO.set_nil
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ0 ρ0
    simp only [ConstantInfo.toConstantVal, ht] at hT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hA1
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 ((hF.natD _ _).mpr rfl) hm1 (lit_mem M hF i)
    obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 (.bvar (i := 1)) hm2 hv
    obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB3 hm3
    exact (Denotes_functional (by
        simp only [Expr.mkAppN]
        exact .app (.app (.app (.app (hKeyD hLO.kSet _) (.bvar (i := 2)))
          (hNilD 2 _ rfl)) (.bvar (i := 1))) .bvar) hv1).trans
      (Denotes_functional hv2 (hNilD 2 _ rfl))
  · intro x xs v hx hxs hv
    obtain ⟨cv, pf, m1, m2, m3, m4, hf, _, ht⟩ := hLO.set_zero
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ0 ρ0
    simp only [ConstantInfo.toConstantVal, ht] at hT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hA1
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 hx
    obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 (hLD 1 _ rfl) hm2 (listSet_mem M hcv hLB hA1 hxs)
    obtain ⟨B4, hB4, hm4⟩ := app_mem_den_pi hB3 (.bvar (i := 2)) hm3 hv
    obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB4 hm4
    exact (Denotes_functional (by
        simp only [Expr.mkAppN]
        exact .app (.app (.app (.app (hKeyD hLO.kSet _) (.bvar (i := 3)))
          (hConsD 3 _ (.bvar 2) (.bvar 1) x (listSet M A xs) rfl .bvar .bvar))
          ((lit_den M hF _ 0 _).mpr rfl)) .bvar) hv1).trans
      (Denotes_functional hv2 (hConsD 3 _ (.bvar 0) (.bvar 1) v (listSet M A xs) rfl .bvar .bvar))
  · intro x xs i v hx hxs hv
    obtain ⟨cv, pf, m1, m2, m3, m4, m5, hf, _, ht⟩ := hLO.set_succ
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ0 ρ0
    simp only [ConstantInfo.toConstantVal, ht] at hT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hA1
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 hx
    obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 (hLD 1 _ rfl) hm2 (listSet_mem M hcv hLB hA1 hxs)
    obtain ⟨B4, hB4, hm4⟩ := app_mem_den_pi hB3 ((hF.natD _ _).mpr rfl) hm3 (lit_mem M hF i)
    obtain ⟨B5, hB5, hm5⟩ := app_mem_den_pi hB4 (.bvar (i := 3)) hm4 hv
    obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB5 hm5
    exact (Denotes_functional (by
        simp only [Expr.mkAppN]
        exact .app (.app (.app (.app (hKeyD hLO.kSet _) (.bvar (i := 4)))
          (hConsD 4 _ (.bvar 3) (.bvar 2) x (listSet M A xs) rfl .bvar .bvar))
          (.app ((hF.succD _ _).mpr rfl) (.bvar (i := 1)))) .bvar) hv1).trans
      (Denotes_functional hv2 (hConsD 4 _ (.bvar 3) _ x _ rfl .bvar
        (by
          simp only [Expr.mkAppN]
          exact .app (.app (.app (.app (hKeyD hLO.kSet _) (.bvar (i := 4)))
            (.bvar (i := 2))) (.bvar (i := 1))) .bvar)))
  · intro i d hd
    obtain ⟨cv, pf, m1, m2, m3, hf, _, ht⟩ := hLO.getD_nil
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ0 ρ0
    simp only [ConstantInfo.toConstantVal, ht] at hT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hA1
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 ((hF.natD _ _).mpr rfl) hm1 (lit_mem M hF i)
    obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 (.bvar (i := 1)) hm2 hd
    obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB3 hm3
    exact (Denotes_functional (by
        simp only [Expr.mkAppN]
        exact .app (.app (.app (.app (hKeyD hLO.kGetD _) (.bvar (i := 2)))
          (hNilD 2 _ rfl)) (.bvar (i := 1))) .bvar) hv1).trans
      (Denotes_functional hv2 .bvar)
  · intro x xs d hx hxs hd
    obtain ⟨cv, pf, m1, m2, m3, m4, hf, _, ht⟩ := hLO.getD_zero
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ0 ρ0
    simp only [ConstantInfo.toConstantVal, ht] at hT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hA1
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 hx
    obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 (hLD 1 _ rfl) hm2 (listSet_mem M hcv hLB hA1 hxs)
    obtain ⟨B4, hB4, hm4⟩ := app_mem_den_pi hB3 (.bvar (i := 2)) hm3 hd
    obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB4 hm4
    exact (Denotes_functional (by
        simp only [Expr.mkAppN]
        exact .app (.app (.app (.app (hKeyD hLO.kGetD _) (.bvar (i := 3)))
          (hConsD 3 _ (.bvar 2) (.bvar 1) x (listSet M A xs) rfl .bvar .bvar))
          ((lit_den M hF _ 0 _).mpr rfl)) .bvar) hv1).trans
      (Denotes_functional hv2 (.bvar (i := 2)))
  · intro x xs i d hx hxs hd
    obtain ⟨cv, pf, m1, m2, m3, m4, m5, hf, _, ht⟩ := hLO.getD_succ
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ0 ρ0
    simp only [ConstantInfo.toConstantVal, ht] at hT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hA1
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 hx
    obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 (hLD 1 _ rfl) hm2 (listSet_mem M hcv hLB hA1 hxs)
    obtain ⟨B4, hB4, hm4⟩ := app_mem_den_pi hB3 ((hF.natD _ _).mpr rfl) hm3 (lit_mem M hF i)
    obtain ⟨B5, hB5, hm5⟩ := app_mem_den_pi hB4 (.bvar (i := 3)) hm4 hd
    obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB5 hm5
    exact (Denotes_functional (by
        simp only [Expr.mkAppN]
        exact .app (.app (.app (.app (hKeyD hLO.kGetD _) (.bvar (i := 4)))
          (hConsD 4 _ (.bvar 3) (.bvar 2) x (listSet M A xs) rfl .bvar .bvar))
          (.app ((hF.succD _ _).mpr rfl) (.bvar (i := 1)))) .bvar) hv1).trans
      (Denotes_functional hv2 (by
        simp only [Expr.mkAppN]
        exact .app (.app (.app (.app (hKeyD hLO.kGetD _) (.bvar (i := 4)))
          (.bvar (i := 2))) (.bvar (i := 1))) .bvar))

/-! ### Value builders and `arrayFires_of_facts` -/

section Fire

variable {M : Model V env} {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
  {S : CId → Prop} {Ok : CId → Levels → Prop}

theorem relVs_append {v : Value} {X : V} :
    ∀ {xs : List Value} {Xs : List V},
      RelVs M p κ lpsOf S Ok xs Xs → RelV M p κ lpsOf S Ok v X →
      RelVs M p κ lpsOf S Ok (xs ++ [v]) (Xs ++ [X])
  | [], [], .nil, hv => .cons hv .nil
  | _ :: _, _ :: _, .cons hx hrest, hv => .cons hx (relVs_append hrest hv)

theorem relVs_dropLast :
    ∀ {xs : List Value} {Xs : List V},
      RelVs M p κ lpsOf S Ok xs Xs → RelVs M p κ lpsOf S Ok xs.dropLast Xs.dropLast
  | [], [], .nil => .nil
  | [_], [_], .cons _ .nil => .nil
  | _ :: _ :: _, _ :: _ :: _, .cons hx hrest => .cons hx (relVs_dropLast hrest)

theorem relVs_set {v : Value} {X : V} :
    ∀ (i : Nat) {xs : List Value} {Xs : List V},
      RelVs M p κ lpsOf S Ok xs Xs → RelV M p κ lpsOf S Ok v X →
      RelVs M p κ lpsOf S Ok (xs.set i v) (Xs.set i X)
  | _, [], [], .nil, _ => .nil
  | 0, _ :: _, _ :: _, .cons _ hrest, hv => .cons hv hrest
  | i + 1, _ :: _, _ :: _, .cons hx hrest, hv => .cons hx (relVs_set i hrest hv)

theorem relV_getD {d : Value} {Xd : V} :
    ∀ (i : Nat) {xs : List Value} {Xs : List V},
      RelVs M p κ lpsOf S Ok xs Xs → RelV M p κ lpsOf S Ok d Xd →
      RelV M p κ lpsOf S Ok (xs.getD i d) (Xs.getD i Xd)
  | _, [], [], .nil, hd => hd
  | 0, _ :: _, _ :: _, .cons hx _, _ => hx
  | i + 1, _ :: _, _ :: _, .cons _ hrest, hd => relV_getD i hrest hd

/-- An element read in range (`xs[i]?`) is related to the set at the same index (IxMP lane R, E1:
`getInternal`'s firing). -/
theorem relVs_getElem? {x : Value} :
    ∀ (i : Nat) {xs : List Value} {Xs : List V},
      RelVs M p κ lpsOf S Ok xs Xs → xs[i]? = some x →
      ∃ X, Xs[i]? = some X ∧ RelV M p κ lpsOf S Ok x X
  | _, [], [], .nil, h => by simp at h
  | 0, _ :: _, _ :: _, .cons hx _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, by simp, hx⟩
  | i + 1, _ :: _, _ :: _, .cons _ hrest, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact relVs_getElem? i hrest h

private theorem mem_dropLast_arr {α : Type _} : ∀ {xs : List α} {x : α}, x ∈ xs.dropLast → x ∈ xs
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: xs, x, h => by
    simp only [List.dropLast, List.mem_cons] at h
    rcases h with rfl | h'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_dropLast_arr h')

private theorem mem_set_arr {α : Type _} {xs : List α} {i : Nat} {v x : α}
    (hx : x ∈ xs.set i v) : x ∈ xs ∨ x = v := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem _ hx)
    | succ i =>
      simp only [List.set_cons_succ, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih hx with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- `Program.mkList? sα xs` relates to `listSet M A Xs`. -/
theorem relV_mkList (hcv : CvalParams M) (hLB : ListBasis env) {ak : ArrayKeys}
    (hPins : ArrayPinsOk p env κ lpsOf S ak)
    (hOkArr : ∀ c, (p.known.arrayMk = some c ∨ p.known.listNil = some c ∨ p.known.listCons = some c) →
      Ok c [0])
    {sα : Slot} {A : V} (hsα : RelSlot M p κ lpsOf S Ok sα A) (hA1 : A ∈ˢ (univ 1 : V))
    {cvN cvK : ConstantVal .anon}
    (hfN : env.find? listNilName = some (.ctorInfo cvN 1 0))
    (hfK : env.find? listConsName = some (.ctorInfo cvK 1 2)) :
    ∀ {xs : List Value} {Xs : List V} {vl : Value},
      RelVs M p κ lpsOf S Ok xs Xs → (∀ x ∈ Xs, x ∈ˢ A) →
      p.mkList? sα xs = some vl → RelV M p κ lpsOf S Ok vl (listSet M A Xs) := by
  obtain ⟨ciL, pL, _, hfL, hlpL, _⟩ := hLB.list
  obtain ⟨ciN, pN, mbN, hfN', hlpN, htyN⟩ := hLB.listNil
  obtain ⟨ciK, pK, mbK1, mbK2, mbK3, hfK', hlpK, htyK⟩ := hLB.listCons
  rw [hfN] at hfN'; cases hfN'
  rw [hfK] at hfK'; cases hfK'
  simp only [ConstantInfo.toConstantVal] at hlpN htyN hlpK htyK
  have hlv0 : ∀ lps : List Nat, LvAt (fun _ => 0) lps [0] := fun lps i q _ => by
    cases i <;> rfl
  intro xs
  induction xs with
  | nil =>
    intro Xs vl hRel _ hmk
    cases hRel
    unfold Program.mkList? at hmk
    simp only [Option.bind_eq_bind, Option.pure_def] at hmk
    cases hc : p.known.listNil with
    | none => rw [hc] at hmk; cases hmk
    | some cNil =>
      rw [hc] at hmk
      simp only [Option.bind_some, Option.some.injEq] at hmk
      subst hmk
      obtain ⟨hSc, hkNil, -⟩ := hPins.listNil cNil hc
      have hFit : Fits M.cval env (fun _ => 0) (fun _ => empty) cvN.type ([A] ++ [])
          (push A (fun _ => empty)) (.app (.const listName [.param pN]) (.bvar 0)) := by
        rw [htyN]
        exact .cons (by rw [den_sort]; simp [Level.eval]) hA1 .nil
      have hCon := RelV.con (M := M) (p := p) (κ := κ) (lpsOf := lpsOf) (S := S) (Ok := Ok)
        (c := cNil) (ls := [0]) (ps := [sα]) (fs := []) (φ := fun _ => 0) (cvC := cvN)
        (np := 1) (nf := 0) (Ps := [A]) (Fs := []) (ρ := fun _ => empty)
        hSc (hlv0 _) (by rw [hkNil]; exact hfN) rfl rfl (.cons hsα .nil) .nil hFit
        (.inr (hOkArr cNil (.inr (.inl hc))))
      simpa [hkNil, listSet] using hCon
  | cons x xs ih =>
    intro Xs vl hRel hMem hmk
    cases hRel with
    | @cons _ _ X Xs' hRelX hRelXs =>
      unfold Program.mkList? at hmk
      simp only [Option.bind_eq_bind, Option.pure_def] at hmk
      cases hc : p.known.listCons with
      | none => rw [hc] at hmk; cases hmk
      | some cCons =>
        rw [hc] at hmk
        simp only [Option.bind_some] at hmk
        cases htl : p.mkList? sα xs with
        | none => rw [htl] at hmk; cases hmk
        | some vtl =>
          rw [htl] at hmk
          simp only [Option.bind_some, Option.some.injEq] at hmk
          subst hmk
          obtain ⟨hSc, hkCons, -⟩ := hPins.listCons cCons hc
          have hXMem : X ∈ˢ A := hMem X (List.mem_cons_self ..)
          have hXsMem : ∀ y ∈ Xs', y ∈ˢ A := fun y hy => hMem y (List.mem_cons_of_mem _ hy)
          have hRelTl := ih hRelXs hXsMem htl
          have hTlMem := listSet_mem M hcv hLB hA1 hXsMem
          have hFit : Fits M.cval env (fun _ => 0) (fun _ => empty) cvK.type
              ([A] ++ [X, listSet M A Xs'])
              (push (listSet M A Xs') (push X (push A (fun _ => empty))))
              (.app (.const listName [.param pK]) (.bvar 2)) := by
            rw [htyK]
            exact .cons (by rw [den_sort]; simp [Level.eval]) hA1
              (.cons .bvar hXMem
                (.cons (.app (den_const_p0 hcv hfL hlpL) .bvar) hTlMem .nil))
          have hCon := RelV.con (M := M) (p := p) (κ := κ) (lpsOf := lpsOf) (S := S) (Ok := Ok)
            (c := cCons) (ls := [0]) (ps := [sα]) (fs := [x, vtl]) (φ := fun _ => 0) (cvC := cvK)
            (np := 1) (nf := 2) (Ps := [A]) (Fs := [X, listSet M A Xs']) (ρ := fun _ => empty)
            hSc (hlv0 _) (by rw [hkCons]; exact hfK) rfl rfl (.cons hsα .nil)
            (.cons hRelX (.cons hRelTl .nil)) hFit (.inr (hOkArr cCons (.inr (.inr hc))))
          simpa [hkCons, listSet] using hCon

/-- `Program.mkArray? sα xs` relates to `arraySet M ak A Xs`. -/
theorem relV_mkArray (hcv : CvalParams M) (hLB : ListBasis env) {ak : ArrayKeys}
    (hAB : ArrayBasis env ak) (hPins : ArrayPinsOk p env κ lpsOf S ak)
    (hOkArr : ∀ c, (p.known.arrayMk = some c ∨ p.known.listNil = some c ∨ p.known.listCons = some c) →
      Ok c [0])
    {sα : Slot} {A : V} (hsα : RelSlot M p κ lpsOf S Ok sα A) (hA1 : A ∈ˢ (univ 1 : V))
    {cvN cvK : ConstantVal .anon}
    (hfN : env.find? listNilName = some (.ctorInfo cvN 1 0))
    (hfK : env.find? listConsName = some (.ctorInfo cvK 1 2))
    {xs : List Value} {Xs : List V} {va : Value}
    (hRel : RelVs M p κ lpsOf S Ok xs Xs) (hMem : ∀ x ∈ Xs, x ∈ˢ A)
    (hmk : p.mkArray? sα xs = some va) :
    RelV M p κ lpsOf S Ok va (arraySet M ak A Xs) := by
  obtain ⟨ciL, pL, _, hfL, hlpL, _⟩ := hLB.list
  obtain ⟨cvM, mb1, mb2, hfM, hlpM, htyM⟩ := hAB.arrayMk
  unfold Program.mkArray? at hmk
  simp only [Option.bind_eq_bind, Option.pure_def] at hmk
  cases hc : p.known.arrayMk with
  | none => rw [hc] at hmk; cases hmk
  | some cMk =>
    rw [hc] at hmk
    simp only [Option.bind_some] at hmk
    cases hl : p.mkList? sα xs with
    | none => rw [hl] at hmk; cases hmk
    | some vl =>
      rw [hl] at hmk
      simp only [Option.bind_some, Option.some.injEq] at hmk
      subst hmk
      obtain ⟨hSc, hkMk, -⟩ := hPins.arrayMk cMk hc
      have hRelL := relV_mkList hcv hLB hPins hOkArr hsα hA1 hfN hfK hRel hMem hl
      have hLMem := listSet_mem M hcv hLB hA1 hMem
      have hlv0 : LvAt (fun _ => 0) (lpsOf cMk) [0] := fun i q _ => by cases i <;> rfl
      have hFit : Fits M.cval env (fun _ => 0) (fun _ => empty) cvM.type
          ([A] ++ [listSet M A Xs]) (push (listSet M A Xs) (push A (fun _ => empty)))
          (.app (.const ak.array [.param ak.lvlParam]) (.bvar 1)) := by
        rw [htyM]
        exact .cons (by rw [den_sort]; simp [Level.eval]) hA1
          (.cons (.app (den_const_p0 hcv hfL hlpL) .bvar) hLMem .nil)
      have hCon := RelV.con (M := M) (p := p) (κ := κ) (lpsOf := lpsOf) (S := S) (Ok := Ok)
        (c := cMk) (ls := [0]) (ps := [sα]) (fs := [vl]) (φ := fun _ => 0) (cvC := cvM)
        (np := 1) (nf := 1) (Ps := [A]) (Fs := [listSet M A Xs]) (ρ := fun _ => empty)
        hSc hlv0 (by rw [hkMk]; exact hfM) rfl rfl (.cons hsα .nil) (.cons hRelL .nil) hFit
        (.inr (hOkArr cMk (.inl hc)))
      simpa [hkMk, arraySet] using hCon

/-- **F6a's meaning from the checked `Array` facts (`ArrayFacts`).** -/
theorem arrayFires_of_facts (hL : LawsCore M) (hN : NatBasis env) {aux : ArrayAuxKeys}
    (hAF : ArrayFacts p env κ lpsOf S aux)
    (hListCtors : (∃ cvN, env.find? listNilName = some (.ctorInfo cvN 1 0)) ∧
      (∃ cvK, env.find? listConsName = some (.ctorInfo cvK 1 2)))
    (hOkArr : ∀ c, (p.known.arrayMk = some c ∨ p.known.listNil = some c ∨ p.known.listCons = some c) →
      Ok c [0]) :
    ArrayFires M p κ lpsOf S Ok := by
  obtain ⟨⟨cvN, hfN⟩, ⟨cvK, hfK⟩⟩ := hListCtors
  intro c op thm hSc hr
  obtain ⟨hHead, hE, hLB, hAB, hLC, hLO, hPins, hStmt⟩ := hAF c op thm hSc hr
  refine ⟨hHead, ?_⟩
  intro ls φ ci ρ σ R args As sα toForce A toForceAs vs v hlv hfC hlps hOk hFit hRelSlots hfs
    hsα hRelVs hAs hav
  -- `arrayValue` requires `ls = [0]`
  have hls0 : ls = [0] := by
    unfold Program.arrayValue at hav
    by_cases h0 : ls = [0]
    · exact h0
    · have hb : (ls != [0]) = true := bne_iff_ne.mpr h0
      simp [hb] at hav
  subst hls0
  simp only [Program.arrayValue, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hav
  refine hStmt.elim (fun hStmt => ?main) (fun hMk => ?mk)
  case mk =>
    -- `Array.mk`'s entry (IxMP lane R, E1): the constructor applied to the argument list's set,
    -- which `list_canon` makes `listSet`, is `arraySet` by definition
    obtain ⟨rfl, hkMk⟩ := hMk
    simp only [ArrayForceAs] at hAs
    subst hAs
    rcases vs with _ | ⟨vl, _ | ⟨_, _⟩⟩
    · simp at hav
    · cases hRelVs with
      | @cons _ _ Xl _ hRelL hnil =>
        cases hnil
        cases hal : p.asList? vl with
        | none => simp [hal] at hav
        | some xs =>
          simp only [hal] at hav
          have hmk := ofOption_eq_ok.mp hav
          obtain ⟨cvM, mb1, mb2, hfM, hlpM, htyM⟩ := hAB.arrayMk
          rw [hkMk, hfM] at hfC
          cases hfC
          have hφ0 : φ aux.ak.lvlParam = 0 := by
            have h := hlv 0 aux.ak.lvlParam (by rw [← hlps]; simp [ConstantInfo.toConstantVal, hlpM])
            simpa using h
          have hCvEqM : M.cval (κ c) φ = M.cval aux.ak.arrayMk (fun _ => 0) := by
            rw [hkMk]
            exact hL.cval_params aux.ak.arrayMk (.ctorInfo cvM 1 1) hfM φ (fun _ => 0) fun q hq => by
              simp only [ConstantInfo.toConstantVal, hlpM, List.mem_singleton] at hq
              subst hq; exact hφ0
          obtain ⟨ciL, pL, _, hfL, hlpL, _⟩ := hLB.list
          simp only [ConstantInfo.toConstantVal, htyM] at hFit
          cases hFit with
          | cons hD1 hA1 hF2 =>
            cases hF2 with
            | cons hD2 hXl _ =>
              have hUφ' : Denotes M.cval env φ ρ (.sort (.succ (.param aux.ak.lvlParam))) (univ 1) := by
                rw [den_sort]; simp [Level.eval, hφ0]
              have hA1' : A ∈ˢ (univ 1 : V) := by rwa [Denotes_functional hD1 hUφ'] at hA1
              have hListD : ∀ (ρ' : BVarIdx → V), ρ' 0 = A →
                  Denotes M.cval env φ ρ' (.app (.const listName [.param aux.ak.lvlParam]) (.bvar 0))
                    (app (M.cval listName (fun _ => 0)) A) := fun ρ' hi => by
                refine .app ?_ (den_bvar.mpr hi.symm)
                have hc := Denotes.const (cval := M.cval) (env := env) (φ := φ) (ρ := ρ')
                  (us := [.param aux.ak.lvlParam]) hfL (by simp [hlpL])
                have heq : M.cval listName (Level.substFn φ ciL.toConstantVal.levelParams
                    [.param aux.ak.lvlParam]) = M.cval listName (fun _ => 0) :=
                  hL.cval_params listName ciL hfL _ _ fun q hq => by
                    rw [hlpL, List.mem_singleton] at hq; subst hq
                    rw [hlpL]; simp [Level.substFn, Level.eval, hφ0]
                simpa [heq] using hc
              have hXl' : Xl ∈ˢ app (M.cval listName (fun _ => 0)) A := by
                rwa [Denotes_functional hD2 (hListD _ rfl)] at hXl
              obtain ⟨Xs, hXlEq, hRelXs, hXsMem⟩ := list_canon hL hE hLB hLC
                (fun c hc => (hPins.listNil c hc).2) (fun c hc => (hPins.listCons c hc).2)
                hA1' hRelL hal hXl'
              subst hXlEq
              have hEq : [A, listSet M A Xs].foldl app (M.cval (κ c) φ) = arraySet M aux.ak A Xs := by
                simp only [List.foldl_cons, List.foldl_nil, hCvEqM]; rfl
              rw [hEq]
              exact relV_mkArray hL.cval_params hLB hAB hPins hOkArr hsα hA1' hfN hfK hRelXs hXsMem hmk
    · simp at hav
  obtain ⟨ci', pC, cvT, pfT, pT, hfC', hlpC', hTyOk, hfT, hlpT, hEqT⟩ := hStmt
  rw [hfC] at hfC'; cases hfC'
  have hφ0 : φ pC = 0 := by
    have h := hlv 0 pC (by rw [← hlps, hlpC']; rfl)
    simpa using h
  let φ0 : LevelParam → Nat := fun _ => 0
  let ρ0 : BVarIdx → V := fun _ => empty
  have hCvEq : M.cval (κ c) φ = M.cval (κ c) φ0 :=
    hL.cval_params (κ c) ci hfC φ φ0 fun q hq => by
      rw [hlpC', List.mem_singleton] at hq; subst hq; exact hφ0
  obtain ⟨cvA, caps, _, hfA, hlpA, _⟩ := hAB.array
  obtain ⟨cvTL, hintTL, _, _, hfTL, hlpTL, _⟩ := hAB.toList
  obtain ⟨ciLen, pLen, hfLen, hlpLen⟩ := hLO.kLength
  obtain ⟨ciCat, pCat, hfCat, hlpCat⟩ := hLO.kConcat
  obtain ⟨ciDrp, pDrp, hfDrp, hlpDrp⟩ := hLO.kDropLast
  obtain ⟨ciSet, pSet, hfSet, hlpSet⟩ := hLO.kSet
  obtain ⟨ciGet, pGet, hfGet, hlpGet⟩ := hLO.kGetD
  have hF0 := natFacts M hN φ0
  have hU0 : ∀ q : LevelParam, Denotes M.cval env φ0 ρ0 (.sort (.succ (.param q))) (univ 1) :=
    fun q => by rw [den_sort]; simp [Level.eval, φ0]
  have hUφ : Denotes M.cval env φ ρ (.sort (.succ (.param pC))) (univ 1) := by
    rw [den_sort]; simp [Level.eval, hφ0]
  have hArrDφ : ∀ (ρ' : BVarIdx → V) (i : Nat), ρ' i = A →
      Denotes M.cval env φ ρ' (arrayAppK aux.ak (.param pC) i)
        (app (M.cval aux.ak.array φ0) A) := fun ρ' i hi => by
    refine .app ?_ (den_bvar.mpr hi.symm)
    have hc := Denotes.const (cval := M.cval) (env := env) (φ := φ) (ρ := ρ')
      (us := [.param pC]) hfA (by simp [ConstantInfo.toConstantVal, hlpA])
    have heq : M.cval aux.ak.array (Level.substFn φ cvA.levelParams [.param pC]) =
        M.cval aux.ak.array φ0 :=
      hL.cval_params aux.ak.array (.indInfo cvA caps) hfA _ _ fun q hq => by
        simp only [ConstantInfo.toConstantVal, hlpA, List.mem_singleton] at hq; subst hq
        rw [hlpA]; simp [Level.substFn, Level.eval, hφ0, φ0]
    simpa [ConstantInfo.toConstantVal, heq] using hc
  have hArrD0 : ∀ (ρ' : BVarIdx → V) (i : Nat), ρ' i = A →
      Denotes M.cval env φ0 ρ' (arrayAppK aux.ak (.param pT) i)
        (app (M.cval aux.ak.array φ0) A) := fun ρ' i hi =>
    .app (den_const_p0 hL.cval_params hfA hlpA) (den_bvar.mpr hi.symm)
  have hTLD0 : ∀ (ρ' : BVarIdx → V) (i : Nat) (e : KExpr) (X : V), ρ' i = A →
      Denotes M.cval env φ0 ρ' e X →
      Denotes M.cval env φ0 ρ' (toListAppK aux.ak (.param pT) i e)
        (app (app (M.cval aux.ak.toList φ0) A) X) := fun ρ' i e X hi hX =>
    .app (.app (den_const_p0 hL.cval_params hfTL hlpTL) (den_bvar.mpr hi.symm)) hX
  have hOpD0 : ∀ (ρ' : BVarIdx → V),
      Denotes M.cval env φ0 ρ' (.const (κ c) [.param pT]) (M.cval (κ c) φ0) := fun ρ' =>
    den_const_p0 hL.cval_params hfC hlpC'
  have hNilD0 : ∀ (ρ' : BVarIdx → V) (i : Nat), ρ' i = A →
      Denotes M.cval env φ0 ρ' (listNilAppK (.param pT) i) (listSet M A []) := fun ρ' i hi => by
    obtain ⟨ciN, pN, _, hfN', hlpN', _⟩ := hLB.listNil
    exact .app (den_const_p0 hL.cval_params hfN' hlpN') (den_bvar.mpr hi.symm)
  cases op with
  | emptyWithCapacity =>
    simp only [ArrayForceAs] at hAs
    subst hAs
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩
    · simp at hav
    · cases v0 with
      | lit n =>
        cases hRelVs with
        | cons hRelN hnil =>
          cases hnil
          have hmk := ofOption_eq_ok.mp hav
          have hXn := relV_lit_eq hL hN φ0 hRelN
          subst hXn
          obtain ⟨m1, m2, hCiTy⟩ := hTyOk
          rw [hCiTy] at hFit
          cases hFit with
          | cons hD1 hA1 hF2 =>
            have hA1' : A ∈ˢ (univ 1 : V) := by rwa [Denotes_functional hD1 hUφ] at hA1
            -- Membership in `Array.{0} A` via `M.mem`
            have hMem : app (app (M.cval (κ c) φ0) A) (litSet M φ0 n) ∈ˢ
                app (M.cval aux.ak.array φ0) A := by
              obtain ⟨TT, hTT, hm⟩ := mem_key M hfC φ0 ρ0
              rw [hCiTy] at hTT
              obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT (hU0 pC) hm hA1'
              obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 ((hF0.natD _ _).mpr rfl) hm1 (lit_mem M hF0 n)
              have hArr1 : Denotes M.cval env φ0 (push (litSet M φ0 n) (push A ρ0))
                  (arrayAppK aux.ak (.param pC) 1) (app (M.cval aux.ak.array φ0) A) :=
                .app (den_const_p0 hL.cval_params hfA hlpA) .bvar
              rwa [Denotes_functional hB2 hArr1] at hm2
            -- `toList` equation from `hfT`
            obtain ⟨mt1, mt2, hThmTy⟩ := hEqT
            have hToList : app (app (M.cval aux.ak.toList φ0) A)
                (app (app (M.cval (κ c) φ0) A) (litSet M φ0 n)) = listSet M A [] := by
              obtain ⟨TT, hTT, hm⟩ := mem_key M hfT φ0 ρ0
              simp only [ConstantInfo.toConstantVal, hThmTy] at hTT
              obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT (hU0 pT) hm hA1'
              obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 ((hF0.natD _ _).mpr rfl) hm1 (lit_mem M hF0 n)
              obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB2 hm2
              exact (Denotes_functional (hTLD0 _ 1 _ _ rfl (.app (.app (hOpD0 _) (.bvar (i := 1))) .bvar)) hv1).trans
                (Denotes_functional hv2 (hNilD0 _ 1 rfl))
            have hArrEq : app (app (M.cval (κ c) φ0) A) (litSet M φ0 n) = arraySet M aux.ak A [] :=
              array_ext M hL.cval_params hAB hA1' hMem (arraySet_mem M hL.cval_params hLB hAB hA1' (by simp))
                (by rw [hToList, toList_arraySet M hL.cval_params hLB hAB hA1' (by simp)])
            simp only [List.foldl_cons, List.foldl_nil, hCvEq, hArrEq]
            exact relV_mkArray hL.cval_params hLB hAB hPins hOkArr hsα hA1' hfN hfK .nil (by simp) hmk
      | _ => simp at hav
    · simp at hav
  | size =>
    simp only [ArrayForceAs] at hAs
    subst hAs
    rcases vs with _ | ⟨va, _ | ⟨_, _⟩⟩
    · simp at hav
    · cases hRelVs with
      | @cons _ _ Xa _ hRelA hnil =>
        cases hnil
        cases has : p.asArray? va with
        | none => simp [has] at hav
        | some xs =>
          simp only [has, IxCC.Sem.Result.ok.injEq] at hav
          subst hav
          obtain ⟨m1, m2, hCiTy⟩ := hTyOk
          rw [hCiTy] at hFit
          cases hFit with
          | cons hD1 hA1 hF2 =>
            cases hF2 with
            | cons hD2 hXa _ =>
              have hA1' : A ∈ˢ (univ 1 : V) := by rwa [Denotes_functional hD1 hUφ] at hA1
              have hXa' : Xa ∈ˢ app (M.cval aux.ak.array φ0) A := by
                rwa [Denotes_functional hD2 (hArrDφ _ 0 rfl)] at hXa
              obtain ⟨Xs, hXaEq, hRelXs, hXsMem⟩ :=
                array_canon hL hE hLB hAB hLC hPins hA1' hRelA has hXa'
              subst hXaEq
              obtain ⟨mt1, mt2, hThmTy⟩ := hEqT
              have hSizeEq : app (app (M.cval (κ c) φ0) A) (arraySet M aux.ak A Xs) =
                  app (app (M.cval aux.lo.kLength φ0) A)
                    (app (app (M.cval aux.ak.toList φ0) A) (arraySet M aux.ak A Xs)) := by
                obtain ⟨TT, hTT, hm⟩ := mem_key M hfT φ0 ρ0
                simp only [ConstantInfo.toConstantVal, hThmTy] at hTT
                obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT (hU0 pT) hm hA1'
                obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 (hArrD0 _ 0 rfl) hm1
                  (arraySet_mem M hL.cval_params hLB hAB hA1' hXsMem)
                obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB2 hm2
                exact (Denotes_functional (Denotes.app (Denotes.app (hOpD0 _) (.bvar (i := 1))) .bvar) hv1).trans
                  (Denotes_functional hv2 (Denotes.app (Denotes.app
                    (den_const_p0 hL.cval_params hfLen hlpLen) (.bvar (i := 1))) (hTLD0 _ 1 _ _ rfl .bvar)))
              let hLOM := listOpsModel_of_stored M hL.cval_params hN hE hLB hLO hA1'
              simp only [List.foldl_cons, List.foldl_nil, hCvEq, hSizeEq]
              dsimp only [φ0]
              rw [toList_arraySet M hL.cval_params hLB hAB hA1' hXsMem,
                show aux.lo.kLength = hLOM.kLength from rfl,
                listLength_accel hLOM hXsMem, relVs_length (M := M) hRelXs]
              exact relV_lit_intro (M := M) hN (fun _ => 0) xs.length
    · simp at hav
  | push =>
    simp only [ArrayForceAs] at hAs
    subst hAs
    rcases vs with _ | ⟨va, _ | ⟨vv, _ | ⟨_, _⟩⟩⟩
    · simp at hav
    · simp at hav
    · cases hRelVs with
      | @cons _ _ Xa _ hRelA hrest =>
        cases hrest with
        | @cons _ _ Xv _ hRelV hnil =>
          cases hnil
          cases has : p.asArray? va with
          | none => simp [has] at hav
          | some xs =>
            simp only [has] at hav
            have hmk := ofOption_eq_ok.mp hav
            obtain ⟨m1, m2, m3, hCiTy⟩ := hTyOk
            rw [hCiTy] at hFit
            cases hFit with
            | cons hD1 hA1 hF2 =>
              cases hF2 with
              | cons hD2 hXa hF3 =>
                cases hF3 with
                | cons hD3 hXv _ =>
                  have hA1' : A ∈ˢ (univ 1 : V) := by rwa [Denotes_functional hD1 hUφ] at hA1
                  have hXa' : Xa ∈ˢ app (M.cval aux.ak.array φ0) A := by
                    rwa [Denotes_functional hD2 (hArrDφ _ 0 rfl)] at hXa
                  have hXv' : Xv ∈ˢ A := by rwa [den_bvar.mp hD3] at hXv
                  obtain ⟨Xs, hXaEq, hRelXs, hXsMem⟩ :=
                    array_canon hL hE hLB hAB hLC hPins hA1' hRelA has hXa'
                  subst hXaEq
                  have hMem : app (app (app (M.cval (κ c) φ0) A) (arraySet M aux.ak A Xs)) Xv ∈ˢ
                      app (M.cval aux.ak.array φ0) A := by
                    obtain ⟨TT, hTT, hm⟩ := mem_key M hfC φ0 ρ0
                    rw [hCiTy] at hTT
                    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT (hU0 pC) hm hA1'
                    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1
                      (.app (den_const_p0 hL.cval_params hfA hlpA) .bvar) hm1
                      (arraySet_mem M hL.cval_params hLB hAB hA1' hXsMem)
                    obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 (.bvar (i := 1)) hm2 hXv'
                    rwa [Denotes_functional hB3 (.app (den_const_p0 hL.cval_params hfA hlpA) .bvar)] at hm3
                  obtain ⟨mt1, mt2, mt3, hThmTy⟩ := hEqT
                  have hToList : app (app (M.cval aux.ak.toList φ0) A)
                      (app (app (app (M.cval (κ c) φ0) A) (arraySet M aux.ak A Xs)) Xv) =
                      app (app (app (M.cval aux.lo.kConcat φ0) A)
                        (app (app (M.cval aux.ak.toList φ0) A) (arraySet M aux.ak A Xs))) Xv := by
                    obtain ⟨TT, hTT, hm⟩ := mem_key M hfT φ0 ρ0
                    simp only [ConstantInfo.toConstantVal, hThmTy] at hTT
                    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT (hU0 pT) hm hA1'
                    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 (hArrD0 _ 0 rfl) hm1
                      (arraySet_mem M hL.cval_params hLB hAB hA1' hXsMem)
                    obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 (.bvar (i := 1)) hm2 hXv'
                    obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB3 hm3
                    exact (Denotes_functional (hTLD0 _ 2 _ _ rfl
                        (.app (.app (.app (hOpD0 _) (.bvar (i := 2))) (.bvar (i := 1))) .bvar)) hv1).trans
                      (Denotes_functional hv2 (Denotes.app (Denotes.app (Denotes.app
                        (den_const_p0 hL.cval_params hfCat hlpCat) (.bvar (i := 2)))
                        (hTLD0 _ 2 _ _ rfl (.bvar (i := 1)))) .bvar))
                  let hLOM := listOpsModel_of_stored M hL.cval_params hN hE hLB hLO hA1'
                  have hXs'Mem : ∀ y ∈ Xs ++ [Xv], y ∈ˢ A := fun y hy => by
                    rcases List.mem_append.mp hy with hy | hy
                    · exact hXsMem y hy
                    · rw [List.mem_singleton.mp hy]; exact hXv'
                  have hArrEq : app (app (app (M.cval (κ c) φ0) A) (arraySet M aux.ak A Xs)) Xv =
                      arraySet M aux.ak A (Xs ++ [Xv]) :=
                    array_ext M hL.cval_params hAB hA1' hMem
                      (arraySet_mem M hL.cval_params hLB hAB hA1' hXs'Mem)
                      (by
                        dsimp only [φ0] at hToList ⊢
                        rw [hToList, toList_arraySet M hL.cval_params hLB hAB hA1' hXsMem,
                          show aux.lo.kConcat = hLOM.kConcat from rfl,
                          listConcat_accel hLOM hXv' hXsMem,
                          toList_arraySet M hL.cval_params hLB hAB hA1' hXs'Mem])
                  simp only [List.foldl_cons, List.foldl_nil, hCvEq, hArrEq]
                  exact relV_mkArray hL.cval_params hLB hAB hPins hOkArr hsα hA1' hfN hfK
                    (relVs_append hRelXs hRelV) hXs'Mem hmk
    · simp at hav
  | pop =>
    simp only [ArrayForceAs] at hAs
    subst hAs
    rcases vs with _ | ⟨va, _ | ⟨_, _⟩⟩
    · simp at hav
    · cases hRelVs with
      | @cons _ _ Xa _ hRelA hnil =>
        cases hnil
        cases has : p.asArray? va with
        | none => simp [has] at hav
        | some xs =>
          simp only [has] at hav
          have hmk := ofOption_eq_ok.mp hav
          obtain ⟨m1, m2, hCiTy⟩ := hTyOk
          rw [hCiTy] at hFit
          cases hFit with
          | cons hD1 hA1 hF2 =>
            cases hF2 with
            | cons hD2 hXa _ =>
              have hA1' : A ∈ˢ (univ 1 : V) := by rwa [Denotes_functional hD1 hUφ] at hA1
              have hXa' : Xa ∈ˢ app (M.cval aux.ak.array φ0) A := by
                rwa [Denotes_functional hD2 (hArrDφ _ 0 rfl)] at hXa
              obtain ⟨Xs, hXaEq, hRelXs, hXsMem⟩ :=
                array_canon hL hE hLB hAB hLC hPins hA1' hRelA has hXa'
              subst hXaEq
              have hMem : app (app (M.cval (κ c) φ0) A) (arraySet M aux.ak A Xs) ∈ˢ
                  app (M.cval aux.ak.array φ0) A := by
                obtain ⟨TT, hTT, hm⟩ := mem_key M hfC φ0 ρ0
                rw [hCiTy] at hTT
                obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT (hU0 pC) hm hA1'
                obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1
                  (.app (den_const_p0 hL.cval_params hfA hlpA) .bvar) hm1
                  (arraySet_mem M hL.cval_params hLB hAB hA1' hXsMem)
                rwa [Denotes_functional hB2 (.app (den_const_p0 hL.cval_params hfA hlpA) .bvar)] at hm2
              obtain ⟨mt1, mt2, hThmTy⟩ := hEqT
              have hToList : app (app (M.cval aux.ak.toList φ0) A)
                  (app (app (M.cval (κ c) φ0) A) (arraySet M aux.ak A Xs)) =
                  app (app (M.cval aux.lo.kDropLast φ0) A)
                    (app (app (M.cval aux.ak.toList φ0) A) (arraySet M aux.ak A Xs)) := by
                obtain ⟨TT, hTT, hm⟩ := mem_key M hfT φ0 ρ0
                simp only [ConstantInfo.toConstantVal, hThmTy] at hTT
                obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT (hU0 pT) hm hA1'
                obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 (hArrD0 _ 0 rfl) hm1
                  (arraySet_mem M hL.cval_params hLB hAB hA1' hXsMem)
                obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB2 hm2
                exact (Denotes_functional (hTLD0 _ 1 _ _ rfl
                    (.app (.app (hOpD0 _) (.bvar (i := 1))) .bvar)) hv1).trans
                  (Denotes_functional hv2 (Denotes.app (Denotes.app
                    (den_const_p0 hL.cval_params hfDrp hlpDrp) (.bvar (i := 1)))
                    (hTLD0 _ 1 _ _ rfl .bvar)))
              let hLOM := listOpsModel_of_stored M hL.cval_params hN hE hLB hLO hA1'
              have hXs'Mem : ∀ y ∈ Xs.dropLast, y ∈ˢ A := fun y hy => hXsMem y (mem_dropLast_arr hy)
              have hArrEq : app (app (M.cval (κ c) φ0) A) (arraySet M aux.ak A Xs) =
                  arraySet M aux.ak A Xs.dropLast :=
                array_ext M hL.cval_params hAB hA1' hMem
                  (arraySet_mem M hL.cval_params hLB hAB hA1' hXs'Mem)
                  (by
                    dsimp only [φ0] at hToList ⊢
                    rw [hToList, toList_arraySet M hL.cval_params hLB hAB hA1' hXsMem,
                      show aux.lo.kDropLast = hLOM.kDropLast from rfl,
                      listDropLast_accel hLOM hXsMem,
                      toList_arraySet M hL.cval_params hLB hAB hA1' hXs'Mem])
              simp only [List.foldl_cons, List.foldl_nil, hCvEq, hArrEq]
              exact relV_mkArray hL.cval_params hLB hAB hPins hOkArr hsα hA1' hfN hfK
                (relVs_dropLast hRelXs) hXs'Mem hmk
    · simp at hav
  | setIfInBounds =>
    simp only [ArrayForceAs] at hAs
    subst hAs
    rcases vs with _ | ⟨va, _ | ⟨vi, _ | ⟨vv, _ | ⟨_, _⟩⟩⟩⟩
    · simp at hav
    · simp at hav
    · simp at hav
    · cases vi with
      | lit i =>
        cases hRelVs with
        | @cons _ _ Xa _ hRelA hrest1 =>
          cases hrest1 with
          | cons hRelI hrest2 =>
            cases hrest2 with
            | @cons _ _ Xv _ hRelV hnil =>
              cases hnil
              cases has : p.asArray? va with
              | none => simp [has] at hav
              | some xs =>
                simp only [has] at hav
                have hmk := ofOption_eq_ok.mp hav
                have hXi := relV_lit_eq hL hN φ0 hRelI
                subst hXi
                obtain ⟨m1, m2, m3, m4, hCiTy⟩ := hTyOk
                rw [hCiTy] at hFit
                cases hFit with
                | cons hD1 hA1 hF2 =>
                  cases hF2 with
                  | cons hD2 hXa hF3 =>
                    cases hF3 with
                    | cons _ _ hF4 =>
                      cases hF4 with
                      | cons hD4 hXv _ =>
                        have hA1' : A ∈ˢ (univ 1 : V) := by rwa [Denotes_functional hD1 hUφ] at hA1
                        have hXa' : Xa ∈ˢ app (M.cval aux.ak.array φ0) A := by
                          rwa [Denotes_functional hD2 (hArrDφ _ 0 rfl)] at hXa
                        have hXv' : Xv ∈ˢ A := by rwa [den_bvar.mp hD4] at hXv
                        obtain ⟨Xs, hXaEq, hRelXs, hXsMem⟩ :=
                          array_canon hL hE hLB hAB hLC hPins hA1' hRelA has hXa'
                        subst hXaEq
                        have hMem : app (app (app (app (M.cval (κ c) φ0) A)
                            (arraySet M aux.ak A Xs)) (litSet M φ0 i)) Xv ∈ˢ
                            app (M.cval aux.ak.array φ0) A := by
                          obtain ⟨TT, hTT, hm⟩ := mem_key M hfC φ0 ρ0
                          rw [hCiTy] at hTT
                          obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT (hU0 pC) hm hA1'
                          obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1
                            (.app (den_const_p0 hL.cval_params hfA hlpA) .bvar) hm1
                            (arraySet_mem M hL.cval_params hLB hAB hA1' hXsMem)
                          obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 ((hF0.natD _ _).mpr rfl) hm2
                            (lit_mem M hF0 i)
                          obtain ⟨B4, hB4, hm4⟩ := app_mem_den_pi hB3 (.bvar (i := 2)) hm3 hXv'
                          rwa [Denotes_functional hB4 (.app (den_const_p0 hL.cval_params hfA hlpA) .bvar)] at hm4
                        obtain ⟨mt1, mt2, mt3, mt4, hThmTy⟩ := hEqT
                        have hToList : app (app (M.cval aux.ak.toList φ0) A)
                            (app (app (app (app (M.cval (κ c) φ0) A)
                              (arraySet M aux.ak A Xs)) (litSet M φ0 i)) Xv) =
                            app (app (app (app (M.cval aux.lo.kSet φ0) A)
                              (app (app (M.cval aux.ak.toList φ0) A) (arraySet M aux.ak A Xs)))
                              (litSet M φ0 i)) Xv := by
                          obtain ⟨TT, hTT, hm⟩ := mem_key M hfT φ0 ρ0
                          simp only [ConstantInfo.toConstantVal, hThmTy] at hTT
                          obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT (hU0 pT) hm hA1'
                          obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 (hArrD0 _ 0 rfl) hm1
                            (arraySet_mem M hL.cval_params hLB hAB hA1' hXsMem)
                          obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 ((hF0.natD _ _).mpr rfl) hm2
                            (lit_mem M hF0 i)
                          obtain ⟨B4, hB4, hm4⟩ := app_mem_den_pi hB3 (.bvar (i := 2)) hm3 hXv'
                          obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB4 hm4
                          exact (Denotes_functional (hTLD0 _ 3 _ _ rfl (by
                              simp only [Expr.mkAppN]
                              exact .app (.app (.app (.app (hOpD0 _) (.bvar (i := 3))) (.bvar (i := 2)))
                                (.bvar (i := 1))) .bvar)) hv1).trans
                            (Denotes_functional hv2 (by
                              simp only [Expr.mkAppN]
                              exact .app (.app (.app (.app (den_const_p0 hL.cval_params hfSet hlpSet)
                                (.bvar (i := 3))) (hTLD0 _ 3 _ _ rfl (.bvar (i := 2)))) (.bvar (i := 1))) .bvar))
                        let hLOM := listOpsModel_of_stored M hL.cval_params hN hE hLB hLO hA1'
                        have hXs'Mem : ∀ y ∈ Xs.set i Xv, y ∈ˢ A := fun y hy => by
                          rcases mem_set_arr hy with hy | rfl
                          · exact hXsMem y hy
                          · exact hXv'
                        have hArrEq : app (app (app (app (M.cval (κ c) φ0) A)
                            (arraySet M aux.ak A Xs)) (litSet M φ0 i)) Xv =
                            arraySet M aux.ak A (Xs.set i Xv) :=
                          array_ext M hL.cval_params hAB hA1' hMem
                            (arraySet_mem M hL.cval_params hLB hAB hA1' hXs'Mem)
                            (by
                              dsimp only [φ0] at hToList ⊢
                              rw [hToList, toList_arraySet M hL.cval_params hLB hAB hA1' hXsMem,
                                show aux.lo.kSet = hLOM.kSet from rfl,
                                listSet_accel hLOM hXv' i hXsMem,
                                toList_arraySet M hL.cval_params hLB hAB hA1' hXs'Mem])
                        simp only [List.foldl_cons, List.foldl_nil, hCvEq, hArrEq]
                        exact relV_mkArray hL.cval_params hLB hAB hPins hOkArr hsα hA1' hfN hfK
                          (relVs_set i hRelXs hRelV) hXs'Mem hmk
      | _ => simp at hav
    · simp at hav
  | getD =>
    simp only [ArrayForceAs] at hAs
    subst hAs
    rcases vs with _ | ⟨va, _ | ⟨vi, _ | ⟨vd, _ | ⟨_, _⟩⟩⟩⟩
    · simp at hav
    · simp at hav
    · simp at hav
    · cases vi with
      | lit i =>
        cases hRelVs with
        | @cons _ _ Xa _ hRelA hrest1 =>
          cases hrest1 with
          | cons hRelI hrest2 =>
            cases hrest2 with
            | @cons _ _ Xd _ hRelD hnil =>
              cases hnil
              cases has : p.asArray? va with
              | none => simp [has] at hav
              | some xs =>
                simp only [has, IxCC.Sem.Result.ok.injEq] at hav
                subst hav
                have hXi := relV_lit_eq hL hN φ0 hRelI
                subst hXi
                obtain ⟨m1, m2, m3, m4, hCiTy⟩ := hTyOk
                rw [hCiTy] at hFit
                cases hFit with
                | cons hD1 hA1 hF2 =>
                  cases hF2 with
                  | cons hD2 hXa hF3 =>
                    cases hF3 with
                    | cons _ _ hF4 =>
                      cases hF4 with
                      | cons hD4 hXd _ =>
                        have hA1' : A ∈ˢ (univ 1 : V) := by rwa [Denotes_functional hD1 hUφ] at hA1
                        have hXa' : Xa ∈ˢ app (M.cval aux.ak.array φ0) A := by
                          rwa [Denotes_functional hD2 (hArrDφ _ 0 rfl)] at hXa
                        have hXd' : Xd ∈ˢ A := by rwa [den_bvar.mp hD4] at hXd
                        obtain ⟨Xs, hXaEq, hRelXs, hXsMem⟩ :=
                          array_canon hL hE hLB hAB hLC hPins hA1' hRelA has hXa'
                        subst hXaEq
                        obtain ⟨mt1, mt2, mt3, mt4, hThmTy⟩ := hEqT
                        have hGetDEq : app (app (app (app (M.cval (κ c) φ0) A)
                            (arraySet M aux.ak A Xs)) (litSet M φ0 i)) Xd =
                            app (app (app (app (M.cval aux.lo.kGetD φ0) A)
                              (app (app (M.cval aux.ak.toList φ0) A) (arraySet M aux.ak A Xs)))
                              (litSet M φ0 i)) Xd := by
                          obtain ⟨TT, hTT, hm⟩ := mem_key M hfT φ0 ρ0
                          simp only [ConstantInfo.toConstantVal, hThmTy] at hTT
                          obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT (hU0 pT) hm hA1'
                          obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 (hArrD0 _ 0 rfl) hm1
                            (arraySet_mem M hL.cval_params hLB hAB hA1' hXsMem)
                          obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 ((hF0.natD _ _).mpr rfl) hm2
                            (lit_mem M hF0 i)
                          obtain ⟨B4, hB4, hm4⟩ := app_mem_den_pi hB3 (.bvar (i := 2)) hm3 hXd'
                          obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB4 hm4
                          exact (Denotes_functional (by
                              simp only [Expr.mkAppN]
                              exact .app (.app (.app (.app (hOpD0 _) (.bvar (i := 3))) (.bvar (i := 2)))
                                (.bvar (i := 1))) .bvar) hv1).trans
                            (Denotes_functional hv2 (by
                              simp only [Expr.mkAppN]
                              exact .app (.app (.app (.app (den_const_p0 hL.cval_params hfGet hlpGet)
                                (.bvar (i := 3))) (hTLD0 _ 3 _ _ rfl (.bvar (i := 2)))) (.bvar (i := 1))) .bvar))
                        let hLOM := listOpsModel_of_stored M hL.cval_params hN hE hLB hLO hA1'
                        simp only [List.foldl_cons, List.foldl_nil, hCvEq, hGetDEq]
                        dsimp only [φ0]
                        rw [toList_arraySet M hL.cval_params hLB hAB hA1' hXsMem,
                          show aux.lo.kGetD = hLOM.kGetD from rfl,
                          listGetD_accel hLOM hXd' i hXsMem]
                        exact relV_getD i hRelXs hRelD
      | _ => simp at hav
    · simp at hav
  | set =>
    simp only [ArrayForceAs] at hAs
    obtain ⟨Xh, rfl⟩ := hAs
    rcases vs with _ | ⟨va, _ | ⟨vi, _ | ⟨vv, _ | ⟨_, _⟩⟩⟩⟩
    · simp at hav
    · simp at hav
    · simp at hav
    · cases vi with
      | lit i =>
        cases hRelVs with
        | @cons _ _ Xa _ hRelA hrest1 =>
          cases hrest1 with
          | cons hRelI hrest2 =>
            cases hrest2 with
            | @cons _ _ Xv _ hRelV hnil =>
              cases hnil
              cases has : p.asArray? va with
              | none => simp [has] at hav
              | some xs =>
                simp only [has] at hav
                have hmk := ofOption_eq_ok.mp hav
                have hXi := relV_lit_eq hL hN φ0 hRelI
                subst hXi
                obtain ⟨D4, m1, m2, m3, m4, m5, mt1, mt2, mt3, mt4, mt5, hDef4, hCiTy, hThmTy⟩ := hEqT
                have hFit0 := hFit
                rw [hCiTy] at hFit
                cases hFit with
                | cons hD1 hA1 hF2 =>
                  cases hF2 with
                  | cons hD2 hXa hF3 =>
                    cases hF3 with
                    | cons _ _ hF4 =>
                      cases hF4 with
                      | cons hD4 hXv hF5 =>
                        cases hF5 with
                        | cons hD5 hXh _ =>
                          have hA1' : A ∈ˢ (univ 1 : V) := by rwa [Denotes_functional hD1 hUφ] at hA1
                          have hXa' : Xa ∈ˢ app (M.cval aux.ak.array φ0) A := by
                            rwa [Denotes_functional hD2 (hArrDφ _ 0 rfl)] at hXa
                          have hXv' : Xv ∈ˢ A := by rwa [den_bvar.mp hD4] at hXv
                          obtain ⟨Xs, hXaEq, hRelXs, hXsMem⟩ :=
                            array_canon hL hE hLB hAB hLC hPins hA1' hRelA has hXa'
                          subst hXaEq
                          -- Membership in `Array.{0} A` directly via `fits_app_mem` on `hFit0`!
                          have hMem : ([A, arraySet M aux.ak A Xs, litSet M φ0 i, Xv, Xh].foldl app
                              (M.cval (κ c) φ0)) ∈ˢ app (M.cval aux.ak.array φ0) A := by
                            obtain ⟨TT, hTT, hm⟩ := mem_key M hfC φ ρ
                            obtain ⟨RR, hRR, hmemR⟩ := fits_app_mem hFit0 hTT hm
                            rw [hCiTy] at hFit0
                            have hRe : R = arrayAppK aux.ak (.param pC) 4 := by
                              cases hFit0 with
                              | cons _ _ h2 => cases h2 with | cons _ _ h3 =>
                                cases h3 with | cons _ _ h4 => cases h4 with | cons _ _ h5 =>
                                  cases h5 with | cons _ _ h6 => cases h6; rfl
                            have hσ4 : σ 4 = A := by
                              cases hFit0 with
                              | cons _ _ h2 => cases h2 with | cons _ _ h3 =>
                                cases h3 with | cons _ _ h4 => cases h4 with | cons _ _ h5 =>
                                  cases h5 with | cons _ _ h6 => cases h6; rfl
                            rw [hRe] at hRR
                            have hRR' := hArrDφ σ 4 hσ4
                            rw [Denotes_functional hRR hRR'] at hmemR
                            simpa [hCvEq] using hmemR
                          -- Move `hD5 : Denotes M.cval env φ ρ4 D4 Xd4` to `D4.instantiateLevelParams [pC] [.param pT]` at `φ0`!
                          have hD5T : Denotes M.cval env φ0
                              (push Xv (push (litSet M φ0 i) (push (arraySet M aux.ak A Xs) (push A ρ))))
                              (D4.instantiateLevelParams [pC] [.param pT]) _ :=
                            den_inst_cv M hL.cval_params (ks := [pC]) (us := [.param pT]) (φ := φ0) (ψ := φ)
                              (fun q hq => by
                                rw [List.mem_singleton] at hq; subst hq
                                simp [Level.substFn, Level.eval, φ0, hφ0])
                              hD5 hDef4
                          have hToList : app (app (M.cval aux.ak.toList φ0) A)
                              ([A, arraySet M aux.ak A Xs, litSet M φ0 i, Xv, Xh].foldl app
                                (M.cval (κ c) φ0)) =
                              app (app (app (app (M.cval aux.lo.kSet φ0) A)
                                (app (app (M.cval aux.ak.toList φ0) A) (arraySet M aux.ak A Xs)))
                                (litSet M φ0 i)) Xv := by
                            obtain ⟨TT, hTT, hm⟩ := mem_key M hfT φ0 ρ
                            simp only [ConstantInfo.toConstantVal, hThmTy] at hTT
                            obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT (by rw [den_sort]; simp [Level.eval, φ0]) hm hA1'
                            obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 (hArrD0 _ 0 rfl) hm1
                              (arraySet_mem M hL.cval_params hLB hAB hA1' hXsMem)
                            obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 ((hF0.natD _ _).mpr rfl) hm2
                              (lit_mem M hF0 i)
                            obtain ⟨B4, hB4, hm4⟩ := app_mem_den_pi hB3 (.bvar (i := 2)) hm3 hXv'
                            obtain ⟨B5, hB5, hm5⟩ := app_mem_den_pi hB4 hD5T hm4 hXh
                            obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB5 hm5
                            exact (Denotes_functional (hTLD0 _ 4 _ _ rfl (by
                                simp only [Expr.mkAppN]
                                exact .app (.app (.app (.app (.app (hOpD0 _) (.bvar (i := 4)))
                                  (.bvar (i := 3))) (.bvar (i := 2))) (.bvar (i := 1))) .bvar)) hv1).trans
                              (Denotes_functional hv2 (by
                                simp only [Expr.mkAppN]
                                exact .app (.app (.app (.app (den_const_p0 hL.cval_params hfSet hlpSet)
                                  (.bvar (i := 4))) (hTLD0 _ 4 _ _ rfl (.bvar (i := 3)))) (.bvar (i := 2)))
                                  (.bvar (i := 1))))
                          let hLOM := listOpsModel_of_stored M hL.cval_params hN hE hLB hLO hA1'
                          have hXs'Mem : ∀ y ∈ Xs.set i Xv, y ∈ˢ A := fun y hy => by
                            rcases mem_set_arr hy with hy | rfl
                            · exact hXsMem y hy
                            · exact hXv'
                          have hArrEq : [A, arraySet M aux.ak A Xs, litSet M φ0 i, Xv, Xh].foldl app
                              (M.cval (κ c) φ0) = arraySet M aux.ak A (Xs.set i Xv) :=
                            array_ext M hL.cval_params hAB hA1' hMem
                              (arraySet_mem M hL.cval_params hLB hAB hA1' hXs'Mem)
                              (by
                                dsimp only [φ0] at hToList ⊢
                                rw [hToList, toList_arraySet M hL.cval_params hLB hAB hA1' hXsMem,
                                  show aux.lo.kSet = hLOM.kSet from rfl,
                                  listSet_accel hLOM hXv' i hXsMem,
                                  toList_arraySet M hL.cval_params hLB hAB hA1' hXs'Mem])
                          have hFoldEq : (A :: [arraySet M aux.ak A Xs, litSet M φ0 i, Xv] ++ [Xh]).foldl app
                              (M.cval (κ c) φ) = arraySet M aux.ak A (Xs.set i Xv) := by
                            simpa [hCvEq] using hArrEq
                          rw [hFoldEq]
                          exact relV_mkArray hL.cval_params hLB hAB hPins hOkArr hsα hA1' hfN hfK
                            (relVs_set i hRelXs hRelV) hXs'Mem hmk
      | _ => simp at hav
    · simp at hav
  | getInternal =>
    -- IxMP lane R, E1: the stored theorem `∀ α a i (h : D3) (d : α), getInternal a i h =
    -- List.getD (toList a) i d`, instantiated with `d` the element itself (in range: an index out
    -- of range is a trap, which has no value)
    simp only [ArrayForceAs] at hAs
    obtain ⟨Xh, rfl⟩ := hAs
    rcases vs with _ | ⟨va, _ | ⟨vi, _ | ⟨_, _⟩⟩⟩
    · simp at hav
    · simp at hav
    · cases vi with
      | lit i =>
        cases hRelVs with
        | @cons _ _ Xa _ hRelA hrest1 =>
          cases hrest1 with
          | cons hRelI hnil =>
            cases hnil
            cases has : p.asArray? va with
            | none => simp [has] at hav
            | some xs =>
              simp only [has] at hav
              cases hxi : xs[i]? with
              | none => simp [hxi] at hav
              | some x =>
                simp only [hxi, IxCC.Sem.Result.ok.injEq] at hav
                subst hav
                have hXi := relV_lit_eq hL hN φ0 hRelI
                subst hXi
                obtain ⟨D3, m1, m2, m3, m4, mt1, mt2, mt3, mt4, mt5, hDef3, hCiTy, hThmTy⟩ := hEqT
                rw [hCiTy] at hFit
                cases hFit with
                | cons hD1 hA1 hF2 =>
                  cases hF2 with
                  | cons hD2 hXa hF3 =>
                    cases hF3 with
                    | cons _ _ hF4 =>
                      cases hF4 with
                      | cons hD4 hXh _ =>
                        have hA1' : A ∈ˢ (univ 1 : V) := by rwa [Denotes_functional hD1 hUφ] at hA1
                        have hXa' : Xa ∈ˢ app (M.cval aux.ak.array φ0) A := by
                          rwa [Denotes_functional hD2 (hArrDφ _ 0 rfl)] at hXa
                        obtain ⟨Xs, hXaEq, hRelXs, hXsMem⟩ :=
                          array_canon hL hE hLB hAB hLC hPins hA1' hRelA has hXa'
                        subst hXaEq
                        obtain ⟨X, hXi, hRelX⟩ := relVs_getElem? i hRelXs hxi
                        have hX' : X ∈ˢ A := hXsMem X (List.mem_of_getElem? hXi)
                        have hD4T : Denotes M.cval env φ0
                            (push (litSet M φ0 i) (push (arraySet M aux.ak A Xs) (push A ρ)))
                            (D3.instantiateLevelParams [pC] [.param pT]) _ :=
                          den_inst_cv M hL.cval_params (ks := [pC]) (us := [.param pT]) (φ := φ0)
                            (ψ := φ)
                            (fun q hq => by
                              rw [List.mem_singleton] at hq; subst hq
                              simp [Level.substFn, Level.eval, φ0, hφ0])
                            hD4 hDef3
                        have hGetEq : [A, arraySet M aux.ak A Xs, litSet M φ0 i, Xh].foldl app
                            (M.cval (κ c) φ0) =
                            app (app (app (app (M.cval aux.lo.kGetD φ0) A)
                              (app (app (M.cval aux.ak.toList φ0) A) (arraySet M aux.ak A Xs)))
                              (litSet M φ0 i)) X := by
                          obtain ⟨TT, hTT, hm⟩ := mem_key M hfT φ0 ρ
                          simp only [ConstantInfo.toConstantVal, hThmTy] at hTT
                          obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT
                            (by rw [den_sort]; simp [Level.eval, φ0]) hm hA1'
                          obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 (hArrD0 _ 0 rfl) hm1
                            (arraySet_mem M hL.cval_params hLB hAB hA1' hXsMem)
                          obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 ((hF0.natD _ _).mpr rfl) hm2
                            (lit_mem M hF0 i)
                          obtain ⟨B4, hB4, hm4⟩ := app_mem_den_pi hB3 hD4T hm3 hXh
                          obtain ⟨B5, hB5, hm5⟩ := app_mem_den_pi hB4 (.bvar (i := 3)) hm4 hX'
                          obtain ⟨⟨_, hv1, hv2⟩, _⟩ := eq_of_inhabited_pt M hE hB5 hm5
                          exact (Denotes_functional (by
                              simp only [Expr.mkAppN]
                              exact .app (.app (.app (.app (hOpD0 _) (.bvar (i := 4)))
                                (.bvar (i := 3))) (.bvar (i := 2))) (.bvar (i := 1))) hv1).trans
                            (Denotes_functional hv2 (by
                              simp only [Expr.mkAppN]
                              exact .app (.app (.app (.app (den_const_p0 hL.cval_params hfGet hlpGet)
                                (.bvar (i := 4))) (hTLD0 _ 4 _ _ rfl (.bvar (i := 3))))
                                (.bvar (i := 2))) .bvar))
                        let hLOM := listOpsModel_of_stored M hL.cval_params hN hE hLB hLO hA1'
                        have hVal : [A, arraySet M aux.ak A Xs, litSet M φ0 i, Xh].foldl app
                            (M.cval (κ c) φ0) = X := by
                          rw [hGetEq]
                          dsimp only [φ0]
                          rw [toList_arraySet M hL.cval_params hLB hAB hA1' hXsMem,
                            show aux.lo.kGetD = hLOM.kGetD from rfl,
                            listGetD_accel hLOM hX' i hXsMem]
                          simp [List.getD_eq_getElem?_getD, hXi]
                        have hFoldEq : (A :: [arraySet M aux.ak A Xs, litSet M φ0 i] ++ [Xh]).foldl app
                            (M.cval (κ c) φ) = X := by
                          simpa [hCvEq] using hVal
                        rw [hFoldEq]
                        exact hRelX
      | _ => simp at hav
    · simp at hav
  | mk | extract | copySlice | swap => exact absurd hTyOk (by simp [arrayOpTyOk])

end Fire

end Sem

end IxCC.Grounding
