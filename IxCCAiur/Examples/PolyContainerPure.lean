import IxCC.Fir.PolyShape
import IxCCAiur.PolySpec
import IxCCAiur.TypedClaimExt
import IxCCAiur.TypedWorld

/-! # Polyvariant Container Specialization End-to-End Example (`PolyContainerPure`)

Demonstrates certified polyvariant container specialization (`IxCC.Fir.PolyShape`) combined with
typed unboxed lowering (`IxCCAiur.TypedLower`) and executable world checking
(`IxCCAiur.TypedWorld.checkTypedWorld`) on a pure-Lean program that instantiates **THREE**
polymorphic standard containers at **TWO distinct types each**:

1. **`Option`**: `Option UInt32` (tag probe) AND `Option (Prod Nat Nat)` (quality-metrics output)
2. **`Prod`**: `Prod (Option UInt32) Nat` (tagged sample) AND `Prod Nat Nat` (quality metrics `(score, penalty)`)
3. **`List`**: `List Nat` (scalar observations) AND `List (Prod Nat Nat)` (metric pairs)

Plus **TWO polymorphic helper functions** (`optIsSome` and `listLen`) each invoked at both
instantiations of `Option` and `List` respectively.

## Verified Properties (zero `sorry`, zero `native_decide`, zero `axiom`)

1. **Monovariant baseline (`monoCert` / `monoLp`)**: standard `Fir.ShapeInfer` merges both
   instantiations of `Option`, `Prod`, and `List` into a single `DataDecl` per inductive,
   collapsing container fields to `.any` (`countAnyDataFields monoCert > 0`) and forcing
   universal `Obj` boxing (`monoLp.demand.needObj = true`).
2. **Polyvariant specialization (`polyPlan` / `polySpecFir` / `polyCert` / `polyLp`)**:
   - `PolyShape.inferPolyPlanWith` automatically discovers all 6 container instantiations and
     clones `optIsSome` and `listLen` per instantiation;
   - `PolyShape.checkPolyPlan` and `PolyShape.specializeFir` accept `polyPlan`;
   - `Fir.ShapeInfer` with `polyPlan.instMap.indOf` passes `Fir.Shape.check` and
     `TypedBackward.natCoreProgram` with **ZERO `.any` container fields** (`countAnyDataFields = 0`)
     and **ZERO `.any` function variables/params/returns** (`countAnyFunShapes = 0`);
   - `TypedLower.lowerProgram` succeeds with **`polyLp.demand.needObj = false`** (zero `Obj`
     boxing!), **`polyLp.demand.needBytes = false`**, and unboxed inline `Option (Prod Nat Nat)`
     export return representation (`.data dOpt`);
   - `Aiur.Modules.prepare (TypedLower.linkedProgram Claim.G polyLp)` and
     `TypedWorld.checkTypedWorld prepared.environment.source polyLp` succeed;
   - `Fir.run` on `polySpecFir` agrees with `Fir.run` on `polyContainerFir` (after
     `erasePolyVal`) and with the pure-Lean reference `evalPolyQuality` on both `none` and
     `some (score, penalty)` inputs. -/

set_option autoImplicit false

namespace PolyContainerPure

/-! ## Part 1: Pure Lean 4 Reference Program (Polymorphic `Option` / `Prod` / `List`) -/

/-- Polymorphic helper measuring presence of any `Option α` (`0` for `none`, `1` for `some`). -/
def optIsSome {α : Type} : Option α → Nat
  | none => 0
  | some _ => 1

/-- Polymorphic helper computing length of any `List α`. -/
def listLen {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => 1 + listLen xs

/-- Pure Lean 4 quality-metrics evaluator using TWO distinct instantiations each of
`Option` (`Option UInt32` & `Option (Prod Nat Nat)`), `Prod` (`Prod (Option UInt32) Nat` &
`Prod Nat Nat`), and `List` (`List Nat` & `List (Prod Nat Nat)`), returning an
`Option (Prod Nat Nat)` quality-metrics pair `(score, penalty)`. -/
def evalPolyQuality (x y : Nat) : Option (Prod Nat Nat) :=
  -- Instantiation 1 of `Option`: `Option UInt32`
  let optWord : Option UInt32 :=
    if x == 0 then none else some (UInt32.ofNat (x + 1))
  -- Instantiation 1 of `Prod`: `Prod (Option UInt32) Nat`
  let tagged : Prod (Option UInt32) Nat := (optWord, y)
  -- Instantiation 1 of `List`: `List Nat`
  let scalars : List Nat := [x, y]
  -- Instantiation 2 of `Prod`: `Prod Nat Nat`
  let basePair : Prod Nat Nat := (x + y, y + 1)
  -- Instantiation 2 of `List`: `List (Prod Nat Nat)`
  let pairs : List (Prod Nat Nat) := [basePair]
  -- Polymorphic calls on both `Option` and `List` instantiations
  let hasWord : Nat := optIsSome optWord
  let lenScalars : Nat := listLen scalars
  let lenPairs : Nat := listLen pairs
  -- Instantiation 2 of `Option`: `Option (Prod Nat Nat)`
  let res : Option (Prod Nat Nat) :=
    match tagged.fst with
    | none => none
    | some w =>
      let score : Nat := w.toNat + lenScalars + lenPairs + hasWord
      let penalty : Nat := tagged.snd + basePair.fst
      some (score, penalty)
  -- Call polymorphic `optIsSome` at the second `Option` instantiation too
  let _hasRes : Nat := optIsSome res
  res

-- Pure Lean self-checks (both `none` and `some (score, penalty)` cases)
#guard evalPolyQuality 0 7 == none
#guard evalPolyQuality 5 7 == some (10, 19)
#guard evalPolyQuality 10 3 == some (15, 16)

/-! ## Part 2: Polymorphic `IxCC.Fir.Program` & Certified Polyvariant Verification -/

open IxCC IxCC.AiurBackend
open IxCC.Fir IxCC.Key IxCC.Shape IxCC.Fir.Shape IxCC.Fir.PolyShape
open IxCC.AiurBackend.TypedRep IxCC.AiurBackend.TypedLower IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedBackward IxCC.AiurBackend.PolySpec IxCC.AiurBackend.Claim

-- Shared polymorphic constructor keys (1 `Option`, 1 `Prod`, 1 `List`, plus `Nat`/`Bool`)
private def kNatZero : CtorKey := .src 0
private def kNatSucc : CtorKey := .src 1
private def kBoolFalse : CtorKey := .src 2
private def kBoolTrue : CtorKey := .src 3
private def kOptNone : CtorKey := .src 10
private def kOptSome : CtorKey := .src 11
private def kProdMk : CtorKey := .src 20
private def kListNil : CtorKey := .src 30
private def kListCons : CtorKey := .src 31

-- Constructor metadata records
private def ciOptNone : CtorInfo := { key := kOptNone, tag := 0, nobj := 0, fieldKinds := [] }
private def ciOptSome : CtorInfo := { key := kOptSome, tag := 1, nobj := 1, fieldKinds := [.shared] }
private def ciProdMk : CtorInfo :=
  { key := kProdMk, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }
private def ciListNil : CtorInfo := { key := kListNil, tag := 0, nobj := 0, fieldKinds := [] }
private def ciListCons : CtorInfo :=
  { key := kListCons, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }

/-- Base inductive classifier mapping the shared polymorphic constructors to their
monovariant inductive IDs (`Bool = 2`, `Option = 10`, `Prod = 20`, `List = 30`). -/
def polyBaseIndOf : IxCC.Src.CId → Option IxCC.Src.CId
  | 2 | 3 => some 2
  | 10 | 11 => some 10
  | 20 => some 20
  | 30 | 31 => some 30
  | _ => none

/-- Polymorphic helper `optIsSome` (`funId = 1`): works on ANY `Option α`. -/
private def fnOptIsSome : Fir.Fun := {
  key := .const 1 []
  params := [(0, .obj)]
  body :=
    .case 0
      [ .mk kOptNone (.ret (.lit (.nat 0))),
        .mk kOptSome (.ret (.lit (.nat 1))) ]
      none
  vars := 1
  joins := 0
}

/-- Polymorphic recursive helper `listLen` (`funId = 2`): works on ANY `List α`. -/
private def fnListLen : Fir.Fun := {
  key := .const 2 []
  params := [(0, .obj)]
  body :=
    .case 0
      [ .mk kListNil (.ret (.lit (.nat 0))),
        .mk kListCons
          (.bind 1 (.proj 0 kListCons 1) <|
           .bind 2 (.call 2 [.var 1]) <|
           .bind 3 (.prim .natAdd [.var 2, .lit (.nat 1)]) <|
           .ret (.var 3)) ]
      none
  vars := 4
  joins := 0
}

/-- Root entry `evalPolyQuality` (`funId = 0`, exported at index `0`):
uses shared polymorphic `Option`, `Prod`, `List`, `optIsSome`, and `listLen` at two distinct
concrete instantiations each, returning `Option (Prod Nat Nat)`. -/
private def fnEntry : Fir.Fun := {
  key := .const 0 []
  params := [(0, .obj), (1, .obj)]
  body :=
    -- Join point `j0 (optWord : Option Nat)` merges `none` / `some (x + 1)`
    .jp 0 [3] false
      (-- Instantiation 1 of `Prod`: `tagged : Prod (Option Nat) Nat`
       .bind 4 (.ctor ciProdMk [.var 3, .var 1]) <|
       -- Instantiation 1 of `List`: `scalars : List Nat := [x, y]`
       .bind 5 (.ctor ciListNil []) <|
       .bind 6 (.ctor ciListCons [.var 1, .var 5]) <|
       .bind 7 (.ctor ciListCons [.var 0, .var 6]) <|
       -- Instantiation 2 of `Prod`: `basePair : Prod Nat Nat := (x + y, y + 1)`
       .bind 8 (.prim .natAdd [.var 0, .var 1]) <|
       .bind 9 (.prim .natAdd [.var 1, .lit (.nat 1)]) <|
       .bind 10 (.ctor ciProdMk [.var 8, .var 9]) <|
       -- Instantiation 2 of `List`: `pairs : List (Prod Nat Nat) := [basePair]`
       .bind 11 (.ctor ciListNil []) <|
       .bind 12 (.ctor ciListCons [.var 10, .var 11]) <|
       -- Polymorphic calls on both instantiations of `List` and instantiation 1 of `Option`
       .bind 13 (.call 1 [.var 3]) <|
       .bind 14 (.call 2 [.var 7]) <|
       .bind 15 (.call 2 [.var 12]) <|
       -- Project fields from both `Prod` instantiations
       .bind 16 (.proj 4 kProdMk 0) <|
       .bind 17 (.proj 4 kProdMk 1) <|
       .bind 18 (.proj 10 kProdMk 0) <|
       -- Join point `j1 (resOpt : Option (Prod Nat Nat))` calls `optIsSome` on instantiation 2
       .jp 1 [25] false
         (.bind 26 (.call 1 [.var 25]) <|
          .ret (.var 25))
         (.case 16
           [ .mk kOptNone
               (.bind 19 (.ctor ciOptNone []) <|
                .jmp 1 [.var 19]),
             .mk kOptSome
               (.bind 20 (.proj 16 kOptSome 0) <|
                .bind 21 (.prim .natAdd [.var 20, .var 14]) <|
                .bind 22 (.prim .natAdd [.var 21, .var 15]) <|
                .bind 27 (.prim .natAdd [.var 22, .var 13]) <|
                .bind 23 (.prim .natAdd [.var 17, .var 18]) <|
                .bind 24 (.ctor ciProdMk [.var 27, .var 23]) <|
                .bind 28 (.ctor ciOptSome [.var 24]) <|
                .jmp 1 [.var 28]) ]
           none))
      (-- Branch on `x == 0` to build `optWord : Option Nat`
       .bind 2 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
       .case 2
         [ .mk kBoolTrue
             (.bind 29 (.ctor ciOptNone []) <|
              .jmp 0 [.var 29]),
           .mk kBoolFalse
             (.bind 30 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
              .bind 31 (.ctor ciOptSome [.var 30]) <|
              .jmp 0 [.var 31]) ]
         none)
  vars := 32
  joins := 2
}

/-- The unspecialized polymorphic `Fir.Program` with shared `Option`, `Prod`, `List` constructors
and shared `optIsSome`, `listLen` functions. -/
def polyContainerFir : Fir.Program := {
  funs := ((IxCC.Src.NatMap.empty.insert 0 fnEntry).insert 1 fnOptIsSome).insert 2 fnListLen
  size := 3
  exports := [0]
  ctors := [
    { key := kNatZero, tag := 0, arity := 0 },
    { key := kNatSucc, tag := 1, arity := 1 },
    { key := kBoolFalse, tag := 0, arity := 0 },
    { key := kBoolTrue, tag := 1, arity := 0 },
    { key := kOptNone, tag := 0, arity := 0 },
    { key := kOptSome, tag := 1, arity := 1 },
    { key := kProdMk, tag := 0, arity := 2 },
    { key := kListNil, tag := 0, arity := 0 },
    { key := kListCons, tag := 1, arity := 2 }
  ]
  known := {
    natZero := some kNatZero
    natSucc := some kNatSucc
    boolFalse := some kBoolFalse
    boolTrue := some kBoolTrue
  }
}

/-! ### Diagnostic Metrics: Counting `.any` Shapes in `ShapeCert` -/

/-- Count how many constructor fields in `cert.datas` collapsed to `.any`. -/
def countAnyDataFields (cert : ShapeCert) : Nat :=
  cert.datas.foldl (init := 0) fun acc D =>
    acc + D.ctors.foldl (init := 0) fun acc2 (_, fl) =>
      acc2 + (fl.filter (· == Shape.any)).length

/-- Count how many params, return shapes, and local variables in `cert.funs` collapsed to `.any`. -/
def countAnyFunShapes (cert : ShapeCert) : Nat :=
  cert.funs.toList.foldl (init := 0) fun acc (_, fs) =>
    let pAny := (fs.params.filter (· == Shape.any)).length
    let rAny := if fs.ret == Shape.any then 1 else 0
    let vAny := (fs.vars.toList.filter (fun (_, s) => s == Shape.any)).length
    acc + pAny + rAny + vAny

/-! ### Monovariant Baseline vs. Polyvariant Specialization -/

/-- Monovariant `ShapeInfer` configuration (single `DataDecl` per inductive). -/
def monoConfig : IxCC.Fir.ShapeInfer.Config :=
  { indOf := polyBaseIndOf, rootParam := .natLt IxCC.AiurBackend.Lower.natLimit }

/-- Monovariant `ShapeInfer` result on `polyContainerFir`. -/
def monoResult : ShapeCert × Bool := IxCC.Fir.ShapeInfer.run polyContainerFir monoConfig

/-- Polyvariant specialization plan inferred automatically from `polyContainerFir`. -/
def polyPlan : PolyPlan := inferPolyPlanWith polyContainerFir polyBaseIndOf

/-- Result of running certified `specializeFir` + polyvariant `ShapeInfer`. -/
def polySpecResult : Except PolyError (Fir.Program × ShapeCert × Bool) := do
  let P' ← specializeFir polyContainerFir polyPlan
  let (cert, ok) := IxCC.Fir.ShapeInfer.run P' (polyShapeInferConfig polyBaseIndOf polyPlan)
  .ok (P', cert, ok)

/-- Summary structure reporting unboxed container statistics for verification & inspection. -/
structure PolyContainerStats where
  monoDataDecls : Nat
  monoAnyFields : Nat
  monoNeedObj : Bool
  polyClonedCtors : Nat
  polySpecFuns : Nat
  polyDataDecls : Nat
  polyAnyFields : Nat
  polyAnyFunShapes : Nat
  polyShapeCheckOk : Bool
  polyNatCoreOk : Bool
  polyLowerOk : Bool
  polyNeedObj : Bool
  polyNeedBytes : Bool
  polyExportIsData : Bool
  polyWorldCheckOk : Bool
  deriving DecidableEq, Repr

/-- Compute the full comparison & world-check summary for `polyContainerFir`. -/
def computeStats : PolyContainerStats :=
  let (monoCert, _) := monoResult
  let monoNeedObj := match TypedLower.lowerProgram polyContainerFir monoCert {} with
    | .ok lp => lp.demand.needObj
    | .error _ => true
  match polySpecResult with
  | .error _ =>
    { monoDataDecls := monoCert.datas.length
      monoAnyFields := countAnyDataFields monoCert
      monoNeedObj
      polyClonedCtors := 0, polySpecFuns := 0, polyDataDecls := 0
      polyAnyFields := 999, polyAnyFunShapes := 999
      polyShapeCheckOk := false, polyNatCoreOk := false
      polyLowerOk := false, polyNeedObj := true, polyNeedBytes := true
      polyExportIsData := false, polyWorldCheckOk := false }
  | .ok (P', polyCert, shapeOk) =>
    let natCoreOk := natCoreProgram P' polyCert
    match TypedLower.lowerProgram P' polyCert {} with
    | .error _ =>
      { monoDataDecls := monoCert.datas.length
        monoAnyFields := countAnyDataFields monoCert
        monoNeedObj
        polyClonedCtors := polyPlan.instMap.clones.length
        polySpecFuns := P'.size
        polyDataDecls := polyCert.datas.length
        polyAnyFields := countAnyDataFields polyCert
        polyAnyFunShapes := countAnyFunShapes polyCert
        polyShapeCheckOk := shapeOk
        polyNatCoreOk := natCoreOk
        polyLowerOk := false, polyNeedObj := true, polyNeedBytes := true
        polyExportIsData := false, polyWorldCheckOk := false }
    | .ok polyLp =>
      let exportIsData := match polyLp.exportReps[0]? with
        | some (.data _) => true
        | _ => false
      let worldOk :=
        match Aiur.Modules.prepare (TypedLower.linkedProgram G polyLp) [Lower.qualified (Lower.entryName 0)] with
        | .ok prepared => checkTypedWorld prepared.environment.source polyLp
        | .error _ => false
      { monoDataDecls := monoCert.datas.length
        monoAnyFields := countAnyDataFields monoCert
        monoNeedObj
        polyClonedCtors := polyPlan.instMap.clones.length
        polySpecFuns := P'.size
        polyDataDecls := polyCert.datas.length
        polyAnyFields := countAnyDataFields polyCert
        polyAnyFunShapes := countAnyFunShapes polyCert
        polyShapeCheckOk := shapeOk
        polyNatCoreOk := natCoreOk
        polyLowerOk := true
        polyNeedObj := polyLp.demand.needObj
        polyNeedBytes := polyLp.demand.needBytes
        polyExportIsData := exportIsData
        polyWorldCheckOk := worldOk }

/-! ## Part 3: Verified Assertions & Kernel-Checked Specialization Certificate -/

/-- Exact verified comparison between monovariant and polyvariant lowering on `polyContainerFir`:
- Monovariant: 3 `DataDecl`s with **3 `.any` fields** and forced universal **`Obj` boxing** (`monoNeedObj = true`).
- Polyvariant: 10 cloned constructors across **6 unboxed `DataDecl`s** and **5 specialized functions**,
  with **0 `.any` fields**, **0 `.any` function shapes**, **`polyNeedObj = false`**,
  **`polyNeedBytes = false`**, unboxed `.data _` export return (`Option (Prod Nat Nat)`),
  and passing `Aiur.Modules.prepare` + `TypedWorld.checkTypedWorld` on Goldilocks! -/
def expectedStats : PolyContainerStats := {
  monoDataDecls := 3
  monoAnyFields := 3
  monoNeedObj := true
  polyClonedCtors := 10
  polySpecFuns := 5
  polyDataDecls := 6
  polyAnyFields := 0
  polyAnyFunShapes := 0
  polyShapeCheckOk := true
  polyNatCoreOk := true
  polyLowerOk := true
  polyNeedObj := false
  polyNeedBytes := false
  polyExportIsData := true
  polyWorldCheckOk := true
}

-- Single exact end-to-end check covering monovariant baseline, `inferPolyPlanWith`,
-- `specializeFir`, `ShapeInfer`, `natCoreProgram`, `TypedLower`, `Aiur.Modules.prepare`,
-- and `TypedWorld.checkTypedWorld`.
#guard checkPolyPlan polyContainerFir polyPlan == true
#guard computeStats == expectedStats

-- Semantic execution checks: `Fir.run` on `polySpecFir` agrees with `polyContainerFir`
-- after `erasePolyVal` and with `evalPolyQuality` on both `none` and `some` inputs!
private def runSpecObs (x y : Nat) : Option IxCC.Sem.Obs :=
  match specializeFir polyContainerFir polyPlan with
  | .error _ => none
  | .ok P' =>
    match Fir.run P' 40 0 [.lit (.nat x), .lit (.nat y)] with
    | .ok v' => Fir.obsV (erasePolyVal polyPlan.instMap v')
    | _ => none

private def runOrigObs (x y : Nat) : Option IxCC.Sem.Obs :=
  match Fir.run polyContainerFir 40 0 [.lit (.nat x), .lit (.nat y)] with
  | .ok v => Fir.obsV v
  | _ => none

#guard runSpecObs 0 7 == some (.ctor 10 [])
#guard runOrigObs 0 7 == some (.ctor 10 [])
#guard runSpecObs 5 7 == some (.ctor 11 [.ctor 20 [.nat 10, .nat 19]])
#guard runOrigObs 5 7 == some (.ctor 11 [.ctor 20 [.nat 10, .nat 19]])
#guard runSpecObs 10 3 == some (.ctor 11 [.ctor 20 [.nat 15, .nat 16]])
#guard runOrigObs 10 3 == some (.ctor 11 [.ctor 20 [.nat 15, .nat 16]])

-- Concrete specialization certificate (identical to the plan produced by `inferPolyPlanWith`)
-- so `checkPolyPlan` is verified directly inside the Lean kernel (`by decide`, zero `native_decide`).
private def kListNatNil : CtorKey := .src 32
private def kListNatCons : CtorKey := .src 33
private def kProdNN : CtorKey := .src 34
private def kListPairNil : CtorKey := .src 35
private def kListPairCons : CtorKey := .src 36
private def kOptPairNone : CtorKey := .src 37
private def kOptPairSome : CtorKey := .src 38
private def kOptNatNone : CtorKey := .src 39
private def kOptNatSome : CtorKey := .src 40
private def kProdOptN : CtorKey := .src 41

/-- Concrete `PolyPlan` certificate matching `polyPlan` for fast kernel verification. -/
def polyPlanCert : PolyPlan := {
  instMap := {
    clones := [
      { poly := { orig := kListNil, instId := 1, fieldTags := [] },
        specKey := kListNatNil, specInd := 32 },
      { poly := { orig := kListCons, instId := 1, fieldTags := [.nat, .self 30] },
        specKey := kListNatCons, specInd := 32 },
      { poly := { orig := kProdMk, instId := 2, fieldTags := [.nat, .nat] },
        specKey := kProdNN, specInd := 33 },
      { poly := { orig := kListNil, instId := 3, fieldTags := [] },
        specKey := kListPairNil, specInd := 34 },
      { poly := { orig := kListCons, instId := 3, fieldTags := [.inst 20 2, .self 30] },
        specKey := kListPairCons, specInd := 34 },
      { poly := { orig := kOptNone, instId := 4, fieldTags := [] },
        specKey := kOptPairNone, specInd := 35 },
      { poly := { orig := kOptSome, instId := 4, fieldTags := [.inst 20 2] },
        specKey := kOptPairSome, specInd := 35 },
      { poly := { orig := kOptNone, instId := 5, fieldTags := [] },
        specKey := kOptNatNone, specInd := 36 },
      { poly := { orig := kOptSome, instId := 5, fieldTags := [.nat] },
        specKey := kOptNatSome, specInd := 36 },
      { poly := { orig := kProdMk, instId := 6, fieldTags := [.inst 10 5, .nat] },
        specKey := kProdOptN, specInd := 37 }
    ]
  }
  funs := [
    { origFun := 0, instId := 0, body :=
        .jp 0 [3] false
          (.bind 4 (.ctor { ciProdMk with key := kProdOptN } [.var 3, .var 1]) <|
           .bind 5 (.ctor { ciListNil with key := kListNatNil } []) <|
           .bind 6 (.ctor { ciListCons with key := kListNatCons } [.var 1, .var 5]) <|
           .bind 7 (.ctor { ciListCons with key := kListNatCons } [.var 0, .var 6]) <|
           .bind 8 (.prim .natAdd [.var 0, .var 1]) <|
           .bind 9 (.prim .natAdd [.var 1, .lit (.nat 1)]) <|
           .bind 10 (.ctor { ciProdMk with key := kProdNN } [.var 8, .var 9]) <|
           .bind 11 (.ctor { ciListNil with key := kListPairNil } []) <|
           .bind 12 (.ctor { ciListCons with key := kListPairCons } [.var 10, .var 11]) <|
           .bind 13 (.call 3 [.var 3]) <|
           .bind 14 (.call 1 [.var 7]) <|
           .bind 15 (.call 2 [.var 12]) <|
           .bind 16 (.proj 4 kProdOptN 0) <|
           .bind 17 (.proj 4 kProdOptN 1) <|
           .bind 18 (.proj 10 kProdNN 0) <|
           .jp 1 [25] false
             (.bind 26 (.call 4 [.var 25]) <|
              .ret (.var 25))
             (.case 16
               [ .mk kOptNatNone
                   (.bind 19 (.ctor { ciOptNone with key := kOptPairNone } []) <|
                    .jmp 1 [.var 19]),
                 .mk kOptNatSome
                   (.bind 20 (.proj 16 kOptNatSome 0) <|
                    .bind 21 (.prim .natAdd [.var 20, .var 14]) <|
                    .bind 22 (.prim .natAdd [.var 21, .var 15]) <|
                    .bind 27 (.prim .natAdd [.var 22, .var 13]) <|
                    .bind 23 (.prim .natAdd [.var 17, .var 18]) <|
                    .bind 24 (.ctor { ciProdMk with key := kProdNN } [.var 27, .var 23]) <|
                    .bind 28 (.ctor { ciOptSome with key := kOptPairSome } [.var 24]) <|
                    .jmp 1 [.var 28]) ]
               none))
          (.bind 2 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
           .case 2
             [ .mk kBoolTrue
                 (.bind 29 (.ctor { ciOptNone with key := kOptNatNone } []) <|
                  .jmp 0 [.var 29]),
               .mk kBoolFalse
                 (.bind 30 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
                  .bind 31 (.ctor { ciOptSome with key := kOptNatSome } [.var 30]) <|
                  .jmp 0 [.var 31]) ]
             none) },
    { origFun := 2, instId := 0, body :=
        .case 0
          [ .mk kListNatNil (.ret (.lit (.nat 0))),
            .mk kListNatCons
              (.bind 1 (.proj 0 kListNatCons 1) <|
               .bind 2 (.call 1 [.var 1]) <|
               .bind 3 (.prim .natAdd [.var 2, .lit (.nat 1)]) <|
               .ret (.var 3)) ]
          none },
    { origFun := 2, instId := 1, body :=
        .case 0
          [ .mk kListPairNil (.ret (.lit (.nat 0))),
            .mk kListPairCons
              (.bind 1 (.proj 0 kListPairCons 1) <|
               .bind 2 (.call 2 [.var 1]) <|
               .bind 3 (.prim .natAdd [.var 2, .lit (.nat 1)]) <|
               .ret (.var 3)) ]
          none },
    { origFun := 1, instId := 0, body :=
        .case 0
          [ .mk kOptNatNone (.ret (.lit (.nat 0))),
            .mk kOptNatSome (.ret (.lit (.nat 1))) ]
          none },
    { origFun := 1, instId := 1, body :=
        .case 0
          [ .mk kOptPairNone (.ret (.lit (.nat 0))),
            .mk kOptPairSome (.ret (.lit (.nat 1))) ]
          none }
  ]
  exports := [0]
}

#guard polyPlanCert.instMap == polyPlan.instMap
#guard polyPlanCert.exports == polyPlan.exports
#guard polyPlanCert.funs.length == polyPlan.funs.length

/-- Kernel-verified theorem: `polyPlanCert` passes `checkPolyPlan` on `polyContainerFir`. -/
theorem polyContainerFir_checkPolyPlan :
    checkPolyPlan polyContainerFir polyPlanCert = true := by
  decide

/-- Kernel-verified theorem: `specializeFir polyContainerFir polyPlanCert` succeeds with
`buildSpecializedProgram polyContainerFir polyPlanCert`. -/
theorem polyContainerFir_specializeFir :
    specializeFir polyContainerFir polyPlanCert =
      .ok (buildSpecializedProgram polyContainerFir polyPlanCert) :=
  (specializeFir_ok_iff polyContainerFir polyPlanCert _).mpr ⟨polyContainerFir_checkPolyPlan, rfl⟩

/-- Kernel-verified theorem: every successful run of the specialized `polyContainerFir`
erases to an exact run of the original polymorphic `polyContainerFir`. -/
theorem polyContainerFir_eval_backward {k : Nat} {ns : List Nat} {v' : Fir.Val}
    (hrun : Fir.run (buildSpecializedProgram polyContainerFir polyPlanCert) k 0
      (ns.map fun n => .lit (.nat n)) = .ok v') :
    Fir.run polyContainerFir k 0 (ns.map fun n => .lit (.nat n)) =
      .ok (erasePolyVal polyPlanCert.instMap v') :=
  specializeFir_export_backward polyContainerFir_specializeFir (i := 0) rfl
    (by decide : (buildSpecializedProgram polyContainerFir polyPlanCert).exports[0]? = some 0) hrun

/-- info: 'PolyContainerPure.polyContainerFir_checkPolyPlan' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms polyContainerFir_checkPolyPlan

/-- info: 'PolyContainerPure.polyContainerFir_specializeFir' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms polyContainerFir_specializeFir

/-- info: 'PolyContainerPure.polyContainerFir_eval_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms polyContainerFir_eval_backward

end PolyContainerPure
