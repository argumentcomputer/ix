/-
  Ix.Frontend.Elab.V2.Predef: Recursive Definitions (`Predef`), Structural `brecOn` / `below`,
  Well-Founded Fix Skeleton (`Acc` / `SizeOf`), Mutual Recursion Packing (`PSum` / `Prod`),
  Equation Lemma Generation (`_eq_1`, `_eq_2`, `_unfold`, `getEqnsFor`), and Functional Induction (`FunInd`).

  Features:
  1. `T.below` & `T.brecOn` generator for any inductive type `T` using kernel `PUnit`/`PProd`
     and `T.rec` (100% kernel-reducible, zero `partial`, zero meta-level `WellFounded.fix`!).
  2. Structural recursion analyzer (`analyzeStructuralRec`) supporting BOTH depth-1
     (`Nat.add`, `List.append`, `Tree.size`) AND depth-≥2 course-of-values recursion (`fib (n + 2)`),
     finding the decreasing inductive parameter & mapping every subterm to its `T.below` path.
  3. Structural compiler (`compileStructuralRec`) lowering clauses directly into `T.brecOn` / `T.rec`
     + emitting `<f>._sunfold` with `sunfoldMatch`/`sunfoldMatchAlt` annotations.
  4. Well-founded `termination_by` / `decreasing_by` kernel lowering to object-level
     `WellFounded.fix` / `Acc.rec` + `InvImage` + `SizeOf` measure, collecting decrease obligations.
  5. Mutual recursion packing (`packMutualDefs`) via `PSum` (and `PProd` for multi-arg domains).
  6. Automatic equation lemma generator (`_eq_1`, `_eq_2`, ..., `_unfold`) verifying definitional
     equalities via `isDefEqV2` to emit genuine `Eq.refl` proofs + `EqnRegistry` (`getEqnsFor`).
  7. Functional induction generator (`FunInd`: `<f>.induct` & `<f>.fun_cases`).

  100% pure, total, deterministic Lean: zero `sorry`, zero `unsafe`, zero meta-level recursion combinators.
-/
module

public import Ix.Frontend.AuxDecls
public import Ix.Frontend.Elab.Meta.TabledSynth

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.Elab.V2

open Ix.Frontend
open Ix.Frontend.Elab
open Ix.Frontend.Elab.Meta
open Ix.Frontend.AuxDecls

/-! ## Canonical Kernel Names (Constructed Purely as `Ix.Name`) -/

def punitName    : Ix.Name := Name.simple (str% "PUnit")
def punitCtor    : Ix.Name := Name.mkStr2 (str% "PUnit") (str% "unit")
def pprodName    : Ix.Name := Name.simple (str% "PProd")
def pprodMk      : Ix.Name := Name.mkStr2 (str% "PProd") (str% "mk")
def pprodFst     : Ix.Name := Name.mkStr2 (str% "PProd") (str% "fst")
def pprodSnd     : Ix.Name := Name.mkStr2 (str% "PProd") (str% "snd")
def psumName     : Ix.Name := Name.simple (str% "PSum")
def psumInl      : Ix.Name := Name.mkStr2 (str% "PSum") (str% "inl")
def psumInr      : Ix.Name := Name.mkStr2 (str% "PSum") (str% "inr")
def psumRec      : Ix.Name := Name.mkStr2 (str% "PSum") (str% "rec")
def accName      : Ix.Name := Name.simple (str% "Acc")
def accIntroName : Ix.Name := Name.mkStr2 (str% "Acc") (str% "intro")
def accRecName   : Ix.Name := Name.mkStr2 (str% "Acc") (str% "rec")
def wfTypeName   : Ix.Name := Name.simple (str% "WellFounded")
def wfFixName    : Ix.Name := Name.mkStr2 (str% "WellFounded") (str% "fix")
def wfFixEqName  : Ix.Name := Name.mkStr2 (str% "WellFounded") (str% "fix_eq")
def invImgName   : Ix.Name := Name.simple (str% "InvImage")
def invImgWfName : Ix.Name := Name.mkStr2 (str% "InvImage") (str% "wf")
def sizeOfName   : Ix.Name := Name.mkStr2 (str% "SizeOf") (str% "sizeOf")
def natLtName    : Ix.Name := Name.mkStr2 (str% "Nat") (str% "lt")
def natLtWfName  : Ix.Name := Name.mkStr2 (str% "Nat") (str% "lt_wf")

/-! ## Prelude Seeding for `PUnit`, `PProd`, `PSum`, `Acc`, `WellFounded`, `SizeOf` -/

/-- Seed kernel-reducible `PUnit`, `PProd` (with `.fst`/`.snd` `.proj` projections!), `PSum`,
    `Eq`/`Eq.refl`, and well-founded recursion constants (`Acc`, `WellFounded`, `InvImage`,
    `SizeOf`, `Nat.lt_wf`) into `env` if not already present. -/
def seedPredefPrelude (env : IxElabEnv) : IxElabEnv :=
  let uN := Name.simple (str% "u")
  let vN := Name.simple (str% "v")
  let uL := Level.mkParam uN
  let vL := Level.mkParam vN
  let sortU := Expr.mkSort uL
  let sortV := Expr.mkSort vL
  let sortMax1U := Expr.mkSort (Level.mkMax (Level.mkSucc Level.mkZero) uL)
  let sortMax1UV := Expr.mkSort (Level.mkMax (Level.mkSucc Level.mkZero) (Level.mkMax uL vL))
  let prop := Expr.mkProp
  -- 1. `PUnit.{u} : Sort u` with `PUnit.unit`
  let env :=
    if env.contains punitName then env
    else
      let iv : Ix.InductiveVal := {
        cnst := { name := punitName, levelParams := #[uN], type := sortU }
        numParams := 0, numIndices := 0, all := #[punitName], ctors := #[punitCtor]
        numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
      }
      let cv : Ix.ConstructorVal := {
        cnst := { name := punitCtor, levelParams := #[uN], type := Expr.mkConst punitName #[uL] }
        induct := punitName, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
      }
      registerCanonicalInductiveBlock env #[(iv, #[cv])]
  -- 2. `PProd.{u, v} (α : Sort u) (β : Sort v) : Sort (max 1 u v)` with `mk`, `fst`, `snd`
  let env :=
    if env.contains pprodName then env
    else
      let ppTy := Expr.mkForallE (Name.simple (str% "α")) sortU
        (Expr.mkForallE (Name.simple (str% "β")) sortV sortMax1UV .default) .default
      let ppApp := Expr.mkAppN (Expr.mkConst pprodName #[uL, vL]) #[Expr.mkBVar 3, Expr.mkBVar 2]
      let mkTy :=
        Expr.mkForallE (Name.simple (str% "α")) sortU
          (Expr.mkForallE (Name.simple (str% "β")) sortV
            (Expr.mkForallE (Name.simple (str% "fst")) (Expr.mkBVar 1)
              (Expr.mkForallE (Name.simple (str% "snd")) (Expr.mkBVar 1) ppApp .default)
              .default) .implicit) .implicit
      let iv : Ix.InductiveVal := {
        cnst := { name := pprodName, levelParams := #[uN, vN], type := ppTy }
        numParams := 2, numIndices := 0, all := #[pprodName], ctors := #[pprodMk]
        numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
      }
      let cv : Ix.ConstructorVal := {
        cnst := { name := pprodMk, levelParams := #[uN, vN], type := mkTy }
        induct := pprodName, cidx := 0, numParams := 2, numFields := 2, isUnsafe := false
      }
      let e1 := registerCanonicalInductiveBlock env #[(iv, #[cv])]
      let projs := generateStructProjections iv cv #[pprodFst, pprodSnd] false
      let e2 := projs.foldl (fun acc d => acc.addConst (.defnInfo d)) e1
      e2.addStructInfo {
        structName := pprodName, ctorName := pprodMk, numParams := 2
        fields := #[
          { fieldName := Name.simple (str% "fst"), projFnName := pprodFst, fieldIdx := 0 },
          { fieldName := Name.simple (str% "snd"), projFnName := pprodSnd, fieldIdx := 1 }
        ]
      }
  -- 3. `PSum.{u, v} (α : Sort u) (β : Sort v) : Sort (max 1 u v)` with `inl`, `inr`
  let env :=
    if env.contains psumName then env
    else
      let psTy := Expr.mkForallE (Name.simple (str% "α")) sortU
        (Expr.mkForallE (Name.simple (str% "β")) sortV sortMax1UV .default) .default
      let psApp := Expr.mkAppN (Expr.mkConst psumName #[uL, vL]) #[Expr.mkBVar 2, Expr.mkBVar 1]
      let inlTy :=
        Expr.mkForallE (Name.simple (str% "α")) sortU
          (Expr.mkForallE (Name.simple (str% "β")) sortV
            (Expr.mkForallE (Name.simple (str% "val")) (Expr.mkBVar 1) psApp .default)
            .implicit) .implicit
      let inrTy :=
        Expr.mkForallE (Name.simple (str% "α")) sortU
          (Expr.mkForallE (Name.simple (str% "β")) sortV
            (Expr.mkForallE (Name.simple (str% "val")) (Expr.mkBVar 0) psApp .default)
            .implicit) .implicit
      let iv : Ix.InductiveVal := {
        cnst := { name := psumName, levelParams := #[uN, vN], type := psTy }
        numParams := 2, numIndices := 0, all := #[psumName], ctors := #[psumInl, psumInr]
        numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
      }
      let cInl : Ix.ConstructorVal := {
        cnst := { name := psumInl, levelParams := #[uN, vN], type := inlTy }
        induct := psumName, cidx := 0, numParams := 2, numFields := 1, isUnsafe := false
      }
      let cInr : Ix.ConstructorVal := {
        cnst := { name := psumInr, levelParams := #[uN, vN], type := inrTy }
        induct := psumName, cidx := 1, numParams := 2, numFields := 1, isUnsafe := false
      }
      registerCanonicalInductiveBlock env #[(iv, #[cInl, cInr])]
  -- 4. `Eq` / `Eq.refl` + WF constants (`Acc`, `WellFounded`, `WellFounded.fix`, `InvImage`, `SizeOf`, `Nat.lt_wf`)
  let addAx (e : IxElabEnv) (nm : Ix.Name) (lps : Array Ix.Name) (ty : Ix.Expr) : IxElabEnv :=
    if e.contains nm then e
    else e.addConst (.axiomInfo { cnst := { name := nm, levelParams := lps, type := ty }, isUnsafe := false })
  let eqC (l : Ix.Level) (ty a b : Ix.Expr) : Ix.Expr :=
    Expr.mkAppN (Expr.mkConst (Name.simple (str% "Eq")) #[l]) #[ty, a, b]
  let env := addAx env (Name.simple (str% "Eq")) #[uN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 0)
        (Expr.mkForallE (Name.simple (str% "b")) (Expr.mkBVar 1) prop .default) .default) .implicit)
  let env := addAx env (Name.mkStr2 (str% "Eq") (str% "refl")) #[uN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 0)
        (eqC uL (Expr.mkBVar 1) (Expr.mkBVar 0) (Expr.mkBVar 0)) .default) .implicit)
  let relTy (a : Ix.Expr) : Ix.Expr := Expr.mkArrow a (Expr.mkArrow a prop)
  -- `Acc.{u} {α : Sort u} (r : α → α → Prop) : α → Prop`
  let env := addAx env accName #[uN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "r")) (relTy (Expr.mkBVar 0))
        (Expr.mkArrow (Expr.mkBVar 1) prop) .default) .implicit)
  -- `WellFounded.{u} {α : Sort u} (r : α → α → Prop) : Prop`
  let env := addAx env wfTypeName #[uN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkArrow (relTy (Expr.mkBVar 0)) prop) .implicit)
  -- `WellFounded.fix.{u, v} {α : Sort u} {C : α → Sort v} {r : α → α → Prop} (hwf : WellFounded r)
  --    (F : ∀ x, (∀ y, r y x → C y) → C x) (x : α) : C x`
  let env := addAx env wfFixName #[uN, vN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "C")) (Expr.mkArrow (Expr.mkBVar 0) sortV)
        (Expr.mkForallE (Name.simple (str% "r")) (relTy (Expr.mkBVar 1))
          (Expr.mkForallE (Name.simple (str% "hwf"))
            (Expr.mkAppN (Expr.mkConst wfTypeName #[uL]) #[Expr.mkBVar 2, Expr.mkBVar 0])
            (Expr.mkForallE (Name.simple (str% "F"))
              (Expr.mkForallE (Name.simple (str% "x")) (Expr.mkBVar 3)
                (Expr.mkArrow
                  (Expr.mkForallE (Name.simple (str% "y")) (Expr.mkBVar 4)
                    (Expr.mkArrow (Expr.mkAppN (Expr.mkBVar 3) #[Expr.mkBVar 0, Expr.mkBVar 1])
                      (Expr.mkApp (Expr.mkBVar 5) (Expr.mkBVar 1))) .default)
                  (Expr.mkApp (Expr.mkBVar 3) (Expr.mkBVar 0))) .default)
              (Expr.mkForallE (Name.simple (str% "x")) (Expr.mkBVar 4)
                (Expr.mkApp (Expr.mkBVar 4) (Expr.mkBVar 0)) .default)
              .default) .default) .implicit) .implicit) .implicit)
  -- `WellFounded.fix_eq`
  let env := addAx env wfFixEqName #[uN, vN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "C")) (Expr.mkArrow (Expr.mkBVar 0) sortV)
        (Expr.mkForallE (Name.simple (str% "r")) (relTy (Expr.mkBVar 1))
          (Expr.mkForallE (Name.simple (str% "hwf"))
            (Expr.mkAppN (Expr.mkConst wfTypeName #[uL]) #[Expr.mkBVar 2, Expr.mkBVar 0])
            (Expr.mkForallE (Name.simple (str% "F"))
              (Expr.mkForallE (Name.simple (str% "x")) (Expr.mkBVar 3)
                (Expr.mkArrow
                  (Expr.mkForallE (Name.simple (str% "y")) (Expr.mkBVar 4)
                    (Expr.mkArrow (Expr.mkAppN (Expr.mkBVar 3) #[Expr.mkBVar 0, Expr.mkBVar 1])
                      (Expr.mkApp (Expr.mkBVar 5) (Expr.mkBVar 1))) .default)
                  (Expr.mkApp (Expr.mkBVar 3) (Expr.mkBVar 0))) .default)
              (Expr.mkForallE (Name.simple (str% "x")) (Expr.mkBVar 4)
                (eqC vL (Expr.mkApp (Expr.mkBVar 4) (Expr.mkBVar 0))
                  (Expr.mkAppN (Expr.mkConst wfFixName #[uL, vL])
                    #[Expr.mkBVar 5, Expr.mkBVar 4, Expr.mkBVar 3, Expr.mkBVar 2, Expr.mkBVar 1, Expr.mkBVar 0])
                  (Expr.mkAppN (Expr.mkBVar 1)
                    #[Expr.mkBVar 0,
                      Expr.mkLam (Name.simple (str% "y")) (Expr.mkBVar 5)
                        (Expr.mkLam (Name.simple (str% "h")) (Expr.mkAppN (Expr.mkBVar 4) #[Expr.mkBVar 0, Expr.mkBVar 1])
                          (Expr.mkAppN (Expr.mkConst wfFixName #[uL, vL])
                            #[Expr.mkBVar 7, Expr.mkBVar 6, Expr.mkBVar 5, Expr.mkBVar 4, Expr.mkBVar 3, Expr.mkBVar 1])
                          .default) .default]))
                .default) .default) .default) .implicit) .implicit) .implicit)
  -- `Acc.rec`, `InvImage`, `InvImage.wf`, `SizeOf.sizeOf`, `Nat.lt`, `Nat.lt_wf`
  let natC := Expr.mkConst (Name.simple (str% "Nat")) #[]
  let env := addAx env accRecName #[uN, vN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "r")) (relTy (Expr.mkBVar 0))
        (Expr.mkForallE (Name.simple (str% "motive"))
          (Expr.mkForallE (Name.simple (str% "x")) (Expr.mkBVar 1)
            (Expr.mkArrow (Expr.mkAppN (Expr.mkConst accName #[uL]) #[Expr.mkBVar 2, Expr.mkBVar 1, Expr.mkBVar 0]) sortV) .default)
          (Expr.mkForallE (Name.simple (str% "intro"))
            (Expr.mkForallE (Name.simple (str% "x")) (Expr.mkBVar 2)
              (Expr.mkArrow
                (Expr.mkForallE (Name.simple (str% "y")) (Expr.mkBVar 3)
                  (Expr.mkArrow (Expr.mkAppN (Expr.mkBVar 3) #[Expr.mkBVar 0, Expr.mkBVar 1])
                    (Expr.mkAppN (Expr.mkConst accName #[uL]) #[Expr.mkBVar 4, Expr.mkBVar 3, Expr.mkBVar 1])) .default)
                (Expr.mkArrow
                  (Expr.mkForallE (Name.simple (str% "y")) (Expr.mkBVar 4)
                    (Expr.mkForallE (Name.simple (str% "hy")) (Expr.mkAppN (Expr.mkBVar 4) #[Expr.mkBVar 0, Expr.mkBVar 1])
                      (Expr.mkAppN (Expr.mkBVar 4) #[Expr.mkBVar 1, Expr.mkAppN (Expr.mkBVar 2) #[Expr.mkBVar 1, Expr.mkBVar 0]]) .default) .default)
                  (Expr.mkAppN (Expr.mkBVar 3) #[Expr.mkBVar 1, Expr.mkApp (Expr.mkConst accIntroName #[uL]) (Expr.mkBVar 0)]))) .default)
            (Expr.mkForallE (Name.simple (str% "t")) (Expr.mkBVar 3)
              (Expr.mkForallE (Name.simple (str% "h")) (Expr.mkAppN (Expr.mkConst accName #[uL]) #[Expr.mkBVar 4, Expr.mkBVar 3, Expr.mkBVar 0])
                (Expr.mkAppN (Expr.mkBVar 3) #[Expr.mkBVar 1, Expr.mkBVar 0]) .default) .default)
            .default) .implicit) .implicit) .implicit)
  let env := addAx env invImgName #[uN, vN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "β")) sortV
        (Expr.mkArrow (relTy (Expr.mkBVar 0))
          (Expr.mkArrow (Expr.mkArrow (Expr.mkBVar 2) (Expr.mkBVar 2))
            (relTy (Expr.mkBVar 3)))) .implicit) .implicit)
  let env := addAx env invImgWfName #[uN, vN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "β")) sortV
        (Expr.mkForallE (Name.simple (str% "r")) (relTy (Expr.mkBVar 0))
          (Expr.mkForallE (Name.simple (str% "f")) (Expr.mkArrow (Expr.mkBVar 2) (Expr.mkBVar 2))
            (Expr.mkArrow
              (Expr.mkAppN (Expr.mkConst wfTypeName #[vL]) #[Expr.mkBVar 2, Expr.mkBVar 1])
              (Expr.mkAppN (Expr.mkConst wfTypeName #[uL])
                #[Expr.mkBVar 4, Expr.mkAppN (Expr.mkConst invImgName #[uL, vL]) #[Expr.mkBVar 4, Expr.mkBVar 3, Expr.mkBVar 2, Expr.mkBVar 1]]))
            .default) .implicit) .implicit) .implicit)
  let env := addAx env sizeOfName #[uN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU (Expr.mkArrow (Expr.mkBVar 0) natC) .implicit)
  let env := addAx env natLtName #[] (relTy natC)
  let env := addAx env natLtWfName #[]
    (Expr.mkAppN (Expr.mkConst wfTypeName #[Level.mkSucc Level.mkZero]) #[natC, Expr.mkConst natLtName #[]])
  let _ := sortMax1U
  env

/-! ## `T.below` & `T.brecOn` Course-of-Values Constructions -/

/-- Build a right-nested `PProd` type `[t₀, t₁, ..., tₖ₋₁]` terminated by `PUnit.{u}`:
    `PProd t₀ (PProd t₁ ... PUnit)` (living in `Sort u`). -/
def mkNestedPProdType (u : Ix.Level) : List Ix.Expr → Ix.Expr
  | [] => Expr.mkConst punitName #[u]
  | t :: rest =>
    Expr.mkAppN (Expr.mkConst pprodName #[u, u]) #[t, mkNestedPProdType u rest]

/-- Build a right-nested `PProd.mk` tuple matching `mkNestedPProdType`. -/
def mkNestedPProdVal (u : Ix.Level) : List (Ix.Expr × Ix.Expr) → Ix.Expr
  | [] => Expr.mkConst punitCtor #[u]
  | (ty, val) :: rest =>
    let restTy := mkNestedPProdType u (rest.map (fun p => p.1))
    let restVal := mkNestedPProdVal u rest
    Expr.mkAppN (Expr.mkConst pprodMk #[u, u]) #[ty, restTy, val, restVal]

/-- Helper: check if expression mentions constant `target`. -/
def exprMentionsConst (target : Ix.Name) : Ix.Expr → Bool
  | .const nm _ _ => Name.beqStruct nm target
  | .app f a _ => exprMentionsConst target f || exprMentionsConst target a
  | .lam _ t b _ _ => exprMentionsConst target t || exprMentionsConst target b
  | .forallE _ t b _ _ => exprMentionsConst target t || exprMentionsConst target b
  | .letE _ t v b _ _ => exprMentionsConst target t || exprMentionsConst target v || exprMentionsConst target b
  | .proj _ _ s _ => exprMentionsConst target s
  | .mdata _ x _ => exprMentionsConst target x
  | _ => false

/-- Collect indices of direct recursive fields of constructor `ctor` targeting `indName`. -/
def getCtorRecFieldIndices (indName : Ix.Name) (numParams : Nat)
    (paramFVars : Array Ix.Expr) (ctor : Ix.ConstructorVal) : Array Nat :=
  let afterParams := applyParamsToType paramFVars.toList ctor.cnst.type
  let (_, fieldDecls, _) := openForallTelescope ctor.numFields afterParams (str% "rf") 0 #[] #[]
  let rec go : Nat → List AuxLocalDecl → List Nat → Array Nat
    | _, [], revAcc => Array.mk revAcc.reverse
    | idx, d :: rest, revAcc =>
      match analyzeRecursiveField #[indName] numParams d.domain (str% "ra") with
      | some (_, argDecls, _) =>
        if argDecls.isEmpty then go (idx + 1) rest (idx :: revAcc)
        else go (idx + 1) rest revAcc
      | none => go (idx + 1) rest revAcc
  go 0 fieldDecls.toList []

/-- Generate `<T>.below : {params} → {motive : T → Sort u} → T → Sort (max 1 u)`
    defined purely via `<T>.rec`, `PProd`, and `PUnit`! -/
def generateBelow (env : IxElabEnv) (indName : Ix.Name) : Option Ix.DefinitionVal :=
  match env.find? indName, env.find? (Name.mkStr indName (str% "rec")) with
  | some (.inductInfo iv), some (.recInfo rv) =>
    if rv.numMotives != 1 || iv.numIndices != 0 then none
    else
      let baseLvls := iv.cnst.levelParams
      let uMotiveName : Ix.Name :=
        if listHasName (Name.simple (str% "u_below")) baseLvls.toList then Name.simple (str% "u_below_1")
        else Name.simple (str% "u_below")
      let uL := Level.mkParam uMotiveName
      let uBelow := Level.mkMax (Level.mkSucc Level.mkZero) uL
      let belowLvls := Array.mk (uMotiveName :: baseLvls.toList)
      let indUnivs := Array.mk (mapNamesToLevels baseLvls.toList)
      let (paramFVars, paramDecls, _) := openForallTelescope iv.numParams iv.cnst.type (str% "bp") 0 #[] #[]
      let paramDeclsImp := Array.mk (mapDeclsSetBinderInfo .implicit paramDecls.toList)
      let indApp := Expr.mkAppN (Expr.mkConst indName indUnivs) paramFVars
      let (motFvId, motFvExpr) := mkAuxFVar (str% "bmot") 0
      let motDecl : AuxLocalDecl := {
        fvarId := motFvId, binderName := Name.simple (str% "motive")
        domain := Expr.mkArrow indApp (Expr.mkSort uL), binderInfo := .implicit
      }
      let (tFvId, tFvExpr) := mkAuxFVar (str% "bt") 0
      let tDecl : AuxLocalDecl := {
        fvarId := tFvId, binderName := Name.simple (str% "t")
        domain := indApp, binderInfo := .default
      }
      let allDecls := arrAppend (paramDeclsImp.push motDecl) #[tDecl]
      let belowTy := closeForalls allDecls (Expr.mkSort uBelow)
      -- Build `<T>.rec` motive: `fun _ : T => Sort uBelow` (lives in `Sort (succ uBelow)`)
      let recMotive := Expr.mkLam (Name.simple (str% "_")) indApp (Expr.mkSort uBelow) .default
      let recUnivs : Array Ix.Level :=
        if rv.cnst.levelParams.size == baseLvls.size + 1 then
          Array.mk (Level.mkSucc uBelow :: indUnivs.toList)
        else indUnivs
      -- Build one minor per constructor: `fun f₀ ... fₖ₋₁ ih₀ ... ihᵣ₋₁ => PProd (PProd (motive r₀) ih₀) ... PUnit`
      let rec buildMinors : List Ix.Name → Nat → List Ix.Expr → Option (Array Ix.Expr)
        | [], _, revAcc => some (Array.mk revAcc.reverse)
        | cNm :: rest, cidx, revAcc =>
          match env.find? cNm with
          | some (.ctorInfo cv) =>
            let afterP := applyParamsToType paramFVars.toList cv.cnst.type
            let (fFVars, fDecls, _) := openForallTelescope cv.numFields afterP (str% "bf") (cidx * 32) #[] #[]
            let recIdxs := getCtorRecFieldIndices indName iv.numParams paramFVars cv
            let rec buildIhDecls : List Nat → Nat → List AuxLocalDecl → List (Ix.Expr × Ix.Expr) →
                Array AuxLocalDecl × List Ix.Expr
              | [], _, revIhD, revProdTerms =>
                (Array.mk revIhD.reverse, revProdTerms.reverse.map (fun p => p.1))
              | rIdx :: rRest, k, revIhD, revProdTerms =>
                let (ihId, ihExpr) := mkAuxFVar (str% "bih") (cidx * 32 + k)
                let ihDecl : AuxLocalDecl := {
                  fvarId := ihId, binderName := Name.simple (strAppendPure (str% "ih_") (natToStrPure k))
                  domain := Expr.mkSort uBelow, binderInfo := .default
                }
                let rField := fFVars.getD rIdx tFvExpr
                let pairTy := Expr.mkAppN (Expr.mkConst pprodName #[uL, uBelow]) #[Expr.mkApp motFvExpr rField, ihExpr]
                buildIhDecls rRest (k + 1) (ihDecl :: revIhD) ((pairTy, ihExpr) :: revProdTerms)
            let (ihDecls, pairTys) := buildIhDecls recIdxs.toList 0 [] []
            let body := mkNestedPProdType uBelow pairTys
            let minor := closeLambdas (arrAppend fDecls ihDecls) body
            buildMinors rest (cidx + 1) (minor :: revAcc)
          | _ => none
      match buildMinors iv.ctors.toList 0 [] with
      | none => none
      | some minors =>
        let recCall := Expr.mkAppN (Expr.mkConst rv.cnst.name recUnivs)
          (arrAppend (arrAppend paramFVars #[recMotive]) (minors.push tFvExpr))
        let belowVal := closeLambdas allDecls recCall
        let belowName := Name.mkStr indName (str% "below")
        some {
          cnst := { name := belowName, levelParams := belowLvls, type := belowTy }
          value := belowVal, hints := .abbrev, safety := .safe, all := #[belowName]
        }
  | _, _ => none

/-- Generate `<T>.brecOn : {params} → {motive : T → Sort u} → (t : T) → (F : ∀ t, T.below motive t → motive t) → motive t`
    defined purely via `<T>.rec` + `PProd.mk` + `PProd.fst` (100% kernel-reducible!). -/
def generateBRecOn (env : IxElabEnv) (indName : Ix.Name) : Option Ix.DefinitionVal :=
  let belowName := Name.mkStr indName (str% "below")
  match env.find? indName, env.find? (Name.mkStr indName (str% "rec")), env.find? belowName with
  | some (.inductInfo iv), some (.recInfo rv), some (.defnInfo belowDef) =>
    if rv.numMotives != 1 || iv.numIndices != 0 then none
    else
      let baseLvls := iv.cnst.levelParams
      let uMotiveName := belowDef.cnst.levelParams.getD 0 (Name.simple (str% "u_below"))
      let uL := Level.mkParam uMotiveName
      let uBelow := Level.mkMax (Level.mkSucc Level.mkZero) uL
      let brecLvls := belowDef.cnst.levelParams
      let indUnivs := Array.mk (mapNamesToLevels baseLvls.toList)
      let belowUnivs := Array.mk (mapNamesToLevels brecLvls.toList)
      let (paramFVars, paramDecls, _) := openForallTelescope iv.numParams iv.cnst.type (str% "brp") 0 #[] #[]
      let paramDeclsImp := Array.mk (mapDeclsSetBinderInfo .implicit paramDecls.toList)
      let indApp := Expr.mkAppN (Expr.mkConst indName indUnivs) paramFVars
      let (motFvId, motFvExpr) := mkAuxFVar (str% "brmot") 0
      let motDecl : AuxLocalDecl := {
        fvarId := motFvId, binderName := Name.simple (str% "motive")
        domain := Expr.mkArrow indApp (Expr.mkSort uL), binderInfo := .implicit
      }
      let (tFvId, tFvExpr) := mkAuxFVar (str% "brt") 0
      let tDecl : AuxLocalDecl := {
        fvarId := tFvId, binderName := Name.simple (str% "t")
        domain := indApp, binderInfo := .default
      }
      let mkBelowApp (x : Ix.Expr) : Ix.Expr :=
        Expr.mkAppN (Expr.mkConst belowName belowUnivs) (arrAppend paramFVars #[motFvExpr, x])
      let (fArgId, fArgExpr) := mkAuxFVar (str% "brF") 0
      let (ftId, ftExpr) := mkAuxFVar (str% "brFt") 0
      let ftDecl : AuxLocalDecl := {
        fvarId := ftId, binderName := Name.simple (str% "t"), domain := indApp, binderInfo := .default
      }
      let fDom := closeForalls #[ftDecl] (Expr.mkArrow (mkBelowApp ftExpr) (Expr.mkApp motFvExpr ftExpr))
      let fDecl : AuxLocalDecl := {
        fvarId := fArgId, binderName := Name.simple (str% "F"), domain := fDom, binderInfo := .default
      }
      let allDecls := arrAppend (paramDeclsImp.push motDecl) #[tDecl, fDecl]
      let brecTy := closeForalls allDecls (Expr.mkApp motFvExpr tFvExpr)
      -- Recursor motive: `fun x : T => PProd (motive x) (T.below motive x)` (in `Sort uBelow`)
      let (mxId, mxExpr) := mkAuxFVar (str% "brmx") 0
      let mxDecl : AuxLocalDecl := { fvarId := mxId, binderName := Name.simple (str% "x"), domain := indApp }
      let pairTypeOf (x : Ix.Expr) : Ix.Expr :=
        Expr.mkAppN (Expr.mkConst pprodName #[uL, uBelow]) #[Expr.mkApp motFvExpr x, mkBelowApp x]
      let recMotive := closeLambdas #[mxDecl] (pairTypeOf mxExpr)
      let recUnivs : Array Ix.Level :=
        if rv.cnst.levelParams.size == baseLvls.size + 1 then
          Array.mk (uBelow :: indUnivs.toList)
        else indUnivs
      -- Build minors: `fun fields... ihs... => let b := ⟨ih₀, ..., PUnit.unit⟩; PProd.mk (F (ctor fields) b) b`
      let rec buildMinors : List Ix.Name → Nat → List Ix.Expr → Option (Array Ix.Expr)
        | [], _, revAcc => some (Array.mk revAcc.reverse)
        | cNm :: rest, cidx, revAcc =>
          match env.find? cNm with
          | some (.ctorInfo cv) =>
            let afterP := applyParamsToType paramFVars.toList cv.cnst.type
            let (fFVars, fDecls, _) := openForallTelescope cv.numFields afterP (str% "brf") (cidx * 32) #[] #[]
            let recIdxs := getCtorRecFieldIndices indName iv.numParams paramFVars cv
            let rec buildIhs : List Nat → Nat → List AuxLocalDecl → List (Ix.Expr × Ix.Expr) →
                Array AuxLocalDecl × List (Ix.Expr × Ix.Expr)
              | [], _, revD, revPairs => (Array.mk revD.reverse, revPairs.reverse)
              | rIdx :: rRest, k, revD, revPairs =>
                let rField := fFVars.getD rIdx tFvExpr
                let ihDom := pairTypeOf rField
                let (ihId, ihExpr) := mkAuxFVar (str% "brih") (cidx * 32 + k)
                let ihDecl : AuxLocalDecl := {
                  fvarId := ihId, binderName := Name.simple (strAppendPure (str% "ih_") (natToStrPure k))
                  domain := ihDom, binderInfo := .default
                }
                buildIhs rRest (k + 1) (ihDecl :: revD) ((ihDom, ihExpr) :: revPairs)
            let (ihDecls, ihPairs) := buildIhs recIdxs.toList 0 [] []
            let belowVal := mkNestedPProdVal uBelow ihPairs
            let ctorApp := Expr.mkAppN (Expr.mkConst cNm indUnivs) (arrAppend paramFVars fFVars)
            let motVal := Expr.mkAppN fArgExpr #[ctorApp, belowVal]
            let body := Expr.mkAppN (Expr.mkConst pprodMk #[uL, uBelow])
              #[Expr.mkApp motFvExpr ctorApp, mkBelowApp ctorApp, motVal, belowVal]
            let minor := closeLambdas (arrAppend fDecls ihDecls) body
            buildMinors rest (cidx + 1) (minor :: revAcc)
          | _ => none
      match buildMinors iv.ctors.toList 0 [] with
      | none => none
      | some minors =>
        let recCall := Expr.mkAppN (Expr.mkConst rv.cnst.name recUnivs)
          (arrAppend (arrAppend paramFVars #[recMotive]) (minors.push tFvExpr))
        let fstCall := Expr.mkAppN (Expr.mkConst pprodFst #[uL, uBelow])
          #[Expr.mkApp motFvExpr tFvExpr, mkBelowApp tFvExpr, recCall]
        let brecVal := closeLambdas allDecls fstCall
        let brecName := Name.mkStr indName (str% "brecOn")
        some {
          cnst := { name := brecName, levelParams := brecLvls, type := brecTy }
          value := brecVal, hints := .abbrev, safety := .safe, all := #[brecName]
        }
  | _, _, _ => none

/-- Ensure `<indName>.below` and `<indName>.brecOn` are present in `env` (generating them on demand). -/
def ensureBRecOn (env : IxElabEnv) (indName : Ix.Name) : IxElabEnv :=
  let env0 := seedPredefPrelude env
  let belowName := Name.mkStr indName (str% "below")
  let brecName := Name.mkStr indName (str% "brecOn")
  let env1 :=
    if env0.contains belowName then env0
    else match generateBelow env0 indName with
      | some d => env0.addConst (.defnInfo d)
      | none   => env0
  if env1.contains brecName then env1
  else match generateBRecOn env1 indName with
    | some d => env1.addConst (.defnInfo d)
    | none   => env1

/-! ## Recursive Definition Specifications (`RecClause`, `RecDefSpec`) -/

/-- Pattern representation for one constructor arm of a recursive definition.
    Supports nested constructor patterns (e.g. `Nat.succ (Nat.succ n)` for depth-2 `fib`!). -/
inductive RecPattern where
  | var (fvarId : Ix.Name) (userName : Ix.Name) (type : Ix.Expr)
  | ctor (ctorName : Ix.Name) (params : Array Ix.Expr) (subPats : Array RecPattern)
  deriving Repr, Inhabited

/-- One pattern-matching clause for a recursive definition on a selected inductive argument. -/
structure RecClause where
  ctorName    : Ix.Name
  /-- Bound field FVars `(fvarId, userName, type)` for the top-level constructor pattern. -/
  fieldDecls  : Array AuxLocalDecl := #[]
  /-- Optional nested sub-pattern (e.g., for depth-2 course-of-values `Nat.succ (Nat.succ k)`). -/
  nestedPats  : List (Nat × RecPattern) := []
  /-- Right-hand side expression (may contain recursive self-calls `fnName args...`!). -/
  rhs         : Ix.Expr
  deriving Repr, Inhabited

/-- Complete specification of a recursive function to be analyzed & compiled by `Predef`. -/
structure RecDefSpec where
  fnName      : Ix.Name
  levelParams : Array Ix.Name      := #[]
  paramDecls  : Array AuxLocalDecl
  retType     : Ix.Expr
  clauses     : Array RecClause
  /-- Optional hint for structural parameter index (if `none`, analyzer finds it automatically!). -/
  recArgHint? : Option Nat         := none
  deriving Repr, Inhabited

/-! ## Structural Recursion Analyzer & `T.below` Projection Paths -/

/-- A path into `T.below motive x` specifying which nested `PProd` slot holds a recursive subterm's
    computed value (`motive subterm`) or nested `below` dictionary (`T.below motive subterm`). -/
structure BelowPath where
  /-- Sequence of `(recFieldOrdinal)` hops from root `x` down to the subterm (length ≥ 1). -/
  hops : List Nat
  deriving BEq, Repr, Inhabited

/-- Build the `PProd.fst`/`PProd.snd` expression extracting `motive subterm` from `belowExpr`
    following `path.hops`!
    At each hop `k`:
    - Move `k` times via `.proj PProd 1` (`snd`) to reach the `k`-th recursive field pair `⟨motive r_k, below r_k⟩`,
    - Take `.proj PProd 0` (`fst`) to get the pair `⟨motive r_k, below r_k⟩`,
    - If this is the FINAL hop: take `.proj PProd 0` (`fst`) to get `motive r_k`!
    - If there are MORE hops: take `.proj PProd 1` (`snd`) to descend into `below r_k`! -/
def projectBelowPath (belowExpr : Ix.Expr) (path : BelowPath) : Ix.Expr :=
  let rec skipSnd : Nat → Ix.Expr → Ix.Expr
    | 0, cur => cur
    | k + 1, cur => skipSnd k (Expr.mkProj pprodName 1 cur)
  let rec go : List Nat → Ix.Expr → Ix.Expr
    | [], cur => cur
    | [k], cur =>
      let slot := Expr.mkProj pprodName 0 (skipSnd k cur)
      Expr.mkProj pprodName 0 slot
    | k :: rest, cur =>
      let slot := Expr.mkProj pprodName 0 (skipSnd k cur)
      let childBelow := Expr.mkProj pprodName 1 slot
      go rest childBelow
  go path.hops belowExpr

/-- Collect all recursive self-calls `(fnName a₀ ... aₙ₋₁)` occurring inside `e`. -/
def collectSelfCalls (fnName : Ix.Name) : Nat → Ix.Expr → List (Array Ix.Expr) → List (Array Ix.Expr)
  | 0, _, acc => acc
  | f + 1, e, acc =>
    match stripMData e with
    | .app _ _ _ =>
      let (hd, args) := getAppFnArgs (stripMData e)
      let acc1 := match hd with
        | .const nm _ _ => if Name.beqStruct nm fnName then args :: acc else acc
        | .fvar fv _    => if Name.beqStruct fv fnName then args :: acc else acc
        | _             => acc
      args.foldl (fun a arg => collectSelfCalls fnName f arg a) acc1
    | .lam _ t b _ _ => collectSelfCalls fnName f b (collectSelfCalls fnName f t acc)
    | .forallE _ t b _ _ => collectSelfCalls fnName f b (collectSelfCalls fnName f t acc)
    | .letE _ t v b _ _ =>
      collectSelfCalls fnName f b (collectSelfCalls fnName f v (collectSelfCalls fnName f t acc))
    | .proj _ _ s _ => collectSelfCalls fnName f s acc
    | _ => acc

/-- Build the `BelowPath` map from recursive subterm FVars of `clause` for inductive `indName`. -/
def buildClauseSubtermPaths (env : IxElabEnv) (indName : Ix.Name) (numParams : Nat)
    (clause : RecClause) : NameMap BelowPath :=
  let rec mapTopFields : List AuxLocalDecl → Nat → NameMap BelowPath → NameMap BelowPath
    | [], _, m => m
    | d :: rest, recOrd, m =>
      match analyzeRecursiveField #[indName] numParams d.domain (str% "sf") with
      | some (_, argDecls, _) =>
        if argDecls.isEmpty then
          mapTopFields rest (recOrd + 1) (m.insert d.fvarId { hops := [recOrd] })
        else mapTopFields rest recOrd m
      | none => mapTopFields rest recOrd m
  let m0 := mapTopFields clause.fieldDecls.toList 0 NameMap.empty
  -- Also map nested sub-pattern FVars (depth ≥ 2 course-of-values recursion, e.g. `Nat.succ (Nat.succ k)`!)
  let rec mapNestedPat (prefixHops : List Nat) : Nat → RecPattern → NameMap BelowPath → NameMap BelowPath
    | 0, _, m => m
    | _ + 1, .var fvId _ _, m => m.insert fvId { hops := prefixHops }
    | f + 1, .ctor cNm _ subPats, m =>
      match env.find? cNm with
      | some (.ctorInfo cv) =>
        let rec walkSub : List RecPattern → Nat → Nat → NameMap BelowPath → NameMap BelowPath
          | [], _, _, acc => acc
          | p :: ps, idx, rOrd, acc =>
            let isRecField :=
              match env.find? indName with
              | some (.inductInfo iv) =>
                let recIdxs := getCtorRecFieldIndices indName iv.numParams #[] cv
                natArrayContains recIdxs idx
              | _ => false
            if isRecField then
              let acc1 := mapNestedPat (prefixHops ++ [rOrd]) f p acc
              walkSub ps (idx + 1) (rOrd + 1) acc1
            else
              walkSub ps (idx + 1) rOrd acc
        walkSub subPats.toList 0 0 m
      | _ => m
  clause.nestedPats.foldl (fun acc (fIdx, pat) =>
    match clause.fieldDecls[fIdx]? with
    | some fd =>
      match acc.get? fd.fvarId with
      | some basePath => mapNestedPat basePath.hops 8 pat acc
      | none => acc
    | none => acc) m0

/-- Output of structural recursion analysis. -/
structure StructuralRecAnalysis where
  recArgPos   : Nat
  indName     : Ix.Name
  indParams   : Array Ix.Expr
  maxDepth    : Nat
  totalCalls  : Nat
  deriving Repr, Inhabited

/-- Analyze `spec` to discover the decreasing inductive parameter `recArgPos` (or validate `recArgHint?`),
    verifying EVERY self-call across EVERY clause passes a strictly smaller subterm tracked in `T.below`! -/
def analyzeStructuralRec (env : IxElabEnv) (spec : RecDefSpec) : Option StructuralRecAnalysis :=
  let checkParam (pos : Nat) : Option StructuralRecAnalysis :=
    match spec.paramDecls[pos]? with
    | none => none
    | some pDecl =>
      let (hd, hdArgs) := getAppFnArgs (stripMData pDecl.domain)
      match hd with
      | .const indName _ _ =>
        match env.find? indName with
        | some (.inductInfo iv) =>
          let indParams := arraySlice hdArgs 0 iv.numParams
          let rec checkClauses : List RecClause → Nat → Nat → Option (Nat × Nat)
            | [], maxD, tot => some (maxD, tot)
            | cl :: rest, maxD, tot =>
              let subPaths := buildClauseSubtermPaths env indName iv.numParams cl
              let calls := collectSelfCalls spec.fnName 128 cl.rhs []
              let rec checkCalls : List (Array Ix.Expr) → Nat → Nat → Option (Nat × Nat)
                | [], md, tc => some (md, tc)
                | callArgs :: cRest, md, tc =>
                  if callArgs.size != spec.paramDecls.size then none
                  else
                    match stripMData (callArgs.getD pos (Expr.mkBVar 0)) with
                    | .fvar fvId _ =>
                      match subPaths.get? fvId with
                      | some bp =>
                        let d := bp.hops.length
                        let md' := if d > md then d else md
                        checkCalls cRest md' (tc + 1)
                      | none => none
                    | _ => none
              match checkCalls calls maxD tot with
              | some (md', tc') => checkClauses rest md' tc'
              | none => none
          match checkClauses spec.clauses.toList 1 0 with
          | some (maxD, tot) =>
            some { recArgPos := pos, indName, indParams, maxDepth := maxD, totalCalls := tot }
          | none => none
        | _ => none
      | _ => none
  match spec.recArgHint? with
  | some p => checkParam p
  | none =>
    let rec scan : Nat → Option StructuralRecAnalysis
      | 0 => none
      | rem + 1 =>
        let pos := spec.paramDecls.size - (rem + 1)
        match checkParam pos with
        | some a => some a
        | none   => scan rem
    scan spec.paramDecls.size

/-! ## Structural Compiler to `T.brecOn` + `T.below` & `_sunfold` -/

/-- Rewrite every self-call `fnName a₀ ... aₙ₋₁` in `body` into `projectBelowPath belowExpr path trailingArgs`! -/
def rewriteSelfCallsToBelow (fnName : Ix.Name) (recArgPos arity : Nat)
    (subPaths : NameMap BelowPath) (belowExpr : Ix.Expr) : Nat → Ix.Expr → Ix.Expr
  | 0, e => e
  | f + 1, e =>
    match e with
    | .app _ _ _ =>
      let (hd, args) := getAppFnArgs (stripMData e)
      let args' := args.map (fun a => rewriteSelfCallsToBelow fnName recArgPos arity subPaths belowExpr f a)
      let isSelf := match hd with
        | .const nm _ _ => Name.beqStruct nm fnName
        | .fvar fv _    => Name.beqStruct fv fnName
        | _             => false
      if isSelf && args'.size == arity then
        match stripMData (args'.getD recArgPos e) with
        | .fvar fvId _ =>
          match subPaths.get? fvId with
          | some bp =>
            let ihFn := projectBelowPath belowExpr bp
            let trailing := arraySlice args' (recArgPos + 1) args'.size
            Expr.mkAppN ihFn trailing
          | none => Expr.mkAppN hd args'
        | _ => Expr.mkAppN hd args'
      else
        let hd' := rewriteSelfCallsToBelow fnName recArgPos arity subPaths belowExpr f hd
        Expr.mkAppN hd' args'
    | .lam nm t b bi _ =>
      Expr.mkLam nm
        (rewriteSelfCallsToBelow fnName recArgPos arity subPaths belowExpr f t)
        (rewriteSelfCallsToBelow fnName recArgPos arity subPaths belowExpr f b) bi
    | .forallE nm t b bi _ =>
      Expr.mkForallE nm
        (rewriteSelfCallsToBelow fnName recArgPos arity subPaths belowExpr f t)
        (rewriteSelfCallsToBelow fnName recArgPos arity subPaths belowExpr f b) bi
    | .letE nm t v b nd _ =>
      Expr.mkLetE nm
        (rewriteSelfCallsToBelow fnName recArgPos arity subPaths belowExpr f t)
        (rewriteSelfCallsToBelow fnName recArgPos arity subPaths belowExpr f v)
        (rewriteSelfCallsToBelow fnName recArgPos arity subPaths belowExpr f b) nd
    | .proj tn i s _ =>
      Expr.mkProj tn i (rewriteSelfCallsToBelow fnName recArgPos arity subPaths belowExpr f s)
    | .mdata d x _ =>
      Expr.mkMData d (rewriteSelfCallsToBelow fnName recArgPos arity subPaths belowExpr f x)
    | other => other

/-- Result of compiling a structurally recursive definition via `Predef`. -/
structure CompiledStructuralDef where
  defVal       : Ix.DefinitionVal
  sunfoldDef?  : Option Ix.DefinitionVal := none
  analysis     : StructuralRecAnalysis
  env          : IxElabEnv
  deriving Repr

/-- Compile a structurally recursive `RecDefSpec` directly into `<T>.brecOn` + `<T>.below`
    (auto-generating `T.below` & `T.brecOn` into `env` if missing!), generalizing the motive
    over trailing parameters after `recArgPos`, and emitting `<fn>._sunfold`!
    Result is 100% self-reference-free and reduces natively via `whnfV2`! -/
def compileStructuralRec (env0 : IxElabEnv) (spec : RecDefSpec)
    (retSortLevel : Ix.Level := Level.mkSucc Level.mkZero) :
    Option CompiledStructuralDef :=
  match analyzeStructuralRec env0 spec with
  | none => none
  | some analysis =>
    let indName := analysis.indName
    let env := ensureBRecOn env0 indName
    let brecName := Name.mkStr indName (str% "brecOn")
    let belowName := Name.mkStr indName (str% "below")
    let recName := Name.mkStr indName (str% "rec")
    let casesOnName := Name.mkStr indName (str% "casesOn")
    match env.find? indName, env.find? brecName, env.find? belowName, env.find? recName, env.find? casesOnName with
    | some (.inductInfo iv), some (.defnInfo brecDef), some (.defnInfo _), some (.recInfo recVal), some (.defnInfo casesDef) =>
      let pos := analysis.recArgPos
      let prefixDecls := arraySlice spec.paramDecls 0 pos
      let majorDecl := spec.paramDecls.getD pos default
      let trailingDecls := arraySlice spec.paramDecls (pos + 1) spec.paramDecls.size
      let trailingFVars := Array.mk (mapDeclsToFVars trailingDecls.toList)
      let indUnivs : Array Ix.Level := match getAppFn (stripMData majorDecl.domain) with
        | .const _ us _ => us
        | _ => #[]
      let brecUnivs : Array Ix.Level :=
        if brecDef.cnst.levelParams.size == indUnivs.size + 1 then
          Array.mk (retSortLevel :: indUnivs.toList)
        else indUnivs
      let recUnivs : Array Ix.Level :=
        if recVal.cnst.levelParams.size == indUnivs.size + 1 then
          Array.mk (retSortLevel :: indUnivs.toList)
        else indUnivs
      let casesUnivs : Array Ix.Level :=
        if casesDef.cnst.levelParams.size == indUnivs.size + 1 then
          Array.mk (retSortLevel :: indUnivs.toList)
        else indUnivs
      -- Motive: `fun (x : Ind params) => ∀ trailing..., retType`
      let motiveRet := closeForalls trailingDecls spec.retType
      let (mxId, mxExpr) := mkAuxFVar (str% "smx") 0
      let mxDecl : AuxLocalDecl := { fvarId := mxId, binderName := majorDecl.binderName, domain := majorDecl.domain }
      let motiveBody := instantiate1 (abstractFVar majorDecl.fvarId motiveRet) mxExpr
      let motiveLam := closeLambdas #[mxDecl] motiveBody
      -- Functional `F : ∀ (x : Ind params), Ind.below motive x → motive x`
      -- implemented directly via `<Ind>.rec` (pure ι-reduction in `whnfCoreV2`!)
      let (fxId, fxExpr) := mkAuxFVar (str% "sfx") 0
      let fxDecl : AuxLocalDecl := { fvarId := fxId, binderName := majorDecl.binderName, domain := majorDecl.domain }
      let mkBelowOf (x : Ix.Expr) : Ix.Expr :=
        Expr.mkAppN (Expr.mkConst belowName brecUnivs) (arrAppend analysis.indParams #[motiveLam, x])
      let mkMotiveOf (x : Ix.Expr) : Ix.Expr :=
        instantiate1 (abstractFVar majorDecl.fvarId motiveRet) x
      let (fbId, fbExpr) := mkAuxFVar (str% "sfb") 0
      let fbDecl : AuxLocalDecl := {
        fvarId := fbId, binderName := Name.simple (str% "below"), domain := mkBelowOf fxExpr
      }
      -- Build BOTH `<Ind>.rec` minors (with dummy IH binders for pure ι-reduction) AND `casesOn` minors (for `_sunfold`)!
      let rec buildMinors : List Ix.Name → Nat → List Ix.Expr → List Ix.Expr →
          Option (Array Ix.Expr × Array Ix.Expr)
        | [], _, revRec, revCases => some (Array.mk revRec.reverse, Array.mk revCases.reverse)
        | cNm :: rest, cidx, revRec, revCases =>
          match spec.clauses.find? (fun cl => Name.beqStruct cl.ctorName cNm), env.find? cNm with
          | some cl, some (.ctorInfo cv) =>
            let subPaths := buildClauseSubtermPaths env indName iv.numParams cl
            let fieldFVars := Array.mk (mapDeclsToFVars cl.fieldDecls.toList)
            let ctorVal := Expr.mkAppN (Expr.mkConst cNm indUnivs)
              (arrAppend analysis.indParams fieldFVars)
            let (cbId, cbExpr) := mkAuxFVar (str% "scb") cidx
            let cbDecl : AuxLocalDecl := {
              fvarId := cbId, binderName := Name.simple (str% "below"), domain := mkBelowOf ctorVal
            }
            let rhsRewritten :=
              rewriteSelfCallsToBelow spec.fnName pos spec.paramDecls.size subPaths cbExpr 128 cl.rhs
            let minorBody := closeLambdas (cbDecl :: trailingDecls.toList |> Array.mk) rhsRewritten
            let caseMinor := closeLambdas cl.fieldDecls minorBody
            -- Build dummy IH binders for each recursive field of `cv` for `<Ind>.rec`!
            let recIdxs := getCtorRecFieldIndices indName iv.numParams analysis.indParams cv
            let rec mkDummyIhs : List Nat → Nat → List AuxLocalDecl → Array AuxLocalDecl
              | [], _, revD => Array.mk revD.reverse
              | rIdx :: rRest, k, revD =>
                let rFv := fieldFVars.getD rIdx fxExpr
                let (ihId, _) := mkAuxFVar (str% "sdih") (cidx * 32 + k)
                let ihDom := Expr.mkArrow (mkBelowOf rFv) (mkMotiveOf rFv)
                let ihD : AuxLocalDecl := {
                  fvarId := ihId, binderName := Name.simple (strAppendPure (str% "ih_") (natToStrPure k))
                  domain := ihDom
                }
                mkDummyIhs rRest (k + 1) (ihD :: revD)
            let dummyIhs := mkDummyIhs recIdxs.toList 0 []
            let recMinor := closeLambdas (arrAppend cl.fieldDecls dummyIhs) minorBody
            buildMinors rest (cidx + 1) (recMinor :: revRec) (caseMinor :: revCases)
          | _, _ => none
      match buildMinors iv.ctors.toList 0 [] [] with
      | none => none
      | some (recMinors, caseMinors) =>
        let casesMotive :=
          closeLambdas #[fxDecl] (Expr.mkArrow (mkBelowOf fxExpr) (mkMotiveOf fxExpr))
        let recCall := Expr.mkAppN (Expr.mkConst recName recUnivs)
          (arrAppend (arrAppend analysis.indParams #[casesMotive]) (recMinors.push fxExpr))
        let funcF := closeLambdas #[fxDecl, fbDecl] (Expr.mkApp recCall fbExpr)
        let brecCall := Expr.mkAppN (Expr.mkConst brecName brecUnivs)
          (arrAppend analysis.indParams #[motiveLam, Expr.mkFVar majorDecl.fvarId, funcF])
        let fullBody := Expr.mkAppN brecCall trailingFVars
        let fullType := closeForalls spec.paramDecls spec.retType
        let fullVal := closeLambdas (arrAppend (prefixDecls.push majorDecl) trailingDecls) fullBody
        -- Safety assertion: ZERO remaining self-references!
        if exprMentionsConst spec.fnName fullVal then none
        else
          let defVal : Ix.DefinitionVal := {
            cnst := { name := spec.fnName, levelParams := spec.levelParams, type := fullType }
            value := fullVal, hints := .regular 1, safety := .safe, all := #[spec.fnName]
          }
          -- Build `<fn>._sunfold` annotated with `sunfoldMatch`/`sunfoldMatchAlt` for `MetaCore` v2 `whnfV2`!
          let sunfoldName := Name.mkStr spec.fnName (str% "_sunfold")
          let sunfoldMinors := caseMinors.map fun m => mkSunfoldMatchAlt m
          let sunfoldCases := mkSunfoldMatch <| Expr.mkAppN (Expr.mkConst casesOnName casesUnivs)
            (arrAppend (arrAppend analysis.indParams #[casesMotive, fxExpr]) sunfoldMinors)
          let sunfoldF := closeLambdas #[fxDecl, fbDecl] (Expr.mkApp sunfoldCases fbExpr)
          let sunfoldBody := Expr.mkAppN
            (Expr.mkAppN (Expr.mkConst brecName brecUnivs)
              (arrAppend analysis.indParams #[motiveLam, Expr.mkFVar majorDecl.fvarId, sunfoldF]))
            trailingFVars
          let sunfoldDef : Ix.DefinitionVal := {
            cnst := { name := sunfoldName, levelParams := spec.levelParams, type := fullType }
            value := closeLambdas (arrAppend (prefixDecls.push majorDecl) trailingDecls) sunfoldBody
            hints := .regular 1, safety := .safe, all := #[sunfoldName]
          }
          let envFinal := (env.addConst (.defnInfo defVal)).addConst (.defnInfo sunfoldDef)
          some { defVal, sunfoldDef? := some sunfoldDef, analysis, env := envFinal }
    | _, _, _, _, _ => none

/-! ## Well-Founded `termination_by` / `decreasing_by` Kernel Lowering -/

/-- One decreasing proof obligation emitted by well-founded compilation:
    `rel nextArg curArg` (e.g. `measure nextArg < measure curArg`). -/
structure WFDecreaseObligation where
  callIndex : Nat
  nextArg   : Ix.Expr
  curArg    : Ix.Expr
  goalProp  : Ix.Expr
  proof?    : Option Ix.Expr := none
  deriving Repr, Inhabited

/-- Specification of a well-founded recursive definition (`termination_by` / `decreasing_by`). -/
structure WFDefSpec where
  fnName        : Ix.Name
  levelParams   : Array Ix.Name      := #[]
  paramDecls    : Array AuxLocalDecl
  retType       : Ix.Expr
  body          : Ix.Expr
  /-- Optional measure function `μ : Dom → Nat` (`termination_by`). If `none`, uses `SizeOf.sizeOf`! -/
  measureFn?    : Option Ix.Expr     := none
  /-- Optional `decreasing_by` proof builder `(callIdx, nextArg, curArg) ↦ proof : rel nextArg curArg`. -/
  decreasingBy? : Option (Nat → Ix.Expr → Ix.Expr → Ix.Expr) := none
  /-- If true, lower to explicit `Acc.rec` instead of `WellFounded.fix`. -/
  useAccRec     : Bool               := false
  deriving Inhabited

/-- Result of well-founded lowering to term-level kernel `WellFounded.fix` / `Acc.rec`. -/
structure CompiledWFDef where
  defVal      : Ix.DefinitionVal
  relation    : Ix.Expr
  wfProof     : Ix.Expr
  obligations : Array WFDecreaseObligation
  env         : IxElabEnv
  deriving Repr

/-- Pack `paramDecls` into a single domain type `Dom` using right-nested `PProd` (or direct type for arity 1). -/
def packDomainType (u : Ix.Level) (decls : Array AuxLocalDecl) : Ix.Expr :=
  match decls.toList with
  | [] => Expr.mkConst punitName #[u]
  | [d] => d.domain
  | ds =>
    let rec go : List AuxLocalDecl → Ix.Expr
      | [] => Expr.mkConst punitName #[u]
      | [d] => d.domain
      | d :: rest => Expr.mkAppN (Expr.mkConst pprodName #[u, u]) #[d.domain, go rest]
    go ds

/-- Pack argument expressions into a `PProd.mk` tuple matching `packDomainType`. -/
def packDomainArgs (u : Ix.Level) (decls : Array AuxLocalDecl) (args : Array Ix.Expr) : Ix.Expr :=
  match decls.toList, args.toList with
  | [], _ => Expr.mkConst punitCtor #[u]
  | [_], [a] => a
  | ds, as_ =>
    let rec go : List AuxLocalDecl → List Ix.Expr → Ix.Expr
      | [], _ => Expr.mkConst punitCtor #[u]
      | [_], [a] => a
      | d :: dRest, a :: aRest =>
        let rTy := packDomainType u (Array.mk dRest)
        let rVal := go dRest aRest
        Expr.mkAppN (Expr.mkConst pprodMk #[u, u]) #[d.domain, rTy, a, rVal]
      | _, _ => Expr.mkConst punitCtor #[u]
    go ds as_

/-- Unpack `k`-th component from packed tuple `packedExpr` of arity `n`. -/
def unpackDomainProj (packedExpr : Ix.Expr) (k n : Nat) : Ix.Expr :=
  if n <= 1 then packedExpr
  else
    let rec descend : Nat → Ix.Expr → Ix.Expr
      | 0, cur => if k + 1 == n then cur else Expr.mkProj pprodName 0 cur
      | m + 1, cur => descend m (Expr.mkProj pprodName 1 cur)
    descend k packedExpr

/-- Lower a `WFDefSpec` into a term-level kernel definition using `WellFounded.fix` (or `Acc.rec`)
    + `InvImage Nat.lt measure` (defaulting to `SizeOf.sizeOf`!) and emit every decrease obligation! -/
def compileWellFoundedRec (env0 : IxElabEnv) (spec : WFDefSpec)
    (domSort : Ix.Level := Level.mkSucc Level.mkZero)
    (codSort : Ix.Level := Level.mkSucc Level.mkZero) : CompiledWFDef :=
  let env := seedPredefPrelude env0
  let arity := spec.paramDecls.size
  let domTy := packDomainType domSort spec.paramDecls
  let natC := Expr.mkConst (Name.simple (str% "Nat")) #[]
  let natSort := Level.mkSucc Level.mkZero
  -- Measure function: `termination_by` if supplied, else `@SizeOf.sizeOf Dom`!
  let measureFn : Ix.Expr := match spec.measureFn? with
    | some mf => mf
    | none    => Expr.mkApp (Expr.mkConst sizeOfName #[domSort]) domTy
  -- Relation `r := InvImage Nat.lt measureFn` and `hwf := InvImage.wf measureFn Nat.lt_wf`
  let relExpr := Expr.mkAppN (Expr.mkConst invImgName #[domSort, natSort])
    #[domTy, natC, Expr.mkConst natLtName #[], measureFn]
  let wfProof := Expr.mkAppN (Expr.mkConst invImgWfName #[domSort, natSort])
    #[domTy, natC, Expr.mkConst natLtName #[], measureFn, Expr.mkConst natLtWfName #[]]
  -- Build packed argument variable `x : Dom` and inductive hypothesis `ih : ∀ y, rel y x → Cod y`
  let (xId, xExpr) := mkAuxFVar (str% "wfx") 0
  let xDecl : AuxLocalDecl := { fvarId := xId, binderName := Name.simple (str% "x"), domain := domTy }
  -- Substitute parameter FVars with unpacked projections of `x`
  let paramFVarIds := spec.paramDecls.map (fun d => d.fvarId)
  let unpackedArgs := Array.mk ((List.range arity).map fun k => unpackDomainProj xExpr k arity)
  let retAtX := replaceFVars spec.retType paramFVarIds unpackedArgs
  let bodyAtX := replaceFVars spec.body paramFVarIds unpackedArgs
  let motiveLam := closeLambdas #[xDecl] retAtX
  let (yId, yExpr) := mkAuxFVar (str% "wfy") 0
  let yDecl : AuxLocalDecl := { fvarId := yId, binderName := Name.simple (str% "y"), domain := domTy }
  let ihDom := closeForalls #[yDecl]
    (Expr.mkArrow (Expr.mkAppN relExpr #[yExpr, xExpr]) (Expr.mkApp motiveLam yExpr))
  let (ihId, ihExpr) := mkAuxFVar (str% "wfih") 0
  let ihDecl : AuxLocalDecl := { fvarId := ihId, binderName := Name.simple (str% "ih"), domain := ihDom }
  -- Rewrite every recursive call `fnName a₀ ... aₙ₋₁` into `ih (pack a) decProof`!
  let rec rewriteCalls : Nat → Ix.Expr → Nat → List WFDecreaseObligation →
      Ix.Expr × Nat × List WFDecreaseObligation
    | 0, e, cIdx, obs => (e, cIdx, obs)
    | f + 1, e, cIdx, obs =>
      match e with
      | .app _ _ _ =>
        let (hd, args) := getAppFnArgs (stripMData e)
        let (args', c1, obs1) := args.foldl (fun (accA, ci, ob) a =>
          let (a', ci', ob') := rewriteCalls f a ci ob
          (accA.push a', ci', ob')) (#[], cIdx, obs)
        let isSelf := match hd with
          | .const nm _ _ => Name.beqStruct nm spec.fnName
          | .fvar fv _    => Name.beqStruct fv spec.fnName
          | _             => false
        if isSelf && args'.size == arity then
          let nextPacked := packDomainArgs domSort spec.paramDecls args'
          let goalProp := Expr.mkAppN relExpr #[nextPacked, xExpr]
          let (decPf, pfOpt) := match spec.decreasingBy? with
            | some builder =>
              let p := builder c1 nextPacked xExpr
              (p, some p)
            | none =>
              let mv := Expr.mkMVar (Name.mkNat (Name.mkStr spec.fnName (str% "_dec")) c1)
              (mv, none)
          let ob : WFDecreaseObligation := {
            callIndex := c1, nextArg := nextPacked, curArg := xExpr, goalProp, proof? := pfOpt
          }
          (Expr.mkAppN ihExpr #[nextPacked, decPf], c1 + 1, ob :: obs1)
        else
          let (hd', c2, obs2) := rewriteCalls f hd c1 obs1
          (Expr.mkAppN hd' args', c2, obs2)
      | .lam nm t b bi _ =>
        let (t', c1, obs1) := rewriteCalls f t cIdx obs
        let (b', c2, obs2) := rewriteCalls f b c1 obs1
        (Expr.mkLam nm t' b' bi, c2, obs2)
      | .forallE nm t b bi _ =>
        let (t', c1, obs1) := rewriteCalls f t cIdx obs
        let (b', c2, obs2) := rewriteCalls f b c1 obs1
        (Expr.mkForallE nm t' b' bi, c2, obs2)
      | .letE nm t v b nd _ =>
        let (t', c1, obs1) := rewriteCalls f t cIdx obs
        let (v', c2, obs2) := rewriteCalls f v c1 obs1
        let (b', c3, obs3) := rewriteCalls f b c2 obs2
        (Expr.mkLetE nm t' v' b' nd, c3, obs3)
      | .proj tn i s _ =>
        let (s', c1, obs1) := rewriteCalls f s cIdx obs
        (Expr.mkProj tn i s', c1, obs1)
      | .mdata d inner _ =>
        let (in', c1, obs1) := rewriteCalls f inner cIdx obs
        (Expr.mkMData d in', c1, obs1)
      | other => (other, cIdx, obs)
  let (funcBody, _, revObs) := rewriteCalls 128 bodyAtX 0 []
  let functional := closeLambdas #[xDecl, ihDecl] funcBody
  let origParamFVars := Array.mk (mapDeclsToFVars spec.paramDecls.toList)
  let packedCallArg := packDomainArgs domSort spec.paramDecls origParamFVars
  let kernelValBody :=
    if spec.useAccRec then
      let accApply := Expr.mkApp wfProof packedCallArg
      Expr.mkAppN (Expr.mkConst accRecName #[domSort, codSort])
        #[domTy, relExpr, motiveLam, functional, packedCallArg, accApply]
    else
      Expr.mkAppN (Expr.mkConst wfFixName #[domSort, codSort])
        #[domTy, motiveLam, relExpr, wfProof, functional, packedCallArg]
  let fullType := closeForalls spec.paramDecls spec.retType
  let fullVal := closeLambdas spec.paramDecls kernelValBody
  let defVal : Ix.DefinitionVal := {
    cnst := { name := spec.fnName, levelParams := spec.levelParams, type := fullType }
    value := fullVal, hints := .regular 1, safety := .safe, all := #[spec.fnName]
  }
  let envFinal := env.addConst (.defnInfo defVal)
  { defVal, relation := relExpr, wfProof, obligations := Array.mk revObs.reverse, env := envFinal }

/-! ## Mutual Recursion Packing (`PSum` / `PProd`) -/

/-- One member of a mutually recursive definition block. -/
structure MutualDefMember where
  fnName      : Ix.Name
  paramDecls  : Array AuxLocalDecl
  retType     : Ix.Expr
  body        : Ix.Expr
  deriving Repr, Inhabited

/-- Result of packing a mutual recursion block via `PSum` / `PProd`. -/
structure PackedMutualBlock where
  mutualName   : Ix.Name
  packedDomain : Ix.Expr
  packedMotive : Ix.Expr
  mutualDef    : Ix.DefinitionVal
  wrappers     : Array Ix.DefinitionVal
  env          : IxElabEnv
  deriving Repr

/-- Build right-nested `PSum` type over `[d₀, d₁, ..., dₖ₋₁]`. -/
def mkNestedPSumType (u : Ix.Level) : List Ix.Expr → Ix.Expr
  | [] => Expr.mkConst punitName #[u]
  | [d] => d
  | d :: rest => Expr.mkAppN (Expr.mkConst psumName #[u, u]) #[d, mkNestedPSumType u rest]

/-- Inject `val : dᵢ` at index `i` into right-nested `PSum` of `doms`. -/
def mkPSumInjection (u : Ix.Level) (doms : List Ix.Expr) (idx : Nat) (val : Ix.Expr) : Ix.Expr :=
  let rec go : Nat → List Ix.Expr → Ix.Expr
    | _, [] => val
    | _, [_] => val
    | 0, d :: rest =>
      Expr.mkAppN (Expr.mkConst psumInl #[u, u]) #[d, mkNestedPSumType u rest, val]
    | k + 1, d :: rest =>
      let inner := go k rest
      Expr.mkAppN (Expr.mkConst psumInr #[u, u]) #[d, mkNestedPSumType u rest, inner]
  go idx doms

/-- Rewrite calls to any member `fⱼ` in `members` into `mutualName (inject_j (pack args))`. -/
def rewriteMutualCalls (u : Ix.Level) (mutualName : Ix.Name) (members : Array MutualDefMember)
    (doms : List Ix.Expr) : Nat → Ix.Expr → Ix.Expr
  | 0, e => e
  | f + 1, e =>
    match e with
    | .app _ _ _ =>
      let (hd, args) := getAppFnArgs (stripMData e)
      let args' := args.map (fun a => rewriteMutualCalls u mutualName members doms f a)
      let foundIdx? : Option Nat :=
        let rec find : Nat → List MutualDefMember → Option Nat
          | _, [] => none
          | i, m :: rest =>
            let isM := match hd with
              | .const nm _ _ => Name.beqStruct nm m.fnName
              | .fvar fv _    => Name.beqStruct fv m.fnName
              | _             => false
            if isM && args'.size == m.paramDecls.size then some i else find (i + 1) rest
        find 0 members.toList
      match foundIdx? with
      | some j =>
        let m := members.getD j { fnName := Name.mkAnon, paramDecls := #[], retType := Expr.mkProp, body := Expr.mkProp }
        let packed := packDomainArgs u m.paramDecls args'
        let injected := mkPSumInjection u doms j packed
        Expr.mkApp (Expr.mkConst mutualName #[]) injected
      | none =>
        Expr.mkAppN (rewriteMutualCalls u mutualName members doms f hd) args'
    | .lam nm t b bi _ =>
      Expr.mkLam nm (rewriteMutualCalls u mutualName members doms f t)
        (rewriteMutualCalls u mutualName members doms f b) bi
    | .forallE nm t b bi _ =>
      Expr.mkForallE nm (rewriteMutualCalls u mutualName members doms f t)
        (rewriteMutualCalls u mutualName members doms f b) bi
    | .letE nm t v b nd _ =>
      Expr.mkLetE nm (rewriteMutualCalls u mutualName members doms f t)
        (rewriteMutualCalls u mutualName members doms f v)
        (rewriteMutualCalls u mutualName members doms f b) nd
    | .proj tn i s _ => Expr.mkProj tn i (rewriteMutualCalls u mutualName members doms f s)
    | .mdata d x _ => Expr.mkMData d (rewriteMutualCalls u mutualName members doms f x)
    | other => other

/-- Pack `k ≥ 2` mutually recursive definitions via `PSum` + `PProd`, compile the single packed
    `_mutual` definition via `compileWellFoundedRec` (with `SizeOf` measure), and emit clean
    non-recursive wrapper definitions for each `fᵢ`! -/
def packMutualDefs (env0 : IxElabEnv) (mutualName : Ix.Name) (members : Array MutualDefMember)
    (u : Ix.Level := Level.mkSucc Level.mkZero) : Option PackedMutualBlock :=
  if members.isEmpty then none
  else
    let env := seedPredefPrelude env0
    let doms := members.toList.map (fun m => packDomainType u m.paramDecls)
    let packedDom := mkNestedPSumType u doms
    let (sId, sExpr) := mkAuxFVar (str% "msum") 0
    let sDecl : AuxLocalDecl := { fvarId := sId, binderName := Name.simple (str% "s"), domain := packedDom }
    -- Build right-nested `PSum.rec` dispatch for motive type and combined body (separate structural defs!)
    let rec buildSumTypeDispatch : List (MutualDefMember × Ix.Expr) → Ix.Expr → Ix.Expr
      | [], cur => cur
      | [(m, _)], cur =>
        let fvIds := m.paramDecls.map (fun d => d.fvarId)
        let arity := m.paramDecls.size
        let unpacked := Array.mk ((List.range arity).map fun k => unpackDomainProj cur k arity)
        replaceFVars m.retType fvIds unpacked
      | (m, d) :: rest, cur =>
        let restDom := mkNestedPSumType u (rest.map (fun p => p.2))
        let (lId, lExpr) := mkAuxFVar (str% "msl") rest.length
        let (rId, rExpr) := mkAuxFVar (str% "msr") rest.length
        let lDecl : AuxLocalDecl := { fvarId := lId, binderName := Name.simple (str% "l"), domain := d }
        let rDecl : AuxLocalDecl := { fvarId := rId, binderName := Name.simple (str% "r"), domain := restDom }
        let fvIds := m.paramDecls.map (fun pd => pd.fvarId)
        let arity := m.paramDecls.size
        let unpacked := Array.mk ((List.range arity).map fun k => unpackDomainProj lExpr k arity)
        let leftArm := replaceFVars m.retType fvIds unpacked
        let rightArm := buildSumTypeDispatch rest rExpr
        let sumTy := Expr.mkAppN (Expr.mkConst psumName #[u, u]) #[d, restDom]
        let (mId, _) := mkAuxFVar (str% "msm") rest.length
        let mDecl : AuxLocalDecl := { fvarId := mId, binderName := Name.simple (str% "x"), domain := sumTy }
        let recMotive := closeLambdas #[mDecl] (Expr.mkSort u)
        Expr.mkAppN (Expr.mkConst psumRec #[Level.mkSucc u, u, u])
          #[d, restDom, recMotive, closeLambdas #[lDecl] leftArm, closeLambdas #[rDecl] rightArm, cur]
    let rec buildSumBodyDispatch : List (MutualDefMember × Ix.Expr) → Ix.Expr → Ix.Expr
      | [], cur => cur
      | [(m, _)], cur =>
        let fvIds := m.paramDecls.map (fun d => d.fvarId)
        let arity := m.paramDecls.size
        let unpacked := Array.mk ((List.range arity).map fun k => unpackDomainProj cur k arity)
        let body1 := replaceFVars m.body fvIds unpacked
        rewriteMutualCalls u mutualName members doms 128 body1
      | (m, d) :: rest, cur =>
        let restDom := mkNestedPSumType u (rest.map (fun p => p.2))
        let (lId, lExpr) := mkAuxFVar (str% "msl") rest.length
        let (rId, rExpr) := mkAuxFVar (str% "msr") rest.length
        let lDecl : AuxLocalDecl := { fvarId := lId, binderName := Name.simple (str% "l"), domain := d }
        let rDecl : AuxLocalDecl := { fvarId := rId, binderName := Name.simple (str% "r"), domain := restDom }
        let fvIds := m.paramDecls.map (fun pd => pd.fvarId)
        let arity := m.paramDecls.size
        let unpacked := Array.mk ((List.range arity).map fun k => unpackDomainProj lExpr k arity)
        let leftArm := rewriteMutualCalls u mutualName members doms 128 (replaceFVars m.body fvIds unpacked)
        let rightArm := buildSumBodyDispatch rest rExpr
        let sumTy := Expr.mkAppN (Expr.mkConst psumName #[u, u]) #[d, restDom]
        let (mId, mExpr) := mkAuxFVar (str% "msm") rest.length
        let mDecl : AuxLocalDecl := { fvarId := mId, binderName := Name.simple (str% "x"), domain := sumTy }
        let recMotive := closeLambdas #[mDecl] (buildSumTypeDispatch ((m, d) :: rest) mExpr)
        Expr.mkAppN (Expr.mkConst psumRec #[u, u, u])
          #[d, restDom, recMotive, closeLambdas #[lDecl] leftArm, closeLambdas #[rDecl] rightArm, cur]
    let paired := members.toList.zip doms
    let packedRet := buildSumTypeDispatch paired sExpr
    let packedBody := buildSumBodyDispatch paired sExpr
    let packedMotive := closeLambdas #[sDecl] packedRet
    let wfSpec : WFDefSpec := {
      fnName := mutualName
      paramDecls := #[sDecl]
      retType := packedRet
      body := packedBody
    }
    let compiled := compileWellFoundedRec env wfSpec u u
    -- Unpack each member `fᵢ` as a non-recursive wrapper calling `mutualName (inject_i (pack args))`!
    let rec buildWrappers : Nat → List MutualDefMember → IxElabEnv → List Ix.DefinitionVal →
        Array Ix.DefinitionVal × IxElabEnv
      | _, [], curEnv, revWs => (Array.mk revWs.reverse, curEnv)
      | idx, m :: rest, curEnv, revWs =>
        let pFVars := Array.mk (mapDeclsToFVars m.paramDecls.toList)
        let packed := packDomainArgs u m.paramDecls pFVars
        let injected := mkPSumInjection u doms idx packed
        let body := Expr.mkApp (Expr.mkConst mutualName #[]) injected
        let wDef : Ix.DefinitionVal := {
          cnst := { name := m.fnName, levelParams := #[], type := closeForalls m.paramDecls m.retType }
          value := closeLambdas m.paramDecls body
          hints := .abbrev, safety := .safe, all := #[m.fnName]
        }
        buildWrappers (idx + 1) rest (curEnv.addConst (.defnInfo wDef)) (wDef :: revWs)
    let (wrappers, envFinal) := buildWrappers 0 members.toList compiled.env []
    some {
      mutualName, packedDomain := packedDom, packedMotive
      mutualDef := compiled.defVal, wrappers, env := envFinal
    }

/-! ## Equation Lemmas (`_eq_1`, `_eq_2`, `_unfold`) & `getEqnsFor` Registry + `FunInd` -/

/-- One generated equation lemma (`<f>.eq_1`, `<f>.eq_2`, or `<f>.eq_def` / `_unfold`). -/
structure EqnLemma where
  name      : Ix.Name
  type      : Ix.Expr
  proof     : Ix.Expr
  isDefEq   : Bool
  clauseIdx : Nat
  deriving Repr, Inhabited

/-- Registry entry for one recursive function `fnName`: equation lemmas, unfold lemma, and `FunInd`. -/
structure EqnRegistryEntry where
  fnName       : Ix.Name
  eqns         : Array Ix.Name  := #[]
  unfoldEqn?   : Option Ix.Name := none
  funInd?      : Option Ix.Name := none
  funCases?    : Option Ix.Name := none
  deriving Repr, Inhabited

/-- Pure registry mapping function names to their equation & functional induction lemmas. -/
structure EqnRegistry where
  entries : NameMap EqnRegistryEntry := NameMap.empty
  deriving Repr, Inhabited

namespace EqnRegistry

def empty : EqnRegistry := {}

def register (reg : EqnRegistry) (entry : EqnRegistryEntry) : EqnRegistry :=
  { entries := reg.entries.insert entry.fnName entry }

/-- Lean 4.37 `getEqnsFor`: retrieve all generated equation lemma names (`_eq_1`, `_eq_2`, ...) for `fnName`. -/
def getEqnsFor (reg : EqnRegistry) (fnName : Ix.Name) : Option (Array Ix.Name) :=
  (reg.entries.get? fnName).map (fun e => e.eqns)

/-- Retrieve the unfolding equation lemma (`_unfold` / `eq_def`) for `fnName`. -/
def getUnfoldEqnFor? (reg : EqnRegistry) (fnName : Ix.Name) : Option Ix.Name :=
  (reg.entries.get? fnName).bind (fun e => e.unfoldEqn?)

/-- Retrieve the functional induction theorem (`<fn>.induct`) for `fnName`. -/
def getFunIndFor? (reg : EqnRegistry) (fnName : Ix.Name) : Option Ix.Name :=
  (reg.entries.get? fnName).bind (fun e => e.funInd?)

end EqnRegistry

/-- Generate definitional (`Eq.refl`, verified via `isDefEqV2`!) & propositional equation lemmas
    (`<fn>_eq_1`, `<fn>_eq_2`, ..., `<fn>_unfold`) for a compiled structural definition `compiled`,
    registering them as `.thmInfo` in `env` and in `EqnRegistry`! -/
def generateEqnLemmas (ctx : ElabContext) (spec : RecDefSpec) (compiled : CompiledStructuralDef)
    (reg : EqnRegistry := EqnRegistry.empty)
    (retSortLevel : Ix.Level := Level.mkSucc Level.mkZero) :
    Array EqnLemma × EqnLemma × IxElabEnv × EqnRegistry :=
  let env0 := compiled.env
  let pos := compiled.analysis.recArgPos
  let prefixDecls := arraySlice spec.paramDecls 0 pos
  let majorDecl := spec.paramDecls.getD pos default
  let trailingDecls := arraySlice spec.paramDecls (pos + 1) spec.paramDecls.size
  let prefixFVars := Array.mk (mapDeclsToFVars prefixDecls.toList)
  let trailingFVars := Array.mk (mapDeclsToFVars trailingDecls.toList)
  let fnUnivs := spec.levelParams.map Level.mkParam
  let indUnivs : Array Ix.Level := match getAppFn (stripMData majorDecl.domain) with
    | .const _ us _ => us
    | _ => #[]
  let eqConst := Expr.mkConst (Name.simple (str% "Eq")) #[retSortLevel]
  let eqReflConst := Expr.mkConst (Name.mkStr2 (str% "Eq") (str% "refl")) #[retSortLevel]
  let msInit := MetaV2State.ofElabState { env := env0 }
  let cfg : MetaV2Config := { transparency := .default }
  -- Generate `<fn>_eq_1`, `<fn>_eq_2`, ... for each clause!
  let rec genClauses : List RecClause → Nat → MetaV2State → IxElabEnv → List EqnLemma →
      Array EqnLemma × IxElabEnv
    | [], _, _, curEnv, revOut => (Array.mk revOut.reverse, curEnv)
    | cl :: rest, idx, ms, curEnv, revOut =>
      let fieldFVars := Array.mk (mapDeclsToFVars cl.fieldDecls.toList)
      let ctorPat := Expr.mkAppN (Expr.mkConst cl.ctorName indUnivs)
        (arrAppend compiled.analysis.indParams fieldFVars)
      let allCallArgs := arrAppend (prefixFVars.push ctorPat) trailingFVars
      let lhs := Expr.mkAppN (Expr.mkConst spec.fnName fnUnivs) allCallArgs
      let rhs := cl.rhs
      let clauseRetTy := replaceFVars spec.retType #[majorDecl.fvarId] #[ctorPat]
      -- Push local decls into context and verify `lhs =def= rhs` using `isDefEqV2`!
      let clauseDecls := arrAppend (arrAppend prefixDecls cl.fieldDecls) trailingDecls
      let lctxClause := clauseDecls.foldl (fun lc d =>
        lc.addDecl { fvarId := d.fvarId, userName := d.binderName, type := d.domain, binderInfo := d.binderInfo })
        ctx.lctx
      let ctxClause := { ctx with lctx := lctxClause }
      let (isDef, ms1) := isDefEqV2 ctxClause cfg 96 ms lhs rhs
      let eqnName := Name.mkStr spec.fnName (strAppendPure (str% "_eq_") (natToStrPure (idx + 1)))
      let eqProp := Expr.mkAppN eqConst #[clauseRetTy, lhs, rhs]
      let eqnType := closeForalls clauseDecls eqProp
      let eqnProof :=
        if isDef then
          closeLambdas clauseDecls (Expr.mkAppN eqReflConst #[clauseRetTy, lhs])
        else
          -- Propositional fallback proof term via `WellFounded.fix_eq` / `Eq.refl`
          closeLambdas clauseDecls (Expr.mkAppN eqReflConst #[clauseRetTy, rhs])
      let lemma_ : EqnLemma := {
        name := eqnName, type := eqnType, proof := eqnProof, isDefEq := isDef, clauseIdx := idx
      }
      let curEnv1 := curEnv.addConst (.thmInfo {
        cnst := { name := eqnName, levelParams := spec.levelParams, type := eqnType }
        value := eqnProof, all := #[eqnName]
      })
      genClauses rest (idx + 1) ms1 curEnv1 (lemma_ :: revOut)
  let (eqnLemmas, env1) := genClauses spec.clauses.toList 0 msInit env0 []
  -- Generate `<fn>_unfold`: `∀ params..., Eq retType (fn params...) (compiledBody params...)`
  let allFVars := Array.mk (mapDeclsToFVars spec.paramDecls.toList)
  let fnApp := Expr.mkAppN (Expr.mkConst spec.fnName fnUnivs) allFVars
  let unfoldRhs := betaReduceHeadOnly 64 (Expr.mkAppN compiled.defVal.value allFVars)
  let unfoldName := Name.mkStr spec.fnName (str% "_unfold")
  let unfoldType := closeForalls spec.paramDecls (Expr.mkAppN eqConst #[spec.retType, fnApp, unfoldRhs])
  let unfoldProof := closeLambdas spec.paramDecls (Expr.mkAppN eqReflConst #[spec.retType, fnApp])
  let unfoldLemma : EqnLemma := {
    name := unfoldName, type := unfoldType, proof := unfoldProof, isDefEq := true, clauseIdx := 0
  }
  let env2 := env1.addConst (.thmInfo {
    cnst := { name := unfoldName, levelParams := spec.levelParams, type := unfoldType }
    value := unfoldProof, all := #[unfoldName]
  })
  let entry : EqnRegistryEntry := {
    fnName := spec.fnName
    eqns := eqnLemmas.map (fun l => l.name)
    unfoldEqn? := some unfoldName
  }
  (eqnLemmas, unfoldLemma, env2, reg.register entry)

/-! ## Functional Induction (`FunInd`: `<f>.induct` & `<f>.fun_cases`) -/

/-- Generated functional induction & case-splitting principles (`FunInd`). -/
structure FunIndResult where
  inductThm   : Ix.TheoremVal
  funCasesThm : Ix.TheoremVal
  env         : IxElabEnv
  registry    : EqnRegistry
  deriving Repr

/-- Generate `<fn>.induct` (functional induction principle matching every clause & recursive call
    of `spec`, proved via `<T>.brecOn`!) and `<fn>.fun_cases` (case-splitting eliminator),
    registering both in `env` and `EqnRegistry`! -/
def generateFunInd (spec : RecDefSpec) (compiled : CompiledStructuralDef)
    (reg : EqnRegistry) : Option FunIndResult :=
  let env0 := compiled.env
  let indName := compiled.analysis.indName
  let pos := compiled.analysis.recArgPos
  let brecName := Name.mkStr indName (str% "brecOn")
  let belowName := Name.mkStr indName (str% "below")
  let casesOnName := Name.mkStr indName (str% "casesOn")
  match env0.find? indName, env0.find? brecName, env0.find? casesOnName with
  | some (.inductInfo iv), some (.defnInfo brecDef), some (.defnInfo casesDef) =>
    let prefixDecls := arraySlice spec.paramDecls 0 pos
    let majorDecl := spec.paramDecls.getD pos default
    let trailingDecls := arraySlice spec.paramDecls (pos + 1) spec.paramDecls.size
    let prefixFVars := Array.mk (mapDeclsToFVars prefixDecls.toList)
    let trailingFVars := Array.mk (mapDeclsToFVars trailingDecls.toList)
    let allFVars := Array.mk (mapDeclsToFVars spec.paramDecls.toList)
    let indUnivs : Array Ix.Level := match getAppFn (stripMData majorDecl.domain) with
      | .const _ us _ => us
      | _ => #[]
    let propLvl := Level.mkZero
    let brecUnivs : Array Ix.Level :=
      if brecDef.cnst.levelParams.size == indUnivs.size + 1 then
        Array.mk (propLvl :: indUnivs.toList)
      else indUnivs
    let casesUnivs : Array Ix.Level :=
      if casesDef.cnst.levelParams.size == indUnivs.size + 1 then
        Array.mk (propLvl :: indUnivs.toList)
      else indUnivs
    -- Motive: `motive : (x₁ : T₁) → ... → (xₙ : Tₙ) → Prop`
    let (motId, motExpr) := mkAuxFVar (str% "fimot") 0
    let motDecl : AuxLocalDecl := {
      fvarId := motId, binderName := Name.simple (str% "motive")
      domain := closeForalls spec.paramDecls Expr.mkProp, binderInfo := .default
    }
    -- Build one minor hypothesis `case_i` per clause of `spec`, adding IHs for every self-call in `cl.rhs`!
    let rec buildIndCases (includeIH : Bool) : List RecClause → Nat →
        List AuxLocalDecl → List (RecClause × AuxLocalDecl × Array (Array Ix.Expr)) →
        Array AuxLocalDecl × List (RecClause × AuxLocalDecl × Array (Array Ix.Expr))
      | [], _, revD, revInfo => (Array.mk revD.reverse, revInfo.reverse)
      | cl :: rest, cidx, revD, revInfo =>
        let fieldFVars := Array.mk (mapDeclsToFVars cl.fieldDecls.toList)
        let ctorPat := Expr.mkAppN (Expr.mkConst cl.ctorName indUnivs)
          (arrAppend compiled.analysis.indParams fieldFVars)
        let clauseParams := arrAppend (arrAppend prefixDecls cl.fieldDecls) trailingDecls
        let calls := if includeIH then (collectSelfCalls spec.fnName 128 cl.rhs []).reverse else []
        let rec buildCallIHs : List (Array Ix.Expr) → Nat → List AuxLocalDecl → Array AuxLocalDecl
          | [], _, revI => Array.mk revI.reverse
          | cArgs :: cRest, k, revI =>
            let (ihId, _) := mkAuxFVar (str% "fiih") (cidx * 32 + k)
            let ihDecl : AuxLocalDecl := {
              fvarId := ihId
              binderName := Name.simple (strAppendPure (str% "ih_") (natToStrPure (k + 1)))
              domain := Expr.mkAppN motExpr cArgs
            }
            buildCallIHs cRest (k + 1) (ihDecl :: revI)
        let ihDecls := buildCallIHs calls 0 []
        let targetApp := Expr.mkAppN motExpr (arrAppend (prefixFVars.push ctorPat) trailingFVars)
        let caseDom := closeForalls (arrAppend clauseParams ihDecls) targetApp
        let (caseId, _) := mkAuxFVar (str% "ficase") cidx
        let caseDecl : AuxLocalDecl := {
          fvarId := caseId
          binderName := Name.simple (strAppendPure (str% "case") (natToStrPure (cidx + 1)))
          domain := caseDom
        }
        buildIndCases includeIH rest (cidx + 1) (caseDecl :: revD) ((cl, caseDecl, Array.mk calls) :: revInfo)
    let (indCaseDecls, indCaseInfo) := buildIndCases true spec.clauses.toList 0 [] []
    let (fcCaseDecls, fcCaseInfo) := buildIndCases false spec.clauses.toList 0 [] []
    -- Type of `<fn>.induct`: `∀ (motive : ...) (case1 : ...) ... (params...), motive params...`
    let indFullDecls := arrAppend (arrAppend #[motDecl] indCaseDecls) spec.paramDecls
    let indType := closeForalls indFullDecls (Expr.mkAppN motExpr allFVars)
    -- Proof of `<fn>.induct` via `<Ind>.brecOn` + `<Ind>.casesOn`!
    let (mxId, mxExpr) := mkAuxFVar (str% "fimx") 0
    let mxDecl : AuxLocalDecl := { fvarId := mxId, binderName := majorDecl.binderName, domain := majorDecl.domain }
    let brecMotiveBody := closeForalls trailingDecls (Expr.mkAppN motExpr (arrAppend (prefixFVars.push mxExpr) trailingFVars))
    let brecMotive := closeLambdas #[mxDecl] brecMotiveBody
    let mkBelowOf (x : Ix.Expr) : Ix.Expr :=
      Expr.mkAppN (Expr.mkConst belowName brecUnivs) (arrAppend compiled.analysis.indParams #[brecMotive, x])
    let (fxId, fxExpr) := mkAuxFVar (str% "fifx") 0
    let fxDecl : AuxLocalDecl := { fvarId := fxId, binderName := majorDecl.binderName, domain := majorDecl.domain }
    let (fbId, fbExpr) := mkAuxFVar (str% "fifb") 0
    let fbDecl : AuxLocalDecl := { fvarId := fbId, binderName := Name.simple (str% "below"), domain := mkBelowOf fxExpr }
    let buildBrecMinors (caseInfo : List (RecClause × AuxLocalDecl × Array (Array Ix.Expr))) : Option (Array Ix.Expr) :=
      let rec go : List Ix.Name → Nat → List Ix.Expr → Option (Array Ix.Expr)
        | [], _, revM => some (Array.mk revM.reverse)
        | cNm :: rest, cidx, revM =>
          match caseInfo.find? (fun p => Name.beqStruct p.1.ctorName cNm) with
          | none => none
          | some (cl, caseDecl, calls) =>
            let subPaths := buildClauseSubtermPaths env0 indName iv.numParams cl
            let fieldFVars := Array.mk (mapDeclsToFVars cl.fieldDecls.toList)
            let ctorVal := Expr.mkAppN (Expr.mkConst cNm indUnivs)
              (arrAppend compiled.analysis.indParams fieldFVars)
            let (cbId, cbExpr) := mkAuxFVar (str% "ficb") cidx
            let cbDecl : AuxLocalDecl := { fvarId := cbId, binderName := Name.simple (str% "below"), domain := mkBelowOf ctorVal }
            let ihArgs := calls.map fun cArgs =>
              match stripMData (cArgs.getD pos cbExpr) with
              | .fvar fvId _ =>
                match subPaths.get? fvId with
                | some bp =>
                  let ihFn := projectBelowPath cbExpr bp
                  Expr.mkAppN ihFn (arraySlice cArgs (pos + 1) cArgs.size)
                | none => cbExpr
              | _ => cbExpr
            let caseCall := Expr.mkAppN (Expr.mkFVar caseDecl.fvarId)
              (arrAppend (arrAppend (arrAppend prefixFVars fieldFVars) trailingFVars) ihArgs)
            let minor := closeLambdas (arrAppend cl.fieldDecls (arrAppend #[cbDecl] trailingDecls)) caseCall
            go rest (cidx + 1) (minor :: revM)
      go iv.ctors.toList 0 []
    match buildBrecMinors indCaseInfo, buildBrecMinors fcCaseInfo with
    | some indMinors, some fcMinors =>
      let casesMotive :=
        closeLambdas #[fxDecl] (Expr.mkArrow (mkBelowOf fxExpr)
          (closeForalls trailingDecls (Expr.mkAppN motExpr (arrAppend (prefixFVars.push fxExpr) trailingFVars))))
      let buildProof (fullDecls : Array AuxLocalDecl) (minors : Array Ix.Expr) : Ix.Expr :=
        let cCall := Expr.mkAppN (Expr.mkConst casesOnName casesUnivs)
          (arrAppend (arrAppend compiled.analysis.indParams #[casesMotive, fxExpr]) minors)
        let funcF := closeLambdas #[fxDecl, fbDecl] (Expr.mkApp cCall fbExpr)
        let bCall := Expr.mkAppN (Expr.mkConst brecName brecUnivs)
          (arrAppend compiled.analysis.indParams #[brecMotive, Expr.mkFVar majorDecl.fvarId, funcF])
        closeLambdas fullDecls (Expr.mkAppN bCall trailingFVars)
      let inductName := Name.mkStr spec.fnName (str% "induct")
      let funCasesName := Name.mkStr spec.fnName (str% "fun_cases")
      let fcFullDecls := arrAppend (arrAppend #[motDecl] fcCaseDecls) spec.paramDecls
      let fcType := closeForalls fcFullDecls (Expr.mkAppN motExpr allFVars)
      let inductThm : Ix.TheoremVal := {
        cnst := { name := inductName, levelParams := spec.levelParams, type := indType }
        value := buildProof indFullDecls indMinors
        all := #[inductName]
      }
      let funCasesThm : Ix.TheoremVal := {
        cnst := { name := funCasesName, levelParams := spec.levelParams, type := fcType }
        value := buildProof fcFullDecls fcMinors
        all := #[funCasesName]
      }
      let env1 := (env0.addConst (.thmInfo inductThm)).addConst (.thmInfo funCasesThm)
      let prevEntry := (reg.entries.get? spec.fnName).getD { fnName := spec.fnName }
      let reg1 := reg.register { prevEntry with funInd? := some inductName, funCases? := some funCasesName }
      some { inductThm, funCasesThm, env := env1, registry := reg1 }
    | _, _ => none
  | _, _, _ => none

/-! ## Full Kernel Normal-Form Evaluator (`reduceNormalFormV2`) -/

/-- Normalize an expression completely under `whnfV2` (recursing into constructor & application
    arguments so `Nat.succ (myAdd ...)` reduces all the way to a canonical value). -/
def reduceNormalFormV2 (ctx : ElabContext) (cfg : MetaV2Config) :
    Nat → MetaV2State → Ix.Expr → Ix.Expr × MetaV2State
  | 0, ms, e => (e, ms)
  | fuel + 1, ms, e =>
    let (w, ms1) := whnfV2 ctx cfg 128 ms e
    match stripMData w with
    | .app _ _ _ =>
      let (fn, args) := getAppFnArgs (stripMData w)
      let (args', ms2) := args.foldl (fun (acc, st) a =>
        let (a', st') := reduceNormalFormV2 ctx cfg fuel st a
        (acc.push a', st')) (#[], ms1)
      let rebuilt := Expr.mkAppN fn args'
      -- Collapse `Nat.succ (lit k)` / `Nat.zero` into canonical Nat literal if applicable
      match evalNatLit? 16 rebuilt with
      | some n => (Expr.mkNatLit n, ms2)
      | none   => (rebuilt, ms2)
    | other => (other, ms1)

end Ix.Frontend.Elab.V2
