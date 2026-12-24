import IxCC.Ground.ArrayCheck
import IxCC.Src.Table.NatEntry

/-! # The `Nat` library entries' stored statements, decided (`IxCC.Ground.NatEntryCheck`)

The kernel-level counterpart of `Src.Table.checkNatEntry`: the kernel's environment stores the
theorem `kThm` with no level parameter at the canonical equation of the primitive `op` at the
entry `kc` (`natEntryStmtK`, over the role keys of `Nat`, `Bool`, `Eq`, `Nat.succ` and the
primitive), and the entry and the primitives it names are stored without level parameters.
`IxCCGrounding.NatEntryStmt` proves that, in every model, the entry then computes `op` on
literals. Imports neither `IxCCGrounding`, `IxCCCorrect`, nor `IxCK.Kernel.Denotes`. -/

set_option autoImplicit false

namespace IxCC.Grounding

open Ix.Kernel

/-- `op`'s canonical equation at the entry `kc`, its `∀` binders carrying the data `ms`
(`thm0B` reads them off the stored term): the kernel form of `Src.Table.natEntryEqnType`. -/
def natEntryStmtK (op : Lam.Prim) (kc : KKey) (ms : List BinderMeta) : Option KExpr := do
  let o ← Src.Table.natEntryPrimOp? op
  let T : KExpr := if Src.Table.natEntryBool op then .const (roleKey .bool) [] else natK
  let c : KExpr := .const kc []
  let P : KExpr := .const (primKey o) []
  match op with
  | .natPred =>
    pure (.forallE natK (eqE (.succ .zero) T (.app c (.bvar 0)) (.app P (.bvar 0))) (bmAt ms 0))
  | .natBlt =>
    pure (.forallE natK (.forallE natK
      (eqE (.succ .zero) T (.app (.app c (.bvar 1)) (.bvar 0))
        (.app (.app P (.app succK (.bvar 1))) (.bvar 0))) (bmAt ms 1)) (bmAt ms 0))
  | _ =>
    pure (.forallE natK (.forallE natK
      (eqE (.succ .zero) T (.app (.app c (.bvar 1)) (.bvar 0))
        (.app (.app P (.bvar 1)) (.bvar 0))) (bmAt ms 1)) (bmAt ms 0))

/-- **The entry `kc` of `op` and its equation `kThm` stored** (decided): `kThm` a theorem with no
level parameter whose statement is `natEntryStmtK op kc`, and `kc` and the primitive the
statement names stored without level parameters. -/
def natEntryStoredB (env : KEnv) (op : Lam.Prim) (kc kThm : KKey) : Bool :=
  match Src.Table.natEntryPrimOp? op with
  | none => false
  | some o =>
    keyStoredB env kc && keyStoredB env (primKey o) &&
      (match env.find? kThm with
       | some (.thmInfo cv _) =>
         cv.levelParams.isEmpty &&
           decide (natEntryStmtK op kc (piMetas op.arity cv.type) = some cv.type)
       | _ => false)


/-! ## The bases the entries' grounding reads off the environment

Copies of checks the grounding and correctness libraries state next to their model lemmas
(`boolBasisB`, `natRecB`, `boolRecB`), here so that the production pipeline can decide them;
each is equal to its original by definition. -/

/-- `Bool` and its two constructors stored without level parameters. -/
def boolBasisPB (env : KEnv) : Bool :=
  (match env.find? (roleKey .bool) with
    | some (.indInfo cv _) => decide (cv.levelParams = [])
    | _ => false) &&
  (match env.find? boolTrueName with
    | some (.ctorInfo cv 0 0) => decide (cv.levelParams = [] ∧ cv.type = .const (roleKey .bool) [])
    | _ => false) &&
  (match env.find? boolFalseName with
    | some (.ctorInfo cv 0 0) => decide (cv.levelParams = [] ∧ cv.type = .const (roleKey .bool) [])
    | _ => false)

/-- The assignment of every level parameter to `1`. -/
def oneLvP : LevelParam → Nat := fun _ => 1

/-- The domains of the first `n` `λ`s of a term, and what is under them. -/
def lamDomsP : Nat → KExpr → Option (List KExpr × KExpr)
  | 0, e => some ([], e)
  | n + 1, .lam d b _ => (lamDomsP n b).map fun r => (d :: r.1, r.2)
  | _ + 1, _ => none

/-- The successor rule's body of `Nat.rec`, under its four `λ`s. -/
def natSuccBodyP (p : LevelParam) : KExpr :=
  .app (.app (.bvar 1) (.bvar 0))
    (.app (.app (.app (.app (.const (roleKey .natRec) [.param p]) (.bvar 3)) (.bvar 2)) (.bvar 1))
      (.bvar 0))

/-- `Nat` stored at `Sort 1`, and at `Nat.rec`'s role key a recursor of `Nat.rec`'s shape: one
level parameter, its type and rules up to binder data, its motive and successor binders not
propositions at level `1`. -/
def natRecPB (env : KEnv) : Bool :=
  (match env.find? natName with
    | some (.indInfo cv _) => cv.levelParams.isEmpty && decide (cv.type = .sort (.succ .zero))
    | _ => false) &&
  match env.find? (roleKey .natRec) with
  | some (.recInfo cvr 3 3 [r0, r1]) =>
    match cvr.levelParams with
    | [p] =>
      match cvr.type with
      | .forallE (.forallE e0 e1 m1) (.forallE d1
          (.forallE (.forallE n0 (.forallE i0 i1 mI) mN) (.forallE d3 b _) _) _) _ =>
        decide (e0 = natK) && decide (e1 = .sort (.param p)) && !(m1.pw.holds oneLvP) &&
          !(mN.pw.holds oneLvP) && !(mI.pw.holds oneLvP) &&
          decide (d1 = .app (.bvar 0) zeroK) && decide (n0 = natK) &&
          decide (i0 = .app (.bvar 2) (.bvar 0)) &&
          decide (i1 = .app (.bvar 3) (.app succK (.bvar 1))) &&
          decide (d3 = natK) && decide (b = .app (.bvar 3) (.bvar 0)) &&
          decide (r0.ctor = natZeroName) && decide (r1.ctor = natSuccName) &&
          decide (lamDomsP 3 r0.rhs = some ([.forallE e0 e1 m1, d1,
            .forallE n0 (.forallE i0 i1 mI) mN], .bvar 1)) &&
          decide (lamDomsP 4 r1.rhs = some ([.forallE e0 e1 m1, d1,
            .forallE n0 (.forallE i0 i1 mI) mN, natK], natSuccBodyP p))
      | _ => false
    | _ => false
  | _ => false

/-- At `Bool.rec`'s role key a recursor of `Bool.rec`'s shape: one level parameter, the type
`{motive : Bool → Sort u} → motive false → motive true → (t : Bool) → motive t` with a motive
binder that is not a proposition at level `1`, and the rules `false ↦ λ m f t, f`,
`true ↦ λ m f t, t`. -/
def boolRecPB (env : KEnv) : Bool :=
  match env.find? (roleKey .boolRec) with
  | some (.recInfo cvr 3 3 [r0, r1]) =>
    match cvr.levelParams with
    | [p] =>
      match cvr.type with
      | .forallE (.forallE e0 e1 m1) (.forallE d1 (.forallE d2 (.forallE d3 b _) _) _) _ =>
        decide (e0 = .const (roleKey .bool) []) && decide (e1 = .sort (.param p)) &&
          !(m1.pw.holds oneLvP) &&
          decide (d1 = .app (.bvar 0) (.const boolFalseName [])) &&
          decide (d2 = .app (.bvar 1) (.const boolTrueName [])) &&
          decide (d3 = .const (roleKey .bool) []) && decide (b = .app (.bvar 3) (.bvar 0)) &&
          decide (r0.ctor = boolFalseName) && decide (r1.ctor = boolTrueName) &&
          decide (lamDomsP 3 r0.rhs = some ([.forallE e0 e1 m1, d1, d2], .bvar 1)) &&
          decide (lamDomsP 3 r1.rhs = some ([.forallE e0 e1 m1, d1, d2], .bvar 0))
      | _ => false
    | _ => false
  | _ => false

/-- The pinned constructor `c?`, if any, is declared as a constructor of `D` without parameters
or fields, and the reading gives it the kernel key `k`. -/
def boolPinOkB (p : IxCC.Src.Program) (κ : IxCC.Src.CId → KKey) (D : IxCC.Src.CId)
    (k : KKey) : Option IxCC.Src.CId → Bool
  | some c =>
    decide (κ c = k) &&
      match p.decl? c with
      | some (.ctor _ _ D' _ 0 0 _) => decide (D' = D)
      | _ => false
  | none => true

end IxCC.Grounding
