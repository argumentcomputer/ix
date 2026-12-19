import IxCC.Ground.ArrayCheck

/-!
# The in-range statement of `Array.getInternal` (`IxCC.Ground.ArrayLtCheck`)

`Array.getInternal a i h` carries a proof `h : i < a.size`. SrcEval traps when `i` is out of range,
and the grounding relation holds the proof's denotation at every such access, but the kernel model
has no law that makes an inductive proposition such as `Nat.le 5 3` empty. A stored theorem closes
the gap:

```
theorem Array_getInternal_lt.{u} (α : Type u) (a : Array α) (i : Nat)
    (h : LT.lt i (@Array.size α a))
    (hle : @Eq Bool (Nat.ble (@List.length α (@Array.toList α a)) i) Bool.true) : False
```

Its conclusion is `False`, which `Model.false_empty` reads directly; a conclusion `… = true` would
need `Bool.true ≠ Bool.false` in the model as well. `arrayLtStmtOkB` compares the stored statement
syntactically with this form, taking `h`'s type from `Array.getInternal`'s own stored type, and
checks the constants the model argument reads: `Bool : Type`, `Bool.true : Bool`, and `Nat.ble`
stored as a definition (so that `Model.lit_ops` computes it on literals).
-/

set_option autoImplicit false

namespace IxCC.Grounding

open Ix.Kernel

/-- `Array_getInternal_lt`'s stored type at level `u`, given the in-range hypothesis' type `D3`
(already at `u`) and binder metadata `ms`. -/
def arrayLtTy (ak : ArrayKeys) (lo : ListOpsKeys) (u : Level) (D3 : KExpr)
    (ms : List BinderMeta) : KExpr :=
  .forallE (.sort (.succ u)) (.forallE (arrayAppK ak u 0) (.forallE natK (.forallE D3
    (.forallE
      (eqE (.succ .zero) (.const boolName [])
        (.app (.app (.const natBleName [])
          (.app (.app (.const lo.kLength [u]) (.bvar 3)) (toListAppK ak u 3 (.bvar 2))))
          (.bvar 1))
        (.const boolTrueName []))
      (.const falseName []) (bmAt ms 4)) (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)

/-- `Bool : Type`, `Bool.true : Bool`, and `Nat.ble` stored as a definition, all without level
parameters. -/
def arrayLtBasisB (env : KEnv) : Bool :=
  (match env.find? boolName with
    | some (.indInfo cv _) => decide (cv.levelParams = [] ∧ cv.type = .sort (.succ .zero))
    | _ => false) &&
  (match env.find? boolTrueName with
    | some (.ctorInfo cv 0 0) => decide (cv.levelParams = [] ∧ cv.type = .const boolName [])
    | _ => false) &&
  (match env.find? natBleName with
    | some (.defnInfo cv _ _) => decide (cv.levelParams = [])
    | _ => false)

/-- **The in-range statement check**: `kc` is `Array.getInternal` (`arrayOpTyOkB`) and `kLt` is a
theorem whose statement is `arrayLtTy` at `getInternal`'s own in-range hypothesis. Total and
structural. -/
def arrayLtStmtOkB (env : KEnv) (ak : ArrayKeys) (lo : ListOpsKeys) (kc kLt : KKey) : Bool :=
  arrayLtBasisB env &&
  match env.find? kc, env.find? kLt with
  | some ci, some (.thmInfo cvT _) =>
    match ci.toConstantVal.levelParams, cvT.levelParams with
    | [pC], [pT] =>
      arrayOpTyOkB ak pC .getInternal ci.toConstantVal.type &&
      match ci.toConstantVal.type with
      | .forallE _ (.forallE _ (.forallE _ (.forallE D3 _ _) _) _) _ =>
        decide (cvT.type = arrayLtTy ak lo (.param pT)
          (D3.instantiateLevelParams [pC] [.param pT]) (piMetas 5 cvT.type))
      | _ => false
    | _, _ => false
  | _, _ => false

end IxCC.Grounding
