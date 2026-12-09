import IxCC.Ground.Syntax

/-!
# The stored shape of an empty eliminator (`IxCC.Ground.EmptyRecCheck`)

SrcEval traps at a recursor of kind `empty` (F4), and at a `casesOn` whose recursor has that kind,
without looking at the arguments. Such a fire is unreachable from fitting arguments: the stored
constant is a member of its type's denotation, and applying it to the parameters, the motive that
sends everything to `∅`, the indices and the major premise lands in the denotation of
`motive idx… major`, which is `∅`. The argument reads the shape of the stored type only:

```
∀ (params…) (motive : ∀ (idx…) (t : I params idx…), Sort ℓ) (idx…) (t : I params idx…),
  motive idx… t
```

* `np` leading `∀`s (the parameters, any types);
* the motive binder, whose type is `ni + 1` `∀`s, each annotated "never a proposition", ending in
  a sort (`sortTeleB`);
* `ni + 1` `∀`s (the indices and the major) whose types do not mention the motive (`afterMotB`),
  and no minor premise;
* the codomain: the motive applied to `ni + 1` arguments (`spineB`).

A kernel-generated recursor or `casesOn` of an inductive without constructors (and without
mutual siblings) has this shape. The decision is structural and total.
-/

set_option autoImplicit false

namespace IxCC.Grounding

open Ix.Kernel
open IxCC.Src (CId Program)

/-- `n` leading `∀`s, each annotated "never a proposition", ending in a sort. -/
def sortTeleB : Nat → KExpr → Bool
  | 0, .sort _ => true
  | n + 1, .forallE _ b m => m.pw.isNever && sortTeleB n b
  | _, _ => false

/-- `e` is the bound variable `h` applied to `n` arguments. -/
def spineB (h : Nat) : Nat → KExpr → Bool
  | 0, .bvar i => i == h
  | n + 1, .app f _ => spineB h n f
  | _, _ => false

/-- `n` leading `∀`s whose types do not mention the motive (bound variable `d` at the first),
then the motive applied to `d + n` arguments. -/
def afterMotB (d : Nat) : Nat → KExpr → Bool
  | 0, e => spineB d d e
  | n + 1, .forallE a b _ => !looseIn d a && afterMotB (d + 1) n b
  | _, _ => false

/-- The stored type of an empty eliminator with `np` parameters and `ni` indices (see the module
docstring). -/
def emptyShapeB : Nat → Nat → KExpr → Bool
  | 0, ni, .forallE a b _ => sortTeleB (ni + 1) a && afterMotB 0 (ni + 1) b
  | np + 1, ni, .forallE _ b _ => emptyShapeB np ni b
  | _, _, _ => false

/-- The stored type at key `k` has the empty-eliminator shape. -/
def emptyShapeAtB (env : KEnv) (k : KKey) (np ni : Nat) : Bool :=
  match env.find? k with
  | some ci => emptyShapeB np ni ci.toConstantVal.type
  | none => false

/-- **The recursor `r` is an empty eliminator**: one motive, no minor premise, and its stored type
has the empty-eliminator shape. -/
def emptyRecB (p : Program) (env : KEnv) (κ : CId → KKey) (r : CId) : Bool :=
  match p.decl? r with
  | some (.recr _ _ _ np nmot nmin ni _ _ _) =>
    nmot == 1 && nmin == 0 && emptyShapeAtB env (κ r) np ni
  | _ => false

/-- **The `case` entry `c` is an empty `casesOn`**: its recursor has no minor premise, and the
stored type of `c` itself has the empty-eliminator shape. -/
def emptyCasesB (p : Program) (env : KEnv) (κ : CId → KKey) (c : CId) : Bool :=
  match p.table.resolveOf c with
  | some (.case r) =>
    match p.decl? r with
    | some (.recr _ _ _ np _ nmin ni _ _ _) => nmin == 0 && emptyShapeAtB env (κ c) np ni
    | _ => false
  | _ => false

/-! Controls: `∀ (motive : T → Sort u) (t : T), motive t` passes; a minor premise
`∀ t, motive t` before the major, or an index whose type is the motive, is refused. -/

example :
    emptyShapeB 0 0
      (.forallE (.forallE (.sort (.param 0)) (.sort (.param 0)) bmN)
        (.forallE (.sort (.param 0)) (.app (.bvar 1) (.bvar 0)) bmN) bmN) = true := by
  simp [emptyShapeB, sortTeleB, afterMotB, spineB, looseIn, bmN]

example :
    emptyShapeB 0 0
      (.forallE (.forallE (.sort (.param 0)) (.sort (.param 0)) bmN)
        (.forallE (.forallE (.sort (.param 0)) (.app (.bvar 1) (.bvar 0)) bmN)
          (.forallE (.sort (.param 0)) (.app (.bvar 2) (.bvar 0)) bmN) bmN) bmN) = false := by
  simp [emptyShapeB, sortTeleB, afterMotB, spineB, looseIn, bmN]

example :
    emptyShapeB 0 1
      (.forallE (.forallE (.sort (.param 0)) (.forallE (.sort (.param 0)) (.sort (.param 0)) bmN)
          bmN)
        (.forallE (.bvar 0)
          (.forallE (.sort (.param 0)) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) bmN) bmN)
        bmN) = false := by
  simp [emptyShapeB, sortTeleB, afterMotB, spineB, looseIn, bmN]

end IxCC.Grounding
