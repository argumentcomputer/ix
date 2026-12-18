import IxCK.Kernel.CheckDecl

/-! # Nested occurrences through a pinned basis type

The pinned basis formers store their block fields as Lean's `InductiveVal` does
(`Basis/{Eq,Nat,Empty,False,PUnit}.lean`), so nested positivity reads a basis
container's parameters and constructors (`nestContainer`) and walks an occurrence through
it, as Lean's `elim_nested_inductive` does.

Each fixture is judged twice in this file: by Lean v4.34.1's kernel, on the `inductive`
command itself (`#guard_msgs`), and by IxCK's installer entry (`checkDeclU`) on the same
block in Source mode, over an environment where `Eq` and `Nat` are installed from their
pins by `checkDeclsU`.

* `PEqA : Prop | mk : @Eq Prop PEqA (∀ p : Prop, p) → PEqA` nests `PEqA` in `Eq`'s
  parameter `a`. Lean rejects it: the auxiliary type's constructor `Eq_1.refl` returns
  `Eq_1 PEqA`, whose index mentions the block. The installer walks the occurrence through
  `Eq` and rejects it for the same reason. Its recursor is a stub, which the installer reads
  only after the walk.
* `PEqL : Prop | mk : (x : PEqL) → @Eq PEqL x x → PEqL` nests through `Eq` with a local
  variable in `Eq`'s parameters. Lean rejects it, and the installer rejects it for the same
  reason.
* `CtlN : Type | mk : @Eq Nat Nat.zero Nat.zero → CtlN` mentions the pinned `Eq` and
  `Nat` without nesting, and both accept it.

No block nested through a basis type is accepted by Lean v4.34.1. `Nat`, `Empty`,
`False` and `PUnit` have no parameter a member could occur in, and `Quot` is not an
inductive type. For `Eq`, a member in the parameter `α` makes the auxiliary type's own
type `α → Prop` mention the block, which the kernel rejects as an unknown constant; a
member in the parameter `a` makes `Eq_1.refl`'s result index mention the block (`PEqA`);
a member in the index is not a nested occurrence (`arg #1 … contains a non valid
occurrence`).
-/

namespace Tests.Ix.Kernel.NestedThroughBasis

/-! ## Lean v4.34.1's verdicts -/

namespace Lean4

/-- error: (kernel) invalid return type for '_nested.Eq_1.refl' -/
#guard_msgs in
inductive PEqA : Prop where
  | mk : @Eq Prop PEqA (∀ p : Prop, p) → PEqA

/--
error: (kernel) invalid nested inductive datatype 'Eq', nested inductive datatypes parameters cannot contain local variables.
-/
#guard_msgs in
inductive PEqL : Prop where
  | mk : (x : PEqL) → @Eq PEqL x x → PEqL

#guard_msgs in
inductive CtlN : Type where
  | mk : @Eq Nat Nat.zero Nat.zero → CtlN

end Lean4

/-! ## IxCK's installer -/

open _root_.Ix.Kernel

abbrev E := Expr .source
abbrev K := Key .source

def key (n : Lean.Name) : K := .id (Name.ofLeanName n)
def pi (t b : E) : E := .forallE t b BinderMeta.leanNever
def lam (t b : E) : E := .lam t b BinderMeta.leanNever
def c (k : K) (us : List Level := []) : E := .const k us
def app (f a : E) : E := .app f a
def prop : E := .sort .zero
def type0 : E := .sort (.succ .zero)
/-- `@Eq.{u} α a b`. -/
def eqAt (u : Level) (α a b : E) : E := app (app (app (c eqName [u]) α) a) b

/-- `Eq` and `Nat`, installed from their pins. -/
def basisEnv : Except (CheckError .source) (Env .source) :=
  checkDeclsU .verified (pureOps .verified) []
    [(.indDecl (BasisKind.decls .eqK) 2, none), (.indDecl (BasisKind.decls .natK) 0, none)]

/-- The installed `Eq` stores Lean's block fields. -/
def eqCaps? : Option (IndCaps .source) :=
  match basisEnv with
  | .ok env => match env.find? eqName with
    | some (.indInfo _ caps) => some caps
    | _ => none
  | .error _ => none

#guard (eqCaps?.map fun caps => (caps.all, caps.nparams, caps.ctors)) ==
  some ([eqName], 2, [eqReflName])

/-- A term annotated as a front end stores it; the term itself where annotation fails. -/
def ann (env : Env .source) (e : E) : E :=
  match annotateCore .verified env checkFuel 0 e with
  | .ok e' => e'
  | .error _ => e

def annCV (env : Env .source) (cv : ConstantVal .source) : ConstantVal .source :=
  { cv with type := ann env cv.type }

/-- The block annotated: formers over `env`, constructors over the formers, recursors over
the constructors, rule right-hand sides over the recursor. -/
def annBlock (env : Env .source) (block : List (ConstantInfo .source)) :
    List (ConstantInfo .source) :=
  let inds := block.filterMap fun
    | .indInfo cv caps => some (ConstantInfo.indInfo (annCV env cv) caps)
    | _ => none
  let env₁ : Env .source := ⟨inds ++ env.consts⟩
  let ctors := block.filterMap fun
    | .ctorInfo cv nP nF => some (ConstantInfo.ctorInfo (annCV env₁ cv) nP nF)
    | _ => none
  let env₂ : Env .source := ⟨ctors ++ env₁.consts⟩
  let recs := block.filterMap fun
    | .recInfo cv mI rP rules =>
      let cv' := annCV env₂ cv
      let self : Env .source := ⟨.recInfo cv' mI rP rules :: env₂.consts⟩
      some (ConstantInfo.recInfo cv' mI rP (rules.map fun r => { r with rhs := ann self r.rhs }))
    | _ => none
  inds ++ ctors ++ recs

/-- The installer's verdict on a block over `basisEnv`, with its stored records (each
constructor record's type is the annotated constructor's). -/
def install (block : List (ConstantInfo .source)) (recs : BlockRecords .source) : String :=
  match basisEnv with
  | .error e => s!"basis: {CheckError.render toString e}"
  | .ok env =>
    let block := annBlock env block
    let ctorTys := block.filterMap fun | .ctorInfo cv _ _ => some cv.type | _ => none
    let recs := { recs with ctors := recs.ctors.map fun cs => cs.zipIdx.map fun (r, i) =>
      { r with type := ctorTys.getD i r.type } }
    match checkDeclU .verified (pureOps .verified) [] env (.indDecl block 0) (some recs) with
    | .ok _ => "accept"
    | .error e => s!"refuse: {CheckError.render toString e}"

/-- A one-member, one-constructor block `T` with a one-field constructor `T.mk : F → T` and
the recursor `T.rec : (motive : T → Sort u) → ((f : F) → motive (T.mk f)) → (t : T) → motive t`
(`lps` its level parameters, `s` the motive's sort). -/
def oneField (T : Lean.Name) (sort : E) (F : E) (lps : List LevelParam) (s : E) :
    List (ConstantInfo .source) :=
  let t := c (key T)
  let mk := c (key (T ++ `mk))
  let motiveTy := pi t s
  let minorTy := pi F (app (.bvar 1) (app mk (.bvar 0)))
  [.indInfo ⟨key T, [], sort⟩ {},
   .ctorInfo ⟨key (T ++ `mk), [], pi F t⟩ 0 1,
   .recInfo ⟨key (T ++ `rec), lps, pi motiveTy (pi minorTy (pi t (app (.bvar 2) (.bvar 0))))⟩ 2 2
     [{ ctor := key (T ++ `mk), nfields := 1, ctorParams := 0, fire := .inert,
        rhs := lam motiveTy (lam minorTy (lam F (app (.bvar 1) (.bvar 0)))) }]]

/-- The records of a `oneField` block. -/
def oneFieldRecords (lvls : Nat) : BlockRecords .source :=
  { inds := [⟨false, 0, 0, 0⟩], ctors := [[⟨false, 0, 0, 0, 1, .sort .zero⟩]],
    recs := [⟨false, false, lvls, 0, 0, 1, 1, [1]⟩] }

/-- `PEqA`, with a stub recursor (one motive, no auxiliary one). -/
def peqA : List (ConstantInfo .source) :=
  oneField `PEqA prop (eqAt (.succ .zero) prop (c (key `PEqA)) (pi prop (.bvar 0))) [] prop

#guard install peqA (oneFieldRecords 0) ==
  "refuse: invalid: nested positivity: invalid return type — a constructor's result index mentions the block"

/-- `PEqL`, with a stub recursor. -/
def peqL : List (ConstantInfo .source) :=
  let T := c (key `PEqL)
  let mk := c (key `PEqL.mk)
  let motiveTy := pi T prop
  let minorTy := pi T (pi (eqAt .zero T (.bvar 0) (.bvar 0))
    (app (.bvar 2) (app (app mk (.bvar 1)) (.bvar 0))))
  [.indInfo ⟨key `PEqL, [], prop⟩ {},
   .ctorInfo ⟨key `PEqL.mk, [], pi T (pi (eqAt .zero T (.bvar 0) (.bvar 0)) T)⟩ 0 2,
   .recInfo ⟨key `PEqL.rec, [], pi motiveTy (pi minorTy (pi T (app (.bvar 2) (.bvar 0))))⟩ 2 2
     [{ ctor := key `PEqL.mk, nfields := 2, ctorParams := 0, fire := .inert,
        rhs := lam motiveTy (lam minorTy (lam T (lam (eqAt .zero T (.bvar 0) (.bvar 0))
          (app (app (.bvar 2) (.bvar 1)) (.bvar 0))))) }]]

def peqLRecords : BlockRecords .source :=
  { inds := [⟨false, 0, 0, 0⟩], ctors := [[⟨false, 0, 0, 0, 2, .sort .zero⟩]],
    recs := [⟨false, false, 0, 0, 0, 1, 1, [2]⟩] }

#guard install peqL peqLRecords ==
  "refuse: invalid: nested positivity: nested inductive datatypes parameters cannot contain local variables"

/-- `CtlN`, with Lean's recursor (`CtlN.rec.{u}`, motive into `Sort u`). -/
def ctlN : List (ConstantInfo .source) :=
  oneField `CtlN type0 (eqAt (.succ .zero) (c natName) (c natZeroName) (c natZeroName)) [0] (.sort (.param 0))

#guard install ctlN (oneFieldRecords 1) == "accept"

end Tests.Ix.Kernel.NestedThroughBasis
