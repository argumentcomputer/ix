module

public import IxCK.Kernel.Inductives.NativeParts
public import IxCK.Kernel.Inductives.SumInstall
public import IxCK.Kernel.Basis.Names

@[expose] public section

/-!
# Positivity through containers: the walk's vocabulary

The definitions the positivity derivation (`Verify/Inductives/PosDeriv.lean`)
states its rules with: the walk's keys and holes, the block context, the
occurrence test, the whole-application abstraction of a constructor type at
a key, and the container lookups.

The container lookups read a stored inductive's recorded block, parameter
count and constructor list from its `IndCaps` (`all`, `nparams`, `ctors`).
-/

namespace Ix.Kernel

variable {md : Mode}

/-- Does a member or a hole occur in `e`? Member constants, and the hole
variables `lo ..< hi`; a free variable's annotation is not looked into and a
`.proj` node's structure key is no occurrence. -/
def Expr.nestOcc (names : List (Key md)) (lo hi : Nat) : Expr md → Bool
  | .bvar _ => false
  | .sort _ => false
  | .lit _ => false
  | .fvar i _ => decide (lo ≤ i ∧ i < hi)
  | .const n _ => names.contains n
  | .app f a => nestOcc names lo hi f || nestOcc names lo hi a
  | .lam ty body _ => nestOcc names lo hi ty || nestOcc names lo hi body
  | .forallE ty body _ => nestOcc names lo hi ty || nestOcc names lo hi body
  | .letE ty val body _ =>
    nestOcc names lo hi ty || nestOcc names lo hi val || nestOcc names lo hi body
  | .proj _ _ sub => nestOcc names lo hi sub

/-- Instantiate the leading `Π` binders of `e` at `args`, in order. -/
def instPisWith : List (Expr md) → Expr md → Option (Expr md)
  | [], e => some e
  | a :: as, .forallE _ body _ => instPisWith as (body.instantiate1 a)
  | _ :: _, _ => none

/-- A container instantiation `C.{lvls} Ds`, its parameters scoped at the
block's canonical parameter variables. -/
structure NestKey (md : Mode) where
  cname : Key md
  lvls : List Level
  ds : List (Expr md)
  deriving DecidableEq, Inhabited

/-- A hole of the walk: the instantiation it stands for, and the first hole
index of its frame. -/
structure NestHole (md : Mode) where
  key : NestKey md
  base : Nat
  deriving DecidableEq, Inhabited

/-- The field's kind as the run found it. -/
inductive NestFieldKind where
  | ordinary
  | recursive (tgt : Nat)
  | reflexive (tgt : Nat)
  | inProgress
  | nested (refl : Bool)
  deriving DecidableEq, Inhabited

/-- A constructor's walked normal form, recorded: the constructor, the
levels and parameters of the class it builds, and its field telescope as the
walk normalised it, read back. -/
structure NestCtorNf (md : Mode) where
  ctor : Key md
  lvls : List Level
  ds : List (Expr md)
  ty : Expr md
  deriving Inhabited

/-- The block, as the walk needs it. -/
structure NestCtx (md : Mode) where
  names : List (Key md)
  lps : List LevelParam
  nP : Nat
  nIdxs : List Nat
  params : List (Expr md)
  sort : Level
  find? : Key md → Option (ConstantInfo md)

/-- A stored constant's entry as a constructor of `C`. -/
def nestCtorEntry (C : Key md) : ConstantInfo md → Option (ConstantVal md × Nat × Nat)
  | .ctorInfo cv nPc nF =>
    match cv.type.stripPis (nPc + nF) with
    | some (_, body) =>
      match body.getAppFn with
      | .const n _ => if n == C then some (cv, nPc, nF) else none
      | _ => none
    | none => none
  | _ => none

/-- The constructors of the inductive `C` and its parameter count, read from `C`'s stored
record. `caps.ctors` is taken as `C`'s complete constructor list (each name resolved to its
stored constructor by `nestCtorEntry`), and `caps.nparams` is the parameter count when that list
is empty. Nothing here checks that the list is complete; a record listing fewer constructors than
the type has would hide its nested occurrences from the walk.

It is complete because of how records get into the environment. Every `.indInfo` is stored
either by `consBlockInds`, with `blockCapsAt` of its own checked block (so `ctors` is that
member's constructors in order, `nparams` the block's parameter count and `all` its formers), or
by `installBasisDecl` from a basis pin. A pinned former lists its own constructors, except
`Quot`, which lists none and which the walk refuses by name. No later install changes a stored
constant: every installer checks that its names are fresh and conses the new constants in
front. -/
def nestContainer (ctx : NestCtx md) (C : Key md) :
    Option (Nat × List (ConstantVal md × Nat)) :=
  match ctx.find? C with
  | some (.indInfo _ caps) =>
    let cs := caps.ctors.filterMap fun n => (ctx.find? n).bind (nestCtorEntry C)
    match cs with
    | [] => some (caps.nparams, [])
    | (_, nPc, _) :: _ => some (nPc, cs.map fun c => (c.1, c.2.2))
  | _ => none

/-- Every constructor the stored record of `I` lists is stored as a constructor of `I`
(`nestCtorEntry`), so `nestContainer`'s `filterMap` drops none of them. A dropped
constructor would make the container's constructor list depend on which names happen to be
stored, not on the record. -/
def nestCtorsResolved (find? : Key md → Option (ConstantInfo md)) (I : Key md) : Bool :=
  match find? I with
  | some (.indInfo _ caps) => caps.ctors.all fun n => ((find? n).bind (nestCtorEntry I)).isSome
  | _ => true

/-- The first hole-free variable index under `nf` frames. -/
def NestCtx.hiAt (ctx : NestCtx md) (nf : Nat) : Nat := ctx.nP + ctx.names.length + nf

/-- The root frame's entries. -/
def NestCtx.rootHoles (ctx : NestCtx md) : List (NestHole md) :=
  ctx.names.map fun n => ⟨⟨n, ctx.lps.map .param, ctx.params⟩, ctx.nP⟩

/-- The hole `i`'s entry under the frames `prog`. -/
def nestHoleAt (ctx : NestCtx md) (prog : List (NestHole md)) (i : Nat) :
    Option (NestHole md) :=
  if ctx.nP ≤ i then (ctx.rootHoles ++ prog.reverse)[i - ctx.nP]? else none

/-- Replace the free variables `f` maps (annotations not descended into). -/
def Expr.replaceFVars (f : Nat → Option (Expr md)) : Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar i ty => (f i).getD (.fvar i ty)
  | .sort u => .sort u
  | .const n us => .const n us
  | .app a b => .app (replaceFVars f a) (replaceFVars f b)
  | .lam ty body m => .lam (replaceFVars f ty) (replaceFVars f body) m
  | .forallE ty body m => .forallE (replaceFVars f ty) (replaceFVars f body) m
  | .letE ty v body l => .letE (replaceFVars f ty) (replaceFVars f v) (replaceFVars f body) l
  | .lit l => .lit l
  | .proj s i e => .proj s i (replaceFVars f e)

/-- Every hole read back as the whole application it stands for. -/
def nestHoleImg (ctx : NestCtx md) : List (NestHole md) → Nat → Option (Expr md)
  | [], i =>
    if ctx.nP ≤ i ∧ i < ctx.hiAt 0 then
      some (Expr.mkAppN (.const (ctx.names.getD (i - ctx.nP) default) (ctx.lps.map .param))
        ctx.params)
    else none
  | h :: prog, i =>
    if i = ctx.hiAt prog.length then
      some (Expr.mkAppN (.const h.key.cname h.key.lvls)
        (h.key.ds.map (·.replaceFVars (nestHoleImg ctx prog))))
    else nestHoleImg ctx prog i

/-- `e` is a constant applied to exactly the placeholder variables
`fvar b, …, fvar (b + n - 1)`: the constant's key and levels. -/
def Expr.phApp? (b : Nat) : Expr md → Nat → Option (Key md × List Level)
  | .const c us, 0 => some (c, us)
  | .app f (.fvar j _), n + 1 => if j = b + n then phApp? b f n else none
  | _, _ => none

/-- The hole a whole application is replaced by. -/
def Expr.appHole? (f : Key md → List Level → Option (Expr md)) (b n : Nat) (e : Expr md) :
    Option (Expr md) :=
  (e.phApp? b n).bind fun p => f p.1 p.2

/-- The whole-application replacement, pre-order. -/
def Expr.replaceApps (f : Key md → List Level → Option (Expr md)) (b n : Nat) :
    Expr md → Expr md
  | .app a x => ((Expr.app a x).appHole? f b n).getD
      (.app (replaceApps f b n a) (replaceApps f b n x))
  | .const c us => ((Expr.const c us).appHole? f b n).getD (.const c us)
  | .lam t body m => .lam (replaceApps f b n t) (replaceApps f b n body) m
  | .forallE t body m => .forallE (replaceApps f b n t) (replaceApps f b n body) m
  | .letE t v body l =>
    .letE (replaceApps f b n t) (replaceApps f b n v) (replaceApps f b n body) l
  | .proj s i x => .proj s i (replaceApps f b n x)
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i ty
  | .sort u => .sort u
  | .lit l => .lit l

/-- The canonical parameter variables `fvar 0, …, fvar (n - 1)`. -/
def nestPhs (n : Nat) : List (Expr md) := (List.range n).map fun i => .fvar i (.sort .zero)

/-- The canonical whole-application substitution of the group `names`. -/
def nestCanonSub (names : List (Key md)) (us : List Level) (n : Nat) :
    Key md → List Level → Option (Expr md) :=
  fun c v => if v == us then (names.findIdx? (· == c)).map fun m => .fvar (n + m) (.sort .zero)
    else none

/-- A stored constructor type, canonically abstracted. -/
def nestCanonCrest (names : List (Key md)) (us : List Level) (n : Nat) (cty : Expr md) :
    Option (Expr md) :=
  (instPisWith (nestPhs n) cty).map (·.replaceApps (nestCanonSub names us n) 0 n)

/-- The variable replacement of a key. -/
def nestKeyMap (ds holes : List (Expr md)) : Nat → Option (Expr md) :=
  fun i => if i < ds.length then ds[i]? else holes[i - ds.length]?

/-- A stored constructor type at a key. -/
def nestCrest (names : List (Key md)) (us : List Level) (ds holes : List (Expr md))
    (cty : Expr md) : Option (Expr md) :=
  (nestCanonCrest names us ds.length cty).map (·.replaceFVars (nestKeyMap ds holes))

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

/-- The instantiation's type former, checked as Lean's kernel checks
the auxiliary type before the block exists.

The instantiation's sort must equal the block's. Lean v4.34.1 adds the
auxiliary type to the block and compares the sorts with `is_equivalent`
(`inductive.cpp:293`), which is syntactic equality or equality of normal
forms (`level.cpp:518`); this check uses the kernel's own
`Level.isEquiv`, which decides semantic equality and so accepts every pair
Lean accepts. An exhausted comparison is an internal error, never an
accept. -/
def nestInstType (ctx : NestCtx md) (hi : Nat) (key : NestKey md) : m (Nat × Expr md) := do
  let cvC ← unwrapOr (match ctx.find? key.cname with
      | some (.indInfo cv _) => some cv
      | _ => none)
    (.internal "nested positivity: container vanished")
  unless key.lvls.length = cvC.levelParams.length do
    throw (.invalid "nested positivity: incorrect number of universe levels")
  unless (cvC.type.stripPis key.ds.length).isSome do
    throw (.invalid "nested positivity: the container's type does not bind its parameters")
  let ty ← unwrapOr (instPisWith key.ds
      (cvC.type.instantiateLevelParams cvC.levelParams key.lvls))
    (.invalid "nested positivity: the container's type does not bind its parameters")
  let s ← unwrapOr (match ty.piBinders.2 with
      | .sort s => some s
      | _ => none)
    (.invalid "nested positivity: the container's type is not a telescope ending in a sort")
  if ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP hi) then
    throw (.invalid "nested positivity: a container's index telescope mentions the block")
  unless ← liftFueled "level comparison" (Level.isEquiv s ctx.sort) do
    throw (.invalid "nested positivity: mutually inductive types must live in the same universe")
  pure (ty.piBinders.1.length, ty)

/-- Default level equivalence check via `Level.isEquiv`. -/
def defaultEqLvl (l r : Level) : m Bool :=
  liftFueled "level comparison" (Level.isEquiv l r)

/-- Parameterized `nestInstType` taking an arbitrary level equivalence check `eqLvl`. -/
def nestInstTypeAt (eqLvl : Level → Level → m Bool) (ctx : NestCtx md) (hi : Nat)
    (key : NestKey md) : m (Nat × Expr md) := do
  let cvC ← unwrapOr (match ctx.find? key.cname with
      | some (.indInfo cv _) => some cv
      | _ => none)
    (.internal "nested positivity: container vanished")
  unless key.lvls.length = cvC.levelParams.length do
    throw (.invalid "nested positivity: incorrect number of universe levels")
  unless (cvC.type.stripPis key.ds.length).isSome do
    throw (.invalid "nested positivity: the container's type does not bind its parameters")
  let ty ← unwrapOr (instPisWith key.ds
      (cvC.type.instantiateLevelParams cvC.levelParams key.lvls))
    (.invalid "nested positivity: the container's type does not bind its parameters")
  let s ← unwrapOr (match ty.piBinders.2 with
      | .sort s => some s
      | _ => none)
    (.invalid "nested positivity: the container's type is not a telescope ending in a sort")
  if ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP hi) then
    throw (.invalid "nested positivity: a container's index telescope mentions the block")
  unless ← eqLvl s ctx.sort do
    throw (.invalid "nested positivity: mutually inductive types must live in the same universe")
  pure (ty.piBinders.1.length, ty)

theorem nestInstType_eq_at (ctx : NestCtx md) (hi : Nat) (key : NestKey md) :
    nestInstType (m := m) ctx hi key = nestInstTypeAt (m := m) defaultEqLvl ctx hi key := rfl

/-- A constructor's result is headed by a variable. -/
def nestResHead (e : Expr md) : Bool :=
  match e.getAppFn with
  | .fvar .. => true
  | _ => false

/-- The recorded block of the inductive `C`: `[]` when none is recorded. -/
def nestBlockOf (ctx : NestCtx md) (C : Key md) : List (Key md) :=
  match ctx.find? C with
  | some (.indInfo _ caps) => caps.all
  | _ => []

/-- A frame's group-mates: every other member of `C`'s recorded block, once. -/
def nestFrameMates (ctx : NestCtx md) (C : Key md) : List (Key md) :=
  (nestBlockOf ctx C).eraseDups.filter (· != C)

/-- A frame hole's full arity: its container member's type's binder count. -/
def nestArity (ctx : NestCtx md) (C : Key md) : Nat :=
  match ctx.find? C with
  | some (.indInfo cv _) => cv.type.piBinders.1.length
  | _ => 0

/-- The members' holes at the canonical parameters. -/
def nestHoles (ctx : NestCtx md) : Option (List (Expr md)) :=
  (List.range ctx.names.length).mapM fun mm =>
    match ctx.find? (ctx.names.getD mm default) with
    | some (.indInfo cv _) => (instPisWith ctx.params cv.type).map (.fvar (ctx.nP + mm) ·)
    | _ => none

/-- A frame constructor's walked normal form, in the run's representation:
the frame's holes moved back to their instantiations. -/
def nestCtorNf (ctx : NestCtx md) (prog : List (NestHole md)) (hi : Nat) (us : List Level)
    (ds : List (Expr md)) (cv : ConstantVal md) (nds : List (Expr md × BinderMeta))
    (cur : Expr md) : NestCtorNf md :=
  ⟨cv.name, us, ds.map (·.replaceFVars (nestHoleImg ctx prog)),
    (closeTelescope nds hi cur).replaceFVars (nestHoleImg ctx prog)⟩

end Ix.Kernel
