module

public import IxCK.Kernel.Inductives.WrapCheck

@[expose] public section

/-! # A stored recursor against the generated one, with Lean's annotation consumption

Lean's kernel gives every local it creates while building a recursor the type
`consumeTypeAnnotations` of its domain (`inductive.cpp`, `mk_local_decl`): at the head, and
repeatedly, `optParam α d` and `autoParam α d` become `α`, and `outParam α` and
`semiOutParam α` become `α`, each recognised by name and exact arity. The locals are the
parameters, the indices (of the recursor and of each motive), the fields of each minor premise
and of each rule, and the binders of each inductive hypothesis (in the minor premise's type and
in the rule's `λ`s over them). The type and the rules are built from the same locals, so they
consume at the same positions in the same way. Nothing else is consumed.

IxCK's generator keeps the wrappers. `leanRecEq` compares a stored recursor (type and rules'
right-hand sides, as stored) with the generated one and builds the terms the installer stores:

* **Positions** (`LeanPos`). The walk follows the recursor's shape (`LeanRecShape`): at a
  consumption position the generated domain may lose wrapper layers (`leanDom`); everywhere else
  the two terms are compared node by node (`leanPlain`).
* **Wrappers.** In Source mode (`Mode.source`) a wrapper is one of Lean's four names at its
  arity, and consumption is mandatory, as in Lean (`consumeLeanAll`). In the address modes a
  wrapper is one of three pinned content addresses (`wrapperPins`) at its arity; content
  addressing gives every constant with a wrapper's content the wrapper's address, and Lean keeps
  those it does not know by name, so each layer may be kept or consumed. Each consumed layer must
  be stored as the identity on its first argument (`wrapperArity`, through `consumeWrapper`);
  otherwise the walk declines (`LeanRecFail.shape`).
* **One choice per position.** Each rule's consumption depths must be the type's at the same
  locals: its λ-prefix the type's prefix, its fields and the `λ`s over its inductive
  hypotheses' binders the depths of its minor premise in the type.
* **Elsewhere** levels are compared by `Level.isEquiv` and must mention only the recursor's level
  parameters; bound variables, constants, literals and projections are compared as they are;
  binder names and binder info are free. A free variable on either side differs.
* **`let`s.** Lean's recursors keep the `let`s of the declared terms they are built from, while
  the generated ones, built from annotated terms, are let-free. When the block's declared terms
  carry a `let` (`LeanRecShape.lets`), a stored `let` met during the walk is compared by its
  ζ-reduct (`zetaLets`), node by node; at a consumption position a stored domain that is a `let`
  may match after any number of consumed layers, in Source mode too, since Lean's consumption
  stops at the `let`. Whether each stored `let` is the declared one is checked separately, against
  the declared terms (`checkStoredLets`, `BlockTail.lean`). Otherwise a stored `let` differs.
* **What is built**: the stored term, with every binder's zero-ness datum (`BinderMeta.pw`) the
  generated binder's at the same position (the stored terms carry the reader's placeholder). At
  a consumed domain the binder keeps the generated datum: a wrapper is the identity on types.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Key Expr Level LevelParam ConstantInfo Mode)

/-! ## The wrapper constants -/

/-- The content address of `optParam` (and of every constant with its content, such as
`Lean.Order.FlatOrder`). -/
def optParamPin : Address := ⟨⟨#[
  0xa5, 0xe5, 0x85, 0xb2, 0x4b, 0xe6, 0x5d, 0x08, 0x93, 0xec, 0x8e, 0x91, 0x5d, 0x2d, 0x9b, 0x95,
  0x70, 0x88, 0x44, 0x52, 0xd8, 0xf4, 0x02, 0xf2, 0x66, 0x09, 0xcc, 0x4e, 0x64, 0xd8, 0x9c, 0xcc]⟩⟩

/-- The content address of `outParam`, which is also `semiOutParam`'s. -/
def outParamPin : Address := ⟨⟨#[
  0xd8, 0x2c, 0x30, 0xca, 0x17, 0x70, 0xfb, 0x9f, 0x39, 0xe6, 0xd5, 0x6b, 0x73, 0xfb, 0x1c, 0x61,
  0xbd, 0xa1, 0x1b, 0x41, 0xc0, 0x1d, 0x17, 0xd3, 0x0a, 0xf8, 0xe4, 0x78, 0x4d, 0xa4, 0x4d, 0x72]⟩⟩

/-- The content address of `autoParam`. -/
def autoParamPin : Address := ⟨⟨#[
  0x6d, 0x0b, 0x06, 0xe6, 0xc4, 0xc5, 0xa1, 0xaa, 0x45, 0x98, 0xc0, 0x55, 0xa6, 0x13, 0xc4, 0x89,
  0x67, 0x95, 0xbd, 0x04, 0x10, 0x6e, 0x2f, 0x4e, 0xd7, 0x97, 0xe1, 0x5d, 0xda, 0x85, 0x8c, 0xbc]⟩⟩

/-- The pinned wrapper addresses: `optParam`'s, `outParam`'s (also `semiOutParam`'s) and
`autoParam`'s. -/
def wrapperPins : List Address := [optParamPin, outParamPin, autoParamPin]

/-- **Lean's arity of a wrapper constant**: in Source mode by name (`outParam` and
`semiOutParam` 1, `optParam` and `autoParam` 2), in the address modes by pinned address; `none`
for every other key. -/
def wrapperPinArity : {md : Mode} → Key md → Option Nat
  | .source, .id n =>
    if n == Ix.Kernel.Role.topName "outParam" || n == Ix.Kernel.Role.topName "semiOutParam" then some 1
    else if n == Ix.Kernel.Role.topName "optParam" || n == Ix.Kernel.Role.topName "autoParam" then some 2
    else none
  | .anon, .id a | .meta, .id a =>
    if a == outParamPin then some 1
    else if a == optParamPin || a == autoParamPin then some 2
    else none
  | _, _ => none

/-- `w` is one of the wrapper constants (by name in Source mode, by pinned address otherwise). -/
def isPinnedWrapper (w : Key md) : Bool := (wrapperPinArity w).isSome

/-- Some constant of `e` is a wrapper constant, at any position and any arity. -/
def hasPinnedWrapper : Expr md → Bool
  | .const w _ => isPinnedWrapper w
  | .fvar _ t => hasPinnedWrapper t
  | .app f a => hasPinnedWrapper f || hasPinnedWrapper a
  | .lam t b _ => hasPinnedWrapper t || hasPinnedWrapper b
  | .forallE t b _ => hasPinnedWrapper t || hasPinnedWrapper b
  | .letE t v b _ => hasPinnedWrapper t || hasPinnedWrapper v || hasPinnedWrapper b
  | .proj _ _ e => hasPinnedWrapper e
  | .bvar _ | .sort _ | .lit _ => false

/-- `t` is a wrapper constant applied to exactly Lean's arity (`isAppOfArity`): Lean consumes
it, whatever the constant's definition. -/
def leanWrapperHead (t : Expr md) : Bool :=
  match t.getAppFn, t.getAppArgs with
  | .const w _, _ :: rest => wrapperPinArity w == some (rest.length + 1)
  | _, _ => false

/-- **One layer of Lean's consumption**: a wrapper constant at Lean's arity, stored as the
identity on its first argument at that arity, leaves its first argument (`consumeWrapper`
restricted to the wrapper constants). `none` otherwise. -/
def consumeLeanOnce (find? : Key md → Option (ConstantInfo md)) (t : Expr md) :
    Option (Expr md) :=
  match t.getAppFn, t.getAppArgs with
  | .const w _, a :: rest =>
    if wrapperPinArity w == some (rest.length + 1) &&
        wrapperArity find? w == some (rest.length + 1) then some a
    else none
  | _, _ => none

/-- `consumeLeanAll` at a budget of layers. -/
def consumeLeanAllF (find? : Key md → Option (ConstantInfo md)) :
    Nat → Expr md → Option (Expr md × Nat)
  | 0, t => if leanWrapperHead t then none else some (t, 0)
  | fuel + 1, t =>
    if leanWrapperHead t then
      match consumeLeanOnce find? t with
      | some a => (consumeLeanAllF find? fuel a).map fun (b, k) => (b, k + 1)
      | none => none
    else some (t, 0)

/-- **Lean's full consumption** (`consumeTypeAnnotations`) and the number of layers removed.
`none` when a layer Lean consumes is not stored as the identity, which IxCK cannot read as a
consumption. -/
def consumeLeanAll (find? : Key md → Option (ConstantInfo md)) (t : Expr md) :
    Option (Expr md × Nat) :=
  consumeLeanAllF find? (exprSize t) t

/-! ## The comparison -/

/-- Why a stored recursor is refused: it differs from every recursor Lean builds from these
declarations (`differ`); a level comparison is undecided, a stored level names a parameter the
recursor does not have, or the walk ran out of budget (`undecided`); a wrapper Lean consumes is
not stored as the identity (`shape`). -/
inductive LeanRecFail where
  | differ
  | undecided
  | shape
  deriving DecidableEq, Repr, Inhabited

/-- Both comparisons, `differ` first: a difference anywhere settles the verdict. -/
def leanBoth : Except LeanRecFail α → Except LeanRecFail β → Except LeanRecFail (α × β)
  | .ok a, .ok b => .ok (a, b)
  | .error .differ, _ => .error .differ
  | _, .error .differ => .error .differ
  | .error e, _ => .error e
  | _, .error e => .error e

/-- A stored level against the generated one: equivalent, and mentioning only `lps`. Returns
the stored level. -/
def leanLevel (lps : List LevelParam) (u v : Level) : Except LeanRecFail Level :=
  match Level.isEquiv u v with
  | some true => if v.allParamsDefined lps then .ok v else .error .undecided
  | some false => .error .differ
  | none => .error .undecided

/-- `leanLevel` pointwise; lists of different lengths differ. -/
def leanLevels (lps : List LevelParam) : List Level → List Level → Except LeanRecFail (List Level)
  | [], [] => .ok []
  | u :: us, v :: vs =>
    (leanBoth (leanLevel lps u v) (leanLevels lps us vs)).map fun (w, ws) => w :: ws
  | _, _ => .error .differ

/-- **Node by node** (no consumption): the generated term `g` against the stored term `d`,
building the stored term with the generated binders' zero-ness data. -/
def leanPlain (lps : List LevelParam) : Expr md → Expr md → Except LeanRecFail (Expr md)
  | .bvar i, .bvar j => if i == j then .ok (.bvar j) else .error .differ
  | .sort u, .sort v => (leanLevel lps u v).map .sort
  | .const n us, .const n' vs =>
    if n == n' then (leanLevels lps us vs).map (.const n') else .error .differ
  | .app f a, .app f' a' =>
    (leanBoth (leanPlain lps f f') (leanPlain lps a a')).map fun (x, y) => .app x y
  | .lam t b m, .lam t' b' m' =>
    (leanBoth (leanPlain lps t t') (leanPlain lps b b')).map fun (x, y) =>
      .lam x y { m' with pw := m.pw }
  | .forallE t b m, .forallE t' b' m' =>
    (leanBoth (leanPlain lps t t') (leanPlain lps b b')).map fun (x, y) =>
      .forallE x y { m' with pw := m.pw }
  | .lit l, .lit l' => if l == l' then .ok (.lit l') else .error .differ
  | .proj s i e, .proj s' i' e' =>
    if s == s' && i == i' then (leanPlain lps e e').map (.proj s' i') else .error .differ
  | _, _ => .error .differ

/-- **The ζ-reduct** of a term: every `let x := v; b` replaced by `b` with `v` substituted. -/
def zetaLets : Expr md → Expr md
  | .letE _ v b _ => (zetaLets b).instantiate1Lift (zetaLets v)
  | .app f a => .app (zetaLets f) (zetaLets a)
  | .lam t b m => .lam (zetaLets t) (zetaLets b) m
  | .forallE t b m => .forallE (zetaLets t) (zetaLets b) m
  | .proj s i e => .proj s i (zetaLets e)
  | e => e

/-- `leanPlain`, where a stored `let` is compared by its ζ-reduct when `z` is set and differs
otherwise. -/
def leanPlainZ (lps : List LevelParam) (z : Bool) : Expr md → Expr md → Except LeanRecFail (Expr md)
  | g, .letE t v b m => if z then leanPlain lps g (zetaLets (.letE t v b m)) else .error .differ
  | .bvar i, .bvar j => if i == j then .ok (.bvar j) else .error .differ
  | .sort u, .sort v => (leanLevel lps u v).map .sort
  | .const n us, .const n' vs =>
    if n == n' then (leanLevels lps us vs).map (.const n') else .error .differ
  | .app f a, .app f' a' =>
    (leanBoth (leanPlainZ lps z f f') (leanPlainZ lps z a a')).map fun (x, y) => .app x y
  | .lam t b m, .lam t' b' m' =>
    (leanBoth (leanPlainZ lps z t t') (leanPlainZ lps z b b')).map fun (x, y) =>
      .lam x y { m' with pw := m.pw }
  | .forallE t b m, .forallE t' b' m' =>
    (leanBoth (leanPlainZ lps z t t') (leanPlainZ lps z b b')).map fun (x, y) =>
      .forallE x y { m' with pw := m.pw }
  | .lit l, .lit l' => if l == l' then .ok (.lit l') else .error .differ
  | .proj s i e, .proj s' i' e' =>
    if s == s' && i == i' then (leanPlainZ lps z e e').map (.proj s' i') else .error .differ
  | _, _ => .error .differ

/-- Is the term a `let`? -/
def isLetE : Expr md → Bool
  | .letE .. => true
  | _ => false

/-- The address modes' domain at a budget of layers: the first depth `k` at which the generated
domain, with `k` wrapper layers consumed, matches the stored one. A depth whose comparison
differs moves one layer down; at most one depth can match, since each layer is a proper subterm
of the one above. -/
def leanDomAddr (find? : Key md → Option (ConstantInfo md)) (lps : List LevelParam) (z : Bool) :
    Nat → Nat → Expr md → Expr md → Except LeanRecFail (Expr md × Nat)
  | 0, _, _, _ => .error .undecided
  | fuel + 1, k, g, d =>
    match leanPlainZ lps z g d with
    | .ok x => .ok (x, k)
    | .error .differ =>
      if leanWrapperHead g then
        match consumeLeanOnce find? g with
        | some a => leanDomAddr find? lps z fuel (k + 1) a d
        | none => .error .shape
      else .error .differ
    | .error e => .error e

/-- **A consumption position**: the generated domain `g` against the stored domain `d`. Source
mode: Lean's full consumption, mandatory, unless `z` is set and the stored domain is a `let`.
Address modes: any number of layers. Returns the built domain and the number of layers
consumed. -/
def leanDom (find? : Key md → Option (ConstantInfo md)) (lps : List LevelParam) (z : Bool)
    (g d : Expr md) : Except LeanRecFail (Expr md × Nat) :=
  match md with
  | .source =>
    if z && isLetE d then leanDomAddr find? lps z (exprSize g + 1) 0 g d
    else
      match consumeLeanAll find? g with
      | some (a, k) => (leanPlainZ lps z a d).map fun x => (x, k)
      | none => .error .shape
  | .anon | .meta => leanDomAddr find? lps z (exprSize g + 1) 0 g d

/-- What a binder's domain is, in the recursor's shape. -/
inductive LeanPos where
  /-- a consumption position: a parameter, an index, a field, an inductive hypothesis's binder -/
  | lean
  /-- compared node by node: a major premise's domain -/
  | plain
  /-- a motive's type `∀ ı⃗ (t : I ı⃗), Sort u`: its index binders are consumption positions -/
  | motive
  /-- a minor premise's type, with `nIh` inductive hypotheses after its fields: its field
  binders are consumption positions, and so are the binders of each hypothesis's type -/
  | minor (nIh : Nat)
  /-- an inductive hypothesis's type `∀ a⃗, motive …`: every binder of the telescope is a
  consumption position -/
  | ih
  deriving DecidableEq, Repr, Inhabited

/-- The number of leading `∀`s. -/
def leadingPis : Expr md → Nat
  | .forallE _ b _ => leadingPis b + 1
  | _ => 0

/-- The number of leading `λ`s. -/
def leadingLams : Expr md → Nat
  | .lam _ b _ => leadingLams b + 1
  | _ => 0

/-- The binders of a motive's type, read off the generated type `t`: the indices, then the
major premise. -/
def motivePos (t : Expr md) : List LeanPos :=
  List.replicate (leadingPis t - 1) .lean ++ [.plain]

/-- The binders of a minor premise's type with `nIh` inductive hypotheses, read off the
generated type `t`: the fields, then the hypotheses. -/
def minorPos (nIh : Nat) (t : Expr md) : List LeanPos :=
  List.replicate (leadingPis t - nIh) .lean ++ List.replicate nIh .ih

/-- The binders of an inductive hypothesis's type, read off the generated type `t`. -/
def ihPos (t : Expr md) : List LeanPos := List.replicate (leadingPis t) .lean

/-- What follows a telescope: compared node by node, or a rule's body, a minor premise applied
to its fields and then to `nIh` inductive hypotheses `λ a⃗, rec …`. -/
inductive LeanEnd where
  | plain
  | spine (nIh : Nat)
  deriving DecidableEq, Repr, Inhabited

mutual

/-- **A telescope**, its binders at the positions `ps` (each a `∀` on both sides or a `λ` on
both sides), then the end `e`. Returns the built term and, per binder, the depths consumed at
the consumption positions its domain holds, in walk order; a rule's body adds one list per
inductive hypothesis. -/
def leanBinders (find? : Key md → Option (ConstantInfo md)) (lps : List LevelParam) (z : Bool) :
    Nat → List LeanPos → LeanEnd → Expr md → Expr md →
      Except LeanRecFail (Expr md × List (List Nat))
  | 0, _, _, _, _ => .error .undecided
  | _ + 1, [], .plain, g, d => (leanPlainZ lps z g d).map fun x => (x, [])
  | fuel + 1, [], .spine n, g, d => leanSpine find? lps z fuel n g d
  | fuel + 1, p :: ps, e, .forallE t b m, .forallE t' b' m' =>
    (leanBoth (leanAt find? lps z fuel p t t') (leanBinders find? lps z fuel ps e b b')).map
      fun ((x, cx), (y, cy)) => (.forallE x y { m' with pw := m.pw }, cx :: cy)
  | fuel + 1, p :: ps, e, .lam t b m, .lam t' b' m' =>
    (leanBoth (leanAt find? lps z fuel p t t') (leanBinders find? lps z fuel ps e b b')).map
      fun ((x, cx), (y, cy)) => (.lam x y { m' with pw := m.pw }, cx :: cy)
  | _ + 1, _ :: _, _, _, _ => .error .differ

/-- **One binder's domain** at position `p`: the built domain and its depths, in walk order. -/
def leanAt (find? : Key md → Option (ConstantInfo md)) (lps : List LevelParam) (z : Bool) :
    Nat → LeanPos → Expr md → Expr md → Except LeanRecFail (Expr md × List Nat)
  | 0, _, _, _ => .error .undecided
  | _ + 1, .lean, t, t' => (leanDom find? lps z t t').map fun (x, k) => (x, [k])
  | _ + 1, .plain, t, t' => (leanPlainZ lps z t t').map fun x => (x, [])
  | fuel + 1, .motive, t, t' =>
    (leanBinders find? lps z fuel (motivePos t) .plain t t').map fun (x, cs) => (x, cs.flatten)
  | fuel + 1, .minor n, t, t' =>
    (leanBinders find? lps z fuel (minorPos n t) .plain t t').map fun (x, cs) => (x, cs.flatten)
  | fuel + 1, .ih, t, t' =>
    (leanBinders find? lps z fuel (ihPos t) .plain t t').map fun (x, cs) => (x, cs.flatten)

/-- **A rule's body** `minor b⃗ v⃗`, its last `n` arguments the inductive hypotheses
`λ a⃗, rec …`, whose `λ`s are consumption positions. Returns the built body and each
hypothesis's depths, left to right. -/
def leanSpine (find? : Key md → Option (ConstantInfo md)) (lps : List LevelParam) (z : Bool) :
    Nat → Nat → Expr md → Expr md → Except LeanRecFail (Expr md × List (List Nat))
  | 0, _, _, _ => .error .undecided
  | _ + 1, 0, g, d => (leanPlainZ lps z g d).map fun x => (x, [])
  | fuel + 1, n + 1, .app f a, .app f' a' =>
    (leanBoth (leanSpine find? lps z fuel n f f')
        (leanBinders find? lps z fuel (List.replicate (leadingLams a) .lean) .plain a a')).map
      fun ((x, cs), (y, cy)) => (.app x y, cs ++ [cy.flatten])
  | _ + 1, _ + 1, _, _ => .error .differ

end

/-- **What the walk reads of a recursor**: the parameter count; per prefix slot after the
parameters, `none` for a motive or `some nIh` for a minor premise with `nIh` inductive
hypotheses; per rule, in constructor order, the slot of its minor premise and its field
count; whether stored `let`s are compared by their ζ-reducts. -/
structure LeanRecShape where
  nP : Nat
  slots : List (Option Nat)
  rules : List (Nat × Nat)
  /-- the block's declared terms carry a `let`: stored `let`s are compared by their ζ-reducts -/
  lets : Bool := false
  deriving Repr, Inhabited

/-- The positions of a prefix slot's binder. -/
def LeanRecShape.slotPos : Option Nat → LeanPos
  | none => .motive
  | some n => .minor n

/-- The positions of the prefix: the parameters, then the slots. -/
def LeanRecShape.prefixPos (sh : LeanRecShape) : List LeanPos :=
  List.replicate sh.nP .lean ++ sh.slots.map LeanRecShape.slotPos

/-- The positions of the recursor type's binders, read off the generated type `t`: the prefix,
the indices, the major premise. -/
def LeanRecShape.typePos (sh : LeanRecShape) (t : Expr md) : List LeanPos :=
  sh.prefixPos ++ List.replicate (leadingPis t - sh.nP - sh.slots.length - 1) .lean ++ [.plain]

/-- The walk's budget for a generated term: enough for every node twice. -/
def leanFuel (g : Expr md) : Nat := 2 * exprSize g + 2

/-- **One rule**: its λ-prefix and fields at Lean's positions, its body a spine of its minor
premise's inductive hypotheses, and its depths the type's (`ct`, per binder of the type): the
prefix's equal, its fields' and hypotheses' those of its minor premise's slot. -/
def leanRule (find? : Key md → Option (ConstantInfo md)) (lps : List LevelParam)
    (sh : LeanRecShape) (ct : List (List Nat)) (r : Nat × Nat) (g d : Expr md) :
    Except LeanRecFail (Expr md) :=
  let (s, nF) := r
  match sh.slots[s]? with
  | some (some nIh) =>
    let rP := sh.nP + sh.slots.length
    match leanBinders find? lps sh.lets (leanFuel g) (sh.prefixPos ++ List.replicate nF .lean)
        (.spine nIh) g d with
    | .ok (x, cr) =>
      if cr.take rP == ct.take rP && (cr.drop rP).flatten == ct.getD (sh.nP + s) [] then .ok x
      else .error .differ
    | .error e => .error e
  | _ => .error .undecided

/-- Every rule, pointwise; lists of different lengths differ. -/
def leanRules (find? : Key md → Option (ConstantInfo md)) (lps : List LevelParam)
    (sh : LeanRecShape) (ct : List (List Nat)) :
    List (Nat × Nat) → List (Expr md) → List (Expr md) → Except LeanRecFail (List (Expr md))
  | [], [], [] => .ok []
  | r :: rs, g :: gs, d :: ds =>
    (leanBoth (leanRule find? lps sh ct r g d) (leanRules find? lps sh ct rs gs ds)).map
      fun (x, xs) => x :: xs
  | _, _, _ => .error .differ

/-- **The stored recursor against the generated one** (see the module docstring): the
generated type `gTy` and right-hand sides `gRhss` against the stored `dTy` and `dRhss`, at the
recursor's level parameters `lps` and shape `sh`. Returns the built type and right-hand sides:
the stored terms with the generated binders' zero-ness data. -/
def leanRecEq (find? : Key md → Option (ConstantInfo md)) (lps : List LevelParam)
    (sh : LeanRecShape) (gTy : Expr md) (gRhss : List (Expr md)) (dTy : Expr md)
    (dRhss : List (Expr md)) : Except LeanRecFail (Expr md × List (Expr md)) :=
  match leanBinders find? lps sh.lets (leanFuel gTy) (sh.typePos gTy) .plain gTy dTy with
  | .ok (ty, ct) => (leanRules find? lps sh ct sh.rules gRhss dRhss).map fun rhss => (ty, rhss)
  | .error e => .error e

end Ix.Kernel.Semantics
