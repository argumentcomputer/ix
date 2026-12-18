module

public import IxCK.Kernel.Inductives.Gate.Syntax

@[expose] public section

/-!
# Gate G3, G4 and G7: Lean's auxiliary types, recursive-field targets, one recursor per class

**G3** mirrors `elim_nested_inductive_fn` (IC:978-1180): Lean's list `A_L` of the nested
auxiliary types of a block, found syntactically in the declared constructor types, and
requires the input recursor family's classes (the motives after the `k` members) to be that
list, in order.

Lean's walk, reproduced step for step:
* the queue starts with the members in stored order; each queued type's constructors are
  processed in order, and types appended while walking are processed after them
  (IC:1156-1176);
* each constructor's first `nP` binders are peeled syntactically (`get_params`, IC:1168;
  fewer is a reject) and the rest is walked by a pre-order `replace` (IC:1134-1136; RF:31-73):
  a node is tested before its children; an application's function part, then its argument;
  a binder's domain, then its body; a `let`'s type, value, body; a projection's argument;
  a node that is replaced is not descended into;
* a node is a nested occurrence when it is an application whose head is an inductive type
  `I` of the environment (not a member), with at least `nparams(I)` arguments, some
  parameter argument of which mentions a member (IC:1023-1055); if then a parameter argument
  mentions a binder of the constructor (a loose bound variable, the parameters being free
  variables in Lean), Lean throws (IC:1052-1053);
* the occurrence's key is `I.{us} Ds`, `Ds` its `nparams(I)` parameter arguments read in the
  block's parameter context (`replace_params`, IC:1079-1081). A key already present is
  reused (IC:1082-1095). Otherwise every type `J` of `I`'s mutual block is copied, in that
  block's order, as a new auxiliary type keyed `J.{us} Ds`, whose type and constructors are
  `J`'s at the levels `us` with its parameters instantiated by `Ds`; a type or constructor
  with fewer than `nparams(I)` syntactic binders is a reject (IC:1057-1063, IC:1097-1127).

**G4** mirrors `is_valid_ind_app` (IC:377-409) as `is_rec_argument` (IC:424-433) applies it
to the end of a recursive field's `whnf` telescope on the auxiliary-rewritten constructor:
the class Lean's recursor calls for that field (IC:679-704, IC:763-784). `auxRewrite`
builds that constructor (Lean's `replace_all_nested`, IC:1131-1136, with the final list);
the installer reduces its fields, with each auxiliary type's key a stuck constant, and asks
`validIndApp` for the class of each telescope's end. It uses the class returned here, not
the class the input's minor premises name.

**G7** requires the input to carry exactly one recursor per class, the recursor at position
`j` eliminating class `j`: Lean declares one recursor per type of the auxiliary declaration
(IC:802-818), and restores the auxiliary ones as `T₀.rec_1, …` in auxiliary order
(IC:1191-1216, IC:1290-1314), which is the layout the Lean-to-Ixon compiler stores
(`recursorFamilyPosition`).

**Correspondence.**
* *Order.* The queue, the traversal order and the copy order are Lean's, and the members are
  taken in stored order: for a block compiled from Lean that is Lean's own order; for a block
  of the Ix frontend it is the order the block is stored in, which is the Lean declaration
  the record denotes.
* *Equality of keys.* Lean deduplicates keys by structural equality (IC:1087), on levels
  as Lean spells them: as declared in the block's constructors, and rebuilt by
  `instantiate_lparams` with `mk_max`/`mk_imax` (LV:81-123, LV:301-336) in copied ones.
  The Lean-to-Ixon compiler stores every level through `canonUniv`, the canonical member of
  its equivalence class, so the stored record is also the record of the declaration whose
  levels are spelt canonically; the walk here is Lean's walk on that declaration: stored
  levels as they are, copied constructors instantiated with Lean's simplification
  (`leanInstExpr`), keys compared structurally (`keyMatch`). Two keys that are equal only
  up to level equivalence are kept apart by Lean on that declaration but may be identified
  by Lean on another declaration with the same stored record, so the walk declines there,
  and a key equal to none is new for every such declaration (Lean's equal keys are
  equivalent). An input whose classes include two equivalent keys (Lean's list on a
  declaration whose spellings `canonUniv` merged) differs from the walk's list and is
  declined, never accepted (`mismatch`). Metadata nodes, which Lean also compares, are not
  stored in Ixon; their absence is the canonical spelling in the same sense.
* *Bound variables.* Lean's parameters are free variables; here they are the bound variables
  of the `nP` peeled binders, and a key's `Ds` are lowered to the parameter context, so a
  loose bound variable in Lean is exactly a variable bound inside the constructor here.
* *The environment.* `lookup I` must describe the inductive type `I` of the environment the
  block is checked in, before the block's members: its parameter count, level parameter
  count and mutual block (`get_all`, each type's declared type and constructor types, in
  order). It must return `none` for anything that is not an inductive type (a definition,
  an axiom, the quotient).
* *G4 and reduction.* Lean reduces the auxiliary-rewritten constructor, and so must the
  installer: a nested occurrence that only reduction exposes (inside a definition's body)
  is not rewritten by Lean, is not a valid application of any class even when its key is
  an auxiliary type's, and makes Lean throw in `check_positivity` (IC:449-450). Reducing
  the declared constructor and matching keys afterwards would call a class there.
  `validIndApp` compares levels structurally, as Lean's `I != m_ind_cnsts[i]`, and
  declines when they are equal to the block's only up to equivalence.

**Circuit twin.** The walk visits each member constructor body and each auxiliary
constructor body once; at each application node one environment lookup and one
member-occurrence test of the parameter arguments, and at a nested occurrence a key
comparison against the auxiliary list so far. The number of auxiliary types is bounded by
the input's motive count (`cap`), so the cost is `O(S · k + N · |A_L| · K)` with `S` the total
size of the walked bodies, `N` the number of nested occurrences and `K` the key size, plus
one level substitution and instantiation per copied type and constructor.
-/

namespace Ix.Kernel.Inductives.Gate

open Ix.Kernel

/-- One type of a container's mutual block, as the environment stores it. -/
structure ContainerMember (md : Mode) where
  key : Key md
  type : Expr md
  ctorTypes : List (Expr md)
  deriving Repr, Inhabited

/-- An inductive type of the environment, seen through its mutual block: `nParams` and
`nLvls` are the block's parameter and level parameter counts, `members` its types in
declaration order (Lean's `get_all`). -/
structure ContainerView (md : Mode) where
  nParams : Nat
  nLvls : Nat
  members : List (ContainerMember md)
  deriving Repr, Inhabited

/-- A nested auxiliary type: the key `head.{lvls} ds` (`ds` in the block's parameter
context, parameter `i` being `bvar (nP - 1 - i)`), its type and its constructor types after
the container's parameters are instantiated (each in the parameter context, the `nP`
parameter binders not written). -/
structure AuxType (md : Mode) where
  head : Key md
  lvls : List Level
  ds : List (Expr md)
  type : Expr md
  ctorBodies : List (Expr md)
  deriving Repr, Inhabited

/-- The field count of each constructor of an auxiliary type (Lean's `nfields`: the
constructor's binders after the block's parameters). -/
def AuxType.ctorFields (a : AuxType md) : List Nat :=
  a.ctorBodies.map piCount

/-- Do two keys agree (head, levels up to equivalence, parameter arguments up to level
equivalence)? -/
def keyEq (h : Key md) (us : List Level) (ds : List (Expr md))
    (h' : Key md) (us' : List Level) (ds' : List (Expr md)) : Option Bool :=
  if h == h' then optAnd (Level.isEquivList us us') (eqListUpToLevels ds ds') else some false

/-- Lean's key equality (IC:1087): structural. `none` when the keys are equal only up to
level equivalence, or the comparison is undecided. -/
def keyMatch (h : Key md) (us : List Level) (ds : List (Expr md))
    (h' : Key md) (us' : List Level) (ds' : List (Expr md)) : Option Bool :=
  if h != h' then some false
  else if decide (us = us') && leanEqList ds ds' then some true
  else
    match keyEq h us ds h' us' ds' with
    | some false => some false
    | _ => none

/-- The position of the key `h.{us} ds` in the auxiliary list (`keyMatch`). -/
def findKey (h : Key md) (us : List Level) (ds : List (Expr md)) :
    List (AuxType md) → Nat → Option (Option Nat)
  | [], _ => some none
  | a :: as, i =>
    match keyMatch h us ds a.head a.lvls a.ds with
    | none => none
    | some true => some (some i)
    | some false => findKey h us ds as (i + 1)

/-- Some expression of the list mentions a member. -/
def anyOcc (names : List (Key md)) : List (Expr md) → Bool
  | [] => false
  | e :: es => occConst names e || anyOcc names es

/-- Some expression of the list has a loose bound variable below `cut`. -/
def anyLooseBelow (cut : Nat) : List (Expr md) → Bool
  | [] => false
  | e :: es => looseBelow cut 0 e || anyLooseBelow cut es

/-- `instantiate_lparams` at the levels `us` (Lean's simplifying instantiation), then
`instantiate_pi_params` (IC:1057-1063): peel `n` binders, instantiate the container's
parameters by `ds`. `none` when there are fewer than `n` binders. The level arity was
checked against the container's (`nLvls`). -/
def instContainer (_nLvls : Nat) (us : List Level) (n : Nat) (ds : List (Expr md))
    (e : Expr md) : Option (Expr md) :=
  (stripPiN n (leanInstExpr us e)).map (instRev ds n 0)

/-- The constructor types of a container type, instantiated. -/
def instContainerCtors (nLvls : Nat) (us : List Level) (n : Nat) (ds : List (Expr md)) :
    List (Expr md) → Option (List (Expr md))
  | [] => some []
  | c :: cs => do
    let b ← instContainer nLvls us n ds c
    let bs ← instContainerCtors nLvls us n ds cs
    pure (b :: bs)

/-- The auxiliary types for one container block (IC:1100-1127), in its order. -/
def copyGroup (nLvls : Nat) (us : List Level) (n : Nat) (ds : List (Expr md)) :
    List (ContainerMember md) → Option (List (AuxType md))
  | [] => some []
  | J :: Js => do
    let ty ← instContainer nLvls us n ds J.type
    let cs ← instContainerCtors nLvls us n ds J.ctorTypes
    let rest ← copyGroup nLvls us n ds Js
    pure ({ head := J.key, lvls := us, ds, type := ty, ctorBodies := cs } :: rest)

/-- The state of the walk: the auxiliary list so far, or the verdict that stopped it. -/
inductive Walk (md : Mode) where
  | ok (aux : List (AuxType md))
  | stop (v : Verdict)
  deriving Repr, Inhabited

/-- Does some container member have key `I`? -/
def groupHas (I : Key md) : List (ContainerMember md) → Bool
  | [] => false
  | J :: Js => J.key == I || groupHas I Js

/-- A nested occurrence `I.{us} args` at depth `d` (IC:1066-1131): reuse its key, or copy
its container's block. -/
def onNested (I : Key md) (us : List Level) (args : List (Expr md)) (view : ContainerView md)
    (d : Nat) (aux : List (AuxType md)) : Walk md :=
  let ds := args.take view.nParams
  if anyLooseBelow d ds then
    .stop (.reject "invalid nested inductive datatype, nested inductive datatypes parameters \
      cannot contain local variables")
  else
    let ds' := ds.map (Expr.lowerBVars d 0)
    match findKey I us ds' aux 0 with
    | none => .stop (.decline "two nested occurrences agree only up to level equivalence; \
        the stored levels do not determine whether Lean identifies them")
    | some (some _) => .ok aux
    | some none =>
      if us.length != view.nLvls then
        .stop (.reject "nested occurrence with the wrong number of universe levels")
      else if !groupHas I view.members then
        .stop (.decline "container view does not list the container itself")
      else
        match copyGroup view.nLvls us view.nParams ds' view.members with
        | none => .stop (.reject "invalid nested inductive datatype, ill-formed declaration")
        | some g => .ok (aux ++ g)

/-- Is the application `e` a nested occurrence (IC:1023-1055)? Its head, levels, arguments
and container view. -/
def nestedApp? (names : List (Key md)) (lookup : Key md → Option (ContainerView md))
    (e : Expr md) : Option (Key md × List Level × List (Expr md) × ContainerView md) :=
  match appHead e with
  | .const I us =>
    if memKey names I then none
    else
      match lookup I with
      | none => none
      | some view =>
        let args := appArgs e
        if view.nParams > args.length then none
        else if anyOcc names (args.take view.nParams) then some (I, us, args, view)
        else none
  | _ => none

/-- The pre-order `replace` walk of one term at depth `d` below the peeled parameters. -/
def scan (names : List (Key md)) (lookup : Key md → Option (ContainerView md)) :
    Nat → Expr md → List (AuxType md) → Walk md
  | d, e@(.app f a), aux =>
    match nestedApp? names lookup e with
    | some (I, us, args, view) => onNested I us args view d aux
    | none =>
      match scan names lookup d f aux with
      | .ok aux => scan names lookup d a aux
      | s => s
  | d, .lam t b _, aux | d, .forallE t b _, aux =>
    match scan names lookup d t aux with
    | .ok aux => scan names lookup (d + 1) b aux
    | s => s
  | d, .letE t v b _, aux =>
    match scan names lookup d t aux with
    | .ok aux =>
      match scan names lookup d v aux with
      | .ok aux => scan names lookup (d + 1) b aux
      | s => s
    | s => s
  | d, .proj _ _ x, aux => scan names lookup d x aux
  | _, .bvar _, aux | _, .fvar _ _, aux | _, .sort _, aux | _, .const _ _, aux
  | _, .lit _, aux => .ok aux

/-- Walk a list of constructor bodies (already peeled of the parameters). -/
def scanAll (names : List (Key md)) (lookup : Key md → Option (ContainerView md)) :
    List (Expr md) → List (AuxType md) → Walk md
  | [], aux => .ok aux
  | b :: bs, aux =>
    match scan names lookup 0 b aux with
    | .ok aux => scanAll names lookup bs aux
    | s => s

/-- Peel `nP` syntactic binders off every constructor type (`get_params`, IC:1168). -/
def peelAll (nP : Nat) : List (Expr md) → Option (List (Expr md))
  | [] => some []
  | t :: ts => do
    let b ← stripPiN nP t
    let bs ← peelAll nP ts
    pure (b :: bs)

/-- The outcome of Lean's walk: the full list, or the list at the point where it grew past
`cap` entries (Lean's list is then longer than `cap`), or a verdict. -/
inductive AuxOutcome (md : Mode) where
  | list (aux : List (AuxType md))
  | overflow (aux : List (AuxType md))
  | stop (v : Verdict)
  deriving Repr, Inhabited

/-- The queue over the auxiliary types, from position `i`. -/
def auxLoop (names : List (Key md)) (lookup : Key md → Option (ContainerView md)) (cap : Nat) :
    Nat → Nat → List (AuxType md) → AuxOutcome md
  | 0, _, _ => .stop (.decline "auxiliary walk out of fuel")
  | fuel + 1, i, aux =>
    if aux.length > cap then .overflow aux
    else
      match aux[i]? with
      | none => .list aux
      | some a =>
        match scanAll names lookup a.ctorBodies aux with
        | .ok aux => auxLoop names lookup cap fuel (i + 1) aux
        | .stop v => .stop v

/-- **Lean's auxiliary list `A_L`** (IC:1148-1179).

* `names`: the member keys in stored order;
* `nP`: the block's parameter count;
* `memberCtors`: each member's declared constructor types, members in stored order;
* `lookup`: the environment's inductive types (see the module docstring);
* `cap`: the input's number of auxiliary classes (its motive count minus `k`); the walk
  stops with `overflow` once Lean's list is known to be longer. -/
def auxList (names : List (Key md)) (nP : Nat) (memberCtors : List (Expr md))
    (lookup : Key md → Option (ContainerView md)) (cap : Nat) : AuxOutcome md :=
  match peelAll nP memberCtors with
  | none => .stop (.reject "invalid inductive datatype declaration, incorrect number of parameters")
  | some bodies =>
    match scanAll names lookup bodies [] with
    | .stop v => .stop v
    | .ok aux => auxLoop names lookup cap (cap + 2) 0 aux

/-! ## The input's classes -/

/-- A class key read off the input: head, levels and parameter arguments in the parameter
context. -/
structure ClassKey (md : Mode) where
  head : Key md
  lvls : List Level
  ds : List (Expr md)
  deriving Repr, Inhabited

/-- The class of a major premise `h.{us} args` at depth `depth` of a recursor type whose
first `nP` binders are the parameters: the head, the levels, and the first `nArgs`
arguments lowered to the parameter context. `none` when an argument mentions a binder past
the parameters. -/
def classOfMajor (nP depth nArgs : Nat) (major : Expr md) : Option (ClassKey md) :=
  match appHead major with
  | .const h us =>
    let ds := (appArgs major).take nArgs
    if ds.length != nArgs || anyLooseBelow (depth - nP) ds then none
    else some { head := h, lvls := us, ds := ds.map (Expr.lowerBVars (depth - nP) 0) }
  | _ => none

/-- The major premise of a motive's type `(is) → (t : C) → Sort u`, with its depth relative
to the motive. -/
def motiveMajor (motiveTy : Expr md) : Option (Expr md × Nat) :=
  let (doms, _) := piDomains motiveTy
  match doms.getLast? with
  | some m => some (m, doms.length - 1)
  | none => none

/-- The classes of the motives `k, …, nM - 1` of a recursor type: each motive's major
premise, read in the parameter context. Member classes are checked to be the members in
order. `none` when the type does not have that shape. -/
def inputClassesGo (names : List (Key md)) (lookup : Key md → Option (ContainerView md))
    (nP k : Nat) : Nat → Nat → Expr md → Option (List (ClassKey md))
  | 0, _, _ => some []
  | n + 1, j, .forallE motiveTy rest _ => do
    let (major, off) ← motiveMajor motiveTy
    let depth := nP + j + off
    let nArgs ← if j < k then pure nP else
      match appHead major with
      | .const h _ => (lookup h).map (·.nParams)
      | _ => none
    let c ← classOfMajor nP depth nArgs major
    if j < k then
      if names[j]? == some c.head then inputClassesGo names lookup nP k n (j + 1) rest
      else none
    else
      let cs ← inputClassesGo names lookup nP k n (j + 1) rest
      pure (c :: cs)
  | _ + 1, _, _ => none

/-- The input's auxiliary classes, read off one recursor type with `nM` motives. -/
def inputClasses (names : List (Key md)) (lookup : Key md → Option (ContainerView md))
    (nP nM : Nat) (recType : Expr md) : Option (List (ClassKey md)) := do
  let afterParams ← stripPiN nP recType
  inputClassesGo names lookup nP names.length nM 0 afterParams

/-- Does some class of the list have the key of `c` up to level equivalence? -/
def keyAmong (c : ClassKey md) : List (ClassKey md) → Option Bool
  | [] => some false
  | d :: ds =>
    match keyEq c.head c.lvls c.ds d.head d.lvls d.ds with
    | none => none
    | some true => some true
    | some false => keyAmong c ds

/-- Two input classes with the same key up to level equivalence (`some true`), none
(`some false`), or undecided. -/
def hasEquivPair : List (ClassKey md) → Option Bool
  | [] => some false
  | c :: cs =>
    match keyAmong c cs with
    | some false => hasEquivPair cs
    | r => r

/-- Pointwise key equality of Lean's list and the input's classes. -/
def sameClasses : List (AuxType md) → List (ClassKey md) → Option Bool
  | [], [] => some true
  | a :: as, c :: cs => optAnd (keyEq a.head a.lvls a.ds c.head c.lvls c.ds) (sameClasses as cs)
  | _, _ => some false

/-- The verdict on a mismatch: a decline when the input has two classes whose keys agree up
to level equivalence (Lean may have kept both), a reject otherwise. -/
def mismatch (input : List (ClassKey md)) : Verdict :=
  match hasEquivPair input with
  | some false => .reject "the recursor's classes are not Lean's auxiliary types"
  | some true => .decline "two auxiliary classes agree up to level equivalence; the stored \
      levels do not determine Lean's auxiliary list"
  | none => .decline "level comparison undecided while comparing auxiliary classes"

/-- **G3.** Lean's auxiliary list, compared with the input's classes as a list.

`recType` is the type of any recursor of the input family (all share the motive telescope;
G6 compares each with the generated one), and `nM` its declared motive count. Returns the
list (for G4, G7, G1 and the generator) when it is the input's. -/
def auxClasses (names : List (Key md)) (nP : Nat) (memberCtors : List (Expr md))
    (lookup : Key md → Option (ContainerView md)) (nM : Nat) (recType : Expr md) :
    Except Verdict (List (AuxType md)) :=
  let k := names.length
  if nM < k then .error (.reject "fewer motives than members")
  else
    match inputClasses names lookup nP nM recType with
    | none => .error (.reject "the recursor's motives do not have the shape of Lean's")
    | some input =>
      match auxList names nP memberCtors lookup (nM - k) with
      | .stop v => .error v
      | .overflow _ => .error (mismatch input)
      | .list aux =>
        match sameClasses aux input with
        | some true => .ok aux
        | some false => .error (mismatch input)
        | none => .error (.decline "level comparison undecided while comparing auxiliary classes")

/-! ## G4: the class of a recursive field -/

/-- Lean's `replace_all_nested` (IC:1066-1136) with the final auxiliary list `aux`, on a term
at depth `d` below the block's parameters: every nested occurrence `I.{us} Ds is` becomes
`A_j.{params} Ps is`, `A_j = auxKeys[j]` the key the installer gives auxiliary type `j`,
`Ps` the block's parameters. The walk is `scan`'s, so it meets the occurrences Lean
replaces and no other; the indices `is` of a replaced node are kept as they are. -/
def rewriteNested (names : List (Key md)) (lookup : Key md → Option (ContainerView md))
    (nLvls nP : Nat) (aux : List (AuxType md)) (auxKeys : List (Key md)) :
    Nat → Expr md → Except Verdict (Expr md)
  | d, e@(.app f a) =>
    match nestedApp? names lookup e with
    | some (I, us, args, view) =>
      let ds := args.take view.nParams
      if anyLooseBelow d ds then
        .error (.reject "invalid nested inductive datatype, nested inductive datatypes \
          parameters cannot contain local variables")
      else
        match findKey I us (ds.map (Expr.lowerBVars d 0)) aux 0 with
        | some (some j) =>
          match auxKeys[j]? with
          | some k =>
            .ok (mkAppList (.const k (paramLevels nLvls)) (paramBVars nP d ++ args.drop view.nParams))
          | none => .error (.decline "no key for an auxiliary type")
        | some none => .error (.decline "a nested occurrence is not in the auxiliary list")
        | none => .error (.decline "two nested occurrences agree only up to level equivalence; \
            the stored levels do not determine whether Lean identifies them")
    | none =>
      match rewriteNested names lookup nLvls nP aux auxKeys d f with
      | .ok f' =>
        match rewriteNested names lookup nLvls nP aux auxKeys d a with
        | .ok a' => .ok (.app f' a')
        | .error v => .error v
      | .error v => .error v
  | d, .lam t b m =>
    match rewriteNested names lookup nLvls nP aux auxKeys d t with
    | .ok t' =>
      match rewriteNested names lookup nLvls nP aux auxKeys (d + 1) b with
      | .ok b' => .ok (.lam t' b' m)
      | .error v => .error v
    | .error v => .error v
  | d, .forallE t b m =>
    match rewriteNested names lookup nLvls nP aux auxKeys d t with
    | .ok t' =>
      match rewriteNested names lookup nLvls nP aux auxKeys (d + 1) b with
      | .ok b' => .ok (.forallE t' b' m)
      | .error v => .error v
    | .error v => .error v
  | d, .letE t v b l =>
    match rewriteNested names lookup nLvls nP aux auxKeys d t with
    | .ok t' =>
      match rewriteNested names lookup nLvls nP aux auxKeys d v with
      | .ok v' =>
        match rewriteNested names lookup nLvls nP aux auxKeys (d + 1) b with
        | .ok b' => .ok (.letE t' v' b' l)
        | .error w => .error w
      | .error w => .error w
    | .error w => .error w
  | d, .proj s i x =>
    match rewriteNested names lookup nLvls nP aux auxKeys d x with
    | .ok x' => .ok (.proj s i x')
    | .error v => .error v
  | _, e@(.bvar _) | _, e@(.fvar _ _) | _, e@(.sort _) | _, e@(.const _ _) | _, e@(.lit _) => .ok e

/-- Put the first `n` binders of `orig` back in front of `body`: Lean's `lctx.mk_pi(As, …)`
after `get_params`, with the parameters' declared domains. -/
def rewrapParams (orig : Expr md) (body : Expr md) : Nat → Expr md
  | 0 => body
  | n + 1 =>
    match orig with
    | .forallE t b m => .forallE t (rewrapParams b body n) m
    | _ => body

/-- **The auxiliary-rewritten constructor type** of a member constructor `ctorType` (IC:1158-
1170): its `nP` parameter binders as declared, its body rewritten (`rewriteNested`). For an
auxiliary type's constructor, call `rewriteNested` at depth `0` on its body (`AuxType.ctorBodies`,
already in the parameter context). -/
def auxRewrite (names : List (Key md)) (lookup : Key md → Option (ContainerView md))
    (nLvls nP : Nat) (aux : List (AuxType md)) (auxKeys : List (Key md)) (ctorType : Expr md) :
    Except Verdict (Expr md) :=
  match stripPiN nP ctorType with
  | none => .error (.reject "invalid inductive datatype declaration, incorrect number of parameters")
  | some body =>
    match rewriteNested names lookup nLvls nP aux auxKeys 0 body with
    | .ok body' => .ok (rewrapParams ctorType body' nP)
    | .error v => .error v

/-- The parameter arguments of a class application at depth `depth`: argument `p` is the
bound variable `depth - 1 - p` (`m_params[p] == args[p]`, IC:386-389). -/
def paramsAt (depth : Nat) (p : Nat) : List (Expr md) → Bool
  | [] => true
  | (.bvar j) :: as => j + 1 + p == depth && paramsAt depth (p + 1) as
  | _ :: _ => false

/-- **G4, `is_valid_ind_app`** (IC:377-409) on the end `t` of a field's `whnf` telescope in the
auxiliary-rewritten constructor (`auxRewrite`), at binder depth `depth` from the root of the
constructor type (the `nP` parameters, the earlier fields, the telescope's own binders).

* `classes`: the keys of Lean's auxiliary declaration, the members then the auxiliary types
  (`auxKeys` of `auxRewrite`), in order;
* `classIdx`: each class's index count (Lean's `m_nindices`);
* `nLvls`: the block's level parameter count.

`some (some c)`: `t` is `classes[c].{params} Ps is` with `is` naming no class, the class
Lean's recursor calls. `some none`: it is not (when `t` mentions a class, `check_positivity`
throws, IC:449-450). `none`: the levels equal the block's only up to equivalence. -/
def validIndApp (classes : List (Key md)) (nLvls nP : Nat) (classIdx : List Nat) (depth : Nat)
    (t : Expr md) : Option (Option Nat) :=
  match appHead t with
  | .const h us =>
    match keyIndex? classes h with
    | none => some none
    | some i =>
      let args := appArgs t
      if args.length != nP + classIdx.getD i 0 || !paramsAt depth 0 (args.take nP) ||
          anyOcc classes (args.drop nP) then some none
      else if decide (us = paramLevels nLvls) then some (some i)
      else
        match Level.isEquivList us (paramLevels nLvls) with
        | some false => some none
        | _ => none
  | _ => some none

/-! ## G7: one recursor per class -/

/-- The class key of the major premise of a recursor type: the last binder after
`prefixLen` binders (parameters, motives, minor premises) and the indices. -/
def recMajorClass (nP prefixLen nArgs : Nat) (recType : Expr md) : Option (ClassKey md) := do
  let rest ← stripPiN prefixLen recType
  let (doms, _) := piDomains rest
  let major ← doms.getLast?
  classOfMajor nP (prefixLen + doms.length - 1) nArgs major

/-- Recursor `j` eliminates class `j`, for every `j`. -/
def recsAtClasses (names : List (Key md)) (nP prefixLen : Nat) (aux : List (AuxType md))
    (lookup : Key md → Option (ContainerView md)) : Nat → List (Expr md) → Option Bool
  | _, [] => some true
  | j, r :: rs =>
    let k := names.length
    if j < k then
      match recMajorClass nP prefixLen nP r with
      | some c => if names[j]? == some c.head then recsAtClasses names nP prefixLen aux lookup (j + 1) rs
        else some false
      | none => some false
    else
      match aux[j - k]? with
      | none => some false
      | some a =>
        match lookup a.head with
        | none => some false
        | some view =>
          match recMajorClass nP prefixLen view.nParams r with
          | none => some false
          | some c =>
            optAnd (keyEq a.head a.lvls a.ds c.head c.lvls c.ds)
              (recsAtClasses names nP prefixLen aux lookup (j + 1) rs)

/-- **G7.** The input carries `k + |A_L|` recursors, recursor `j` at class `j`.

* `recTypes`: the input recursors' types, in stored order;
* `prefixLen`: parameters plus motives plus minor premises (pinned by G1). -/
def oneRecPerClass (names : List (Key md)) (nP prefixLen : Nat) (aux : List (AuxType md))
    (lookup : Key md → Option (ContainerView md)) (recTypes : List (Expr md)) : Verdict :=
  if recTypes.length != names.length + aux.length then
    .reject "the block does not carry exactly one recursor per member and auxiliary type"
  else
    match recsAtClasses names nP prefixLen aux lookup 0 recTypes with
    | some true => .ok
    | some false => .reject "a recursor does not eliminate the class at its position"
    | none => .decline "level comparison undecided while matching recursors to classes"

end Ix.Kernel.Inductives.Gate
