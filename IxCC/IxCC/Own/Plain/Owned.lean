import IxCC.Own.Plain.Check
import IxCC.Own.Plain.PrimSig
import IxCC.Fir.Semantics
import IxCC.Rt.Rc.Classes

/-! # The ownership checker (heap stage 2)

A static judgement over today's `Own.Plain.Code`: any body map it accepts refines the source and
reclaims (`Own.Plain.Proof.Owned`), whatever placement of `inc`/`dec` it carries. Certificate
admission (`Certificate.admit`) and the `Cfg.Rc` admission check call it; the canonical map, the
only one `checkPlainMap` accepts, is among those it accepts (`checkPlainMap_checkOwned`).

A path's context `Ctx` says, for each variable in scope, one of:
* **immediate** (`imm`): its value is a literal, `□` or a field-less constructor; it needs no
  token, and `inc`, `dec` and consuming uses of it are free (they are no-ops at run time);
* **owned** (`own x = n`): the path holds `n` tokens for it; `n = 0` is dead (unusable);
* **borrowed** (`brw x = e`): a projection's result not yet incremented, usable (read, projected,
  incremented) only while no release has happened since it was bound (`epoch = e`).

Rules: `inc x 1` adds a token (a borrowed variable becomes owned with one); `dec x` takes one and
is a release; a consuming use (a constructor field, a call or tail-call argument, `x := y`, a
returned or jumped value) takes one token per occurrence; a read (`case`, `proj`, `prim`) needs
the variable available and takes nothing; a non-tail call is a release (the callee may free);
a primitive is checked under its ownership signature (`primStep` over a `PrimSig`): the consumed
arguments are taken, the read ones must still be held, the arguments it marks `imm` are immediates
afterwards (it succeeded, so they are literals), and the result is an immediate, owned or
borrowed as the signature says. Every primitive of today has the signature `PrimSig.scalar`
(`lamSig`), under which that step is `bindCtx`'s (`primStep_conservative`). At `ret`, `tcall`
and `jmp` the consumed tokens must be all the
path holds (`total = 0`), a jump also consuming one token of each variable the target join
captures; a `trap` may leak (a trap ends the whole run). A join body starts with one token for
each captured variable that is not an immediate and each parameter, the immediates of its
declaration, and nothing borrowed. Branches of a `case` are checked from the same context; Own
has no merge point (a branch ends in a terminal), so no context is ever joined.

Cost: one pass over the candidate, each map operation a `NatMap` walk; a jump costs its target's
captured list, so the worst case is quadratic in the body (`docs/data-and-roots-design.md`, "The
ownership checker"). -/

set_option autoImplicit false

namespace IxCC.Own.Plain

open IxCC.Fir (Var JoinId FunId Arg Rhs)

/-- Per-function deep-uniqueness signature: `(paramDuns, retDun)`. -/
abbrev DunSigs := UniqSigs

/-- Componentwise conjunction of two boolean masks. -/
def zipAnd : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a && b) :: zipAnd as bs
  | _, _ => []

/-- Structural emptiness test for `Src.NatMap`. -/
def mapIsEmpty {α : Type} : Src.NatMap α → Bool
  | .leaf => true
  | .node none z o => mapIsEmpty z && mapIsEmpty o
  | .node (some _) _ _ => false

/-- Structural intersection of two `Src.NatSet`s. -/
def interSet : Src.NatSet → Src.NatSet → Src.NatSet
  | .leaf, _ => .leaf
  | _, .leaf => .leaf
  | .node va za oa, .node vb zb ob =>
    .node (if va.isSome && vb.isSome then some () else none) (interSet za zb) (interSet oa ob)

/-- A 0-arity constructor `c` agrees with `ctors` (cannot collide with a positive-arity key). -/
def ctor0Valid (ctors : List Lam.CtorInfo) (c : Fir.CtorInfo) : Bool :=
  match Fir.CtorInfo.ofKey ctors c.key with
  | some info => info.arity == 0
  | none => true

/-- One path's ownership context. `total` is the sum of `own` (kept so that terminals cost O(1)).
`pbrw` holds caller-backed function-lifetime borrowed variables (parameters marked `@[borrowed]`
and variables projected or copied from them); unlike epoch-scoped `brw`, `pbrw` survives releases
and calls for the lifetime of the activation.
`ctorOf` records known constructor keys from enclosing `case` arms; `projOf` records projections
`(parent, key, idx)`; `uniq` tracks statically guaranteed unique owned variables (`tokens = 1`);
`rset` tracks live reset slots `slot ↦ (sizeClass, guaranteedUnique)`; `dun` tracks deeply unique
variables, a subset of `uniq` whose whole reachable heap subgraph is uniquely owned. -/
structure Ctx where
  imm : Src.NatSet := .leaf
  own : Src.NatMap Nat := .leaf
  brw : Src.NatMap Nat := .leaf
  pbrw : Src.NatSet := .leaf
  ctorOf : Src.NatMap Key.CtorKey := .leaf
  projOf : Src.NatMap (Var × Key.CtorKey × Nat) := .leaf
  uniq : Src.NatSet := .leaf
  rset : Src.NatMap (Nat × Bool) := .leaf
  epoch : Nat := 0
  total : Nat := 0
  dun : Src.NatSet := .leaf
  deriving Inhabited

namespace Ctx

def isImm (Γ : Ctx) (x : Var) : Bool := Γ.imm.contains x
def isPbrw (Γ : Ctx) (x : Var) : Bool := Γ.pbrw.contains x
def isUniq (Γ : Ctx) (x : Var) : Bool := Γ.uniq.contains x
def isDun (Γ : Ctx) (x : Var) : Bool := Γ.dun.contains x
def tokens (Γ : Ctx) (x : Var) : Nat := Γ.own.getD x 0
def borrowed (Γ : Ctx) (x : Var) : Bool := Γ.brw.get? x == some Γ.epoch
def avail (Γ : Ctx) (x : Var) : Bool :=
  Γ.isImm x || decide (0 < Γ.tokens x) || Γ.borrowed x || Γ.isPbrw x
def known (Γ : Ctx) (x : Var) : Bool :=
  Γ.imm.contains x || Γ.own.contains x || Γ.brw.contains x || Γ.pbrw.contains x
def borrowable (Γ : Ctx) (x : Var) : Bool :=
  Γ.isImm x || Γ.isPbrw x || decide (0 < Γ.tokens x)

def addOwn (Γ : Ctx) (x : Var) (n : Nat) : Ctx :=
  { Γ with own := Γ.own.insert x (Γ.tokens x + n), total := Γ.total + n }

def addUniqOwn (Γ : Ctx) (x : Var) : Ctx :=
  { Γ.addOwn x 1 with uniq := Γ.uniq.insert x }

/-- `x` is now known to be an immediate: its tokens (if any) are vacuous and dropped. -/
def setImm (Γ : Ctx) (x : Var) : Ctx :=
  { Γ with imm := Γ.imm.insert x, own := Γ.own.erase x, brw := Γ.brw.erase x,
           uniq := Γ.uniq.erase x, total := Γ.total - Γ.tokens x,
           dun := Γ.dun.erase x }

/-- `x` is a table-valid immediate (literal, erased, prim/bool, or valid 0-arity ctor),
safe to pass to `@[unique]` parameters and return from `@[unique]` functions. Such an immediate
reaches no heap cell, so it is also deeply unique. -/
def setImmUniq (Γ : Ctx) (x : Var) : Ctx :=
  { Γ.setImm x with uniq := Γ.uniq.insert x, dun := Γ.dun.insert x }

/-- When `d`, records `x` as deeply unique; every other component is unchanged. -/
def markDun (Γ : Ctx) (x : Var) (d : Bool) : Ctx :=
  { Γ with dun := if d then Γ.dun.insert x else Γ.dun }

/-- A deeply unique constructor argument: a literal, an erased value, or a `dun` variable. -/
def argDun (Γ : Ctx) : Arg → Bool
  | .var y => Γ.isDun y
  | _ => true

/-- Read before the arguments are consumed. A non-immediate `dun` variable has one token, so a
repeated one fails the second `take`. -/
def allDun (Γ : Ctx) (args : List Arg) : Bool := args.all Γ.argDun

/-- Every argument at a non-borrowed position (`bs`, a missing flag meaning owned) whose flag in
the callee's deep-uniqueness mask `ds` is set is deeply unique. Read before the arguments are
consumed: a non-immediate `dun` variable holds one token, so passing it twice fails a take. -/
def dunArgs (Γ : Ctx) : List Bool → List Bool → List Arg → Bool
  | [], _, _ => true
  | _ :: _, _, [] => true
  | d :: ds, bs, a :: as => (bs.headD false || !d || Γ.argDun a) && Γ.dunArgs ds bs.tail as

/-- The call-argument rule of a binding: a call passes deeply unique arguments to the callee's
deep-unique parameters (`dunArgs`); every other right-hand side passes. -/
def callDunOk (Γ : Ctx) (r : Rhs) (borrows : BorrowSigs) (duns : DunSigs) : Bool :=
  match r with
  | .call f args => Γ.dunArgs (duns.getD f ([], false)).1 (borrows.getD f []) args
  | _ => true

def setBorrow (Γ : Ctx) (x : Var) : Ctx := { Γ with brw := Γ.brw.insert x Γ.epoch }

def setPbrw (Γ : Ctx) (x : Var) : Ctx := { Γ with pbrw := Γ.pbrw.insert x }

def setCtor (Γ : Ctx) (x : Var) (key : Key.CtorKey) : Ctx :=
  { Γ with ctorOf := Γ.ctorOf.insert x key }

def setProj (Γ : Ctx) (x y : Var) (key : Key.CtorKey) (idx : Nat) : Ctx :=
  { Γ with projOf := Γ.projOf.insert x (y, key, idx), ctorOf := Γ.ctorOf.insert y key }

/-- Clears static uniqueness of a non-immediate `x`. A copy of `x` may alias a cell reachable from
any deeply unique variable, so only the immediate `dun` entries other than `x` survive. -/
def clearUniq (Γ : Ctx) (x : Var) : Ctx :=
  { Γ with uniq := Γ.uniq.erase x, dun := interSet Γ.imm (Γ.dun.erase x) }

/-- A release (`dec`, a non-tail call): every epoch-borrowed variable dies (`pbrw` survives). -/
def release (Γ : Ctx) : Ctx := { Γ with epoch := Γ.epoch + 1 }

/-- When `cut`, only the immediate `dun` entries survive: a step that may add a reference to a
cell reachable from a non-immediate deeply unique variable ends its deep uniqueness. -/
def cutDunIf (Γ : Ctx) (cut : Bool) : Ctx :=
  { Γ with dun := if cut then interSet Γ.imm Γ.dun else Γ.dun }

/-- Consume one token of `x`; an immediate is free. Clears static uniqueness of `x`. -/
def take (Γ : Ctx) (x : Var) : Except String Ctx :=
  if Γ.isImm x then .ok Γ else
  match Γ.own.get? x with
  | some (n + 1) =>
    .ok { Γ with own := Γ.own.insert x n, uniq := Γ.uniq.erase x, total := Γ.total - 1,
                 dun := Γ.dun.erase x }
  | _ =>
    if Γ.isPbrw x then .error s!"v{x} is a borrowed parameter and consumed without an increment"
    else if Γ.borrowed x then .error s!"v{x} is borrowed and consumed without an increment"
    else if Γ.brw.contains x then
      .error s!"v{x} was borrowed (never incremented) and is consumed after a release ended the borrow"
    else .error s!"v{x} consumed with no token left"

def takeArg (Γ : Ctx) : Arg → Except String Ctx
  | .var x => Γ.take x
  | _ => .ok Γ

def takeArgs : Ctx → List Arg → Except String Ctx
  | Γ, [] => .ok Γ
  | Γ, a :: as => do takeArgs (← Γ.takeArg a) as

/-- Consume tokens for non-borrowed (`false`) argument positions only. -/
def takeOwnedArgs : Ctx → List Bool → List Arg → Except String Ctx
  | Γ, _, [] => .ok Γ
  | Γ, true :: bs, _ :: as => takeOwnedArgs Γ bs as
  | Γ, false :: bs, a :: as => do takeOwnedArgs (← Γ.takeArg a) bs as
  | Γ, [], a :: as => do takeOwnedArgs (← Γ.takeArg a) [] as

/-- Consume tokens for non-borrowed (`false`) argument positions, verifying `@[unique]` positions
hold a statically unique value (`isUniq`) at the moment they are consumed. -/
def takeOwnedUniqueArgs : Ctx → List Bool → List Bool → List Arg → Except String Ctx
  | Γ, _, _, [] => .ok Γ
  | Γ, true :: bs, _ :: us, _ :: as => takeOwnedUniqueArgs Γ bs us as
  | Γ, true :: bs, [], _ :: as => takeOwnedUniqueArgs Γ bs [] as
  | Γ, false :: bs, true :: us, a :: as => do
    match a with
    | .var x =>
      unless Γ.isUniq x do
        throw s!"v{x} passed to @[unique] parameter is not statically unique"
      takeOwnedUniqueArgs (← Γ.take x) bs us as
    | _ => takeOwnedUniqueArgs Γ bs us as
  | Γ, false :: bs, false :: us, a :: as => do
    takeOwnedUniqueArgs (← Γ.takeArg a) bs us as
  | Γ, false :: bs, [], a :: as => do
    takeOwnedUniqueArgs (← Γ.takeArg a) bs [] as
  | Γ, [], true :: us, a :: as => do
    match a with
    | .var x =>
      unless Γ.isUniq x do
        throw s!"v{x} passed to @[unique] parameter is not statically unique"
      takeOwnedUniqueArgs (← Γ.take x) [] us as
    | _ => takeOwnedUniqueArgs Γ [] us as
  | Γ, [], false :: us, a :: as => do
    takeOwnedUniqueArgs (← Γ.takeArg a) [] us as
  | Γ, [], [], a :: as => do
    takeOwnedUniqueArgs (← Γ.takeArg a) [] [] as

/-- Clear static uniqueness on any non-immediate variable passed in a borrowed (`true`) call position
(a callee may increment and return a copy of a borrowed argument). -/
def clearBorrowedUniq : Ctx → List Bool → List Arg → Ctx
  | Γ, _, [] => Γ
  | Γ, true :: bs, .var x :: as =>
    clearBorrowedUniq (if Γ.isImm x then Γ else Γ.clearUniq x) bs as
  | Γ, _ :: bs, _ :: as => clearBorrowedUniq Γ bs as
  | Γ, [], _ => Γ

/-- Check that every borrowed (`true`) argument of a non-tail call is caller-backed or still owned
in `Γ` (checked *after* `takeOwnedArgs` so an owned+borrowed alias cannot cause use-after-free). -/
def checkCallBorrowed (Γ : Ctx) : List Bool → List Arg → Except String Unit
  | _, [] => .ok ()
  | true :: bs, .var x :: as => do
    unless Γ.borrowable x do
      throw s!"v{x} passed as borrowed call argument without caller ownership or borrow"
    Γ.checkCallBorrowed bs as
  | true :: bs, _ :: as => Γ.checkCallBorrowed bs as
  | false :: bs, _ :: as => Γ.checkCallBorrowed bs as
  | [], _ => .ok ()

/-- Check that every borrowed (`true`) argument of a tail call is caller-backed (`isImm || isPbrw`),
since local owned tokens are gone when the callee runs. -/
def checkTailBorrowed (Γ : Ctx) : List Bool → List Arg → Except String Unit
  | _, [] => .ok ()
  | true :: bs, .var x :: as => do
    unless Γ.isImm x || Γ.isPbrw x do
      throw s!"v{x} passed as borrowed tail-call argument is not caller-backed"
    Γ.checkTailBorrowed bs as
  | true :: bs, _ :: as => Γ.checkTailBorrowed bs as
  | false :: bs, _ :: as => Γ.checkTailBorrowed bs as
  | [], _ => .ok ()

def takeVars : Ctx → List Var → Except String Ctx
  | Γ, [] => .ok Γ
  | Γ, x :: xs => do takeVars (← Γ.take x) xs

def need (Γ : Ctx) (x : Var) (what : String) : Except String Unit :=
  if Γ.avail x then .ok ()
  else if Γ.brw.contains x then .error s!"v{x} {what} after a release ended its borrow"
  else .error s!"v{x} {what} but neither owned, borrowed nor immediate"

def needArgs (Γ : Ctx) : List Arg → Except String Unit
  | [] => .ok ()
  | .var x :: as => do Γ.need x "read by a primitive"; Γ.needArgs as
  | _ :: as => Γ.needArgs as

/-- Every variable captured by join `j` is available at its declaration. -/
def needCaptured (Γ : Ctx) (j : JoinId) : List Var → Except String Unit
  | [] => .ok ()
  | c :: cs => do Γ.need c s!"captured by join j{j}"; Γ.needCaptured j cs

/-- Argument positions marked immediate by `imms` (a primitive's signature) become valid immediates. -/
def immArgs : Ctx → List Bool → List Arg → Ctx
  | Γ, true :: ms, .var x :: as => immArgs (Γ.setImmUniq x) ms as
  | Γ, _ :: ms, _ :: as => immArgs Γ ms as
  | Γ, _, _ => Γ

end Ctx

/-- **A primitive's signature: which arguments are immediates by construction once it has
returned.** Every primitive today (`Lam.Prim`: the `Nat` primitives and stage W1's fixed-width words, whose
words are tagged immediates as a `Nat` is) takes only tagged immediates: Own's
`primResult` is stuck unless `natArgs` reads every argument as `.lit (.nat n)` (and Fir's
evaluation likewise), so after a successful primitive each argument's value is `ImmVal` — the
lemma the proof uses (from `natArgs`, not from a typing fact). A primitive that takes a boxed
word or any heap value (stage W2's raw or boxed words) must mark that position `false`: there it
is only a read, its tokens stay, and it must still be released. -/
def primImmArgs (op : Lam.Prim) (arity : Nat) : List Bool :=
  match op with
  | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natPow | .natGcd | .natBeq | .natBle
  | .natLand | .natLor | .natXor | .natShl | .natShr | .natPred | .natBlt => List.replicate arity true
  | .word .. => List.replicate arity true
  -- Not read for an array primitive: `bindCtx`'s primitive case is the reference rule for the
  -- scalar primitives only (`bindStep_eq_bindCtx`); the checker takes an array primitive under its
  -- signature (`primSig`, `arrSig`), which marks no argument an immediate.
  | .arr .. => List.replicate arity true

namespace Ctx

/-- `inc x n`: only unit increments (the native fragment's); an epoch-borrowed variable becomes
owned, while a caller-backed `pbrw` variable mints an owned token and stays `pbrw`.
Clears static uniqueness of `x`. -/
def inc (Γ : Ctx) (x : Var) (n : Nat) : Except String Ctx :=
  if n != 1 then .error s!"inc v{x} {n}: only unit increments are admitted" else
  if Γ.isImm x then .ok Γ
  else if 0 < Γ.tokens x then .ok ((Γ.clearUniq x).addOwn x 1)
  else if Γ.isPbrw x then .ok ((Γ.clearUniq x).addOwn x 1)
  else if Γ.borrowed x then
    .ok ({ Γ with brw := Γ.brw.erase x, uniq := Γ.uniq.erase x,
                  dun := interSet Γ.imm (Γ.dun.erase x) }.addOwn x 1)
  else if Γ.brw.contains x then .error s!"inc v{x}: a release ended its borrow"
  else .error s!"inc v{x}: v{x} is dead"

def dec (Γ : Ctx) (x : Var) : Except String Ctx :=
  match Γ.take x with
  | .ok Γ' => .ok Γ'.release
  | .error e => .error s!"dec: {e}"

/-- Check and promote the projected fields of a `reset` from `x` (`ctor.key`) into owned tokens.
When `xIsDun` (the scrutinee was deeply unique before it was taken), a non-immediate field with no
tokens of its own and no persistent borrow enters `uniq` and `dun`: `x` was the only owner of a
tree with disjoint subtrees, so the field's subtree has no other owner once the cell is reset. -/
def promoteResetFields (Γ0 : Ctx) (x : Var) (key : Key.CtorKey) (xIsDun : Bool) :
    Nat → List (Option Var) → Ctx → Except String Ctx
  | _, [], Γ => .ok Γ
  | j, none :: rest, Γ => promoteResetFields Γ0 x key xIsDun (j + 1) rest Γ
  | j, some v :: rest, Γ => do
    if v == x then throw s!"reset v{x}: field {j} aliases scrutinee"
    unless Γ0.projOf.get? v == some (x, key, j) do
      throw s!"reset v{x}: v{v} is not a projection of field {j} of v{x}"
    unless Γ0.avail v do
      throw s!"reset v{x}: projected field v{v} is not available"
    let Γ' :=
      if Γ.isImm v then Γ
      else if xIsDun && Γ.tokens v == 0 && !Γ.isPbrw v then
        ({ Γ with brw := Γ.brw.erase v, dun := Γ.dun.insert v }.addUniqOwn v)
      else ({ Γ with brw := Γ.brw.erase v, uniq := Γ.uniq.erase v,
                     dun := Γ.dun.erase v }.addOwn v 1)
    promoteResetFields Γ0 x key xIsDun (j + 1) rest Γ'

/-- Valid heap constructor layout for `reset`/`reuse` (scanned shared dynamic cell). -/
def validReuseCtor (c : Fir.CtorInfo) : Option Nat :=
  if decide (0 < c.arity) && decide (c.arity ≤ 61) && decide (c.nscalar = 0) &&
      decide (c.fieldKinds.length = c.nobj) && c.fieldKinds.all (· == .shared) then
    let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
    if lay.ok then lay.cls? else none
  else none

/-- Check `.reset s x ctor fields uniq`: consumes one token of `x`, promotes every `some v`
projected field to an owned token, advances the borrow epoch, and opens reset slot `s`.
`xIsDun` is whether `x` is deeply unique, read before its token is taken; every checker uses the
default. -/
def reset (Γ : Ctx) (ctors : List Lam.CtorInfo) (s : Nat) (x : Var) (ctor : Fir.CtorInfo)
    (fields : List (Option Var)) (uniq : Bool) (known : Lam.Known := {})
    (xIsDun : Bool := Γ.isDun x) : Except String Ctx := do
  unless Fir.CtorInfo.ofKey ctors ctor.key == some ctor do
    throw s!"reset s{s}: constructor does not match program constructor table"
  if known.natZero == some ctor.key || known.natSucc == some ctor.key then
    throw s!"reset s{s}: cannot reset Nat constructor"
  let some cls := validReuseCtor ctor | throw s!"reset s{s}: invalid constructor layout"
  if Γ.rset.contains s then throw s!"reset s{s}: slot already live"
  unless Γ.ctorOf.get? x == some ctor.key do
    throw s!"reset s{s}: v{x} is not known to have constructor tag"
  unless fields.length == ctor.arity do
    throw s!"reset s{s}: field list length {fields.length} != arity {ctor.arity}"
  if Γ.isImm x then throw s!"reset s{s}: cannot reset immediate v{x}"
  if uniq && !Γ.isUniq x then
    throw s!"reset s{s}: static unique reset on non-unique v{x}"
  let Γ₁ ← Γ.take x
  let Γ₂ ← promoteResetFields Γ x ctor.key xIsDun 0 fields Γ₁
  return { Γ₂.release with rset := Γ₂.rset.insert s (cls, uniq) }

/-- Check `.reuse x s ctor args uniq`: consumes slot `s` (matching size class and static
uniqueness flag) and `args`, binds fresh statically unique `x`. `x` is deeply unique when the
slot is statically unique and every argument is (`allDun`, read before the takes). -/
def reuse (Γ : Ctx) (ctors : List Lam.CtorInfo) (x : Var) (s : Nat) (ctor : Fir.CtorInfo)
    (args : List Arg) (uniq : Bool) (known : Lam.Known := {}) : Except String Ctx := do
  if Γ.known x then throw s!"v{x} rebound"
  unless Fir.CtorInfo.ofKey ctors ctor.key == some ctor do
    throw s!"reuse v{x}: constructor does not match program constructor table"
  if known.natZero == some ctor.key || known.natSucc == some ctor.key then
    throw s!"reuse v{x}: cannot reuse for Nat constructor"
  let some cls := validReuseCtor ctor | throw s!"reuse v{x}: invalid constructor layout"
  unless args.length == ctor.arity do
    throw s!"reuse v{x}: argument count {args.length} != arity {ctor.arity}"
  let some (slotCls, slotUniq) := Γ.rset.get? s | throw s!"reuse v{x}: slot s{s} is not live"
  unless slotCls == cls do
    throw s!"reuse v{x}: class mismatch (slot class {slotCls}, ctor class {cls})"
  if uniq && !slotUniq then
    throw s!"reuse v{x}: static unique reuse on non-unique slot s{s}"
  let Γ₁ := { Γ with rset := Γ.rset.erase s }
  let Γ₂ ← Γ₁.takeArgs args
  return (Γ₂.addUniqOwn x).markDun x (slotUniq && Γ.allDun args)

/-- Check `.dropSlot s`: consumes and releases unused reset slot `s`. -/
def dropSlot (Γ : Ctx) (s : Nat) : Except String Ctx := do
  unless Γ.rset.contains s do throw s!"dropSlot s{s}: slot is not live"
  return { Γ.release with rset := Γ.rset.erase s }

/-- Check `.ensureUnique dst src`: consumes 1 owned token of non-immediate `src` (or reads
immediate `src`), releases epoch borrows (since a shared/immortal `src` is dropped), and binds
fresh `dst` as statically `@[unique]`. -/
def ensureUnique (Γ : Ctx) (dst src : Var) : Except String Ctx := do
  if Γ.known dst then throw s!"v{dst} already in scope"
  if Γ.isImm src then
    return if Γ.isUniq src then Γ.setImmUniq dst else Γ.setImm dst
  else
    let Γ₁ ← Γ.take src
    return Γ₁.release.addUniqOwn dst

/-- The variables a join body holds tokens for: its captured variables that are not immediates
of the declaration, then its parameters. -/
def entered (Γ : Ctx) (captured params : List Var) : List Var :=
  captured.filter (fun c => !Γ.isImm c) ++ params

/-- Select parameters marked `@[unique]` by mask `us`. -/
def entryUniqueParams : List Var → List Bool → List Var
  | [], _ => []
  | p :: ps, true :: us => p :: entryUniqueParams ps us
  | _ :: ps, false :: us => entryUniqueParams ps us
  | _, [] => []

/-- The context a join body starts from, inheriting `imm`, valid immediate `uniq`, caller-backed
`pbrw`, and any join parameters certified `@[unique]` by `uniqParams`. A valid (unique) immediate
is deeply unique, so the inherited unique immediates also start in `dun`, as do the parameters
marked in both `uniqParams` and `dunParams` (a jump passes deeply unique arguments there).
Specializes definitionally to `enter` when `uniqParams = []`. -/
def enterWith (Γ : Ctx) (captured params : List Var) (uniqParams : List Bool := [])
    (dunParams : List Bool := []) : Ctx :=
  let owned := Γ.entered captured params
  let baseUniq := interSet Γ.imm Γ.uniq
  let uniq := (entryUniqueParams params uniqParams).foldl (fun m p => Src.NatSet.insert m p) baseUniq
  let dun := (entryUniqueParams params (zipAnd uniqParams dunParams)).foldl
    (fun m p => Src.NatSet.insert m p) baseUniq
  { imm := Γ.imm, pbrw := Γ.pbrw, uniq, dun,
    own := Src.NatMap.ofList (owned.map (·, 1)), total := owned.length }

/-- The context a join body starts from (inheriting `imm`, valid immediate `uniq`, and caller-backed `pbrw`). -/
def enter (Γ : Ctx) (captured params : List Var) : Ctx :=
  Γ.enterWith captured params []

def entry (params : List Var) : Ctx :=
  { own := Src.NatMap.ofList (params.map (·, 1)), total := params.length }

/-- Owned parameters selected by borrow mask `bs` (`false` = owned, missing = owned). -/
def entryOwned : List Var → List Bool → List Var
  | [], _ => []
  | p :: ps, false :: bs => p :: entryOwned ps bs
  | _ :: ps, true :: bs => entryOwned ps bs
  | ps, [] => ps

/-- Borrowed parameters selected by borrow mask `bs` (`true` = `@[borrowed]`). -/
def entryBorrowed : List Var → List Bool → List Var
  | [], _ => []
  | p :: ps, true :: bs => p :: entryBorrowed ps bs
  | _ :: ps, false :: bs => entryBorrowed ps bs
  | _, [] => []

/-- Unique parameters selected by `(borrows, uniqs)`: owned and marked `@[unique]`. -/
def entryUnique : List Var → List Bool → List Bool → List Var
  | [], _, _ => []
  | _ :: ps, true :: bs, _ :: us => entryUnique ps bs us
  | _ :: ps, true :: bs, [] => entryUnique ps bs []
  | p :: ps, false :: bs, true :: us => p :: entryUnique ps bs us
  | _ :: ps, false :: bs, false :: us => entryUnique ps bs us
  | _ :: ps, false :: bs, [] => entryUnique ps bs []
  | p :: ps, [], true :: us => p :: entryUnique ps [] us
  | _ :: ps, [], false :: us => entryUnique ps [] us
  | _, [], [] => []

/-- The deeply unique parameters at function entry: the owned ones marked in both `uniqs` and
`duns`. Empty when the function has no deep-uniqueness mask. -/
def entryDun (params : List Var) (borrows uniqs : List Bool) : List Bool → Src.NatSet
  | [] => .leaf
  | d :: ds => Src.NatMap.ofList
      ((entryUnique params borrows (zipAnd uniqs (d :: ds))).map (·, ()))

/-- Function entry context with borrow mask `borrows` and optional uniqueness mask `uniqs`.
Specializes definitionally to `entry` when `borrows = []` and `uniqs = []`. -/
def entryWith (params : List Var) (borrows : List Bool) (uniqs : List Bool := [])
    (duns : List Bool := []) : Ctx :=
  let owned := entryOwned params borrows
  let borrowed := entryBorrowed params borrows
  let unique := entryUnique params borrows uniqs
  { own := Src.NatMap.ofList (owned.map (·, 1))
    pbrw := Src.NatMap.ofList (borrowed.map (·, ()))
    uniq := Src.NatMap.ofList (unique.map (·, ()))
    total := owned.length
    dun := entryDun params borrows uniqs duns }

/-- At a terminal: every token and reset slot the path holds has been consumed. -/
def closed (Γ : Ctx) (what : String) : Except String Unit :=
  if Γ.total == 0 && mapIsEmpty Γ.rset then .ok ()
  else if Γ.total != 0 then
    .error s!"{what}: {Γ.total} token(s) still held (a missing dec): {(Γ.own.toList.filter (·.2 > 0)).map (·.1)}"
  else
    .error s!"{what}: reset slot(s) still live (missing reuse or dropSlot)"

end Ctx

/-- No variable twice (linear in the list, with a set of those seen). -/
def nodupFrom (seen : Src.NatSet) : List Var → Bool
  | [] => true
  | x :: xs => !seen.contains x && nodupFrom (seen.insert x) xs

def nodupVars (xs : List Var) : Bool := nodupFrom .leaf xs

def bindCtx (Γ : Ctx) (x : Var) (r : Rhs) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (ctors : List Lam.CtorInfo := []) (duns : DunSigs := .leaf) :
    Except String Ctx :=
  match r with
  | .arg (.var y) =>
    if Γ.isImm y then .ok (if Γ.isUniq y then Γ.setImmUniq x else Γ.setImm x)
    else if Γ.tokens y == 0 && Γ.isPbrw y then .ok (Γ.setPbrw x)
    else do
      let wasUniq := Γ.isUniq y && Γ.tokens y == 1
      let Γ₁ ← Γ.take y
      return (if wasUniq then Γ₁.addUniqOwn x else Γ₁.addOwn x 1).markDun x
        (Γ.isDun y && Γ.tokens y == 1)
  | .arg _ => .ok (Γ.setImmUniq x)
  | .ctor c args =>
    if c.arity == 0 then .ok (if ctor0Valid ctors c then Γ.setImmUniq x else Γ.setImm x)
    else do return ((← Γ.takeArgs args).addUniqOwn x).markDun x (Γ.allDun args)
  | .call f args => do
    let bs := borrows.getD f []
    let (us, retU) := uniqs.getD f ([], false)
    let Γ₁ ← Γ.takeOwnedUniqueArgs bs us args
    Γ₁.checkCallBorrowed bs args
    let Γ₂ := (Γ₁.clearBorrowedUniq bs args).release
    return (if retU then Γ₂.addUniqOwn x else Γ₂.addOwn x 1).markDun x
      ((duns.getD f ([], false)).2 && retU)
  | .proj y key idx => do
    Γ.need y "projected"
    let Γ' := if Γ.isImm y then Γ.setImmUniq x else if Γ.isPbrw y then Γ.setPbrw x else Γ.setBorrow x
    return Γ'.setProj x y key idx
  | .prim op args => do
    Γ.needArgs args
    return (Ctx.immArgs Γ (primImmArgs op args.length) args).setImmUniq x

/-! ## A primitive under its ownership signature

`primStep` is the checker's step at `x := op args` for a signature (`PrimSig.lean`). `bindCtx`'s
primitive case above is the rule it replaces (every argument and the result an immediate,
`primImmArgs`): `checkCode` no longer runs it, and it stays as the reference the new step is
proved equal to on today's primitives (`primStep_conservative`), which the canonical producer's
acceptance proof and the `Cfg.Rc` bridge still read through `checkCode_bind`. -/

/-- Take the consumed arguments, left to right. -/
def takeConsumed : Ctx → List ArgUse → List Arg → Except String Ctx
  | Γ, .consume :: us, .var x :: as => do takeConsumed (← Γ.take x) us as
  | Γ, _ :: us, _ :: as => takeConsumed Γ us as
  | Γ, _, _ => .ok Γ

/-- After the consumed arguments are taken, every read argument is still held (owned, a
caller-backed borrow or an immediate): an argument both consumed and read needs two tokens, so a
primitive never mutates in place an array it also reads. Checked after the takes, as a call's
borrowed arguments are (`Ctx.checkCallBorrowed`). -/
def checkRead (Γ : Ctx) : List ArgUse → List Arg → Except String Unit
  | .consume :: us, _ :: as => checkRead Γ us as
  | _ :: us, .var x :: as =>
    if Γ.borrowable x || Γ.borrowed x then checkRead Γ us as
    else .error s!"v{x} read by a primitive that consumed its last token"
  | _ :: us, _ :: as => checkRead Γ us as
  | _, _ => .ok ()

/-- The arguments a signature marks immediate become immediates (`Ctx.immArgs` over the
signature's uses: `markImm_eq_immArgs`). -/
def markImm : Ctx → List ArgUse → List Arg → Ctx
  | Γ, .imm :: us, .var x :: as => markImm (Γ.setImmUniq x) us as
  | Γ, _ :: us, _ :: as => markImm Γ us as
  | Γ, _, _ => Γ

/-- Every argument at a `.consume` position is deeply unique (`Ctx.argDun`). Read before the
arguments are taken: a non-immediate `dun` variable holds one token, so consuming it twice fails
the second take. -/
def Ctx.consumedDun (Γ : Ctx) : List ArgUse → List Arg → Bool
  | .consume :: us, a :: as => Γ.argDun a && Γ.consumedDun us as
  | _ :: us, _ :: as => Γ.consumedDun us as
  | _, _ => true

/-- Whether a primitive's `.fresh true` result is deeply unique, as `sig.freshDun` says, read on
the context before the arguments are taken. -/
def Ctx.freshDun (Γ : Ctx) (sig : PrimSig) (args : List Arg) : Bool :=
  match sig.freshDun with
  | .never => false
  | .always => true
  | .consumed => Γ.consumedDun sig.args args
  | .immFill =>
    match args with
    | [_, .var y] => Γ.isImm y && Γ.isDun y
    | [_, _] => true
    | _ => false

/-- **`x := prim args` under signature `sig`**: every argument available; the consumed ones
taken; the read ones still held; a release if the primitive may free; only the immediate deeply
unique variables kept if the result may share a read argument's cells (`shareRead`); then the
result bound as the signature says, a fresh unique result deeply unique when `Ctx.freshDun` says
so. With `PrimSig.scalar` this is `bindCtx`'s primitive case (`primStep_conservative`). -/
def primStep (Γ : Ctx) (sig : PrimSig) (x : Var) (args : List Arg) : Except String Ctx := do
  Γ.needArgs args
  let Γ₁ ← takeConsumed Γ sig.args args
  checkRead Γ₁ sig.args args
  let Γ₂ := markImm Γ₁ sig.args args
  let Γ₃ := (if sig.release then Γ₂.release else Γ₂).cutDunIf sig.shareRead
  match sig.result with
  | .imm => pure (Γ₃.setImmUniq x)
  | .fresh true => pure ((Γ₃.addUniqOwn x).markDun x (Γ.freshDun sig args))
  | .fresh false => pure (Γ₃.addOwn x 1)
  | .borrowed _ => pure (Γ₃.setBorrow x)

/-- **A primitive's ownership signature** in a program with constructor table `ctors`: `lamSig`
for a scalar primitive, `arrSig` for an array one (`PrimSig.lean`). An array-valued result
(`arrValued`) is claimed statically unique only when no table row gives the reserved key `.arr`
fields (`ctor0Valid`): the empty array is the immediate `ctor0 (Fir.arrInfo 0)`. -/
def primSig (ctors : List Lam.CtorInfo) (op : Lam.Prim) (arity : Nat) (natCells : Bool := false) :
    PrimSig :=
  match op with
  | .arr a => (arrSig a).uniqueIf (ctor0Valid ctors (Fir.arrInfo 0) || !arrValued a)
  | _ => lamSig op arity natCells

/-- **The checker's step at `x := r`**: a primitive under its ownership signature (`primStep`
with `primSig`), every other right-hand side by `bindCtx`. It is `bindCtx` on every right-hand
side but an array primitive (`bindStep_eq_bindCtx`), which it checks under `arrSig`, the
signature `Own.Plain.evalArr` meets (`arr_step`, `Proof/Owned/Array.lean`). -/
def bindStep (Γ : Ctx) (x : Var) (r : Rhs) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (ctors : List Lam.CtorInfo := []) (natCells : Bool := false)
    (duns : DunSigs := .leaf) : Except String Ctx :=
  match r with
  | .prim op args => primStep Γ (primSig ctors op args.length natCells) x args
  | r => bindCtx Γ x r borrows uniqs ctors duns

/-- **The field of a `Nat.succ` in the big-`Nat` mode** (the key `succ`): the scrutinee of a
projection that the checker reads as an owned result rather than a borrowed field. The model's
step is `placeNat` of the natural's predecessor (a literal, or a fresh cell with one reference),
or, on a constructor cell under the key, the field retained (`Own.Plain.succField`): one token in
every case. `none` in the default mode (`succProj_false`) and on every other right-hand side. -/
def succProj (natCells : Bool) (succ : Option Key.CtorKey) (r : Rhs) : Option Var :=
  match natCells, r with
  | true, .proj y c i => if succ == some c && i == 0 then some y else none
  | _, _ => none

theorem succProj_false (succ : Option Key.CtorKey) (r : Rhs) : succProj false succ r = none := rfl

theorem succProj_some {natCells : Bool} {succ : Option Key.CtorKey} {r : Rhs} {y : Var}
    (h : succProj natCells succ r = some y) :
    ∃ c, natCells = true ∧ succ = some c ∧ r = .proj y c 0 := by
  cases natCells with
  | false => cases h
  | true =>
    cases r with
    | proj y' c i =>
      simp only [succProj] at h
      cases hc : (succ == some c && i == 0)
      · simp [hc] at h
      · simp only [hc, ↓reduceIte, Option.some.injEq] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨h1, rfl⟩ := hc
        exact ⟨c, rfl, h1, by rw [h]⟩
    | _ => cases h

/-- The signature the checker reads the field of a `Nat.succ` under in the big-`Nat` mode: the
scrutinee read, the result owned with one token (not statically unique: a retained field may be
shared), and `shareRead`: a retained field is a cell the scrutinee reaches, so it may be reachable
from a deeply unique variable, whose deep uniqueness then ends (`Ctx.cutDunIf`). -/
def succSig : PrimSig :=
  { args := [.read], result := .fresh false, release := false, shareRead := true }

/-- **The checker's step at `x := r` in mode `natCells`**: the field of a `Nat.succ` (`succProj`)
under `succSig`; every other binding by `bindStep`, which it is in the default mode
(`bindStepN_false`). -/
def bindStepN (Γ : Ctx) (x : Var) (r : Rhs) (borrows : BorrowSigs) (uniqs : UniqSigs)
    (ctors : List Lam.CtorInfo) (natCells : Bool) (duns : DunSigs) (succ : Option Key.CtorKey) :
    Except String Ctx :=
  match succProj natCells succ r with
  | some y => primStep Γ succSig x [.var y]
  | none => bindStep Γ x r borrows uniqs ctors natCells duns

theorem bindStepN_false (Γ : Ctx) (x : Var) (r : Rhs) (borrows : BorrowSigs) (uniqs : UniqSigs)
    (ctors : List Lam.CtorInfo) (duns : DunSigs) (succ : Option Key.CtorKey) :
    bindStepN Γ x r borrows uniqs ctors false duns succ = bindStep Γ x r borrows uniqs ctors false duns :=
  rfl

theorem bindStepN_of_none {Γ : Ctx} {x : Var} {r : Rhs} {borrows : BorrowSigs} {uniqs : UniqSigs}
    {ctors : List Lam.CtorInfo} {natCells : Bool} {duns : DunSigs} {succ : Option Key.CtorKey}
    (h : succProj natCells succ r = none) :
    bindStepN Γ x r borrows uniqs ctors natCells duns succ =
      bindStep Γ x r borrows uniqs ctors natCells duns := by
  simp only [bindStepN, h]


/-- Join-capture context: join id to the variables whose tokens a jump hands to the body. -/
abbrev JCtx := Src.NatMap (List Var)

/-- Join-point parameter uniqueness mask: join id to per-parameter `@[unique]` flags. -/
abbrev JUniq := Src.NatMap (List Bool)

/-- Per-join-point deep-uniqueness masks. -/
abbrev JDun := JUniq

mutual
/-- Whether `Code` contains any `.ensureUnique` step. -/
def hasEnsureUnique : Code → Bool
  | .act _ k | .bind _ _ k | .reset _ _ _ _ _ k | .reuse _ _ _ _ _ k | .dropSlot _ k =>
    hasEnsureUnique k
  | .ensureUnique .. => true
  | .jp _ _ _ _ b k => hasEnsureUnique b || hasEnsureUnique k
  | .case _ alts d => hasEnsureUniqueAlts alts || hasEnsureUniqueOpt d
  | .jmp .. | .ret .. | .tcall .. | .trap => false

def hasEnsureUniqueAlts : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasEnsureUnique b || hasEnsureUniqueAlts rest

def hasEnsureUniqueOpt : Option Code → Bool
  | none => false
  | some c => hasEnsureUnique c
end

/-- Whether any function body in a body map contains `.ensureUnique`. -/
def mapHasEnsureUnique : Src.NatMap Code → Bool
  | .leaf => false
  | .node v z o => hasEnsureUniqueOpt v || mapHasEnsureUnique z || mapHasEnsureUnique o

mutual
def checkCode (Δ : JCtx) (Γ : Ctx) (c : Code) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (retUniq : Bool := false)
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (allowUniqReset : Bool := true) (natCells : Bool := false)
    (duns : DunSigs := .leaf) (retDun : Bool := false) (jDuns : JDun := .leaf) :
    Except String Unit :=
  match c with
  | .act (.inc x n) k => do
    checkCode Δ (← Γ.inc x n) k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns
  | .act (.dec x) k => do
    checkCode Δ (← Γ.dec x) k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns
  | .bind x r k => do
    if Γ.known x then throw s!"v{x} rebound"
    unless Γ.callDunOk r borrows duns do
      throw s!"v{x}: an argument passed to a deep-unique parameter is not deeply unique"
    checkCode Δ (← bindStepN Γ x r borrows uniqs ctors natCells duns known.natSucc) k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns
  | .reset s x ctor fields uniq k => do
    if uniq && !allowUniqReset then
      throw s!"reset s{s}: static unique reset cannot be combined with ensureUnique"
    checkCode Δ (← Γ.reset ctors s x ctor fields uniq known) k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns
  | .reuse x s ctor args uniq k => do
    checkCode Δ (← Γ.reuse ctors x s ctor args uniq known) k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns
  | .dropSlot s k => do
    checkCode Δ (← Γ.dropSlot s) k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns
  | .ensureUnique dst src k => do
    if allowUniqReset then
      throw s!"ensureUnique v{dst}: disallowed while allowUniqReset = true"
    checkCode Δ (← Γ.ensureUnique dst src) k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns
  | .jp j ps captured rec body k => do
    unless nodupVars captured do throw s!"join j{j}: repeated captured variable"
    Γ.needCaptured j captured
    let us := jUniqs.getD j []
    checkCode (if rec then Δ.insert j captured else Δ) (Γ.enterWith captured ps us (jDuns.getD j []))
      body borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns
    checkCode (Δ.insert j captured) Γ k borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns
  | .jmp j args => do
    let some captured := Δ.get? j | throw s!"jump to unknown join j{j}"
    let us := jUniqs.getD j []
    unless Γ.dunArgs (zipAnd us (jDuns.getD j [])) [] args do
      throw s!"jump to j{j}: an argument passed to a deep-unique join parameter is not deeply unique"
    let Γ ← if us.isEmpty then Γ.takeArgs args else Γ.takeOwnedUniqueArgs [] us args
    let Γ ← Γ.takeVars captured
    Γ.closed s!"jump to j{j}"
  | .case x alts dflt => do
    Γ.need x "scrutinised"
    checkAlts Δ Γ x alts borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns
    checkOpt Δ Γ dflt borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns
  | .ret a => do
    match a with
    | .var y =>
      if retUniq && !Γ.isUniq y then
        throw s!"return v{y}: not statically unique for @[unique] return"
      if retDun && !Γ.isDun y then
        throw s!"return v{y}: not deeply unique for deep-unique return"
    | _ => pure ()
    (← Γ.takeArg a).closed "return"
  | .tcall f args => do
    let bs := borrows.getD f []
    let (us, calleeRetU) := uniqs.getD f ([], false)
    if retUniq && !calleeRetU then
      throw s!"tail call of f{f}: callee does not guarantee @[unique] return"
    if retDun && !(duns.getD f ([], false)).2 then
      throw s!"tail call of f{f}: callee does not guarantee deep-unique return"
    unless Γ.dunArgs (duns.getD f ([], false)).1 bs args do
      throw s!"tail call of f{f}: an argument passed to a deep-unique parameter is not deeply unique"
    let Γ₁ ← Γ.takeOwnedUniqueArgs bs us args
    Γ₁.checkTailBorrowed bs args
    Γ₁.closed s!"tail call of f{f}"
  | .trap => .ok ()
def checkAlts (Δ : JCtx) (Γ : Ctx) (x : Var) (alts : List Alt) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (retUniq : Bool := false)
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (allowUniqReset : Bool := true) (natCells : Bool := false)
    (duns : DunSigs := .leaf) (retDun : Bool := false) (jDuns : JDun := .leaf) :
    Except String Unit :=
  match alts with
  | [] => .ok ()
  | .mk key body :: rest => do
    checkCode Δ (Γ.setCtor x key) body borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns
    checkAlts Δ Γ x rest borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns
def checkOpt (Δ : JCtx) (Γ : Ctx) (dflt : Option Code) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (retUniq : Bool := false)
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (allowUniqReset : Bool := true) (natCells : Bool := false)
    (duns : DunSigs := .leaf) (retDun : Bool := false) (jDuns : JDun := .leaf) :
    Except String Unit :=
  match dflt with
  | none => .ok ()
  | some c => checkCode Δ Γ c borrows uniqs retUniq ctors known jUniqs allowUniqReset natCells duns retDun jDuns
end

-- The candidate erases to the source (`eraseCode c = s`), decided without building `eraseCode`.
mutual
def erases : Code → Fir.Code → Bool
  | .act _ k, s => erases k s
  | .bind x r k, .bind x' r' k' => decide (x = x') && decide (r = r') && erases k k'
  | .reset _ _ _ _ _ k, s => erases k s
  | .reuse x _ c args _ k, .bind x' (.ctor c' args') k' =>
    decide (x = x') && decide (c = c') && decide (args = args') && erases k k'
  | .dropSlot _ k, s => erases k s
  | .ensureUnique dst src k, .bind x (.arg (.var y)) k' =>
    decide (dst = x) && decide (src = y) && erases k k'
  | .jp j ps _ rec b k, .jp j' ps' rec' b' k' =>
    decide (j = j') && decide (ps = ps') && decide (rec = rec') && erases b b' && erases k k'
  | .jmp j args, .jmp j' args' => decide (j = j') && decide (args = args')
  | .case x alts d, .case x' alts' d' => decide (x = x') && erasesAlts alts alts' && erasesOpt d d'
  | .ret a, .ret a' => decide (a = a')
  | .tcall f args, .tcall f' args' => decide (f = f') && decide (args = args')
  | .trap, .trap => true
  | _, _ => false
def erasesAlts : List Alt → List Fir.Alt → Bool
  | [], [] => true
  | .mk key b :: rest, .mk key' b' :: rest' => decide (key = key') && erases b b' && erasesAlts rest rest'
  | _, _ => false
def erasesOpt : Option Code → Option Fir.Code → Bool
  | none, none => true
  | some c, some s => erases c s
  | _, _ => false
end

def sameShape : Src.NatMap Fir.Fun → Src.NatMap Code → Bool
  | .leaf, .leaf => true
  | .node v z o, .node v' z' o' => v.isSome == v'.isSome && sameShape z z' && sameShape o o'
  | _, _ => false

/-- Validate per-function borrow masks: exported entry points own all parameters (external ABI),
and every declared mask matches its function's parameter arity. -/
def borrowsValid (F : Fir.Program) (borrows : BorrowSigs) : Bool :=
  F.exports.all (fun f => (borrows.getD f []).all (!·)) &&
  (List.range F.size).all fun f =>
    match F.fun? f, borrows.get? f with
    | some fd, some bs => bs.length == fd.params.length
    | _, none => true
    | none, some _ => false

/-- Validate per-function uniqueness signatures: exported entry points never assume `@[unique]`
parameters (external ABI), every declared mask matches arity, and no parameter is both
`@[borrowed]` and `@[unique]`. -/
def uniqsValid (F : Fir.Program) (borrows : BorrowSigs) (uniqs : UniqSigs) : Bool :=
  F.exports.all (fun f => ((uniqs.getD f ([], false)).1).all (!·)) &&
  (List.range F.size).all fun f =>
    match F.fun? f, uniqs.get? f with
    | some fd, some (us, _) =>
      let bs := borrows.getD f []
      us.length == fd.params.length &&
        (us.zip bs).all fun (u, b) => !(u && b)
    | _, none => true
    | none, some _ => false

/-! ## Untrusted join-point `@[unique]` inference (validated fail-closed by `checkCode`) -/

mutual
def seedJUniqCode (c : Code) (acc : JUniq) : JUniq :=
  match c with
  | .act _ k | .bind _ _ k | .reset _ _ _ _ _ k | .reuse _ _ _ _ _ k | .dropSlot _ k
  | .ensureUnique _ _ k =>
    seedJUniqCode k acc
  | .jp j ps _ _ body k =>
    let acc1 := acc.insert j (List.replicate ps.length true)
    seedJUniqCode k (seedJUniqCode body acc1)
  | .case _ alts d => seedJUniqOpt d (seedJUniqAlts alts acc)
  | .jmp .. | .ret .. | .tcall .. | .trap => acc

def seedJUniqAlts : List Alt → JUniq → JUniq
  | [], acc => acc
  | .mk _ body :: rest, acc => seedJUniqAlts rest (seedJUniqCode body acc)

def seedJUniqOpt : Option Code → JUniq → JUniq
  | none, acc => acc
  | some c, acc => seedJUniqCode c acc
end

/-- Refine a join's parameter uniqueness mask against one `.jmp j args` site from context `Γ`. -/
def refineJmpArgs (Γ : Ctx) : List Bool → List Arg → List Bool × Bool
  | [], _ => ([], false)
  | us, [] => (us, false)
  | u :: us, a :: as =>
    let (u', ch1) :=
      if u then
        match Γ.takeOwnedUniqueArgs [] [true] [a] with
        | .ok _ => (true, false)
        | .error _ => (false, true)
      else (false, false)
    match Γ.takeArg a with
    | .ok Γ' =>
      let (us', ch2) := refineJmpArgs Γ' us as
      (u' :: us', ch1 || ch2)
    | .error _ =>
      let restFalse := us.map fun _ => false
      let ch2 := us.any id
      (u' :: restFalse, ch1 || ch2)

mutual
def refineJUniqCode (Γ : Ctx) (c : Code) (borrows : BorrowSigs) (uniqs : UniqSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known) (st : JUniq × Bool)
    (natCells : Bool := false) : JUniq × Bool :=
  match c with
  | .act (.inc x n) k =>
    match Γ.inc x n with
    | .ok Γ' => refineJUniqCode Γ' k borrows uniqs ctors known st natCells
    | .error _ => st
  | .act (.dec x) k =>
    match Γ.dec x with
    | .ok Γ' => refineJUniqCode Γ' k borrows uniqs ctors known st natCells
    | .error _ => st
  | .bind x r k =>
    match bindStepN Γ x r borrows uniqs ctors natCells .leaf known.natSucc with
    | .ok Γ' => refineJUniqCode Γ' k borrows uniqs ctors known st natCells
    | .error _ => st
  | .reset s x ctor fields uniq k =>
    match Γ.reset ctors s x ctor fields uniq known with
    | .ok Γ' => refineJUniqCode Γ' k borrows uniqs ctors known st natCells
    | .error _ => st
  | .reuse x s ctor args uniq k =>
    match Γ.reuse ctors x s ctor args uniq known with
    | .ok Γ' => refineJUniqCode Γ' k borrows uniqs ctors known st natCells
    | .error _ => st
  | .dropSlot s k =>
    match Γ.dropSlot s with
    | .ok Γ' => refineJUniqCode Γ' k borrows uniqs ctors known st natCells
    | .error _ => st
  | .ensureUnique dst src k =>
    match Γ.ensureUnique dst src with
    | .ok Γ' => refineJUniqCode Γ' k borrows uniqs ctors known st natCells
    | .error _ => st
  | .jp j ps captured _ body k =>
    let us := st.1.getD j []
    let st1 := refineJUniqCode (Γ.enterWith captured ps us) body borrows uniqs ctors known st natCells
    refineJUniqCode Γ k borrows uniqs ctors known st1 natCells
  | .jmp j args =>
    let us := st.1.getD j []
    if us.isEmpty then st
    else
      let (us', ch) := refineJmpArgs Γ us args
      if ch then (st.1.insert j us', true) else st
  | .case x alts d =>
    let st1 := refineJUniqAlts Γ x alts borrows uniqs ctors known st natCells
    refineJUniqOpt Γ d borrows uniqs ctors known st1 natCells
  | .ret .. | .tcall .. | .trap => st

def refineJUniqAlts (Γ : Ctx) (x : Var) (alts : List Alt) (borrows : BorrowSigs) (uniqs : UniqSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known) (st : JUniq × Bool)
    (natCells : Bool := false) : JUniq × Bool :=
  match alts with
  | [] => st
  | .mk key body :: rest =>
    let st1 := refineJUniqCode (Γ.setCtor x key) body borrows uniqs ctors known st natCells
    refineJUniqAlts Γ x rest borrows uniqs ctors known st1 natCells

def refineJUniqOpt (Γ : Ctx) (d : Option Code) (borrows : BorrowSigs) (uniqs : UniqSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known) (st : JUniq × Bool)
    (natCells : Bool := false) : JUniq × Bool :=
  match d with
  | none => st
  | some c => refineJUniqCode Γ c borrows uniqs ctors known st natCells
end

/-- Prune all-`false` join masks so joins with no `@[unique]` params take the fast `takeArgs` path. -/
def pruneJUniq (ju : JUniq) : JUniq :=
  ju.toList.foldl (init := .leaf) fun acc (j, us) =>
    if us.any id then acc.insert j us else acc

/-- Total fuel-bounded optimistic fixed-point inferring join-point `@[unique]` masks for one function
body (outside the TCB; validated fail-closed by `checkCode`). -/
def inferJUniq (Γ0 : Ctx) (body : Code) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (natCells : Bool := false) : JUniq :=
  let init := seedJUniqCode body .leaf
  let rec go : Nat → JUniq → JUniq
    | 0, ju => ju
    | fuel + 1, ju =>
      let (ju', ch) := refineJUniqCode Γ0 body borrows uniqs ctors known (ju, false) natCells
      if ch then go fuel ju' else ju'
  pruneJUniq (go 64 init)

/-- Deterministic join-point `@[unique]` map selected by `checkBodyE`: prefers `inferJUniq` when
accepted by `checkCode`, falling back to `.leaf` otherwise (preserving backwards compatibility
with canonical `lowerCode` proofs). -/
def effectiveJUniq (fd : Fir.Fun) (body : Code) (borrows : BorrowSigs := .leaf)
    (selfBorrows : List Bool := []) (uniqs : UniqSigs := .leaf)
    (selfUniq : List Bool × Bool := ([], false))
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (allowUniqReset : Bool := true) (natCells : Bool := false) : JUniq :=
  let Γ0 := Ctx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1
  let ju := inferJUniq Γ0 body borrows uniqs ctors known natCells
  if (checkCode .leaf Γ0 body borrows uniqs selfUniq.2 ctors known ju allowUniqReset natCells).isOk then ju
  else .leaf

/-- Check one function body against its Fir source, with the reason for refusal.
Automatically infers join-point `@[unique]` masks (`inferJUniq`, falling back to `.leaf` if needed)
with zero certificate format changes. -/
def checkBodyE (fd : Fir.Fun) (body : Code) (borrows : BorrowSigs := .leaf)
    (selfBorrows : List Bool := []) (uniqs : UniqSigs := .leaf)
    (selfUniq : List Bool × Bool := ([], false))
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (allowUniqReset : Bool := true) (natCells : Bool := false) :
    Except String Unit := do
  unless erases body fd.body do throw "ownership code does not erase to the Fir body"
  let Γ0 := Ctx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1
  let ju := inferJUniq Γ0 body borrows uniqs ctors known natCells
  match checkCode .leaf Γ0 body borrows uniqs selfUniq.2 ctors known ju allowUniqReset natCells with
  | .ok () => .ok ()
  | .error e =>
    match checkCode .leaf Γ0 body borrows uniqs selfUniq.2 ctors known .leaf allowUniqReset natCells with
    | .ok () => .ok ()
    | .error _ => .error e

/-- The listed functions' candidates, with the reason for the first refusal. -/
def checkFuns (F : Fir.Program) (candidate : Src.NatMap Code) (fs : List FunId)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf)
    (allowUniqReset : Bool := true) (natCells : Bool := false) :
    Except String Unit :=
  match fs with
  | [] => .ok ()
  | f :: fs =>
    match F.fun? f, candidate.get? f with
    | some fd, some body =>
      match checkBodyE fd body borrows (borrows.getD f []) uniqs (uniqs.getD f ([], false))
          F.ctors F.known allowUniqReset natCells with
      | .ok () => checkFuns F candidate fs borrows uniqs allowUniqReset natCells
      | .error e => .error s!"f{f}: {e}"
    | _, _ => .error s!"f{f}: missing"

/-- Every numbered function's candidate, with the reason for the first refusal. -/
def checkMapE (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false) :
    Except String Unit := do
  unless sameShape F.funs candidate do throw "candidate and source function maps differ in shape"
  checkFuns F candidate (List.range F.size) borrows uniqs (!mapHasEnsureUnique candidate) natCells

/-- **The ownership checker.** Same source domain as `checkPlainMap` (written contracts
`.many`/shared only); `checkContractOwned` takes `checkContractPlainMap`'s. -/
def checkOwned (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false) :
    Bool :=
  programDomain F && checkBoolPins F && borrowsValid F borrows && uniqsValid F borrows uniqs &&
    (checkMapE F candidate borrows uniqs natCells).isOk

def checkContractOwned (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false) :
    Bool :=
  contractProgramDomain F && checkBoolPins F && borrowsValid F borrows && uniqsValid F borrows uniqs &&
    (checkMapE F candidate borrows uniqs natCells).isOk

/-! ## Written mode contracts as verified lower bounds (O1, DO-25)

Every written `@borrowed` parameter, `@unique` parameter (on non-exported functions, since
exported entry points own all parameters at the external ABI), and `@unique` result mode in
`Fir.Fun` must be satisfied by the verified `(borrows, uniqs)` signatures, or admission refuses
with a diagnostic naming the function, parameter/result, and unhonoured written contract. -/

/-- The source constant a global key originates from, if any: specialisations, workers, lifted
lambdas and entries inherit their base's. The same map as `Recheck.DefAsserts.gkeyOrigin?`,
which this module cannot import. -/
def funKeyOrigin? : Key.GKey → Option Src.CId
  | .const c _ | .byName c _ | .recStar c _ => some c
  | .wrapper h _ =>
    match h with
    | .ctor c | .quotMk c | .quotLift c | .recr c | .cases c => some c
    | .prim _ | .word .. | .array _ | .limb _ => none
  | .spec g _ | .worker g _ | .lam g _ | .entry g _ => funKeyOrigin? g
  | .dispatch _ => none

/-- How a refusal names function `f`: `constant <c>` when it is source constant `c`'s own body,
`function f<f> (constant <c>)` when it is derived from `c` (a specialisation, worker, lifted
λ or entry), else `function f<f>`. The CLI replaces `constant <c>` with the constant's name and
address. -/
def writtenLabel (f : FunId) (fd : Fir.Fun) : String :=
  match fd.key, funKeyOrigin? fd.key with
  | .const c _, _ => s!"constant {c}"
  | _, some c => s!"function f{f} (constant {c})"
  | _, none => s!"function f{f}"

/-- Verify written parameter contracts on a non-exported function (named `who` in refusals) in
one linear pass. -/
def writtenParamsHonouredE (who : String) (idx : Nat) :
    List (Var × Fir.Rep) → List Ixon.V3.BinderMode → List Bool → List Bool → Except String Unit
  | [], _, _, _ => .ok ()
  | (v, _) :: ps, cs, bs, us => do
    let c := cs.headD .many
    let b := bs.headD false
    let u := us.headD false
    if c.isBorrowed && !b then
      throw s!"{who} parameter {idx} (v{v}): @[borrowed] not honoured"
    if c.isUnique && !c.isBorrowed && !u then
      throw s!"{who} parameter {idx} (v{v}): @[unique] not honoured"
    writtenParamsHonouredE who (idx + 1) ps cs.tail bs.tail us.tail

/-- Verify all written contracts on one function `f`. Exported entry points own all parameters
at the external ABI, so only their written `@unique` result mode is checked; internal functions
must honour every written `@borrowed` parameter, `@unique` parameter, and `@unique` result. -/
def writtenFunHonouredE (isExport : Bool) (f : FunId) (fd : Fir.Fun)
    (bs us : List Bool) (retU : Bool) : Except String Unit := do
  unless isExport do
    writtenParamsHonouredE (writtenLabel f fd) 0 fd.params fd.contracts bs us
  if fd.result.isUnique && !retU then
    throw s!"{writtenLabel f fd} result: @[unique] not honoured"

/-- Verify written contracts across a list of function IDs, returning the first named refusal. -/
def writtenFunsHonouredE (F : Fir.Program) (borrows : BorrowSigs) (uniqs : UniqSigs) :
    List FunId → Except String Unit
  | [] => .ok ()
  | f :: fs =>
    match F.fun? f with
    | none => writtenFunsHonouredE F borrows uniqs fs
    | some fd => do
      let bs := borrows.getD f []
      let (us, retU) := uniqs.getD f ([], false)
      writtenFunHonouredE (F.exports.contains f) f fd bs us retU
      writtenFunsHonouredE F borrows uniqs fs

/-- Verify that every written `@borrowed` and `@unique` contract in `F` is honoured by
`(borrows, uniqs)`, with a named diagnostic on the first violation. -/
def writtenHonouredE (F : Fir.Program) (borrows : BorrowSigs) (uniqs : UniqSigs) :
    Except String Unit :=
  writtenFunsHonouredE F borrows uniqs (List.range F.size)

/-- Boolean predicate: every written mode contract in `F` is honoured by `(borrows, uniqs)`. -/
def writtenHonoured (F : Fir.Program) (borrows : BorrowSigs) (uniqs : UniqSigs) : Bool :=
  (writtenHonouredE F borrows uniqs).isOk

/-- Contract-aware ownership checker enforcing written `@borrowed`/`@unique` lower bounds. -/
def checkContractOwnedHonoured (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false) :
    Bool :=
  checkContractOwned F candidate borrows uniqs natCells && writtenHonoured F borrows uniqs

/-! ## Deep uniqueness (`dun ⊆ uniq`), static deep drop, and semantic `@[no_rc]` (O2)

`DeepCtx` extends `Ctx` with a set `dun` of deeply unique variables (`dun ⊆ uniq`): every heap
cell reachable from a `dun` value is `.live 1 .dyn` with zero external owners and no internal
sharing (a uniquely owned tree).

Key rules:
* Valid immediates (`ImmUniq`) are in `dun`.
* Fresh non-empty constructor allocation `.ctor c args` enters `dun` when every argument is
  consumed from `dun` (each non-immediate argument is erased on take, ruling out duplicates).
* `.reset s x ctor fields uniq` on a `dun` scrutinee `x` promotes every non-immediate live
  projected field into both `uniq` and `dun`, preserving uniqueness across recursive pattern
  matches on trees, lists, and records.
* `.reuse x s ctor args uniq` on a unique slot with all-`dun` arguments binds `x` in `dun`.
* A `.dec x` where `x ∈ dun` is a static deep drop: its iterative release visits only `rc = 1`
  cells (zero shared-count branches; a single free-list push on leaf cells).
* Semantic `@[no_rc]` (`checkNoRcCode`) requires zero `.inc`, zero `.ensureUnique`, static-unique
  `reset`/`reuse`/`dropSlot`, and every `.dec x` on a `dun` variable. -/

/-- Whether `ds` is a subset of `us` (`ds[i] = true → us[i] = true`). -/
def maskSub : List Bool → List Bool → Bool
  | [], _ => true
  | d :: ds, u :: us => (!d || u) && maskSub ds us
  | d :: ds, [] => !d && maskSub ds []

/-- Validate per-function deep-uniqueness signatures: exported entry points never assume `dun`
parameters (external ABI), every declared mask matches arity, `dun ⊆ uniq`, and `retDun → retU`. -/
def dunsValid (F : Fir.Program) (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs) :
    Bool :=
  F.exports.all (fun f => ((duns.getD f ([], false)).1).all (!·)) &&
  (List.range F.size).all fun f =>
    match F.fun? f, duns.get? f with
    | some fd, some (ds, retD) =>
      let bs := borrows.getD f []
      let (us, retU) := uniqs.getD f ([], false)
      ds.length == fd.params.length &&
        maskSub ds us &&
        (ds.zip bs).all (fun (d, b) => !(d && b)) &&
        (!retD || retU)
    | _, none => true
    | none, some _ => false

/-- Per-program signatures that the certificate does not carry: deep-uniqueness parameter and
result signatures, and per-function join-point `@[unique]` and deep-uniqueness masks. They are
untrusted producer output; `checkOwnedJ` validates the one triple it is given. -/
structure OwnSigs where
  duns : DunSigs := .leaf
  jUniqs : Src.NatMap JUniq := .leaf
  jDuns : Src.NatMap JDun := .leaf

/-- Check one function body at the given deep-uniqueness signatures and join masks. -/
def checkBodyEJ (fd : Fir.Fun) (body : Code) (borrows : BorrowSigs := .leaf)
    (selfBorrows : List Bool := []) (uniqs : UniqSigs := .leaf)
    (selfUniq : List Bool × Bool := ([], false))
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (allowUniqReset : Bool := true) (natCells : Bool := false)
    (duns : DunSigs := .leaf) (selfDun : List Bool × Bool := ([], false))
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf) :
    Except String Unit := do
  unless erases body fd.body do throw "ownership code does not erase to the Fir body"
  checkCode .leaf (Ctx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1 selfDun.1) body
    borrows uniqs selfUniq.2 ctors known jUniqs allowUniqReset natCells duns selfDun.2 jDuns

def checkFunsJ (F : Fir.Program) (candidate : Src.NatMap Code) (fs : List FunId)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf)
    (allowUniqReset : Bool := true) (natCells : Bool := false) (sigs : OwnSigs) :
    Except String Unit :=
  match fs with
  | [] => .ok ()
  | f :: fs =>
    match F.fun? f, candidate.get? f with
    | some fd, some body =>
      match checkBodyEJ fd body borrows (borrows.getD f []) uniqs (uniqs.getD f ([], false))
          F.ctors F.known allowUniqReset natCells sigs.duns (sigs.duns.getD f ([], false))
          (sigs.jUniqs.getD f .leaf) (sigs.jDuns.getD f .leaf) with
      | .ok () => checkFunsJ F candidate fs borrows uniqs allowUniqReset natCells sigs
      | .error e => .error s!"f{f}: {e}"
    | _, _ => .error s!"f{f}: missing"

def checkMapEJ (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false)
    (sigs : OwnSigs) : Except String Unit := do
  unless sameShape F.funs candidate do throw "candidate and source function maps differ in shape"
  checkFunsJ F candidate (List.range F.size) borrows uniqs (!mapHasEnsureUnique candidate) natCells
    sigs

/-- The ownership checker at one producer-supplied signature triple `sigs`. -/
def checkOwnedJ (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false)
    (sigs : OwnSigs) : Bool :=
  programDomain F && checkBoolPins F && borrowsValid F borrows && uniqsValid F borrows uniqs &&
    dunsValid F borrows uniqs sigs.duns && (checkMapEJ F candidate borrows uniqs natCells sigs).isOk

def checkContractOwnedJ (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (natCells : Bool := false)
    (sigs : OwnSigs) : Bool :=
  contractProgramDomain F && checkBoolPins F && borrowsValid F borrows && uniqsValid F borrows uniqs &&
    dunsValid F borrows uniqs sigs.duns && (checkMapEJ F candidate borrows uniqs natCells sigs).isOk

/-- Ownership context extended with deep uniqueness `dun ⊆ uniq`. -/
structure DeepCtx where
  ctx : Ctx := {}
  dun : Src.NatSet := .leaf
  deriving Inhabited

namespace DeepCtx

def isDun (Γ : DeepCtx) (x : Var) : Bool := Γ.dun.contains x

/-- Clear all non-immediate `dun` entries (preserving `dun` on immediates only).
Required whenever an operation may increment the reference count of a heap cell
reachable from an existing `dun` root (non-immediate `inc`, non-immediate `@borrowed`
call argument, or read-sharing array primitive). -/
def clearNonImmDun (Γ : DeepCtx) : DeepCtx :=
  { Γ with dun := interSet Γ.ctx.imm Γ.dun }

def clearUniqDun (Γ : DeepCtx) (x : Var) : DeepCtx :=
  { ctx := Γ.ctx.clearUniq x, dun := Γ.dun.erase x }

def addOwn (Γ : DeepCtx) (x : Var) (n : Nat) : DeepCtx :=
  { Γ with ctx := Γ.ctx.addOwn x n }

def addUniqOwn (Γ : DeepCtx) (x : Var) : DeepCtx :=
  { Γ with ctx := Γ.ctx.addUniqOwn x }

def addDunOwn (Γ : DeepCtx) (x : Var) : DeepCtx :=
  { ctx := Γ.ctx.addUniqOwn x, dun := Γ.dun.insert x }

def setImm (Γ : DeepCtx) (x : Var) : DeepCtx :=
  { ctx := Γ.ctx.setImm x, dun := Γ.dun.erase x }

def setImmDun (Γ : DeepCtx) (x : Var) : DeepCtx :=
  { ctx := Γ.ctx.setImmUniq x, dun := Γ.dun.insert x }

def setBorrow (Γ : DeepCtx) (x : Var) : DeepCtx :=
  { Γ with ctx := Γ.ctx.setBorrow x }

def setPbrw (Γ : DeepCtx) (x : Var) : DeepCtx :=
  { Γ with ctx := Γ.ctx.setPbrw x }

def setCtor (Γ : DeepCtx) (x : Var) (key : Key.CtorKey) : DeepCtx :=
  { Γ with ctx := Γ.ctx.setCtor x key }

def setProj (Γ : DeepCtx) (x y : Var) (key : Key.CtorKey) (idx : Nat) : DeepCtx :=
  { Γ with ctx := Γ.ctx.setProj x y key idx }

def release (Γ : DeepCtx) : DeepCtx :=
  { Γ with ctx := Γ.ctx.release }

def cutDunIf (Γ : DeepCtx) (cut : Bool) : DeepCtx :=
  { Γ with ctx := Γ.ctx.cutDunIf cut }

/-- Consume one token of `x`. Immediates stay in `dun`; non-immediates are erased from `dun`. -/
def take (Γ : DeepCtx) (x : Var) : Except String DeepCtx := do
  let c' ← Γ.ctx.take x
  if Γ.ctx.isImm x then
    return { Γ with ctx := c' }
  else
    return { ctx := c', dun := Γ.dun.erase x }

def takeArg (Γ : DeepCtx) : Arg → Except String DeepCtx
  | .var x => Γ.take x
  | _ => .ok Γ

def takeVars : DeepCtx → List Var → Except String DeepCtx
  | Γ, [] => .ok Γ
  | Γ, x :: xs => do takeVars (← Γ.take x) xs

/-- Consume arguments left-to-right, returning `(Γ', allDun)` where `allDun = true` iff every
argument was deeply unique (immediates/literals/erased or `dun` variables consumed uniquely). -/
def takeArgsCheckDun : DeepCtx → List Arg → Except String (DeepCtx × Bool)
  | Γ, [] => .ok (Γ, true)
  | Γ, .var x :: as => do
    let xDun := Γ.isDun x
    let Γ₁ ← Γ.take x
    let (Γ₂, restDun) ← takeArgsCheckDun Γ₁ as
    return (Γ₂, xDun && restDun)
  | Γ, _ :: as => takeArgsCheckDun Γ as

/-- Consume non-borrowed call/jump arguments, checking both shallow `@unique` (`us`) and deep
`@unique` (`ds`) preconditions. -/
def takeOwnedUniqDunArgs :
    DeepCtx → List Bool → List Bool → List Bool → List Arg → Except String DeepCtx
  | Γ, _, _, _, [] => .ok Γ
  | Γ, true :: bs, us, ds, _ :: as =>
    takeOwnedUniqDunArgs Γ bs us.tail ds.tail as
  | Γ, bs, us, ds, a :: as => do
    let reqU := us.headD false
    let reqD := ds.headD false
    match a with
    | .var x =>
      if reqU && !Γ.ctx.isUniq x then
        throw s!"v{x} passed to @unique parameter is not statically unique"
      if reqD && !Γ.isDun x then
        throw s!"v{x} passed to deep-unique parameter is not deeply unique"
      takeOwnedUniqDunArgs (← Γ.take x) bs.tail us.tail ds.tail as
    | _ => takeOwnedUniqDunArgs Γ bs.tail us.tail ds.tail as

/-- Clear shallow uniqueness on borrowed non-immediate arguments and invalidate all
non-immediate `dun` entries whenever any non-immediate argument is passed as `@borrowed`
(a callee with a borrowed heap reference may `inc` it or any projected child). -/
def clearBorrowedUniqDun : DeepCtx → List Bool → List Arg → DeepCtx
  | Γ, _, [] => Γ
  | Γ, true :: bs, .var x :: as =>
    let Γ' := if Γ.ctx.isImm x then Γ else (Γ.clearUniqDun x).clearNonImmDun
    clearBorrowedUniqDun Γ' bs as
  | Γ, _ :: bs, _ :: as => clearBorrowedUniqDun Γ bs as
  | Γ, [], _ => Γ

/-- Unit increment: on any non-immediate `x`, clears all non-immediate `dun` entries because `x`
may alias a borrowed projection or array element inside any live `dun` subtree. -/
def inc (Γ : DeepCtx) (x : Var) (n : Nat) : Except String DeepCtx := do
  let c' ← Γ.ctx.inc x n
  if Γ.ctx.isImm x then return { Γ with ctx := c' }
  else return { ctx := c', dun := interSet Γ.ctx.imm Γ.dun }

/-- Release one token of `x` and advance the borrow epoch. -/
def dec (Γ : DeepCtx) (x : Var) : Except String DeepCtx := do
  let Γ₁ ← Γ.take x
  return Γ₁.release

/-- Promote projected fields of a `reset`. When `xIsDun = true`, every non-immediate freshly
promoted field enters both `uniq` and `dun` (sound because `x` is a uniquely owned tree with
disjoint subtrees and zero external owners). -/
def promoteResetFieldsDun (Γ0 : DeepCtx) (x : Var) (key : Key.CtorKey) (xIsDun : Bool) :
    Nat → List (Option Var) → DeepCtx → Except String DeepCtx
  | _, [], Γ => .ok Γ
  | j, none :: rest, Γ => promoteResetFieldsDun Γ0 x key xIsDun (j + 1) rest Γ
  | j, some v :: rest, Γ => do
    if v == x then throw s!"reset v{x}: field {j} aliases scrutinee"
    unless Γ0.ctx.projOf.get? v == some (x, key, j) do
      throw s!"reset v{x}: v{v} is not a projection of field {j} of v{x}"
    unless Γ0.ctx.avail v do
      throw s!"reset v{x}: projected field v{v} is not available"
    let Γ' : DeepCtx :=
      if Γ.ctx.isImm v then Γ
      else if xIsDun && Γ.ctx.tokens v == 0 && !Γ.ctx.isPbrw v then
        { ctx := ({ Γ.ctx with brw := Γ.ctx.brw.erase v, dun := Γ.ctx.dun.erase v }.addUniqOwn v)
          dun := Γ.dun.insert v }
      else
        { ctx := ({ Γ.ctx with brw := Γ.ctx.brw.erase v, uniq := Γ.ctx.uniq.erase v,
                               dun := Γ.ctx.dun.erase v }.addOwn v 1)
          dun := Γ.dun.erase v }
    promoteResetFieldsDun Γ0 x key xIsDun (j + 1) rest Γ'

/-- Check `.reset s x ctor fields uniq` with deep-uniqueness field promotion. -/
def reset (Γ : DeepCtx) (ctors : List Lam.CtorInfo) (s : Nat) (x : Var) (ctor : Fir.CtorInfo)
    (fields : List (Option Var)) (uniq : Bool) (known : Lam.Known := {}) : Except String DeepCtx := do
  unless Fir.CtorInfo.ofKey ctors ctor.key == some ctor do
    throw s!"reset s{s}: constructor does not match program constructor table"
  if known.natZero == some ctor.key || known.natSucc == some ctor.key then
    throw s!"reset s{s}: cannot reset Nat constructor"
  let some cls := Ctx.validReuseCtor ctor | throw s!"reset s{s}: invalid constructor layout"
  if Γ.ctx.rset.contains s then throw s!"reset s{s}: slot already live"
  unless Γ.ctx.ctorOf.get? x == some ctor.key do
    throw s!"reset s{s}: v{x} is not known to have constructor tag"
  unless fields.length == ctor.arity do
    throw s!"reset s{s}: field list length {fields.length} != arity {ctor.arity}"
  if Γ.ctx.isImm x then throw s!"reset s{s}: cannot reset immediate v{x}"
  if uniq && !Γ.ctx.isUniq x then
    throw s!"reset s{s}: static unique reset on non-unique v{x}"
  let xIsDun := Γ.isDun x
  let Γ₁ ← Γ.take x
  let Γ₂ ← promoteResetFieldsDun Γ x ctor.key xIsDun 0 fields Γ₁
  return { Γ₂.release with ctx := { Γ₂.release.ctx with rset := Γ₂.ctx.rset.insert s (cls, uniq) } }

/-- Check `.reuse x s ctor args uniq`: binds `x` in `dun` iff the slot is statically unique and
every constructor argument was deeply unique. -/
def reuse (Γ : DeepCtx) (ctors : List Lam.CtorInfo) (x : Var) (s : Nat) (ctor : Fir.CtorInfo)
    (args : List Arg) (uniq : Bool) (known : Lam.Known := {}) : Except String DeepCtx := do
  if Γ.ctx.known x then throw s!"v{x} rebound"
  unless Fir.CtorInfo.ofKey ctors ctor.key == some ctor do
    throw s!"reuse v{x}: constructor does not match program constructor table"
  if known.natZero == some ctor.key || known.natSucc == some ctor.key then
    throw s!"reuse v{x}: cannot reuse for Nat constructor"
  let some cls := Ctx.validReuseCtor ctor | throw s!"reuse v{x}: invalid constructor layout"
  unless args.length == ctor.arity do
    throw s!"reuse v{x}: argument count {args.length} != arity {ctor.arity}"
  let some (slotCls, slotUniq) := Γ.ctx.rset.get? s | throw s!"reuse v{x}: slot s{s} is not live"
  unless slotCls == cls do
    throw s!"reuse v{x}: class mismatch (slot class {slotCls}, ctor class {cls})"
  if uniq && !slotUniq then
    throw s!"reuse v{x}: static unique reuse on non-unique slot s{s}"
  let Γ₁ : DeepCtx := { Γ with ctx := { Γ.ctx with rset := Γ.ctx.rset.erase s } }
  let (Γ₂, allDun) ← takeArgsCheckDun Γ₁ args
  return { (if slotUniq && allDun then Γ₂.addDunOwn x else Γ₂.addUniqOwn x) with
    ctx := (Γ₂.ctx.addUniqOwn x).markDun x (slotUniq && Γ.ctx.allDun args) }

def dropSlot (Γ : DeepCtx) (s : Nat) : Except String DeepCtx := do
  let c' ← Γ.ctx.dropSlot s
  return { Γ with ctx := c' }

def ensureUnique (Γ : DeepCtx) (dst src : Var) : Except String DeepCtx := do
  if Γ.ctx.known dst then throw s!"v{dst} already in scope"
  if Γ.ctx.isImm src then
    return if Γ.isDun src then Γ.setImmDun dst
      else if Γ.ctx.isUniq src then { ctx := Γ.ctx.setImmUniq dst, dun := Γ.dun.erase dst }
      else Γ.setImm dst
  else
    let Γ₁ ← Γ.take src
    return Γ₁.release.addUniqOwn dst

/-- Mark `.imm` argument positions as valid immediate & deeply unique. -/
def markImmDun : DeepCtx → List ArgUse → List Arg → DeepCtx
  | Γ, .imm :: us, .var x :: as => markImmDun (Γ.setImmDun x) us as
  | Γ, _ :: us, _ :: as => markImmDun Γ us as
  | Γ, _, _ => Γ

/-- Take `.consume` arguments of a primitive, tracking whether all consumed arguments were `dun`. -/
def takeConsumedDun : DeepCtx → List ArgUse → List Arg → Except String (DeepCtx × Bool)
  | Γ, .consume :: us, .var x :: as => do
    let d := Γ.isDun x
    let Γ₁ ← Γ.take x
    let (Γ₂, rd) ← takeConsumedDun Γ₁ us as
    return (Γ₂, d && rd)
  | Γ, .consume :: us, _ :: as => takeConsumedDun Γ us as
  | Γ, _ :: us, _ :: as => takeConsumedDun Γ us as
  | Γ, _, _ => .ok (Γ, true)

/-- Whether an argument is statically an immediate (literal, erased, or immediate variable). -/
def isImmArg (Γ : DeepCtx) : Arg → Bool
  | .var x => Γ.ctx.isImm x && Γ.isDun x
  | _ => true

/-- Whether an array primitive preserves deep uniqueness on its fresh result. -/
def arrResultIsDun (Γ : DeepCtx) (op : Src.ArrOp) (args : List Arg) (allConsumeDun : Bool) :
    Bool :=
  match op with
  | .empty => true
  | .set | .push | .pop => allConsumeDun
  | .replicate =>
    match args with
    | [_, fill] => Γ.isImmArg fill
    | _ => false
  | _ => false

/-- Whether an array primitive may increment elements of a `.read` (non-consumed) heap argument,
which could alias a child of an active `dun` root. -/
def arrOpMayShareRead : Src.ArrOp → Bool
  | .append | .extract | .copySlice | .ofList | .toList => true
  | _ => false

/-- Primitive step under `DeepCtx`. -/
def primStepDeep (Γ : DeepCtx) (op : Lam.Prim) (sig : PrimSig) (x : Var) (args : List Arg) :
    Except String DeepCtx := do
  Γ.ctx.needArgs args
  let (Γ₁, allConsumeDun) ← takeConsumedDun Γ sig.args args
  checkRead Γ₁.ctx sig.args args
  let Γ₂ := markImmDun Γ₁ sig.args args
  let Γ₃ := (if sig.release then Γ₂.release else Γ₂).cutDunIf sig.shareRead
  let Γ₃ := match op with
    | .arr aop => if arrOpMayShareRead aop then Γ₃.clearNonImmDun else Γ₃
    | _ => Γ₃
  match sig.result with
  | .imm => pure (Γ₃.setImmDun x)
  | .fresh true =>
    let isD := match op with
      | .arr aop => arrResultIsDun Γ aop args allConsumeDun
      | _ => false
    pure { (if isD then Γ₃.addDunOwn x else Γ₃.addUniqOwn x) with
      ctx := (Γ₃.ctx.addUniqOwn x).markDun x (Γ.ctx.freshDun sig args) }
  | .fresh false => pure (Γ₃.addOwn x 1)
  | .borrowed _ => pure (Γ₃.setBorrow x)

/-- Binding step under `DeepCtx`. -/
def bindStepDeep (Γ : DeepCtx) (x : Var) (r : Rhs) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (ctors : List Lam.CtorInfo := []) (natCells : Bool := false) : Except String DeepCtx :=
  match r with
  | .prim op args => primStepDeep Γ op (primSig ctors op args.length natCells) x args
  | .arg (.var y) =>
    if Γ.ctx.isImm y then
      .ok (if Γ.isDun y then Γ.setImmDun x
        else if Γ.ctx.isUniq y then { ctx := Γ.ctx.setImmUniq x, dun := Γ.dun.erase x }
        else Γ.setImm x)
    else if Γ.ctx.tokens y == 0 && Γ.ctx.isPbrw y then
      .ok (Γ.setPbrw x)
    else do
      let wasUniq := Γ.ctx.isUniq y && Γ.ctx.tokens y == 1
      let wasDun := Γ.isDun y && Γ.ctx.tokens y == 1
      let Γ₁ ← Γ.take y
      let Γ₂ := if wasDun then Γ₁.addDunOwn x else if wasUniq then Γ₁.addUniqOwn x else Γ₁.addOwn x 1
      return { Γ₂ with ctx := Γ₂.ctx.markDun x (Γ.ctx.isDun y && Γ.ctx.tokens y == 1) }
  | .arg _ => .ok (Γ.setImmDun x)
  | .ctor c args =>
    if c.arity == 0 then
      .ok (if ctor0Valid ctors c then Γ.setImmDun x else Γ.setImm x)
    else do
      let (Γ₁, allDun) ← takeArgsCheckDun Γ args
      return { (if allDun then Γ₁.addDunOwn x else Γ₁.addUniqOwn x) with
        ctx := (Γ₁.ctx.addUniqOwn x).markDun x (Γ.ctx.allDun args) }
  | .call f args => do
    let bs := borrows.getD f []
    let (us, retU) := uniqs.getD f ([], false)
    let (ds, retD) := duns.getD f ([], false)
    let Γ₁ ← takeOwnedUniqDunArgs Γ bs us ds args
    Γ₁.ctx.checkCallBorrowed bs args
    let Γ₂ := (Γ₁.clearBorrowedUniqDun bs args).release
    return if retU && retD then Γ₂.addDunOwn x else if retU then Γ₂.addUniqOwn x else Γ₂.addOwn x 1
  | .proj y key idx => do
    Γ.ctx.need y "projected"
    let Γ' :=
      if Γ.ctx.isImm y then Γ.setImmDun x
      else if Γ.ctx.isPbrw y then Γ.setPbrw x
      else Γ.setBorrow x
    return Γ'.setProj x y key idx

/-- `bindStepN` under `DeepCtx`: the field of a `Nat.succ` in the big-`Nat` mode under `succSig`
(`natPred`'s step, its result owned and not deeply unique; every non-immediate deeply unique
variable loses its marker, `clearNonImmDun`, as for a read-sharing array primitive), every other
binding by `bindStepDeep`, which it is in the default mode (`bindStepDeepN_false`). -/
def bindStepDeepN (Γ : DeepCtx) (x : Var) (r : Rhs) (borrows : BorrowSigs) (uniqs : UniqSigs)
    (duns : DunSigs) (ctors : List Lam.CtorInfo) (natCells : Bool) (succ : Option Key.CtorKey) :
    Except String DeepCtx :=
  match succProj natCells succ r with
  | some y => (primStepDeep Γ .natPred succSig x [.var y]).map DeepCtx.clearNonImmDun
  | none => Γ.bindStepDeep x r borrows uniqs duns ctors natCells

theorem bindStepDeepN_false (Γ : DeepCtx) (x : Var) (r : Rhs) (borrows : BorrowSigs)
    (uniqs : UniqSigs) (duns : DunSigs) (ctors : List Lam.CtorInfo) (succ : Option Key.CtorKey) :
    Γ.bindStepDeepN x r borrows uniqs duns ctors false succ =
      Γ.bindStepDeep x r borrows uniqs duns ctors false :=
  rfl

theorem bindStepDeepN_of_none {Γ : DeepCtx} {x : Var} {r : Rhs} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {duns : DunSigs} {ctors : List Lam.CtorInfo} {natCells : Bool}
    {succ : Option Key.CtorKey} (h : succProj natCells succ r = none) :
    Γ.bindStepDeepN x r borrows uniqs duns ctors natCells succ =
      Γ.bindStepDeep x r borrows uniqs duns ctors natCells := by
  simp only [bindStepDeepN, h]

/-- Join-body entry context inheriting immediates, valid immediate `dun`, `pbrw`, and certified
join-parameter uniqueness (`jUniqs`) and deep uniqueness (`jDuns ⊆ jUniqs`). -/
def enterWith (Γ : DeepCtx) (captured params : List Var)
    (jUniqs jDuns : List Bool := []) : DeepCtx :=
  let ctx := Γ.ctx.enterWith captured params jUniqs
  let baseDun := interSet Γ.ctx.imm Γ.dun
  let dun := (Ctx.entryUniqueParams params (zipAnd jUniqs jDuns)).foldl Src.NatSet.insert baseDun
  { ctx, dun }

/-- Function-entry `DeepCtx` with borrow, shallow-unique, and deep-unique masks (`dun ⊆ uniq`). -/
def entryWith (params : List Var) (borrows : List Bool)
    (uniqs duns : List Bool := []) : DeepCtx :=
  let ctx := Ctx.entryWith params borrows uniqs
  let dunList := Ctx.entryUnique params borrows (zipAnd uniqs duns)
  { ctx, dun := Src.NatMap.ofList (dunList.map (·, ())) }

end DeepCtx

mutual
/-- Deep-uniqueness ownership checker (`dun ⊆ uniq`, promoting `dun` across `reset` fields). -/
def checkDeepCode (Δ : JCtx) (Γ : DeepCtx) (c : Code) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (retUniq : Bool := false) (retDun : Bool := false)
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf)
    (allowUniqReset : Bool := true) (natCells : Bool := false) : Except String Unit :=
  match c with
  | .act (.inc x n) k => do
    checkDeepCode Δ (← Γ.inc x n) k borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset natCells
  | .act (.dec x) k => do
    checkDeepCode Δ (← Γ.dec x) k borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset natCells
  | .bind x r k => do
    if Γ.ctx.known x then throw s!"v{x} rebound"
    checkDeepCode Δ (← Γ.bindStepDeepN x r borrows uniqs duns ctors natCells known.natSucc) k borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset natCells
  | .reset s x ctor fields uniq k => do
    if uniq && !allowUniqReset then
      throw s!"reset s{s}: static unique reset cannot be combined with ensureUnique"
    checkDeepCode Δ (← Γ.reset ctors s x ctor fields uniq known) k borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset natCells
  | .reuse x s ctor args uniq k => do
    checkDeepCode Δ (← Γ.reuse ctors x s ctor args uniq known) k borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset natCells
  | .dropSlot s k => do
    checkDeepCode Δ (← Γ.dropSlot s) k borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset natCells
  | .ensureUnique dst src k => do
    if allowUniqReset then
      throw s!"ensureUnique v{dst}: disallowed while allowUniqReset = true"
    checkDeepCode Δ (← Γ.ensureUnique dst src) k borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset natCells
  | .jp j ps captured rec body k => do
    unless nodupVars captured do throw s!"join j{j}: repeated captured variable"
    Γ.ctx.needCaptured j captured
    let us := jUniqs.getD j []
    let ds := jDuns.getD j []
    checkDeepCode (if rec then Δ.insert j captured else Δ) (Γ.enterWith captured ps us ds) body
      borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset natCells
    checkDeepCode (Δ.insert j captured) Γ k borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset natCells
  | .jmp j args => do
    let some captured := Δ.get? j | throw s!"jump to unknown join j{j}"
    let us := jUniqs.getD j []
    let ds := jDuns.getD j []
    let Γ ← Γ.takeOwnedUniqDunArgs [] us (zipAnd us ds) args
    let Γ ← Γ.takeVars captured
    Γ.ctx.closed s!"jump to j{j}"
  | .case x alts dflt => do
    Γ.ctx.need x "scrutinised"
    checkDeepAlts Δ Γ x alts borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset natCells
    checkDeepOpt Δ Γ dflt borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset natCells
  | .ret a => do
    match a with
    | .var y =>
      if retUniq && !Γ.ctx.isUniq y then
        throw s!"return v{y}: not statically unique for @unique return"
      if retDun && !Γ.isDun y then
        throw s!"return v{y}: not deeply unique for deep-unique return"
    | _ => pure ()
    (← Γ.takeArg a).ctx.closed "return"
  | .tcall f args => do
    let bs := borrows.getD f []
    let (us, calleeRetU) := uniqs.getD f ([], false)
    let (ds, calleeRetD) := duns.getD f ([], false)
    if retUniq && !calleeRetU then
      throw s!"tail call of f{f}: callee does not guarantee @unique return"
    if retDun && !calleeRetD then
      throw s!"tail call of f{f}: callee does not guarantee deep-unique return"
    let Γ₁ ← Γ.takeOwnedUniqDunArgs bs us ds args
    Γ₁.ctx.checkTailBorrowed bs args
    Γ₁.ctx.closed s!"tail call of f{f}"
  | .trap => .ok ()

def checkDeepAlts (Δ : JCtx) (Γ : DeepCtx) (x : Var) (alts : List Alt) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (retUniq : Bool := false) (retDun : Bool := false)
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf)
    (allowUniqReset : Bool := true) (natCells : Bool := false) : Except String Unit :=
  match alts with
  | [] => .ok ()
  | .mk key body :: rest => do
    checkDeepCode Δ (Γ.setCtor x key) body borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset natCells
    checkDeepAlts Δ Γ x rest borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset natCells

def checkDeepOpt (Δ : JCtx) (Γ : DeepCtx) (dflt : Option Code) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (retUniq : Bool := false) (retDun : Bool := false)
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf)
    (allowUniqReset : Bool := true) (natCells : Bool := false) : Except String Unit :=
  match dflt with
  | none => .ok ()
  | some c => checkDeepCode Δ Γ c borrows uniqs duns retUniq retDun ctors known jUniqs jDuns allowUniqReset natCells
end

/-- Check one function body under deep uniqueness with given join-point masks. -/
def checkDeepBodyE (fd : Fir.Fun) (body : Code) (borrows : BorrowSigs := .leaf)
    (selfBorrows : List Bool := []) (uniqs : UniqSigs := .leaf)
    (selfUniq : List Bool × Bool := ([], false))
    (duns : DunSigs := .leaf) (selfDun : List Bool × Bool := ([], false))
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf)
    (allowUniqReset : Bool := true) (natCells : Bool := false) : Except String Unit := do
  unless erases body fd.body do throw "ownership code does not erase to the Fir body"
  let Γ0 := DeepCtx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1 selfDun.1
  checkDeepCode .leaf Γ0 body borrows uniqs duns selfUniq.2 selfDun.2 ctors known jUniqs jDuns
    allowUniqReset natCells

/-- Check all listed functions under deep uniqueness. -/
def checkDeepFuns (F : Fir.Program) (candidate : Src.NatMap Code) (fs : List FunId)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    (allowUniqReset : Bool := true) (natCells : Bool := false) : Except String Unit :=
  match fs with
  | [] => .ok ()
  | f :: fs =>
    match F.fun? f, candidate.get? f with
    | some fd, some body =>
      match checkDeepBodyE fd body borrows (borrows.getD f []) uniqs (uniqs.getD f ([], false))
          duns (duns.getD f ([], false)) F.ctors F.known
          (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf) allowUniqReset natCells with
      | .ok () => checkDeepFuns F candidate fs borrows uniqs duns jUniqsMap jDunsMap allowUniqReset natCells
      | .error e => .error s!"f{f}: {e}"
    | _, _ => .error s!"f{f}: missing"

def checkDeepMapE (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    (natCells : Bool := false) : Except String Unit := do
  unless sameShape F.funs candidate do throw "candidate and source function maps differ in shape"
  checkDeepFuns F candidate (List.range F.size) borrows uniqs duns jUniqsMap jDunsMap
    (!mapHasEnsureUnique candidate) natCells

/-- **The deep-uniqueness ownership checker (O2).** Admits contract-annotated programs with
verified deep uniqueness (`dun ⊆ uniq`), enabling static-unique `reset`/`reuse` across recursive
data structures and certifying static deep drops. -/
def checkDeepOwned (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    (natCells : Bool := false) : Bool :=
  contractProgramDomain F && checkBoolPins F && borrowsValid F borrows &&
    uniqsValid F borrows uniqs && dunsValid F borrows uniqs duns &&
    (checkDeepMapE F candidate borrows uniqs duns jUniqsMap jDunsMap natCells).isOk

/-- Deep-uniqueness ownership checker enforcing written mode contracts (O1 + O2). -/
def checkDeepOwnedHonoured (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    (natCells : Bool := false) : Bool :=
  checkDeepOwned F candidate borrows uniqs duns jUniqsMap jDunsMap natCells &&
    writtenHonoured F borrows uniqs

/-! ## Semantic `@[no_rc]` checker (O2, T3)

A function satisfies semantic `@[no_rc]` under `DeepCtx` when every reachable path executes:
* zero `.inc` actions,
* zero `.ensureUnique` dynamic clones,
* only static-unique `.reset` (`uniq = true`), `.reuse` (`uniq = true`), and `.dropSlot` (`slotUniq = true`),
* only static deep drops (`.dec x` with `Γ.isDun x = true`),
* only `@[no_rc]` callees and count-free array operations. -/

/-- Whether an array primitive executes without dynamic RC operations under `Γ`. -/
def arrOpNoRcOk (Γ : DeepCtx) (op : Src.ArrOp) (args : List Arg) : Bool :=
  match op with
  | .empty | .size | .get => true
  | .replicate =>
    match args with
    | [_, fill] => Γ.isImmArg fill
    | _ => false
  | .set =>
    match args with
    | [.var a, _, _] => Γ.isDun a
    | _ => false
  | .push =>
    match args with
    | [.var a, _] => Γ.isDun a
    | _ => false
  | .pop =>
    match args with
    | [.var a] => Γ.isDun a
    | _ => false
  | _ => false

mutual
/-- Verify semantic `@[no_rc]` on one `Code` body simultaneously with `DeepCtx` stepping. -/
def checkNoRcCode (noRcFuns : Src.NatSet) (Δ : JCtx) (Γ : DeepCtx) (c : Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (retUniq : Bool := false) (retDun : Bool := false)
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf)
    (natCells : Bool := false) : Except String Unit :=
  match c with
  | .act (.inc x _) _ =>
    throw s!"no_rc: dynamic inc of v{x} disallowed"
  | .act (.dec x) k => do
    unless Γ.isDun x do
      throw s!"no_rc: dec of non-deeply-unique v{x} requires dynamic RC"
    checkNoRcCode noRcFuns Δ (← Γ.dec x) k borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
  | .bind x r k => do
    if Γ.ctx.known x then throw s!"v{x} rebound"
    match r with
    | .call g _ =>
      unless noRcFuns.contains g do
        throw s!"no_rc: call to non-no_rc function f{g}"
    | .prim (.arr aop) args =>
      unless arrOpNoRcOk Γ aop args do
        throw s!"no_rc: array op '{aop.name}' requires dynamic RC"
    | _ => pure ()
    checkNoRcCode noRcFuns Δ (← Γ.bindStepDeepN x r borrows uniqs duns ctors natCells known.natSucc) k
      borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
  | .reset s x ctor fields uniq k => do
    unless uniq do
      throw s!"no_rc: dynamic reset s{s} on v{x} disallowed"
    unless Γ.isDun x do
      throw s!"no_rc: reset s{s} on non-deeply-unique v{x} disallowed"
    checkNoRcCode noRcFuns Δ (← Γ.reset ctors s x ctor fields true known) k
      borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
  | .reuse x s ctor args uniq k => do
    unless uniq do
      throw s!"no_rc: dynamic reuse v{x} of slot s{s} disallowed"
    checkNoRcCode noRcFuns Δ (← Γ.reuse ctors x s ctor args true known) k
      borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
  | .dropSlot s k => do
    match Γ.ctx.rset.get? s with
    | some (_, true) =>
      checkNoRcCode noRcFuns Δ (← Γ.dropSlot s) k
        borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
    | _ => throw s!"no_rc: dynamic dropSlot s{s} disallowed"
  | .ensureUnique dst _ _ =>
    throw s!"no_rc: dynamic ensureUnique v{dst} disallowed"
  | .jp j ps captured rec body k => do
    unless nodupVars captured do throw s!"join j{j}: repeated captured variable"
    Γ.ctx.needCaptured j captured
    let us := jUniqs.getD j []
    let ds := jDuns.getD j []
    checkNoRcCode noRcFuns (if rec then Δ.insert j captured else Δ) (Γ.enterWith captured ps us ds) body
      borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
    checkNoRcCode noRcFuns (Δ.insert j captured) Γ k
      borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
  | .jmp j args => do
    let some captured := Δ.get? j | throw s!"jump to unknown join j{j}"
    let us := jUniqs.getD j []
    let ds := jDuns.getD j []
    let Γ ← Γ.takeOwnedUniqDunArgs [] us (zipAnd us ds) args
    let Γ ← Γ.takeVars captured
    Γ.ctx.closed s!"jump to j{j}"
  | .case x alts dflt => do
    Γ.ctx.need x "scrutinised"
    checkNoRcAlts noRcFuns Δ Γ x alts borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
    checkNoRcOpt noRcFuns Δ Γ dflt borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
  | .ret a => do
    match a with
    | .var y =>
      if retUniq && !Γ.ctx.isUniq y then
        throw s!"return v{y}: not statically unique for @unique return"
      if retDun && !Γ.isDun y then
        throw s!"return v{y}: not deeply unique for deep-unique return"
    | _ => pure ()
    (← Γ.takeArg a).ctx.closed "return"
  | .tcall g args => do
    unless noRcFuns.contains g do
      throw s!"no_rc: tail call to non-no_rc function f{g}"
    let bs := borrows.getD g []
    let (us, calleeRetU) := uniqs.getD g ([], false)
    let (ds, calleeRetD) := duns.getD g ([], false)
    if retUniq && !calleeRetU then
      throw s!"tail call of f{g}: callee does not guarantee @unique return"
    if retDun && !calleeRetD then
      throw s!"tail call of f{g}: callee does not guarantee deep-unique return"
    let Γ₁ ← Γ.takeOwnedUniqDunArgs bs us ds args
    Γ₁.ctx.checkTailBorrowed bs args
    Γ₁.ctx.closed s!"tail call of f{g}"
  | .trap => .ok ()

def checkNoRcAlts (noRcFuns : Src.NatSet) (Δ : JCtx) (Γ : DeepCtx) (x : Var) (alts : List Alt)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (retUniq : Bool := false) (retDun : Bool := false)
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf)
    (natCells : Bool := false) : Except String Unit :=
  match alts with
  | [] => .ok ()
  | .mk key body :: rest => do
    checkNoRcCode noRcFuns Δ (Γ.setCtor x key) body borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
    checkNoRcAlts noRcFuns Δ Γ x rest borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells

def checkNoRcOpt (noRcFuns : Src.NatSet) (Δ : JCtx) (Γ : DeepCtx) (dflt : Option Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (retUniq : Bool := false) (retDun : Bool := false)
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf)
    (natCells : Bool := false) : Except String Unit :=
  match dflt with
  | none => .ok ()
  | some c => checkNoRcCode noRcFuns Δ Γ c borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
end

/-- Check semantic `@[no_rc]` on every function `f` marked in `noRcFuns` (closed under callees). -/
def checkSemanticNoRcFuns (F : Fir.Program) (candidate : Src.NatMap Code) (noRcFuns : Src.NatSet)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    (natCells : Bool := false) : List FunId → Except String Unit
  | [] => .ok ()
  | f :: fs => do
    if noRcFuns.contains f then
      match F.fun? f, candidate.get? f with
      | some fd, some body =>
        unless erases body fd.body do
          throw s!"f{f}: ownership code does not erase to the Fir body"
        let Γ0 := DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
          (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1
        match checkNoRcCode noRcFuns .leaf Γ0 body borrows uniqs duns
            (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
            F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf) natCells with
        | .ok () => pure ()
        | .error e => throw s!"f{f}: {e}"
      | _, _ => throw s!"f{f}: missing"
    checkSemanticNoRcFuns F candidate noRcFuns borrows uniqs duns jUniqsMap jDunsMap natCells fs

/-- Full semantic `@[no_rc]` verification over `noRcFuns`, combined with `checkDeepOwnedHonoured`. -/
def checkSemanticNoRcE (F : Fir.Program) (candidate : Src.NatMap Code) (noRcFuns : Src.NatSet)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    (natCells : Bool := false) : Except String Unit := do
  unless checkDeepOwnedHonoured F candidate borrows uniqs duns jUniqsMap jDunsMap natCells do
    throw "no_rc: program failed deep-uniqueness ownership or written-contract check"
  checkSemanticNoRcFuns F candidate noRcFuns borrows uniqs duns jUniqsMap jDunsMap natCells
    (List.range F.size)

def checkSemanticNoRc (F : Fir.Program) (candidate : Src.NatMap Code) (noRcFuns : Src.NatSet)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    (natCells : Bool := false) : Bool :=
  (checkSemanticNoRcE F candidate noRcFuns borrows uniqs duns jUniqsMap jDunsMap natCells).isOk

/-! ## Untrusted interprocedural deep-uniqueness inference (`inferDun`)

Optimistic fixed-point over a candidate body map, inferring `(duns, jDunsMap)` (outside the TCB;
always validated fail-closed by `checkDeepOwned` / `checkSemanticNoRc`). -/

private def refineDunArgs (Γ : DeepCtx) :
    List Bool → List Bool → List Arg → List Bool × Bool
  | _, [], _ => ([], false)
  | _, ds, [] => (ds, false)
  | true :: bs, d :: ds, _ :: as =>
    let (ds', ch) := refineDunArgs Γ bs ds as
    (false :: ds', d || ch)
  | bs, d :: ds, a :: as =>
    let (d', ch1) :=
      if d then
        match a with
        | .var x => if Γ.isDun x then (true, false) else (false, true)
        | _ => (true, false)
      else (false, false)
    match Γ.takeArg a with
    | .ok Γ' =>
      let (ds', ch2) := refineDunArgs Γ' bs.tail ds as
      (d' :: ds', ch1 || ch2)
    | .error _ =>
      (d' :: ds.map (fun _ => false), ch1 || ds.any id)

mutual
private def refineDunCode (selfFn : FunId) (Γ : DeepCtx) (c : Code) (borrows : BorrowSigs)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (known : Lam.Known) (jUniqs : JUniq)
    (st : DunSigs × JDun × Bool) (natCells : Bool := false) : DunSigs × JDun × Bool :=
  match c with
  | .act (.inc x n) k =>
    match Γ.inc x n with
    | .ok Γ' => refineDunCode selfFn Γ' k borrows uniqs ctors known jUniqs st natCells
    | .error _ => st
  | .act (.dec x) k =>
    match Γ.dec x with
    | .ok Γ' => refineDunCode selfFn Γ' k borrows uniqs ctors known jUniqs st natCells
    | .error _ => st
  | .bind x r k =>
    let st1 := match r with
      | .call g args =>
        let bs := borrows.getD g []
        let (ds, retD) := st.1.getD g ([], false)
        let (ds', ch) := refineDunArgs Γ bs ds args
        if ch then (st.1.insert g (ds', retD), st.2.1, true) else st
      | _ => st
    match Γ.bindStepDeepN x r borrows uniqs st1.1 ctors natCells known.natSucc with
    | .ok Γ' => refineDunCode selfFn Γ' k borrows uniqs ctors known jUniqs st1 natCells
    | .error _ => st1
  | .reset s x ctor fields uniq k =>
    match Γ.reset ctors s x ctor fields uniq known with
    | .ok Γ' => refineDunCode selfFn Γ' k borrows uniqs ctors known jUniqs st natCells
    | .error _ => st
  | .reuse x s ctor args uniq k =>
    match Γ.reuse ctors x s ctor args uniq known with
    | .ok Γ' => refineDunCode selfFn Γ' k borrows uniqs ctors known jUniqs st natCells
    | .error _ => st
  | .dropSlot s k =>
    match Γ.dropSlot s with
    | .ok Γ' => refineDunCode selfFn Γ' k borrows uniqs ctors known jUniqs st natCells
    | .error _ => st
  | .ensureUnique dst src k =>
    match Γ.ensureUnique dst src with
    | .ok Γ' => refineDunCode selfFn Γ' k borrows uniqs ctors known jUniqs st natCells
    | .error _ => st
  | .jp j ps captured _ body k =>
    let us := jUniqs.getD j []
    let ds := st.2.1.getD j []
    let st1 := refineDunCode selfFn (Γ.enterWith captured ps us ds) body borrows uniqs ctors known jUniqs st natCells
    refineDunCode selfFn Γ k borrows uniqs ctors known jUniqs st1 natCells
  | .jmp j args =>
    let ds := st.2.1.getD j []
    if ds.isEmpty then st
    else
      let (ds', ch) := refineDunArgs Γ [] ds args
      if ch then (st.1, st.2.1.insert j ds', true) else st
  | .case x alts d =>
    let st1 := refineDunAlts selfFn Γ x alts borrows uniqs ctors known jUniqs st natCells
    refineDunOpt selfFn Γ d borrows uniqs ctors known jUniqs st1 natCells
  | .ret a =>
    let (ds, retD) := st.1.getD selfFn ([], false)
    if retD then
      match a with
      | .var y =>
        if Γ.isDun y then st else (st.1.insert selfFn (ds, false), st.2.1, true)
      | _ => st
    else st
  | .tcall g args =>
    let bs := borrows.getD g []
    let (gds, gRetD) := st.1.getD g ([], false)
    let (gds', ch1) := refineDunArgs Γ bs gds args
    let m1 := if ch1 then st.1.insert g (gds', gRetD) else st.1
    let (sds, sRetD) := m1.getD selfFn ([], false)
    let gRetD' := (m1.getD g ([], false)).2
    if sRetD && !gRetD' then
      (m1.insert selfFn (sds, false), st.2.1, true)
    else (m1, st.2.1, st.2.2 || ch1)
  | .trap => st

private def refineDunAlts (selfFn : FunId) (Γ : DeepCtx) (x : Var) (alts : List Alt)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (st : DunSigs × JDun × Bool) (natCells : Bool := false) : DunSigs × JDun × Bool :=
  match alts with
  | [] => st
  | .mk key body :: rest =>
    let st1 := refineDunCode selfFn (Γ.setCtor x key) body borrows uniqs ctors known jUniqs st natCells
    refineDunAlts selfFn Γ x rest borrows uniqs ctors known jUniqs st1 natCells

private def refineDunOpt (selfFn : FunId) (Γ : DeepCtx) (d : Option Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (st : DunSigs × JDun × Bool) (natCells : Bool := false) : DunSigs × JDun × Bool :=
  match d with
  | none => st
  | some c => refineDunCode selfFn Γ c borrows uniqs ctors known jUniqs st natCells
end

/-- Total fuel-bounded optimistic fixed-point inferring `(duns, jDunsMap)` bounded above by
`(uniqs, jUniqsMap)` (outside the TCB; validated fail-closed by `checkDeepOwned`). -/
def inferDun (F : Fir.Program) (candidate : Src.NatMap Code) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (jUniqsMap : Src.NatMap JUniq := .leaf)
    (natCells : Bool := false) :
    DunSigs × Src.NatMap JDun :=
  let initDuns : DunSigs := (List.range F.size).foldl (init := .leaf) fun acc f =>
    match F.fun? f with
    | none => acc
    | some fd =>
      let bs := borrows.getD f []
      let (us, retU) := uniqs.getD f ([], false)
      let isExp := F.exports.contains f
      let ds := (List.range fd.params.length).map fun i =>
        !isExp && us.getD i false && !bs.getD i false
      acc.insert f (ds, retU)
  let initJDuns : Src.NatMap JDun := jUniqsMap
  let rec go : Nat → DunSigs → Src.NatMap JDun → DunSigs × Src.NatMap JDun
    | 0, d, jm => (d, jm)
    | fuel + 1, d, jm =>
      let (d', jm', ch) := (List.range F.size).foldl (init := (d, jm, false)) fun (dAcc, jmAcc, chAcc) f =>
        match F.fun? f, candidate.get? f with
        | some fd, some body =>
          let bs := borrows.getD f []
          let us := (uniqs.getD f ([], false)).1
          let ds := (dAcc.getD f ([], false)).1
          let ju := jUniqsMap.getD f .leaf
          let jd0 := jmAcc.getD f .leaf
          let Γ0 := DeepCtx.entryWith (fd.params.map (·.1)) bs us ds
          let (d1, jd1, ch1) := refineDunCode f Γ0 body borrows uniqs F.ctors F.known ju (dAcc, jd0, chAcc) natCells
          (d1, jmAcc.insert f jd1, ch1)
        | _, _ => (dAcc, jmAcc, chAcc)
      if ch then go fuel d' jm' else (d', jm')
  let (dFinal, jmFinal) := go 64 initDuns initJDuns
  let jmPruned := jmFinal.map pruneJUniq
  (dFinal, jmPruned)


/-! ## The producer's signature triple

`OwnSigs` is untrusted producer output: `checkOwnedJ` validates the one triple it is given. The
producer offers three candidates and hands over the first that passes the checker's
signature-dependent conjuncts (`sigsAccepted`). -/

mutual
/-- Join `@[unique]` masks assuming every join parameter of every join point unique. -/
def seedJUniqAuto : Code → JUniq → JUniq
  | .act _ k, acc | .bind _ _ k, acc | .reset _ _ _ _ _ k, acc
  | .reuse _ _ _ _ _ k, acc | .dropSlot _ k, acc | .ensureUnique _ _ k, acc =>
    seedJUniqAuto k acc
  | .jp j ps _ _ body k, acc =>
    let acc1 := acc.insert j (ps.map fun _ => true)
    let acc2 := seedJUniqAuto body acc1
    seedJUniqAuto k acc2
  | .case _ alts dflt, acc =>
    let acc1 := seedJUniqAutoAlts alts acc
    seedJUniqAutoOpt dflt acc1
  | .jmp .., acc | .ret .., acc | .tcall .., acc | .trap, acc => acc

def seedJUniqAutoAlts : List Alt → JUniq → JUniq
  | [], acc => acc
  | .mk _ body :: rest, acc => seedJUniqAutoAlts rest (seedJUniqAuto body acc)

def seedJUniqAutoOpt : Option Code → JUniq → JUniq
  | none, acc => acc
  | some c, acc => seedJUniqAuto c acc
end

/-- The join `@[unique]` masks `inferJUniq` proposes for every numbered function with a body,
omitting empty ones. -/
def inferJUniqMap (F : Fir.Program) (candidate : Src.NatMap Code) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (natCells : Bool := false) : Src.NatMap JUniq :=
  (List.range F.size).foldl (init := .leaf) fun acc f =>
    match F.fun? f, candidate.get? f with
    | some fd, some body =>
      let Γ0 := Ctx.entryWith (fd.params.map (·.1)) (borrows.getD f []) (uniqs.getD f ([], false)).1
      let ju := inferJUniq Γ0 body borrows uniqs F.ctors F.known natCells
      match ju with
      | .leaf => acc
      | _ => acc.insert f ju
    | _, _ => acc

/-- The seeded join masks (`seedJUniqAuto`) for every numbered function with a body, omitting
empty ones. -/
def seedJUniqMap (F : Fir.Program) (candidate : Src.NatMap Code) : Src.NatMap JUniq :=
  (List.range F.size).foldl (init := .leaf) fun acc f =>
    match candidate.get? f with
    | some body =>
      let ju := seedJUniqAuto body .leaf
      match ju with
      | .leaf => acc
      | _ => acc.insert f ju
    | none => acc

/-- Candidate A: the deep-uniqueness signatures and join deep masks `inferDun` derives over the
`inferJUniq` join masks. -/
def ownSigsA (F : Fir.Program) (candidate : Src.NatMap Code) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (natCells : Bool := false) : OwnSigs :=
  let jUniqs := inferJUniqMap F candidate borrows uniqs natCells
  let (duns, jDuns) := inferDun F candidate borrows uniqs jUniqs natCells
  { duns, jUniqs, jDuns }

/-- Candidate C: no deep-uniqueness signatures and, for every numbered function with a body, the
join `@[unique]` masks `effectiveJUniq` selects. -/
def ownSigsC (F : Fir.Program) (candidate : Src.NatMap Code) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (natCells : Bool := false) : OwnSigs :=
  { jUniqs := (List.range F.size).foldl (init := .leaf) fun acc f =>
      match F.fun? f, candidate.get? f with
      | some fd, some body =>
        acc.insert f (effectiveJUniq fd body borrows (borrows.getD f []) uniqs
          (uniqs.getD f ([], false)) F.ctors F.known (!mapHasEnsureUnique candidate) natCells)
      | _, _ => acc }

/-- The two conjuncts of `checkOwnedJ` that read the signature triple. -/
def sigsAccepted (F : Fir.Program) (candidate : Src.NatMap Code) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (natCells : Bool := false) (sigs : OwnSigs) : Bool :=
  dunsValid F borrows uniqs sigs.duns && (checkMapEJ F candidate borrows uniqs natCells sigs).isOk

/-- The signature triple the producer offers the checker: A when it passes `sigsAccepted`, C
otherwise. The checker, `ArrayUniq`/`DropUniq` codegen and the Cfg proofs all read this one
value. -/
def ownSigs (F : Fir.Program) (candidate : Src.NatMap Code) (borrows : BorrowSigs := .leaf)
    (uniqs : UniqSigs := .leaf) (natCells : Bool := false) : OwnSigs :=
  let sa := ownSigsA F candidate borrows uniqs natCells
  if sigsAccepted F candidate borrows uniqs natCells sa then sa else
  ownSigsC F candidate borrows uniqs natCells

end IxCC.Own.Plain
