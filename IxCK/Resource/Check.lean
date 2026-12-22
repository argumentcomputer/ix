module

public import IxCK.Resource.Oracle
public import IxCK.Resource.Statement

/-!
# The mode checker

`check lim env s` decides, for the run program of a subject, whether every
seed's run can reach none of `runR`'s four violations: it **accepts**,
**refuses** with a witness (the constant and the event it could not exclude), or
**declines** when a limit (its steps, its depth, the class oracle's kernel fuel)
runs out. `IxCK.Resource.Proof.checkSound` proves `CheckSound` under its
reading hypotheses. The resulting `ModeSafe` property concerns executions
of `runR` and gives no guarantee for compiled code.

* **Reading.** Every record of the closure is well formed (`recordWellFormed`: a
  complete binder-data section, canonical modes)
  (`Reading.complete`), and the whole closure is read as a run program, with the
  kernel as class oracle (`oracleClassifier`); a closure that does not read is
  refused, or declined at an oracle limit.
* **Fast path.** A closure whose every record carries only default modes, with
  no run table, is then accepted without checking a body (`DefaultOk`).
* **Otherwise** it runs, on each run body of a record with a non-default mode
  or of a constant that references one, an abstract
  interpretation of `runR`: per binding whether it is live and
  unique, shared or consumed, the regions a value may be confined to, the
  bindings a value may alias, whether a once binding has been called, whether a
  closure may only be called once; alternatives joined; skeletons compared at
  every flow (`Skel.admits`). Any event it cannot exclude is a refusal.

The checker is first order: explicit fuel and step counts, arrays and lists,
modes and classes read positionally from the run program, the kernel asked
mode-free questions only through the class oracle.
-/

@[expose] public section

namespace IxCK.Resource

open Ixon

/-! ## Abstract values and state -/

inductive Own where
  | uniq
  | shared
  deriving BEq, DecidableEq, Repr, Inhabited

/-- What the checker knows of a value: its class; whether it is unique while
the bindings it aliases (`deps`) are live; the regions it may be confined to;
its mode skeleton; whether it is a closure that may be called only once; the
binding it was read from. -/
structure AVal where
  cls : Cls := .val
  own : Own := .shared
  deps : List Nat := []
  regs : List Nat := []
  skel : Skel := .unknown
  onceOnly : Bool := false
  src : Option Nat := none
  deriving Inhabited

/-- A binding's state: live and unique, possibly shared, or consumed. -/
inductive BSt where
  | live
  | shared
  | dead
  deriving BEq, DecidableEq, Inhabited

structure ABnd where
  id : Nat
  mode : BinderMode
  val : AVal
  deriving Inhabited

/-- The checker's state: per binding id its state, whether it is a once binding
and whether that has been called; the open regions (region 1 is the caller's,
always open); the steps left. -/
structure CSt where
  st : Array BSt := #[]
  once : Array Bool := #[]
  spent : Array Bool := #[]
  regions : List Nat := [1]
  nextRegion : Nat := 2
  steps : Nat := 0

inductive Halt where
  | refuse (w : String)
  | decline (w : String)

abbrev CM := StateT CSt (Except Halt)

def refuseM {α : Type} (w : String) : CM α := throw (.refuse w)
def declineM {α : Type} (w : String) : CM α := throw (.decline w)

def tick : CM Unit := do
  let s ← get
  if s.steps == 0 then throw (.decline "the checker's step limit")
  set { s with steps := s.steps - 1 }

def stOf (id : Nat) : CM BSt := do pure ((← get).st[id]?.getD .dead)
def setSt (id : Nat) (b : BSt) : CM Unit := modify fun s => { s with st := s.st.set! id b }
def isOnceBnd (id : Nat) : CM Bool := do pure ((← get).once[id]?.getD false)
def isSpent (id : Nat) : CM Bool := do pure ((← get).spent[id]?.getD false)
def markSpent (id : Nat) : CM Unit := modify fun s => { s with spent := s.spent.set! id true }

def newBnd (v : AVal) (once : Bool) : CM Nat := do
  let s ← get
  set { s with st := s.st.push (if v.own == Own.uniq then BSt.live else BSt.shared),
               once := s.once.push once, spent := s.spent.push false }
  pure s.st.size

def openReg : CM Nat := do
  let s ← get
  set { s with nextRegion := s.nextRegion + 1, regions := s.nextRegion :: s.regions }
  pure s.nextRegion

def closeReg (r : Nat) : CM Unit := modify fun s => { s with regions := s.regions.filter (· != r) }

def innermost : CM Nat := do pure ((← get).regions.headD 1)

/-! ## Flows -/

/-- A value is usable while no binding it aliases has been consumed. -/
def valid (v : AVal) (w : String) : CM Unit := do
  for d in v.deps do
    if (← stOf d) == BSt.dead then refuseM s!"revokedUse: {w}, after a unique transfer"

def readVar (env : List ABnd) (i : Nat) : CM AVal := do
  let some b := env[i]? | refuseM "a variable out of scope"
  if b.mode == .erased then refuseM "erasedRead: an erased binding is read"
  let v : AVal := { b.val with deps := b.id :: b.val.deps.filter (· != b.id), src := some b.id }
  valid v "a binding is read"
  pure v

/-- Whether a value may be transferred: nothing to transfer for an immediate, a
leaf or an irrelevant value; otherwise unique, with every binding it aliases live. -/
def isUniq (v : AVal) : CM Bool := do
  if v.cls != .val then return true
  if v.own != Own.uniq then return false
  for d in v.deps do
    unless (← stOf d) == BSt.live do return false
  return true

/-- Where a value goes. -/
inductive Dest where
  /-- it may be retained: what it aliases becomes shared -/
  | share
  /-- lent, not retained -/
  | lend
  /-- transferred uniquely (into a borrowed binder or not) -/
  | uniq (borrowed : Bool)
  /-- bound at a once binder -/
  | once

/-- Not a value read from a once binding (`Rules.repaired`'s `NotOnceSrc`). -/
def notOnceSrc (v : AVal) (w : String) : CM Unit := do
  if let some x := v.src then
    if ← isOnceBnd x then refuseM s!"onceReentry: a once binding where it may be called again: {w}"

/-- A once-only value read from a binding moves out of it: the binding is
consumed (`Rules.repaired`'s `killSrc`). -/
def killSrc (v : AVal) : CM Unit := do
  if v.onceOnly then
    if let some x := v.src then setSt x BSt.dead

/-- **A flow** of `v` to a position of skeleton `exp`. A once binding passed on
counts as called. A once-only value, or a value read from a once binding, goes
only to a `once` position: lent or retained, it may be called again (findings
10 and 11); a once-only value read from a binding is moved out of it. -/
def flowTo (d : Dest) (exp : Skel) (v : AVal) (w : String) : CM Unit := do
  valid v w
  let skelOk := match d with
    | .once => exp.admitsNA v.skel
    | _ => if v.onceOnly then exp.admitsNA v.skel else exp.admits v.skel
  unless skelOk do refuseM s!"mode skeletons differ: {w}"
  match d with
  | .once => do
    -- a once binding already called or passed on is not passed on again (repair T): each once
    -- position wraps its own once view around the same target
    for x in v.deps do
      if (← isOnceBnd x) && (← isSpent x) then
        refuseM s!"onceReentry: a once binding passed on after it was called or passed on: {w}"
  | _ => do
    if v.onceOnly then refuseM s!"onceReentry: a once-only closure where it may be called again: {w}"
    notOnceSrc v w
  for x in v.deps do
    if ← isOnceBnd x then markSpent x
  match d with
  | .lend => pure ()
  | .share => do
    if v.onceOnly then refuseM s!"onceReentry: a once-only closure where it may be called again: {w}"
    if v.cls == .val then
      for x in v.deps do
        if (← stOf x) == BSt.live then setSt x BSt.shared
  | .once => do
    if v.cls == .val then
      for x in v.deps do
        if (← stOf x) == BSt.live then setSt x BSt.shared
  | .uniq b => do
    if v.onceOnly then refuseM s!"onceReentry: a once-only closure given away: {w}"
    if v.cls == .val then
      unless ← isUniq v do refuseM s!"revokedUse: a value that may be shared, at a unique position: {w}"
      if !b && !v.regs.isEmpty then refuseM s!"borrowEscape: a borrowed value given away: {w}"
      for x in v.deps do setSt x BSt.dead
  killSrc v

/-- A callee's interface. -/
structure Iface where
  params : Array Param
  res : ResultMode
  resCls : Cls
  resSkel : Skel

def ifaceOf? : RunDef → Option Iface
  | .body ps r rc rs _ => some ⟨ps, r, rc, rs⟩
  | .extern ps r rc rs => some ⟨ps, r, rc, rs⟩
  | .stuck ps r rc rs => some ⟨ps, r, rc, rs⟩
  | _ => none

/-- Where an argument at parameter `p` goes: a plain parameter lends when the
result is no cell (it cannot retain the argument). -/
def destOf (p : Param) (lendPlain : Bool) : Dest :=
  if p.mode == .erased then .lend
  else if p.mode.isUnique then .uniq p.mode.isBorrowed
  else if p.mode.usage == .once then .once
  else if p.mode.isBorrowed then .lend
  else if lendPlain then .lend else .share

/-- **A call's result**, the arguments bound at the parameters in order. A
result of class `leaf` carries no region: `ret` conforms it to a number, and a
number is never confined (L1, finalized; W3).
Repair A had a `shared` leaf result carry every argument's regions, since it
could be any argument's leaf, or a leaf a closure or a cell among the arguments
held, with the confinement it was stored with. (As landed, an argument at a
parameter whose type no leaf inhabits, `Param.noLeaf`, gave it none: unsound for
`Nat` itself, for function types and under an absurd hypothesis, findings 1 to 3.
Under L1 that refinement is moot, and `Param.noLeaf` stays unread.) -/
def callResult (ifc : Iface) (avs : Array (Option AVal)) (w : String) : CM AVal := do
  let lendPlain := ifc.resCls != .val
  let mut deps : List Nat := []
  let mut sdeps : List Nat := []
  let mut regs : List Nat := []
  for (p, i) in ifc.params.zipIdx do
    match avs[i]? with
    | some (some a) =>
      let d := destOf p lendPlain
      flowTo d p.skel a w
      -- a unique result drops the arguments' regions (`pure { base with own := .uniq }`), and
      -- an extern (whose body is not checked) may retain a `.many` argument in a `@[shared]`
      -- field of a fresh unique cell (`ExternFieldVal` permits `p.mode = .many` arguments):
      -- any retained `val` argument must be unconfined (repair U; under finalized L1 a `leaf`
      -- is never confined, W6)
      if ifc.res == .unique && ifc.resCls == .val && !a.regs.isEmpty && a.cls != .leaf && p.cls != .leaf then
        match d with
        | .share | .once =>
          refuseM s!"borrowEscape: a borrowed value retained by a call whose result is unique: {w}"
        | _ => pure ()
      if a.cls == .val then deps := natUnion deps a.deps
      regs := natUnion regs a.regs
      match d with
      | .share => sdeps := natUnion sdeps a.deps
      | _ => pure ()
    | _ => pure ()
  -- a later unique argument may revoke a binding lent to an earlier argument (Bug #9b);
  -- only `.lend` positions leave `a.deps` `.live` (`.share`/`.once` already shared them)
  for (p, i) in ifc.params.zipIdx do
    match destOf p lendPlain with
    | .lend =>
      if let some (some a) := avs[i]? then
        valid a w
    | _ => pure ()
  let base : AVal := { cls := ifc.resCls, skel := ifc.resSkel }
  if ifc.resCls == .irr || ifc.resCls == .imm then return base
  if ifc.resCls == .leaf then
    return if ifc.res == .unique || ifc.res == .uniqueBorrowed then { base with own := .uniq } else base
  let inner ← innermost
  match ifc.res with
  -- a unique result holds no region: `ret` transfers it, which refuses a confined value, and a
  -- number is never confined (L1, W4; repair O had it keep the arguments' regions)
  | .unique => pure { base with own := .uniq }
  | .uniqueBorrowed => pure { base with own := .uniq, deps, regs := natUnion regs [inner] }
  | .borrowed => pure { base with deps, regs := natUnion regs [inner] }
  | .shared => pure { base with deps := sdeps, regs }

/-- A partial application: its arguments at unique parameters transferred now
(`captureTransfers`), which makes it callable once; the others retained. -/
def papVal (ifc : Iface) (avs : Array (Option AVal)) (w : String) : CM AVal := do
  let mut deps : List Nat := []
  let mut regs : List Nat := []
  let mut once := false
  for (p, i) in ifc.params.zipIdx do
    match avs[i]? with
    | some (some a) =>
      if captureTransfers p.mode then
        flowTo (.uniq p.mode.isBorrowed) p.skel a w
        once := true
      else
        flowTo .share p.skel a w
        deps := natUnion deps a.deps
      regs := natUnion regs a.regs
    | _ => pure ()
  pure { cls := .val, deps, regs, onceOnly := once,
         skel := ifaceSkel (ifc.params.toList.drop avs.size) ifc.res ifc.resSkel }

/-- Whether a skeleton may still be a partial application (arrow or unknown). -/
def mayBePap : Skel → Bool
  | .arrow .. | .unknown => true
  | .data | .dataApp .. => false

/-- Applying a function value to one argument: by its skeleton's arrow (an
unknown skeleton is a mode-free arrow, since only mode-free values flow there).
A once binding called twice is refused; a once-only closure is consumed. The
result may hold what the function value holds (a closure's captures, a partial
application's arguments) with the confinement they were stored with, so it
carries the function value's regions; at class `val` it may alias what the
function value aliases, and the argument whatever its destination (a partial
application retains even a lent argument). As landed the result was built
from the argument alone (finding 9). -/
def applyValue (f a : AVal) (c : Cls) (w : String) : CM AVal := do
  valid f w
  let mut fHasOnceDep := false
  for x in f.deps do
    if ← isOnceBnd x then
      fHasOnceDep := true
      if ← isSpent x then refuseM s!"onceReentry: a once binding called a second time: {w}"
      markSpent x
  let (m, dom, res, cod) := match f.skel with
    | .arrow m d r cd => (m, d, r, cd)
    | _ => (BinderMode.many, Skel.unknown, ResultMode.shared, Skel.unknown)
  let p : Param := { mode := m, cls := a.cls, skel := dom }
  let ifc : Iface := { params := #[p], res := res, resCls := c, resSkel := cod }
  let r ← callResult ifc #[some a] w
  -- the argument may transfer uniquely and revoke a capture of `f` (Bug #9a): re-check `f`
  -- after `callResult` and before consuming `f.src`
  valid f w
  if f.onceOnly then
    if let some x := f.src then setSt x BSt.dead
  -- under L1 a leaf result carries no region (only `val` may hold confined captures)
  let regs := if c == .val then natUnion r.regs f.regs else r.regs
  let deps := if c == .val then natUnion (natUnion r.deps f.deps) a.deps else r.deps
  -- applying a function value whose codomain may still be a PAP preserves/gains `onceOnly`
  -- whenever the function is once-only/once-bound or this argument transfers uniquely/once
  let onceOnly := r.onceOnly ||
    (c == .val && mayBePap cod && (f.onceOnly || fHasOnceDep || m.isUnique || m.usage == .once))
  pure { r with cls := c, regs, deps, onceOnly }

/-- A call of something the program does not define: arguments retained. -/
def unknownCall (avs : Array (Option AVal)) (c : Cls) : CM AVal := do
  let mut deps : List Nat := []
  let mut regs : List Nat := []
  for a in avs do
    if let some a := a then
      flowTo .share .unknown a "an argument of an unknown function"
      deps := natUnion deps a.deps
      regs := natUnion regs a.regs
  pure { cls := c, deps := (if c == .val then deps else []),
         regs := (if c == .val then regs else []), skel := .unknown }

/-- Binding a value at an inner binder (a `let`, a case field's binder) in
region `s`, as `bindAt` does, before the once rules of `bindInner`. A plain
binder aliases. (`bindInnerBase` is this, with no region at class `leaf`.) -/
def bindInnerRegs (m : BinderMode) (cls : Cls) (v : AVal) (s : Nat) (w : String) : CM AVal := do
  match m with
  | .erased => pure { cls := .irr }
  | .unique | .uniqueBorrowed => do
    flowTo (.uniq m.isBorrowed) v.skel v w
    -- the transfer refuses a confined value, and a number is never confined (L1, W4; repair O
    -- kept a value's regions at a class other than `val`)
    pure { cls, own := .uniq,
           regs := (if m.isBorrowed then natUnion v.regs [s] else []),
           skel := v.skel }
  | .borrowed => do valid v w; pure { v with cls, regs := natUnion v.regs [s], src := none }
  | .once => do flowTo .once v.skel v w; pure { v with cls, src := none }
  | .onceBorrowed => do
    flowTo .once v.skel v w
    pure { v with cls, regs := natUnion v.regs [s], src := none }
  | .many => do valid v w; pure { v with cls, src := none }

/-- Binding a value at an inner binder (`bindInnerRegs`). A binding of class
`leaf` has no region: `bindAt` conforms it to a number, and a number is never
confined (L1, finalized; `runR`'s side is W1). -/
def bindInnerBase (m : BinderMode) (cls : Cls) (v : AVal) (s : Nat) (w : String) : CM AVal := do
  let r ← bindInnerRegs m cls v s w
  pure (if cls == .leaf then { r with regs := [] } else r)

/-- Binding a value at an inner binder (`bindInnerBase`), with the once rules: a
value read from a once binding is bound only at a `once` binder (finding 11),
and a once-only value read from a binding moves out of it (finding 10: as
landed, `let h := g` left both `g` and `h` callable). `Rules.repaired`'s
`repairedBind`. -/
def bindInner (m : BinderMode) (cls : Cls) (v : AVal) (s : Nat) (w : String) : CM AVal := do
  if m.usage != .once then notOnceSrc v w
  let r ← bindInnerBase m cls v s w
  killSrc v
  pure r

/-- A parameter as its body sees it, in the call's region `s` (region 1 stands
for the caller's regions, which any non-unique `val` argument—including a plain
`.many`/`.once` argument—may be confined to). Only class `val` can carry region
confinement (under finalized L1 a `leaf` is never confined, and `imm`/`irr`
values have empty taint). -/
def paramVal (p : Param) (s : Nat) : AVal :=
  let caller : List Nat := if p.cls == .val then [1] else []
  let lent : List Nat := if p.cls == .val then [s, 1] else []
  match p.mode with
  | .erased => { cls := .irr }
  | .unique => { cls := p.cls, own := .uniq, skel := p.skel }
  | .uniqueBorrowed => { cls := p.cls, own := .uniq, regs := lent, skel := p.skel }
  | .borrowed | .onceBorrowed => { cls := p.cls, regs := lent, skel := p.skel }
  | .many | .once => { cls := p.cls, regs := caller, skel := p.skel }

/-- **The return rule** from region `s` at result mode `res`, as `ret`. Under L1
a number (`leaf`) is never confined and never unique, so only class `val` checks
confinement and uniqueness here. A unique return transfers `r`'s owned cells and
marks `r.deps` dead so enclosing closures (`anLam`) and cases (`anAlt`) observe
the consumption. -/
def retCheck (exp : Skel) (res : ResultMode) (s : Nat) (r : AVal) (w : String) : CM Unit := do
  valid r w
  unless exp.admits r.skel do refuseM s!"mode skeletons differ: {w}"
  if r.onceOnly then refuseM s!"onceReentry: a once-only closure returned: {w}"
  -- a once binding returned may be called again by whoever receives it (repair S)
  notOnceSrc r w
  if r.cls == .val then
    match res with
    | .shared => if r.regs.contains s then refuseM s!"borrowEscape: a borrowed value returned: {w}"
    | .unique => do
      if r.regs.contains s then refuseM s!"borrowEscape: a borrowed value returned: {w}"
      unless ← isUniq r do refuseM s!"revokedUse: a value that may be shared, returned unique: {w}"
      unless r.regs.isEmpty do refuseM s!"borrowEscape: a borrowed value returned unique: {w}"
      for x in r.deps do setSt x BSt.dead
    | .borrowed => pure ()
    | .uniqueBorrowed => do
      unless ← isUniq r do refuseM s!"revokedUse: a value that may be shared, returned unique: {w}"
      for x in r.deps do setSt x BSt.dead

/-- A saturated constructor application, as `construct`. -/
def anCtor (nP : Nat) (fields : Array Field) (avs : Array (Option AVal)) (c : Cls) : CM AVal := do
  if avs.size < nP + fields.size then
    let mut deps : List Nat := []
    let mut regs : List Nat := []
    for a in avs do
      if let some a := a then
        flowTo .share .unknown a "a constructor's partial application"
        deps := natUnion deps a.deps
        regs := natUnion regs a.regs
    return { cls := .val, deps, regs, skel := .unknown }
  let kept := (fields.zipIdx.filter fun (f, _) => f.kept).map (·.2)
  if kept.isEmpty then return { cls := .imm }
  if (c == .imm || c == .leaf) && kept.size == 1 then
    match avs[nP + kept[0]!]? with
    | some (some v) => do
      valid v "a wrapper's field"
      return { v with cls := c, src := none }
    | _ => return { cls := c }
  let mut own := Own.uniq
  let mut deps : List Nat := []
  let mut regs : List Nat := []
  for i in kept do
    match avs[nP + i]?, fields[i]? with
    | some (some v), some f =>
      valid v "a constructor field"
      if v.onceOnly then refuseM "onceReentry: a once-only closure stored in a cell"
      unless Skel.unknown.admits v.skel do refuseM "mode skeletons differ: a moded closure stored in a cell"
      regs := natUnion regs v.regs
      if f.fmode == .shared then
        unless (v.regs.filter (· != 1)).isEmpty do refuseM "borrowEscape: a borrowed value stored in a @[shared] field"
        flowTo .share v.skel v "a shared field"
      else if v.cls == .val then
        -- a once binding stored in a cell can be read out and called again (repair Q)
        notOnceSrc v "a constructor field"
        unless ← isUniq v do own := .shared
        -- two inherited fields aliasing one binding: the cell holds a value twice, so it is no
        -- tree and its transfer reaches that value twice (finding 8)
        if v.deps.any deps.contains then own := .shared
        deps := natUnion deps v.deps
    | _, _ => pure ()
  -- this branch allocates a `.ctor` cell (`Eval.construct`), whose runtime class is always `.val`
  -- regardless of the outer application node's class annotation (pre-proof fix 13)
  pure { cls := .val, own, deps, regs, skel := .unknown }

/-- A projection, as `runR`'s: an erased field is refused; a trivial wrapper is
its field; a leaf is a counted value of its own; any other `.val` field (including
`@[shared]`) aliases its container's deps and shares its confinement. -/
def anProj (P : Prog) (s : Ref) (i : Nat) (v : AVal) (c : Cls) : CM AVal := do
  let fields : Array Field := match (P.ctorsOf s)[0]? with
    | some ctor => match P.ctorOf? ctor with
      | some (_, _, _, fs) => fs
      | none => #[]
    | none => #[]
  let some f := fields[i]? | return { cls := c }
  if f.mode == .erased then refuseM "erasedRead: an erased field is projected"
  if f.cls == .irr || c == .irr then return { cls := .irr }
  -- under L1 a leaf is never confined (whether read out of a cell, a `@[shared]` field, or a wrapper)
  if c == .imm || c == .leaf then return { cls := c }
  if v.cls != .val then return { v with cls := c, src := none }
  -- a `@[shared]` field holds its value as it was stored, and a callee or an extern may have stored
  -- a confined or borrowed-arg-dependent value there (findings 18, 5; pre-proof fix 12): it keeps
  -- both the container's deps and its regions (repair P + fix 12)
  pure { cls := c, deps := v.deps, regs := v.regs, skel := .unknown }

/-- The value of field `i` of a case's constructor, whether it is erased, and
whether it was read out of a cell (so a leaf or an immediate bound from it is
not confined by the cell, as `readOut`). -/
def caseField (P : Prog) (k : CaseInfo) (fields : Array Field) (mv : AVal) (consuming : Bool)
    (i : Nat) : AVal × Bool × Bool :=
  if some k.ind == P.nat then ({ cls := natClass }, false, false)
  else match fields[i]? with
    | none => ({ cls := .irr }, false, false)
    | some f =>
      if f.mode == .erased then ({ cls := .irr }, true, false)
      else if f.cls == .irr then ({ cls := .irr }, false, false)
      else if mv.cls != .val && P.wrapperField? k.ind == some i then ({ mv with src := none }, false, false)
      else if f.cls != .val then ({ cls := f.cls }, false, false)
      else if f.fmode == .shared then
        -- as `anProj` (repair P + pre-proof fix 12): keep the container's deps and regions
        -- (a consuming match already has `mv.deps = []`), read out of a cell unless the
        -- inductive may be a trivial wrapper
        ({ cls := .val, deps := mv.deps, regs := mv.regs }, false, (P.ctorsOf k.ind).size != 1)
      else
        -- read out of a cell, unless the inductive may be a trivial wrapper
        let fromCell := (P.ctorsOf k.ind).size != 1
        if consuming then ({ cls := .val, own := .uniq, regs := mv.regs }, false, fromCell)
        else ({ cls := .val, deps := mv.deps, regs := mv.regs }, false, fromCell)

/-! ## The abstract run -/

/-- Whether binding `d` is not consumed in the joined binding states `st`. -/
def joinLive (st : Array BSt) (d : Nat) : Bool :=
  match st[d]? with
  | some .dead => false
  | _ => true

mutual

def anTerm (P : Prog) : Nat → List ABnd → Term → CM AVal
  | 0, _, _ => declineM "the checker's depth limit"
  | n + 1, env, t => do
    tick
    match t with
    | .irr => pure { cls := .irr }
    | .var i c => do
      let v ← readVar env i
      pure { v with cls := c }
    | .natLit _ => pure { cls := natClass }
    | .strLit _ => pure { cls := .val, skel := .data }
    | .const r c => anCall P n env r #[] c
    | .app _ _ c => do
      let (h, args) := termSpine t
      match h with
      | .const r _ => anCall P n env r args c
      | _ => do
        -- every argument, then the applications, as `runR`'s `spine` and `applyAll` (finding
        -- 13: as landed each argument was judged after the applications before it)
        let mut f ← anTerm P n env h
        let mut avs : Array AVal := #[]
        for a in args do
          avs := avs.push (← anTerm P n env a)
        for (av, i) in avs.zipIdx do
          f ← applyValue f av (if i + 1 == avs.size then c else .val) "an application"
        pure f
    | .lam p res rc fvs body => anLam P n env p res rc fvs body
    | .letE m d v b => do
      match m with
      | .value .erased => do
        let id ← newBnd { cls := .irr } false
        anTerm P n ({ id, mode := .erased, val := { cls := .irr } } :: env) b
      | _ => do
        let x ← anTerm P n env v
        let s ← openReg
        let bm := m.binderMode
        let bv ← bindInner bm d x s "a let"
        let id ← newBnd bv (bm.usage == .once)
        let r ← anTerm P n ({ id, mode := bm, val := bv } :: env) b
        valid r "a let's value"
        if r.regs.contains s then refuseM "borrowEscape: a value borrowed by a let outlives it"
        closeReg s
        pure r
    | .proj s i e c => do
      let v ← anTerm P n env e
      valid v "a projection"
      anProj P s i v c
    | .case k mj alts ex c => anCase P n env k mj alts ex c

def anCall (P : Prog) : Nat → List ABnd → Ref → Array Term → Cls → CM AVal
  | 0, _, _, _, _ => declineM "the checker's depth limit"
  | n + 1, env, r, args, c => do
    let d? := P.find? r
    -- a case definition is entered only as a `Term.case`, which `readTerm` builds at a full
    -- application; called here it is under-applied (note 12 §2 item 3, B.18): `runR` is stuck at
    -- it, and a native run would form a partial application whose alternatives, supplied later at
    -- a variable head, nothing compares with the case rule (as landed: an unknown call). A
    -- saturated call here comes only from a program built by hand, and is refused the same.
    if let some (.caseDef k) := d? then
      refuseM (if args.size < k.arity then
        s!"an under-applied case definition ({args.size} of {k.arity} arguments)"
        else "a case definition called other than as a case")
    let mut avs : Array (Option AVal) := #[]
    for (a, i) in args.zipIdx do
      let skip := match d? with
        | some d => erasedAt d i
        | none => false
      let av ← if skip then pure none else some <$> anTerm P n env a
      avs := avs.push av
    match d? with
    | some (.ind _) => pure { cls := .irr }
    | some (.ctor _ _ nP fields) => anCtor nP fields avs c
    | some (.prim p) => do
      let mut deps : List Nat := []
      let mut regs : List Nat := []
      for a in avs do
        if let some a := a then
          if a.cls == .val then
            flowTo .share .unknown a "a primitive's argument"
            deps := natUnion deps a.deps
            regs := natUnion regs a.regs
          else
            valid a "a primitive's argument"
      -- a partial application holds its arguments as they were (`makePap`): numbers, read at
      -- their nodes' class, and a number is never confined (L1, W5), so `leaf` arguments add no
      -- region; a `.val` argument (possible under arbitrary `KernelRead`) is shared and tracked
      if avs.size < p.arity then pure { cls := .val, deps, regs, skel := .unknown } else pure { cls := c }
    | some d =>
      match ifaceOf? d with
      | some ifc =>
        let k := ifc.params.size
        if avs.size < k then papVal ifc avs "a partial application"
        else do
          let r0 ← if k == 0 then pure ({ cls := ifc.resCls, skel := ifc.resSkel } : AVal)
            else callResult ifc (avs.extract 0 k) "a call"
          let mut f := r0
          for (a, i) in (avs.extract k avs.size).zipIdx do
            match a with
            | some av => f ← applyValue f av (if k + i + 1 == avs.size then c else .val) "an application"
            | none => pure ()
          pure { f with cls := c }
      | none => unknownCall avs c
    -- a constant the program does not define is a refusal: `runR` is stuck there, but the program
    -- checked may stand for a larger one (finding 6; `Rules.repaired`'s r8, `absent = false`)
    | none => refuseM "a call of a constant the program does not define"

/-- A closure: its captures read, the unique ones transferred into it; its body
checked as a call of its own, from a copy of the state; once-only if the body
consumes a capture. -/
def anLam (P : Prog) : Nat → List ABnd → Param → ResultMode → Cls → Array Nat → Term → CM AVal
  | 0, _, _, _, _, _, _ => declineM "the checker's depth limit"
  | n + 1, env, p, res, rc, fvs, body => do
    let mut deps : List Nat := []
    let mut regs : List Nat := []
    let mut owned : List Nat := []
    for i in fvs.toList do
      let some b := env[i]? | refuseM "a capture out of scope"
      let v ← readVar env i
      if captureTransfers b.mode then
        flowTo (.uniq b.mode.isBorrowed) v.skel v "a capture"
        owned := b.id :: owned
      else
        flowTo .share v.skel v "a capture"
        deps := natUnion deps v.deps
      regs := natUnion regs v.regs
    let saved ← get
    for x in owned do setSt x BSt.live
    let s ← openReg
    let pv := paramVal p s
    let pid ← newBnd pv (p.mode.usage == .once)
    let r ← anTerm P n ({ id := pid, mode := p.mode, val := pv } :: env) body
    retCheck r.skel res s { r with cls := rc } "a closure's result"
    let mut consumed := false
    for x in owned do
      if (← stOf x) == BSt.dead then consumed := true
    let after ← get
    set { saved with steps := after.steps, nextRegion := after.nextRegion }
    pure { cls := .val, deps, regs, onceOnly := consumed, skel := .arrow p.mode p.skel res r.skel }

/-- A case: a consuming match on a unique binding; each alternative from the
same state, the states joined; the alternatives' results joined. -/
def anCase (P : Prog) :
    Nat → List ABnd → CaseInfo → Term → Array Term → Array Term → Cls → CM AVal
  | 0, _, _, _, _, _, _ => declineM "the checker's depth limit"
  | n + 1, env, k, mj, alts, ex, c => do
    -- one alternative per alternative of the case shape (V5, Gap B: as landed a missing one was
    -- skipped and an extra one never looked at; `readTerm` builds only matching cases, so this
    -- refuses only a program built otherwise, on which `runR` is stuck at the missing one)
    unless alts.size == k.alts.size do
      refuseM "a case's alternatives do not match its case shape's"
    let (mv, consuming) ← match mj with
      | .var j mc => do
        let some b := env[j]? | refuseM "a variable out of scope"
        let v ← readVar env j
        if b.mode.isUnique && mc == .val then
          flowTo (.uniq b.mode.isBorrowed) v.skel v "a consuming match"
          pure ({ v with own := .uniq, deps := [], cls := mc, src := none }, true)
        else pure ({ v with cls := mc }, false)
      | t => do pure ((← anTerm P n env t), false)
    let pre ← get
    let ctors := P.ctorsOf k.ind
    let mut posts : Array CSt := #[]
    let mut results : Array AVal := #[]
    let mut steps := pre.steps
    let mut nextRegion := pre.nextRegion
    for (ca, j) in k.alts.zipIdx do
      set { pre with steps, nextRegion }
      let fields : Array Field := match ctors[j]? with
        | some ctor => match P.ctorOf? ctor with
          | some (_, _, _, fs) => fs
          | none => #[]
        | none => #[]
      let args := ca.args.toList.map fun fa => match fa with
        | .field i => caseField P k fields mv consuming i
        | .irr => (({ cls := .irr } : AVal), false, false)
        | .unit => (({ cls := .imm } : AVal), false, false)
      let some alt := alts[j]? | refuseM "a case's alternative is missing"
      let r ← anAlt P n env alt args
      -- the join drops the binding a result was read from, so a once binding or once-only closure
      -- cannot leave an alternative (repair R + Bug #7/#10: matches `retCheck` and `anCtor`);
      -- validate `r` and check `isUniq r` before truncating local deps `≥ pre.st.size` (Bug #11)
      notOnceSrc r "a case alternative's result"
      if r.onceOnly then refuseM "onceReentry: a once-only closure leaving a case alternative"
      valid r "a case alternative's result"
      let own := if r.own == Own.uniq && (← isUniq r) then Own.uniq else Own.shared
      results := results.push { r with own, deps := r.deps.filter (· < pre.st.size) }
      let post ← get
      posts := posts.push post
      steps := post.steps
      nextRegion := post.nextRegion
    let mut st := pre.st
    let mut spent := pre.spent
    for post in posts do
      for i in [0:pre.st.size] do
        let a := st[i]!
        let b := post.st[i]!
        st := st.set! i (if a == BSt.dead || b == BSt.dead then BSt.dead
          else if a == BSt.shared || b == BSt.shared then BSt.shared else BSt.live)
        if post.spent[i]! then spent := spent.set! i true
    set { pre with st, spent, steps, nextRegion }
    -- a result's dependency on a binding the join kills is dropped: `valid` held after the
    -- result's own alternative, so a sibling consumed the binding, which is then dead in every
    -- continuation and never read again; the result is the only holder of what it aliased there
    let joined := results.map fun x => { x with deps := x.deps.filter (joinLive st) }
    -- the alternatives' results joined; a case with no alternative (on an inductive with no
    -- constructor, where `runR` is stuck at `select`) has a result holding nothing, and its extra
    -- arguments are still analysed below (V5, Gap B: as landed it returned before them)
    let mut r : AVal := { cls := c }
    if let some r0 := joined[0]? then
      r := r0
      for x in joined do
        unless x.skel.admits r.skel do refuseM "mode skeletons differ between a case's alternatives"
        r := { r with own := (if r.own == Own.uniq && x.own == Own.uniq then Own.uniq else Own.shared),
                      deps := natUnion r.deps x.deps, regs := natUnion r.regs x.regs,
                      onceOnly := r.onceOnly || x.onceOnly }
    r := { r with cls := c, src := none }
    -- the extra arguments, then the applications, all but the last at class `val`, as
    -- `runR`'s `applyAll` (finding 16: as landed each was judged in turn, at the case's class)
    let mut avs : Array AVal := #[]
    for e in ex do
      avs := avs.push (← anTerm P n env e)
    for (av, i) in avs.zipIdx do
      r ← applyValue r av (if i + 1 == avs.size then c else .val) "an application"
    pure r

/-- An alternative applied to its fields, as `applyAlt`: a λ telescope binds
them in place; an erased field reaching anything else is an erased read. -/
def anAlt (P : Prog) : Nat → List ABnd → Term → List (AVal × Bool × Bool) → CM AVal
  | 0, _, _, _ => declineM "the checker's depth limit"
  | n + 1, env, t, [] => anTerm P n env t
  | n + 1, env, t, (a0, er, fromCell) :: rest => do
    match t with
    | .lam p res rc _ body => do
      let a := if fromCell && p.cls != .val then { a0 with deps := [], regs := [] } else a0
      let s ← openReg
      let (mode, bv) ← if er then pure (BinderMode.erased, ({ cls := .irr } : AVal)) else do
        unless p.skel.admits a.skel do refuseM "mode skeletons differ: a case field's binder"
        pure (p.mode, ← bindInner p.mode p.cls a s "a case field's binder")
      let id ← newBnd bv (mode.usage == .once)
      let r ← anAlt P n ({ id, mode, val := bv } :: env) body rest
      retCheck r.skel res s { r with cls := rc } "a case alternative"
      closeReg s
      let inner ← innermost
      let regs :=
        if rc == .irr || rc == .imm || rc == .leaf then []
        else if res.isBorrowed && r.regs.contains s then
          natUnion (r.regs.filter (· != s)) [inner]
        else r.regs.filter (· != s)
      -- when `res.isUnique && rc == .val`, `applyAlt`'s `ret` renewed `r` with fresh capabilities
      -- (and `retCheck` killed `r.deps`), so clear old `deps`/`src` on the freshly owned result
      let deps := if res.isUnique && rc == .val then [] else r.deps
      let src := if res.isUnique && rc == .val then none else r.src
      pure { r with cls := rc, deps, regs, src }
    | _ => do
      if ((a0, er, fromCell) :: rest).any (·.2.1) then
        refuseM "erasedRead: an erased field passed to an alternative that is not a λ for it"
      let mut f ← anTerm P n env t
      for (av, _, _) in (a0, er, fromCell) :: rest do
        f ← applyValue f av .val "an alternative"
      pure f

end

/-- **One run body**, from its parameters as `InputsOk` gives them. A body with
no parameter is a static: `runR` runs it once (`static`), in whatever region its
first caller has open, with no region and no return rule of its own, and shares
its value, which a caller's `anCall` takes as unconfined. So its result mode is
`shared` (note 12 §4, B.15, V6): then the return rule below, at its region with
no parameter, leaves its value confined to no region. As landed any result mode
was read: a static with a `@[borrowed]` result could return a value its run
confines to its first caller's region. `readBody` gives a body without λs the
result mode `shared`, so this refuses only programs built otherwise. -/
def anDef (P : Prog) (fuel : Nat) (params : Array Param) (res : ResultMode) (rc : Cls) (rs : Skel)
    (body : Term) : CM Unit := do
  unless params.size > 0 || res == .shared do
    refuseM "a static (a run body with no parameter) whose result mode is not shared"
  let s ← openReg
  let mut env : List ABnd := []
  for p in params do
    let v := paramVal p s
    let id ← newBnd v (p.mode.usage == .once)
    env := { id, mode := p.mode, val := v } :: env
  let r ← anTerm P fuel env body
  retCheck rs res s { r with cls := rc } "the result"

/-! ## The entry -/

/-- The checker's limits. -/
structure Limits where
  steps : Nat := 1 <<< 22
  depth : Nat := 1 <<< 12
  oracle : OracleLimits := {}
  /-- the step limit of the closure's walk (`closureOf`): a walk cut there declines -/
  walk : Nat := closureFuel
  deriving Inhabited

/-- **The verdict**: accepted (how many run bodies were checked, and whether by
the fast path), refused at a constant with a witness, or declined at a limit. -/
inductive Verdict where
  | accept (checked : Nat) (fastPath : Bool)
  | refuse (at_ : String) (witness : String)
  | decline (reason : String)
  deriving Inhabited

def Verdict.isAccept : Verdict → Bool
  | .accept .. => true
  | _ => false

/-- A reading failure as a verdict: the oracle's declines decline, anything
else (malformed modes, a telescope mismatch, a bad run table) refuses. -/
def readFailure (where_ e : String) : Verdict :=
  if e.startsWith "decline:" then .decline s!"{where_}: {e}" else .refuse where_ s!"the reading fails: {e}"

def refName (r : Ref) : String := (repr r).pretty

/-- Check run bodies, in order: the first refusal or decline stops. -/
def checkBodies (lim : Limits) (P : Prog) (rs : List Ref) : Verdict := Id.run do
  let mut n := 0
  for r in rs do
    let some (.body params res rc rsk body) := P.find? r | continue
    match (anDef P lim.depth params res rc rsk body).run' { steps := lim.steps } with
    | .ok () => n := n + 1
    | .error (.refuse w) => return .refuse (refName r) w
    | .error (.decline w) => return .decline s!"{refName r}: {w}"
  return .accept n false

/-- **The fast path's test**: every record of the subject's closure is well formed
(`recordWellFormed`: a complete binder-data section, canonical modes; else an
error, as `check` refuses it) and carries only default modes, and there is no
run table (an error: a record's modes are malformed). A closure whose walk is
cut at its step limit is not known to be all default: false, so the caller
takes the slow path, where `check` declines (V5: as landed the records past the
cut were not looked at). V4: as landed a record with an incomplete section, or a
theorem asserting something, passed this test, so a host tool taking the fast
path accepted a closure `check` refuses and that does not read. -/
def allDefault (s : Subject) (walk : Nat := closureFuel) : Except String Bool := do
  let (closure, walked) := closureOf s.store (s.seeds ++ s.runTable ++ s.externs) walk
  unless walked do return false
  for a in closure do
    let some c := s.store a | continue
    recordWellFormed a c
    unless (← recordDefault c) do return false
  return s.runTable.isEmpty

/-- Whether a run term names a constant, projection, or `case` inductive whose block is in `bad`. -/
def termTouchesNonDefault (bad : Array Address) : Term → Bool
  | .const r _ => bad.contains r.block
  | .app f a _ => termTouchesNonDefault bad f || termTouchesNonDefault bad a
  | .lam _ _ _ _ b => termTouchesNonDefault bad b
  | .letE _ _ v b => termTouchesNonDefault bad v || termTouchesNonDefault bad b
  | .proj s _ e _ => bad.contains s.block || termTouchesNonDefault bad e
  | .case k mj alts ex _ =>
    bad.contains k.ind.block || termTouchesNonDefault bad mj ||
      alts.attach.any (fun ⟨a, _⟩ => termTouchesNonDefault bad a) ||
      ex.attach.any (fun ⟨e, _⟩ => termTouchesNonDefault bad e)
  | _ => false

/-- Check that no primitive role (`primOf`) in `s.table.bound` resolves to an
inductive type (`RolesDisjointFromInductives`). -/
def rolesDisjointOk (s : Subject) : Bool :=
  s.table.bound.all fun (role, a) =>
    !(primOf s role).isSome ||
      match Ix.Kernel.Reader.resolve s.store a with
      | some r => (inductiveAt? s r).isNone
      | none => true

/-- Validate closure completeness, canonical modes, and `DefAsserts` placement across
`s`'s full closure (Finding 45 Fix 3):
* the closure walk completes and every record is `recordWellFormed` (`bindersComplete` +
  `modesCanonical`),
* no role-bound record carries non-default `DefAsserts`, and
* no non-runnable definition (`.opaq`, `.thm`, `.part`, `.unsaf`) outside `s.externs`
  carries non-default `DefAsserts`.
Returns `true` iff at least one definition in the closure carries non-default `DefAsserts`. -/
def checkDefAssertsPlacement (s : Subject) (walk : Nat := closureFuel) : Except String Bool := do
  let rd := Reading.make s walk
  rd.complete
  let roleBlocks : Std.HashSet Address :=
    s.table.bound.foldl (init := {}) fun acc (_, x) =>
      let b := match Ix.Kernel.Reader.resolve s.store x with
        | some r => r.block
        | none => x
      acc.insert b
  let mut hasAsserts := false
  for a in rd.closure do
    let some c := s.store a | continue
    unless c.modesCanonical do
      throw s!"record {a}: a theorem carries definition assertions"
    let defs : Array (Nat × Ixon.Definition) := match c.info with
      | .defn d => #[(0, d)]
      | .muts ms => ms.zipIdx.filterMap fun
        | (.defn d, i) => some (i, d)
        | _ => none
      | _ => #[]
    for (i, d) in defs do
      if d.asserts != {} then
        hasAsserts := true
        if roleBlocks.contains a then
          throw "a constant the role table binds sits in a record that carries modes"
        let ref : Ref := .member a i
        let runnable := d.kind == .defn && d.safety == .safe
        unless runnable || isExtern s ref do
          throw "an annotated constant with no run body is not in the extern set: its modes are promises nothing checks"
  return hasAsserts

/-- **The mode checker**: the subject's closure, its records' modes,
the kernel environment `env` its typing installed (for the class oracle). -/
def check (lim : Limits) (env : Ix.Kernel.Env .anon) (s : Subject) : Verdict := Id.run do
  unless rolesDisjointOk s do
    return .refuse "the role table" "a primitive role is bound to an inductive type"
  let rd := Reading.make s lim.walk
  -- a closure cut at the walk's limit declines (V5); an incomplete binder-data section refuses
  if let .error e := rd.complete then
    return if e.startsWith "decline:" then .decline s!"the closure: {e}" else .refuse "the closure" e
  -- the fast path: every record's modes default, and no run table
  let mut nonDefault : Array Address := #[]
  for a in rd.closure do
    let some c := s.store a | continue
    match recordDefault c with
    | .ok true => pure ()
    | .ok false => nonDefault := nonDefault.push a
    | .error e => return .refuse s!"record {a}" s!"malformed modes: {e}"
  let cl := oracleClassifier env (ctorShapes rd) lim.oracle
  -- the whole closure must read as a run program, on both paths, and that program is the one
  -- checked (finding 6: as landed the fast path read nothing, and the slow path read only the
  -- constants it checked and the interfaces they name, through a work list cut at `1 <<< 20`
  -- iterations, a constant left unread being called as `unknownCall`); `readProg` repeats
  -- `rd.complete`, which held above, so the closure's one completeness check is that refusal
  let P ← match readProg s cl with
    | .ok P => pure P
    | .error e => return readFailure "the reading" e
  if nonDefault.isEmpty && s.runTable.isEmpty then return .accept 0 true
  let rt ← match rd.runTable cl with
    | .ok rt => pure rt
    | .error e => return readFailure "the run table" e
  -- a reference touches a non-default record directly or through its block
  let touches (p : Address) : Bool :=
    nonDefault.contains p || match s.store p with
      | some pc => match pc.info with
        | .dPrj x => nonDefault.contains x.block
        | .iPrj x => nonDefault.contains x.block
        | .cPrj x => nonDefault.contains x.block
        | .rPrj x => nonDefault.contains x.block
        | _ => false
      | none => false
  let mut toCheck : Array Ref := #[]
  for a in rd.closure do
    let some c := s.store a | continue
    if touches a || c.refs.any touches || rt.any (fun (f, _) => f.block == a) then
      for r in refsOf a c do toCheck := toCheck.push r
    else
      for r in refsOf a c do
        if let some (.body _ _ _ _ t) := P.find? r then
          if termTouchesNonDefault nonDefault t then toCheck := toCheck.push r
  checkBodies lim P toCheck.toList

/-- **The checker's soundness**, to prove: whatever it accepts is mode-safe at
its oracle limits, over an environment the kernel installed from the subject's
records. `KernelRead env s` is that reading; it is a parameter because the
kernel's reading lives in the root package, where the consistency statement's
`IxVM.Consistency.ConsistentRead` (its `env` and its records) instantiates it.
The program `ModeSafe` speaks of is by definition the one `check` checks: both
read the whole closure with `oracleClassifier` at `lim.oracle` (`Reads`). The
fast path rests on `DefaultOk`. -/
def CheckSound (KernelRead : Ix.Kernel.Env .anon → Subject → Prop) : Prop :=
  ∀ lim env s n fp, KernelRead env s → check lim env s = .accept n fp → ModeSafe lim.oracle env s

end IxCK.Resource

end
