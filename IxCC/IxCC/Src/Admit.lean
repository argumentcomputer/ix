import IxCC.Src.Runtime

/-! # Src.Admit

The relevant closure and its rejection diagnostics:
reachability from the roots through the relevant positions of the runtime
view (resolved bodies, `eqn` bodies, `csimp` targets, the rules of reached
recursors, and the recursor under each reached `case` key). Reachability is
per universe profile (D18): a constant is reached as an instance
`(constant, profile)`, and a position is followed only where its class is
relevant at that profile, so a sort-polymorphic body instantiated at
`Sort 0` never reaches the proofs in its proof positions. `Admit` is not on
the recheck path; its walk is a structural recursion over a queue array and a
`NatMap` of the instances seen (`Admit.walkLoop`), so both kernels evaluate
it (the evaluation certificate runs `compileAdmitted`, which runs it). Every
reached reference is classified:

| Code | Condition | Outcome |
| --- | --- | --- |
| `relevant-axiom` | an axiom | reject |
| `relevant-theorem` | a theorem | reject (annotation error) |
| `relevant-type` | an inductive type or `Quot`/`Quot.ind` | reject (annotation error) |
| `unsafe` / `partial` | an unsafe or partial constant | reject; use `partial_fixpoint`, `termination_by` or fuel |
| `opaque` | an opaque outside `opaqueByValue` | reject |
| `unsupported` | a string literal before K4 | decline |
| `budget` | closure or term-size limits | decline |

A diagnostic carries the code, the address, the reference path from the
root and an optional untrusted name. `Admit` is not a stage-S soundness
premise: SrcEval is stuck on everything it rejects. It also reports the
runtime primitive set: the `prim` entries, eliminators, `case` keys, `lazy`
constants and quotient heads the closure reaches. -/

namespace IxCC.Src

open IxCC.Ixon

structure AdmitConfig where
  maxConsts : Nat := 1 <<< 14
  maxNodes : Nat := 1 <<< 22
  deriving Inhabited

/-- What the relevant closure contains, for the census and the backend. -/
structure Admitted where
  /-- Reached constants, in discovery order. -/
  reached : Array CId
  /-- Every instance `(constant, profile)` of the closure, in discovery order
  (a constant reached at two profiles appears twice). -/
  instances : Array Inst
  /-- The runtime terms of the closure. -/
  keys : Array TermKey
  prims : Array (CId × PrimOp)
  /-- The word operations reached (stage W1). -/
  words : Array (CId × Width × WordOp) := #[]
  /-- The `Array` operations reached (F6a). -/
  arrays : Array (CId × ArrayOp) := #[]
  /-- The 64-bit hardware limb operations reached (F6l). -/
  limbs : Array (CId × LimbOp) := #[]
  cases : Array CId
  /-- Each reached recursor instance with its kind at that profile. -/
  recursors : Array (CId × RecKind)
  lazy : Array CId
  quotHeads : Array CId
  eqns : Array CId
  csimps : Array CId
  /-- Safe definitions evaluated through their kernel body. -/
  bodies : Array CId
  deriving Inhabited

def isRejection (code : String) : Bool :=
  code != "unsupported" && code != "budget"

namespace Admit

def classify (p : Program) (c : CId) : Option (String × String) :=
  match p.table.resolveOf c with
  | some _ => none
  | none =>
    match p.decl? c with
    | some (.thm ..) | some (.defn .thm ..) => some ("relevant-theorem", "a theorem in a relevant position")
    | some (.defn _ .unsaf ..) => some ("unsafe", "an unsafe definition; use a safe definition")
    | some (.defn _ .part ..) =>
      some ("partial", "a partial definition; use partial_fixpoint, termination_by or fuel")
    | some (.defn .opaq _ ..) =>
      if p.table.isOpaqueByValue c then none
      else some ("opaque", "an opaque constant outside the opaque-by-value allowlist")
    | some (.axio false _ _) => some ("unsafe", "an unsafe axiom")
    | some (.axio true _ _) => some ("relevant-axiom", "an axiom in a relevant position")
    | some (.induct _ _ _ _ _ _) => some ("relevant-type", "an inductive type in a relevant position")
    | some (.ctor false ..) => some ("unsafe", "an unsafe constructor")
    | some (.recr false ..) => some ("unsafe", "an unsafe recursor")
    | some (.quot .type ..) | some (.quot .ind ..) =>
      some ("relevant-type", "Quot or Quot.ind in a relevant position")
    | some _ => none
    | none => some ("unsupported", "a reference without a declaration")

/-- Whether a runtime term has a string literal in a position relevant at
`prof`. -/
def hasRelevantString (prof : Profile) : Term → Bool
  | .strLit _ => true
  | .app f a _ r => hasRelevantString prof f || (!r.irrP prof && hasRelevantString prof a)
  | .lam b _ t => !b.propWhen.holdsP prof && hasRelevantString prof t
  | .letE _ _ r _ v b =>
    (!r.irrP prof && hasRelevantString prof v) || hasRelevantString prof b
  | .proj _ _ e => hasRelevantString prof e
  | _ => false

/-- The reference path from a root to a reached constant, by address: the first readers
(`parent`) of `cur`, at most `fuel` of them, prepended to `path`. -/
def pathOf (p : Program) (parent : Array (Option CId)) :
    Nat → Option CId → List Address → List Address
  | 0, _, path => path
  | _ + 1, none, path => path
  | fuel + 1, some x, path => pathOf p parent fuel (parent[x]?).join (p.addr x :: path)

/-- The bound of the closure walk's structural recursion (`walkLoop`): never reached (each step
takes one entry off a finite queue, and each instance is expanded once); it only makes the walk
structural, so Lean's kernel and IxVM evaluate it (a `while` loop is `partial`, an opaque
constant to both). -/
def walkFuel : Nat := 2 ^ 64

/-- The closure walk's state (`admit`): each constant's first reader, which constants are
reached and in what order, their runtime terms and node count, the diagnostics, the instances
seen (by constant, its profiles), every instance in discovery order, the queue and its next
entry, and whether the constant budget stopped the walk. -/
structure WalkState where
  parent : Array (Option CId)
  reached : Array Bool
  order : Array CId
  keys : Array TermKey
  diags : Array Diag
  nodes : Nat
  seen : NatMap (List Profile)
  instances : Array Inst
  queue : Array (Inst × Option CId)
  qi : Nat
  stopped : Bool

/-- One step of the walk: the queue's next entry, visited (the caller checks there is one).
An instance already seen, or out of range, is skipped; a constant reached for the first time
is classified (a rejected one is not expanded) and its runtime terms are counted; the
instances the visit reaches are queued. The constant budget stops the walk (`stopped`). -/
def walkStep (p : Program) (names : Address → Option String) (cfg : AdmitConfig)
    (s : WalkState) : WalkState := Id.run do
  let some ((c, prof), from_) := s.queue[s.qi]? | return s
  let s := { s with qi := s.qi + 1 }
  let profs := s.seen.getD c []
  if c ≥ p.size || profs.contains prof then return s
  let mut s := { s with seen := s.seen.insert c (prof :: profs)
                        instances := s.instances.push (c, prof) }
  let first := !(s.reached[c]?.getD true)
  if first then
    s := { s with reached := s.reached.set! c true, parent := s.parent.set! c from_
                  order := s.order.push c }
    if s.order.size > cfg.maxConsts then
      return { s with
        diags := s.diags.push
          (Diag.of "budget" s!"more than {cfg.maxConsts} runtime constants" (some (p.addr c)))
        stopped := true }
    if let some (code, message) := classify p c then
      return { s with
        diags := s.diags.push (Diag.of code message (some (p.addr c))
          (pathOf p s.parent p.size (some c) []) (names (p.addr c))) }
    s := (p.runtimeKeys c).foldl (init := s) fun s key =>
      match p.termOf key with
      | some t => { s with keys := s.keys.push key, nodes := s.nodes + t.nodes }
      | none => s
  else if (classify p c).isSome then return s
  return { s with
    queue := (p.instRefs c prof).foldl (init := s.queue) fun q (d, q') =>
      q.push (p.instOf d q', some c) }

/-- The walk's steps until the queue is exhausted or the budget stops it; past the unreached
bound, a `budget` diagnostic declines. -/
def walkLoop (p : Program) (names : Address → Option String) (cfg : AdmitConfig) :
    Nat → WalkState → WalkState
  | 0, s =>
    if !s.stopped && s.qi < s.queue.size then
      { s with diags := s.diags.push (Diag.of "budget" "the closure walk exceeded its bound") }
    else s
  | fuel + 1, s =>
    if !s.stopped && s.qi < s.queue.size then walkLoop p names cfg fuel (walkStep p names cfg s)
    else s

end Admit

open Admit in
/-- Compute and classify the relevant closure. `names` supplies untrusted
names (from a sidecar) for diagnostics. The walk runs by structural recursion on an unreached
bound (`Admit.walkLoop`), so both kernels evaluate it. -/
def admit (p : Program) (names : Address → Option String := fun _ => none)
    (cfg : AdmitConfig := {}) : Except (Array Diag) Admitted := Id.run do
  let n := p.size
  let s := walkLoop p names cfg walkFuel
    { parent := .replicate n none, reached := .replicate n false, order := #[], keys := #[]
      diags := #[], nodes := 0, seen := .leaf, instances := #[], qi := 0, stopped := false
      queue := p.roots.toArray.map fun (_, c) => (p.instOf c [], none) }
  let order := s.order
  let instances := s.instances
  let keys := s.keys
  let mut diags := s.diags
  if s.nodes > cfg.maxNodes then
    diags := diags.push (Diag.of "budget" s!"runtime terms exceed {cfg.maxNodes} nodes")
  if !diags.isEmpty then return .error diags
  let recursors := instances.filterMap fun (c, prof) =>
    match p.table.resolveOf c, p.decl? c with
    | none, some (.recr ..) => some (c, ((p.table.recKindOf c).getD .ordinary).atProfile prof)
    | _, _ => none
  let mut out : Admitted := { reached := order, instances, keys, prims := #[], cases := #[]
                              recursors, lazy := #[], quotHeads := #[], eqns := #[], csimps := #[]
                              bodies := #[] }
  for c in order do
    if (p.table.lazyOf c).isSome then out := { out with lazy := out.lazy.push c }
    match p.table.resolveOf c with
    | some (.prim op) => out := { out with prims := out.prims.push (c, op) }
    | some (.word w op _) => out := { out with words := out.words.push (c, w, op) }
    | some (.array op _) => out := { out with arrays := out.arrays.push (c, op) }
    | some (.limb op _) => out := { out with limbs := out.limbs.push (c, op) }
    | some (.case _) => out := { out with cases := out.cases.push c }
    | some (.eqn ..) => out := { out with eqns := out.eqns.push c }
    | some (.csimp ..) => out := { out with csimps := out.csimps.push c }
    | none =>
      match p.decl? c with
      | some (.quot ..) => out := { out with quotHeads := out.quotHeads.push c }
      | some (.defn ..) => out := { out with bodies := out.bodies.push c }
      | _ => pure ()
  return .ok out

end IxCC.Src
