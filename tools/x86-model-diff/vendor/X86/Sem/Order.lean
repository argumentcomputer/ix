-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Sem

/-! Accesses of one instruction that may come in any order, while their faults come in turn. -/

@[expose] public section
namespace X86
variable {α β : Type}

/-- Bytes loaded early, newest first: `none` until memory that is not plain user memory is met. -/
abbrev Early := Option (List Bytes)

def Early.after (x : Early) : (q : Req) → q.Ans → Early
  | .translate _ acc, .ok _ => if acc.isUser && !acc.isShadow then x else some (x.getD [])
  | .load loc, v => x.map (loc.place v :: ·)
  | _, _ => x

/-- Make any number of a tree's requests, noting the loads, and resume with the rest. -/
def Prog.advance (x : Early) : Prog β → (Early → Prog β → Prog α) → Prog α
  | .ask q k, resume => anyBool.bind fun
    | false => resume x (.ask q k)
    | true => .ask q fun a => advance (x.after q a) (k a) resume
  | t, resume => resume x t

/-- `ahead` may advance before each load, which takes the newest early bytes at its place if they
cover it. A store, lock or drain ends this. -/
def Prog.reusing (x : Early) (ahead : Prog β) : Prog α → Prog α
  | .ask (.load loc) k => ahead.advance x fun y rest =>
    match (y.bind (·.find? (overlap loc ·.loc))).filter (loc.all ·.loc.contains) with
    | some b => reusing y rest (k (Bits.ofBytes _ (loc.map (byteAfter · 0#8 b))))
    | none => .ask (.load loc) fun v => reusing (y.map (·.filter (!overlap loc ·.loc))) rest (k v)
  | .ask (.rmw .implicit loc f) k => .ask (.rmw .implicit loc f) fun v =>
    reusing (x.map (·.filter (!overlap loc ·.loc))) ahead (k v)
  | .ask (.rmw .lock loc f) k => .ask (.rmw .lock loc f) k
  | .ask (.store kind bytes) k => .ask (.store kind bytes) k
  | .ask (.fence .drain) k => .ask (.fence .drain) k
  | .ask q k => .ask q fun a => reusing x ahead (k a)
  | t => t

namespace Sem

def reusing (ahead m : Sem Unit) : Sem Unit := fun c r => Prog.reusing none (ahead c r) (m c r)

/-- Each of `reads`, whose addresses are known already, may be begun once before any load of `m`,
also if `m` never needs it. In a VMX guest such a read could exit, so none is made. -/
def readingAhead (reads : List (Sem Unit)) (m : Sem Unit) : Sem Unit := do
  if ← showsIf .loadsReorder (reads.length != 0 && !(← regs).virt.inVmxGuest) then
    reusing (void (parAllUnder .loadsReorder (reads.map toOption))) m
  else m

/-- As `parUnder`, but a fault of `y` waits for `x` except under `d`. -/
def inTurnUnder (order d : Choice) (x : Sem α) (y : Sem β) : Sem (α × β) := do
  if ← shows d then parUnder order x y else do
    let (a, later) ← parUnder order x (attempt y)
    match later with
    | .inl e => raise e
    | .inr b => pure (a, b)

/-- As `par`, but a fault of `y` waits for `x` except under `d`. -/
def inTurn (d : Choice) (x : Sem α) (y : Sem β) : Sem (α × β) :=
  inTurnUnder .accessesReorder d x y

/-- As `inTurn`, for the loads of two parts of one operand. -/
def loadInTurn (d : Choice) (x : Sem α) (y : Sem β) : Sem (α × β) :=
  inTurnUnder .loadsReorder d x y

/-- As `inTurn`, for a list. -/
def allInTurn (d : Choice) : List (Sem α) → Sem (List α)
  | [] => pure []
  | m :: rest => do
    let x ← inTurn d m (allInTurn d rest)
    pure (x.1 :: x.2)

/-- The loads may come as in `loose`, but a fault is found as in `ordered`. Accessed flags that
`loose` set before its fault stay set. -/
def faultsInOrder (loose ordered : Sem α) : Sem α := do
  if ← shows .loadsReorder then onFault loose fun _ => ordered else ordered

/-- Under `d`, loads may be made before their turn. One that faults is made again in its turn. -/
def loadAhead (d : Choice) (f : Nat → Sem α) (ks : List Nat) :
    Sem (List (Nat × Option α)) := do
  if !(← showsIf d (!ks.isEmpty)) then pure (ks.map fun k => (k, none)) else
    parAllUnder .loadsReorder (ks.map fun k => do pure (k, (← attempt (f k)).getRight?))

/-- A load on which no address depends may come after its turn. `m` repeats it. -/
def loadLate (early : α) (m : Sem α) : Sem α := do
  if ← shows .loadsReorder then pure ((← attempt m).getRight?.getD early) else pure early

/-- The value loaded ahead, or else a load now. -/
def orLoad (f : Nat → Sem α) (early : Nat × Option α) : Sem α :=
  match early.2 with
  | none => f early.1
  | some x => pure x

end Sem
end X86
