import Lean

/-! # `KernelProbe`: reduce closed `Bool` probes with Lean's kernel

`lake env lean --run IxCCTests/EvalCert/KernelProbe.lean MODULE NAME...` imports
`MODULE` and, for each constant `NAME` (a closed `Bool`), reduces it with
`Lean.Kernel.whnf` (the kernel's reducer, the one `decide +kernel` runs through
`Decidable.decide p =?= true`) and prints the time and the verdict: `true`,
`false`, or stuck. For a stuck probe it walks down the stuck term: the major
premise of a stuck recursor, the operand of a stuck projection, and so on, and
prints each step's head constant until it reaches an opaque constant, an axiom,
a free variable or the walk's depth bound. That last constant is what blocks
reduction. Manual measurement tool; not built by any target. -/

open Lean

namespace IxCCTests.EvalCert.KernelProbe

def headName (e : Expr) : String :=
  match e.getAppFn with
  | .const n _ => n.toString
  | .proj s i _ => s!"proj {s}.{i}"
  | .lam .. => "fun"
  | .lit (.natVal n) => s!"lit {n}"
  | .lit (.strVal _) => "lit string"
  | .fvar _ => "fvar"
  | .bvar i => s!"bvar {i}"
  | .letE .. => "let"
  | .mdata .. => "mdata"
  | .forallE .. => "forall"
  | .sort _ => "sort"
  | .mvar _ => "mvar"
  | .app .. => "app"

/-- The argument a stuck application waits on, if its head is a recursor or a
quotient eliminator. -/
def majorOf (env : Environment) (e : Expr) : Option (String × Expr) :=
  match e.getAppFn with
  | .const n _ =>
    match env.find? n with
    | some (.recInfo r) =>
      let args := e.getAppArgs
      args[r.getMajorIdx]?.map fun a => (s!"major of {n}", a)
    | some (.quotInfo q) =>
      let args := e.getAppArgs
      let idx := match q.kind with | .lift => 5 | .ind => 4 | _ => 0
      args[idx]?.map fun a => (s!"major of {n}", a)
    | _ => none
  | .proj s i x => some (s!"operand of proj {s}.{i}", x)
  | _ => none

/-- Walk a stuck term down to what blocks it. -/
def walk (env : Environment) (e : Expr) (fuel : Nat) : IO Unit := do
  match fuel with
  | 0 => IO.println "  (walk depth bound reached)"
  | fuel + 1 =>
    let t0 ← IO.monoMsNow
    match Kernel.whnf env {} e with
    | .error ex => IO.println s!"  kernel exception: {← (ex.toMessageData {}).toString}"
    | .ok w =>
      let t1 ← IO.monoMsNow
      let kind := match w.getAppFn with
        | .const n _ => match env.find? n with
          | some (.opaqueInfo _) => "OPAQUE"
          | some (.axiomInfo _) => "AXIOM"
          | some (.recInfo _) => "recursor"
          | some (.ctorInfo _) => "constructor"
          | some (.defnInfo _) => "definition"
          | some (.thmInfo _) => "theorem"
          | some (.inductInfo _) => "inductive"
          | some (.quotInfo _) => "quotient"
          | none => "unknown"
        | _ => "-"
      IO.println s!"  [{t1 - t0} ms] {headName e} => {headName w} ({kind}, {w.getAppNumArgs} args)"
      match majorOf env w with
      | some (what, m) =>
        IO.println s!"    {what}: {headName m}"
        walk env m fuel
      | none =>
        match w.getAppFn with
        | .const n _ =>
          match env.find? n with
          | some (.opaqueInfo _) | some (.axiomInfo _) =>
            IO.println s!"  BLOCKED by {kind} {n}"
            -- the arguments, in case one of them is the culprit's own input
            for a in w.getAppArgs do
              IO.println s!"    arg: {headName a}"
          | _ => IO.println s!"  stops at {headName w} (not stuck on a recursor)"
        | _ => IO.println s!"  stops at {headName w}"

def main (args : List String) : IO UInt32 := do
  let mod :: names := args | IO.eprintln "usage: MODULE NAME..."; return 2
  initSearchPath (← findSysroot)
  let t0 ← IO.monoMsNow
  let env ← importModules #[{ module := mod.toName }] {}
  let t1 ← IO.monoMsNow
  IO.println s!"imported {mod} in {t1 - t0} ms"
  let mut failed := 0
  for n in names do
    let e := mkConst n.toName
    let s0 ← IO.monoMsNow
    match Kernel.whnf env {} e with
    | .error ex =>
      IO.println s!"{n}: kernel exception: {← (ex.toMessageData {}).toString}"
      failed := failed + 1
    | .ok w =>
      let s1 ← IO.monoMsNow
      if w == mkConst ``Bool.true then
        IO.println s!"{n}: true in {s1 - s0} ms"
      else if w == mkConst ``Bool.false then
        IO.println s!"{n}: FALSE in {s1 - s0} ms"
        failed := failed + 1
      else
        IO.println s!"{n}: STUCK after {s1 - s0} ms at {headName w}; walking"
        failed := failed + 1
        walk env e 400
    (← IO.getStdout).flush
  return if failed == 0 then 0 else 1

end IxCCTests.EvalCert.KernelProbe

def main (args : List String) : IO UInt32 := IxCCTests.EvalCert.KernelProbe.main args
