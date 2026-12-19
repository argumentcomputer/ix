import Lean

/-! # `Reach`: what can stop a kernel from reducing a definition (static)

`lake env lean --run IxCCTests/EvalCert/Reach.lean MODULE ROOT...` imports
`MODULE` and, for each `ROOT`, walks the constants a reducer may unfold from it:
the values of definitions, transitively (not theorem proofs, and not the types of
declarations). It reports, with a shortest unfolding path from the root to each:

* every `opaque` constant reached: a kernel cannot unfold one (this includes
  `partial` definitions, which Lean compiles to opaques, `System.Platform.getNumBits`,
  under every `USize` and so every `Std.HashMap` bucket index, the `@[extern]`
  hash primitives `mixHash` and `String.hash`, and `Lean.opaqueId`, which wraps the
  well-foundedness proof of well-founded recursion on a non-`Nat` measure);
* every axiom reached through a definition's value;
* the definitions that use `WellFounded.fix` (stuck: its accessibility proof is
  behind `Lean.opaqueId`) and those that use `WellFounded.Nat.fix` (fuel; reduces on
  closed terms);
* the definitions of the root's own package (names under the given `PREFIX`,
  default `IxCC`) through which the walk first meets each opaque: the frontier a
  rewrite would change.

It over-approximates: a value's binder types and the proofs it passes are walked
too, so a reached constant need not be reached by evaluation. A root with no
opaque reached is reducible as far as this check sees (cost aside). Manual tool. -/

open Lean

namespace IxCCTests.EvalCert.Reach

structure Result where
  /-- For each reached constant, the one it was first reached from. -/
  parent : Std.HashMap Name Name := {}
  opaques : Array Name := #[]
  axioms : Array Name := #[]
  wfFix : Array Name := #[]
  natFix : Array Name := #[]
  defs : Nat := 0
  /-- Reached definitions and the hash-map, sort, loop and JSON operations their values use. -/
  uses : Array (Name × Name) := #[]

/-- Operations of the blocker classes: `Std` hash maps and sets, `Array.qsort`, `while`/`repeat`
loops (`Lean.Loop.forIn`), the JSON parser and printer. -/
def blockerApi (d : Name) : Bool :=
  let s := d.toString
  (d.getRoot == `Std && ((s.splitOn "HashMap").length > 1 || (s.splitOn "HashSet").length > 1)) ||
    d == ``Array.qsort || d == ``Lean.Loop.forIn || d == ``Lean.Json.parse || d == ``Lean.Json.compress

def walk (env : Environment) (root : Name) : Result := Id.run do
  let mut r : Result := {}
  let mut queue : Array Name := #[root]
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
  let mut i := 0
  -- every constant is pushed once, so the queue's size bounds the loop
  for _ in [0:100000000] do
    if h : i < queue.size then
      let c := queue[i]
      i := i + 1
      match env.find? c with
      | some (.defnInfo v) =>
        r := { r with defs := r.defs + 1 }
        let used := v.value.getUsedConstants
        if used.contains ``WellFounded.fix then r := { r with wfFix := r.wfFix.push c }
        if used.contains ``WellFounded.Nat.fix then r := { r with natFix := r.natFix.push c }
        for d in used do
          if blockerApi d then r := { r with uses := r.uses.push (c, d) }
        for d in used do
          unless seen.contains d do
            seen := seen.insert d
            r := { r with parent := r.parent.insert d c }
            queue := queue.push d
      | some (.opaqueInfo _) => r := { r with opaques := r.opaques.push c }
      | some (.axiomInfo _) => r := { r with axioms := r.axioms.push c }
      | _ => pure ()
    else break
  return r

/-- The unfolding path from the root to `c`. -/
def pathTo (r : Result) (c : Name) : List Name := Id.run do
  let mut out := [c]
  let mut cur := c
  for _ in [0:10000] do
    match r.parent.get? cur with
    | some p => out := p :: out; cur := p
    | none => break
  return out

def main (args : List String) : IO UInt32 := do
  let mod :: roots := args | IO.eprintln "usage: MODULE [--prefix P] ROOT..."; return 2
  let (uses, roots) := match roots with
    | "--uses" :: rest => (true, rest)
    | rest => (false, rest)
  let (pfx, roots) := match roots with
    | "--prefix" :: p :: rest => (p, rest)
    | rest => ("IxCC", rest)
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod.toName }] {}
  let inPkg (n : Name) : Bool := n.getRoot == pfx.toName
  for root in roots do
    let r := walk env root.toName
    IO.println s!"== {root}: {r.defs} definitions reached, {r.opaques.size} opaques, {r.axioms.size} axioms, {r.wfFix.size} WellFounded.fix users, {r.natFix.size} WellFounded.Nat.fix users"
    for o in r.opaques do
      let path := pathTo r o
      let frontier := (path.filter inPkg).getLast?
      IO.println s!"  opaque {o}"
      IO.println s!"    via {frontier.map toString |>.getD "-"}"
      IO.println s!"    path {" > ".intercalate (path.map toString)}"
    for a in r.axioms do
      IO.println s!"  axiom {a} via {" > ".intercalate ((pathTo r a).map toString)}"
    let pkgWf := r.wfFix.filter inPkg
    IO.println s!"  WellFounded.fix users ({r.wfFix.size}, {pkgWf.size} in {pfx}): {r.wfFix.toList}"
    IO.println s!"  WellFounded.Nat.fix users in {pfx}: {(r.natFix.filter inPkg).size} of {r.natFix.size}"
    if uses then
      let modOf (c : Name) : String :=
        ((env.getModuleIdxFor? c).bind fun i => env.header.moduleNames[i.toNat]?).map toString |>.getD "?"
      let project (c : Name) : Bool := ["IxCC", "IxCK", "Ix", "Blake3"].contains ((modOf c).splitOn ".").head!
      IO.println "  project definitions using hash maps/sets, qsort, while/repeat loops or JSON, by module:"
      let rows := (r.uses.filter (project ·.1)).map fun (c, d) => (modOf c, c, d)
      let rows := rows.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1.toString < b.2.1.toString)
      for (m, c, d) in rows do IO.println s!"    {m}  {c}  uses {d}"
      IO.println "  project WellFounded.fix users, by module:"
      for c in r.wfFix do if project c then IO.println s!"    {modOf c}  {c}"
    (← IO.getStdout).flush
  return 0

end IxCCTests.EvalCert.Reach

def main (args : List String) : IO UInt32 := IxCCTests.EvalCert.Reach.main args
