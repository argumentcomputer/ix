import Ix.IxVM.ClaimHarness
import Ix.ClaimContext
import Ix.Cli.FormalAiur
import Tests.Ix.IxVM.Harness
import Tests.Ix.IxVM.MustReject
import Tests.Ix.IxVM.Divergences

/-!
# `IxVM-A` ↔ `IxVM-C` Differential Gate (`ixvm-backend-diff`)

Executes the shared inductive, must-reject, mutual, nested, and `Init` fixture corpus through
both `IxVM-A` (circuit-verdict mode) and `IxVM-C` via `ixvm-proof test`, comparing accept bits
against `Tests.Ix.IxVM.Divergences.backendDivergences`.

Fails closed on:
- any unregistered disagreement between `IxVM-A` and `IxVM-C`;
- any registered divergence whose direction flipped or became stale (both backends now agree);
- any missing verdict or missing circuit-verdict acknowledgement from the host.

Also runs a self-test negative control verifying that `classifyDiff` rejects both an
unregistered divergence and a stale registered divergence.
-/

namespace Tests.Ix.IxVM.BackendDiff

open IxVM.ClaimHarness
open Tests.Ix.IxVM
open Tests.Ix.IxVM.Divergences

/-- A differential test case pairing a logical `(suite, name)` key with an executable `Case`. -/
structure DiffItem where
  suite : String
  name : String
  case : Case

private def itemLabel (it : DiffItem) : String := s!"{it.suite}::{it.name}"

/-- Parse `ixvm-proof test` stdout lines emitted when every case is submitted with `accept := true`
and `rejectsWith := none`. Returns `(accepted?, detail)` per case label. -/
def parseHostVerdicts (stdout : String) : Std.HashMap String (Bool × String) := Id.run do
  let mut out : Std.HashMap String (Bool × String) := {}
  for rawLine in stdout.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.startsWith "FAILED " then
      let rest := (line.drop 7).toString
      match rest.splitOn ": rejected:" with
      | label :: msg :: _ =>
        out := out.insert label (false, msg.trimAscii.toString)
      | _ =>
        match rest.splitOn ": " with
        | label :: msg :: _ =>
          out := out.insert label (false, msg.trimAscii.toString)
        | _ => pure ()
    else
      match line.splitOn ": accepted" with
      | [label, _] =>
        out := out.insert label (true, "accepted")
      | _ => pure ()
  return out

/-- Execute all `items` on a single backend artifact via `ixvm-proof test` and return the parsed
accept/reject verdict map. -/
private def runBackend (tag artifact host : String) (circuit : Bool)
    (items : Array DiffItem) : IO (Std.HashMap String (Bool × String)) := do
  IO.FS.withTempDir fun dir => do
    let path := dir / s!"diff-{tag}.ixt"
    let handle ← IO.FS.Handle.mk path .write
    handle.write Ix.AiurInvocation.casesHeader
    for it in items do
      let c : Case := {
        label := itemLabel it
        accept := true
        rejectsWith := none
        exercises := none
        witness := it.case.witness
      }
      handle.write c.encode
    handle.write Ix.AiurInvocation.casesTrailer
    handle.flush
    let env := #[(circuitVerdictVar, if circuit then some "1" else none)]
    let out ← IO.Process.output { cmd := host, args := #["test", artifact, path.toString], env }
    if circuit then
      match circuitAcknowledgement out.stdout with
      | some 0 =>
        if tag == "ixvm-a" then
          throw (IO.userError s!"[ixvm-backend-diff] {tag}: host enabled 0 deferred assertions")
      | some _ => pure ()
      | none =>
        throw (IO.userError s!"[ixvm-backend-diff] {tag}: host did not acknowledge circuit-verdict mode\nstderr: {out.stderr}")
    let verdicts := parseHostVerdicts out.stdout
    for it in items do
      let lbl := itemLabel it
      unless verdicts.contains lbl do
        throw (IO.userError s!"[ixvm-backend-diff] {tag}: missing verdict for {lbl}\nstderr: {out.stderr}")
    return verdicts

/-- Fail-closed self-test: verify `classifyDiff` rejects both an unregistered divergence and a
stale registered divergence, and accepts exact agreement and documented divergences. -/
def selfTest : IO Unit := do
  -- 1. Agreement without registration passes.
  match classifyDiff backendDivergences "selftest" "agree" true true with
  | .ok none => pure ()
  | other => throw (IO.userError s!"[ixvm-backend-diff] selfTest agree failed: {repr other}")
  -- 2. Unregistered disagreement MUST fail closed (negative control).
  match classifyDiff backendDivergences "selftest" "unregistered-gap" true false with
  | .error _ => pure ()
  | .ok r => throw (IO.userError s!"[ixvm-backend-diff] selfTest unregistered-gap unexpectedly passed: {repr r}")
  -- 3. Stale registration (backends now agree) MUST fail closed.
  let fakeReg : List BackendDivergence := [{
    suite := "selftest", name := "stale-entry",
    ixvmAAccepts := true, ixvmCAccepts := false, reason := "synthetic stale entry"
  }]
  match classifyDiff fakeReg "selftest" "stale-entry" true true with
  | .error _ => pure ()
  | .ok r => throw (IO.userError s!"[ixvm-backend-diff] selfTest stale-entry unexpectedly passed: {repr r}")
  -- 4. Flipped direction MUST fail closed.
  match classifyDiff fakeReg "selftest" "stale-entry" false true with
  | .error _ => pure ()
  | .ok r => throw (IO.userError s!"[ixvm-backend-diff] selfTest flipped-direction unexpectedly passed: {repr r}")
  -- 5. Exact documented divergence passes.
  match classifyDiff fakeReg "selftest" "stale-entry" true false with
  | .ok (some _) => pure ()
  | other => throw (IO.userError s!"[ixvm-backend-diff] selfTest documented divergence failed: {repr other}")
  IO.println "[ixvm-backend-diff] self-test passed (5/5 fail-closed register checks)"

/-- Honest `Init` / stdlib positive controls spanning native, polymorphic, and recursive defs. -/
private def initControlNames : Array Lean.Name := #[
  ``Bool, ``Nat, ``Nat.add, ``Nat.add_comm, ``List, ``List.append, ``List.map,
  ``Option, ``Option.map, ``Prod, ``Prod.swap
]

private def buildInitItems (leanEnv : Lean.Environment) : IO (Array DiffItem) := do
  let env ← loadSharedIxonEnv initControlNames leanEnv
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv env false)
  let mut items : Array DiffItem := #[]
  for n in initControlNames do
    let addr ← lookupAddr env n
    let c ← IO.ofExcept (Case.ofClaim n.toString env (.check ctx addr none) (accept := true))
    items := items.push { suite := "init-controls", name := n.toString, case := c }
  return items

/-- Run the `IxVM-A` ↔ `IxVM-C` differential gate on explicit artifact paths. -/
def runWithArtifacts (leanEnv : Lean.Environment) (artifactA artifactC : String) : IO UInt32 := do
  selfTest
  let host ← programHost
  IO.println s!"[ixvm-backend-diff] IxVM-A artifact: {artifactA}"
  IO.println s!"[ixvm-backend-diff] IxVM-C artifact: {artifactC}"
  let mrCases ← Tests.Ix.IxVM.MustReject.cases leanEnv
  let mut items : Array DiffItem := #[]
  for mc in mrCases do
    let c ← IO.ofExcept (Case.ofClaim mc.name mc.env mc.claim mc.trees (accept := true))
    items := items.push { suite := "ixvm-must-reject", name := mc.name, case := c }
  items := items ++ (← buildInitItems leanEnv)
  -- Validate every registered divergence refers to an executed case.
  let mut problems := 0
  for reg in backendDivergences do
    unless items.any (fun it => it.suite == reg.suite && it.name == reg.name) do
      IO.eprintln s!"[ixvm-backend-diff] registered divergence [{reg.suite}] {reg.name} is not in the differential corpus"
      problems := problems + 1
  let verdictsA ← runBackend "ixvm-a" artifactA host true items
  let verdictsC ← runBackend "ixvm-c" artifactC host true items
  let mut agreed := 0
  let mut documented := 0
  for it in items do
    let lbl := itemLabel it
    let (aOk, aMsg) := verdictsA.getD lbl (false, "missing")
    let (cOk, cMsg) := verdictsC.getD lbl (false, "missing")
    match classifyDiff backendDivergences it.suite it.name aOk cOk with
    | .ok none =>
      agreed := agreed + 1
    | .ok (some entry) =>
      documented := documented + 1
      IO.println s!"[ixvm-backend-diff] DOCUMENTED [{it.suite}] {it.name}: A={aOk}, C={cOk} ({entry.reason})"
    | .error err =>
      problems := problems + 1
      IO.eprintln s!"[ixvm-backend-diff] FAIL {err}\n  IxVM-A: {aMsg}\n  IxVM-C: {cMsg}"
  IO.println s!"[ixvm-backend-diff] {items.size} cases compared: {agreed} agreed, {documented} documented divergences, {problems} failures"
  return if problems == 0 then 0 else 1

/-- Run the `IxVM-A` ↔ `IxVM-C` differential gate using the configured/pinned artifacts. -/
def run (leanEnv : Lean.Environment) : IO UInt32 := do
  let artifactA := (← Ix.Cli.FormalAiur.targetPathWithPin default .ixvm (forceIxvmA := true)).1
  let artifactC := (← Ix.Cli.FormalAiur.targetPathWithPin default .ixvm (forceIxvmA := false)).1
  runWithArtifacts leanEnv artifactA artifactC

end Tests.Ix.IxVM.BackendDiff
