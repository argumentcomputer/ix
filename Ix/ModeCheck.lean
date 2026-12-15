module

public import Ix.Typing
public import IxCK.Resource

/-!
# Mode checking of a compiled artifact (uncertified)

`checkArtifact` runs the mode checker (`IxCK.Resource.check`) on an artifact:
every record of it is a seed. Every record in the subject closure must carry a
complete binder-data section (`Ixon.Constant.bindersComplete`) and canonical
mode bytes (`Ixon.Constant.modesCanonical`), and the whole closure must read as
a run program (`IxCK.Resource.readProg`) over the environment the artifact's
certified typing installs (`Ix.Typing.checkCertified`, with the tier-owner
fallback when batch tier checking refuses a `partial` or `unsafe` definition)
before either the all-default fast path or the body-checking slow path accepts.

**Definition assertions (`Ixon.DefAsserts`)**: backend assertions (`noRc`,
`noAlloc`, `boundedStack`) are committed by reveal and compile claims for
downstream codegen backends and are **not** verified by `ModeCheck`, except for
structural admissibility: theorems carry none (`modesCanonical`), role-bound
records must carry default (`{}`) assertions, and constants without a safe run
body outside the extern set must carry default (`{}`) assertions.

**The checker is certified** by `IxCK.Resource.Proof.checkSound`; host wrapper
messages retain the historical `(uncertified)` wording for CLI compatibility.
-/

@[expose] public section

namespace Ix.ModeCheck

/-- A verdict's message. -/
def describe : IxCK.Resource.Verdict → String
  | .accept _ true => "mode checking (uncertified): every mode is the default"
  | .accept n false => s!"mode checking (uncertified): {n} run bodies checked, accepted"
  | .refuse at_ w => s!"mode checking (uncertified) refuses {at_}: {w}"
  | .decline r => s!"mode checking (uncertified) declines: {r}"

/-- Validate closure completeness, canonical mode invariants, and `DefAsserts`
placement on `s`, returning `true` iff every record in the closure carries only
default modes and default `DefAsserts`. -/
def checkSubject (s : IxCK.Resource.Subject) : Except String Bool := do
  let hasAsserts ← IxCK.Resource.checkDefAssertsPlacement s
  let defaultModes ← IxCK.Resource.allDefault s
  return defaultModes && !hasAsserts

/-- A record with every definition's assertions cleared: what the binder-mode
check reads of it apart from its assertions. -/
def clearAsserts (c : Ixon.Constant) : Ixon.Constant :=
  match c.info with
  | .defn d => { c with info := .defn { d with asserts := {} } }
  | .muts ms => { c with info := .muts (ms.map fun
      | .defn d => .defn { d with asserts := {} }
      | m => m) }
  | _ => c

/-- Whether some definition of a record asserts something (`Definition.asserts`). -/
def hasDefAsserts (c : Ixon.Constant) : Bool :=
  match c.info with
  | .defn d => d.asserts != {}
  | .muts ms => ms.any fun
      | .defn d => d.asserts != {}
      | _ => false
  | _ => false

/-- **The seeds the reading starts from**: ALWAYS every record of the artifact (`s.seeds`).
Finding 45 Fix 1: never drop non-asserted seeds when `bindersDefault = true`, so
`IxCK.Resource.check` unconditionally runs `rolesDisjointOk` and `readProg` across the
entire closure (never skipping `readProg` on all-default closures or non-asserted siblings). -/
def readingSeeds (s : IxCK.Resource.Subject) : Except String (List Address) :=
  pure s.seeds

/-- **The run table of an artifact**: the unfolding theorem (`f.eq_def`) of every recursive
definition among `equations` (definition name, theorem name) whose record carries non-default
modes. Such a definition's value runs through a recursor (`brecOn`, `WellFounded.fix`), whose
interface has default modes, so its modes are read against its equation's right side
(`IxCK.Resource.Reading.runTable`), and the verdict is about the program as read with this
table. Nothing here relates that right side to the body a backend lowers for the definition: a
backend that binds a different body, or none, must check its compiled code itself (IxCC does so
with `Replayed.checkDefAsserts` and `Own.Plain.writtenHonouredE`). A definition with default
modes keeps its value: binding it would only move the closure off the all-default fast path. -/
def runTableOf (ixe : Ixon.Env) (s : IxCK.Resource.Subject)
    (equations : List (Lean.Name × Lean.Name)) : List Address :=
  let addrOf (n : Lean.Name) : Option Address :=
    (ixe.named.get? (Ix.Name.fromLeanName n)).map (·.addr)
  equations.filterMap fun (d, e) => do
    let da ← addrOf d
    let ea ← addrOf e
    let r ← Ix.Kernel.Reader.resolve s.store da
    let c ← s.store r.block
    match IxCK.Resource.recordDefault c with
    | .ok false => some ea
    | _ => none

/-- **Mode checking of an artifact** (uncertified): the message of an accept,
or the refusal or decline as the error. -/
def checkArtifact (ixe : Ixon.Env) (limits : Ix.Kernel.Admission.Limits := Ix.Typing.typingLimits)
    (equations : List (Lean.Name × Lean.Name) := []) : Except String String := do
  let input ← Ix.Typing.typingInput ixe limits
  let records : Std.HashMap Address Ixon.Constant :=
    input.ordered.foldl (fun m (a, c, _) => m.insert a c) {}
  let prelude : Std.HashMap Address Ixon.Constant :=
    (input.pre.records ++ input.pre.evidence).foldl (fun m (a, c) => m.insert a c) {}
  let blobs : Std.HashMap Address ByteArray :=
    (input.blobs ++ input.pre.blobs).foldl (fun m (a, b) => m.insert a b) {}
  let s : IxCK.Resource.Subject :=
    { table := input.table, store := fun a => records[a]? <|> prelude[a]?, blob := fun a => blobs[a]?,
      seeds := input.ordered.toList.map (·.1) }
  let s := { s with runTable := runTableOf ixe s equations }
  -- Verify closure completeness, canonical modes, and `DefAsserts` placement first,
  -- then ALWAYS run typing + `IxCK.Resource.check` so the fast path never skips `readProg`
  -- (matching `IxCK/Resource/Check.lean` Finding 6 repair).
  match checkSubject s with
  | .error e => throw s!"mode checking (uncertified) refuses: malformed modes: {e}"
  | .ok _ => pure ()
  let note := if !input.bound && input.ordered.any (fun (_, c, _) => Ix.Typing.isUndecidedSafeRecord c) then
      Ix.Typing.undecidedRoleNote true
    else ""
  let unc := Ix.Typing.splitOf input
  let env ← match Ix.Typing.checkCertified input unc limits with
    | .ok env₀ =>
      unless unc.isEmpty do
        (Ix.Typing.typeUncertified input unc env₀ limits).mapError fun e =>
          s!"mode checking (uncertified): the typing it reads with failed: {e}{note}"
      pure env₀
    | .error (e, isTier) =>
      unless isTier do
        throw s!"mode checking (uncertified): the typing it reads with failed: {e}{note}"
      let unc := (Ix.Typing.tierOwnersOf input).fold (·.insert ·) unc
      let env₀ ← (Ix.Typing.checkCertified input unc limits).mapError fun (e', _) =>
        s!"mode checking (uncertified): the typing it reads with failed: {e'}{note}"
      (Ix.Typing.typeUncertified input unc env₀ limits).mapError fun e' =>
        s!"mode checking (uncertified): the typing it reads with failed: {e'}{note}"
      pure env₀
  -- Use oracle depth 512 so large inductives/recursors with >256-binder telescopes
  -- (e.g. `Ix.Kernel.Role.rec`, 111 binders, and 255-field constructors, 257 binders)
  -- classify cleanly while keeping `OracleLimits.depth`'s default (`16`) intact.
  let seeds ← (readingSeeds s).mapError fun e => s!"mode checking (uncertified) refuses: malformed modes: {e}"
  let scope := if seeds.length == s.seeds.length then "" else
    s!" (definition assertions only: the {seeds.length} asserted records and what they reach)"
  let v := IxCK.Resource.check { oracle := { depth := 512 } } env { s with seeds }
  match v with
  | .accept .. => return describe v ++ scope
  | _ => throw (describe v ++ scope)

end Ix.ModeCheck

end
