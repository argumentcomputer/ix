/-!
# Backend Divergence Register (`IxVM-A` vs `IxVM-C` and Lean Kernel)

Single machine-checked source of truth for documented verdict differences between:
- `IxVM-A` (hand-authored Aiur checker) and Lean's kernel (`mustRejectKnownDivergences false`),
- `IxVM-C` (compiled certified IxCK checker) and Lean's kernel (`mustRejectKnownDivergences true`),
- `IxVM-A` and `IxVM-C` (`backendDivergences`, enforced by `Tests.Ix.IxVM.BackendDiff`).

Any unregistered disagreement — or any registered entry whose backends now agree (stale entry) —
is a hard failure in `ixvm-backend-diff`.
-/

namespace Tests.Ix.IxVM.Divergences

/-- A documented verdict disagreement between `IxVM-A` and `IxVM-C` on a named test case. -/
structure BackendDivergence where
  /-- Suite name (e.g. `"ixvm-must-reject"`). -/
  suite : String
  /-- Case identifier within `suite`. -/
  name : String
  /-- Expected `IxVM-A` acceptance verdict. -/
  ixvmAAccepts : Bool
  /-- Expected `IxVM-C` acceptance verdict. -/
  ixvmCAccepts : Bool
  /-- Concise architectural reason for the divergence. -/
  reason : String
  deriving Repr, BEq, DecidableEq

/-- Known divergences between each backend and Lean's kernel on `Tests.Ix.IxVM.MustReject`
(replaces the inline `MustReject.knownDivergences` list).

On `IxVM-A` (`ixvmC = false`), each is a refusal of something Lean's kernel accepts:
* `eta/control-{eLone,iLone,uLU,loneEta}`: `Lone` and `LU` are members of mutual blocks,
  where `IxVM-A` grants no structure eta, eta-iota, unit-like conversion or projection;
* `shapes/control-zero-ctor-safety-flip`: an unsafe inductive as the seed, which a typing
  claim refuses.

On `IxVM-C` (`ixvmC = true`), the checked uniform inductive route accepts mutual and nested
blocks directly without model advice (matching Lean's kernel on `eta/control-{eLone,iLone,uLU,loneEta}`,
`peer-negative/inductive-BadH-honest`, `aux-gates/B4-nonuniform-redex-native`, and `eta/iPos`),
leaving only `shapes/control-zero-ctor-safety-flip` (an unsafe seed). -/
def mustRejectKnownDivergences (ixvmC : Bool := false) : List (String × String) :=
  if ixvmC then
    [("shapes/control-zero-ctor-safety-flip", "an unsafe seed")]
  else
    [("eta/control-eLone", "no structure eta at a mutual block"),
     ("eta/control-iLone", "no structure eta at a mutual block"),
     ("eta/control-uLU", "no unit-like conversion at a mutual block"),
     ("eta/control-loneEta", "no structure eta at a mutual block"),
     ("shapes/control-zero-ctor-safety-flip", "an unsafe seed")]

/-- Documented verdict differences between `IxVM-A` (checked uniform inductive route) and
pinned `IxVM-C` across `ixvm-backend-diff`. Every entry must have `ixvmAAccepts ≠ ixvmCAccepts`;
once the two backends agree on an entry, `classifyDiff` fails so stale entries cannot linger. -/
def backendDivergences : List BackendDivergence := [
  { suite := "ixvm-must-reject"
    name := "eta/control-eLone"
    ixvmAAccepts := false
    ixvmCAccepts := true
    reason := "IxVM-C grants structure eta at uniform mutual blocks (matching Lean); IxVM-A grants no structure eta at a mutual block" },
  { suite := "ixvm-must-reject"
    name := "eta/control-iLone"
    ixvmAAccepts := false
    ixvmCAccepts := true
    reason := "IxVM-C grants structure eta-iota at uniform mutual blocks (matching Lean); IxVM-A grants no structure eta-iota at a mutual block" },
  { suite := "ixvm-must-reject"
    name := "eta/control-uLU"
    ixvmAAccepts := false
    ixvmCAccepts := true
    reason := "IxVM-C grants unit-like conversion at uniform mutual blocks (matching Lean); IxVM-A grants no unit-like conversion at a mutual block" },
  { suite := "ixvm-must-reject"
    name := "eta/control-loneEta"
    ixvmAAccepts := false
    ixvmCAccepts := true
    reason := "IxVM-C grants structure eta at uniform mutual blocks (matching Lean); IxVM-A grants no structure eta at a mutual block" }
]

/-- Look up a registered divergence for `(suite, name)`. -/
def lookup (register : List BackendDivergence) (suite name : String) :
    Option BackendDivergence :=
  register.find? fun d => d.suite == suite && d.name == name

/-- Classify a single `(aAccepts, cAccepts)` verdict pair against `register`:
- `.ok none`: both backends agree and no stale entry is registered;
- `.ok (some entry)`: backends disagree in the exact documented direction;
- `.error msg`: unregistered disagreement, wrong-direction disagreement, or stale entry. -/
def classifyDiff (register : List BackendDivergence) (suite name : String)
    (aAccepts cAccepts : Bool) : Except String (Option BackendDivergence) :=
  match lookup register suite name with
  | none =>
    if aAccepts == cAccepts then
      .ok none
    else
      .error s!"UNREGISTERED DIVERGENCE [{suite}] {name}: IxVM-A={aAccepts}, IxVM-C={cAccepts}"
  | some entry =>
    if aAccepts == cAccepts then
      .error s!"STALE DIVERGENCE [{suite}] {name}: both backends now report {aAccepts} (remove from register)"
    else if entry.ixvmAAccepts == aAccepts && entry.ixvmCAccepts == cAccepts then
      .ok (some entry)
    else
      .error s!"DIVERGENCE DIRECTION MISMATCH [{suite}] {name}: expected (A={entry.ixvmAAccepts}, C={entry.ixvmCAccepts}), got (A={aAccepts}, C={cAccepts})"

end Tests.Ix.IxVM.Divergences
