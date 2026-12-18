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

On `IxVM-C` (`ixvmC = true`), `peer-negative/inductive-BadH-honest` (a nested block without
recursor records) is refused under the pre-uniform modeled route, while the verified `ProjRec`
frontend rewrite elaborates projection definitions of modeled 1-constructor structures
(`Lone.a`, `Pos.line`) as kernel-checked recursor applications:
* `eta/control-iLone` is accepted (matching Lean's kernel);
* `eta/iPos` is accepted by delta-unfolding `Pos.line` to the exact `Pos.rec` application
  (sound in the set-theoretic model). -/
def mustRejectKnownDivergences (ixvmC : Bool := false) : List (String × String) :=
  let base := [
    ("eta/control-eLone", "no structure eta at a mutual block"),
    ("eta/control-uLU", "no unit-like conversion at a mutual block"),
    ("eta/control-loneEta", "no structure eta at a mutual block"),
    ("shapes/control-zero-ctor-safety-flip", "an unsafe seed")]
  if ixvmC then
    base ++ [
      ("peer-negative/inductive-BadH-honest", "a nested block without recursor records has no model"),
      ("aux-gates/B4-nonuniform-redex-native", "pinned IxVM-C normalizes before checking native uniformity"),
      ("eta/iPos", "ProjRec rewrites Pos.line to Pos.rec (sound; matches IxCK)")]
  else
    base ++ [("eta/control-iLone", "no structure eta at a mutual block")]

/-- Documented verdict differences between `IxVM-A` (checked uniform inductive route) and
pinned `IxVM-C` across `ixvm-backend-diff`. Every entry must have `ixvmAAccepts ≠ ixvmCAccepts`;
once the two backends agree on an entry, `classifyDiff` fails so stale entries cannot linger. -/
def backendDivergences : List BackendDivergence := [
  { suite := "ixvm-must-reject"
    name := "peer-negative/inductive-BadH-honest"
    ixvmAAccepts := true
    ixvmCAccepts := false
    reason := "IxVM-A checks nested blocks directly without model advice; pinned IxVM-C still requires a recursor model" },
  { suite := "ixvm-must-reject"
    name := "aux-gates/B4-nonuniform-redex-native"
    ixvmAAccepts := false
    ixvmCAccepts := true
    reason := "IxVM-A enforces syntactic Gate-G2 uniformity before reduction (matching Lean); pinned IxVM-C normalizes before checking native uniformity" },
  { suite := "ixvm-must-reject"
    name := "eta/control-iLone"
    ixvmAAccepts := false
    ixvmCAccepts := true
    reason := "IxVM-C ProjRec elaborates Lone.a via Lone.rec; IxVM-A grants no structure eta-iota at a mutual block" },
  { suite := "ixvm-must-reject"
    name := "eta/iPos"
    ixvmAAccepts := false
    ixvmCAccepts := true
    reason := "IxVM-C ProjRec rewrites Pos.line to Pos.rec (sound; matches IxCK); IxVM-A rejects" }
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
