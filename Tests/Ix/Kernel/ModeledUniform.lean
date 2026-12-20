import Lean

/-! # Uniform parameters in a modeled mutual family

`Left p` and `Right p` are propositions with constructors
`base : Left p`, `fromRight : Right ((fun q => q) p) → Left p` and
`fromLeft : Left p → Right p`. The recursive argument is definitionally
equal to `Right p`. Lean v4.34.1 checks the declared occurrence syntactically
(`src/kernel/inductive.cpp:124–164`, `check_uniform_ind_occs`).

Both families can be interpreted as `True`, including the recursors and all
their ι equations. Existence of a model therefore cannot replace the check.
The kernel probes use a raw declaration to preserve the redex. -/

namespace Tests.Ix.Kernel.ModeledUniform

namespace Interpretation

def Left (_ : Prop) : Prop := True
def Right (_ : Prop) : Prop := True

theorem base (p : Prop) : Left p := True.intro
theorem fromRight (p : Prop) (_ : Right ((fun q : Prop => q) p)) : Left p := True.intro
theorem fromLeft (p : Prop) (_ : Left p) : Right p := True.intro

theorem recursors (p : Prop) (mL : Left p → Prop) (mR : Right p → Prop)
    (z : mL (base p))
    (l : ∀ r : Right ((fun q : Prop => q) p), mR r → mL (fromRight p r))
    (r : ∀ x : Left p, mL x → mR (fromLeft p x)) :
    ∃ (recL : ∀ x, mL x) (recR : ∀ y, mR y),
      recL (base p) = z ∧
      (∀ y, recL (fromRight p y) = l y (recR y)) ∧
      (∀ x, recR (fromLeft p x) = r x (recL x)) :=
  ⟨fun _ => z, fun _ => r (base p) z, rfl, fun _ => rfl, fun _ => rfl⟩

end Interpretation

open Lean

private def family (redex underBinders : Bool) : Declaration :=
  let left := `UniformFamily.Left
  let right := `UniformFamily.Right
  let prop := Expr.sort .zero
  let arrow := fun t b => Expr.forallE `x t b .default
  let app := fun name a => Expr.app (.const name []) a
  let arg := Expr.bvar (if underBinders then 2 else 0)
  let param := if redex then Expr.app (.lam `q prop (.bvar 0) .default) arg else arg
  let recField := app right param
  let fromRight := if underBinders then
      arrow (.const ``Nat []) (arrow (arrow (.const ``Nat []) recField) (app left (.bvar 2)))
    else arrow recField (app left (.bvar 1))
  .inductDecl [] 1 [
    { name := left, type := arrow prop prop, ctors := [
      { name := left ++ `base, type := arrow prop (app left (.bvar 0)) },
      { name := left ++ `fromRight, type := arrow prop fromRight }] },
    { name := right, type := arrow prop prop, ctors := [
      { name := right ++ `fromLeft,
        type := arrow prop (arrow (app left (.bvar 0)) (app right (.bvar 1))) }] }] false

private def verdict (redex underBinders : Bool) : MetaM String := do
  match (← getEnv).toKernelEnv.addDecl {} (family redex underBinders) with
  | .ok _ => pure "accept"
  | .error e =>
    let msg ← e.toMessageData {} |>.toString
    if msg.contains "invalid occurrence of datatype" then pure "nonuniform" else pure msg

/-- info: ("accept", "nonuniform", "accept", "nonuniform") -/
#guard_msgs in
#eval show MetaM _ from do
  pure (← verdict false false, ← verdict true false, ← verdict false true, ← verdict true true)

/-! Lean v4.34.1 compares the parameter types of all peers with the first
member's (`src/kernel/inductive.cpp:267–276`) and checks the constructors
against those same parameters (lines 469–476). An equivalent sort spelling
may differ between the two telescopes. -/

private def parameterFamily (peerDomain ctorDomain : Expr) : Declaration :=
  let prop := Expr.sort .zero
  let member (name : Name) (dom ctor : Expr) : InductiveType :=
    let result := Expr.app (.const name []) (.bvar 0)
    { name, type := .forallE `p dom prop .default
      ctors := [{ name := name ++ `mk, type := .forallE `p ctor result .default }] }
  .inductDecl [] 1 [member `ParameterFamily.Left prop prop,
    member `ParameterFamily.Right peerDomain ctorDomain] false

private def parameterVerdict (peerDomain ctorDomain : Expr) : MetaM String := do
  match (← getEnv).toKernelEnv.addDecl {} (parameterFamily peerDomain ctorDomain) with
  | .ok _ => pure "accept"
  | .error e =>
    let msg ← e.toMessageData {} |>.toString
    if msg.contains "parameters of all inductive datatypes must match" then pure "peer"
    else if msg.contains "application type mismatch" then pure "constructor"
    else if msg.contains "invalid occurrence of datatype" then pure "nonuniform"
    else pure msg

/-- info: ("accept", "accept", "accept", "peer", "constructor") -/
#guard_msgs in
#eval show MetaM _ from do
  let prop := Expr.sort .zero
  let other := Expr.sort (.succ .zero)
  let same := Expr.sort (.max .zero .zero)
  pure (← parameterVerdict prop prop, ← parameterVerdict same prop,
        ← parameterVerdict prop same, ← parameterVerdict other other,
        ← parameterVerdict prop other)

/-! `check_uniform_ind_occs` visits let values and types before ζ-reduction
(Lean v4.34.1 `src/kernel/inductive.cpp:144–160,1248`). Each parameter domain
below reduces to Prop. A lambda in the discarded value still contributes
a binder when checking the argument of Left. -/

/-- info: ("accept", "nonuniform", "nonuniform", "accept") -/
#guard_msgs in
#eval show MetaM _ from do
  let prop := Expr.sort .zero
  let left := Expr.const `ParameterFamily.Left []
  let allQ := Expr.forallE `q prop (.bvar 0) .default
  let wrong := Expr.app left allQ
  let check := fun t v => parameterVerdict prop (.letE `x t v prop false)
  let erasedType := Expr.app (.lam `q prop prop .default) wrong
  let arrow := Expr.forallE `q prop prop .default
  let uniform := Expr.lam `q prop (.app left (.bvar 0)) .default
  pure (← check prop allQ, ← check prop wrong, ← check erasedType allQ,
        ← check arrow uniform)

/-! A single former takes the native route when all occurrences outside
the result lie in the parameter domain. The same Lean v4.34.1 check
(`src/kernel/inductive.cpp:144–160,1248`) distinguishes a bound argument
from Prop before beta or zeta reduction erases it. -/

private def nativeVerdict (domain : Expr) (field : Bool := false) : MetaM String := do
  let type := Expr.sort (.succ .zero)
  let result := Expr.app (.const `NativeParam []) (.bvar (if field then 1 else 0))
  let body := if field then Expr.forallE `x (.bvar 0) result .default else result
  let decl := Declaration.inductDecl [] 1 [
    { name := `NativeParam, type := .forallE `p type type .default
      ctors := [{ name := `NativeParam.mk, type := .forallE `p domain body .default }] }] false
  match (← getEnv).toKernelEnv.addDecl {} decl with
  | .ok _ => pure "accept"
  | .error e =>
    let msg ← e.toMessageData {} |>.toString
    if msg.contains "invalid occurrence of datatype" then pure "nonuniform" else pure msg

/-- info: ("accept", "nonuniform", "nonuniform", "accept", "accept") -/
#guard_msgs in
#eval show MetaM _ from do
  let type := Expr.sort (.succ .zero)
  let prop := Expr.sort .zero
  let t := Expr.const `NativeParam []
  let f := Expr.forallE `x type type .default
  let beta := fun x => Expr.app (.lam `f f type .default) (.lam `x type (.app t x) .default)
  let zeta := fun x => Expr.letE `x type x type false
  pure (← nativeVerdict (beta (.bvar 0)), ← nativeVerdict (beta prop),
        ← nativeVerdict (zeta (.app t prop)), ← nativeVerdict (zeta prop),
        ← nativeVerdict (beta (.bvar 0)) true)

end Tests.Ix.Kernel.ModeledUniform
