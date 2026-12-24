import Aiur.Generic.Runtime
import Batteries.Tactic.OpenPrivate

/-! # A source world reads a program's functions only to prepare calls (`Refine.Outer.ConstIndep`)

The constants of a source world (`Aiur.Generic.Source.world`) are the elaborations of the
program's `const` declarations at their use types (`Aiur.Generic.elaborateConst`). That
elaboration infers a pattern's type from the program's enums, structs and consts; it never reads
the program's functions (`inferPattern` and its helpers are private to
`Aiur.Generic.Elaborate`, hence the `open private`). So two programs that differ only in their
function lists elaborate every constant alike:

* `checkType_withFunctions`, `inferPattern_withFunctions`: type checking and pattern inference
  with the function list replaced.
* `elaborateConst_withFunctions`: `elaborateConst (p.withFunctions fs) = elaborateConst p`.

This is what lets a derivation move between the worlds of a program and of the same program with
more functions without comparing their constants one by one. -/

set_option autoImplicit false

namespace Refine.Outer.ConstIndep

open Aiur.Generic

open private inferPattern inferRecordHead typeArgs ctorFields instantiateTemplate
  from Aiur.Generic.Elaborate

variable {α : Type}

/-- The program `p` with the function list `fs`. -/
@[reducible] def withFunctions (p : Program α) (fs : List (Function α)) : Program α :=
  { p with functions := fs }

/-- A loop over a list whose bodies agree on the list's members. -/
theorem forIn_congr_mem {m : Type → Type} [Monad m] {β γ : Type} :
    ∀ (l : List β) (b : γ) (f g : β → γ → m (ForInStep γ)),
      (∀ a ∈ l, ∀ b, f a b = g a b) → forIn l b f = forIn l b g
  | [], _, _, _, _ => rfl
  | a :: l, b, f, g, h => by
    rw [List.forIn_cons, List.forIn_cons, h a List.mem_cons_self b]
    congr 1
    funext r
    cases r with
    | done b => rfl
    | yield b => exact forIn_congr_mem l b f g fun a ha => h a (List.mem_cons_of_mem _ ha)

/-- Type checking does not read the program's functions. -/
theorem checkType_withFunctions (p : Program α) (fs : List (Function α)) (params : List String) :
    ∀ t : Ty, checkType (withFunctions p fs) params t = checkType p params t
  | .field => by rw [checkType, checkType]
  | .ptr t => by
    rw [checkType, checkType]
    exact checkType_withFunctions p fs params t
  | .array t n => by
    rw [checkType, checkType, checkType_withFunctions p fs params t]
  | .tuple ts => by
    rw [checkType, checkType]
    have hloop : ∀ (b : PUnit),
        (forIn ts b fun t (r : PUnit) => do
          checkType (withFunctions p fs) params t
          pure (ForInStep.yield PUnit.unit) : Except String PUnit) =
        (forIn ts b fun t (r : PUnit) => do
          checkType p params t
          pure (ForInStep.yield PUnit.unit)) := fun b =>
      forIn_congr_mem ts _ _ _ fun t ht b => by
        rw [checkType_withFunctions p fs params t]
    simp only [hloop]
  | .param n => by rw [checkType, checkType]
  | .named n ts => by
    rw [checkType, checkType]
    have hloop : ∀ (b : PUnit),
        (forIn ts b fun t (r : PUnit) => do
          checkType (withFunctions p fs) params t
          pure (ForInStep.yield PUnit.unit) : Except String PUnit) =
        (forIn ts b fun t (r : PUnit) => do
          checkType p params t
          pure (ForInStep.yield PUnit.unit)) := fun b =>
      forIn_congr_mem ts _ _ _ fun t ht b => by
        rw [checkType_withFunctions p fs params t]
    simp only [hloop]
    rfl
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ht; omega)

/-- Type checking, as a function of the parameters and the type. -/
theorem checkType_withFunctions' (p : Program α) (fs : List (Function α)) :
    checkType (withFunctions p fs) = checkType p := by
  funext params t
  exact checkType_withFunctions p fs params t

theorem typeArgs_withFunctions (p : Program α) (fs : List (Function α)) :
    typeArgs (withFunctions p fs) = typeArgs p := by
  funext rigid params supplied
  unfold typeArgs
  rw [checkType_withFunctions']

theorem instantiateTemplate_withFunctions (p : Program α) (fs : List (Function α)) :
    instantiateTemplate (withFunctions p fs) = instantiateTemplate p := by
  funext rigid params target
  unfold instantiateTemplate
  rw [checkType_withFunctions']

theorem ctorFields_withFunctions (p : Program α) (fs : List (Function α)) :
    ctorFields (withFunctions p fs) = ctorFields p := rfl

theorem inferRecordHead_withFunctions (p : Program α) (fs : List (Function α)) :
    inferRecordHead (withFunctions p fs) = inferRecordHead p := by
  funext rigid head count expected
  unfold inferRecordHead
  rw [typeArgs_withFunctions, instantiateTemplate_withFunctions]
  rfl

/-- Pattern inference does not read the program's functions. -/
theorem inferPattern_withFunctions (p : Program α) (fs : List (Function α))
    (rigid : List String) :
    ∀ fuel : Nat, inferPattern (withFunctions p fs) rigid fuel = inferPattern p rigid fuel
  | 0 => by
    funext pat t
    rw [inferPattern, inferPattern]
  | fuel + 1 => by
    have ih := inferPattern_withFunctions p fs rigid fuel
    funext pat t
    have hs : ∀ q : Pattern α, inferPattern (withFunctions p fs) rigid (fuel + 1) q t =
        inferPattern p rigid (fuel + 1) q t := by
      intro q
      cases q with
      | global n ann =>
        cases ann <;> rw [inferPattern, inferPattern] <;>
          first
            | rfl
            | (intros; contradiction)
            | simp only [ih]
      | construct ty c ps =>
        cases ty <;> rw [inferPattern, inferPattern] <;>
          first
            | rfl
            | (intros; contradiction)
            | (simp only [ih, typeArgs_withFunctions, ctorFields_withFunctions]; first | done | rfl)
      | _ =>
        rw [inferPattern, inferPattern] <;>
          first
            | rfl
            | simp only [ih, inferRecordHead_withFunctions, instantiateTemplate_withFunctions,
                ctorFields_withFunctions]
    exact hs pat

/-- **A constant's elaboration does not read the program's functions.** -/
theorem elaborateConst_withFunctions (p : Program α) (fs : List (Function α)) :
    elaborateConst (withFunctions p fs) = elaborateConst p := by
  funext name expected
  unfold elaborateConst
  rw [inferPattern_withFunctions]

/-- info: 'Refine.Outer.ConstIndep.elaborateConst_withFunctions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms elaborateConst_withFunctions

end Refine.Outer.ConstIndep
