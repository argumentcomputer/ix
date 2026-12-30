-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

/-! Labelled transition systems and their runs. -/

@[expose] public section
namespace X86

/-- A step relation. -/
abbrev Lts (Label State : Type) := State → Label → State → Prop

namespace Lts
variable {L σ A E : Type}

inductive Steps (S : Lts L σ) : σ → List L → σ → Prop
  | nil {s : σ} : Steps S s [] s
  | cons {s t u : σ} {l : L} {ls : List L} (step : S s l t) (rest : Steps S t ls u) :
      Steps S s (l :: ls) u

inductive Reachable (S : Lts L σ) (s : σ) : σ → Prop
  | start : Reachable S s s
  | step {t u : σ} {l : L} (before : Reachable S s t) (step : S t l u) : Reachable S s u

/-- Every state reached from `s` satisfies `P`. -/
def Always (S : Lts L σ) (s : σ) (P : σ → Prop) : Prop := ∀ t, S.Reachable s t → P t

/-- The events of a finite run, where each step has an agent and shows an event or is silent. -/
inductive Trace (S : Lts (A × Option E) σ) : σ → List (A × E) → σ → Prop
  | nil {s : σ} : Trace S s [] s
  | event {s t u : σ} {i : A} {e : E} {h : List (A × E)}
      (step : S s (i, some e) t) (rest : Trace S t h u) : Trace S s ((i, e) :: h) u
  | silent {s t u : σ} {i : A} {h : List (A × E)}
      (step : S s (i, none) t) (rest : Trace S t h u) : Trace S s h u

/-- An infinite run. -/
structure Run (S : Lts L σ) where
  state : Nat → σ
  label : Nat → L
  step : ∀ t, S (state t) (label t) (state (t + 1))

/-- Every step of `S` is a step of `T`. -/
def Le (S T : Lts L σ) : Prop := ∀ s l t, S s l t → T s l t

end Lts
end X86
