import IxCCAiur.Compression.AggregateSpec
import IxCK.Kernel.Audit.Axioms

/-! # Locating a verified kind-zero child in an aggregate tree

A path selects one step of the supplied tree. The slot must actually
participate in that step's shape. The verifier checks the allowed blob
and the child's proof before exposing its digest.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ShardCoherence

open AggregatePure AggregateSpec

/-- Each branch choice selects a recursive subtree. A unary step has
one subtree, reached via `false`. The final choice selects a child slot. -/
structure Route where
  path : List Bool
  second : Bool
  deriving Inhabited

private def atPath : AggrTreeWitness → List Bool → Option AggrStepWitness
  | t, [] => some t.rootStep
  | .step1 _ sub, false :: rest => atPath sub rest
  | .step2 _ left _, false :: rest => atPath left rest
  | .step2 _ _ right, true :: rest => atPath right rest
  | _, _ => none

private theorem atPath_sound {t : AggrTreeWitness} {path : List Bool}
    {s : AggrStepWitness} {w : ChildProofWitness}
    (found : atPath t path = some s) (used : StepUsesChild s w) :
    TreeUsesChild t w := by
  induction path generalizing t with
  | nil =>
    simp only [atPath, Option.some.injEq] at found
    subst s
    cases t with
    | step0 _ => exact used
    | step1 _ _ => exact .inl used
    | step2 _ _ _ => exact .inl used
  | cons side path ih =>
    cases t with
    | step0 _ => cases side <;> contradiction
    | step1 _ sub =>
      cases side with
      | false => exact .inr (ih (t := sub) found)
      | true => contradiction
    | step2 _ left right =>
      cases side with
      | false => exact .inr (.inl (ih (t := left) found))
      | true => exact .inr (.inr (ih (t := right) found))

private def usedSlot (s : AggrStepWitness) (w : ChildProofWitness) : Decidable (StepUsesChild s w) := by
  unfold StepUsesChild
  split <;> infer_instance

def checkRoute (t : AggrTreeWitness) (allowed target : StarkWire.Digest32Words) (r : Route) : Bool :=
  match atPath t r.path with
  | none => false
  | some s =>
    let w := if r.second then s.child1 else s.child0
    let permitted := parseAllowedBlob allowed s.allowedBytes
    let child := verifyChildDigestWithFloor 1 0 permitted.val allowed w
    @decide (StepUsesChild s w) (usedSlot s w) && permitted.ok == 1 &&
      child.ok == 1 && decide (child.digest = target)

theorem checkRoute_sound {t : AggrTreeWitness} {allowed target : StarkWire.Digest32Words} {r : Route}
    (h : checkRoute t allowed target r = true) :
    ∃ ap w, TreeUsesChild t w ∧ ChildDigestAccepted 0 ap allowed w target := by
  unfold checkRoute at h
  split at h
  · contradiction
  rename_i s hp
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨used, _⟩, ok⟩, rfl⟩ := h
  exact ⟨_, _, atPath_sound hp used, verifyChildDigest_sound ok⟩

#guard
  let w := { emptyStepWitness with shape := 2 }
  let left := { emptyStepWitness with shape := 1 }
  let t := AggrTreeWitness.step2 w (.step0 left) (.step0 emptyStepWitness)
  atPath t [] == some w &&
    atPath t [false] == some left && atPath t [true] == some emptyStepWitness &&
    (atPath t [false, false]).isNone &&
    !checkRoute t zeroDigest32Words zeroDigest32Words ⟨[false], false⟩

end IxCCAiur.IxVM.ShardCoherence

#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.checkRoute_sound
  [propext, Classical.choice, Quot.sound]
